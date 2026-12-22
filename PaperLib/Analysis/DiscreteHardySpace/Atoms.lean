/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DiscreteHardySpace.Basic

/-!
# Discrete `(p, ∞, d_p)`-Atoms on `ℤ^n`

Formalization (under standard Lean axioms) of Boza–Carro discrete `(p, ∞, d_p)`-atoms on the
integer lattice `ℤ^n` (`Fin n → ℤ`), polynomial-moment annihilation, and concrete atomic witnesses:

1. **Discrete atom predicate**: `MeasureTheory.discreteAtomOrder`,
   `MeasureTheory.latticeMultiPow`, and `MeasureTheory.IsDiscreteAtom` for `0 < p ≤ 1` centered
   at a discrete symmetric cube `Q = discreteSymmCube k₀ m`:
   - support containment `supp a ⊆ Q`,
   - `ℓ^∞` size bound `‖a j‖ ≤ (#Q)^(-1 / p)` for all `j : Fin n → ℤ`,
   - vanishing moments `∑ j ∈ Q, j^β * a j = 0` for every multi-index `β : Fin n → ℕ` with
     `∑ l, β l ≤ ⌊n (p⁻¹ - 1)⌋`.
2. **Multivariate lattice polynomials and vanishing**: `MeasureTheory.IsLatticePolyOfDeg`
   inductively characterizes multivariate complex-valued polynomials of total degree at most `d`
   on `ℤ^n`, proved equivalent (`MeasureTheory.isLatticePolyOfDeg_iff`) to finite complex linear
   combinations of `latticeMultiPow · β` with `∑ l, β l ≤ d`, and closed under real-valued
   components, inner products (`MeasureTheory.isLatticePolyOfDeg_inner`), squared norms
   (`MeasureTheory.isLatticePolyOfDeg_normSq`, `MeasureTheory.isLatticePolyOfDeg_latticeNorm_sq`),
   and univariate polynomial evaluation.
   `MeasureTheory.IsDiscreteAtom.sum_of_isLatticePolyOfDeg_eq_zero`,
   `MeasureTheory.IsDiscreteAtom.sum_affine_pow_eq_zero`, and
   `MeasureTheory.IsDiscreteAtom.sum_poly_eval_affine_eq_zero` show that discrete
   `(p, ∞, d_p)`-atoms annihilate all such polynomials of degree `≤ d_p`.
3. **Bounds (under standard Lean axioms) and witnesses**: `MeasureTheory.IsDiscreteAtom.norm_le`,
   `MeasureTheory.IsDiscreteAtom.tsum_norm_rpow_le` (`∑ |a(j)|^r ≤ (#Q)^(1 - r/p)` for `r > 0`),
   `MeasureTheory.isDiscreteAtom_zero`, nonzero alternating-dipole / second-difference atoms
   (`MeasureTheory.exists_nonzero_isDiscreteAtom_one` for `n ≥ 1`,
   `MeasureTheory.exists_nonzero_isDiscreteAtom_two` for `n = 2`), and the negative polynomial
   witness `MeasureTheory.not_isLatticePolyOfDeg_single` (`δ₀` is not a lattice polynomial).

## Main declarations

* `MeasureTheory.discreteAtomOrder`, `MeasureTheory.discreteAtomOrder_def`,
  `MeasureTheory.latticeMultiPow`, `MeasureTheory.latticeMultiPow_def`,
  `MeasureTheory.IsDiscreteAtom`, `MeasureTheory.isDiscreteAtom_def`,
  `MeasureTheory.isDiscreteAtom_iff`.
* `MeasureTheory.IsDiscreteAtom.support_subset`, `MeasureTheory.IsDiscreteAtom.norm_le`,
  `MeasureTheory.IsDiscreteAtom.moment_eq_zero`, `MeasureTheory.IsDiscreteAtom.sum_eq_zero`,
  `MeasureTheory.IsDiscreteAtom.sum_affine_pow_eq_zero`,
  `MeasureTheory.IsDiscreteAtom.sum_poly_eval_affine_eq_zero`,
  `MeasureTheory.IsDiscreteAtom.sum_real_poly_eval_affine_eq_zero`,
  `MeasureTheory.IsDiscreteAtom.tsum_norm_rpow_le`.
* `MeasureTheory.IsLatticePolyOfDeg`, `MeasureTheory.isLatticePolyOfDeg_def`,
  `MeasureTheory.isLatticePolyOfDeg_iff`, `MeasureTheory.IsLatticePolyOfDeg.exists_finset_coeff`,
  `MeasureTheory.isLatticePolyOfDeg_mono`, `MeasureTheory.isLatticePolyOfDeg_zero`,
  `MeasureTheory.isLatticePolyOfDeg_neg`, `MeasureTheory.isLatticePolyOfDeg_sub`,
  `MeasureTheory.isLatticePolyOfDeg_sum`, `MeasureTheory.isLatticePolyOfDeg_pow`,
  `MeasureTheory.isLatticePolyOfDeg_ofReal`, `MeasureTheory.isLatticePolyOfDeg_inner`,
  `MeasureTheory.isLatticePolyOfDeg_normSq`, `MeasureTheory.isLatticePolyOfDeg_latticeNorm_sq`,
  `MeasureTheory.IsDiscreteAtom.sum_of_isLatticePolyOfDeg_eq_zero`.
* `MeasureTheory.isDiscreteAtom_zero`, `MeasureTheory.exists_nonzero_isDiscreteAtom_one`,
  `MeasureTheory.exists_nonzero_isDiscreteAtom_two`, `MeasureTheory.not_isLatticePolyOfDeg_single`.

## References

* Pablo Rocha, *A note about the discrete Riesz potential on $\mathbb{Z}^n$*, arXiv:2407.15262
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace MeasureTheory

/-! ### 1. Moment Order, Multi-Index Monomials, and Discrete Atoms -/

section DiscreteAtoms

/-- Moment vanishing order `d_p := ⌊n (p⁻¹ - 1)⌋₊` for discrete `(p, ∞, d_p)`-atoms on `ℤ^n`. -/
noncomputable def discreteAtomOrder (n : ℕ) (p : ℝ) : ℕ :=
  Nat.floor ((n : ℝ) * (p⁻¹ - 1))

/-- Unfolding formula for `discreteAtomOrder`. -/
theorem discreteAtomOrder_def (n : ℕ) (p : ℝ) :
    discreteAtomOrder n p = Nat.floor ((n : ℝ) * (p⁻¹ - 1)) := rfl

/-- Multi-index monomial `j^β := ∏ l : Fin n, (j l : ℂ) ^ (β l)` on `ℤ^n`. -/
def latticeMultiPow {n : ℕ} (j : Fin n → ℤ) (β : Fin n → ℕ) : ℂ :=
  ∏ l : Fin n, (j l : ℂ) ^ β l

/-- Unfolding formula for `latticeMultiPow`. -/
theorem latticeMultiPow_def {n : ℕ} (j : Fin n → ℤ) (β : Fin n → ℕ) :
    latticeMultiPow j β = ∏ l : Fin n, (j l : ℂ) ^ β l := rfl

@[simp]
theorem latticeMultiPow_zero_exp {n : ℕ} (j : Fin n → ℤ) :
    latticeMultiPow j 0 = 1 := by
  simp [latticeMultiPow_def]

@[simp]
theorem latticeMultiPow_single_exp {n : ℕ} (j : Fin n → ℤ) (l : Fin n) (k : ℕ) :
    latticeMultiPow j (Function.update 0 l k) = (j l : ℂ) ^ k := by
  rw [latticeMultiPow_def, Finset.prod_eq_single l]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hl
    exact False.elim (hl (Finset.mem_univ l))

@[simp]
theorem latticeMultiPow_add_exp {n : ℕ} (j : Fin n → ℤ) (β₁ β₂ : Fin n → ℕ) :
    latticeMultiPow j (β₁ + β₂) = latticeMultiPow j β₁ * latticeMultiPow j β₂ := by
  simp only [latticeMultiPow_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Discrete `(p, ∞, d_p)`-atom centered at a discrete symmetric cube `Q = discreteSymmCube k₀ m`
on `ℤ^n` (`0 < p ≤ 1`):
1. `supp a ⊆ Q` (written elementwise as `j ∉ Q → a j = 0`),
2. `‖a j‖ ≤ (#Q)^(-1 / p)` for all `j : Fin n → ℤ`,
3. `∑ j ∈ Q, j^β * a j = 0` for all multi-indices `β : Fin n → ℕ` with `∑ l, β l ≤ d_p`. -/
structure IsDiscreteAtom {n : ℕ} (p : ℝ) (k₀ : Fin n → ℤ) (m : ℕ)
    (a : (Fin n → ℤ) → ℂ) : Prop where
  /-- Support containment `supp a ⊆ discreteSymmCube k₀ m`. -/
  eq_zero_of_notMem : ∀ j, j ∉ discreteSymmCube k₀ m → a j = 0
  /-- `ℓ^∞` size condition `‖a j‖ ≤ (#Q)^(-1 / p)` for all `j : Fin n → ℤ`. -/
  norm_le_card : ∀ j, ‖a j‖ ≤ ((discreteSymmCube k₀ m).card : ℝ) ^ (-(1 / p))
  /-- Moment vanishing `∑ j ∈ Q, j^β * a j = 0` for total degree `|β| ≤ ⌊n (p⁻¹ - 1)⌋`. -/
  moment_eq_zero :
    ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ discreteAtomOrder n p →
      ∑ j ∈ discreteSymmCube k₀ m, latticeMultiPow j β * a j = 0

/-- Definitional characterization of `IsDiscreteAtom`. -/
theorem isDiscreteAtom_iff {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ}
    {a : (Fin n → ℤ) → ℂ} :
    IsDiscreteAtom p k₀ m a ↔
      (∀ j, j ∉ discreteSymmCube k₀ m → a j = 0) ∧
      (∀ j, ‖a j‖ ≤ ((discreteSymmCube k₀ m).card : ℝ) ^ (-(1 / p))) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ discreteAtomOrder n p →
        ∑ j ∈ discreteSymmCube k₀ m, latticeMultiPow j β * a j = 0) :=
  ⟨fun h ↦ ⟨h.eq_zero_of_notMem, h.norm_le_card, h.moment_eq_zero⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem isDiscreteAtom_def {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ}
    {a : (Fin n → ℤ) → ℂ} :
    IsDiscreteAtom p k₀ m a ↔
      (∀ j, j ∉ discreteSymmCube k₀ m → a j = 0) ∧
      (∀ j, ‖a j‖ ≤ ((discreteSymmCube k₀ m).card : ℝ) ^ (-(1 / p))) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ discreteAtomOrder n p →
        ∑ j ∈ discreteSymmCube k₀ m, latticeMultiPow j β * a j = 0) :=
  isDiscreteAtom_iff

@[simp]
theorem isDiscreteAtom_zero {n : ℕ} (p : ℝ) (k₀ : Fin n → ℤ) (m : ℕ) :
    IsDiscreteAtom p k₀ m (0 : (Fin n → ℤ) → ℂ) where
  eq_zero_of_notMem _ _ := rfl
  norm_le_card _ := by
    simp only [Pi.zero_apply, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  moment_eq_zero _ _ := by simp

theorem IsDiscreteAtom.support_subset {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) :
    Function.support a ⊆ (discreteSymmCube k₀ m : Set (Fin n → ℤ)) := fun j hj ↦ by
  by_contra hnot
  exact hj (ha.eq_zero_of_notMem j hnot)

theorem IsDiscreteAtom.norm_le {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) (j : Fin n → ℤ) :
    ‖a j‖ ≤ ((discreteSymmCube k₀ m).card : ℝ) ^ (-(1 / p)) :=
  ha.norm_le_card j

/-- Scaling by a scalar of norm `≤ 1` preserves `IsDiscreteAtom`. -/
theorem IsDiscreteAtom.smul_of_norm_le_one {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsDiscreteAtom p k₀ m (c • a) where
  eq_zero_of_notMem j hj := by simp [ha.eq_zero_of_notMem j hj]
  norm_le_card j := by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (ha.norm_le_card j)
  moment_eq_zero β hβ := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
      ha.moment_eq_zero β hβ, mul_zero]

/-- Finitary summability of `a` for any discrete `(p, ∞, d_p)`-atom. -/
theorem IsDiscreteAtom.summable {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) : Summable a :=
  summable_of_ne_finset_zero (s := discreteSymmCube k₀ m) ha.eq_zero_of_notMem

/-- Finitary summability of `j ↦ ‖a j‖ ^ r` for any discrete atom and `r ≠ 0`. -/
theorem IsDiscreteAtom.summable_norm_rpow {n : ℕ} {p r : ℝ} (hr : r ≠ 0) {k₀ : Fin n → ℤ}
    {m : ℕ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) :
    Summable fun j ↦ ‖a j‖ ^ r :=
  summable_of_ne_finset_zero (s := discreteSymmCube k₀ m) fun j hj ↦ by
    simp [ha.eq_zero_of_notMem j hj, Real.zero_rpow hr]

/-- Total moment bound `∑ j, ‖a j‖ ^ r ≤ (#Q)^(1 - r / p)` for any `r > 0`. -/
theorem IsDiscreteAtom.tsum_norm_rpow_le {n : ℕ} {p r : ℝ} (hr : 0 < r)
    {k₀ : Fin n → ℤ} {m : ℕ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) :
    ∑' j : Fin n → ℤ, ‖a j‖ ^ r ≤ ((discreteSymmCube k₀ m).card : ℝ) ^ (1 - r / p) := by
  rw [tsum_eq_sum (s := discreteSymmCube k₀ m) fun j hj ↦ by
    simp [ha.eq_zero_of_notMem j hj, Real.zero_rpow hr.ne']]
  have hcard : (0 : ℝ) < ((discreteSymmCube k₀ m).card : ℝ) := by
    exact_mod_cast (discreteSymmCube_nonempty k₀ m).card_pos
  calc
    ∑ j ∈ discreteSymmCube k₀ m, ‖a j‖ ^ r
      ≤ ∑ _j ∈ discreteSymmCube k₀ m, (((discreteSymmCube k₀ m).card : ℝ) ^ (-(1 / p))) ^ r := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact Real.rpow_le_rpow (norm_nonneg _) (ha.norm_le_card j) hr.le
    _ = ((discreteSymmCube k₀ m).card : ℝ) *
          (((discreteSymmCube k₀ m).card : ℝ) ^ (-(1 / p))) ^ r := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((discreteSymmCube k₀ m).card : ℝ) ^ (1 - r / p) := by
        rw [← Real.rpow_mul hcard.le]
        conv_lhs =>
          arg 1
          rw [← Real.rpow_one ((discreteSymmCube k₀ m).card : ℝ)]
        rw [← Real.rpow_add hcard]
        congr 1
        ring

end DiscreteAtoms

/-! ### 2. Polynomial Moment Annihilation and Multivariate Lattice Polynomials -/

section MomentAnnihilation

/-- Every discrete `(p, ∞, d_p)`-atom has total sum `∑ j ∈ Q, a j = 0`. -/
theorem IsDiscreteAtom.sum_eq_zero {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) :
    ∑ j ∈ discreteSymmCube k₀ m, a j = 0 := by
  have h0 := ha.moment_eq_zero 0 (by simp)
  simpa using h0

/-- A discrete `(p, ∞, d_p)`-atom annihilates any linear-combination power
`j ↦ (c₀ + ∑ l, c_l * j_l)^d` of degree `d ≤ d_p`. -/
theorem IsDiscreteAtom.sum_affine_pow_eq_zero {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) (c₀ : ℂ) (c : Fin n → ℂ) :
    ∀ d : ℕ, d ≤ discreteAtomOrder n p →
      ∑ j ∈ discreteSymmCube k₀ m, (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) ^ d * a j = 0 := by
  suffices hgen :
      ∀ d : ℕ, ∀ β₀ : Fin n → ℕ, (∑ l : Fin n, β₀ l) + d ≤ discreteAtomOrder n p →
        ∑ j ∈ discreteSymmCube k₀ m,
          latticeMultiPow j β₀ * (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) ^ d * a j = 0 by
    intro d hd
    have h0 := hgen d 0 (by simpa using hd)
    simpa using h0
  intro d
  induction d with
  | zero =>
    intro β₀ hβ₀
    simp only [Nat.add_zero] at hβ₀
    simpa using ha.moment_eq_zero β₀ hβ₀
  | succ d ih =>
    intro β₀ hβ₀
    have hpow : ∀ j : Fin n → ℤ,
        latticeMultiPow j β₀ * (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) ^ (d + 1) * a j =
          c₀ * (latticeMultiPow j β₀ * (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) ^ d * a j) +
            ∑ l : Fin n, c l *
              (latticeMultiPow j (β₀ + Function.update (0 : Fin n → ℕ) l 1) *
                (c₀ + ∑ i : Fin n, c i * (j i : ℂ)) ^ d * a j) := by
      intro j
      rw [pow_succ']
      have hupd : ∀ l : Fin n,
          latticeMultiPow j (β₀ + Function.update (0 : Fin n → ℕ) l 1) =
            latticeMultiPow j β₀ * (j l : ℂ) := fun l ↦ by
        rw [latticeMultiPow_add_exp, latticeMultiPow_single_exp, pow_one]
      simp_rw [hupd]
      calc
        latticeMultiPow j β₀ *
            ((c₀ + ∑ l : Fin n, c l * (j l : ℂ)) * (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) ^ d) *
            a j
          = (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) *
              (latticeMultiPow j β₀ * (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) ^ d * a j) := by
            ring
        _ = c₀ * (latticeMultiPow j β₀ * (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) ^ d * a j) +
              (∑ l : Fin n, c l * (j l : ℂ)) *
                (latticeMultiPow j β₀ * (c₀ + ∑ i : Fin n, c i * (j i : ℂ)) ^ d * a j) := by
            rw [add_mul]
        _ = c₀ * (latticeMultiPow j β₀ * (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) ^ d * a j) +
              ∑ l : Fin n, c l *
                (latticeMultiPow j β₀ * (j l : ℂ) *
                  (c₀ + ∑ i : Fin n, c i * (j i : ℂ)) ^ d * a j) := by
            rw [Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
    simp_rw [hpow, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc0 :
        ∑ j ∈ discreteSymmCube k₀ m,
          latticeMultiPow j β₀ * (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) ^ d * a j = 0 :=
      ih β₀ (by omega)
    have hcoord : ∀ l : Fin n,
        ∑ j ∈ discreteSymmCube k₀ m,
          latticeMultiPow j (β₀ + Function.update (0 : Fin n → ℕ) l 1) *
            (c₀ + ∑ i : Fin n, c i * (j i : ℂ)) ^ d * a j = 0 := fun l ↦ by
      refine ih (β₀ + Function.update (0 : Fin n → ℕ) l 1) ?_
      have hsum_upd :
          ∑ i : Fin n, (β₀ + Function.update (0 : Fin n → ℕ) l 1) i = (∑ i : Fin n, β₀ i) + 1 := by
        simp_rw [Pi.add_apply, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin n, Function.update (0 : Fin n → ℕ) l 1 i = 1 := by
          rw [Finset.sum_eq_single l]
          · simp
          · intro i _ hi; simp [hi]
          · intro hl; exact False.elim (hl (Finset.mem_univ l))
        rw [h1]
      omega
    rw [hc0, mul_zero, zero_add]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.mul_sum, hcoord l, mul_zero]

/-- A discrete `(p, ∞, d_p)`-atom annihilates every complex-valued polynomial along the linear
coordinate form `j ↦ c₀ + ∑ l, c_l j_l` of degree `≤ d_p`. -/
theorem IsDiscreteAtom.sum_poly_eval_affine_eq_zero {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) (q : Polynomial ℂ)
    (hq : q.natDegree ≤ discreteAtomOrder n p) (c₀ : ℂ) (c : Fin n → ℂ) :
    ∑ j ∈ discreteSymmCube k₀ m, q.eval (c₀ + ∑ l : Fin n, c l * (j l : ℂ)) * a j = 0 := by
  have hpoly : ∀ t : ℂ, q.eval t = ∑ d ∈ Finset.range (q.natDegree + 1), q.coeff d * t ^ d := by
    intro t
    rw [Polynomial.eval_eq_sum_range]
  simp_rw [hpoly, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Finset.mem_range] at hd
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [ha.sum_affine_pow_eq_zero c₀ c d (by omega), mul_zero]

/-- Real-valued scalar polynomial form annihilated by a discrete `(p, ∞, d_p)`-atom along the
inner product `j ↦ ⟨j - k₀, i - k₀⟩` or `j ↦ ⟨i - k₀, j - k₀⟩`. -/
theorem IsDiscreteAtom.sum_real_poly_eval_affine_eq_zero {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ}
    {m : ℕ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) (q : Polynomial ℝ)
    (hq : q.natDegree ≤ discreteAtomOrder n p) (c₀ : ℝ) (c : Fin n → ℝ) :
    ∑ j ∈ discreteSymmCube k₀ m,
      ((q.eval (c₀ + ∑ l : Fin n, c l * (j l : ℝ)) : ℝ) : ℂ) * a j = 0 := by
  have hqC := ha.sum_poly_eval_affine_eq_zero (q.map (algebraMap ℝ ℂ))
    ((Polynomial.natDegree_map_le).trans hq) (c₀ : ℂ) (fun l ↦ (c l : ℂ))
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hqC
  have harg :
      (c₀ : ℂ) + ∑ l : Fin n, (c l : ℂ) * (j l : ℂ) =
        ((c₀ + ∑ l : Fin n, c l * (j l : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [harg, Polynomial.eval_map, ← Complex.coe_algebraMap]
  have hev := Polynomial.hom_eval₂ q (RingHom.id ℝ) (algebraMap ℝ ℂ)
    (c₀ + ∑ l : Fin n, c l * (j l : ℝ))
  rw [RingHom.comp_id, Polynomial.eval₂_id] at hev
  rw [hev]

/-- Multivariate lattice polynomials on `ℤ^n` (`Fin n → ℤ`) with complex values and total
degree at most `d`, generated by constants, coordinate projections `j ↦ (j l : ℂ)` (when
`1 ≤ d`), addition, complex scalar multiplication, and graded multiplication. -/
inductive IsLatticePolyOfDeg {n : ℕ} : ℕ → ((Fin n → ℤ) → ℂ) → Prop where
  /-- Constant lattice functions have degree at most `d` for every `d : ℕ`. -/
  | const {d : ℕ} (c : ℂ) : IsLatticePolyOfDeg d (fun _ ↦ c)
  /-- Coordinate projections `j ↦ (j l : ℂ)` have degree at most `d` whenever `1 ≤ d`. -/
  | coord {d : ℕ} (l : Fin n) (hd : 1 ≤ d) : IsLatticePolyOfDeg d (fun j ↦ (j l : ℂ))
  /-- Closure under pointwise addition at fixed degree bound `d`. -/
  | add {d : ℕ} {P₁ P₂ : (Fin n → ℤ) → ℂ} :
      IsLatticePolyOfDeg d P₁ → IsLatticePolyOfDeg d P₂ → IsLatticePolyOfDeg d (P₁ + P₂)
  /-- Closure under complex scalar multiplication at fixed degree bound `d`. -/
  | smul {d : ℕ} (c : ℂ) {P : (Fin n → ℤ) → ℂ} :
      IsLatticePolyOfDeg d P → IsLatticePolyOfDeg d (c • P)
  /-- Graded closure under pointwise multiplication when `d₁ + d₂ ≤ d`. -/
  | mul {d d₁ d₂ : ℕ} {P₁ P₂ : (Fin n → ℤ) → ℂ} (hd : d₁ + d₂ ≤ d) :
      IsLatticePolyOfDeg d₁ P₁ → IsLatticePolyOfDeg d₂ P₂ → IsLatticePolyOfDeg d (P₁ * P₂)

/-- Monotonicity of `IsLatticePolyOfDeg` in the degree bound `d`. -/
theorem isLatticePolyOfDeg_mono {n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {P : (Fin n → ℤ) → ℂ}
    (hP : IsLatticePolyOfDeg d₁ P) : IsLatticePolyOfDeg d₂ P := by
  have hmul : P * (fun _ : Fin n → ℤ ↦ (1 : ℂ)) = P := by ext j; simp
  simpa [hmul] using IsLatticePolyOfDeg.mul (by omega : d₁ + 0 ≤ d₂) hP (IsLatticePolyOfDeg.const 1)

@[simp]
theorem isLatticePolyOfDeg_zero {n d : ℕ} : IsLatticePolyOfDeg d (0 : (Fin n → ℤ) → ℂ) :=
  IsLatticePolyOfDeg.const 0

@[simp]
theorem isLatticePolyOfDeg_one {n d : ℕ} : IsLatticePolyOfDeg d (1 : (Fin n → ℤ) → ℂ) :=
  IsLatticePolyOfDeg.const 1

/-- Negation preserves `IsLatticePolyOfDeg d`. -/
theorem isLatticePolyOfDeg_neg {n d : ℕ} {P : (Fin n → ℤ) → ℂ}
    (hP : IsLatticePolyOfDeg d P) : IsLatticePolyOfDeg d (-P) := by
  have hneg : -P = (-1 : ℂ) • P := by ext j; simp
  rw [hneg]
  exact IsLatticePolyOfDeg.smul (-1) hP

/-- Subtraction preserves `IsLatticePolyOfDeg d`. -/
theorem isLatticePolyOfDeg_sub {n d : ℕ} {P₁ P₂ : (Fin n → ℤ) → ℂ}
    (h₁ : IsLatticePolyOfDeg d P₁) (h₂ : IsLatticePolyOfDeg d P₂) :
    IsLatticePolyOfDeg d (P₁ - P₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add (isLatticePolyOfDeg_neg h₂)

/-- Finite sums preserve `IsLatticePolyOfDeg d`. -/
theorem isLatticePolyOfDeg_sum {n d : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin n → ℤ) → ℂ} (hF : ∀ i ∈ s, IsLatticePolyOfDeg d (F i)) :
    IsLatticePolyOfDeg d (fun j ↦ ∑ i ∈ s, F i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isLatticePolyOfDeg_zero
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))

/-- Finite products satisfy the additive degree bound under `IsLatticePolyOfDeg`. -/
theorem isLatticePolyOfDeg_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    {deg : ι → ℕ} {F : ι → (Fin n → ℤ) → ℂ}
    (hF : ∀ i ∈ s, IsLatticePolyOfDeg (deg i) (F i)) :
    IsLatticePolyOfDeg (∑ i ∈ s, deg i) (fun j ↦ ∏ i ∈ s, F i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact isLatticePolyOfDeg_one
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact IsLatticePolyOfDeg.mul le_rfl (hF i (Finset.mem_insert_self i s))
      (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))

/-- Natural-number powers satisfy `IsLatticePolyOfDeg (k * d) (P ^ k)`. -/
theorem isLatticePolyOfDeg_pow {n d : ℕ} {P : (Fin n → ℤ) → ℂ}
    (hP : IsLatticePolyOfDeg d P) (k : ℕ) :
    IsLatticePolyOfDeg (k * d) (P ^ k) := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    exact isLatticePolyOfDeg_one
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact IsLatticePolyOfDeg.mul le_rfl ih hP

/-- Every multi-index monomial `j ↦ latticeMultiPow j β` of total degree `∑ l, β l ≤ d` satisfies
`IsLatticePolyOfDeg d`. -/
theorem isLatticePolyOfDeg_latticeMultiPow {n d : ℕ} (β : Fin n → ℕ)
    (hβ : ∑ l : Fin n, β l ≤ d) :
    IsLatticePolyOfDeg d (fun j ↦ latticeMultiPow j β) := by
  refine isLatticePolyOfDeg_mono hβ ?_
  simp_rw [latticeMultiPow_def]
  refine isLatticePolyOfDeg_prod Finset.univ fun l _ ↦ ?_
  have hpow : (fun j : Fin n → ℤ ↦ (j l : ℂ) ^ β l) =
      (fun j : Fin n → ℤ ↦ (j l : ℂ)) ^ β l := rfl
  rw [hpow]
  simpa using isLatticePolyOfDeg_pow (IsLatticePolyOfDeg.coord l le_rfl) (β l)

/-- Any `P` satisfying `IsLatticePolyOfDeg d P` is a finite complex linear combination of
multi-index monomials `latticeMultiPow · β` of total degree `∑ l, β l ≤ d`. -/
theorem IsLatticePolyOfDeg.exists_finset_coeff {n d : ℕ} {P : (Fin n → ℤ) → ℂ}
    (hP : IsLatticePolyOfDeg d P) :
    ∃ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ),
      (∀ β ∈ s, ∑ l : Fin n, β l ≤ d) ∧
      P = fun j ↦ ∑ β ∈ s, c β * latticeMultiPow j β := by
  classical
  induction hP with
  | @const d c₀ =>
    refine ⟨{0}, fun _ ↦ c₀, fun β hβ ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hβ
      subst hβ
      simp
    · ext j
      simp
  | @coord d l hd =>
    refine ⟨{Function.update (0 : Fin n → ℕ) l 1}, fun _ ↦ 1, fun β hβ ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hβ
      subst hβ
      rw [Finset.sum_eq_single l]
      · simpa using hd
      · intro i _ hi
        simp [hi]
      · intro hl
        exact False.elim (hl (Finset.mem_univ l))
    · ext j
      simp
  | @add d P₁ P₂ h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, c₁, hd₁, rfl⟩
    rcases ih₂ with ⟨s₂, c₂, hd₂, rfl⟩
    refine ⟨s₁ ∪ s₂, fun β ↦ (if β ∈ s₁ then c₁ β else 0) + (if β ∈ s₂ then c₂ β else 0),
      fun β hβ ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hβ with hβ₁ | hβ₂
      · exact hd₁ β hβ₁
      · exact hd₂ β hβ₂
    · ext j
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_mem]
      rw [Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
  | @smul d c₀ P hP ih =>
    rcases ih with ⟨s, c, hd, rfl⟩
    refine ⟨s, fun β ↦ c₀ * c β, hd, ?_⟩
    ext j
    simp [Finset.mul_sum, mul_assoc]
  | @mul d d₁ d₂ P₁ P₂ hd h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, c₁, hd₁, rfl⟩
    rcases ih₂ with ⟨s₂, c₂, hd₂, rfl⟩
    refine ⟨(s₁ ×ˢ s₂).image (fun p ↦ p.1 + p.2),
      fun β ↦ ∑ p ∈ (s₁ ×ˢ s₂).filter (fun p ↦ p.1 + p.2 = β), c₁ p.1 * c₂ p.2,
      fun β hβ ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hβ with ⟨p, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
      have hsum : ∑ l : Fin n, (p.1 + p.2) l = (∑ l : Fin n, p.1 l) + (∑ l : Fin n, p.2 l) := by
        simp [Finset.sum_add_distrib]
      rw [hsum]
      exact (Nat.add_le_add (hd₁ p.1 hp₁) (hd₂ p.2 hp₂)).trans hd
    · ext j
      simp only [Pi.mul_apply]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hprod :
          ∑ p ∈ s₁ ×ˢ s₂, (c₁ p.1 * latticeMultiPow j p.1) * (c₂ p.2 * latticeMultiPow j p.2) =
            ∑ p ∈ s₁ ×ˢ s₂, (c₁ p.1 * c₂ p.2) * latticeMultiPow j (p.1 + p.2) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [latticeMultiPow_add_exp]
        ring
      rw [hprod]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := s₁ ×ˢ s₂) (t := (s₁ ×ˢ s₂).image (fun p ↦ p.1 + p.2))
        (g := fun p ↦ p.1 + p.2) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
        (fun p ↦ (c₁ p.1 * c₂ p.2) * latticeMultiPow j (p.1 + p.2))
      rw [← hfib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_eq : p.1 + p.2 = β := (Finset.mem_filter.mp hp).2
      rw [hp_eq]

/-- Characterization of `IsLatticePolyOfDeg d P` as finite complex linear combinations of
multi-index monomials `latticeMultiPow · β` of total degree `∑ l, β l ≤ d`. -/
theorem isLatticePolyOfDeg_iff {n d : ℕ} {P : (Fin n → ℤ) → ℂ} :
    IsLatticePolyOfDeg d P ↔
      ∃ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ),
        (∀ β ∈ s, ∑ l : Fin n, β l ≤ d) ∧
        P = fun j ↦ ∑ β ∈ s, c β * latticeMultiPow j β := by
  refine ⟨fun h ↦ h.exists_finset_coeff, ?_⟩
  rintro ⟨s, c, hdeg, rfl⟩
  exact isLatticePolyOfDeg_sum s fun β hβ ↦
    IsLatticePolyOfDeg.smul (c β) (isLatticePolyOfDeg_latticeMultiPow β (hdeg β hβ))

/-- Definitional characterization of `IsLatticePolyOfDeg`. -/
theorem isLatticePolyOfDeg_def {n d : ℕ} {P : (Fin n → ℤ) → ℂ} :
    IsLatticePolyOfDeg d P ↔
      ∃ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ),
        (∀ β ∈ s, ∑ l : Fin n, β l ≤ d) ∧
        P = fun j ↦ ∑ β ∈ s, c β * latticeMultiPow j β :=
  isLatticePolyOfDeg_iff

/-- Addition of real-valued lattice polynomials lifts to `IsLatticePolyOfDeg d`. -/
theorem isLatticePolyOfDeg_ofReal_add {n d : ℕ} {f g : (Fin n → ℤ) → ℝ}
    (hf : IsLatticePolyOfDeg d (fun j ↦ (f j : ℂ)))
    (hg : IsLatticePolyOfDeg d (fun j ↦ (g j : ℂ))) :
    IsLatticePolyOfDeg d (fun j ↦ ((f j + g j : ℝ) : ℂ)) := by
  have heq : (fun j ↦ ((f j + g j : ℝ) : ℂ)) =
      (fun j ↦ (f j : ℂ)) + (fun j ↦ (g j : ℂ)) := by
    ext j
    simp [Complex.ofReal_add]
  rw [heq]
  exact hf.add hg

/-- Negation of a real-valued lattice polynomial lifts to `IsLatticePolyOfDeg d`. -/
theorem isLatticePolyOfDeg_ofReal_neg {n d : ℕ} {f : (Fin n → ℤ) → ℝ}
    (hf : IsLatticePolyOfDeg d (fun j ↦ (f j : ℂ))) :
    IsLatticePolyOfDeg d (fun j ↦ ((-f j : ℝ) : ℂ)) := by
  have heq : (fun j ↦ ((-f j : ℝ) : ℂ)) = -(fun j ↦ (f j : ℂ)) := by
    ext j
    simp [Complex.ofReal_neg]
  rw [heq]
  exact isLatticePolyOfDeg_neg hf

/-- Subtraction of real-valued lattice polynomials lifts to `IsLatticePolyOfDeg d`. -/
theorem isLatticePolyOfDeg_ofReal_sub {n d : ℕ} {f g : (Fin n → ℤ) → ℝ}
    (hf : IsLatticePolyOfDeg d (fun j ↦ (f j : ℂ)))
    (hg : IsLatticePolyOfDeg d (fun j ↦ (g j : ℂ))) :
    IsLatticePolyOfDeg d (fun j ↦ ((f j - g j : ℝ) : ℂ)) := by
  have heq : (fun j ↦ ((f j - g j : ℝ) : ℂ)) =
      (fun j ↦ (f j : ℂ)) - (fun j ↦ (g j : ℂ)) := by
    ext j
    simp [Complex.ofReal_sub]
  rw [heq]
  exact isLatticePolyOfDeg_sub hf hg

/-- Real scalar multiplication of a real-valued lattice polynomial lifts to `IsLatticePolyOfDeg`.
-/
theorem isLatticePolyOfDeg_ofReal_smul {n d : ℕ} (r : ℝ) {f : (Fin n → ℤ) → ℝ}
    (hf : IsLatticePolyOfDeg d (fun j ↦ (f j : ℂ))) :
    IsLatticePolyOfDeg d (fun j ↦ ((r * f j : ℝ) : ℂ)) := by
  have heq : (fun j ↦ ((r * f j : ℝ) : ℂ)) = (r : ℂ) • (fun j ↦ (f j : ℂ)) := by
    ext j
    simp [Complex.ofReal_mul]
  rw [heq]
  exact IsLatticePolyOfDeg.smul (r : ℂ) hf

/-- Multiplication of real-valued lattice polynomials lifts to `IsLatticePolyOfDeg`. -/
theorem isLatticePolyOfDeg_ofReal_mul {n d d₁ d₂ : ℕ} (hd : d₁ + d₂ ≤ d)
    {f g : (Fin n → ℤ) → ℝ}
    (hf : IsLatticePolyOfDeg d₁ (fun j ↦ (f j : ℂ)))
    (hg : IsLatticePolyOfDeg d₂ (fun j ↦ (g j : ℂ))) :
    IsLatticePolyOfDeg d (fun j ↦ ((f j * g j : ℝ) : ℂ)) := by
  have heq : (fun j ↦ ((f j * g j : ℝ) : ℂ)) =
      (fun j ↦ (f j : ℂ)) * (fun j ↦ (g j : ℂ)) := by
    ext j
    simp [Complex.ofReal_mul]
  rw [heq]
  exact IsLatticePolyOfDeg.mul hd hf hg

/-- Finite sums of real-valued lattice polynomials lift to `IsLatticePolyOfDeg d`. -/
theorem isLatticePolyOfDeg_ofReal_sum {n d : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin n → ℤ) → ℝ}
    (hF : ∀ i ∈ s, IsLatticePolyOfDeg d (fun j ↦ (F i j : ℂ))) :
    IsLatticePolyOfDeg d (fun j ↦ ((∑ i ∈ s, F i j : ℝ) : ℂ)) := by
  simpa [Complex.ofReal_sum] using isLatticePolyOfDeg_sum s hF

/-- Natural-number powers of real-valued lattice polynomials lift to `IsLatticePolyOfDeg`. -/
theorem isLatticePolyOfDeg_ofReal_pow {n d : ℕ} {f : (Fin n → ℤ) → ℝ}
    (hf : IsLatticePolyOfDeg d (fun j ↦ (f j : ℂ))) (k : ℕ) :
    IsLatticePolyOfDeg (k * d) (fun j ↦ ((f j ^ k : ℝ) : ℂ)) := by
  have heq : (fun j ↦ ((f j ^ k : ℝ) : ℂ)) = (fun j ↦ (f j : ℂ)) ^ k := by
    ext j
    simp [Complex.ofReal_pow]
  rw [heq]
  exact isLatticePolyOfDeg_pow hf k

/-- Any real-valued finite linear combination of lattice monomials of total degree `≤ d`
lifts to `IsLatticePolyOfDeg d`. -/
theorem isLatticePolyOfDeg_ofReal {n d : ℕ} {f : (Fin n → ℤ) → ℝ}
    (hf : ∃ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℝ),
      (∀ β ∈ s, ∑ l : Fin n, β l ≤ d) ∧
      f = fun j ↦ ∑ β ∈ s, c β * ∏ l : Fin n, (j l : ℝ) ^ β l) :
    IsLatticePolyOfDeg d (fun j ↦ (f j : ℂ)) := by
  rcases hf with ⟨s, c, hdeg, rfl⟩
  rw [isLatticePolyOfDeg_iff]
  refine ⟨s, fun β ↦ (c β : ℂ), hdeg, ?_⟩
  ext j
  simp [latticeMultiPow_def]

/-- Univariate complex polynomial composition preserves `IsLatticePolyOfDeg`. -/
theorem isLatticePolyOfDeg_poly_eval {n d d₁ : ℕ} (q : Polynomial ℂ)
    {P : (Fin n → ℤ) → ℂ} (hP : IsLatticePolyOfDeg d₁ P) (hq : q.natDegree * d₁ ≤ d) :
    IsLatticePolyOfDeg d (fun j ↦ q.eval (P j)) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  refine isLatticePolyOfDeg_sum (Finset.range (q.natDegree + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  refine IsLatticePolyOfDeg.smul (q.coeff k) ?_
  exact isLatticePolyOfDeg_mono ((Nat.mul_le_mul_right d₁ (Nat.le_of_lt_succ hk)).trans hq)
    (isLatticePolyOfDeg_pow hP k)

/-- Univariate real polynomial composition lifts to `IsLatticePolyOfDeg`. -/
theorem isLatticePolyOfDeg_real_poly_eval {n d d₁ : ℕ} (q : Polynomial ℝ)
    {f : (Fin n → ℤ) → ℝ} (hf : IsLatticePolyOfDeg d₁ (fun j ↦ (f j : ℂ)))
    (hq : q.natDegree * d₁ ≤ d) :
    IsLatticePolyOfDeg d (fun j ↦ ((q.eval (f j) : ℝ) : ℂ)) := by
  have hqC := isLatticePolyOfDeg_poly_eval (q.map (algebraMap ℝ ℂ)) hf
    ((Nat.mul_le_mul_right d₁ Polynomial.natDegree_map_le).trans hq)
  convert hqC using 2 with j
  rw [Polynomial.eval_map, ← Complex.coe_algebraMap]
  have hev := Polynomial.hom_eval₂ q (RingHom.id ℝ) (algebraMap ℝ ℂ) (f j)
  rw [RingHom.comp_id, Polynomial.eval₂_id] at hev
  exact hev

/-- The linear inner product `j ↦ ((∑ l, (j l : ℝ) * y l : ℝ) : ℂ)` satisfies
`IsLatticePolyOfDeg d` whenever `1 ≤ d`. -/
theorem isLatticePolyOfDeg_inner {n d : ℕ} (hd : 1 ≤ d) (y : Fin n → ℝ) :
    IsLatticePolyOfDeg d (fun j : Fin n → ℤ ↦ ((∑ l : Fin n, (j l : ℝ) * y l : ℝ) : ℂ)) := by
  refine isLatticePolyOfDeg_ofReal_sum Finset.univ fun l _ ↦ ?_
  have heq : (fun j : Fin n → ℤ ↦ (((j l : ℝ) * y l : ℝ) : ℂ)) =
      (y l : ℂ) • (fun j : Fin n → ℤ ↦ (j l : ℂ)) := by
    ext j
    simp [Complex.ofReal_mul, mul_comm]
  rw [heq]
  exact IsLatticePolyOfDeg.smul (y l : ℂ) (IsLatticePolyOfDeg.coord l hd)

/-- The shifted squared Euclidean norm `j ↦ ((∑ l, ((j l : ℝ) - y l) ^ 2 : ℝ) : ℂ)` satisfies
`IsLatticePolyOfDeg d` whenever `2 ≤ d`. -/
theorem isLatticePolyOfDeg_normSq_real {n d : ℕ} (hd : 2 ≤ d) (y : Fin n → ℝ) :
    IsLatticePolyOfDeg d
      (fun j : Fin n → ℤ ↦ ((∑ l : Fin n, ((j l : ℝ) - y l) ^ 2 : ℝ) : ℂ)) := by
  refine isLatticePolyOfDeg_ofReal_sum Finset.univ fun l _ ↦ ?_
  refine isLatticePolyOfDeg_mono hd ?_
  have hlin : IsLatticePolyOfDeg 1 (fun j : Fin n → ℤ ↦ (((j l : ℝ) - y l : ℝ) : ℂ)) :=
    isLatticePolyOfDeg_ofReal_sub (IsLatticePolyOfDeg.coord l le_rfl)
      (IsLatticePolyOfDeg.const (y l : ℂ))
  simpa using isLatticePolyOfDeg_ofReal_pow hlin 2

/-- The lattice-centered squared Euclidean norm `j ↦ ((∑ l, ((j l - k₀ l : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)`
satisfies `IsLatticePolyOfDeg d` whenever `2 ≤ d`. -/
theorem isLatticePolyOfDeg_normSq {n d : ℕ} (hd : 2 ≤ d) (k₀ : Fin n → ℤ) :
    IsLatticePolyOfDeg d
      (fun j : Fin n → ℤ ↦ ((∑ l : Fin n, ((j l - k₀ l : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)) := by
  simpa using isLatticePolyOfDeg_normSq_real hd (fun l ↦ (k₀ l : ℝ))

/-- The squared Euclidean lattice norm `j ↦ (latticeNorm (j - k₀) ^ 2 : ℂ)` satisfies
`IsLatticePolyOfDeg d` whenever `2 ≤ d`. -/
theorem isLatticePolyOfDeg_latticeNorm_sq {n d : ℕ} (hd : 2 ≤ d) (k₀ : Fin n → ℤ) :
    IsLatticePolyOfDeg d (fun j : Fin n → ℤ ↦ (latticeNorm (j - k₀) ^ 2 : ℂ)) := by
  have h := isLatticePolyOfDeg_normSq hd k₀
  convert h using 2 with j
  rw [← Complex.ofReal_pow, latticeNorm_sq, PaperLib.Lattice.cast_latticeNormSq]
  simp

/-- A discrete `(p, ∞, d_p)`-atom annihilates every multivariate lattice polynomial of total
degree at most `d_p`. -/
theorem IsDiscreteAtom.sum_of_isLatticePolyOfDeg_eq_zero {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ}
    {m : ℕ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) {d : ℕ}
    {P : (Fin n → ℤ) → ℂ} (hP : IsLatticePolyOfDeg d P) (hd : d ≤ discreteAtomOrder n p) :
    ∑ j ∈ discreteSymmCube k₀ m, P j * a j = 0 := by
  obtain ⟨s, c, hdeg, rfl⟩ := hP.exists_finset_coeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [ha.moment_eq_zero β ((hdeg β hβ).trans hd), mul_zero]

end MomentAnnihilation

/-! ### 3. Concrete Discrete Atom (`n ≥ 1`, `n = 2`) and Polynomial Witnesses -/

section AtomWitnesses

/-- In any dimension `n ≥ 1`, the `(p, ∞, 0)`-atom on `Q = discreteSymmCube 0 1` (`p = 1` or any
`p ∈ (n/(n+1), 1]`, so `d_p = 0`) given by a dipole at `0` and `e₀` is nonzero and satisfies
`IsDiscreteAtom`. -/
theorem exists_nonzero_isDiscreteAtom_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ (a : (Fin n → ℤ) → ℂ), a ≠ 0 ∧ IsDiscreteAtom (1 : ℝ) (0 : Fin n → ℤ) 1 a := by
  let e0 : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : Fin n → ℤ ↦ f ⟨0, hn⟩) h
    simp [e0] at h0
  have he0_mem : e0 ∈ discreteSymmCube (0 : Fin n → ℤ) 1 := by
    rw [mem_discreteSymmCube_iff_abs]
    intro l
    by_cases hl : l = ⟨0, hn⟩
    · subst hl; simp [e0]
    · simp [e0, Pi.single_eq_of_ne hl]
  let w : ℝ := (1 : ℝ) / ((discreteSymmCube (0 : Fin n → ℤ) 1).card : ℝ)
  let a : (Fin n → ℤ) → ℂ := fun j ↦ if j = 0 then (w : ℂ) else if j = e0 then -(w : ℂ) else 0
  have hw_pos : 0 < w := by
    refine one_div_pos.mpr ?_
    exact_mod_cast (discreteSymmCube_nonempty (0 : Fin n → ℤ) 1).card_pos
  refine ⟨a, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun f : (Fin n → ℤ) → ℂ ↦ f 0) h
    simp only [a, ↓reduceIte, Pi.zero_apply, Complex.ofReal_eq_zero] at h0
    exact hw_pos.ne' h0
  · refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hne0 : j ≠ 0 := by rintro rfl; exact hj (self_mem_discreteSymmCube _ _)
      have hnee0 : j ≠ e0 := by rintro rfl; exact hj he0_mem
      simp only [a, hne0, hnee0, ↓reduceIte]
    · intro j
      have hcard_inv : w = ((discreteSymmCube (0 : Fin n → ℤ) 1).card : ℝ) ^ (-(1 / (1 : ℝ))) := by
        simp [w, Real.rpow_neg_one]
      rw [← hcard_inv]
      dsimp [a]
      split_ifs
      · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos]
      · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos]
      · simp [hw_pos.le]
    · intro β hβ
      have hord : discreteAtomOrder n (1 : ℝ) = 0 := by
        rw [discreteAtomOrder_def]
        simp
      have hβsum : ∑ l : Fin n, β l = 0 := by omega
      have hβzero : β = 0 := funext fun l ↦
        Finset.sum_eq_zero_iff.mp hβsum l (Finset.mem_univ l)
      subst hβzero
      simp only [latticeMultiPow_zero_exp, one_mul]
      have hsum :
          ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) 1, a j =
            a 0 + a e0 := by
        rw [← Finset.sum_subset (s₁ := {0, e0}) ?_ ?_]
        · rw [Finset.sum_pair he0_ne.symm]
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact self_mem_discreteSymmCube 0 1
          · exact he0_mem
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp only [a, hj.1, hj.2, ↓reduceIte]
      rw [hsum]
      simp [a, he0_ne]

/-- In dimension `n ≥ 2` with `p = 2 / 3` (`d_p = ⌊n / 2⌋ ≥ 1`), the second-difference
symmetric dipole on `discreteSymmCube 0 1` has vanishing `0`-th and `1`-st moments (`|β| ≤ 1`)
and gives a concrete nonzero atom whenever `n = 2` (`d_p = 1`). -/
theorem exists_nonzero_isDiscreteAtom_two :
    ∃ (a : (Fin 2 → ℤ) → ℂ), a ≠ 0 ∧ IsDiscreteAtom (2 / 3 : ℝ) (0 : Fin 2 → ℤ) 1 a := by
  let e0 : Fin 2 → ℤ := Pi.single 0 1
  let e1 : Fin 2 → ℤ := Pi.single 0 (-1)
  have he01 : e0 ≠ e1 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 → ℤ ↦ f 0) h
    simp [e0, e1] at h0
  have h0e0 : (0 : Fin 2 → ℤ) ≠ e0 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 → ℤ ↦ f 0) h
    simp [e0] at h0
  have h0e1 : (0 : Fin 2 → ℤ) ≠ e1 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 → ℤ ↦ f 0) h
    simp [e1] at h0
  have he0_mem : e0 ∈ discreteSymmCube (0 : Fin 2 → ℤ) 1 := by
    rw [mem_discreteSymmCube_iff_abs]
    intro l; fin_cases l <;> simp [e0]
  have he1_mem : e1 ∈ discreteSymmCube (0 : Fin 2 → ℤ) 1 := by
    rw [mem_discreteSymmCube_iff_abs]
    intro l; fin_cases l <;> simp [e1]
  have hcard : (discreteSymmCube (0 : Fin 2 → ℤ) 1).card = 9 := by
    simp [card_discreteSymmCube]
  let c : ℝ := (9 : ℝ) ^ (-(3 / 2 : ℝ))
  have hc_pos : 0 < c := by positivity
  let a : (Fin 2 → ℤ) → ℂ := fun j ↦
    if j = 0 then (c : ℂ) else if j = e0 then -(c / 2 : ℝ) else if j = e1 then -(c / 2 : ℝ) else 0
  refine ⟨a, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun f : (Fin 2 → ℤ) → ℂ ↦ f 0) h
    simp only [a, ↓reduceIte, Pi.zero_apply, Complex.ofReal_eq_zero] at h0
    exact hc_pos.ne' h0
  · refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hn0 : j ≠ 0 := by rintro rfl; exact hj (self_mem_discreteSymmCube _ _)
      have hne0 : j ≠ e0 := by rintro rfl; exact hj he0_mem
      have hne1 : j ≠ e1 := by rintro rfl; exact hj he1_mem
      simp only [a, hn0, hne0, hne1, ↓reduceIte]
    · intro j
      rw [hcard, show -(1 / (2 / 3 : ℝ)) = -(3 / 2 : ℝ) by norm_num]
      dsimp [a]
      split_ifs
      · simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
      · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_self hc_pos.le (by norm_num)
      · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_self hc_pos.le (by norm_num)
      · rw [norm_zero]
        exact hc_pos.le
    · intro β hβ
      have hord : discreteAtomOrder 2 (2 / 3 : ℝ) = 1 := by
        rw [discreteAtomOrder_def]
        norm_num
      rw [hord] at hβ
      have hsum :
          ∑ j ∈ discreteSymmCube (0 : Fin 2 → ℤ) 1, latticeMultiPow j β * a j =
            latticeMultiPow (0 : Fin 2 → ℤ) β * a 0 +
              latticeMultiPow e0 β * a e0 + latticeMultiPow e1 β * a e1 := by
        have hzero_out : ∀ j ∈ discreteSymmCube (0 : Fin 2 → ℤ) 1,
            j ∉ ({0, e0, e1} : Finset (Fin 2 → ℤ)) → latticeMultiPow j β * a j = 0 := by
          intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [a, hj.1, hj.2.1, hj.2.2]
        rw [← Finset.sum_subset (s₁ := {0, e0, e1}) ?_ hzero_out]
        · rw [Finset.sum_insert (by simp [h0e0, h0e1]), Finset.sum_insert (by simp [he01]),
            Finset.sum_singleton]
          ring
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact self_mem_discreteSymmCube 0 1
          · exact he0_mem
          · exact he1_mem
      rw [hsum]
      have hsum_fin : ∑ l : Fin 2, β l = β 0 + β 1 := Fin.sum_univ_two β
      have hβle : β 0 + β 1 ≤ 1 := hsum_fin ▸ hβ
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : β 0 ≤ 1) with h0 | h0 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : β 1 ≤ 1) with h1 | h1
      · simp [latticeMultiPow_def, Fin.prod_univ_two, h0, h1, a, h0e0.symm, h0e1.symm, he01.symm]
        ring
      · simp [latticeMultiPow_def, Fin.prod_univ_two, h0, h1, e0, e1]
      · have hm0 : latticeMultiPow (0 : Fin 2 → ℤ) β = 0 := by
          simp [latticeMultiPow_def, Fin.prod_univ_two, h0, h1]
        have hme0 : latticeMultiPow e0 β = 1 := by
          simp [latticeMultiPow_def, Fin.prod_univ_two, h0, h1, e0]
        have hme1 : latticeMultiPow e1 β = -1 := by
          simp [latticeMultiPow_def, Fin.prod_univ_two, h0, h1, e1]
        rw [hm0, hme0, hme1]
        simp only [a, h0e0.symm, h0e1.symm, he01.symm, ↓reduceIte]
        ring
      · omega

/-- Negative benchmark witness (`n ≥ 1`): the point mass `δ₀` is not a lattice polynomial of
any finite degree `d`. -/
theorem not_isLatticePolyOfDeg_single {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ¬ IsLatticePolyOfDeg d (fun j : Fin n → ℤ ↦ if j = 0 then (1 : ℂ) else 0) := by
  intro hP
  obtain ⟨s, c, _, heq⟩ := hP.exists_finset_coeff
  let i0 : Fin n := ⟨0, hn⟩
  let line : ℤ → (Fin n → ℤ) := fun t ↦ Pi.single i0 t
  let constFac : (Fin n → ℕ) → ℂ := fun β ↦
    ∏ l ∈ Finset.univ.erase i0, (0 : ℂ) ^ β l
  let q : Polynomial ℂ :=
    ∑ β ∈ s, Polynomial.C (c β * constFac β) * Polynomial.X ^ β i0
  have hline : ∀ t : ℤ, q.eval (t : ℂ) = if line t = 0 then (1 : ℂ) else 0 := by
    intro t
    have hpow : ∀ β : Fin n → ℕ,
        latticeMultiPow (line t) β = constFac β * (t : ℂ) ^ β i0 := by
      intro β
      rw [latticeMultiPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hrest :
          ∏ l ∈ Finset.univ.erase i0, ((line t l : ℤ) : ℂ) ^ β l = constFac β := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        simp [line, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl)]
      rw [hrest]
      simp [line, Pi.single_eq_same, mul_comm]
    have heval := congrFun heq (line t)
    dsimp only [q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    rw [heval]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hpow β]
    ring
  have hq0 : q.eval (0 : ℂ) = 1 := by
    have hline0 : line 0 = 0 := by simp [line]
    simpa [hline0] using hline 0
  have hroots : ∀ k : ℕ, q.IsRoot ((k + 1 : ℕ) : ℂ) := fun k ↦ by
    rw [Polynomial.IsRoot]
    have hne : line ((k + 1 : ℕ) : ℤ) ≠ 0 := by
      intro h
      have h0 := congrArg (fun f : Fin n → ℤ ↦ f i0) h
      simp [line, Pi.single_eq_same] at h0
      omega
    have hlk := hline ((k + 1 : ℕ) : ℤ)
    simp only [hne, ↓reduceIte] at hlk
    simpa using hlk
  have hq_zero : q = 0 := by
    by_contra hq_ne
    let S : Finset ℂ :=
      (Finset.range (q.natDegree + 1)).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ))
    have hS_card : S.card = q.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ (fun k₁ k₂ hk ↦ Nat.succ.inj (Nat.cast_injective hk)),
        Finset.card_range]
    have hsub : S ⊆ q.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hroots k))
    have hle : S.card ≤ q.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q))
    omega
  rw [hq_zero, Polynomial.eval_zero] at hq0
  exact zero_ne_one hq0

end AtomWitnesses

end MeasureTheory
