module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Positivity

/-!
# The Johnson Scheme: Slice Spaces, Incidence Operators, and Harmonic Decomposition

This file develops the elementary real Hilbert-space and algebraic-combinatorial theory of the
Johnson scheme on the $k$-element subsets of a finite ground set $\alpha$:

1. **Binomial, alternating-Vandermonde, and polynomial identities**: factorial/ratio identities for
   binomial coefficients cast to `ℝ`, powerset subset counting and alternating-sign cancellation,
   Newton binomial interpolation (`newton_choose_interp`), the alternating-Vandermonde sum
   (`altVandermonde`, `altVandermonde_eval`), the Beta-type polynomial functional (`betaEval`,
   `betaEval_X_pow`, `betaEval_one_sub_X_pow`), and the binomial polynomial identity
   `poly_choose_eq_one_sub_X`.
2. **Johnson slice spaces and incidence operators**: `Slice α j` and `Space α j` (the real
   Euclidean space $\mathbb{R}^{\binom{\alpha}{j}}$), general kernel operators (`kernelOp`), the
   downward inclusion operator `inclOp` ($W_{j, k}$), its adjoint upward inclusion operator
   `inclOpAdj` ($W_{j, k}^{\top}$), the disjointness incidence operator `disjOp` ($\overline{W}$),
   and Wilson's intersection-counting operator `disjPairOp` ($Q_{k, r}$), together with their
   adjointness and composition identities.
3. **Orthogonal harmonic decomposition**: inclusion subspaces `inclSubspace α k i` and mutually
   orthogonal harmonic subspaces `harmonicSubspace α k i`, orthogonal complements via
   `ker (inclOp i k)`, monotonicity, orthogonal decomposition (`exists_decomp_inclSubspace`,
   `exists_decomp_space`), explicit descriptions of levels $0$ and $1$
   (`mem_inclSubspace_zero_iff`, `mem_inclSubspace_one_iff`), the norm formula for the constant
   component (`norm_sq_harmonic_zero`), and the kernel characterization of `harmonicSubspace α k i`
   for `1 ≤ i` (`inclOpAdj_mem_harmonicSubspace_of_ker`, `mem_harmonicSubspace_succ_exists_ker`,
   `mem_harmonicSubspace_succ_iff`).
4. **Eigenvalues of `disjPairOp`**: factorization `disjPairOp_eq_inclOpAdj_comp_disjOp`, the
   intertwining formula `disjOp_comp_inclOpAdj_eq`, and the exact eigenvalue identity
   `disjPairOp_apply_of_mem_harmonicSubspace` on each harmonic subspace `harmonicSubspace α k i`.
5. **Non-vacuity witnesses**: explicit witnesses on `Fin 4` with `k = 2` demonstrating nontriviality
   of `harmonicSubspace (Fin 4) 2 1`, separation from `harmonicSubspace (Fin 4) 2 0`, and concrete
   eigenvalue evaluation of `disjPairOp`.

## Main declarations

- `Johnson.choose_cast_eq_div`, `Johnson.choose_add_one_ratio`, `Johnson.choose_succ_right_ratio`,
  `Johnson.choose_succ_left_ratio`, `Johnson.card_powersetCard_filter_subset`,
  `Johnson.sum_powerset_neg_one_pow`, `Johnson.newton_choose_interp`: binomial ratios, powerset
  counting, alternating sums, and Newton binomial interpolation.
- `Johnson.altVandermonde`, `Johnson.altVandermonde_eval`, `Johnson.betaEval`,
  `Johnson.betaEval_X_pow`, `Johnson.betaEval_one_sub_X_pow`, `Johnson.poly_choose_eq_one_sub_X`:
  alternating-Vandermonde evaluation and Beta-type polynomial identities.
- `Johnson.Slice`, `Johnson.Space`, `Johnson.inner_space_eq`, `Johnson.card_slice_filter_subset`,
  `Johnson.card_slice`: Johnson slice carrier, Euclidean inner product, and subset counts.
- `Johnson.kernelOp`, `Johnson.inclOp`, `Johnson.inclOpAdj`, `Johnson.disjOp`,
  `Johnson.disjPairOp`: incidence and intersection-counting linear operators on `Space α k`.
- `Johnson.inner_inclOp_eq_inner_inclOpAdj`, `Johnson.inclOp_comp_inclOp`,
  `Johnson.inclOpAdj_comp_inclOpAdj`, `Johnson.inclOpAdj_self_eq_id`, `Johnson.inclOp_self_eq_id`:
  adjointness and composition laws.
- `Johnson.inclSubspace`, `Johnson.harmonicSubspace`,
  `Johnson.orthogonal_inclSubspace_eq_ker_inclOp`, `Johnson.inclSubspace_mono`,
  `Johnson.inclSubspace_self`, `Johnson.ker_inclOp_mono`,
  `Johnson.harmonicSubspace_le_inclSubspace`, `Johnson.harmonicSubspace_orthogonal`,
  `Johnson.exists_decomp_inclSubspace`, `Johnson.exists_decomp_space`,
  `Johnson.norm_sq_eq_sum_of_decomp`, `Johnson.norm_sq_harmonic_zero`,
  `Johnson.mem_inclSubspace_zero_iff`, `Johnson.mem_inclSubspace_one_iff`,
  `Johnson.inclOpAdj_mem_harmonicSubspace_of_ker`, `Johnson.mem_harmonicSubspace_succ_exists_ker`,
  `Johnson.mem_harmonicSubspace_succ_iff`: orthogonal harmonic decomposition.
- `Johnson.disjPairOp_eq_inclOpAdj_comp_disjOp`, `Johnson.disjOp_comp_inclOpAdj_eq`,
  `Johnson.disjPairOp_apply_of_mem_harmonicSubspace`: exact spectral action of `disjPairOp`.
- `Johnson.exists_ne_zero_mem_harmonicSubspace_fin_four`,
  `Johnson.exists_not_mem_harmonicSubspace_fin_four`, `Johnson.disjPairOp_witness_fin_four`:
  concrete non-vacuity and eigenvalue witnesses on `Fin 4`.

## References

* Himadri Shekhar Chakraborty, Tsuyoshi Miezaki, Chong Zheng, *Weighted Tutte-Grothendieck
  polynomials of graphs*, arXiv:2203.14366 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Johnson

open Finset
open scoped RealInnerProductSpace

/-! ### Binomial, alternating-Vandermonde, and polynomial identities -/

/-- Factorial ratio formula for binomial coefficients cast to `ℝ` when `k ≤ n`. -/
theorem choose_cast_eq_div {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  rw [eq_div_iff (by positivity), ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn

/-- Absorption ratio `((n + 1).choose (k + 1) : ℝ) = ((n + 1) / (k + 1)) * (n.choose k)`. -/
theorem choose_add_one_ratio (n k : ℕ) :
    ((n + 1).choose (k + 1) : ℝ) = ((n + 1 : ℝ) / (k + 1 : ℝ)) * (n.choose k : ℝ) := by
  have h : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) =
      ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hk]; push_cast at h; linarith

/-- Right-step ratio `(n.choose (k + 1) : ℝ) = ((n - k) / (k + 1)) * (n.choose k)`
for `k ≤ n`. -/
theorem choose_succ_right_ratio {n k : ℕ} (hkn : k ≤ n) :
    (n.choose (k + 1) : ℝ) = (((n : ℝ) - k) / (k + 1 : ℝ)) * (n.choose k : ℝ) := by
  have h : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n k
  rw [Nat.cast_sub hkn] at h
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hk]; push_cast at h; linarith

/-- Left-step ratio `((n + 1).choose k : ℝ) = ((n + 1) / (n + 1 - k)) * (n.choose k)`
for `k ≤ n`. -/
theorem choose_succ_left_ratio {n k : ℕ} (hkn : k ≤ n) :
    ((n + 1).choose k : ℝ) = ((n + 1 : ℝ) / ((n : ℝ) + 1 - k)) * (n.choose k : ℝ) := by
  have h : (n.choose k : ℝ) * ((n + 1 : ℕ) : ℝ) =
      ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) := by
    have hp := Nat.add_one_mul_choose_eq n (n - k)
    rw [Nat.choose_symm hkn, ← Nat.choose_symm (by omega : n - k + 1 ≤ n + 1),
      show n + 1 - (n - k + 1) = k by omega, show n - k + 1 = n + 1 - k by omega] at hp
    exact_mod_cast (by linarith : n.choose k * (n + 1) = (n + 1).choose k * (n + 1 - k))
  rw [Nat.cast_sub (by omega : k ≤ n + 1)] at h
  have hpos : (0 : ℝ) < (n : ℝ) + 1 - k := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  field_simp [hpos.ne']; push_cast at h; linarith

/-- Count of `k`-element subsets of `U` containing a given subset `S ⊆ U`. -/
theorem card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    {U S : Finset α} (hSU : S ⊆ U) (k : ℕ) :
    #((U.powersetCard k).filter (S ⊆ ·)) =
      if #S ≤ k then (#U - #S).choose (k - #S) else 0 := by
  split_ifs with hSk
  · have hbij : #((U.powersetCard k).filter (S ⊆ ·)) = #((U \ S).powersetCard (k - #S)) := by
      refine Finset.card_bij (fun A _ ↦ A \ S) ?_ ?_ ?_
      · intro A hA; simp only [mem_filter, mem_powersetCard] at hA ⊢
        exact ⟨fun x hx ↦ mem_sdiff.mpr ⟨hA.1.1 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩,
          by rw [card_sdiff_of_subset hA.2, hA.1.2]⟩
      · intro A₁ hA₁ A₂ hA₂ heq; simp only [mem_filter] at hA₁ hA₂
        rw [← union_sdiff_of_subset hA₁.2, ← union_sdiff_of_subset hA₂.2, heq]
      · intro B hB; simp only [mem_powersetCard] at hB
        have hd : Disjoint S B := disjoint_sdiff_self_right.mono_right hB.1
        refine ⟨S ∪ B, ?_, union_sdiff_cancel_left hd⟩
        simp only [mem_filter, mem_powersetCard]
        exact ⟨⟨union_subset hSU (hB.1.trans sdiff_subset),
          by rw [card_union_of_disjoint hd, hB.2]; omega⟩, subset_union_left⟩
    rw [hbij, card_powersetCard, card_sdiff_of_subset hSU]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro A hA hSA; rw [mem_powersetCard] at hA; have := card_le_card hSA; omega

/-- Alternating sum of `(-1 : ℝ) ^ #R` over all subsets `R ⊆ A` equals `1` if `A = ∅` and `0`
otherwise. -/
theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ R ∈ A.powerset, (-1 : ℝ) ^ #R = if A = ∅ then 1 else 0 := by
  have h := Finset.prod_sub (s := A) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
  simp only [sub_self, prod_const_one, mul_one] at h
  rw [← h]; by_cases hA : A = ∅ <;> simp [hA]

/-- Newton binomial interpolation: any function `f : ℕ → ℝ` agrees on `{0, ..., i - 1}` with a
unique linear combination of the binomial basis functions `u ↦ u.choose m` (`m < i`). -/
theorem newton_choose_interp (i : ℕ) (f : ℕ → ℝ) :
    ∃ c : ℕ → ℝ, ∀ u < i, f u = ∑ m ∈ range i, c m * (u.choose m : ℝ) := by
  induction i with
  | zero => exact ⟨0, fun u hu ↦ by omega⟩
  | succ i ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨fun m ↦ if m = i then f i - ∑ j ∈ range i, c j * (i.choose j : ℝ) else c m,
      fun u hu ↦ ?_⟩
    rw [sum_range_succ]
    have hsum : ∑ m ∈ range i,
        (if m = i then f i - ∑ j ∈ range i, c j * (i.choose j : ℝ) else c m) *
          (u.choose m : ℝ) = ∑ m ∈ range i, c m * (u.choose m : ℝ) :=
      sum_congr rfl fun m hm ↦ by simp [show m ≠ i from (mem_range.mp hm).ne]
    rw [hsum]; simp only [↓reduceIte]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, add_zero, hc u hlt]
    · rw [Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel]

/-- The alternating-Vandermonde integer sum
`∑ u ∈ range (d + 1), (-1) ^ u * (a + d - u).choose (d - u) * b.choose u`. -/
def altVandermonde (a b d : ℕ) : ℤ :=
  ∑ u ∈ range (d + 1), (-1 : ℤ) ^ u * ((a + d - u).choose (d - u) : ℤ) * (b.choose u : ℤ)

/-- Definitional unfolding of `altVandermonde`. -/
theorem altVandermonde_def (a b d : ℕ) :
    altVandermonde a b d =
      ∑ u ∈ range (d + 1),
        (-1 : ℤ) ^ u * ((a + d - u).choose (d - u) : ℤ) * (b.choose u : ℤ) := rfl

/-- Pascal-type recurrence in the second argument of `altVandermonde`. -/
theorem altVandermonde_succ_b (a b d : ℕ) :
    altVandermonde a (b + 1) (d + 1) = altVandermonde a b (d + 1) - altVandermonde a b d := by
  simp only [altVandermonde_def]
  rw [sum_range_succ']; conv_rhs => rw [sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, Nat.sub_zero, one_mul, Nat.cast_one, mul_one]
  have hterm : ∀ u ∈ range (d + 1),
      (-1 : ℤ) ^ (u + 1) * ((a + (d + 1) - (u + 1)).choose (d + 1 - (u + 1)) : ℤ) *
        ((b + 1).choose (u + 1) : ℤ) =
      (-1 : ℤ) ^ (u + 1) * ((a + (d + 1) - (u + 1)).choose (d + 1 - (u + 1)) : ℤ) *
        (b.choose (u + 1) : ℤ) -
      (-1 : ℤ) ^ u * ((a + d - u).choose (d - u) : ℤ) * (b.choose u : ℤ) := fun u _ ↦ by
    rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, pow_succ,
      show a + (d + 1) - (u + 1) = a + d - u by omega,
      show d + 1 - (u + 1) = d - u by omega]; ring
  rw [sum_congr rfl hterm, sum_sub_distrib]; ring

/-- Closed-form evaluation of `altVandermonde a b d`. -/
theorem altVandermonde_eval (a b : ℕ) :
    ∀ d, altVandermonde a b d =
      if a < b then (-1 : ℤ) ^ d * ((b - a - 1).choose d : ℤ)
      else ((a - b + d).choose d : ℤ) := by
  induction b with
  | zero =>
    intro d
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, altVandermonde_def]
    rw [sum_range_succ', sum_eq_zero (fun u _ ↦ by simp [Nat.choose_zero_succ]), zero_add]; simp
  | succ b ih =>
    intro d; cases d with
    | zero => simp [altVandermonde_def]
    | succ d =>
      rw [altVandermonde_succ_b, ih (d + 1), ih d]
      by_cases hab : a < b
      · simp only [hab, show a < b + 1 by omega, ↓reduceIte]
        rw [show b + 1 - a - 1 = (b - a - 1) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add,
          pow_succ]; ring
      · by_cases hba : b = a
        · subst hba
          simp only [lt_self_iff_false, ↓reduceIte, lt_add_iff_pos_right, Nat.lt_one_iff,
            Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, sub_self]
          rw [show b + 1 - b - 1 = 0 by omega, Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
        · simp only [hab, show ¬ a < b + 1 by omega, ↓reduceIte]
          rw [show a - b + d = (a - (b + 1) + d) + 1 by omega,
            show a - b + (d + 1) = (a - (b + 1) + d) + 2 by omega,
            show a - (b + 1) + (d + 1) = (a - (b + 1) + d) + 1 by omega]
          have hp : ((a - (b + 1) + d + 2).choose (d + 1) : ℤ) =
              ((a - (b + 1) + d + 1).choose d : ℤ) +
                ((a - (b + 1) + d + 1).choose (d + 1) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ (a - (b + 1) + d + 1) d
          linarith

/-- Beta-type linear functional on `Polynomial ℝ` sending `X ^ r` to the discrete Beta moment
`((a + r)! * b!) / (a + b + 1 + r)!`. -/
noncomputable def betaEval (a b : ℕ) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := p.sum fun r c ↦
    c * (((a + r).factorial * b.factorial : ℝ) / ((a + b + 1 + r).factorial : ℝ))
  map_add' p q :=
    Polynomial.sum_add_index p q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' c p := by
    simp only [Polynomial.sum_def, RingHom.id_apply, smul_eq_mul, mul_sum]
    rw [sum_subset (Polynomial.support_smul c p) fun r _ hr ↦ by
      rw [Polynomial.notMem_support_iff.mp hr, zero_mul]]
    exact sum_congr rfl fun r _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]

/-- Definitional evaluation formula for `betaEval`. -/
theorem betaEval_def (a b : ℕ) (p : Polynomial ℝ) :
    betaEval a b p = p.sum fun r c ↦
      c * (((a + r).factorial * b.factorial : ℝ) / ((a + b + 1 + r).factorial : ℝ)) := rfl

/-- Evaluation of `betaEval` on monomials `X ^ r`. -/
@[simp]
theorem betaEval_X_pow (a b r : ℕ) :
    betaEval a b (Polynomial.X ^ r) =
      ((a + r).factorial * b.factorial : ℝ) / ((a + b + 1 + r).factorial : ℝ) := by
  simp [betaEval_def, Polynomial.sum_def, Polynomial.support_X_pow]

/-- Shift identity `betaEval a b (X * p) = betaEval (a + 1) b p`. -/
theorem betaEval_X_mul (a b : ℕ) (p : Polynomial ℝ) :
    betaEval a b (Polynomial.X * p) = betaEval (a + 1) b p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [mul_add, map_add, map_add, ihp, ihq]
  | monomial r c =>
    have hm : Polynomial.X * Polynomial.monomial r c = c • Polynomial.X ^ (r + 1) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]; ring
    have hm' : Polynomial.monomial r c = c • Polynomial.X ^ r := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [hm, hm', map_smul, map_smul, betaEval_X_pow, betaEval_X_pow,
      show a + (r + 1) = a + 1 + r by omega,
      show a + b + 1 + (r + 1) = a + 1 + b + 1 + r by omega]

/-- Evaluation of `betaEval` on `(1 - X) ^ m`. -/
@[simp]
theorem betaEval_one_sub_X_pow (a b m : ℕ) :
    betaEval a b ((1 - Polynomial.X) ^ m) =
      (a.factorial * (b + m).factorial : ℝ) / ((a + b + 1 + m).factorial : ℝ) := by
  induction m generalizing a with
  | zero => simpa [pow_zero] using betaEval_X_pow a b 0
  | succ m ih =>
    have hpow : (1 - Polynomial.X : Polynomial ℝ) ^ (m + 1) =
        (1 - Polynomial.X) ^ m - Polynomial.X * (1 - Polynomial.X) ^ m := by rw [pow_succ']; ring
    rw [hpow, map_sub, betaEval_X_mul, ih a, ih (a + 1),
      show a + b + 1 + (m + 1) = (a + b + 1 + m) + 1 by omega,
      show a + 1 + b + 1 + m = (a + b + 1 + m) + 1 by omega,
      show b + (m + 1) = (b + m) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul]
    field_simp; push_cast; ring

/-- Change-of-basis polynomial identity expressing an alternating binomial linear combination of
`X ^ r` (`r < t`) as a nonnegative binomial linear combination of `(1 - X) ^ m` (`m < t`). -/
theorem poly_choose_eq_one_sub_X {k t i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    ∑ r ∈ range t, ((-1 : ℝ) ^ r * ((k - 1 - r).choose (t - 1 - r) : ℝ) *
        ((k - i).choose r : ℝ)) • (Polynomial.X : Polynomial ℝ) ^ r =
      ∑ m ∈ range t, (((k - i).choose m : ℝ) *
        ((i - 1).choose (t - 1 - m) : ℝ)) • (1 - Polynomial.X : Polynomial ℝ) ^ m := by
  ext r
  simp only [Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    Polynomial.coeff_X_pow]
  have hcoeff_sub : ∀ m, ((1 - Polynomial.X : Polynomial ℝ) ^ m).coeff r =
      (-1 : ℝ) ^ r * (m.choose r : ℝ) := fun m ↦ by
    rw [sub_eq_add_neg, add_comm, add_pow]
    simp only [one_pow, mul_one, Polynomial.finsetSum_coeff]
    have hneg : ∀ j, ((-Polynomial.X : Polynomial ℝ) ^ j).coeff r =
        if j = r then (-1 : ℝ) ^ r else 0 := fun j ↦ by
      rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg,
        ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjr : j = r
      · subst hjr; simp
      · simp [hjr, Ne.symm hjr]
    simp_rw [Polynomial.coeff_mul_natCast, hneg]
    by_cases hrm : r ≤ m
    · rw [sum_eq_single r (fun j _ hjr ↦ by simp [hjr])
        (fun hr ↦ absurd (mem_range.mpr (by omega)) hr)]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      exact sum_eq_zero fun j hj ↦ by simp [show j ≠ r by have := mem_range.mp hj; omega]
  simp_rw [hcoeff_sub]
  by_cases hrt : r < t
  · rw [sum_eq_single r (fun j _ hjr ↦ by simp [Ne.symm hjr])
      (fun hr ↦ absurd (mem_range.mpr hrt) hr)]
    simp only [↓reduceIte, mul_one]
    by_cases hrki : r ≤ k - i
    · have hsum :
          ∑ m ∈ range t, ((k - i).choose m : ℝ) * ((i - 1).choose (t - 1 - m) : ℝ) *
            ((-1 : ℝ) ^ r * (m.choose r : ℝ)) =
          (-1 : ℝ) ^ r * ((k - i).choose r : ℝ) *
            ∑ u ∈ range (t - 1 - r + 1),
              ((k - i - r).choose u : ℝ) * ((i - 1).choose (t - 1 - r - u) : ℝ) := by
        rw [mul_sum]
        have hsub : Ico r t ⊆ range t := fun m hm ↦ mem_range.mpr (mem_Ico.mp hm).2
        rw [← sum_subset hsub (fun m hm hm' ↦ by
          rw [mem_range] at hm; rw [mem_Ico] at hm'
          rw [Nat.choose_eq_zero_of_lt (by omega : m < r), Nat.cast_zero, mul_zero, mul_zero])]
        refine sum_bij (fun m _ ↦ m - r)
          (fun m hm ↦ by rw [mem_Ico] at hm; rw [mem_range]; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [mem_Ico] at hm₁ hm₂; omega)
          (fun u hu ↦
            ⟨u + r, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hu; omega⟩, by omega⟩)
          fun m hm ↦ ?_
        rw [mem_Ico] at hm
        have hch : ((k - i).choose m : ℝ) * (m.choose r : ℝ) =
            ((k - i).choose r : ℝ) * ((k - i - r).choose (m - r) : ℝ) := by
          exact_mod_cast Nat.choose_mul (n := k - i) (by omega : r ≤ m)
        rw [show t - 1 - m = t - 1 - r - (m - r) by omega]
        linear_combination (-1 : ℝ) ^ r * ((i - 1).choose (t - 1 - r - (m - r)) : ℝ) * hch
      rw [hsum]
      have hvand : ∑ u ∈ range (t - 1 - r + 1),
          ((k - i - r).choose u : ℝ) * ((i - 1).choose (t - 1 - r - u) : ℝ) =
          (((k - i - r) + (i - 1)).choose (t - 1 - r) : ℝ) := by
        have h := Nat.add_choose_eq (k - i - r) (i - 1) (t - 1 - r)
        rw [Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ (k - i - r).choose x * (i - 1).choose y)] at h
        exact_mod_cast h.symm
      rw [hvand, show k - i - r + (i - 1) = k - 1 - r by omega]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : k - i < r), Nat.cast_zero, mul_zero]
      symm; refine sum_eq_zero fun m _ ↦ ?_
      by_cases hmr : m < r
      · rw [Nat.choose_eq_zero_of_lt hmr, Nat.cast_zero, mul_zero, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : k - i < m), Nat.cast_zero, zero_mul, zero_mul]
  · rw [sum_eq_zero (fun j hj ↦ by simp [show r ≠ j by have := mem_range.mp hj; omega])]
    symm; exact sum_eq_zero fun m hm ↦ by
      rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hm; omega : m < r),
        Nat.cast_zero, mul_zero, mul_zero]

/-! ### Johnson slice spaces and incidence operators -/

/-- The `j`-th Johnson slice of `α`: the subtype of `j`-element `Finset`s of `α`. -/
abbrev Slice (α : Type*) (j : ℕ) := {A : Finset α // #A = j}

/-- The real Euclidean space indexed by the `j`-th Johnson slice `Slice α j`. -/
abbrev Space (α : Type*) (j : ℕ) := EuclideanSpace ℝ (Slice α j)

/-- Explicit coordinate sum formula for the inner product on `Space α j`. -/
theorem inner_space_eq {α : Type*} [Fintype α] {j : ℕ} (x y : Space α j) :
    ⟪x, y⟫ = ∑ A : Slice α j, x A * y A := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Count of `k`-slices sandwiched between `S` and `U` (`S ⊆ A ⊆ U`). -/
theorem card_slice_filter_subset {α : Type*} [Fintype α] [DecidableEq α]
    {U S : Finset α} (hSU : S ⊆ U) (k : ℕ) :
    #(univ.filter fun A : Slice α k ↦ S ⊆ A.val ∧ A.val ⊆ U) =
      if #S ≤ k then (#U - #S).choose (k - #S) else 0 := by
  rw [← card_powersetCard_filter_subset hSU k]
  refine Finset.card_bij (fun A _ ↦ A.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro A hA; simp only [mem_filter, mem_univ, true_and, mem_powersetCard] at hA ⊢
    exact ⟨⟨hA.2, A.property⟩, hA.1⟩
  · intro A hA; simp only [mem_filter, mem_powersetCard] at hA
    exact ⟨⟨A, hA.1.2⟩, by simp [hA.1.1, hA.2], rfl⟩

/-- The cardinality of the `k`-th Johnson slice is `(Fintype.card α).choose k`. -/
theorem card_slice {α : Type*} [Fintype α] (k : ℕ) :
    Fintype.card (Slice α k) = (Fintype.card α).choose k := by
  classical
  have h := card_slice_filter_subset (empty_subset (univ : Finset α)) k
  simp only [card_empty, Nat.zero_le, ↓reduceIte, card_univ, Nat.sub_zero, empty_subset,
    subset_univ, and_self, filter_true] at h
  exact h

/-- Linear operator `Space α k →ₗ[ℝ] Space α j` induced by a real kernel `K`. -/
noncomputable def kernelOp {α : Type*} [Fintype α] {j k : ℕ}
    (K : Slice α j → Slice α k → ℝ) : Space α k →ₗ[ℝ] Space α j where
  toFun f := WithLp.toLp 2 fun S ↦ ∑ A : Slice α k, K S A * f A
  map_add' f g := by ext S; simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    ext S; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun A _ ↦ by ring

/-- Definitional coordinate expansion of `kernelOp`. -/
theorem kernelOp_def {α : Type*} [Fintype α] {j k : ℕ}
    (K : Slice α j → Slice α k → ℝ) (f : Space α k) :
    kernelOp K f = WithLp.toLp 2 fun S ↦ ∑ A : Slice α k, K S A * f A := rfl

@[simp]
theorem kernelOp_apply {α : Type*} [Fintype α] {j k : ℕ}
    (K : Slice α j → Slice α k → ℝ) (f : Space α k) (S : Slice α j) :
    kernelOp K f S = ∑ A : Slice α k, K S A * f A := rfl

section Operators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Downward inclusion operator `W_{j, k} : Space α k →ₗ[ℝ] Space α j` summing over `k`-sets
containing a given `j`-set `S`. -/
noncomputable def inclOp (j k : ℕ) : Space α k →ₗ[ℝ] Space α j :=
  kernelOp fun S A ↦ if S.val ⊆ A.val then 1 else 0

/-- Upward inclusion operator `W_{j, k}ᵀ : Space α j →ₗ[ℝ] Space α k` summing over
`j`-sets contained in a given `k`-set `A`. -/
noncomputable def inclOpAdj (j k : ℕ) : Space α j →ₗ[ℝ] Space α k :=
  kernelOp fun A S ↦ if S.val ⊆ A.val then 1 else 0

/-- Disjointness incidence operator `W̄_{s, k} : Space α k →ₗ[ℝ] Space α s` summing over
`k`-sets disjoint from a given `s`-set `S`. -/
noncomputable def disjOp (s k : ℕ) : Space α k →ₗ[ℝ] Space α s :=
  kernelOp fun S B ↦ if Disjoint S.val B.val then 1 else 0

/-- Wilson's intersection-counting operator `Q_{k, r} : Space α k →ₗ[ℝ] Space α k` with
kernel `((k - #(A ∩ B)).choose (k - r) : ℝ)`. -/
noncomputable def disjPairOp (k r : ℕ) : Space α k →ₗ[ℝ] Space α k :=
  kernelOp fun A B ↦ ((k - #(A.val ∩ B.val)).choose (k - r) : ℝ)

theorem inclOp_def (j k : ℕ) :
    inclOp (α := α) j k = kernelOp fun S A ↦ if S.val ⊆ A.val then 1 else 0 := rfl

theorem inclOpAdj_def (j k : ℕ) :
    inclOpAdj (α := α) j k = kernelOp fun A S ↦ if S.val ⊆ A.val then 1 else 0 := rfl

theorem disjOp_def (s k : ℕ) :
    disjOp (α := α) s k = kernelOp fun S B ↦ if Disjoint S.val B.val then 1 else 0 := rfl

theorem disjPairOp_def (k r : ℕ) :
    disjPairOp (α := α) k r =
      kernelOp fun A B ↦ ((k - #(A.val ∩ B.val)).choose (k - r) : ℝ) := rfl

@[simp]
theorem inclOp_apply (j k : ℕ) (f : Space α k) (S : Slice α j) :
    inclOp j k f S = ∑ A : Slice α k, if S.val ⊆ A.val then f A else 0 := by
  rw [inclOp_def, kernelOp_apply]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

@[simp]
theorem inclOpAdj_apply (j k : ℕ) (g : Space α j) (A : Slice α k) :
    inclOpAdj j k g A = ∑ S : Slice α j, if S.val ⊆ A.val then g S else 0 := by
  rw [inclOpAdj_def, kernelOp_apply]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

@[simp]
theorem disjOp_apply (s k : ℕ) (f : Space α k) (S : Slice α s) :
    disjOp s k f S = ∑ B : Slice α k, if Disjoint S.val B.val then f B else 0 := by
  rw [disjOp_def, kernelOp_apply]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

@[simp]
theorem disjPairOp_apply (k r : ℕ) (f : Space α k) (A : Slice α k) :
    disjPairOp k r f A =
      ∑ B : Slice α k, ((k - #(A.val ∩ B.val)).choose (k - r) : ℝ) * f B := rfl

/-- Evaluation of `inclOpAdj 0 k`: `inclOpAdj 0 k g` is constant with value `g ⟨∅, rfl⟩`. -/
theorem inclOpAdj_zero_apply (k : ℕ) (g : Space α 0) (A : Slice α k) :
    inclOpAdj 0 k g A = g ⟨∅, rfl⟩ := by
  have huniq : ∀ S : Slice α 0, S = ⟨∅, card_empty⟩ :=
    fun S ↦ Subtype.ext (card_eq_zero.mp S.property)
  rw [inclOpAdj_apply, sum_eq_single (⟨∅, card_empty⟩ : Slice α 0)
    (fun S _ hS ↦ absurd (huniq S) hS) (fun h ↦ absurd (mem_univ _) h)]
  simp

/-- Evaluation of `inclOpAdj 1 k`: sums `g` over singleton subsets `{x} ⊆ A`. -/
theorem inclOpAdj_one_apply (k : ℕ) (g : Space α 1) (A : Slice α k) :
    inclOpAdj 1 k g A = ∑ x ∈ A.val, g ⟨{x}, card_singleton x⟩ := by
  rw [inclOpAdj_apply, ← sum_filter]
  refine (Finset.sum_bij (fun x _ ↦ ⟨{x}, card_singleton x⟩) ?_ ?_ ?_ ?_).symm
  · intro x hx; simp [hx]
  · intro x₁ _ x₂ _ h; exact singleton_injective (congrArg Subtype.val h)
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    rcases card_eq_one.mp S.property with ⟨x, hx⟩
    exact ⟨x, hS (hx.symm ▸ mem_singleton_self x), Subtype.ext hx.symm⟩
  · intro x _; rfl

/-- Adjointness of `inclOp` and `inclOpAdj`: `⟪inclOp j k f, g⟫ = ⟪f, inclOpAdj j k g⟫`. -/
theorem inner_inclOp_eq_inner_inclOpAdj (j k : ℕ) (f : Space α k) (g : Space α j) :
    ⟪inclOp j k f, g⟫ = ⟪f, inclOpAdj j k g⟫ := by
  simp only [inner_space_eq, inclOp_apply, inclOpAdj_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Composition law for downward inclusion operators:
`W_{j, i} ∘ W_{i, k} = C(k - j, i - j) W_{j, k}`. -/
theorem inclOp_comp_inclOp {j i k : ℕ} (hji : j ≤ i) (f : Space α k) :
    inclOp j i (inclOp i k f) = ((k - j).choose (i - j) : ℝ) • inclOp j k f := by
  ext S
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, inclOp_apply, mul_sum]
  have h1 : ∀ B : Slice α i,
      (if S.val ⊆ B.val then ∑ A : Slice α k, if B.val ⊆ A.val then f A else 0 else 0) =
      ∑ A : Slice α k, if S.val ⊆ B.val ∧ B.val ⊆ A.val then f A else 0 := fun B ↦ by
    by_cases hSB : S.val ⊆ B.val <;> simp [hSB]
  simp_rw [h1]; rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases hSA : S.val ⊆ A.val
  · simp only [hSA, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul]
    have hcard := card_slice_filter_subset hSA i
    simp only [S.property, A.property, hji, ↓reduceIte] at hcard; rw [hcard]
  · simp only [hSA, ↓reduceIte, mul_zero]
    exact sum_eq_zero fun B _ ↦ by
      simp [show ¬(S.val ⊆ B.val ∧ B.val ⊆ A.val) from fun h ↦ hSA (h.1.trans h.2)]

/-- Composition law for upward inclusion operators:
`W_{i, k}ᵀ ∘ W_{j, i}ᵀ = C(k - j, i - j) W_{j, k}ᵀ`. -/
theorem inclOpAdj_comp_inclOpAdj {j i k : ℕ} (hji : j ≤ i) (g : Space α j) :
    inclOpAdj i k (inclOpAdj j i g) = ((k - j).choose (i - j) : ℝ) • inclOpAdj j k g := by
  have hinner : ∀ f : Space α k, ⟪f, inclOpAdj i k (inclOpAdj j i g)⟫ =
      ⟪f, ((k - j).choose (i - j) : ℝ) • inclOpAdj j k g⟫ := fun f ↦ by
    rw [← inner_inclOp_eq_inner_inclOpAdj, ← inner_inclOp_eq_inner_inclOpAdj,
      inclOp_comp_inclOp hji, inner_smul_left, inner_smul_right, inner_inclOp_eq_inner_inclOpAdj]
    simp
  have hsub :
      ⟪inclOpAdj i k (inclOpAdj j i g) - ((k - j).choose (i - j) : ℝ) • inclOpAdj j k g,
        inclOpAdj i k (inclOpAdj j i g) - ((k - j).choose (i - j) : ℝ) • inclOpAdj j k g⟫ =
      0 := by
    rw [inner_sub_right, hinner, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

/-- On the diagonal `j = k`, `inclOpAdj k k` is the identity operator. -/
theorem inclOpAdj_self_eq_id (k : ℕ) (g : Space α k) : inclOpAdj k k g = g := by
  ext A; rw [inclOpAdj_apply, sum_eq_single A (fun S _ hSA ↦ by
    simp [show ¬ S.val ⊆ A.val from fun h ↦
      hSA (Subtype.ext (eq_of_subset_of_card_le h (by rw [S.property, A.property])))])
    (fun h ↦ absurd (mem_univ A) h)]; simp

/-- On the diagonal `j = k`, `inclOp k k` is the identity operator. -/
theorem inclOp_self_eq_id (k : ℕ) (f : Space α k) : inclOp k k f = f := by
  ext S; rw [inclOp_apply, sum_eq_single S (fun A _ hAS ↦ by
    simp [show ¬ S.val ⊆ A.val from fun h ↦
      hAS (Subtype.ext (eq_of_subset_of_card_le h (by rw [A.property, S.property])).symm)])
    (fun h ↦ absurd (mem_univ S) h)]; simp

end Operators

/-! ### Orthogonal harmonic decomposition of the Johnson scheme -/

/-- The `i`-th inclusion subspace `U_{k, i} = range (inclOpAdj i k)` of `Space α k`. -/
noncomputable def inclSubspace (α : Type*) [Fintype α] [DecidableEq α] (k i : ℕ) :
    Submodule ℝ (Space α k) :=
  LinearMap.range (inclOpAdj (α := α) i k)

/-- The `i`-th harmonic subspace `V_{k, i}` of `Space α k`, defined by `V_{k, 0} = U_{k, 0}` and
`V_{k, i + 1} = U_{k, i + 1} ⊓ (U_{k, i})ᗮ`. -/
noncomputable def harmonicSubspace (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    ℕ → Submodule ℝ (Space α k)
  | 0 => inclSubspace α k 0
  | i + 1 => inclSubspace α k (i + 1) ⊓ (inclSubspace α k i)ᗮ

section Subspaces

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem inclSubspace_def (k i : ℕ) :
    inclSubspace α k i = LinearMap.range (inclOpAdj (α := α) i k) := rfl

theorem mem_inclSubspace_iff {k i : ℕ} {v : Space α k} :
    v ∈ inclSubspace α k i ↔ ∃ g : Space α i, inclOpAdj i k g = v := Iff.rfl

@[simp]
theorem harmonicSubspace_zero (k : ℕ) :
    harmonicSubspace α k 0 = inclSubspace α k 0 := rfl

@[simp]
theorem harmonicSubspace_succ (k i : ℕ) :
    harmonicSubspace α k (i + 1) = inclSubspace α k (i + 1) ⊓ (inclSubspace α k i)ᗮ := rfl

/-- The orthogonal complement of `inclSubspace α k i` is `ker (inclOp i k)`. -/
theorem orthogonal_inclSubspace_eq_ker_inclOp (k i : ℕ) :
    (inclSubspace α k i)ᗮ = LinearMap.ker (inclOp i k) := by
  ext v; simp only [Submodule.mem_orthogonal, inclSubspace_def, LinearMap.mem_range,
    LinearMap.mem_ker]
  constructor
  · intro hv
    exact inner_self_eq_zero.mp (by
      rw [inner_inclOp_eq_inner_inclOpAdj, real_inner_comm]; exact hv _ ⟨inclOp i k v, rfl⟩)
  · rintro hv u ⟨g, rfl⟩
    rw [real_inner_comm, ← inner_inclOp_eq_inner_inclOpAdj, hv, inner_zero_left]

/-- Inclusion subspaces form a monotone chain `U_{k, j} ≤ U_{k, i}` for `j ≤ i ≤ k`. -/
theorem inclSubspace_mono {k j i : ℕ} (hji : j ≤ i) (hik : i ≤ k) :
    inclSubspace α k j ≤ inclSubspace α k i := by
  rintro v ⟨g, rfl⟩
  have hpos : (0 : ℝ) < ((k - j).choose (i - j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  exact ⟨(((k - j).choose (i - j) : ℝ)⁻¹) • inclOpAdj j i g, by
    rw [map_smul, inclOpAdj_comp_inclOpAdj hji, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]⟩

/-- The top inclusion subspace `inclSubspace α k k` is the entire space `⊤`. -/
@[simp]
theorem inclSubspace_self (k : ℕ) : inclSubspace α k k = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ ⟨v, inclOpAdj_self_eq_id k v⟩

/-- Level-0 inclusion subspace consists exactly of the constant functions on `Slice α k`. -/
theorem mem_inclSubspace_zero_iff {k : ℕ} {v : Space α k} :
    v ∈ inclSubspace α k 0 ↔ ∃ c : ℝ, ∀ A : Slice α k, v A = c := by
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g ⟨∅, rfl⟩, fun A ↦ inclOpAdj_zero_apply k g A⟩
  · rintro ⟨c, hc⟩
    refine ⟨WithLp.toLp 2 fun _ ↦ c, ?_⟩
    ext A; rw [inclOpAdj_zero_apply, hc A]

/-- Level-1 inclusion subspace consists exactly of additive functions `A ↦ ∑ x ∈ A, c x`. -/
theorem mem_inclSubspace_one_iff {k : ℕ} {v : Space α k} :
    v ∈ inclSubspace α k 1 ↔
      ∃ c : α → ℝ, ∀ A : Slice α k, v A = ∑ x ∈ A.val, c x := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun x ↦ g ⟨{x}, card_singleton x⟩, fun A ↦ inclOpAdj_one_apply k g A⟩
  · rintro ⟨c, hc⟩
    refine ⟨WithLp.toLp 2 fun S : Slice α 1 ↦ ∑ x ∈ S.val, c x, ?_⟩
    ext A; rw [inclOpAdj_one_apply, hc A]
    exact sum_congr rfl fun x _ ↦ by simp

/-- Kernels of downward inclusion operators are monotone: `inclOp j i y = 0 → inclOp m i y = 0`
for `m ≤ j ≤ i`. -/
theorem ker_inclOp_mono {m j i : ℕ} (hmj : m ≤ j) (hji : j ≤ i) {y : Space α i}
    (hy : inclOp j i y = 0) : inclOp m i y = 0 := by
  have h := inclOp_comp_inclOp hmj y; rw [hy, map_zero] at h
  have hpos : (0 : ℝ) < ((i - m).choose (j - m) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  exact (smul_eq_zero.mp h.symm).resolve_left hpos.ne'

/-- Each harmonic subspace lies inside the corresponding inclusion subspace. -/
theorem harmonicSubspace_le_inclSubspace (k i : ℕ) :
    harmonicSubspace α k i ≤ inclSubspace α k i := by
  cases i with | zero => exact le_rfl | succ _ => exact inf_le_left

/-- Distinct harmonic subspaces `harmonicSubspace α k i` and `harmonicSubspace α k j`
(`i, j ≤ k`, `i ≠ j`) are mutually orthogonal. -/
theorem harmonicSubspace_orthogonal {k i j : ℕ} (hik : i ≤ k) (hjk : j ≤ k) (hij : i ≠ j)
    {x y : Space α k} (hx : x ∈ harmonicSubspace α k i) (hy : y ∈ harmonicSubspace α k j) :
    ⟪x, y⟫ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · cases j with
    | zero => omega
    | succ j => exact hy.2 x (inclSubspace_mono (by omega) (by omega)
        (harmonicSubspace_le_inclSubspace k i hx))
  · cases i with
    | zero => omega
    | succ i =>
      rw [real_inner_comm]
      exact hx.2 y (inclSubspace_mono (by omega) (by omega)
        (harmonicSubspace_le_inclSubspace k j hy))

/-- Every vector in `inclSubspace α k m` (`m ≤ k`) decomposes as a sum `∑ i ≤ m, f i` with
`f i ∈ harmonicSubspace α k i`. -/
theorem exists_decomp_inclSubspace {k m : ℕ} (hmk : m ≤ k) {v : Space α k}
    (hv : v ∈ inclSubspace α k m) :
    ∃ f : ℕ → Space α k, (∀ i ≤ m, f i ∈ harmonicSubspace α k i) ∧
      v = ∑ i ∈ range (m + 1), f i := by
  induction m generalizing v with
  | zero => exact ⟨fun _ ↦ v, fun i hi ↦ by rw [Nat.le_zero.mp hi]; exact hv, by simp⟩
  | succ m ih =>
    let v₁ : Space α k := (inclSubspace α k m).starProjection v
    have hv₁ : v₁ ∈ inclSubspace α k m := Submodule.starProjection_apply_mem _ v
    have hv₂ : v - v₁ ∈ harmonicSubspace α k (m + 1) :=
      ⟨Submodule.sub_mem _ hv (inclSubspace_mono (Nat.le_succ m) hmk hv₁),
        Submodule.sub_starProjection_mem_orthogonal v⟩
    rcases ih (by omega) hv₁ with ⟨f, hfV, hfsum⟩
    refine ⟨fun i ↦ if i = m + 1 then v - v₁ else f i, ?_, ?_⟩
    · intro i hi
      by_cases him : i = m + 1
      · subst him; simpa only [↓reduceIte] using hv₂
      · simpa [him] using hfV i (by omega)
    · rw [sum_range_succ]
      have hcongr : ∑ i ∈ range (m + 1), (if i = m + 1 then v - v₁ else f i) =
          ∑ i ∈ range (m + 1), f i :=
        sum_congr rfl fun i hi ↦ by simp [show i ≠ m + 1 from (mem_range.mp hi).ne]
      rw [hcongr, ← hfsum]; simp

/-- Every vector in `Space α k` admits an orthogonal harmonic decomposition across `0..k`. -/
theorem exists_decomp_space (k : ℕ) (v : Space α k) :
    ∃ f : ℕ → Space α k, (∀ i ≤ k, f i ∈ harmonicSubspace α k i) ∧
      v = ∑ i ∈ range (k + 1), f i :=
  exists_decomp_inclSubspace le_rfl (by simp)

/-- Pythagorean identity for an orthogonal harmonic decomposition in `Space α k`. -/
theorem norm_sq_eq_sum_of_decomp {k m : ℕ} (hmk : m ≤ k) {v : Space α k}
    {f : ℕ → Space α k} (hf : ∀ i ≤ m, f i ∈ harmonicSubspace α k i)
    (hv : v = ∑ i ∈ range (m + 1), f i) :
    ‖v‖ ^ 2 = ∑ i ∈ range (m + 1), ‖f i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]; conv_lhs => rw [hv]
  rw [sum_inner]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi; rw [inner_sum, sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (f i)
  · intro j hj hji; rw [mem_range] at hj
    exact harmonicSubspace_orthogonal (by omega) (by omega) (Ne.symm hji)
      (hf i (by omega)) (hf j (by omega))
  · intro h; exact absurd (mem_range.mpr hi) h

/-- Exact formula for the squared norm of the degree-0 harmonic component `f 0`. -/
theorem norm_sq_harmonic_zero {k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ Fintype.card α)
    {v : Space α k} {f : ℕ → Space α k} (hf : ∀ i ≤ m, f i ∈ harmonicSubspace α k i)
    (hv : v = ∑ i ∈ range (m + 1), f i) :
    ‖f 0‖ ^ 2 = (∑ A : Slice α k, v A) ^ 2 / ((Fintype.card α).choose k : ℝ) := by
  let e₀ : Space α k := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hWT0 : ∀ g : Space α 0, inclOpAdj 0 k g = g ⟨∅, rfl⟩ • e₀ := fun g ↦ by
    ext A; rw [inclOpAdj_zero_apply]; simp [e₀]
  have he₀_mem : e₀ ∈ harmonicSubspace α k 0 :=
    ⟨WithLp.toLp 2 fun _ ↦ (1 : ℝ), by rw [hWT0]; simp⟩
  rcases hf 0 (Nat.zero_le m) with ⟨g, hg⟩
  set c : ℝ := g ⟨∅, rfl⟩
  have hc : f 0 = c • e₀ := by rw [← hg, hWT0]
  have hinner_v : ⟪e₀, v⟫ = c * ⟪e₀, e₀⟫ := by
    rw [hv, inner_sum, sum_eq_single 0 (fun i hi hi0 ↦
      harmonicSubspace_orthogonal (Nat.zero_le k) (by have := mem_range.mp hi; omega)
        (Ne.symm hi0) he₀_mem (hf i (by have := mem_range.mp hi; omega)))
      (fun h ↦ absurd (mem_range.mpr (Nat.succ_pos m)) h), hc, inner_smul_right]
  have he₀_sum : ⟪e₀, v⟫ = ∑ A : Slice α k, v A := by rw [inner_space_eq]; simp [e₀]
  have he₀_sq : ⟪e₀, e₀⟫ = ((Fintype.card α).choose k : ℝ) := by
    rw [inner_space_eq]; simp only [e₀, mul_one, sum_const, card_univ, nsmul_eq_mul, card_slice]
  have hpos : (0 : ℝ) < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hc_eq : c = (∑ A : Slice α k, v A) / ((Fintype.card α).choose k : ℝ) := by
    rw [he₀_sum, he₀_sq] at hinner_v; exact (eq_div_iff hpos.ne').mpr hinner_v.symm
  rw [← real_inner_self_eq_norm_sq, hc, inner_smul_left, inner_smul_right, he₀_sq, hc_eq]
  simp only [conj_trivial]; field_simp [hpos.ne']

/-- For `1 ≤ i`, any `y ∈ ker (inclOp (i - 1) i)` lifts via `inclOpAdj i k` into
`harmonicSubspace α k i`. -/
theorem inclOpAdj_mem_harmonicSubspace_of_ker {k i : ℕ} (hi : 1 ≤ i) {y : Space α i}
    (hy : inclOp (i - 1) i y = 0) : inclOpAdj i k y ∈ harmonicSubspace α k i := by
  have horth : inclOpAdj i k y ∈ (inclSubspace α k (i - 1))ᗮ := by
    rw [orthogonal_inclSubspace_eq_ker_inclOp, LinearMap.mem_ker]; ext R; rw [inclOp_apply]
    simp only [WithLp.ofLp_zero, Pi.zero_apply]
    let f : ℕ → ℝ := fun u ↦ if 2 * i - 1 - u ≤ k then
      ((Fintype.card α - (2 * i - 1 - u)).choose (k - (2 * i - 1 - u)) : ℝ) else 0
    have hstep1 : ∑ A : Slice α k, (if R.val ⊆ A.val then inclOpAdj i k y A else 0) =
        ∑ T : Slice α i, f #(R.val ∩ T.val) * y T := by
      have hswap : ∀ A : Slice α k, (if R.val ⊆ A.val then inclOpAdj i k y A else 0) =
          ∑ T : Slice α i, if R.val ∪ T.val ⊆ A.val then y T else 0 := fun A ↦ by
        rw [inclOpAdj_apply]; by_cases hRA : R.val ⊆ A.val <;> simp [hRA, union_subset_iff]
      simp_rw [hswap]; rw [sum_comm]
      refine sum_congr rfl fun T _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        show (univ.filter fun A : Slice α k ↦ R.val ∪ T.val ⊆ A.val) =
          univ.filter fun A : Slice α k ↦ R.val ∪ T.val ⊆ A.val ∧ A.val ⊆ univ by
          ext A; simp [subset_univ],
        card_slice_filter_subset (subset_univ (R.val ∪ T.val)) k]
      have hu : #(R.val ∪ T.val) = 2 * i - 1 - #(R.val ∩ T.val) := by
        have h := card_union_add_card_inter R.val T.val; rw [R.property, T.property] at h; omega
      rw [hu, card_univ]; simp only [f]; split_ifs <;> simp
    rw [hstep1]
    rcases newton_choose_interp i f with ⟨c, hc⟩
    have hrepl : ∀ T : Slice α i, f #(R.val ∩ T.val) * y T =
        ∑ m ∈ range i, c m * ((#(R.val ∩ T.val)).choose m : ℝ) * y T := fun T ↦ by
      have hlt : #(R.val ∩ T.val) < i := by
        have := card_le_card (inter_subset_left (s₁ := R.val) (s₂ := T.val))
        rw [R.property] at this; omega
      rw [hc _ hlt, sum_mul]
    simp_rw [hrepl]; rw [sum_comm]
    refine sum_eq_zero fun m hm ↦ ?_
    rw [mem_range] at hm
    have hch : ∀ T : Slice α i, c m * ((#(R.val ∩ T.val)).choose m : ℝ) * y T =
        c m * ∑ Q : Slice α m, if Q.val ⊆ R.val ∧ Q.val ⊆ T.val then y T else 0 := fun T ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard := card_slice_filter_subset (empty_subset (R.val ∩ T.val)) m
      simp only [card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, empty_subset,
        true_and] at hcard
      rw [show (univ.filter fun Q : Slice α m ↦ Q.val ⊆ R.val ∧ Q.val ⊆ T.val) =
        univ.filter fun Q : Slice α m ↦ Q.val ⊆ R.val ∩ T.val by ext Q; simp [subset_inter_iff],
        hcard]; ring
    simp_rw [hch, ← mul_sum]; rw [sum_comm]
    have hzero : ∀ Q : Slice α m,
        ∑ T : Slice α i, (if Q.val ⊆ R.val ∧ Q.val ⊆ T.val then y T else 0) = 0 := fun Q ↦ by
      by_cases hQR : Q.val ⊆ R.val
      · simp_rw [hQR, true_and]
        simpa [inclOp_apply] using congrArg (fun x : Space α m ↦ x Q)
          (ker_inclOp_mono (by omega) (by omega) hy)
      · exact sum_eq_zero fun T _ ↦ by simp [hQR]
    simp [hzero]
  cases i with
  | zero => omega
  | succ i' => exact ⟨⟨y, rfl⟩, horth⟩

/-- Every vector in `harmonicSubspace α k i` (`1 ≤ i`) lifts from a vector in
`ker (inclOp (i - 1) i)`. -/
theorem mem_harmonicSubspace_succ_exists_ker {k i : ℕ} (hi : 1 ≤ i) {v : Space α k}
    (hv : v ∈ harmonicSubspace α k i) :
    ∃ y : Space α i, inclOp (i - 1) i y = 0 ∧ v = inclOpAdj i k y := by
  obtain ⟨y, hy⟩ : v ∈ inclSubspace α k i := harmonicSubspace_le_inclSubspace k i hv
  let y₁ : Space α i := (inclSubspace α i (i - 1)).starProjection y
  let y₂ : Space α i := y - y₁
  have hy₂_ker : inclOp (i - 1) i y₂ = 0 := by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := inclSubspace α i (i - 1)) y
    rwa [orthogonal_inclSubspace_eq_ker_inclOp] at h
  have hWT_y₁ : inclOpAdj i k y₁ ∈ inclSubspace α k (i - 1) := by
    have hy₁ : y₁ ∈ inclSubspace α i (i - 1) := Submodule.starProjection_apply_mem _ y
    rcases hy₁ with ⟨g, hg⟩
    rw [← hg, inclOpAdj_comp_inclOpAdj (by omega)]; exact Submodule.smul_mem _ _ ⟨g, rfl⟩
  have hWT_y₂ : inclOpAdj i k y₂ ∈ (inclSubspace α k (i - 1))ᗮ := by
    have h := inclOpAdj_mem_harmonicSubspace_of_ker (k := k) hi hy₂_ker
    cases i with | zero => omega | succ _ => exact h.2
  have hv_orth : v ∈ (inclSubspace α k (i - 1))ᗮ := by
    cases i with | zero => omega | succ _ => exact hv.2
  have hWT_y₁_zero : inclOpAdj i k y₁ = 0 := by
    have hmem :
        inclOpAdj i k y₁ ∈ inclSubspace α k (i - 1) ⊓ (inclSubspace α k (i - 1))ᗮ :=
      ⟨hWT_y₁, by
        rw [show inclOpAdj i k y₁ = v - inclOpAdj i k y₂ by
          rw [← hy, show y₂ = y - y₁ from rfl, map_sub]; abel]
        exact Submodule.sub_mem _ hv_orth hWT_y₂⟩
    rwa [Submodule.inf_orthogonal_eq_bot] at hmem
  exact ⟨y₂, hy₂_ker, by
    rw [← hy, show y₂ = y - y₁ from rfl, map_sub, hWT_y₁_zero, sub_zero]⟩

/-- Characterization of `harmonicSubspace α k i` (`1 ≤ i`) as the image of
`ker (inclOp (i - 1) i)` under `inclOpAdj i k`. -/
theorem mem_harmonicSubspace_succ_iff {k i : ℕ} (hi : 1 ≤ i) {v : Space α k} :
    v ∈ harmonicSubspace α k i ↔
      ∃ y : Space α i, inclOp (i - 1) i y = 0 ∧ v = inclOpAdj i k y :=
  ⟨mem_harmonicSubspace_succ_exists_ker hi, by
    rintro ⟨y, hy, rfl⟩; exact inclOpAdj_mem_harmonicSubspace_of_ker hi hy⟩

/-! ### Eigenvalue theorem for `disjPairOp` -/

/-- Factorization `disjPairOp k r = inclOpAdj (k - r) k ∘ disjOp (k - r) k`. -/
theorem disjPairOp_eq_inclOpAdj_comp_disjOp (k r : ℕ) (v : Space α k) :
    disjPairOp k r v = inclOpAdj (k - r) k (disjOp (k - r) k v) := by
  ext A; rw [inclOpAdj_apply]; simp_rw [disjOp_apply, disjPairOp_apply]
  calc ∑ B : Slice α k, ((k - #(A.val ∩ B.val)).choose (k - r) : ℝ) * v B
      = ∑ B : Slice α k, ∑ S : Slice α (k - r),
          if S.val ⊆ A.val ∧ Disjoint S.val B.val then v B else 0 := by
        refine sum_congr rfl fun B _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul,
          show (univ.filter fun S : Slice α (k - r) ↦ S.val ⊆ A.val ∧ Disjoint S.val B.val) =
            univ.filter fun S : Slice α (k - r) ↦ ∅ ⊆ S.val ∧ S.val ⊆ A.val \ B.val by
            ext S; simp only [mem_filter, mem_univ, true_and, empty_subset, subset_sdiff],
          card_slice_filter_subset (empty_subset (A.val \ B.val)) (k - r)]
        simp only [card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, card_sdiff, inter_comm,
          A.property]
    _ = ∑ S : Slice α (k - r),
          if S.val ⊆ A.val then ∑ B : Slice α k,
            if Disjoint S.val B.val then v B else 0 else 0 := by
        rw [sum_comm]; exact sum_congr rfl fun S _ ↦ by by_cases hSA : S.val ⊆ A.val <;> simp [hSA]

/-- Intertwining formula expressing `disjOp s k (inclOpAdj i k y)` in terms of disjoint
`i`-slices. -/
theorem disjOp_comp_inclOpAdj_eq {s i k : ℕ} (hik : i ≤ k) (y : Space α i) (S : Slice α s) :
    disjOp s k (inclOpAdj i k y) S = ((Fintype.card α - s - i).choose (k - i) : ℝ) *
      ∑ T : Slice α i, if Disjoint S.val T.val then y T else 0 := by
  rw [disjOp_apply]
  have h1 : ∀ B : Slice α k, (if Disjoint S.val B.val then inclOpAdj i k y B else 0) =
      ∑ T : Slice α i, if T.val ⊆ B.val ∧ Disjoint S.val B.val then y T else 0 := fun B ↦ by
    rw [inclOpAdj_apply]; by_cases hSB : Disjoint S.val B.val <;> simp [hSB]
  simp_rw [h1]; rw [sum_comm, mul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  by_cases hST : Disjoint S.val T.val
  · simp only [hST, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [show (univ.filter fun B : Slice α k ↦ T.val ⊆ B.val ∧ Disjoint S.val B.val) =
        univ.filter fun B : Slice α k ↦ T.val ⊆ B.val ∧ B.val ⊆ univ \ S.val by
        ext B; simp only [mem_filter, mem_univ, true_and, subset_sdiff, subset_univ, disjoint_comm],
      card_slice_filter_subset (subset_sdiff.mpr ⟨subset_univ _, hST.symm⟩) k, T.property,
      card_sdiff_of_subset (subset_univ S.val), card_univ, S.property]
    simp [hik]
  · simp only [hST, ↓reduceIte, mul_zero]
    exact sum_eq_zero fun B _ ↦ by
      simp [show ¬(T.val ⊆ B.val ∧ Disjoint S.val B.val) from fun h ↦ hST (h.2.mono_right h.1)]

private lemma disj_sum_of_ker_inclOp {s i : ℕ} {y : Space α i} (hyker : inclOp (i - 1) i y = 0)
    (hi : 1 ≤ i) (S : Slice α s) :
    ∑ T : Slice α i, (if Disjoint S.val T.val then y T else 0) =
      (-1 : ℝ) ^ i * inclOpAdj i s y S := by
  have hIE : ∀ T : Slice α i, (if Disjoint S.val T.val then y T else 0) =
      ∑ R ∈ S.val.powerset, (-1 : ℝ) ^ #R * (if R ⊆ T.val then y T else 0) := fun T ↦ by
    have hsub : ∑ R ∈ S.val.powerset, (-1 : ℝ) ^ #R * (if R ⊆ T.val then y T else 0) =
        (∑ R ∈ (S.val ∩ T.val).powerset, (-1 : ℝ) ^ #R) * y T := by
      rw [sum_mul, ← sum_subset (powerset_mono.mpr inter_subset_left)]
      · exact sum_congr rfl fun R hR ↦ by simp [(mem_powerset.mp hR).trans inter_subset_right]
      · intro R hRS hRint; rw [mem_powerset] at hRS hRint
        simp [show ¬ R ⊆ T.val from fun h ↦ hRint (subset_inter hRS h)]
    rw [hsub, sum_powerset_neg_one_pow]
    by_cases hST : Disjoint S.val T.val
    · simp [hST, disjoint_iff_inter_eq_empty.mp hST]
    · simp [hST, show S.val ∩ T.val ≠ ∅ from fun h ↦ hST (disjoint_iff_inter_eq_empty.mpr h)]
  simp_rw [hIE]; rw [sum_comm]
  have hterm : ∀ R ∈ S.val.powerset,
      ∑ T : Slice α i, (-1 : ℝ) ^ #R * (if R ⊆ T.val then y T else 0) =
      if #R = i then (-1 : ℝ) ^ i * ∑ T : Slice α i, if R ⊆ T.val then y T else 0
      else 0 := fun R _ ↦ by
    rw [← mul_sum]
    by_cases hRi : #R = i
    · simp [hRi]
    · simp only [hRi, ↓reduceIte]
      rcases lt_or_gt_of_ne hRi with hlt | hgt
      · have h0 := congrArg (fun x : Space α #R ↦ x ⟨R, rfl⟩)
          (ker_inclOp_mono (by omega) (by omega) hyker)
        simp only [inclOp_apply, WithLp.ofLp_zero, Pi.zero_apply] at h0; rw [h0, mul_zero]
      · rw [sum_eq_zero fun T _ ↦ by
          simp [show ¬ R ⊆ T.val from fun h ↦ by
            have := card_le_card h; rw [T.property] at this; omega],
          mul_zero]
  rw [sum_congr rfl hterm, ← sum_filter, ← mul_sum]; congr 1
  rw [show S.val.powerset.filter (fun R ↦ #R = i) = S.val.powersetCard i by
    ext R; simp [mem_powersetCard], inclOpAdj_apply]
  have hinner : ∀ R ∈ S.val.powersetCard i,
      ∑ T : Slice α i, (if R ⊆ T.val then y T else 0) =
      ∑ T : Slice α i, if T.val = R then y T else 0 := fun R hR ↦ by
    rw [mem_powersetCard] at hR
    refine sum_congr rfl fun T _ ↦ ?_
    by_cases hTR : T.val = R
    · simp [hTR]
    · simp [hTR, show ¬ R ⊆ T.val from fun h ↦
        hTR (eq_of_subset_of_card_le h (by rw [T.property, hR.2])).symm]
  rw [sum_congr rfl hinner, sum_comm]
  refine sum_congr rfl fun T _ ↦ ?_
  by_cases hTS : T.val ⊆ S.val
  · simp only [hTS, ↓reduceIte]
    rw [sum_eq_single T.val (fun R _ hRT ↦ by simp [Ne.symm hRT])
      (fun hT ↦ absurd (mem_powersetCard.mpr ⟨hTS, T.property⟩) hT)]; simp
  · simp only [hTS, ↓reduceIte]
    exact sum_eq_zero fun R hR ↦ by
      simp [show T.val ≠ R from fun h ↦ hTS (h ▸ (mem_powersetCard.mp hR).1)]

/-- Eigenvalue theorem for Wilson's operator `disjPairOp k r` on each harmonic subspace
`harmonicSubspace α k i`: for `2 * k ≤ Fintype.card α`, `r ≤ k`, and `i ≤ k`, every
`v ∈ harmonicSubspace α k i` is an eigenvector with eigenvalue
`(-1) ^ i * (k - i).choose r * (Fintype.card α - k - i + r).choose (k - i)`. -/
theorem disjPairOp_apply_of_mem_harmonicSubspace {k r i : ℕ} (h2k : 2 * k ≤ Fintype.card α)
    (hrk : r ≤ k) (hik : i ≤ k) {v : Space α k} (hv : v ∈ harmonicSubspace α k i) :
    disjPairOp k r v = ((-1 : ℝ) ^ i * ((k - i).choose r : ℝ) *
      ((Fintype.card α - k - i + r).choose (k - i) : ℝ)) • v := by
  have hsn : Fintype.card α - (k - r) - i = Fintype.card α - k - i + r := by omega
  cases i with
  | zero =>
    rcases hv with ⟨y, rfl⟩; rw [disjPairOp_eq_inclOpAdj_comp_disjOp]
    have hWbar : disjOp (k - r) k (inclOpAdj 0 k y) =
        ((Fintype.card α - (k - r) - 0).choose k : ℝ) • inclOpAdj 0 (k - r) y := by
      ext S; rw [disjOp_comp_inclOpAdj_eq (Nat.zero_le k) y S]
      simp only [Nat.sub_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, inclOpAdj_apply]
      congr 1; exact sum_congr rfl fun T _ ↦ by simp [card_eq_zero.mp T.property]
    rw [hWbar, map_smul, inclOpAdj_comp_inclOpAdj (Nat.zero_le _), smul_smul]
    simp only [pow_zero, one_mul, Nat.sub_zero, hsn]
    rw [← Nat.choose_symm (Nat.sub_le k r), Nat.sub_sub_self hrk, mul_comm]
  | succ i' =>
    rcases mem_harmonicSubspace_succ_exists_ker (Nat.succ_pos i') hv with ⟨y, hyker, rfl⟩
    rw [disjPairOp_eq_inclOpAdj_comp_disjOp]
    have hWbar : disjOp (k - r) k (inclOpAdj (i' + 1) k y) =
        (((Fintype.card α - (k - r) - (i' + 1)).choose (k - (i' + 1)) : ℝ) *
          (-1 : ℝ) ^ (i' + 1)) • inclOpAdj (i' + 1) (k - r) y := by
      ext S
      rw [disjOp_comp_inclOpAdj_eq hik y S, disj_sum_of_ker_inclOp hyker (Nat.succ_pos i') S]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Nat.succ_eq_add_one]; ring
    rw [hWbar, map_smul, hsn]
    by_cases hir : i' + 1 ≤ k - r
    · rw [inclOpAdj_comp_inclOpAdj hir, smul_smul,
        show (k - (i' + 1)).choose (k - r - (i' + 1)) = (k - (i' + 1)).choose r by
          rw [← Nat.choose_symm (by omega : k - r - (i' + 1) ≤ k - (i' + 1))]; congr 1; omega]
      congr 1; ring
    · have hzero : inclOpAdj (i' + 1) (k - r) y = 0 := by
        ext S; rw [inclOpAdj_apply]; simp only [WithLp.ofLp_zero, Pi.zero_apply]
        exact sum_eq_zero fun T _ ↦ by
          simp [show ¬ T.val ⊆ S.val from fun h ↦ by
            have := card_le_card h; rw [T.property, S.property] at this; omega]
      rw [hzero, map_zero, smul_zero, Nat.choose_eq_zero_of_lt (by omega : k - (i' + 1) < r),
        Nat.cast_zero, mul_zero, zero_mul, zero_smul]

end Subspaces

/-! ### Non-vacuity and eigenvalue witnesses on `Fin 4` -/

private def finFourWeight (x : Fin 4) : ℝ :=
  if x = 0 then 1 else if x = 1 then -1 else 0

private noncomputable def finFourKerVec : Space (Fin 4) 1 :=
  WithLp.toLp 2 fun S ↦ ∑ x ∈ S.val, finFourWeight x

private lemma finFourKerVec_mem_ker : inclOp 0 1 finFourKerVec = 0 := by
  ext R
  rw [inclOp_apply]
  have hR : R.val = ∅ := card_eq_zero.mp R.property
  simp only [hR, empty_subset, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
  have hsum : ∑ A : Slice (Fin 4) 1, finFourKerVec A = ∑ x : Fin 4, finFourWeight x := by
    refine (Finset.sum_bij (fun x _ ↦ ⟨{x}, card_singleton x⟩) ?_ ?_ ?_ ?_).symm
    · intro x _; exact mem_univ _
    · intro x₁ _ x₂ _ h; exact singleton_injective (congrArg Subtype.val h)
    · intro S _
      rcases card_eq_one.mp S.property with ⟨x, hx⟩
      exact ⟨x, mem_univ x, Subtype.ext hx.symm⟩
    · intro x _; simp [finFourKerVec]
  rw [hsum, Fin.sum_univ_four]
  norm_num [finFourWeight]

private noncomputable def finFourWitness : Space (Fin 4) 2 :=
  inclOpAdj 1 2 finFourKerVec

private lemma finFourWitness_mem : finFourWitness ∈ harmonicSubspace (Fin 4) 2 1 :=
  inclOpAdj_mem_harmonicSubspace_of_ker le_rfl finFourKerVec_mem_ker

private lemma finFourWitness_eval :
    finFourWitness ⟨{0, 2}, by decide⟩ = 1 := by
  rw [finFourWitness, inclOpAdj_one_apply]
  simp [finFourKerVec, finFourWeight]

/-- Concrete non-vacuity witness: `harmonicSubspace (Fin 4) 2 1` contains a nonzero vector. -/
theorem exists_ne_zero_mem_harmonicSubspace_fin_four :
    ∃ v : Space (Fin 4) 2, v ≠ 0 ∧ v ∈ harmonicSubspace (Fin 4) 2 1 := by
  refine ⟨finFourWitness, ?_, finFourWitness_mem⟩
  intro h0
  have h1 := finFourWitness_eval
  rw [h0] at h1
  norm_num at h1

/-- Concrete separation witness: the constant-one vector on `Slice (Fin 4) 2` does not lie in
`harmonicSubspace (Fin 4) 2 1`. -/
theorem exists_not_mem_harmonicSubspace_fin_four :
    ∃ v : Space (Fin 4) 2, v ∉ harmonicSubspace (Fin 4) 2 1 := by
  let e₀ : Space (Fin 4) 2 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  refine ⟨e₀, fun hmem ↦ ?_⟩
  have he0 : e₀ ∈ harmonicSubspace (Fin 4) 2 0 :=
    (mem_inclSubspace_zero_iff).mpr ⟨1, fun _ ↦ rfl⟩
  have horth : ⟪e₀, e₀⟫ = 0 :=
    harmonicSubspace_orthogonal (by decide) (by decide) (by decide) he0 hmem
  have hzero : e₀ = 0 := inner_self_eq_zero.mp horth
  have h1 : e₀ ⟨{0, 1}, by decide⟩ = 1 := rfl
  rw [hzero] at h1
  norm_num at h1

/-- Concrete eigenvalue evaluation on `Fin 4` (`k = 2`, `i = 1`): `disjPairOp 2 0` scales the
harmonic witness by `-1` and `disjPairOp 2 1` scales it by `-2`. -/
theorem disjPairOp_witness_fin_four :
    ∃ v : Space (Fin 4) 2, v ≠ 0 ∧ v ∈ harmonicSubspace (Fin 4) 2 1 ∧
      disjPairOp 2 0 v = (-1 : ℝ) • v ∧ disjPairOp 2 1 v = (-2 : ℝ) • v := by
  refine ⟨finFourWitness, ?_, finFourWitness_mem, ?_, ?_⟩
  · intro h0; have h1 := finFourWitness_eval; rw [h0] at h1; norm_num at h1
  · have h := disjPairOp_apply_of_mem_harmonicSubspace (k := 2) (r := 0) (i := 1)
      (by simp) (by decide) (by decide) finFourWitness_mem
    simpa [Fintype.card_fin] using h
  · have h := disjPairOp_apply_of_mem_harmonicSubspace (k := 2) (r := 1) (i := 1)
      (by simp) (by decide) (by decide) finFourWitness_mem
    rw [Fintype.card_fin] at h
    norm_num [neg_smul] at h ⊢
    exact h

end Johnson
