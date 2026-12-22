module

public import PaperLib.Algebra.LinearRecurrence.BinetOperator
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Kalman's Generalized Binet Formula for Fundamental Recurrence Sequences

This module develops Kalman's (1982) generalized Binet formula for the fundamental solution
sequence of a homogeneous constant-coefficient linear recurrence `E : LinearRecurrence K` over any
field `K`: if `E` has positive order `k = E.order` and its characteristic polynomial `E.charPoly`
splits into `k` distinct linear factors `∏ i : Fin k, (X - C (α i))`, then the unique solution
`u = E.fundamentalSeq h` with initial values `u 0 = ⋯ = u (k - 2) = 0` and `u (k - 1) = 1`
satisfies
`u n = ∑ i : Fin k, (α i) ^ n / E.charPoly.derivative.eval (α i)`
for every `n : ℕ`.

We also establish the `Separable`/`Splits` formulation summing over `E.charPoly.roots.toFinset`,
the negative-index (`zpow`) extension when `E.charPoly.eval 0 ≠ 0`, an explicit application to the
Fibonacci recurrence over `ℝ`, and a counterexample on `(X - 1) ^ 2` showing that distinctness of
characteristic roots cannot be omitted.

## Main declarations

* `LinearRecurrence.fundamentalInit`: standard fundamental initial vector
  `Pi.single ⟨E.order - 1, _⟩ 1 : Fin E.order → R`.
* `LinearRecurrence.fundamentalSeq`: unique fundamental solution `E.mkSol (E.fundamentalInit h)`.
* `LinearRecurrence.charPoly_eq_nodal_of_eq_prod`,
  `LinearRecurrence.eval_derivative_charPoly_eq_prod_sub`,
  `LinearRecurrence.eval_derivative_charPoly_ne_zero`: nodal polynomial identification and
  nonvanishing of `E.charPoly.derivative` at distinct characteristic roots.
* `LinearRecurrence.sum_pow_div_eval_derivative_charPoly`: Euler–Lagrange partial-fraction
  identity for `d < E.order`.
* `LinearRecurrence.fundamentalSeq_eq_sum_pow_div_derivative`,
  `LinearRecurrence.fundamentalSeq_eq_binetSeq`,
  `LinearRecurrence.fundamentalSeq_eq_sum_roots_div_derivative`: Kalman's generalized Binet
  formula over arbitrary fields, both for an indexed root tuple and for `Splits`/`Separable`
  characteristic polynomials.
* `LinearRecurrence.fundamentalSeq_eq_sum_zpow_div_derivative`,
  `LinearRecurrence.sum_zpow_div_eval_derivative_recurrence`: integer-indexed extension when
  `E.charPoly.eval 0 ≠ 0`.
* `LinearRecurrence.fundamentalSeq_fib_real`,
  `LinearRecurrence.not_exists_coeff_fundamentalSeq_double_one`: Fibonacci example and
  repeated-root counterexample.

## References

* Gersica Freitas, Alessandra Kreutz, Jean Lelis, Elaine Silva, *On the Sequences of
  $(q,k)$-Generalized Fibonacci Numbers*, arXiv:2211.08941 (2022) (source licensed under CC BY
  4.0).
-/

open Finset Polynomial

namespace LinearRecurrence

section FundamentalSeq

variable {R : Type*} [CommSemiring R]

/-- The fundamental initial vector `(0, ..., 0, 1) : Fin E.order → R` for a positive-order linear
recurrence `E`, equal to `1` at `E.order - 1` and `0` at all earlier indices. -/
@[expose] public def fundamentalInit (E : LinearRecurrence R) (h : 0 < E.order) :
    Fin E.order → R :=
  Pi.single ⟨E.order - 1, Nat.sub_lt h zero_lt_one⟩ 1

/-- Definitional formula for `LinearRecurrence.fundamentalInit`. -/
public theorem fundamentalInit_def (E : LinearRecurrence R) (h : 0 < E.order) :
    E.fundamentalInit h = Pi.single ⟨E.order - 1, Nat.sub_lt h zero_lt_one⟩ 1 :=
  rfl

/-- Below `E.order - 1`, `LinearRecurrence.fundamentalInit` evaluates to `0`. -/
@[simp, grind =]
public theorem fundamentalInit_apply_of_lt (E : LinearRecurrence R) (h : 0 < E.order)
    {i : Fin E.order} (hi : (i : ℕ) < E.order - 1) : E.fundamentalInit h i = 0 := by
  classical
  rw [fundamentalInit_def, Pi.single_apply, ite_eq_right_iff]
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only at hval
  omega

/-- At `E.order - 1`, `LinearRecurrence.fundamentalInit` evaluates to `1`. -/
@[simp, grind =]
public theorem fundamentalInit_apply_pred_order (E : LinearRecurrence R) (h : 0 < E.order) :
    E.fundamentalInit h ⟨E.order - 1, Nat.sub_lt h zero_lt_one⟩ = 1 := by
  classical
  rw [fundamentalInit_def, Pi.single_eq_same]

/-- The fundamental solution sequence of a positive-order linear recurrence `E`, uniquely
determined by `u 0 = ⋯ = u (E.order - 2) = 0` and `u (E.order - 1) = 1`. -/
@[expose] public def fundamentalSeq (E : LinearRecurrence R) (h : 0 < E.order) : ℕ → R :=
  E.mkSol (E.fundamentalInit h)

/-- Definitional formula for `LinearRecurrence.fundamentalSeq`. -/
public theorem fundamentalSeq_def (E : LinearRecurrence R) (h : 0 < E.order) :
    E.fundamentalSeq h = E.mkSol (E.fundamentalInit h) :=
  rfl

/-- `LinearRecurrence.fundamentalSeq` is a solution of `E`. -/
public theorem isSolution_fundamentalSeq (E : LinearRecurrence R) (h : 0 < E.order) :
    E.IsSolution (E.fundamentalSeq h) :=
  E.is_sol_mkSol (E.fundamentalInit h)

/-- For `n < E.order - 1`, `E.fundamentalSeq h n = 0`. -/
@[simp, grind =]
public theorem fundamentalSeq_of_lt (E : LinearRecurrence R) (h : 0 < E.order) {n : ℕ}
    (hn : n < E.order - 1) : E.fundamentalSeq h n = 0 := by
  have hlt : n < E.order := lt_of_lt_of_le hn (Nat.sub_le E.order 1)
  rw [fundamentalSeq_def]
  exact (E.mkSol_eq_init (E.fundamentalInit h) ⟨n, hlt⟩).trans
    (E.fundamentalInit_apply_of_lt h hn)

/-- At `n = E.order - 1`, `E.fundamentalSeq h (E.order - 1) = 1`. -/
@[simp, grind =]
public theorem fundamentalSeq_pred_order (E : LinearRecurrence R) (h : 0 < E.order) :
    E.fundamentalSeq h (E.order - 1) = 1 := by
  have hlt : E.order - 1 < E.order := Nat.sub_lt h zero_lt_one
  rw [fundamentalSeq_def]
  exact (E.mkSol_eq_init (E.fundamentalInit h) ⟨E.order - 1, hlt⟩).trans
    (E.fundamentalInit_apply_pred_order h)

end FundamentalSeq

section KalmanBinet

variable {K : Type*} [Field K]

/-- When `E.charPoly = ∏ i : Fin E.order, (X - C (α i))`, `E.charPoly` coincides with
`Lagrange.nodal Finset.univ α`. -/
theorem charPoly_eq_nodal_of_eq_prod {E : LinearRecurrence K} {α : Fin E.order → K}
    (hchar : E.charPoly = ∏ i : Fin E.order, (X - C (α i))) :
    E.charPoly = Lagrange.nodal Finset.univ α := by
  simpa only [Lagrange.nodal] using hchar

/-- Derivative product formula at each root `α i` when `E.charPoly` splits as
`∏ i, (X - C (α i))`. -/
theorem eval_derivative_charPoly_eq_prod_sub {E : LinearRecurrence K} {α : Fin E.order → K}
    (hchar : E.charPoly = ∏ i : Fin E.order, (X - C (α i))) (i : Fin E.order) :
    E.charPoly.derivative.eval (α i) = ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  classical
  rw [charPoly_eq_nodal_of_eq_prod hchar,
    Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal]

/-- When `E.charPoly = ∏ i, (X - C (α i))` with `α` injective, `E.charPoly.derivative` does not
vanish at any root `α i`. -/
theorem eval_derivative_charPoly_ne_zero {E : LinearRecurrence K} {α : Fin E.order → K}
    (hinj : Function.Injective α)
    (hchar : E.charPoly = ∏ i : Fin E.order, (X - C (α i))) (i : Fin E.order) :
    E.charPoly.derivative.eval (α i) ≠ 0 := by
  classical
  rw [eval_derivative_charPoly_eq_prod_sub hchar i, Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hj).symm)

/-- Euler–Lagrange partial-fraction identity for `E.charPoly` with distinct roots: for
`d < E.order`,
`∑ i, (α i) ^ d / E.charPoly.derivative.eval (α i) = if d = E.order - 1 then 1 else 0`. -/
theorem sum_pow_div_eval_derivative_charPoly {E : LinearRecurrence K} {α : Fin E.order → K}
    (hinj : Function.Injective α)
    (hchar : E.charPoly = ∏ i : Fin E.order, (X - C (α i))) {d : ℕ} (hd : d < E.order) :
    (∑ i : Fin E.order, (α i) ^ d / E.charPoly.derivative.eval (α i)) =
      if d = E.order - 1 then 1 else 0 := by
  classical
  have hdeg :
      ((X : K[X]) ^ d).degree < (#(Finset.univ : Finset (Fin E.order)) : WithBot ℕ) := by
    simp [hd]
  have hlag := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin E.order))) (v := α)
    hinj.injOn hdeg
  simp only [Finset.card_univ, Fintype.card_fin, eval_pow, eval_X, coeff_X_pow] at hlag
  have hsum : (∑ i : Fin E.order, (α i) ^ d / E.charPoly.derivative.eval (α i)) =
      ∑ i : Fin E.order, (α i) ^ d / ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_derivative_charPoly_eq_prod_sub hchar i]
  rw [hsum, ← hlag]
  by_cases hdk : d = E.order - 1
  · subst hdk
    simp
  · have hkd : ¬(E.order - 1 = d) := Ne.symm hdk
    simp [hdk, hkd]

/-- **Kalman's generalized Binet formula**: over any field `K`, if `E : LinearRecurrence K` has
positive order `0 < E.order` and `E.charPoly = ∏ i, (X - C (α i))` for an injective root tuple
`α : Fin E.order → K`, then
`E.fundamentalSeq h n = ∑ i : Fin E.order, (α i) ^ n / E.charPoly.derivative.eval (α i)`
for all `n : ℕ`. -/
theorem fundamentalSeq_eq_sum_pow_div_derivative {E : LinearRecurrence K} (h : 0 < E.order)
    {α : Fin E.order → K} (hinj : Function.Injective α)
    (hchar : E.charPoly = ∏ i : Fin E.order, (X - C (α i))) (n : ℕ) :
    E.fundamentalSeq h n =
      ∑ i : Fin E.order, (α i) ^ n / E.charPoly.derivative.eval (α i) := by
  let v : ℕ → K := fun m ↦ ∑ i : Fin E.order, (α i) ^ m / E.charPoly.derivative.eval (α i)
  have hroots : ∀ i : Fin E.order, E.charPoly.IsRoot (α i) := fun i ↦ by
    rw [IsRoot.def, hchar, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hv_binet : v = binetSeq (fun i ↦ (E.charPoly.derivative.eval (α i))⁻¹) α := by
    ext m
    simp only [v, binetSeq_apply, div_eq_mul_inv, mul_comm]
  have hv_sol : E.IsSolution v := by
    rw [hv_binet]
    exact isSolution_binetSeq hroots
  have heq : E.fundamentalSeq h = v := by
    refine (E.eq_iff_eqOn_range_order (E.fundamentalSeq h) v
      (E.isSolution_fundamentalSeq h) hv_sol).mpr fun d hd ↦ ?_
    have hd_lt : d < E.order := Finset.mem_range.mp hd
    have hsum := sum_pow_div_eval_derivative_charPoly hinj hchar hd_lt
    change E.fundamentalSeq h d = v d
    have hvd : v d = if d = E.order - 1 then 1 else 0 := hsum
    rw [hvd]
    by_cases hde : d = E.order - 1
    · subst hde
      simp [E.fundamentalSeq_pred_order h]
    · have hlt : d < E.order - 1 := by omega
      simp [hde, E.fundamentalSeq_of_lt h hlt]
  exact congrFun heq n

/-- Kalman's formula expressed via `LinearRecurrence.binetSeq`. -/
theorem fundamentalSeq_eq_binetSeq {E : LinearRecurrence K} (h : 0 < E.order)
    {α : Fin E.order → K} (hinj : Function.Injective α)
    (hchar : E.charPoly = ∏ i : Fin E.order, (X - C (α i))) (n : ℕ) :
    E.fundamentalSeq h n =
      binetSeq (fun i ↦ (E.charPoly.derivative.eval (α i))⁻¹) α n := by
  rw [fundamentalSeq_eq_sum_pow_div_derivative h hinj hchar n, binetSeq_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv, mul_comm]

/-- **Kalman's generalized Binet formula (`Splits` and `Separable` form)**: if `E.charPoly`
splits and is separable over `K`, then for all `n : ℕ`,
`E.fundamentalSeq h n = ∑ r ∈ E.charPoly.roots.toFinset, r ^ n / E.charPoly.derivative.eval r`. -/
theorem fundamentalSeq_eq_sum_roots_div_derivative [DecidableEq K] {E : LinearRecurrence K}
    (h : 0 < E.order) (hsplit : E.charPoly.Splits) (hsep : E.charPoly.Separable) (n : ℕ) :
    E.fundamentalSeq h n =
      ∑ r ∈ E.charPoly.roots.toFinset, r ^ n / E.charPoly.derivative.eval r := by
  have hnodup : E.charPoly.roots.Nodup :=
    (Polynomial.nodup_roots_iff_of_splits E.charPoly_monic.ne_zero hsplit).mpr hsep
  have hcard : E.charPoly.roots.toFinset.card = E.order := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
      natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]
  let e : Fin E.order ≃ E.charPoly.roots.toFinset :=
    (E.charPoly.roots.toFinset.equivFinOfCardEq hcard).symm
  let α : Fin E.order → K := fun i ↦ (e i).val
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have hprod : E.charPoly = ∏ i : Fin E.order, (X - C (α i)) := by
    have hsplit_prod := hsplit.eq_prod_roots
    rw [E.charPoly_monic.leadingCoeff, C_1, one_mul] at hsplit_prod
    have hval : E.charPoly.roots.toFinset.val = E.charPoly.roots :=
      Multiset.dedup_eq_self.mpr hnodup
    have hfinset : (E.charPoly.roots.map fun a ↦ X - C a).prod =
        ∏ r ∈ E.charPoly.roots.toFinset, (X - C r) := by
      change _ = (E.charPoly.roots.toFinset.val.map fun a ↦ X - C a).prod
      rw [hval]
    have hbij : ∏ i : Fin E.order, (X - C (α i)) =
        ∏ r ∈ E.charPoly.roots.toFinset, (X - C r) :=
      Finset.prod_bij (fun i _ ↦ α i) (fun i _ ↦ (e i).property)
        (fun _ _ _ _ hEq ↦ hinj hEq)
        (fun r hr ↦ ⟨e.symm ⟨r, hr⟩, Finset.mem_univ _, by simp [α]⟩)
        (fun _ _ ↦ rfl)
    exact hsplit_prod.trans (hfinset.trans hbij.symm)
  rw [fundamentalSeq_eq_sum_pow_div_derivative h hinj hprod n]
  refine Finset.sum_bij (fun i _ ↦ α i) (fun i _ ↦ (e i).property) (fun _ _ _ _ hEq ↦ hinj hEq)
    (fun r hr ↦ ⟨e.symm ⟨r, hr⟩, Finset.mem_univ _, by simp [α]⟩) (fun _ _ ↦ rfl)

/-- Integer-indexed Kalman `zpow` formula for nonnegative indices `0 ≤ m`. -/
theorem fundamentalSeq_eq_sum_zpow_div_derivative {E : LinearRecurrence K} (h : 0 < E.order)
    {α : Fin E.order → K} (hinj : Function.Injective α)
    (hchar : E.charPoly = ∏ i : Fin E.order, (X - C (α i)))
    {m : ℤ} (hm : 0 ≤ m) :
    E.fundamentalSeq h m.toNat =
      ∑ i : Fin E.order, (α i) ^ m / E.charPoly.derivative.eval (α i) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩
  simpa only [Int.toNat_natCast, zpow_natCast] using
    fundamentalSeq_eq_sum_pow_div_derivative h hinj hchar n

/-- When `E.charPoly.eval 0 ≠ 0` and `E.charPoly = ∏ i, (X - C (α i))`, the integer-indexed
Kalman `zpow` sum satisfies the recurrence of `E` at every integer `m : ℤ`. -/
theorem sum_zpow_div_eval_derivative_recurrence {E : LinearRecurrence K}
    {α : Fin E.order → K} (hchar : E.charPoly = ∏ i : Fin E.order, (X - C (α i)))
    (h0 : E.charPoly.eval 0 ≠ 0) (m : ℤ) :
    (∑ i : Fin E.order, (α i) ^ (m + (E.order : ℤ)) / E.charPoly.derivative.eval (α i)) =
      ∑ j : Fin E.order, E.coeffs j *
        ∑ i : Fin E.order, (α i) ^ (m + (j : ℤ)) / E.charPoly.derivative.eval (α i) := by
  have hα_ne : ∀ i : Fin E.order, α i ≠ 0 := fun i hi ↦ by
    have hr : E.charPoly.IsRoot (α i) := by
      rw [IsRoot.def, hchar, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hi] at hr
    exact h0 hr.eq_zero
  have hpow : ∀ i : Fin E.order,
      (α i) ^ (m + (E.order : ℤ)) =
        ∑ j : Fin E.order, E.coeffs j * (α i) ^ (m + (j : ℤ)) := by
    intro i
    have hr : E.charPoly.IsRoot (α i) := by
      rw [IsRoot.def, hchar, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hgeom := (E.geom_sol_iff_root_charPoly (α i)).mpr hr 0
    simp only [zero_add] at hgeom
    calc
      (α i) ^ (m + (E.order : ℤ)) = (α i) ^ m * (α i) ^ E.order := by
        rw [zpow_add₀ (hα_ne i), zpow_natCast]
      _ = (α i) ^ m * ∑ j : Fin E.order, E.coeffs j * (α i) ^ (j : ℕ) := by rw [hgeom]
      _ = ∑ j : Fin E.order, E.coeffs j * (α i) ^ (m + (j : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zpow_add₀ (hα_ne i), zpow_natCast]
        ring
  simp_rw [hpow, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end KalmanBinet

section Witnesses

/-- Positive witness on `ℝ`: the Fibonacci recurrence `u (n + 2) = u (n + 1) + u n` has
`fundamentalSeq` equal to `Nat.fib n` and satisfies Kalman's Binet formula with roots `φ` and
`ψ = 1 - φ`. -/
theorem fundamentalSeq_fib_real (n : ℕ) :
    let E : LinearRecurrence ℝ := ⟨2, ![1, 1]⟩
    let φ : ℝ := Real.goldenRatio
    let ψ : ℝ := 1 - Real.goldenRatio
    (Nat.fib n : ℝ) = E.fundamentalSeq (by decide) n ∧
      E.fundamentalSeq (by decide) n =
        φ ^ n / (2 * φ - 1) + ψ ^ n / (2 * ψ - 1) := by
  dsimp only
  let E : LinearRecurrence ℝ := ⟨2, ![1, 1]⟩
  let φ : ℝ := Real.goldenRatio
  let ψ : ℝ := 1 - Real.goldenRatio
  let α : Fin 2 → ℝ := ![φ, ψ]
  have hfib_sol : E.IsSolution (fun m : ℕ ↦ (Nat.fib m : ℝ)) := by
    intro m
    simp only [E, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_add, Nat.fib_add_two, one_mul, add_zero]
  have hfib_eq : E.fundamentalSeq (by decide) n = (Nat.fib n : ℝ) := by
    have heq := (E.eq_iff_eqOn_range_order (E.fundamentalSeq (by decide))
      (fun m : ℕ ↦ (Nat.fib m : ℝ)) (E.isSolution_fundamentalSeq (by decide)) hfib_sol).mpr
      fun d hd ↦ by
        have hd' : d ∈ Finset.range E.order := hd
        rw [Finset.mem_range] at hd'
        change E.fundamentalSeq (by decide) d = (Nat.fib d : ℝ)
        rcases d with _ | _ | d
        · rw [E.fundamentalSeq_of_lt (by decide) (n := 0) (by decide), Nat.fib_zero, Nat.cast_zero]
        · simpa [E] using E.fundamentalSeq_pred_order (by decide)
        · exfalso; simp [E] at hd'
    exact congrFun heq n
  have hchar : E.charPoly = ∏ i : Fin 2, (X - C (α i)) := by
    rw [charPoly, Fin.sum_univ_two, Fin.prod_univ_two]
    simp only [E, α, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
      ← C_mul_X_pow_eq_monomial, map_one]
    have hsum : φ + ψ = 1 := by dsimp [φ, ψ]; ring
    have hprod : φ * ψ = -1 := by
      dsimp [φ, ψ]
      nlinarith [Real.goldenRatio_sq]
    have hexp : (X - C φ) * (X - C ψ) = X ^ 2 - C (φ + ψ) * X + C (φ * ψ) := by
      simp only [map_add, map_mul]
      ring
    rw [hexp, hsum, hprod]
    simp only [pow_zero, mul_one, pow_one, one_mul, map_one, map_neg]
    ring
  have hinj : Function.Injective α := by
    have hne : φ ≠ ψ := by
      have h1 : 1 < φ := Real.one_lt_goldenRatio
      dsimp [φ, ψ]
      linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [α, hne, hne.symm] at hij ⊢
  have hkal := fundamentalSeq_eq_sum_pow_div_derivative (by decide : 0 < E.order) hinj hchar n
  have hderiv : E.charPoly.derivative = 2 * X - 1 := by
    rw [charPoly, Fin.sum_univ_two]
    simp only [E, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_zero, pow_one]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_one, derivative_X,
      Nat.cast_ofNat, map_ofNat]
    ring
  rw [Fin.sum_univ_two, hderiv] at hkal
  simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, eval_sub, eval_mul, eval_ofNat,
    eval_X, eval_one] at hkal
  exact ⟨hfib_eq.symm, hkal⟩

/-- Sharpness witness for separability in Kalman's formula: for `E.charPoly = (X - 1) ^ 2` over
`ℚ`, the fundamental sequence satisfies `u n = n`, so no linear combination of powers of the sole
root `1` can represent `u`. -/
theorem not_exists_coeff_fundamentalSeq_double_one :
    let E : LinearRecurrence ℚ := ⟨2, ![-1, 2]⟩
    E.charPoly = (X - 1) ^ 2 ∧
      ¬ ∃ c : ℚ → ℚ, ∀ n : ℕ,
        E.fundamentalSeq (by decide) n = ∑ r ∈ E.charPoly.roots.toFinset, c r * r ^ n := by
  dsimp only
  let E : LinearRecurrence ℚ := ⟨2, ![-1, 2]⟩
  have hchar : E.charPoly = (X - 1) ^ 2 := by
    rw [charPoly, Fin.sum_univ_two]
    simp only [E, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← C_mul_X_pow_eq_monomial, pow_zero, pow_one, mul_one, map_neg, map_one, map_ofNat]
    ring
  refine ⟨hchar, fun ⟨c, hc⟩ ↦ ?_⟩
  have hroots : E.charPoly.roots.toFinset = {1} := by
    rw [hchar, roots_pow, show (1 : ℚ[X]) = C 1 from rfl, roots_X_sub_C]
    ext r
    simp
  have h1 := hc 1
  have h2 := hc 2
  rw [hroots, Finset.sum_singleton, one_pow, mul_one] at h1 h2
  have hf0 : E.fundamentalSeq (by decide) 0 = 0 := E.fundamentalSeq_of_lt (by decide) (by decide)
  have hf1 : E.fundamentalSeq (by decide) 1 = 1 := E.fundamentalSeq_pred_order (by decide)
  have hf2 : E.fundamentalSeq (by decide) 2 = 2 := by
    have hsol := E.isSolution_fundamentalSeq (by decide) 0
    simp only [E, zero_add, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, hf0, hf1] at hsol
    linarith
  rw [hf1] at h1
  rw [hf2] at h2
  linarith

end Witnesses

end LinearRecurrence
