module

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import PaperLib.NumberTheory.MulChar.DavenportHasse

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Polynomial Möbius and Liouville Functions, Divisor Inversion, and Degree-Slice Sums

Over an arbitrary field `F`, `F[X]` is a unique factorization domain whose normalized prime factors
are the monic irreducible polynomials. This module defines the prime-factor counting functions
`polyBigOmega` ($\Omega$) and `polyOmega` ($\omega$), the polynomial Möbius function `polyMoebius`
($\mu$), and the polynomial Liouville function `polyLiouville` ($\lambda$), proving
multiplicativity, monic divisor Möbius inversion, exact degree-slice sums over a finite field `F`,
and the generating-series bound for coprime degree-slice Möbius sums modulo a monic polynomial `Q`.

## Main declarations

* `PaperLib.Polynomial.polyBigOmega`, `PaperLib.Polynomial.polyOmega`: total and distinct monic
  irreducible factor counts on `F[X]` (`0` at `0`), additivity, and
  `polyOmega f ≤ polyBigOmega f ≤ f.natDegree`.
* `PaperLib.Polynomial.polyMoebius`, `PaperLib.Polynomial.polyLiouville`: polynomial Möbius and
  Liouville functions `F[X] → ℤ`, multiplicativity, and
  `PaperLib.Polynomial.prod_polyMoebius_mul_prod_polyMoebius`.
* `PaperLib.Polynomial.sum_monicDivisors_polyMoebius`,
  `PaperLib.Polynomial.sum_monicDivisors_sq_dvd_polyMoebius`: monic divisor Möbius inversion and
  squarefree indicator sieve for `f ≠ 0`.
* `PaperLib.Polynomial.sum_monicOfDegreeFinset_polyMoebius_zero`,
  `PaperLib.Polynomial.sum_monicOfDegreeFinset_polyMoebius_one`,
  `PaperLib.Polynomial.sum_monicOfDegreeFinset_polyMoebius_of_two_le`,
  `PaperLib.Polynomial.sum_monicOfDegreeFinset_if_squarefree`,
  `PaperLib.Polynomial.sum_monicOfDegreeFinset_squarefree_indicator`,
  `PaperLib.Polynomial.card_monicOfDegreeFinset_filter_squarefree`,
  `PaperLib.Polynomial.abs_sum_monicOfDegreeFinset_coprime_polyMoebius_le`: exact degree-slice sums,
  unified squarefree degree-slice sieve, and coprime degree-slice Möbius bound over finite fields,
  with `ZMod 2` and `ZMod 3` benchmarks.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### 1. Prime-Factor Counting Functions `polyBigOmega` and `polyOmega` -/

section OmegaField
variable {F : Type*} [Field F]

/-- Total number of irreducible factors `Ω(f)` of `f ∈ F[X]` with multiplicity (`0` at `0`). -/
noncomputable def polyBigOmega (f : F[X]) : ℕ := by
  classical exact if f = 0 then 0 else (UniqueFactorizationMonoid.normalizedFactors f).card

/-- Defining unfolding of `PaperLib.Polynomial.polyBigOmega`. -/
theorem polyBigOmega_def (f : F[X]) :
    polyBigOmega f = by
      classical exact if f = 0 then 0 else (UniqueFactorizationMonoid.normalizedFactors f).card :=
  by rfl

private lemma normalizedFactors_eq_of_associated [DecidableEq F] {f g : F[X]} (h : Associated f g) :
    UniqueFactorizationMonoid.normalizedFactors f =
      UniqueFactorizationMonoid.normalizedFactors g := by
  by_cases hf : f = 0; · rw [hf, h.eq_zero_iff.mp hf]
  have hg : g ≠ 0 := fun hg0 ↦ hf (h.eq_zero_iff.mpr hg0)
  exact le_antisymm
    ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hf hg).mp h.dvd)
    ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hg hf).mp h.symm.dvd)

private lemma polyBigOmega_eq_card_classical (f : F[X]) :
    polyBigOmega f = (by classical exact (UniqueFactorizationMonoid.normalizedFactors f).card) := by
  classical
  unfold polyBigOmega; split_ifs with hf
  · rw [hf, UniqueFactorizationMonoid.normalizedFactors_zero, Multiset.card_zero]
  · rfl

private lemma polyBigOmega_of_isUnit {f : F[X]} (hf : IsUnit f) : polyBigOmega f = 0 := by
  classical rw [polyBigOmega_eq_card_classical,
    UniqueFactorizationMonoid.normalizedFactors_of_isUnit hf, Multiset.card_zero]

private lemma polyBigOmega_associated {f g : F[X]} (h : Associated f g) :
    polyBigOmega f = polyBigOmega g := by
  classical rw [polyBigOmega_eq_card_classical, polyBigOmega_eq_card_classical,
    normalizedFactors_eq_of_associated h]

@[simp, grind =] theorem polyBigOmega_zero : polyBigOmega (0 : F[X]) = 0 := by
  classical simp [polyBigOmega_def]

@[simp, grind =] theorem polyBigOmega_one : polyBigOmega (1 : F[X]) = 0 :=
  polyBigOmega_of_isUnit isUnit_one

@[simp, grind =] theorem polyBigOmega_C (c : F) : polyBigOmega (C c) = 0 := by
  by_cases hc : c = 0 <;>
    [rw [hc, C_0, polyBigOmega_zero]; exact polyBigOmega_of_isUnit ((IsUnit.mk0 c hc).map C)]

/-- Scaling by a nonzero constant in `F` preserves `polyBigOmega`. -/
theorem polyBigOmega_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    polyBigOmega (C c * f) = polyBigOmega f :=
  polyBigOmega_associated (associated_unit_mul_left f _ ((IsUnit.mk0 c hc).map C))

/-- Complete additivity of `polyBigOmega` on nonzero polynomials in `F[X]`. -/
theorem polyBigOmega_mul {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyBigOmega (f * g) = polyBigOmega f + polyBigOmega g := by
  classical rw [polyBigOmega_eq_card_classical, polyBigOmega_eq_card_classical,
    polyBigOmega_eq_card_classical, UniqueFactorizationMonoid.normalizedFactors_mul hf hg,
    Multiset.card_add]

@[simp, grind =] theorem polyBigOmega_pow (f : F[X]) (k : ℕ) :
    polyBigOmega (f ^ k) = k * polyBigOmega f := by
  by_cases hf : f = 0; · rcases k with _ | k <;> simp [hf]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', polyBigOmega_mul hf (pow_ne_zero k hf), ih, Nat.succ_mul, add_comm]

/-- Every irreducible polynomial `P ∈ F[X]` has `polyBigOmega P = 1`. -/
theorem polyBigOmega_irreducible {P : F[X]} (hP : Irreducible P) : polyBigOmega P = 1 := by
  classical rw [polyBigOmega_eq_card_classical,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hP, Multiset.card_singleton]

/-- For every `f ∈ F[X]`, `polyBigOmega f ≤ f.natDegree`. -/
theorem polyBigOmega_le_natDegree (f : F[X]) : polyBigOmega f ≤ f.natDegree := by
  classical
  by_cases hf : f = 0; · simp [hf]
  rw [polyBigOmega_eq_card_classical, ← sum_natDegree_normalizedFactors f,
    show (UniqueFactorizationMonoid.normalizedFactors f).card =
      ((UniqueFactorizationMonoid.normalizedFactors f).map (fun _ ↦ 1)).sum by simp]
  exact Multiset.sum_map_le_sum_map _ _ fun P hP ↦
    ((Polynomial.mem_normalizedFactors_iff hf).mp hP).1.natDegree_pos

/-- Number of distinct monic irreducible factors `ω(f)` of `f ∈ F[X]` (`0` at `0`). -/
noncomputable def polyOmega (f : F[X]) : ℕ := by
  classical exact if f = 0 then 0 else (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card

/-- Defining unfolding of `PaperLib.Polynomial.polyOmega`. -/
theorem polyOmega_def (f : F[X]) : polyOmega f = by
    classical exact if f = 0 then 0
      else (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card := by rfl

private lemma polyOmega_eq_card_classical (f : F[X]) :
    polyOmega f =
      (by classical exact (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card) := by
  classical
  unfold polyOmega; split_ifs with hf
  · rw [hf, UniqueFactorizationMonoid.normalizedFactors_zero, Multiset.toFinset_zero,
      Finset.card_empty]
  · rfl

private lemma polyOmega_of_isUnit {f : F[X]} (hf : IsUnit f) : polyOmega f = 0 := by
  classical rw [polyOmega_eq_card_classical,
    UniqueFactorizationMonoid.normalizedFactors_of_isUnit hf, Multiset.toFinset_zero,
    Finset.card_empty]

private lemma polyOmega_pow {f : F[X]} {k : ℕ} (hk : k ≠ 0) : polyOmega (f ^ k) = polyOmega f := by
  classical rw [polyOmega_eq_card_classical, polyOmega_eq_card_classical,
    UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.toFinset_nsmul _ k hk]

@[simp, grind =] theorem polyOmega_zero : polyOmega (0 : F[X]) = 0 := by
  classical simp [polyOmega_def]

@[simp, grind =] theorem polyOmega_one : polyOmega (1 : F[X]) = 0 := polyOmega_of_isUnit isUnit_one

@[simp, grind =] theorem polyOmega_C (c : F) : polyOmega (C c) = 0 := by
  by_cases hc : c = 0 <;>
    [rw [hc, C_0, polyOmega_zero]; exact polyOmega_of_isUnit ((IsUnit.mk0 c hc).map C)]

/-- Scaling by a nonzero constant in `F` preserves `polyOmega`. -/
theorem polyOmega_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) : polyOmega (C c * f) = polyOmega f := by
  classical rw [polyOmega_eq_card_classical, polyOmega_eq_card_classical,
    normalizedFactors_eq_of_associated (associated_unit_mul_left f _ ((IsUnit.mk0 c hc).map C))]

/-- Every irreducible polynomial `P ∈ F[X]` has `polyOmega P = 1`. -/
theorem polyOmega_irreducible {P : F[X]} (hP : Irreducible P) : polyOmega P = 1 := by
  classical rw [polyOmega_eq_card_classical,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hP, Multiset.toFinset_singleton,
    Finset.card_singleton]

/-- On squarefree polynomials, `polyOmega` agrees with `polyBigOmega`. -/
theorem polyOmega_eq_polyBigOmega_of_squarefree {f : F[X]} (hf : Squarefree f) :
    polyOmega f = polyBigOmega f := by
  classical
  rw [polyOmega_eq_card_classical, polyBigOmega_eq_card_classical]
  exact Multiset.toFinset_card_of_nodup
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hf)

/-- For every `f ∈ F[X]`, `polyOmega f ≤ polyBigOmega f`. -/
theorem polyOmega_le_polyBigOmega (f : F[X]) : polyOmega f ≤ polyBigOmega f := by
  classical
  rw [polyOmega_eq_card_classical, polyBigOmega_eq_card_classical]
  exact Multiset.toFinset_card_le _

/-- For every `f ∈ F[X]`, `polyOmega f ≤ f.natDegree`. -/
theorem polyOmega_le_natDegree (f : F[X]) : polyOmega f ≤ f.natDegree :=
  (polyOmega_le_polyBigOmega f).trans (polyBigOmega_le_natDegree f)

end OmegaField

/-! ### 2. Polynomial Möbius and Liouville Functions -/

section MoebiusLiouville
variable {F : Type*} [Field F]

/-- Polynomial Möbius function `μ : F[X] → ℤ`, equal to `0` if `f = 0` or `f` is not squarefree,
and `(-1) ^ polyBigOmega f` when `f ≠ 0` is squarefree. -/
noncomputable def polyMoebius (f : F[X]) : ℤ :=
  let _ := Classical.propDecidable
  if f = 0 ∨ ¬ Squarefree f then 0 else (-1 : ℤ) ^ polyBigOmega f

/-- Defining unfolding of `PaperLib.Polynomial.polyMoebius`. -/
theorem polyMoebius_def (f : F[X]) [Decidable (f = 0 ∨ ¬ Squarefree f)] :
    polyMoebius f = if f = 0 ∨ ¬ Squarefree f then 0 else (-1 : ℤ) ^ polyBigOmega f := by
  unfold polyMoebius; split_ifs <;> rfl

/-- Polynomial Liouville function `λ : F[X] → ℤ`, equal to `0` at `0` and `(-1) ^ polyBigOmega f`
otherwise. -/
noncomputable def polyLiouville (f : F[X]) : ℤ :=
  let _ := Classical.propDecidable
  if f = 0 then 0 else (-1 : ℤ) ^ polyBigOmega f

/-- Defining unfolding of `PaperLib.Polynomial.polyLiouville`. -/
theorem polyLiouville_def (f : F[X]) [Decidable (f = 0)] :
    polyLiouville f = if f = 0 then 0 else (-1 : ℤ) ^ polyBigOmega f := by
  unfold polyLiouville; split_ifs <;> rfl

@[simp, grind =] theorem polyMoebius_zero : polyMoebius (0 : F[X]) = 0 := by
  classical rw [polyMoebius_def, ite_eq_left (Or.inl rfl)]

/-- `polyMoebius f = 0` whenever `f` is not squarefree. -/
theorem polyMoebius_eq_zero_of_not_squarefree {f : F[X]} (hf : ¬ Squarefree f) :
    polyMoebius f = 0 := by
  classical rw [polyMoebius_def, ite_eq_left (Or.inr hf)]

/-- For a nonzero squarefree polynomial `f`, `polyMoebius f = (-1) ^ polyBigOmega f`. -/
theorem polyMoebius_of_squarefree {f : F[X]} (hf0 : f ≠ 0) (hf : Squarefree f) :
    polyMoebius f = (-1 : ℤ) ^ polyBigOmega f := by
  classical rw [polyMoebius_def, ite_eq_right (not_or.mpr ⟨hf0, not_not.mpr hf⟩)]

private lemma polyMoebius_of_isUnit {f : F[X]} (hf : IsUnit f) : polyMoebius f = 1 := by
  rw [polyMoebius_of_squarefree hf.ne_zero hf.squarefree, polyBigOmega_of_isUnit hf, pow_zero]

private lemma polyMoebius_associated {f g : F[X]} (h : Associated f g) :
    polyMoebius f = polyMoebius g := by
  by_cases hsq : Squarefree f
  · have hsq_g : Squarefree g := h.squarefree_iff.mp hsq
    rw [polyMoebius_of_squarefree hsq.ne_zero hsq, polyMoebius_of_squarefree hsq_g.ne_zero hsq_g,
      polyBigOmega_associated h]
  · rw [polyMoebius_eq_zero_of_not_squarefree hsq,
      polyMoebius_eq_zero_of_not_squarefree (h.squarefree_iff.not.mp hsq)]

@[simp, grind =] theorem polyMoebius_one : polyMoebius (1 : F[X]) = 1 :=
  polyMoebius_of_isUnit isUnit_one

/-- For every nonzero scalar `c ∈ F`, `polyMoebius (C c) = 1`. -/
theorem polyMoebius_C {c : F} (hc : c ≠ 0) : polyMoebius (C c) = 1 :=
  polyMoebius_of_isUnit ((IsUnit.mk0 c hc).map C)

/-- Scaling by a nonzero constant in `F` preserves `polyMoebius`. -/
theorem polyMoebius_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    polyMoebius (C c * f) = polyMoebius f :=
  polyMoebius_associated (associated_unit_mul_left f _ ((IsUnit.mk0 c hc).map C))

/-- Every irreducible polynomial `P ∈ F[X]` has `polyMoebius P = -1`. -/
theorem polyMoebius_irreducible {P : F[X]} (hP : Irreducible P) : polyMoebius P = -1 := by
  rw [polyMoebius_of_squarefree hP.ne_zero hP.squarefree, polyBigOmega_irreducible hP, pow_one]

/-- For `k ≥ 2` and any non-unit `f ∈ F[X]`, `polyMoebius (f ^ k) = 0`. -/
theorem polyMoebius_pow_of_two_le {f : F[X]} {k : ℕ} (hk : 2 ≤ k) (hf : ¬ IsUnit f) :
    polyMoebius (f ^ k) = 0 := by
  refine polyMoebius_eq_zero_of_not_squarefree fun hsq ↦ hf (hsq f ?_)
  rw [← sq]; exact pow_dvd_pow f hk

/-- Prime-power evaluation of `polyMoebius`: `1` at `k = 0`, `-1` at `k = 1`, `0` at `k ≥ 2`. -/
theorem polyMoebius_prime_pow {P : F[X]} (hP : Irreducible P) (k : ℕ) :
    polyMoebius (P ^ k) = if k = 0 then 1 else if k = 1 then -1 else 0 := by
  rcases k with _ | _ | k
  · simp
  · simpa using polyMoebius_irreducible hP
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact polyMoebius_pow_of_two_le (by omega) hP.not_isUnit

/-- Multiplicativity of `polyMoebius` on coprime polynomials in `F[X]`. -/
theorem polyMoebius_mul_of_isCoprime {f g : F[X]} (hfg : IsCoprime f g) :
    polyMoebius (f * g) = polyMoebius f * polyMoebius g := by
  by_cases hsqf : Squarefree f
  · by_cases hsqg : Squarefree g
    · have hsq_mul : Squarefree (f * g) :=
        squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr hfg, hsqf, hsqg⟩
      rw [polyMoebius_of_squarefree hsq_mul.ne_zero hsq_mul,
        polyMoebius_of_squarefree hsqf.ne_zero hsqf, polyMoebius_of_squarefree hsqg.ne_zero hsqg,
        polyBigOmega_mul hsqf.ne_zero hsqg.ne_zero, pow_add]
    · rw [polyMoebius_eq_zero_of_not_squarefree hsqg, mul_zero]
      exact polyMoebius_eq_zero_of_not_squarefree fun h ↦ hsqg h.of_mul_right
  · rw [polyMoebius_eq_zero_of_not_squarefree hsqf, zero_mul]
    exact polyMoebius_eq_zero_of_not_squarefree fun h ↦ hsqf h.of_mul_left

/-- On a squarefree polynomial `f`, `polyMoebius f ^ 2 = 1`. -/
theorem polyMoebius_sq_of_squarefree {f : F[X]} (hf : Squarefree f) : polyMoebius f ^ 2 = 1 := by
  rw [polyMoebius_of_squarefree hf.ne_zero hf, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- For nonzero `f ∈ F[X]`, `polyMoebius f ^ 2` is the `{0, 1}`-indicator of `Squarefree f`. -/
theorem polyMoebius_sq {f : F[X]} (hf : f ≠ 0) :
    let _ := Classical.propDecidable
    polyMoebius f ^ 2 = if Squarefree f then 1 else 0 := by
  dsimp only; classical
  split_ifs with hsq
  · rw [polyMoebius_of_squarefree hf hsq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  · rw [polyMoebius_eq_zero_of_not_squarefree hsq, sq, zero_mul]

/-- Pointwise bound `|polyMoebius f| ≤ 1` for every `f ∈ F[X]`. -/
theorem abs_polyMoebius_le_one (f : F[X]) : |polyMoebius f| ≤ 1 := by
  by_cases hsq : Squarefree f
  · rw [polyMoebius_of_squarefree hsq.ne_zero hsq, abs_pow, abs_neg, abs_one, one_pow]
  · rw [polyMoebius_eq_zero_of_not_squarefree hsq, abs_zero]; exact zero_le_one

@[simp, grind =] theorem polyLiouville_zero : polyLiouville (0 : F[X]) = 0 := by
  classical rw [polyLiouville_def, ite_eq_left rfl]

private lemma polyLiouville_of_ne_zero {f : F[X]} (hf : f ≠ 0) :
    polyLiouville f = (-1 : ℤ) ^ polyBigOmega f := by
  classical rw [polyLiouville_def, ite_eq_right hf]

@[simp, grind =] theorem polyLiouville_one : polyLiouville (1 : F[X]) = 1 := by
  rw [polyLiouville_of_ne_zero one_ne_zero, polyBigOmega_one, pow_zero]

private lemma polyLiouville_C {c : F} (hc : c ≠ 0) : polyLiouville (C c) = 1 := by
  rw [polyLiouville_of_ne_zero (C_ne_zero.mpr hc), polyBigOmega_C, pow_zero]

/-- Complete multiplicativity of `polyLiouville` on all pairs of polynomials in `F[X]`. -/
@[simp, grind =] theorem polyLiouville_mul (f g : F[X]) :
    polyLiouville (f * g) = polyLiouville f * polyLiouville g := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  rw [polyLiouville_of_ne_zero (mul_ne_zero hf hg), polyLiouville_of_ne_zero hf,
    polyLiouville_of_ne_zero hg, polyBigOmega_mul hf hg, pow_add]

@[simp, grind =] theorem polyLiouville_pow (f : F[X]) (k : ℕ) :
    polyLiouville (f ^ k) = polyLiouville f ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, polyLiouville_mul, ih, pow_succ]

private lemma polyLiouville_prod {ι : Type*} (s : Finset ι) (f : ι → F[X]) :
    polyLiouville (∏ i ∈ s, f i) = ∏ i ∈ s, polyLiouville (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, polyLiouville_mul, ih]

/-- Scaling by a nonzero constant in `F` preserves `polyLiouville`. -/
theorem polyLiouville_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    polyLiouville (C c * f) = polyLiouville f := by
  rw [polyLiouville_mul, polyLiouville_C hc, one_mul]

/-- Every irreducible polynomial `P ∈ F[X]` has `polyLiouville P = -1`. -/
theorem polyLiouville_irreducible {P : F[X]} (hP : Irreducible P) : polyLiouville P = -1 := by
  rw [polyLiouville_of_ne_zero hP.ne_zero, polyBigOmega_irreducible hP, pow_one]

/-- For nonzero `f ∈ F[X]`, `polyLiouville f ^ 2 = 1`. -/
theorem polyLiouville_sq {f : F[X]} (hf : f ≠ 0) : polyLiouville f ^ 2 = 1 := by
  rw [polyLiouville_of_ne_zero hf, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- On squarefree polynomials, `polyMoebius` coincides with `polyLiouville`. -/
theorem polyMoebius_eq_polyLiouville_of_squarefree {f : F[X]} (hf : Squarefree f) :
    polyMoebius f = polyLiouville f := by
  rw [polyMoebius_of_squarefree hf.ne_zero hf, polyLiouville_of_ne_zero hf.ne_zero]

/-- **Tuple Product-Square Identity (`Finset` form)**: whenever `∏ i ∈ s, f i = ∏ i ∈ s, g i`, the
product of Möbius values equals the product of squared Möbius values. -/
theorem finset_prod_polyMoebius_mul_prod_polyMoebius {ι : Type*} (s : Finset ι) {f g : ι → F[X]}
    (h : ∏ i ∈ s, f i = ∏ i ∈ s, g i) :
    (∏ i ∈ s, polyMoebius (f i)) * (∏ i ∈ s, polyMoebius (g i)) =
      (∏ i ∈ s, polyMoebius (f i) ^ 2) * (∏ i ∈ s, polyMoebius (g i) ^ 2) := by
  by_cases hsf : ∀ i ∈ s, Squarefree (f i)
  · by_cases hsg : ∀ i ∈ s, Squarefree (g i)
    · have hf_liou : ∏ i ∈ s, polyMoebius (f i) = polyLiouville (∏ i ∈ s, f i) :=
        (polyLiouville_prod s f).symm ▸ Finset.prod_congr rfl fun i hi ↦
          polyMoebius_eq_polyLiouville_of_squarefree (hsf i hi)
      have hg_liou : ∏ i ∈ s, polyMoebius (g i) = polyLiouville (∏ i ∈ s, g i) :=
        (polyLiouville_prod s g).symm ▸ Finset.prod_congr rfl fun i hi ↦
          polyMoebius_eq_polyLiouville_of_squarefree (hsg i hi)
      rw [hf_liou, hg_liou, h, ← sq, polyLiouville_sq (Finset.prod_ne_zero_iff.mpr fun i hi ↦
          (hsg i hi).ne_zero),
        Finset.prod_eq_one fun i hi ↦ polyMoebius_sq_of_squarefree (hsf i hi),
        Finset.prod_eq_one fun i hi ↦ polyMoebius_sq_of_squarefree (hsg i hi), mul_one]
    · push Not at hsg; obtain ⟨i, hi, hnsq⟩ := hsg
      have h0 := polyMoebius_eq_zero_of_not_squarefree hnsq
      rw [show ∏ j ∈ s, polyMoebius (g j) = 0 from Finset.prod_eq_zero hi h0,
        show ∏ j ∈ s, polyMoebius (g j) ^ 2 = 0 from
          Finset.prod_eq_zero hi (by rw [h0, sq, zero_mul]), mul_zero, mul_zero]
  · push Not at hsf; obtain ⟨i, hi, hnsq⟩ := hsf
    have h0 := polyMoebius_eq_zero_of_not_squarefree hnsq
    rw [show ∏ j ∈ s, polyMoebius (f j) = 0 from Finset.prod_eq_zero hi h0,
      show ∏ j ∈ s, polyMoebius (f j) ^ 2 = 0 from
        Finset.prod_eq_zero hi (by rw [h0, sq, zero_mul]), zero_mul, zero_mul]

/-- **Tuple Product-Square Identity (`Fintype` form)**: if `∏ i, f i = ∏ i, g i`, then
`(∏ i, polyMoebius (f i)) * (∏ i, polyMoebius (g i)) =
(∏ i, polyMoebius (f i) ^ 2) * (∏ i, polyMoebius (g i) ^ 2)`. -/
theorem prod_polyMoebius_mul_prod_polyMoebius {ι : Type*} [Fintype ι] {f g : ι → F[X]}
    (h : ∏ i, f i = ∏ i, g i) :
    (∏ i, polyMoebius (f i)) * (∏ i, polyMoebius (g i)) =
      (∏ i, polyMoebius (f i) ^ 2) * (∏ i, polyMoebius (g i) ^ 2) :=
  finset_prod_polyMoebius_mul_prod_polyMoebius Finset.univ h

end MoebiusLiouville

/-! ### 3. Monic Divisor Möbius Inversion -/

section DivisorInversion
variable {F : Type*} [Field F]

private lemma monic_of_mul_monic_left {a b : F[X]} (ha : a.Monic) (hab : (a * b).Monic) :
    b.Monic := by
  rw [Monic.def] at ha hab ⊢
  have hlc := leadingCoeff_mul a b; rwa [hab, ha, one_mul, eq_comm] at hlc

private lemma isCoprime_iff_forall_normalizedFactors_not_dvd [DecidableEq F]
    {f Q : F[X]} (hQ : Q ≠ 0) :
    IsCoprime f Q ↔ ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors Q).toFinset, ¬ P ∣ f := by
  refine ⟨fun hcop P hP hdvd ↦ ?_, fun hndvd ↦ ?_⟩
  · exact ((Polynomial.mem_normalizedFactors_iff hQ).mp (Multiset.mem_toFinset.mp hP)).1.not_isUnit
      (hcop.isUnit_of_dvd' hdvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
        (Multiset.mem_toFinset.mp hP)))
  · by_cases hgu : IsUnit (EuclideanDomain.gcd f Q)
    · obtain ⟨u, hu⟩ := hgu; have hab := EuclideanDomain.gcd_eq_gcd_ab f Q
      exact ⟨EuclideanDomain.gcdA f Q * ↑u⁻¹, EuclideanDomain.gcdB f Q * ↑u⁻¹, by
        calc EuclideanDomain.gcdA f Q * ↑u⁻¹ * f + EuclideanDomain.gcdB f Q * ↑u⁻¹ * Q
            = (f * EuclideanDomain.gcdA f Q + Q * EuclideanDomain.gcdB f Q) * ↑u⁻¹ := by ring
          _ = 1 := by rw [← hab, ← hu, Units.mul_inv]⟩
    · obtain ⟨P, hPm, hPi, hPg⟩ := exists_monic_irreducible_factor (EuclideanDomain.gcd f Q) hgu
      exact (hndvd P (Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hQ).mpr
        ⟨hPi, hPm, hPg.trans (EuclideanDomain.gcd_dvd_right f Q)⟩))
        (hPg.trans (EuclideanDomain.gcd_dvd_left f Q))).elim

/-- **Monic Divisor Möbius Inversion**: for every nonzero `f ∈ F[X]`, summing `polyMoebius` over
`monicDivisors f` yields `1` if `f.natDegree = 0` and `0` otherwise. -/
theorem sum_monicDivisors_polyMoebius {f : F[X]} (hf : f ≠ 0) :
    ∑ g ∈ monicDivisors f, polyMoebius g = if f.natDegree = 0 then 1 else 0 := by
  classical
  set S : Finset F[X] := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hS_mem : ∀ {P : F[X]}, P ∈ S ↔ Irreducible P ∧ P.Monic ∧ P ∣ f := fun {P} ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf]
  have hT_props : ∀ {T : Finset F[X]}, T ∈ S.powerset →
      (∏ P ∈ T, P).Monic ∧ Squarefree (∏ P ∈ T, P) ∧
        UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ T, P) = T.val := fun {T} hT ↦ by
    have hTS := Finset.mem_powerset.mp hT
    have h := monic_squarefree_normalizedFactors_prod (s := T.val)
      (fun P hP ↦ (hS_mem.mp (hTS hP)).2.1) (fun P hP ↦ (hS_mem.mp (hTS hP)).1) T.nodup
    rwa [← show ∏ P ∈ T, P = T.val.prod by simp] at h
  rw [← Finset.sum_filter_of_ne (p := Squarefree) fun g _ hne ↦ by
    by_contra hnsq; exact hne (polyMoebius_eq_zero_of_not_squarefree hnsq)]
  have hbij : ∑ T ∈ S.powerset, ∏ _P ∈ T, (-1 : ℤ) =
      ∑ g ∈ (monicDivisors f).filter Squarefree, polyMoebius g := by
    refine Finset.sum_bij (fun T _ ↦ ∏ P ∈ T, P) ?_ ?_ ?_ ?_
    · intro T hT; have hTS := Finset.mem_powerset.mp hT; obtain ⟨hmon, hsq, _⟩ := hT_props hT
      have hle : T.val ≤ UniqueFactorizationMonoid.normalizedFactors f :=
        Multiset.le_iff_count.mpr fun P ↦ by
          by_cases hPT : P ∈ T
          · rw [Multiset.count_eq_one_of_mem T.nodup hPT]
            exact Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp (hTS hPT))
          · rw [Multiset.count_eq_zero_of_notMem hPT]; exact Nat.zero_le _
      refine Finset.mem_filter.mpr ⟨(mem_monicDivisors_of_ne_zero hf).mpr ⟨hmon, ?_⟩, hsq⟩
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      exact (UniqueFactorizationMonoid.prod_normalizedFactors hf).dvd_iff_dvd_right.mp
        (Multiset.prod_dvd_prod_of_le hle)
    · intro T₁ hT₁ T₂ hT₂ heq
      exact Finset.val_injective (by rw [← (hT_props hT₁).2.2, heq, (hT_props hT₂).2.2])
    · intro g hg; obtain ⟨hg_div, hg_sq⟩ := Finset.mem_filter.mp hg
      obtain ⟨hg_mon, hg_dvd⟩ := (mem_monicDivisors_of_ne_zero hf).mp hg_div
      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hg_mon.ne_zero hf).mp hg_dvd
      have hnodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
        hg_mon.ne_zero).mp hg_sq
      refine ⟨(UniqueFactorizationMonoid.normalizedFactors g).toFinset, Finset.mem_powerset.mpr
        fun P hP ↦ Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle
          (Multiset.mem_toFinset.mp hP)), ?_⟩
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnodup]
      exact eq_of_monic_of_associated (by simpa using monic_multiset_prod_of_monic _ id fun P hP ↦
        ((Polynomial.mem_normalizedFactors_iff hg_mon.ne_zero).mp hP).2.1) hg_mon
        (UniqueFactorizationMonoid.prod_normalizedFactors hg_mon.ne_zero)
    · intro T hT; obtain ⟨hmon, hsq, hnf⟩ := hT_props hT
      rw [polyMoebius_of_squarefree hmon.ne_zero hsq, polyBigOmega_eq_card_classical, hnf,
        Finset.prod_const]; rfl
  rw [← hbij, ← Finset.prod_one_add]
  by_cases hdeg : f.natDegree = 0
  · have hu : IsUnit f := isUnit_iff.mpr ⟨f.coeff 0, Ne.isUnit fun h0 ↦ hf <| by
      rw [eq_C_of_natDegree_eq_zero hdeg, h0, C_0], (eq_C_of_natDegree_eq_zero hdeg).symm⟩
    have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦
      (hS_mem.mp hP).1.not_isUnit (isUnit_of_dvd_unit (hS_mem.mp hP).2.2 hu)
    rw [ite_eq_left hdeg, hS0, Finset.prod_empty]
  · obtain ⟨P, hPm, hPi, hPf⟩ := exists_monic_irreducible_factor f fun hu ↦
      hdeg (natDegree_eq_zero_of_isUnit hu)
    rw [ite_eq_right hdeg]; exact Finset.prod_eq_zero (hS_mem.mpr ⟨hPi, hPm, hPf⟩) (by ring)

private lemma normalizedFactors_finset_prod_pow [DecidableEq F] (T : Finset F[X])
    (hT : ∀ P ∈ T, Irreducible P ∧ P.Monic) (e : F[X] → ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ T, P ^ e P) =
      ∑ P ∈ T, e P • ({P} : Multiset F[X]) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    obtain ⟨hPi, hPm⟩ := hT P (Finset.mem_insert_self P s)
    have hs_mon : (∏ Q ∈ s, Q ^ e Q).Monic :=
      monic_prod_of_monic s _ fun Q hQ ↦ (hT Q (Finset.mem_insert_of_mem hQ)).2.pow _
    rw [Finset.prod_insert hPs, Finset.sum_insert hPs,
      UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hPi.ne_zero) hs_mon.ne_zero,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hPi, hPm.normalize_eq_self,
      ih fun Q hQ ↦ hT Q (Finset.mem_insert_of_mem hQ)]

private lemma count_sum_nsmul_singleton {α : Type*} [DecidableEq α] (T : Finset α)
    (e : α → ℕ) (Q : α) :
    (∑ P ∈ T, e P • ({P} : Multiset α)).count Q = if Q ∈ T then e Q else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    rw [Finset.sum_insert hPs, Multiset.count_add, Multiset.count_nsmul,
      Multiset.count_singleton, ih]
    by_cases hQP : Q = P
    · subst hQP; simp [hPs]
    · simp [hQP, Finset.mem_insert]

/-- **Squarefree indicator sieve via `polyMoebius`**: for every nonzero `f ∈ F[X]`,
`∑ C ∈ (monicDivisors f).filter (fun C ↦ C ^ 2 ∣ f), polyMoebius C` equals `1` if
`Squarefree f` and `0` otherwise. -/
theorem sum_monicDivisors_sq_dvd_polyMoebius {f : F[X]} (hf : f ≠ 0)
    [DecidablePred (fun C : F[X] ↦ C ^ 2 ∣ f)] [Decidable (Squarefree f)] :
    ∑ C ∈ (monicDivisors f).filter (fun C ↦ C ^ 2 ∣ f), polyMoebius C =
      if Squarefree f then 1 else 0 := by
  classical
  have h1 : ‹DecidablePred (fun C : F[X] ↦ C ^ 2 ∣ f)› =
      fun C ↦ Classical.propDecidable (C ^ 2 ∣ f) := Subsingleton.elim _ _
  have h2 : ‹Decidable (Squarefree f)› = Classical.propDecidable (Squarefree f) :=
    Subsingleton.elim _ _
  subst h1; subst h2
  let M := UniqueFactorizationMonoid.normalizedFactors f
  have hM_mem : ∀ P ∈ M.toFinset, Irreducible P ∧ P.Monic := fun P hP ↦
    let h := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hP)
    ⟨h.1, h.2.1⟩
  let A : F[X] := ∏ P ∈ M.toFinset, P ^ (M.count P / 2)
  have hA_mon : A.Monic :=
    monic_prod_of_monic M.toFinset _ fun P hP ↦ (hM_mem P hP).2.pow _
  have hA_nf : ∀ Q : F[X], (UniqueFactorizationMonoid.normalizedFactors A).count Q =
      M.count Q / 2 := fun Q ↦ by
    rw [normalizedFactors_finset_prod_pow M.toFinset hM_mem, count_sum_nsmul_singleton]
    split_ifs with hQ
    · rfl
    · rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hQ)]
  have hfilt : (monicDivisors f).filter (fun C ↦ C ^ 2 ∣ f) = monicDivisors A := by
    ext C
    rw [Finset.mem_filter, mem_monicDivisors_of_ne_zero hf,
      mem_monicDivisors_of_ne_zero hA_mon.ne_zero]
    refine ⟨fun ⟨⟨hCm, _⟩, hC2⟩ ↦ ⟨hCm, ?_⟩, fun ⟨hCm, hCA⟩ ↦ ?_⟩
    · have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero 2 hCm.ne_zero) hf).mp hC2
      rw [UniqueFactorizationMonoid.normalizedFactors_pow] at hle
      refine (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hCm.ne_zero hA_mon.ne_zero).mpr (Multiset.le_iff_count.mpr fun Q ↦ ?_)
      have hQ := Multiset.le_iff_count.mp hle Q
      rw [Multiset.count_nsmul] at hQ
      rw [hA_nf Q]; exact Nat.le_div_iff_mul_le zero_lt_two |>.mpr (by rw [mul_comm]; exact hQ)
    · have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hCm.ne_zero hA_mon.ne_zero).mp hCA
      have hC2 : C ^ 2 ∣ f :=
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero 2 hCm.ne_zero) hf).mpr (Multiset.le_iff_count.mpr fun Q ↦ by
            rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
            have hQ := Multiset.le_iff_count.mp hle Q
            rw [hA_nf Q] at hQ; exact (Nat.mul_le_mul_left 2 hQ).trans (Nat.mul_div_le _ 2))
      exact ⟨⟨hCm, (dvd_pow_self C two_ne_zero).trans hC2⟩, hC2⟩
  rw [hfilt, sum_monicDivisors_polyMoebius hA_mon.ne_zero]
  have hdeg_iff : A.natDegree = 0 ↔ Squarefree f := by
    rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf,
      Multiset.nodup_iff_count_le_one]
    refine ⟨fun hdeg Q ↦ ?_, fun hle ↦ ?_⟩
    · have hA1 : A = 1 := eq_one_of_monic_natDegree_zero hA_mon hdeg
      have h0 := hA_nf Q; rw [hA1, UniqueFactorizationMonoid.normalizedFactors_one,
        Multiset.count_zero] at h0
      exact Nat.le_of_lt_succ (Nat.div_eq_zero_iff.mp h0.symm |>.resolve_left (by decide))
    · have hnf0 : UniqueFactorizationMonoid.normalizedFactors A = 0 := by
        ext Q; rw [hA_nf Q, Multiset.count_zero]
        exact Nat.div_eq_of_lt (by have := hle Q; dsimp [M]; omega)
      have hass : Associated (1 : F[X]) A := by
        simpa [hnf0] using UniqueFactorizationMonoid.prod_normalizedFactors hA_mon.ne_zero
      exact natDegree_eq_zero_of_isUnit (hass.isUnit_iff.mp isUnit_one)
  by_cases hsf : Squarefree f
  · simp [hsf, hdeg_iff.mpr hsf]
  · simp [hsf, mt hdeg_iff.mp hsf]

end DivisorInversion

/-! ### 4. Degree-Slice Möbius Sums and Coprime Generating-Series Bound over Finite Fields -/

section PowerSeriesBounds
private lemma constantCoeff_one_sub_X_pow {k : ℕ} (hk : 0 < k) :
    PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) = 1 := by
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hk.ne', sub_zero]

private lemma coeff_invOfUnit_one_sub_X_pow {k : ℕ} (hk : 0 < k) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) 1) =
      if k ∣ n then 1 else 0 := by
  let G : PowerSeries ℤ := PowerSeries.mk fun m ↦ if k ∣ m then 1 else 0
  have hG : (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) * G = 1 := by
    ext m; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
    by_cases hkm : k ≤ m
    · have hm0 : m ≠ 0 := by omega
      have hdvd_iff : k ∣ m ↔ k ∣ m - k :=
        ⟨fun h ↦ Nat.dvd_sub h (dvd_refl k),
          fun h ↦ by simpa [Nat.sub_add_cancel hkm] using Nat.dvd_add h (dvd_refl k)⟩
      simp [G, hkm, hm0, ← hdvd_iff]
    · by_cases hm0 : m = 0
      · subst hm0; simp [G, show ¬ k ≤ 0 by omega]
      · simp [G, hkm, hm0, show ¬ k ∣ m from fun hd ↦ hkm (Nat.le_of_dvd (by omega) hd)]
  have heq : G = PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) 1 := by
    have hmul := congrArg (PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) 1 * ·) hG
    rwa [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 (constantCoeff_one_sub_X_pow hk),
      one_mul, mul_one] at hmul
  rw [← heq, PowerSeries.coeff_mk]

private lemma coeff_prod_invOfUnit_bounds {α : Type*} (d : α → ℕ) (T : Finset α)
    (hT : ∀ P ∈ T, 0 < d P) (m : ℕ) :
    0 ≤ PowerSeries.coeff m
        (∏ P ∈ T, PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ d P) 1) ∧
      PowerSeries.coeff m
        (∏ P ∈ T, PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ d P) 1) ≤
        ((m + 1 : ℤ) ^ T.card) := by
  classical
  induction T using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, PowerSeries.coeff_one]; split_ifs <;> omega
  | insert P S hPS ih =>
    have hP := hT P (Finset.mem_insert_self P S)
    have hS : ∀ R ∈ S, 0 < d R := fun R hR ↦ hT R (Finset.mem_insert_of_mem hR)
    rw [Finset.prod_insert hPS, Finset.card_insert_of_notMem hPS, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    set H := ∏ R ∈ S, PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ d R) 1
    refine ⟨Finset.sum_nonneg fun j _ ↦ ?_, (Finset.sum_le_sum (g := fun _ ↦ (m + 1 : ℤ) ^ S.card)
      fun j _ ↦ ?_).trans_eq ?_⟩
    · rw [coeff_invOfUnit_one_sub_X_pow hP j]; have h0 := (ih hS (m - j)).1; split_ifs <;> linarith
    · rw [coeff_invOfUnit_one_sub_X_pow hP j]; obtain ⟨_, hle⟩ := ih hS (m - j)
      have hmono : ((m - j : ℕ) + 1 : ℤ) ^ S.card ≤ (m + 1 : ℤ) ^ S.card := by gcongr; omega
      split_ifs
      · rw [one_mul]; exact hle.trans hmono
      · rw [zero_mul]; positivity
    · rw [Finset.sum_const, Finset.card_range, Int.nsmul_eq_mul, Nat.cast_succ, pow_succ']
end PowerSeriesBounds

section DegreeSlicesFiniteField
variable {F : Type*} [Field F] [Fintype F]

/-- Identification between `monicOfDegreeFinset F n` and `monicPolysOfNatDegree F n`. -/
theorem monicOfDegreeFinset_eq_monicPolysOfNatDegree (n : ℕ) :
    monicOfDegreeFinset F n = monicPolysOfNatDegree F n := by
  ext f; rw [mem_monicOfDegreeFinset, mem_monicPolysOfNatDegree]

private lemma sum_monicOfDegreeFinset_monicDivisors_pow {R : Type*} [Ring R]
    (c w : F[X] → R) {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    [∀ f : F[X], DecidablePred fun C : F[X] ↦ C ^ d ∣ f] :
    ∑ f ∈ monicOfDegreeFinset F n,
      ∑ C ∈ (monicDivisors f).filter (fun C ↦ C ^ d ∣ f), c C * w f =
      ∑ k ∈ Finset.range (n / d + 1),
        ∑ C ∈ monicOfDegreeFinset F k, c C *
          ∑ M ∈ monicOfDegreeFinset F (n - d * k), w (C ^ d * M) := by
  classical
  have hlhs : (∑ f ∈ monicOfDegreeFinset F n,
      ∑ C ∈ (monicDivisors f).filter (fun C ↦ C ^ d ∣ f), c C * w f) =
      ∑ p ∈ (monicOfDegreeFinset F n).sigma
        (fun f ↦ (monicDivisors f).filter (fun C ↦ C ^ d ∣ f)),
        c p.2 * w p.1 := by
    rw [Finset.sum_sigma]
  have hrhs : (∑ k ∈ Finset.range (n / d + 1),
      ∑ C ∈ monicOfDegreeFinset F k, c C *
        ∑ M ∈ monicOfDegreeFinset F (n - d * k), w (C ^ d * M)) =
      ∑ p ∈ (Finset.range (n / d + 1)).sigma
        (fun k ↦ monicOfDegreeFinset F k ×ˢ monicOfDegreeFinset F (n - d * k)),
        c p.2.1 * w (p.2.1 ^ d * p.2.2) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hlhs, hrhs]
  refine (Finset.sum_bij (fun p _ ↦ ⟨p.2.1 ^ d * p.2.2, p.2.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · rintro ⟨k, C, M⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      mem_monicOfDegreeFinset, Finset.mem_filter] at hp ⊢
    obtain ⟨hk, ⟨hCm, hCdeg⟩, ⟨hMm, hMdeg⟩⟩ := hp
    have hfm : (C ^ d * M).Monic := (hCm.pow d).mul hMm
    have hdk : d * k ≤ n :=
      (Nat.mul_le_mul_left d (Nat.lt_succ_iff.mp hk)).trans (Nat.mul_div_le n d)
    have hdeg : (C ^ d * M).natDegree = n := by
      rw [(hCm.pow d).natDegree_mul hMm, hCm.natDegree_pow, hCdeg, hMdeg]; omega
    exact ⟨⟨hfm, hdeg⟩,
      (mem_monicDivisors_of_ne_zero hfm.ne_zero).mpr
        ⟨hCm, (dvd_pow_self C (by omega)).trans (dvd_mul_right _ _)⟩,
      dvd_mul_right _ _⟩
  · rintro ⟨k₁, C₁, M₁⟩ hp₁ ⟨k₂, C₂, M₂⟩ hp₂ heq
    obtain ⟨hmul, rfl⟩ := Sigma.mk.injEq _ _ _ _ ▸ heq
    simp only [Finset.mem_sigma, Finset.mem_product, mem_monicOfDegreeFinset] at hp₁ hp₂
    obtain rfl : k₁ = k₂ := hp₁.2.1.2.symm.trans hp₂.2.1.2
    obtain rfl : M₁ = M₂ := mul_left_cancel₀ (pow_ne_zero d hp₁.2.1.1.ne_zero) hmul; rfl
  · rintro ⟨f, C⟩ hfC
    simp only [Finset.mem_sigma, mem_monicOfDegreeFinset, Finset.mem_filter] at hfC
    obtain ⟨⟨hfm, hfdeg⟩, hCdiv, ⟨M, hMC⟩⟩ := hfC
    obtain ⟨hCm, _⟩ := (mem_monicDivisors_of_ne_zero hfm.ne_zero).mp hCdiv
    have hMm : M.Monic := monic_of_mul_monic_left (hCm.pow d) (hMC ▸ hfm)
    have hdeg_add : d * C.natDegree + M.natDegree = n := by
      rw [← hCm.natDegree_pow, ← (hCm.pow d).natDegree_mul hMm, ← hMC, hfdeg]
    have hk : C.natDegree < n / d + 1 :=
      Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega))
    refine ⟨⟨C.natDegree, C, M⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        mem_monicOfDegreeFinset]
      exact ⟨hk, ⟨hCm, trivial⟩, ⟨hMm, by omega⟩⟩
    · ext <;> simp [hMC]

private lemma sum_degree_slice_polyMoebius_convolution (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      (∑ g ∈ monicOfDegreeFinset F j, polyMoebius g) * (Fintype.card F : ℤ) ^ (n - j) =
      if n = 0 then 1 else 0 := by
  classical
  have hconv := sum_monicOfDegreeFinset_monicDivisors_pow (F := F) polyMoebius (fun _ ↦ 1) le_rfl n
  simp only [mul_one, one_mul, Nat.div_one] at hconv
  have hfilt : ∑ f ∈ monicOfDegreeFinset F n,
      ∑ C ∈ (monicDivisors f).filter (fun C ↦ C ^ 1 ∣ f), polyMoebius C =
        ∑ f ∈ monicOfDegreeFinset F n, ∑ C ∈ monicDivisors f, polyMoebius C := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    refine Finset.sum_congr (Finset.filter_true_of_mem fun C hC ↦ ?_) fun _ _ ↦ rfl
    rw [pow_one]
    exact ((mem_monicDivisors_of_ne_zero (mem_monicOfDegreeFinset.mp hf).1.ne_zero).mp hC).2
  have hrhs : ∑ f ∈ monicOfDegreeFinset F n, ∑ C ∈ monicDivisors f, polyMoebius C =
      if n = 0 then 1 else 0 := by
    rw [Finset.sum_congr rfl fun f hf ↦ by
      obtain ⟨hfm, hdeg⟩ := mem_monicOfDegreeFinset.mp hf
      rw [sum_monicDivisors_polyMoebius hfm.ne_zero, hdeg]]
    by_cases hn0 : n = 0
    · rw [hn0, monicOfDegreeFinset_zero, Finset.sum_singleton]
    · rw [ite_eq_right hn0, Finset.sum_const_zero]
  rw [← hrhs, ← hfilt, hconv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.sum_const, card_monicOfDegreeFinset, Int.nsmul_eq_mul, mul_one, Nat.cast_pow,
    ← Finset.sum_mul]

/-- **Squarefree degree-slice sieve**: for any ring `R`, weight `w : F[X] → R`, and `n : ℕ`,
summing `w` over squarefree monic polynomials of degree `n` expands via `polyMoebius` as
`∑ k ≤ n / 2, ∑ deg C = k, μ(C) * ∑ deg M = n - 2k, w (C ^ 2 * M)`. -/
theorem sum_monicOfDegreeFinset_if_squarefree {R : Type*} [Ring R] (w : F[X] → R) (n : ℕ)
    [DecidablePred fun f : F[X] ↦ Squarefree f] :
    (∑ f ∈ monicOfDegreeFinset F n, if Squarefree f then w f else 0) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ∑ C ∈ monicOfDegreeFinset F k, (polyMoebius C : R) *
          ∑ M ∈ monicOfDegreeFinset F (n - 2 * k), w (C ^ 2 * M) := by
  classical
  have hdec : ‹DecidablePred fun f : F[X] ↦ Squarefree f› =
      fun f ↦ Classical.propDecidable (Squarefree f) := funext fun _ ↦ Subsingleton.elim _ _
  subst hdec
  rw [← sum_monicOfDegreeFinset_monicDivisors_pow (F := F)
    (fun C ↦ (polyMoebius C : R)) w (by decide : 1 ≤ 2) n]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hfm := (mem_monicOfDegreeFinset.mp hf).1
  rw [← Finset.sum_mul, ← Int.cast_sum, sum_monicDivisors_sq_dvd_polyMoebius hfm.ne_zero]
  split_ifs <;> simp

/-- **Unweighted squarefree degree-slice sieve**:
`∑ f ∈ monicOfDegreeFinset F n, (if Squarefree f then 1 else 0)` equals
`∑ k ≤ n / 2, (∑ C ∈ monicOfDegreeFinset F k, polyMoebius C) * |F| ^ (n - 2 * k)`. -/
theorem sum_monicOfDegreeFinset_squarefree_indicator (n : ℕ)
    [DecidablePred fun f : F[X] ↦ Squarefree f] :
    (∑ f ∈ monicOfDegreeFinset F n, if Squarefree f then (1 : ℤ) else 0) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (∑ C ∈ monicOfDegreeFinset F k, polyMoebius C) * (Fintype.card F : ℤ) ^ (n - 2 * k) := by
  rw [sum_monicOfDegreeFinset_if_squarefree (F := F) (fun _ ↦ (1 : ℤ)) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.sum_const, card_monicOfDegreeFinset, Int.nsmul_eq_mul, mul_one, Nat.cast_pow,
    Int.cast_id, ← Finset.sum_mul]

private noncomputable def filteredMoebiusSeries (T : Finset F[X]) : PowerSeries ℤ := by
  classical exact PowerSeries.mk fun n ↦
    ∑ f ∈ monicOfDegreeFinset F n, if ∀ R ∈ T, ¬ R ∣ f then polyMoebius f else 0

private lemma coeff_filteredMoebiusSeries (T : Finset F[X]) (n : ℕ)
    [DecidablePred fun f : F[X] ↦ ∀ R ∈ T, ¬ R ∣ f] :
    PowerSeries.coeff n (filteredMoebiusSeries (F := F) T) =
      ∑ f ∈ monicOfDegreeFinset F n, if ∀ R ∈ T, ¬ R ∣ f then polyMoebius f else 0 := by
  unfold filteredMoebiusSeries; rw [PowerSeries.coeff_mk]
  exact Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> rfl

private lemma filteredMoebiusSeries_empty :
    filteredMoebiusSeries (F := F) ∅ =
      1 - PowerSeries.C (Fintype.card F : ℤ) * PowerSeries.X := by
  classical
  let Z : PowerSeries ℤ := PowerSeries.mk fun m ↦ (Fintype.card F : ℤ) ^ m
  have hMZ : filteredMoebiusSeries (F := F) ∅ * Z = 1 := by
    ext n; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one]
    simpa [coeff_filteredMoebiusSeries, Z] using sum_degree_slice_polyMoebius_convolution (F := F) n
  have h1Z : (1 - PowerSeries.C (Fintype.card F : ℤ) * PowerSeries.X) * Z = 1 := by
    ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul]
    rcases n with _ | m
    · simp [Z]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ']; simp
  have hmul := congrArg (· * (1 - PowerSeries.C (Fintype.card F : ℤ) * PowerSeries.X)) hMZ
  rwa [one_mul, mul_right_comm, mul_assoc, h1Z, mul_one] at hmul

/-- Summing `polyMoebius` over monic polynomials of degree `0` yields `1`. -/
theorem sum_monicOfDegreeFinset_polyMoebius_zero :
    ∑ f ∈ monicOfDegreeFinset F 0, polyMoebius f = 1 := by
  rw [monicOfDegreeFinset_zero, Finset.sum_singleton, polyMoebius_one]

/-- Summing `polyMoebius` over monic polynomials of degree `1` yields `-(Fintype.card F : ℤ)`. -/
@[simp] theorem sum_monicOfDegreeFinset_polyMoebius_one :
    ∑ f ∈ monicOfDegreeFinset F 1, polyMoebius f = -(Fintype.card F : ℤ) := by
  classical
  have h := congrArg (PowerSeries.coeff 1) (filteredMoebiusSeries_empty (F := F))
  rw [coeff_filteredMoebiusSeries, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X] at h; simpa using h

/-- For all `n ≥ 2`, the sum of `polyMoebius` over `monicOfDegreeFinset F n` vanishes. -/
theorem sum_monicOfDegreeFinset_polyMoebius_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ f ∈ monicOfDegreeFinset F n, polyMoebius f = 0 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  have h := congrArg (PowerSeries.coeff (m + 2)) (filteredMoebiusSeries_empty (F := F))
  rw [coeff_filteredMoebiusSeries, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X] at h; simpa using h

/-- **Squarefree degree-slice count via Möbius degree-slice sums**:
`((monicOfDegreeFinset F n).filter Squarefree).card` equals `1` at `n = 0`, `|F|` at `n = 1`,
and `|F| ^ (n - 1) * (|F| - 1)` for `n ≥ 2`. -/
theorem card_monicOfDegreeFinset_filter_squarefree (n : ℕ)
    [DecidablePred fun f : F[X] ↦ Squarefree f] :
    (((monicOfDegreeFinset F n).filter Squarefree).card : ℤ) =
      if n = 0 then 1
      else if n = 1 then (Fintype.card F : ℤ)
      else (Fintype.card F : ℤ) ^ (n - 1) * ((Fintype.card F : ℤ) - 1) := by
  classical
  have hdec : ‹DecidablePred fun f : F[X] ↦ Squarefree f› =
      fun f ↦ Classical.propDecidable (Squarefree f) := funext fun _ ↦ Subsingleton.elim _ _
  subst hdec
  rw [← Finset.sum_boole (s := monicOfDegreeFinset F n) (p := Squarefree)]
  change (∑ f ∈ monicOfDegreeFinset F n, if Squarefree f then (1 : ℤ) else 0) = _
  rw [sum_monicOfDegreeFinset_squarefree_indicator (F := F) n]
  rcases n with _ | _ | m
  · simp
  · simp
  · have hsplit : Finset.range ((m + 2) / 2 + 1) =
        insert 0 (insert 1 ((Finset.range ((m + 2) / 2 + 1)).filter (2 ≤ ·))) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; omega
    have hrest : ∑ k ∈ (Finset.range ((m + 2) / 2 + 1)).filter (2 ≤ ·),
        (∑ C ∈ monicOfDegreeFinset F k, polyMoebius C) *
          (Fintype.card F : ℤ) ^ (m + 2 - 2 * k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [sum_monicOfDegreeFinset_polyMoebius_of_two_le (Finset.mem_filter.mp hk).2, zero_mul]
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hrest, add_zero,
      sum_monicOfDegreeFinset_polyMoebius_zero, sum_monicOfDegreeFinset_polyMoebius_one]
    simp [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, pow_succ]
    ring

private lemma one_sub_X_pow_mul_filteredMoebiusSeries_insert [DecidableEq F[X]]
    {T : Finset F[X]} {P : F[X]} (hPT : P ∉ T)
    (hT : ∀ R ∈ T, Irreducible R ∧ R.Monic) (hPi : Irreducible P) (hPm : P.Monic) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ P.natDegree) * filteredMoebiusSeries (insert P T) =
      filteredMoebiusSeries T := by
  classical
  set k := P.natDegree
  have hnot_dvd_P : ∀ R ∈ T, ¬ R ∣ P := fun R hRT hdvd ↦ hPT <|
    (eq_of_monic_of_associated (hT R hRT).2 hPm ((hT R hRT).1.associated_of_dvd hPi hdvd)) ▸ hRT
  ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [coeff_filteredMoebiusSeries]
  have hpart : (∑ f ∈ monicOfDegreeFinset F n, if ∀ R ∈ T, ¬ R ∣ f then polyMoebius f else 0) =
      (∑ f ∈ monicOfDegreeFinset F n, if ∀ R ∈ insert P T, ¬ R ∣ f then polyMoebius f else 0) +
      ∑ f ∈ (monicOfDegreeFinset F n).filter (P ∣ ·),
        if ∀ R ∈ T, ¬ R ∣ f then polyMoebius f else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (monicOfDegreeFinset F n) (P ∣ ·), add_comm]
    congr 1; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hPf : P ∣ f
    · rw [ite_eq_right (not_not.mpr hPf),
        ite_eq_right (fun h ↦ (h P (Finset.mem_insert_self P T) hPf).elim)]
    · rw [ite_eq_left hPf]
      exact if_congr ⟨fun h R hR ↦ (Finset.mem_insert.mp hR).elim (fun hRP ↦ hRP ▸ hPf) (h R),
        fun h R hR ↦ h R (Finset.mem_insert_of_mem hR)⟩ rfl rfl
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, hpart]
    suffices hdiv_eq : (∑ f ∈ (monicOfDegreeFinset F n).filter (P ∣ ·),
        if ∀ R ∈ T, ¬ R ∣ f then polyMoebius f else 0) =
        -(∑ h ∈ monicOfDegreeFinset F (n - k),
          if ∀ R ∈ insert P T, ¬ R ∣ h then polyMoebius h else 0) by linarith
    rw [← Finset.sum_neg_distrib]; symm
    refine Finset.sum_bij (fun h _ ↦ P * h) ?_ ?_ ?_ ?_
    · intro h hh; obtain ⟨hhm, hhdeg⟩ := mem_monicOfDegreeFinset.mp hh
      refine Finset.mem_filter.mpr ⟨mem_monicOfDegreeFinset.mpr ⟨hPm.mul hhm, ?_⟩,
        dvd_mul_right P h⟩
      rw [hPm.natDegree_mul hhm, hhdeg]; omega
    · intro h₁ _ h₂ _ heq; exact mul_left_cancel₀ hPm.ne_zero heq
    · intro f hf; obtain ⟨hf_deg_mem, ⟨h, rfl⟩⟩ := Finset.mem_filter.mp hf
      obtain ⟨hPmh, hdeg⟩ := mem_monicOfDegreeFinset.mp hf_deg_mem
      have hhm : h.Monic := monic_of_mul_monic_left hPm hPmh
      exact ⟨h, mem_monicOfDegreeFinset.mpr ⟨hhm, by have := hPm.natDegree_mul hhm; omega⟩, rfl⟩
    · intro h _
      have hR_iff : (∀ R ∈ T, ¬ R ∣ P * h) ↔ ∀ R ∈ T, ¬ R ∣ h :=
        forall₂_congr fun R hRT ↦ not_congr <|
          ⟨fun hdvd ↦ ((hT R hRT).1.prime.dvd_or_dvd hdvd).resolve_left (hnot_dvd_P R hRT),
            fun hdvd ↦ dvd_mul_of_dvd_right hdvd P⟩
      by_cases hPh : P ∣ h
      · obtain ⟨q, rfl⟩ := hPh
        have hnsq : ¬ Squarefree (P * (P * q)) := fun hsq ↦ hPi.not_isUnit (hsq P ⟨q, by ring⟩)
        rw [ite_eq_right fun hall ↦ hall P (Finset.mem_insert_self P T) (dvd_mul_right P q),
          neg_zero, polyMoebius_eq_zero_of_not_squarefree hnsq, ite_self]
      · have hcop : IsCoprime P h := (EuclideanDomain.dvd_or_coprime P h hPi).resolve_left hPh
        by_cases hTh : ∀ R ∈ T, ¬ R ∣ h
        · rw [ite_eq_left fun R hR ↦ (Finset.mem_insert.mp hR).elim (fun hRP ↦ hRP ▸ hPh) (hTh R),
            ite_eq_left (hR_iff.mpr hTh), polyMoebius_mul_of_isCoprime hcop,
            polyMoebius_irreducible hPi]; ring
        · rw [ite_eq_right fun hall ↦ hTh fun R hR ↦ hall R (Finset.mem_insert_of_mem hR),
            ite_eq_right (hR_iff.not.mpr hTh), neg_zero]
  · rw [ite_eq_right hkn, sub_zero, hpart]
    suffices hzero : (∑ f ∈ (monicOfDegreeFinset F n).filter (P ∣ ·),
        if ∀ R ∈ T, ¬ R ∣ f then polyMoebius f else 0) = 0 by linarith
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    obtain ⟨hf_mem, hPf⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfm, hfdeg⟩ := mem_monicOfDegreeFinset.mp hf_mem
    exact absurd (hfdeg ▸ hPm.natDegree_le_of_dvd hfm.ne_zero hPf) hkn

private lemma filteredMoebiusSeries_eq_mul_prod (S : Finset F[X])
    (hS : ∀ P ∈ S, Irreducible P ∧ P.Monic) :
    filteredMoebiusSeries (F := F) S =
      (1 - PowerSeries.C (Fintype.card F : ℤ) * PowerSeries.X) *
        ∏ P ∈ S, PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ P.natDegree) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, mul_one, filteredMoebiusSeries_empty]
  | insert P T hPT ih =>
    have hP := hS P (Finset.mem_insert_self P T)
    have hT : ∀ R ∈ T, Irreducible R ∧ R.Monic := fun R hR ↦ hS R (Finset.mem_insert_of_mem hR)
    have hmul := congrArg
      (PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ P.natDegree) 1 * ·)
      (one_sub_X_pow_mul_filteredMoebiusSeries_insert (F := F) hPT hT hP.1 hP.2)
    rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1
      (constantCoeff_one_sub_X_pow hP.1.natDegree_pos), one_mul, ih hT] at hmul
    rw [hmul, Finset.prod_insert hPT]; ring

private lemma sum_coprime_eq_coeff_filteredMoebiusSeries [DecidableEq F]
    {Q : F[X]} [DecidablePred (IsCoprime · Q)] (hQ : Q ≠ 0) (n : ℕ) :
    (∑ f ∈ monicOfDegreeFinset F n, if IsCoprime f Q then polyMoebius f else 0) =
      PowerSeries.coeff n
        (filteredMoebiusSeries (F := F) (UniqueFactorizationMonoid.normalizedFactors Q).toFinset) :=
  by
  classical
  rw [coeff_filteredMoebiusSeries]
  exact Finset.sum_congr rfl fun f _ ↦
    if_congr (isCoprime_iff_forall_normalizedFactors_not_dvd hQ) rfl rfl

/-- **Coprime Degree-Slice Möbius Bound**: for every monic polynomial `Q ∈ F[X]` of degree `d` and
every `n ≥ 1`,
`|∑ f ∈ monicOfDegreeFinset F n, if IsCoprime f Q then polyMoebius f else 0| ≤ (n + 1) ^ d * #F`. -/
theorem abs_sum_monicOfDegreeFinset_coprime_polyMoebius_le {Q : F[X]}
    (hQ : Q.Monic) {n : ℕ} (hn : 1 ≤ n) :
    let _ := Classical.propDecidable
    |∑ f ∈ monicOfDegreeFinset F n, if IsCoprime f Q then polyMoebius f else 0| ≤
      ((n + 1) ^ Q.natDegree * Fintype.card F : ℤ) := by
  dsimp only; classical
  set S : Finset F[X] := (UniqueFactorizationMonoid.normalizedFactors Q).toFinset
  have hS_irr : ∀ P ∈ S, Irreducible P ∧ P.Monic := fun P hP ↦ by
    obtain ⟨hi, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hQ.ne_zero).mp
      (Multiset.mem_toFinset.mp hP)
    exact ⟨hi, hm⟩
  have hS_card : S.card ≤ Q.natDegree :=
    (polyOmega_eq_card_classical Q).symm ▸ polyOmega_le_natDegree Q
  rw [sum_coprime_eq_coeff_filteredMoebiusSeries hQ.ne_zero n,
    filteredMoebiusSeries_eq_mul_prod S hS_irr]
  set H : PowerSeries ℤ :=
    ∏ P ∈ S, PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ P.natDegree) 1
  have hn_succ : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hcoeff : PowerSeries.coeff n
      ((1 - PowerSeries.C (Fintype.card F : ℤ) * PowerSeries.X) * H) =
      PowerSeries.coeff n H - (Fintype.card F : ℤ) * PowerSeries.coeff (n - 1) H := by
    conv_lhs => rw [hn_succ]
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, ← hn_succ]
  rw [hcoeff]
  obtain ⟨hA0, hAle⟩ := coeff_prod_invOfUnit_bounds natDegree S
    (fun P hP ↦ (hS_irr P hP).1.natDegree_pos) n
  obtain ⟨hB0, hBle⟩ := coeff_prod_invOfUnit_bounds natDegree S
    (fun P hP ↦ (hS_irr P hP).1.natDegree_pos) (n - 1)
  set M : ℤ := ((n + 1) ^ Q.natDegree * Fintype.card F : ℤ)
  have hq_ge : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hpow_d : ((n + 1 : ℤ) ^ S.card) ≤ (n + 1 : ℤ) ^ Q.natDegree :=
    pow_le_pow_right₀ (by omega) hS_card
  have hA_M : PowerSeries.coeff n H ≤ M := (hAle.trans hpow_d).trans <| by
    dsimp [M]; nlinarith [pow_nonneg (by positivity : (0 : ℤ) ≤ n + 1) Q.natDegree]
  have hpow_prev : (((n - 1 : ℕ) + 1 : ℤ) ^ S.card) ≤ (n + 1 : ℤ) ^ Q.natDegree :=
    (pow_le_pow_left₀ (by positivity) (by omega : ((n - 1 : ℕ) + 1 : ℤ) ≤ n + 1) _).trans hpow_d
  have hB_M : (Fintype.card F : ℤ) * PowerSeries.coeff (n - 1) H ≤ M :=
    (mul_le_mul_of_nonneg_left (hBle.trans hpow_prev) (by omega)).trans_eq (by dsimp [M]; ring)
  have hBq0 : 0 ≤ (Fintype.card F : ℤ) * PowerSeries.coeff (n - 1) H := mul_nonneg (by omega) hB0
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end DegreeSlicesFiniteField

/-! ### 5. Concrete Positive and Negative Benchmarks over `ZMod 2` and `ZMod 3` -/

section Benchmarks
/-- Negative squarefree / multiplicity benchmark over `ZMod 2`: `X ^ 2` has `polyOmega = 1`,
`polyBigOmega = 2`, `polyMoebius = 0`, and `polyLiouville = 1`. -/
theorem polyMoebius_and_polyLiouville_X_sq_zmod_two :
    polyOmega (X ^ 2 : (ZMod 2)[X]) = 1 ∧ polyBigOmega (X ^ 2 : (ZMod 2)[X]) = 2 ∧
      polyMoebius (X ^ 2 : (ZMod 2)[X]) = 0 ∧ polyLiouville (X ^ 2 : (ZMod 2)[X]) = 1 :=
  ⟨by rw [polyOmega_pow two_ne_zero, polyOmega_irreducible irreducible_X],
    by rw [polyBigOmega_pow, polyBigOmega_irreducible irreducible_X, mul_one],
    polyMoebius_pow_of_two_le le_rfl not_isUnit_X,
    by rw [polyLiouville_pow, polyLiouville_irreducible irreducible_X, neg_one_sq]⟩

/-- Irreducible quadratic benchmark over `ZMod 2`: `polyMoebius (X ^ 2 + X + 1) = -1`. -/
theorem polyMoebius_X_sq_add_X_add_one_zmod_two :
    polyMoebius (X ^ 2 + X + 1 : (ZMod 2)[X]) = -1 := by
  set P : (ZMod 2)[X] := X ^ 2 + X + 1
  have hd : (X + 1 : (ZMod 2)[X]).degree < (X ^ 2 : (ZMod 2)[X]).degree := by
    rw [degree_X_pow]; exact (degree_add_le X 1).trans_lt (max_lt (by simp) (by simp))
  have hPm : P.Monic := by simpa [P, add_assoc] using (monic_X_pow (R := ZMod 2) 2).add_of_left hd
  have hdeg : P.natDegree = 2 := by
    rw [show P = X ^ 2 + (X + 1) by ring,
      natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hd), natDegree_X_pow]
  refine polyMoebius_irreducible ((irreducible_iff_lt_natDegree_lt hPm.ne_zero
    (not_isUnit_of_natDegree_pos P (by omega))).mpr fun q hqm hqd hqp ↦ ?_)
  have hq1 : q.natDegree = 1 := by rw [hdeg, Finset.mem_Ioc] at hqd; omega
  rw [hqm.eq_X_add_C hq1] at hqp
  have hroot : P.eval (-q.coeff 0) = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hqp
    (by rw [eval_add, eval_X, eval_C, neg_add_cancel])
  simp only [P, eval_add, eval_pow, eval_X, eval_one] at hroot
  exact (by decide : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0) (-q.coeff 0) hroot

/-- Composite squarefree benchmark over `ZMod 3`: `polyMoebius (X * (X - 1)) = 1`. -/
theorem polyMoebius_X_mul_X_sub_one_zmod_three :
    polyMoebius (X * (X - 1) : (ZMod 3)[X]) = 1 := by
  have hndvd : ¬ (X : (ZMod 3)[X]) ∣ (X - C 1) := fun ⟨q, hq⟩ ↦ by
    have hev := congrArg (eval (0 : ZMod 3)) hq; simp at hev
  have hcop : IsCoprime (X : (ZMod 3)[X]) (X - C 1) :=
    (EuclideanDomain.dvd_or_coprime X (X - C 1) irreducible_X).resolve_left hndvd
  simpa using (polyMoebius_mul_of_isCoprime hcop).trans (by
    rw [polyMoebius_irreducible irreducible_X,
      polyMoebius_irreducible (irreducible_X_sub_C 1)]; norm_num)

/-- Coprime degree-slice benchmark over `ZMod 3` at `n = 2` and `Q = X`: the coprime sum equals
`-2`, whereas the untwisted sum vanishes. -/
theorem sum_monicOfDegreeFinset_coprime_X_polyMoebius_two_zmod_three :
    let _ := Classical.propDecidable
    (∑ f ∈ monicOfDegreeFinset (ZMod 3) 2,
      if IsCoprime f (X : (ZMod 3)[X]) then polyMoebius f else 0) = -2 ∧
      ∑ f ∈ monicOfDegreeFinset (ZMod 3) 2, polyMoebius f = 0 := by
  dsimp only; classical
  refine ⟨?_, sum_monicOfDegreeFinset_polyMoebius_of_two_le le_rfl⟩
  have hS_eq : (UniqueFactorizationMonoid.normalizedFactors (X : (ZMod 3)[X])).toFinset = {X} := by
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible irreducible_X,
      monic_X.normalize_eq_self, Multiset.toFinset_singleton]
  rw [sum_coprime_eq_coeff_filteredMoebiusSeries X_ne_zero 2, hS_eq,
    filteredMoebiusSeries_eq_mul_prod {X} (by simp [irreducible_X, monic_X]),
    Finset.prod_singleton, natDegree_X, sub_mul, one_mul, map_sub, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    coeff_invOfUnit_one_sub_X_pow one_pos 2, coeff_invOfUnit_one_sub_X_pow one_pos 1, ZMod.card 3]
  norm_num
end Benchmarks
end PaperLib.Polynomial
end
