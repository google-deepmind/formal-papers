module

public import PaperLib.NumberTheory.BhargavaFactorial.Ordering
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.RingTheory.DedekindDomain.Factorization

import Mathlib.RingTheory.Int.Basic

/-!
# Bhargava Factorial Ideals, Recurrence Cocycles, and Integer Specializations

This module defines the Bhargava factorial ideal $[n]!_{S,R}$, the local recurrence cocycle
$a_{S,\mathfrak{p}}(n)$, the global recurrence ideal $\mathfrak{r}_{S,R}(n)$, and their
invertible fractional-ideal units, together with affine-image invariance and the specialization to
integer Bhargava factorials $n!_S$ (including $n!_{\mathbb{Z}} = n!$ and
$n!_{a\mathbb{Z}+b} = a^n n!$ for $a \ge 1$).

## Main declarations

- `IsDedekindDomain.bhargavaFactorial`, `IsDedekindDomain.bhargavaCocycle`,
  `IsDedekindDomain.bhargavaRecurrenceIdeal`, `IsDedekindDomain.bhargavaFactorialUnit`,
  `IsDedekindDomain.bhargavaRecurrenceUnit`: the factorial ideal $[n]!_{S,R}$, recurrence cocycle
  $a_{S,\mathfrak{p}}(n)$, recurrence ideal $\mathfrak{r}_{S,R}(n)$, and invertible
  fractional-ideal units with telescoping product identities.
- `IsDedekindDomain.isPOrdering_image_affine`, `IsDedekindDomain.bhargavaVal_image_affine`,
  `IsDedekindDomain.bhargavaFactorial_image_affine`: affine scaling and translation invariance.
- `Int.heightOneSpectrum`, `Int.primesEquivHeightOneSpectrum`, `Int.bhargavaFactorial`,
  `Int.multiplicity_bhargavaFactorial`, `Int.bhargavaFactorial_div_eq_finprod`,
  `Int.bhargavaFactorial_univ`, `Int.bhargavaFactorial_affine`: rational-prime correspondence and
  the integer Bhargava factorial $n!_S$.

## References

* Brian Diaz, *Bhargava Gamma functions for determinant-admissible sets*, arXiv:2607.26321
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped nonZeroDivisors

namespace IsDedekindDomain

section ExplicitBaseRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- The `n`-th Bhargava factorial ideal
$[n]!_{S,R} = \prod_{\mathfrak p} \mathfrak p^{\nu_{S,\mathfrak p}(n)}$. -/
noncomputable def bhargavaFactorial (S : Set R) (n : ℕ) : Ideal R :=
  ∏ᶠ p : HeightOneSpectrum R, p.asIdeal ^ bhargavaVal p S n

/-- Definitional unfolding of `IsDedekindDomain.bhargavaFactorial`. -/
theorem bhargavaFactorial_def (S : Set R) (n : ℕ) :
    bhargavaFactorial R S n = ∏ᶠ p : HeightOneSpectrum R, p.asIdeal ^ bhargavaVal p S n := by rfl

/-- `[0]!_{S,R} = ⊤`. -/
@[simp, grind =]
theorem bhargavaFactorial_zero (S : Set R) : bhargavaFactorial R S 0 = ⊤ := by
  simp [bhargavaFactorial_def, ← Ideal.one_eq_top]

/-- Every Bhargava factorial ideal is nonzero. -/
theorem bhargavaFactorial_ne_bot (S : Set R) (n : ℕ) : bhargavaFactorial R S n ≠ ⊥ := by
  rw [bhargavaFactorial_def, Ideal.zero_eq_bot.symm]
  exact finprod_ne_zero fun p ↦ pow_ne_zero _ p.ne_bot

end ExplicitBaseRing

section FactorialProperties

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private lemma dvd_of_forall_count_le {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ p : HeightOneSpectrum R,
      (Associates.mk p.asIdeal).count (Associates.mk I).factors ≤
        (Associates.mk p.asIdeal).count (Associates.mk J).factors) :
    I ∣ J := by
  classical
  have hI0 : I ≠ 0 := by simpa [Ideal.zero_eq_bot] using hI
  have hJ0 : J ≠ 0 := by simpa [Ideal.zero_eq_bot] using hJ
  have hIfin := Ideal.hasFiniteMulSupport I
  have hJfin := Ideal.hasFiniteMulSupport J
  let u : Finset (HeightOneSpectrum R) := hIfin.toFinset ∪ hJfin.toFinset
  rw [← Ideal.finprod_heightOneSpectrum_factorization hI0,
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := u)
      (fun p hp ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (hIfin.mem_toFinset.mpr hp)))]
  conv_rhs =>
    rw [← Ideal.finprod_heightOneSpectrum_factorization hJ0,
      finprod_eq_finsetProd_of_mulSupport_subset _ (s := u)
        (fun p hp ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hJfin.mem_toFinset.mpr hp)))]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow _
    (by simpa only [← Ideal.count_associates_factors_eq_multiplicity] using h p)

/-- For non-infinite sets `S`, `bhargavaFactorial R S n` equals `⊤`. -/
theorem bhargavaFactorial_eq_top_of_not_infinite {S : Set R} (hS : ¬ S.Infinite) (n : ℕ) :
    bhargavaFactorial R S n = ⊤ := by
  simp [bhargavaFactorial_def, bhargavaVal_eq_zero_of_not_infinite hS, ← Ideal.one_eq_top]

/-- The `p`-adic multiplicity of `bhargavaFactorial R S n` is `bhargavaVal p S n`. -/
@[simp, grind =]
theorem count_bhargavaFactorial (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) :
    (Associates.mk p.asIdeal).count (Associates.mk (bhargavaFactorial R S n)).factors =
      bhargavaVal p S n := by
  rw [bhargavaFactorial_def]
  exact Ideal.count_finprod_asIdeal_pow (hasFiniteMulSupport_bhargavaVal R S n) p

/-- Divisibility monotonicity of `bhargavaFactorial R S n` in `n`. -/
theorem bhargavaFactorial_dvd_bhargavaFactorial (S : Set R) {m n : ℕ} (hmn : m ≤ n) :
    bhargavaFactorial R S m ∣ bhargavaFactorial R S n :=
  dvd_of_forall_count_le (bhargavaFactorial_ne_bot R S m) (bhargavaFactorial_ne_bot R S n)
    fun p ↦ by simpa using bhargavaVal_mono hmn

/-- Ideal containment monotonicity of `bhargavaFactorial R S n` in `n`. -/
theorem bhargavaFactorial_le_bhargavaFactorial (S : Set R) {m n : ℕ} (hmn : m ≤ n) :
    bhargavaFactorial R S n ≤ bhargavaFactorial R S m :=
  Ideal.dvd_iff_le.mp (bhargavaFactorial_dvd_bhargavaFactorial S hmn)

/-- Subset antitonicity in reverse (divisibility): if `S ⊆ T` and `S` is infinite, then
`[n]!_{T,R} ∣ [n]!_{S,R}`. -/
theorem bhargavaFactorial_dvd_bhargavaFactorial_of_subset {S T : Set R} (hST : S ⊆ T)
    (hS : S.Infinite) (n : ℕ) : bhargavaFactorial R T n ∣ bhargavaFactorial R S n :=
  dvd_of_forall_count_le (bhargavaFactorial_ne_bot R T n) (bhargavaFactorial_ne_bot R S n)
    fun p ↦ by simpa using bhargavaVal_anti_set hST hS n

/-- The local Bhargava recurrence cocycle `a_{S,p}(n) = \nu_{S,p}(n) - \nu_{S,p}(n - 1)`. -/
noncomputable def bhargavaCocycle (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) : ℕ :=
  bhargavaVal p S n - bhargavaVal p S (n - 1)

/-- Definitional unfolding of `IsDedekindDomain.bhargavaCocycle`. -/
theorem bhargavaCocycle_def (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) :
    bhargavaCocycle p S n = bhargavaVal p S n - bhargavaVal p S (n - 1) := by rfl

/-- At `n = 0`, `bhargavaCocycle p S 0 = 0`. -/
@[simp, grind =]
theorem bhargavaCocycle_zero (p : HeightOneSpectrum R) (S : Set R) :
    bhargavaCocycle p S 0 = 0 := by simp [bhargavaCocycle_def]

/-- The local recurrence cocycle is bounded above by `bhargavaVal p S n`. -/
theorem bhargavaCocycle_le_bhargavaVal (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) :
    bhargavaCocycle p S n ≤ bhargavaVal p S n := Nat.sub_le _ _

/-- Summing the local recurrence cocycle over `1 ≤ m ≤ n` telescopes to `bhargavaVal p S n`. -/
theorem sum_Icc_bhargavaCocycle (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, bhargavaCocycle p S m = bhargavaVal p S n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih, bhargavaCocycle_def,
      Nat.add_sub_cancel]
    exact Nat.add_sub_of_le (bhargavaVal_mono (Nat.le_succ n))

end FactorialProperties

section RecurrenceIdeal

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- Finite prime support of the recurrence cocycle. -/
theorem hasFiniteMulSupport_bhargavaCocycle (S : Set R) (n : ℕ) :
    Function.HasFiniteMulSupport fun p : HeightOneSpectrum R ↦
      p.asIdeal ^ bhargavaCocycle p S n := by
  refine (hasFiniteMulSupport_bhargavaVal R S n).subset fun p hp ↦ ?_
  simp only [Function.mem_mulSupport, ne_eq, Ideal.one_eq_top, Ideal.pow_eq_top_iff,
    p.isPrime.ne_top, false_or] at hp ⊢
  exact fun h0 ↦ hp (Nat.le_zero.mp (h0 ▸ bhargavaCocycle_le_bhargavaVal p S n))

/-- The global Bhargava recurrence ideal
$\mathfrak r_{S,R}(n) = \prod_{\mathfrak p} \mathfrak p^{a_{S,\mathfrak p}(n)}$. -/
noncomputable def bhargavaRecurrenceIdeal (S : Set R) (n : ℕ) : Ideal R :=
  ∏ᶠ p : HeightOneSpectrum R, p.asIdeal ^ bhargavaCocycle p S n

/-- Definitional unfolding of `IsDedekindDomain.bhargavaRecurrenceIdeal`. -/
theorem bhargavaRecurrenceIdeal_def (S : Set R) (n : ℕ) :
    bhargavaRecurrenceIdeal R S n =
      ∏ᶠ p : HeightOneSpectrum R, p.asIdeal ^ bhargavaCocycle p S n := by rfl

/-- At `n = 0`, `bhargavaRecurrenceIdeal R S 0 = ⊤`. -/
@[simp, grind =]
theorem bhargavaRecurrenceIdeal_zero (S : Set R) : bhargavaRecurrenceIdeal R S 0 = ⊤ := by
  simp [bhargavaRecurrenceIdeal_def, ← Ideal.one_eq_top]

/-- Every Bhargava recurrence ideal is nonzero. -/
theorem bhargavaRecurrenceIdeal_ne_bot (S : Set R) (n : ℕ) : bhargavaRecurrenceIdeal R S n ≠ ⊥ := by
  rw [bhargavaRecurrenceIdeal_def, Ideal.zero_eq_bot.symm]
  exact finprod_ne_zero fun p ↦ pow_ne_zero _ p.ne_bot

/-- Step recurrence `[n + 1]!_{S,R} = [n]!_{S,R} * \mathfrak r_{S,R}(n + 1)`. -/
theorem bhargavaFactorial_succ (S : Set R) (n : ℕ) :
    bhargavaFactorial R S (n + 1) =
      bhargavaFactorial R S n * bhargavaRecurrenceIdeal R S (n + 1) := by
  rw [bhargavaFactorial_def, bhargavaFactorial_def, bhargavaRecurrenceIdeal_def,
    ← finprod_mul_distrib (hasFiniteMulSupport_bhargavaVal R S n)
      (hasFiniteMulSupport_bhargavaCocycle R S (n + 1))]
  refine finprod_congr fun p ↦ ?_
  rw [← pow_add, bhargavaCocycle_def, Nat.add_sub_cancel,
    Nat.add_sub_of_le (bhargavaVal_mono (Nat.le_succ n))]

/-- Telescoping product `∏ m ∈ Finset.Icc 1 n, \mathfrak r_{S,R}(m) = [n]!_{S,R}`. -/
theorem prod_Icc_bhargavaRecurrenceIdeal (S : Set R) (n : ℕ) :
    ∏ m ∈ Finset.Icc 1 n, bhargavaRecurrenceIdeal R S m = bhargavaFactorial R S n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih, bhargavaFactorial_succ]

end RecurrenceIdeal

/-- The `p`-adic multiplicity of `bhargavaRecurrenceIdeal R S n` is `bhargavaCocycle p S n`. -/
@[simp, grind =]
theorem count_bhargavaRecurrenceIdeal {R : Type*} [CommRing R] [IsDedekindDomain R]
    (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) :
    (Associates.mk p.asIdeal).count (Associates.mk (bhargavaRecurrenceIdeal R S n)).factors =
      bhargavaCocycle p S n := by
  rw [bhargavaRecurrenceIdeal_def]
  exact Ideal.count_finprod_asIdeal_pow (hasFiniteMulSupport_bhargavaCocycle R S n) p

section FractionalIdealUnits

private lemma hasFiniteMulSupport_unitOfPrime_pow {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (e : HeightOneSpectrum R → ℕ)
    (he : Function.HasFiniteMulSupport fun p : HeightOneSpectrum R ↦ p.asIdeal ^ e p) :
    Function.HasFiniteMulSupport fun p : HeightOneSpectrum R ↦ p.unitOfPrime K ^ e p := by
  refine he.subset fun p hp ↦ ?_
  simp only [Function.mem_mulSupport, ne_eq, Ideal.one_eq_top, Ideal.pow_eq_top_iff,
    p.isPrime.ne_top, false_or] at hp ⊢
  exact fun h0 ↦ hp (by simp [h0])

private lemma coe_finprod_unitOfPrime_pow {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (e : HeightOneSpectrum R → ℕ)
    (he : Function.HasFiniteMulSupport fun p : HeightOneSpectrum R ↦ p.asIdeal ^ e p) :
    ((∏ᶠ p : HeightOneSpectrum R, p.unitOfPrime K ^ e p : (FractionalIdeal R⁰ K)ˣ) :
      FractionalIdeal R⁰ K) = ((∏ᶠ p : HeightOneSpectrum R, p.asIdeal ^ e p : Ideal R) :
      FractionalIdeal R⁰ K) := by
  have hmap := MonoidHom.map_finprod (Units.coeHom (FractionalIdeal R⁰ K))
    (hasFiniteMulSupport_unitOfPrime_pow (K := K) e he)
  change (Units.coeHom (FractionalIdeal R⁰ K))
      (∏ᶠ p : HeightOneSpectrum R, p.unitOfPrime K ^ e p) = _
  rw [hmap, FractionalIdeal.coeIdeal_finprod R⁰ K le_rfl]
  exact finprod_congr fun p ↦ by simp [Units.coeHom_apply, FractionalIdeal.coeIdeal_pow]

section ExplicitUnits

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The `n`-th Bhargava factorial as an invertible fractional ideal in `(FractionalIdeal R⁰ K)ˣ`.
-/
noncomputable def bhargavaFactorialUnit (S : Set R) (n : ℕ) : (FractionalIdeal R⁰ K)ˣ :=
  ∏ᶠ p : HeightOneSpectrum R, p.unitOfPrime K ^ bhargavaVal p S n

/-- Definitional unfolding of `IsDedekindDomain.bhargavaFactorialUnit`. -/
theorem bhargavaFactorialUnit_def (S : Set R) (n : ℕ) :
    bhargavaFactorialUnit R K S n =
      ∏ᶠ p : HeightOneSpectrum R, p.unitOfPrime K ^ bhargavaVal p S n := by rfl

/-- At `n = 0`, `bhargavaFactorialUnit R K S 0 = 1`. -/
@[simp, grind =]
theorem bhargavaFactorialUnit_zero (S : Set R) : bhargavaFactorialUnit R K S 0 = 1 := by
  simp [bhargavaFactorialUnit_def]

/-- The fractional ideal underlying `bhargavaFactorialUnit R K S n` is `bhargavaFactorial R S n`. -/
@[simp, grind =]
theorem coe_bhargavaFactorialUnit (S : Set R) (n : ℕ) :
    ((bhargavaFactorialUnit R K S n : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      (bhargavaFactorial R S n : FractionalIdeal R⁰ K) :=
  coe_finprod_unitOfPrime_pow (fun p ↦ bhargavaVal p S n) (hasFiniteMulSupport_bhargavaVal R S n)

/-- The `n`-th Bhargava recurrence ideal as an invertible fractional ideal. -/
noncomputable def bhargavaRecurrenceUnit (S : Set R) (n : ℕ) : (FractionalIdeal R⁰ K)ˣ :=
  ∏ᶠ p : HeightOneSpectrum R, p.unitOfPrime K ^ bhargavaCocycle p S n

/-- Definitional unfolding of `IsDedekindDomain.bhargavaRecurrenceUnit`. -/
theorem bhargavaRecurrenceUnit_def (S : Set R) (n : ℕ) :
    bhargavaRecurrenceUnit R K S n =
      ∏ᶠ p : HeightOneSpectrum R, p.unitOfPrime K ^ bhargavaCocycle p S n := by rfl

/-- At `n = 0`, `bhargavaRecurrenceUnit R K S 0 = 1`. -/
@[simp, grind =]
theorem bhargavaRecurrenceUnit_zero (S : Set R) : bhargavaRecurrenceUnit R K S 0 = 1 := by
  simp [bhargavaRecurrenceUnit_def]

/-- The fractional ideal underlying `bhargavaRecurrenceUnit R K S n` is
`bhargavaRecurrenceIdeal R S n`. -/
@[simp, grind =]
theorem coe_bhargavaRecurrenceUnit (S : Set R) (n : ℕ) :
    ((bhargavaRecurrenceUnit R K S n : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      (bhargavaRecurrenceIdeal R S n : FractionalIdeal R⁰ K) :=
  coe_finprod_unitOfPrime_pow (fun p ↦ bhargavaCocycle p S n)
    (hasFiniteMulSupport_bhargavaCocycle R S n)

/-- Step recurrence for `bhargavaFactorialUnit`. -/
theorem bhargavaFactorialUnit_succ (S : Set R) (n : ℕ) :
    bhargavaFactorialUnit R K S (n + 1) =
      bhargavaFactorialUnit R K S n * bhargavaRecurrenceUnit R K S (n + 1) := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_bhargavaFactorialUnit, coe_bhargavaFactorialUnit,
    coe_bhargavaRecurrenceUnit, ← FractionalIdeal.coeIdeal_mul, bhargavaFactorial_succ]

/-- Telescoping product of `bhargavaRecurrenceUnit`:
`bhargavaFactorialUnit R K S n = ∏ m ∈ Finset.Icc 1 n, bhargavaRecurrenceUnit R K S m`. -/
theorem bhargavaFactorialUnit_eq_prod_Icc (S : Set R) (n : ℕ) :
    bhargavaFactorialUnit R K S n = ∏ m ∈ Finset.Icc 1 n, bhargavaRecurrenceUnit R K S m := by
  refine Units.ext ?_
  have hprod := map_prod (Units.coeHom (FractionalIdeal R⁰ K))
    (fun m ↦ bhargavaRecurrenceUnit R K S m) (Finset.Icc 1 n)
  rw [coe_bhargavaFactorialUnit]
  change _ = (Units.coeHom (FractionalIdeal R⁰ K))
      (∏ m ∈ Finset.Icc 1 n, bhargavaRecurrenceUnit R K S m)
  rw [hprod]
  simp only [Units.coeHom_apply, coe_bhargavaRecurrenceUnit]
  change (FractionalIdeal.coeIdealHom R⁰ K) (bhargavaFactorial R S n) =
    ∏ m ∈ Finset.Icc 1 n, (FractionalIdeal.coeIdealHom R⁰ K) (bhargavaRecurrenceIdeal R S m)
  rw [← map_prod (FractionalIdeal.coeIdealHom R⁰ K), prod_Icc_bhargavaRecurrenceIdeal]

/-- Ratio formula for `bhargavaRecurrenceUnit` at `1 ≤ n`. -/
theorem bhargavaRecurrenceUnit_eq_div (S : Set R) {n : ℕ} (hn : 1 ≤ n) :
    bhargavaRecurrenceUnit R K S n =
      bhargavaFactorialUnit R K S n * (bhargavaFactorialUnit R K S (n - 1))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [Nat.succ_sub_one, eq_mul_inv_iff_mul_eq, mul_comm, ← bhargavaFactorialUnit_succ]

end ExplicitUnits

/-- The `p`-adic multiplicity of `bhargavaFactorialUnit R K S n` is `bhargavaVal p S n`. -/
@[grind =]
theorem count_bhargavaFactorialUnit {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) :
    FractionalIdeal.count K p
        ((bhargavaFactorialUnit R K S n : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      bhargavaVal p S n := by
  rw [coe_bhargavaFactorialUnit,
    FractionalIdeal.count_coeIdeal K p (bhargavaFactorial_ne_bot R S n)]
  exact_mod_cast count_bhargavaFactorial p S n

/-- The `p`-adic multiplicity of `bhargavaRecurrenceUnit R K S n` is `bhargavaCocycle p S n`. -/
@[grind =]
theorem count_bhargavaRecurrenceUnit {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) :
    FractionalIdeal.count K p
        ((bhargavaRecurrenceUnit R K S n : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      bhargavaCocycle p S n := by
  rw [coe_bhargavaRecurrenceUnit,
    FractionalIdeal.count_coeIdeal K p (bhargavaRecurrenceIdeal_ne_bot R S n)]
  exact_mod_cast count_bhargavaRecurrenceIdeal p S n

end FractionalIdealUnits

section AffineImage

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

omit [IsDedekindDomain R] in
private lemma prod_range_affine_sub (seq : ℕ → R) (a b z : R) (n : ℕ) :
    ∏ j ∈ Finset.range n, ((a * z + b) - (a * seq j + b)) =
      a ^ n * ∏ j ∈ Finset.range n, (z - seq j) := by
  have hterm : ∀ j, (a * z + b) - (a * seq j + b) = a * (z - seq j) := fun j ↦ by ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- Pushing a `p`-ordering forward along an affine map `x ↦ a * x + b` yields a `p`-ordering
of the image `(fun x ↦ a * x + b) '' S`. -/
theorem isPOrdering_image_affine {p : HeightOneSpectrum R} {S : Set R} {seq : ℕ → R}
    (hseq : IsPOrdering p S seq) (a b : R) :
    IsPOrdering p ((fun x ↦ a * x + b) '' S) (fun k ↦ a * seq k + b) := by
  rw [isPOrdering_iff]
  refine ⟨fun k ↦ ⟨seq k, hseq.mem k, rfl⟩, fun n y hy ↦ ?_⟩
  obtain ⟨x, hxS, rfl⟩ := hy
  rw [prod_range_affine_sub seq a b x n, prod_range_affine_sub seq a b (seq n) n, map_mul, map_mul]
  exact mul_le_mul_right (hseq.maximal_intValuation n hxS) _

/-- Under an affine transformation `x ↦ a * x + b` (`a ≠ 0`) of an infinite set `S`, the
`p`-adic Bhargava valuation increases by `n * count p (a)`. -/
theorem bhargavaVal_image_affine (p : HeightOneSpectrum R) {S : Set R} (hS : S.Infinite)
    {a : R} (ha : a ≠ 0) (b : R) (n : ℕ) :
    bhargavaVal p ((fun x ↦ a * x + b) '' S) n =
      bhargavaVal p S n +
        n * (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {a})).factors := by
  let seq := (exists_isPOrdering p S hS).choose
  have hseq := (exists_isPOrdering p S hS).choose_spec
  have himgInf : ((fun x ↦ a * x + b) '' S).Infinite :=
    hS.image (fun x _ y _ hxy ↦ mul_left_cancel₀ ha (add_right_cancel hxy))
  rw [bhargavaVal_eq_of_isPOrdering himgInf (isPOrdering_image_affine hseq a b) n,
    bhargavaVal_eq_of_isPOrdering hS hseq n, prod_range_affine_sub seq a b (seq n) n,
    ← Ideal.span_singleton_mul_span_singleton, ← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero'.mpr (pow_ne_zero n ha))
      (Associates.mk_ne_zero'.mpr (hseq.prod_sub_ne_zero hS n)) p.associates_irreducible,
    ← Ideal.span_singleton_pow, Associates.mk_pow,
    Associates.count_pow (Associates.mk_ne_zero'.mpr ha) p.associates_irreducible n, add_comm]

/-- Affine scaling and translation law for Bhargava factorial ideals: for an infinite subset
`S ⊆ R`, `a ≠ 0`, and `b : R`, `[n]!_{aS + b, R} = (a ^ n) * [n]!_{S, R}`. -/
theorem bhargavaFactorial_image_affine {S : Set R} (hS : S.Infinite) {a : R} (ha : a ≠ 0)
    (b : R) (n : ℕ) :
    bhargavaFactorial R ((fun x ↦ a * x + b) '' S) n =
      Ideal.span {a ^ n} * bhargavaFactorial R S n := by
  have ha0 : (Ideal.span {a ^ n} : Ideal R) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using pow_ne_zero n ha
  have hbf0 : (bhargavaFactorial R S n : Ideal R) ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using bhargavaFactorial_ne_bot R S n
  rw [← Ideal.finprod_heightOneSpectrum_factorization (mul_ne_zero ha0 hbf0), bhargavaFactorial_def]
  refine finprod_congr fun p ↦ ?_
  simp only [HeightOneSpectrum.maxPowDividing]
  congr 1
  rw [← Ideal.count_associates_factors_eq_multiplicity, bhargavaVal_image_affine p hS ha b n,
    ← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero.mpr ha0)
      (Associates.mk_ne_zero.mpr hbf0) p.associates_irreducible,
    ← Ideal.span_singleton_pow, Associates.mk_pow,
    Associates.count_pow (Associates.mk_ne_zero'.mpr ha) p.associates_irreducible n,
    count_bhargavaFactorial, add_comm]

end AffineImage

end IsDedekindDomain

namespace Int

open IsDedekindDomain
open scoped Nat

section IntPrimes

/-- The height-one prime ideal `(p)` of `ℤ` attached to a prime natural number `p`. -/
def heightOneSpectrum {p : ℕ} (hp : p.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  ne_bot := mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hp.ne_zero)

/-- Definitional ideal of `Int.heightOneSpectrum`. -/
@[simp, grind =]
theorem heightOneSpectrum_asIdeal {p : ℕ} (hp : p.Prime) :
    (heightOneSpectrum hp).asIdeal = Ideal.span {(p : ℤ)} := by rfl

/-- Equivalence between rational primes `Nat.Primes` and `HeightOneSpectrum ℤ`. -/
noncomputable def primesEquivHeightOneSpectrum : Nat.Primes ≃ HeightOneSpectrum ℤ where
  toFun p := heightOneSpectrum p.property
  invFun v := ⟨v.asIdeal.absNorm, by
    have hne : (v.asIdeal.absNorm : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
    have hpr : Prime (v.asIdeal.absNorm : ℤ) :=
      (Ideal.span_singleton_prime hne).mp
        (by simpa [Int.ideal_span_absNorm_eq_self] using v.isPrime)
    simpa using Int.prime_iff_natAbs_prime.mp hpr⟩
  left_inv p := Subtype.ext (by
    change (heightOneSpectrum p.property).asIdeal.absNorm = p.val
    rw [heightOneSpectrum_asIdeal, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one])
  right_inv v := by ext1; exact Int.ideal_span_absNorm_eq_self v.asIdeal

/-- Forward evaluation of `Int.primesEquivHeightOneSpectrum`. -/
@[simp, grind =]
theorem primesEquivHeightOneSpectrum_apply (p : Nat.Primes) :
    primesEquivHeightOneSpectrum p = heightOneSpectrum p.property := by rfl

/-- Underlying natural prime of `primesEquivHeightOneSpectrum.symm`. -/
@[simp, grind =]
theorem primesEquivHeightOneSpectrum_symm_coe (v : HeightOneSpectrum ℤ) :
    ((primesEquivHeightOneSpectrum.symm v : Nat.Primes) : ℕ) = v.asIdeal.absNorm := by rfl

end IntPrimes

/-- The integer Bhargava factorial `n!_S` of a subset `S : Set ℤ`. -/
noncomputable def bhargavaFactorial (S : Set ℤ) (n : ℕ) : ℕ :=
  (IsDedekindDomain.bhargavaFactorial ℤ S n).absNorm

/-- Definitional unfolding of `Int.bhargavaFactorial`. -/
theorem bhargavaFactorial_def (S : Set ℤ) (n : ℕ) :
    bhargavaFactorial S n = (IsDedekindDomain.bhargavaFactorial ℤ S n).absNorm := by rfl

/-- At `n = 0`, `Int.bhargavaFactorial S 0 = 1`. -/
@[simp, grind =]
theorem bhargavaFactorial_zero (S : Set ℤ) : bhargavaFactorial S 0 = 1 := by
  simp [bhargavaFactorial_def]

/-- `Int.bhargavaFactorial S n` is positive. -/
theorem bhargavaFactorial_pos (S : Set ℤ) (n : ℕ) : 0 < bhargavaFactorial S n :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (IsDedekindDomain.bhargavaFactorial_ne_bot ℤ S n))

/-- `Int.bhargavaFactorial S n` is nonzero. -/
theorem bhargavaFactorial_ne_zero (S : Set ℤ) (n : ℕ) : bhargavaFactorial S n ≠ 0 :=
  (bhargavaFactorial_pos S n).ne'

/-- Principal-ideal identification over `ℤ`: `[n]!_{S,ℤ} = (n!_S)`. -/
theorem span_bhargavaFactorial (S : Set ℤ) (n : ℕ) :
    IsDedekindDomain.bhargavaFactorial ℤ S n = Ideal.span {(bhargavaFactorial S n : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

private lemma count_span_int_eq_multiplicity {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (Associates.mk (Ideal.span {(p : ℤ)})).count
        (Associates.mk (Ideal.span {(m : ℤ)})).factors =
      multiplicity p m := by
  have hmz : (Ideal.span {(m : ℤ)} : Ideal ℤ) ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hm)
  let v := heightOneSpectrum hp
  have key : ∀ k : ℕ,
      k ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(m : ℤ)})).factors ↔
        k ≤ multiplicity p m := fun k ↦ by
    rw [v.le_count_associates_iff_le_pow hmz, heightOneSpectrum_asIdeal, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_span_singleton, ← Int.natCast_pow, Int.natCast_dvd_natCast,
      Nat.pow_dvd_iff_le_multiplicity hp.ne_one hm]
  exact le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)

/-- **Prime valuation agreement**: for every prime `p`, the `p`-adic multiplicity of
`Int.bhargavaFactorial S n` equals `bhargavaVal (Int.heightOneSpectrum hp) S n`. -/
@[simp, grind =]
theorem multiplicity_bhargavaFactorial (S : Set ℤ) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    multiplicity p (bhargavaFactorial S n) = bhargavaVal (heightOneSpectrum hp) S n := by
  rw [← count_span_int_eq_multiplicity hp (bhargavaFactorial_ne_zero S n),
    ← span_bhargavaFactorial S n]
  exact count_bhargavaFactorial (heightOneSpectrum hp) S n

/-- `padicValNat` agreement for `Int.bhargavaFactorial`. -/
@[simp, grind =]
theorem padicValNat_bhargavaFactorial (S : Set ℤ) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    padicValNat p (bhargavaFactorial S n) = bhargavaVal (heightOneSpectrum hp) S n := by
  rw [Nat.padicValNat_def, multiplicity_bhargavaFactorial S n hp]

private lemma prod_heightOneSpectrum_absNorm_pow_eq_finprod_primes (e : HeightOneSpectrum ℤ → ℕ)
    (hfin : Function.HasFiniteMulSupport fun v : HeightOneSpectrum ℤ ↦ v.asIdeal ^ e v) :
    (∏ᶠ v : HeightOneSpectrum ℤ, v.asIdeal ^ e v).absNorm =
      ∏ᶠ p : Nat.Primes, (p : ℕ) ^ e (heightOneSpectrum p.property) := by
  rw [map_finprod Ideal.absNorm hfin,
    show (fun v : HeightOneSpectrum ℤ ↦ (v.asIdeal ^ e v).absNorm) =
      fun v ↦ v.asIdeal.absNorm ^ e v from funext fun v ↦ map_pow Ideal.absNorm _ _,
    ← finprod_comp_equiv primesEquivHeightOneSpectrum (f := fun v ↦ v.asIdeal.absNorm ^ e v)]
  exact finprod_congr fun p ↦ by
    rw [primesEquivHeightOneSpectrum_apply, heightOneSpectrum_asIdeal, Ideal.absNorm_span_natCast,
      Module.finrank_self, pow_one]

/-- Prime-power product factorization of `Int.bhargavaFactorial S n`. -/
theorem bhargavaFactorial_eq_finprod (S : Set ℤ) (n : ℕ) :
    bhargavaFactorial S n =
      ∏ᶠ p : Nat.Primes, (p : ℕ) ^ bhargavaVal (heightOneSpectrum p.property) S n := by
  rw [bhargavaFactorial_def, IsDedekindDomain.bhargavaFactorial_def]
  exact prod_heightOneSpectrum_absNorm_pow_eq_finprod_primes _
    (IsDedekindDomain.hasFiniteMulSupport_bhargavaVal ℤ S n)

/-- Divisibility monotonicity of `Int.bhargavaFactorial` in `n`. -/
theorem bhargavaFactorial_dvd_of_le (S : Set ℤ) {m n : ℕ} (hmn : m ≤ n) :
    bhargavaFactorial S m ∣ bhargavaFactorial S n :=
  Ideal.absNorm_dvd_absNorm_of_le (bhargavaFactorial_le_bhargavaFactorial S hmn)

/-- Step recurrence for `Int.bhargavaFactorial`:
`(n + 1)!_S = n!_S * (bhargavaRecurrenceIdeal ℤ S (n + 1)).absNorm`. -/
theorem bhargavaFactorial_succ (S : Set ℤ) (n : ℕ) :
    bhargavaFactorial S (n + 1) =
      bhargavaFactorial S n * (IsDedekindDomain.bhargavaRecurrenceIdeal ℤ S (n + 1)).absNorm := by
  rw [bhargavaFactorial_def, bhargavaFactorial_def, IsDedekindDomain.bhargavaFactorial_succ,
    map_mul Ideal.absNorm]

/-- Ratio formula for `Int.bhargavaFactorial` in terms of `bhargavaRecurrenceIdeal`:
`n!_S / (n - 1)!_S = (bhargavaRecurrenceIdeal ℤ S n).absNorm`. -/
theorem bhargavaFactorial_div_eq_absNorm (S : Set ℤ) {n : ℕ} (hn : 1 ≤ n) :
    bhargavaFactorial S n / bhargavaFactorial S (n - 1) =
      (IsDedekindDomain.bhargavaRecurrenceIdeal ℤ S n).absNorm := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [Nat.succ_sub_one, bhargavaFactorial_succ]
  exact Nat.mul_div_cancel_left _ (bhargavaFactorial_pos S m)

/-- Prime-power product ratio formula for `Int.bhargavaFactorial`: for `1 ≤ n`,
`n!_S / (n - 1)!_S = ∏ᶠ p : Nat.Primes, p ^ bhargavaCocycle (heightOneSpectrum p.2) S n`. -/
theorem bhargavaFactorial_div_eq_finprod (S : Set ℤ) {n : ℕ} (hn : 1 ≤ n) :
    bhargavaFactorial S n / bhargavaFactorial S (n - 1) =
      ∏ᶠ p : Nat.Primes, (p : ℕ) ^ bhargavaCocycle (heightOneSpectrum p.property) S n := by
  rw [bhargavaFactorial_div_eq_absNorm S hn, IsDedekindDomain.bhargavaRecurrenceIdeal_def]
  exact prod_heightOneSpectrum_absNorm_pow_eq_finprod_primes _
    (IsDedekindDomain.hasFiniteMulSupport_bhargavaCocycle ℤ S n)

/-- Prime valuation of the Bhargava factorial ratio `n!_S / (n - 1)!_S`. -/
theorem multiplicity_bhargavaFactorial_div (S : Set ℤ) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    multiplicity p (bhargavaFactorial S n / bhargavaFactorial S (n - 1)) =
      bhargavaCocycle (heightOneSpectrum hp) S n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.multiplicity_div_of_dvd (bhargavaFactorial_dvd_of_le S (Nat.sub_le n 1)),
    multiplicity_bhargavaFactorial S n hp, multiplicity_bhargavaFactorial S (n - 1) hp,
    bhargavaCocycle_def]

section ClassicalAndAffine

private lemma prod_range_natCast_sub (n : ℕ) :
    ∏ j ∈ Finset.range n, ((n : ℤ) - (j : ℤ)) = (n ! : ℤ) := by
  have h1 : ∏ j ∈ Finset.range n, ((n : ℤ) - (j : ℤ)) =
      ∏ i ∈ Finset.range n, ((i + 1 : ℕ) : ℤ) := by
    rw [← Finset.prod_range_reflect (fun i ↦ ((i + 1 : ℕ) : ℤ)) n]
    exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
  rw [h1, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

private lemma factorial_dvd_prod_range_sub (n : ℕ) (x : ℤ) :
    (n ! : ℤ) ∣ ∏ j ∈ Finset.range n, (x - (j : ℤ)) := by
  have h1 : ∏ j ∈ Finset.range n, (x - (j : ℤ)) =
      ∏ i ∈ Finset.range n, ((x - (n : ℤ) + 1) + (i : ℤ)) := by
    rw [← Finset.prod_range_reflect (fun i ↦ (x - (n : ℤ) + 1) + (i : ℤ)) n]
    exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
  rw [h1]; exact Nat.factorial_coe_dvd_prod n (x - (n : ℤ) + 1)

/-- The sequence `0, 1, 2, ...` is a simultaneous `p`-ordering of `ℤ` at every height-one prime
`p`. -/
theorem isPOrdering_natCast_univ (p : HeightOneSpectrum ℤ) :
    IsPOrdering p Set.univ (fun n : ℕ ↦ (n : ℤ)) := by
  rw [isPOrdering_iff]
  refine ⟨fun _ ↦ Set.mem_univ _, fun n x _ ↦ ?_⟩
  rw [prod_range_natCast_sub n]
  obtain ⟨k, hk⟩ := factorial_dvd_prod_range_sub n x
  rw [hk, map_mul]
  exact mul_le_of_le_one_right' (p.intValuation_le_one k)

/-- For the full ring of integers `ℤ`, `Int.bhargavaFactorial Set.univ n = n !`. -/
@[simp, grind =]
theorem bhargavaFactorial_univ (n : ℕ) : bhargavaFactorial Set.univ n = n ! := by
  rw [bhargavaFactorial_def]
  have heq : IsDedekindDomain.bhargavaFactorial ℤ Set.univ n = Ideal.span {(n ! : ℤ)} := by
    have hn0 : (Ideal.span {(n ! : ℤ)} : Ideal ℤ) ≠ 0 := by
      simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using
        Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← Ideal.finprod_heightOneSpectrum_factorization hn0, IsDedekindDomain.bhargavaFactorial_def]
    refine finprod_congr fun p ↦ ?_
    simp [HeightOneSpectrum.maxPowDividing, ← Ideal.count_associates_factors_eq_multiplicity,
      bhargavaVal_eq_of_isPOrdering Set.infinite_univ (isPOrdering_natCast_univ p) n,
      prod_range_natCast_sub n]
  rw [heq, Ideal.absNorm_span_natCast]; simp

/-- For an affine arithmetic progression `S = {x : ℤ | ∃ m : ℤ, x = a * m + b}` with `1 ≤ a`,
`Int.bhargavaFactorial S n = a ^ n * n !`. -/
theorem bhargavaFactorial_affine {a : ℕ} (ha : 1 ≤ a) (b : ℤ) (n : ℕ) :
    bhargavaFactorial {x : ℤ | ∃ m : ℤ, x = (a : ℤ) * m + b} n = a ^ n * n ! := by
  have ha0 : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hset : {x : ℤ | ∃ m : ℤ, x = (a : ℤ) * m + b} =
      (fun m : ℤ ↦ (a : ℤ) * m + b) '' Set.univ := by ext x; simp [eq_comm]
  rw [bhargavaFactorial_def, hset, bhargavaFactorial_image_affine Set.infinite_univ ha0 b n,
    span_bhargavaFactorial Set.univ n, bhargavaFactorial_univ,
    Ideal.span_singleton_mul_span_singleton, ← Nat.cast_pow, ← Nat.cast_mul,
    Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

end ClassicalAndAffine

end Int
