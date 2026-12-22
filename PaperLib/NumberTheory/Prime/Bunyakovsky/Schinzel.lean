module

public import PaperLib.NumberTheory.Prime.Bunyakovsky.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Schinzel's Hypothesis H and Simultaneous Polynomial Prime Values

This module formalizes admissible finite families of integer polynomials
(`PaperLib.Polynomial.IsSchinzelFamily`), simultaneous positive prime values
(`PaperLib.Polynomial.HasInfinitelyManySimultaneousPrimes`), and the canonical statement (under
standard Lean axioms) of **Schinzel's Hypothesis H** (A. Schinzel and W. Sierpiński, *Acta
Arithmetica* **4** (1958), 185–208) following Mathlib's `RiemannHypothesis` pattern.

## Main declarations

- Fixed-divisor divisibility & GCD certificates:
  `PaperLib.Polynomial.HasNoFixedPrimeDivisor.of_dvd`,
  `PaperLib.Polynomial.HasNoFixedPrimeDivisor.of_mul_left`,
  `PaperLib.Polynomial.HasNoFixedPrimeDivisor.of_mul_right`,
  `PaperLib.Polynomial.HasNoFixedPrimeDivisor.of_mem_finset`,
  `PaperLib.Polynomial.hasNoFixedPrimeDivisor_one`,
  `PaperLib.Polynomial.hasNoFixedPrimeDivisor_prod_image_iff`,
  `PaperLib.Polynomial.hasNoFixedPrimeDivisor_prod_univ_iff_image`,
  `PaperLib.Polynomial.hasNoFixedPrimeDivisor_of_gcd_eval`,
  `PaperLib.Polynomial.hasNoFixedPrimeDivisor_of_coprime_eval`,
  `PaperLib.Polynomial.hasNoFixedPrimeDivisor_of_gcd_eval_dvd_prime`.
- Linear irreducibility and Bunyakovsky criteria over `ℤ`:
  `PaperLib.Polynomial.irreducible_C_mul_X_add_C_iff`,
  `PaperLib.Polynomial.irreducible_C_mul_X_add_C_of_gcd_eq_one`,
  `PaperLib.Polynomial.isBunyakovsky_C_mul_X_add_C_iff`,
  `PaperLib.Polynomial.isBunyakovsky_C_mul_X_add_C`,
  `PaperLib.Polynomial.isBunyakovsky_X_add_C`,
  `PaperLib.Polynomial.isRelPrime_of_irreducible_of_leadingCoeff_pos_of_ne`.
- Admissible Schinzel families:
  `PaperLib.Polynomial.IsSchinzelFamily`, `PaperLib.Polynomial.isSchinzelFamily_def`,
  `PaperLib.Polynomial.isSchinzelFamily_iff`, `PaperLib.Polynomial.isSchinzelFamily_empty`,
  `PaperLib.Polynomial.isSchinzelFamily_singleton_iff`,
  `PaperLib.Polynomial.IsSchinzelFamily.leadingCoeff_pos_of_mem`,
  `PaperLib.Polynomial.IsSchinzelFamily.irreducible_of_mem`,
  `PaperLib.Polynomial.IsSchinzelFamily.hasNoFixedPrimeDivisor_prod`,
  `PaperLib.Polynomial.IsSchinzelFamily.subset`,
  `PaperLib.Polynomial.IsSchinzelFamily.isBunyakovsky_of_mem`,
  `PaperLib.Polynomial.IsSchinzelFamily.natDegree_pos_of_mem`,
  `PaperLib.Polynomial.IsSchinzelFamily.isRelPrime_of_mem_of_ne`,
  `PaperLib.Polynomial.isSchinzelFamily_iff_forall_prime`,
  `PaperLib.Polynomial.isSchinzelFamily_iff_forall_prime_int`,
  `PaperLib.Polynomial.isSchinzelFamily_iff_zmod`.
- Simultaneous positive prime values & product necessity:
  `PaperLib.Polynomial.HasInfinitelyManySimultaneousPrimes`,
  `PaperLib.Polynomial.hasInfinitelyManySimultaneousPrimes_def`,
  `PaperLib.Polynomial.hasInfinitelyManySimultaneousPrimes_iff`,
  `PaperLib.Polynomial.hasInfinitelyManySimultaneousPrimes_iff_natPrime`,
  `PaperLib.Polynomial.hasInfinitelyManySimultaneousPrimes_iff_forall_exists`,
  `PaperLib.Polynomial.hasInfinitelyManySimultaneousPrimes_iff_frequently`,
  `PaperLib.Polynomial.hasInfinitelyManySimultaneousPrimes_singleton_iff`,
  `PaperLib.Polynomial.hasInfinitelyManySimultaneousPrimes_empty`,
  `PaperLib.Polynomial.HasInfinitelyManySimultaneousPrimes.subset`,
  `PaperLib.Polynomial.HasInfinitelyManySimultaneousPrimes.hasInfinitelyManyPrimeValues_of_mem`,
  `PaperLib.Polynomial.not_hasInfinitelyManySimultaneousPrimes_of_fixed_prime_divisor`.
- Canonical open conjecture, tuple equivalence & conditional consequences:
  `PaperLib.Polynomial.SchinzelHypothesisH`, `PaperLib.Polynomial.schinzelHypothesisH_def`,
  `PaperLib.Polynomial.schinzelHypothesisH_iff`,
  `PaperLib.Polynomial.SchinzelHypothesisH.infinite_simultaneous_primes_tuple`,
  `PaperLib.Polynomial.SchinzelHypothesisH.exists_simultaneous_primes_tuple_gt`,
  `PaperLib.Polynomial.schinzelHypothesisH_iff_tuple`,
  `PaperLib.Polynomial.SchinzelHypothesisH.bunyakovskyConjecture`,
  `PaperLib.Polynomial.isSchinzelFamily_twin_primes`,
  `PaperLib.Polynomial.SchinzelHypothesisH.twin_primes`,
  `PaperLib.Polynomial.isSchinzelFamily_sophie_germain`,
  `PaperLib.Polynomial.SchinzelHypothesisH.sophie_germain_primes`.
- Unconditional theorems & sharpness witnesses (in `PaperLib.Polynomial`):
  `IsSchinzelFamily.hasInfinitelyManySimultaneousPrimes_singleton_of_natDegree_eq_one`,
  `PaperLib.Polynomial.isBunyakovsky_X_add_one`,
  `PaperLib.Polynomial.two_dvd_eval_X_mul_X_add_one`,
  `PaperLib.Polynomial.not_isSchinzelFamily_X_pair_X_add_one`,
  `PaperLib.Polynomial.setOf_simultaneous_primes_X_pair_X_add_one`,
  `PaperLib.Polynomial.not_hasInfinitelyManySimultaneousPrimes_X_pair_X_add_one`,
  `PaperLib.Polynomial.hasNoFixedPrimeDivisor_sq_add_two_X_add_two`.

## References

- R. K. Guy, *Unsolved Problems in Number Theory*, Springer, New York, 1981.
  DOI: 10.1007/978-1-4757-1738-9.
- A. Schinzel and W. Sierpiński, *Sur certaines hypothèses concernant les nombres premiers*,
  Acta Arithmetica, 4 (1958), 185–208. DOI: 10.4064/aa-4-3-185-208.
* Amirali Fatehizadeh, *A generalization of the Erdős-Sierpiński conjecture*, arXiv:2605.21524
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter _root_.Polynomial

namespace PaperLib.Polynomial

/-! ### 1. Divisibility, Product & GCD Criteria for `HasNoFixedPrimeDivisor` -/

private lemma prime_dvd_finset_prod_iff {ι : Type*} (s : Finset ι) (g : ι → ℤ) {p : ℤ}
    (hp : Prime p) : p ∣ ∏ i ∈ s, g i ↔ ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih, Finset.exists_mem_insert]

private lemma eval_zmod_eq_zero_iff_dvd' (f : ℤ[X]) (p : ℕ) (n : ℤ) :
    (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = 0 ↔ (p : ℤ) ∣ f.eval n := by
  have hev :
      (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = ((f.eval n : ℤ) : ZMod p) := by
    simp
  rw [hev, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Fixed-divisor freeness is inherited downward under polynomial divisibility: if `g ∣ h` in
`ℤ[X]` and `h` has no fixed prime divisor, then `g` has no fixed prime divisor. -/
theorem HasNoFixedPrimeDivisor.of_dvd {g h : ℤ[X]} (hdvd : g ∣ h)
    (hh : HasNoFixedPrimeDivisor h) : HasNoFixedPrimeDivisor g := by
  rw [hasNoFixedPrimeDivisor_iff] at hh ⊢
  rcases hdvd with ⟨q, rfl⟩
  intro d hd
  refine hh d fun n hn ↦ ?_
  rw [_root_.Polynomial.eval_mul]
  exact dvd_mul_of_dvd_left (hd n hn) _

/-- Left factor inheritance of `HasNoFixedPrimeDivisor`. -/
theorem HasNoFixedPrimeDivisor.of_mul_left {g h : ℤ[X]} (hh : HasNoFixedPrimeDivisor (g * h)) :
    HasNoFixedPrimeDivisor g :=
  hh.of_dvd (dvd_mul_right g h)

/-- Right factor inheritance of `HasNoFixedPrimeDivisor`. -/
theorem HasNoFixedPrimeDivisor.of_mul_right {g h : ℤ[X]} (hh : HasNoFixedPrimeDivisor (g * h)) :
    HasNoFixedPrimeDivisor h :=
  hh.of_dvd (dvd_mul_left h g)

/-- If a finite product `∏ j ∈ s, P j` has no fixed prime divisor, then each factor `P i` (`i ∈ s`)
has no fixed prime divisor. -/
theorem HasNoFixedPrimeDivisor.of_mem_finset {ι : Type*} {s : Finset ι} {P : ι → ℤ[X]} {i : ι}
    (hi : i ∈ s) (hprod : HasNoFixedPrimeDivisor (∏ j ∈ s, P j)) :
    HasNoFixedPrimeDivisor (P i) :=
  hprod.of_dvd (Finset.dvd_prod_of_mem P hi)

/-- The constant polynomial `1 : ℤ[X]` has no fixed prime divisor. -/
theorem hasNoFixedPrimeDivisor_one : HasNoFixedPrimeDivisor (1 : ℤ[X]) := by
  rw [hasNoFixedPrimeDivisor_iff]
  intro d hd
  have h1 : (d : ℤ) ∣ 1 := by simpa using hd 1 le_rfl
  exact_mod_cast Int.eq_one_of_dvd_one (Nat.cast_nonneg d) h1

/-- Unconditional multiplicity invariance of `HasNoFixedPrimeDivisor` for finite products: a prime
`p` divides `∏ i ∈ s, P i(n)` if and only if it divides `P i(n)` for some `i ∈ s`, which depends
only on the image finset `s.image P`. -/
theorem hasNoFixedPrimeDivisor_prod_image_iff {ι : Type*} (s : Finset ι) (P : ι → ℤ[X]) :
    HasNoFixedPrimeDivisor (∏ f ∈ s.image P, f) ↔
      HasNoFixedPrimeDivisor (∏ i ∈ s, P i) := by
  rw [hasNoFixedPrimeDivisor_iff_forall_prime_nat, hasNoFixedPrimeDivisor_iff_forall_prime_nat]
  refine forall₂_congr fun p hp ↦ exists_congr fun n ↦ and_congr_right fun _ ↦ not_congr ?_
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [_root_.Polynomial.eval_prod, _root_.Polynomial.eval_prod,
    prime_dvd_finset_prod_iff (s.image P) (fun f ↦ f.eval (n : ℤ)) hpZ,
    prime_dvd_finset_prod_iff s (fun i ↦ (P i).eval (n : ℤ)) hpZ, Finset.exists_mem_image]

/-- Unconditional equivalence between fixed-divisor freeness of an `m`-tuple product
`∏ i : Fin m, P i` and fixed-divisor freeness of its deduplicated image product
`∏ f ∈ Finset.univ.image P, f` (requiring no injectivity hypothesis on `P`). -/
theorem hasNoFixedPrimeDivisor_prod_univ_iff_image {m : ℕ} (P : Fin m → ℤ[X]) :
    HasNoFixedPrimeDivisor (∏ i : Fin m, P i) ↔
      HasNoFixedPrimeDivisor (∏ f ∈ Finset.univ.image P, f) :=
  (hasNoFixedPrimeDivisor_prod_image_iff Finset.univ P).symm

/-- Practical two-point GCD criterion for `HasNoFixedPrimeDivisor`: if every prime `p` dividing
`Int.gcd (f.eval a) (f.eval b)` fails to divide `f.eval c` for some `c : ℤ`, then `f` has no fixed
prime divisor. When `f.eval a ≠ 0` or `f.eval b ≠ 0`, `Int.gcd (f.eval a) (f.eval b)` is positive
and therefore has only finitely many prime divisors to inspect. -/
theorem hasNoFixedPrimeDivisor_of_gcd_eval {f : ℤ[X]} {a b : ℤ}
    (hp : ∀ p : ℕ, p.Prime → p ∣ Int.gcd (f.eval a) (f.eval b) →
      ∃ c : ℤ, ¬ ((p : ℤ) ∣ f.eval c)) :
    HasNoFixedPrimeDivisor f := by
  rw [hasNoFixedPrimeDivisor_iff_forall_prime_int]
  intro p hpp
  by_cases ha : (p : ℤ) ∣ f.eval a
  · by_cases hb : (p : ℤ) ∣ f.eval b
    · have hpg : p ∣ Int.gcd (f.eval a) (f.eval b) :=
        Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd ha hb)
      exact hp p hpp hpg
    · exact ⟨b, hb⟩
  · exact ⟨a, ha⟩

/-- Special case of `hasNoFixedPrimeDivisor_of_gcd_eval`: if `f.eval a` and `f.eval b` are coprime
(`Int.gcd (f.eval a) (f.eval b) = 1`), then `f` has no fixed prime divisor. -/
theorem hasNoFixedPrimeDivisor_of_coprime_eval {f : ℤ[X]} {a b : ℤ}
    (hcop : Int.gcd (f.eval a) (f.eval b) = 1) : HasNoFixedPrimeDivisor f := by
  refine hasNoFixedPrimeDivisor_of_gcd_eval (a := a) (b := b) fun p hpp hdvd ↦ ?_
  rw [hcop] at hdvd
  exact False.elim (hpp.not_dvd_one hdvd)

/-- Prime-GCD certificate for `HasNoFixedPrimeDivisor`: if `Int.gcd (f.eval a) (f.eval b)` divides
a prime `p` (for instance when `Int.gcd (f.eval a) (f.eval b) = p`) and `p` does not divide
`f.eval c`, then `f` has no fixed prime divisor. -/
theorem hasNoFixedPrimeDivisor_of_gcd_eval_dvd_prime {f : ℤ[X]} {a b c : ℤ} {p : ℕ}
    (hp : p.Prime) (hgcd : Int.gcd (f.eval a) (f.eval b) ∣ p)
    (hc : ¬ ((p : ℤ) ∣ f.eval c)) : HasNoFixedPrimeDivisor f := by
  refine hasNoFixedPrimeDivisor_of_gcd_eval (a := a) (b := b) fun q hq hdvd ↦ ?_
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (dvd_trans hdvd hgcd)
  subst hqp
  exact ⟨c, hc⟩

/-! ### 2. Linear Irreducibility and Pairwise Relative Primality over `ℤ` -/

/-- Over `ℤ`, a nonconstant linear polynomial `C a * X + C b` (`a ≠ 0`) is irreducible if and only
if its coefficients are coprime (`Int.gcd a b = 1`). Note
`_root_.Polynomial.irreducible_C_mul_X_add_C` in Mathlib states the general `IsRelPrime a b`
sufficiency over any GCD domain. -/
theorem irreducible_C_mul_X_add_C_iff {a b : ℤ} (ha : a ≠ 0) :
    Irreducible (C a * X + C b) ↔ Int.gcd a b = 1 := by
  constructor
  · intro hirr
    set g : ℕ := Int.gcd a b
    have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
    rcases hga with ⟨a', ha'⟩
    rcases hgb with ⟨b', hb'⟩
    have ha'0 : a' ≠ 0 := by
      intro h0
      apply ha
      rw [ha', h0, mul_zero]
    have hfac : C a * X + C b = C (g : ℤ) * (C a' * X + C b') := by
      simp [ha', hb', mul_add, mul_assoc]
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have hug : IsUnit (g : ℤ) := isUnit_C.mp hu
      rcases Int.isUnit_iff.mp hug with h1 | h1
      · exact_mod_cast h1
      · omega
    · exfalso
      have hdeg0 : (C a' * X + C b').natDegree = 0 :=
        _root_.Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg1 : (C a' * X + C b').natDegree = 1 := by compute_degree!
      omega
  · intro hcop
    exact irreducible_C_mul_X_add_C ha (Int.isCoprime_iff_gcd_eq_one.mpr hcop).isRelPrime

/-- Ergonomic `Int.gcd` sufficiency for irreducibility of `C a * X + C b` in `ℤ[X]`. -/
theorem irreducible_C_mul_X_add_C_of_gcd_eq_one {a b : ℤ} (ha : a ≠ 0)
    (hcop : Int.gcd a b = 1) : Irreducible (C a * X + C b) :=
  (irreducible_C_mul_X_add_C_iff ha).mpr hcop

/-- Exact characterization of linear Bunyakovsky polynomials `C a * X + C b` over `ℤ`:
`IsBunyakovsky (C a * X + C b)` holds if and only if `0 < a` and `Int.gcd a b = 1`. -/
theorem isBunyakovsky_C_mul_X_add_C_iff {a b : ℤ} :
    IsBunyakovsky (C a * X + C b) ↔ 0 < a ∧ Int.gcd a b = 1 := by
  constructor
  · intro hf
    have hdeg_pos : 0 < (C a * X + C b).natDegree := hf.natDegree_pos
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hdeg_pos
    have hlc_eq : (C a * X + C b).leadingCoeff = a := by
      have hdeg1 : (C a * X + C b).natDegree = 1 := by compute_degree!
      rw [_root_.Polynomial.leadingCoeff, hdeg1, coeff_add, coeff_C_mul_X, coeff_C_succ, add_zero]
      rfl
    exact ⟨hlc_eq ▸ hf.leadingCoeff_pos, (irreducible_C_mul_X_add_C_iff ha0).mp hf.irreducible⟩
  · rintro ⟨ha, hcop⟩
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hlc_eq : (C a * X + C b).leadingCoeff = a := by
      have hdeg1 : (C a * X + C b).natDegree = 1 := by compute_degree!
      rw [_root_.Polynomial.leadingCoeff, hdeg1, coeff_add, coeff_C_mul_X, coeff_C_succ, add_zero]
      rfl
    rw [isBunyakovsky_iff]
    refine ⟨by rwa [hlc_eq], irreducible_C_mul_X_add_C_of_gcd_eq_one ha0 hcop, ?_⟩
    refine hasNoFixedPrimeDivisor_of_gcd_eval (a := 0) (b := 1) fun p hp hdvd ↦ ?_
    have he0 : (C a * X + C b).eval 0 = b := by simp
    have he1 : (C a * X + C b).eval 1 = a + b := by simp
    rw [he0, he1] at hdvd
    have hpb : (p : ℤ) ∣ b :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hdvd) (Int.gcd_dvd_left b (a + b))
    have hpab : (p : ℤ) ∣ a + b :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hdvd) (Int.gcd_dvd_right b (a + b))
    have hpa : (p : ℤ) ∣ a := by
      have hsub : (p : ℤ) ∣ (a + b) - b := dvd_sub hpab hpb
      simpa using hsub
    have hpg : p ∣ Int.gcd a b := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hpa hpb)
    rw [hcop] at hpg
    exact False.elim (hp.not_dvd_one hpg)

/-- Every linear polynomial `C a * X + C b` with `0 < a` and `Int.gcd a b = 1` is a Bunyakovsky
polynomial. -/
theorem isBunyakovsky_C_mul_X_add_C {a b : ℤ} (ha : 0 < a) (hcop : Int.gcd a b = 1) :
    IsBunyakovsky (C a * X + C b) :=
  isBunyakovsky_C_mul_X_add_C_iff.mpr ⟨ha, hcop⟩

/-- Every monic linear polynomial `X + C b` (`b : ℤ`) is a Bunyakovsky polynomial. -/
theorem isBunyakovsky_X_add_C (b : ℤ) : IsBunyakovsky (X + C b : ℤ[X]) := by
  have heq : (X + C b : ℤ[X]) = C 1 * X + C b := by simp
  rw [heq]
  exact isBunyakovsky_C_mul_X_add_C zero_lt_one (by simp)

/-- Distinct irreducible polynomials in `ℤ[X]` with strictly positive leading coefficients cannot
be associated (since the units of `ℤ[X]` are `±1`) and are therefore relatively prime. -/
theorem isRelPrime_of_irreducible_of_leadingCoeff_pos_of_ne {f g : ℤ[X]}
    (hf : Irreducible f) (hg : Irreducible g)
    (hflc : 0 < f.leadingCoeff) (hglc : 0 < g.leadingCoeff) (hne : f ≠ g) :
    IsRelPrime f g := by
  intro d hdf hdg
  by_contra hd_nu
  rcases hdf with ⟨uf, rfl⟩
  have huf : IsUnit uf := (hf.isUnit_or_isUnit rfl).resolve_left hd_nu
  rcases hdg with ⟨ug, hg_eq⟩
  have hug : IsUnit ug := (hg.isUnit_or_isUnit hg_eq).resolve_left hd_nu
  rcases huf with ⟨uf', rfl⟩
  rcases hug with ⟨ug', rfl⟩
  have hassoc : Associated (d * (uf' : ℤ[X])) g := by
    refine ⟨uf'⁻¹ * ug', ?_⟩
    rw [hg_eq, mul_assoc]
    simp
  rcases hassoc with ⟨u, hu⟩
  obtain ⟨r, hr_unit, hr_eq⟩ := _root_.Polynomial.isUnit_iff.mp u.isUnit
  rcases Int.isUnit_iff.mp hr_unit with rfl | rfl
  · apply hne
    rw [← hu, ← hr_eq, map_one, mul_one]
  · have hneg : g = -(d * (uf' : ℤ[X])) := by
      rw [← hu, ← hr_eq, map_neg, map_one, mul_neg, mul_one]
    have hlc_neg : g.leadingCoeff = -(d * (uf' : ℤ[X])).leadingCoeff := by
      rw [hneg, _root_.Polynomial.leadingCoeff_neg]
    omega

/-! ### 3. Admissible Schinzel Families (`IsSchinzelFamily`) -/

/-- A finite set `S : Finset ℤ[X]` of integer polynomials is an *admissible Schinzel family* if
every `f ∈ S` has strictly positive leading coefficient and is irreducible over `ℤ`, and the
product polynomial `∏ f ∈ S, f` has no fixed prime divisor. -/
@[expose]
def IsSchinzelFamily (S : Finset ℤ[X]) : Prop :=
  (∀ f ∈ S, 0 < f.leadingCoeff ∧ Irreducible f) ∧ HasNoFixedPrimeDivisor (∏ f ∈ S, f)

/-- Definitional equality for `PaperLib.Polynomial.IsSchinzelFamily`. -/
lemma isSchinzelFamily_def (S : Finset ℤ[X]) :
    IsSchinzelFamily S =
      ((∀ f ∈ S, 0 < f.leadingCoeff ∧ Irreducible f) ∧
        HasNoFixedPrimeDivisor (∏ f ∈ S, f)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Polynomial.IsSchinzelFamily`. -/
@[grind =]
theorem isSchinzelFamily_iff {S : Finset ℤ[X]} :
    IsSchinzelFamily S ↔
      (∀ f ∈ S, 0 < f.leadingCoeff ∧ Irreducible f) ∧
        HasNoFixedPrimeDivisor (∏ f ∈ S, f) :=
  Iff.rfl

/-- The empty family `∅ : Finset ℤ[X]` is an admissible Schinzel family. -/
theorem isSchinzelFamily_empty : IsSchinzelFamily (∅ : Finset ℤ[X]) := by
  rw [isSchinzelFamily_iff]
  exact ⟨by simp, by simpa using hasNoFixedPrimeDivisor_one⟩

/-- A singleton `{f} : Finset ℤ[X]` is an admissible Schinzel family if and only if `f` is a
Bunyakovsky polynomial. -/
theorem isSchinzelFamily_singleton_iff {f : ℤ[X]} :
    IsSchinzelFamily ({f} : Finset ℤ[X]) ↔ IsBunyakovsky f := by
  simp [isSchinzelFamily_iff, isBunyakovsky_iff, and_assoc]

/-- Every member of an admissible Schinzel family has strictly positive leading coefficient. -/
theorem IsSchinzelFamily.leadingCoeff_pos_of_mem {S : Finset ℤ[X]} (hS : IsSchinzelFamily S)
    {f : ℤ[X]} (hf : f ∈ S) : 0 < f.leadingCoeff :=
  (hS.1 f hf).1

/-- Every member of an admissible Schinzel family is irreducible over `ℤ`. -/
theorem IsSchinzelFamily.irreducible_of_mem {S : Finset ℤ[X]} (hS : IsSchinzelFamily S)
    {f : ℤ[X]} (hf : f ∈ S) : Irreducible f :=
  (hS.1 f hf).2

/-- The product of an admissible Schinzel family has no fixed prime divisor. -/
theorem IsSchinzelFamily.hasNoFixedPrimeDivisor_prod {S : Finset ℤ[X]}
    (hS : IsSchinzelFamily S) : HasNoFixedPrimeDivisor (∏ f ∈ S, f) :=
  hS.2

/-- Downward closure of admissible Schinzel families: if `T ⊆ S` and `S` is an admissible Schinzel
family, then `T` is an admissible Schinzel family. -/
theorem IsSchinzelFamily.subset {S T : Finset ℤ[X]} (hS : IsSchinzelFamily S) (hTS : T ⊆ S) :
    IsSchinzelFamily T := by
  rw [isSchinzelFamily_iff]
  refine ⟨fun f hf ↦ hS.1 f (hTS hf), ?_⟩
  exact hS.2.of_dvd (Finset.prod_dvd_prod_of_subset T S id hTS)

/-- Every polynomial `f` belonging to an admissible Schinzel family `S` is a Bunyakovsky
polynomial. -/
theorem IsSchinzelFamily.isBunyakovsky_of_mem {S : Finset ℤ[X]} (hS : IsSchinzelFamily S)
    {f : ℤ[X]} (hf : f ∈ S) : IsBunyakovsky f :=
  isSchinzelFamily_singleton_iff.mp (hS.subset (Finset.singleton_subset_iff.mpr hf))

/-- Every polynomial `f` belonging to an admissible Schinzel family `S` has positive degree
(`0 < f.natDegree`). -/
theorem IsSchinzelFamily.natDegree_pos_of_mem {S : Finset ℤ[X]} (hS : IsSchinzelFamily S)
    {f : ℤ[X]} (hf : f ∈ S) : 0 < f.natDegree :=
  (hS.isBunyakovsky_of_mem hf).natDegree_pos

/-- Distinct polynomials in an admissible Schinzel family are relatively prime in `ℤ[X]`. -/
theorem IsSchinzelFamily.isRelPrime_of_mem_of_ne {S : Finset ℤ[X]} (hS : IsSchinzelFamily S)
    {f g : ℤ[X]} (hf : f ∈ S) (hg : g ∈ S) (hne : f ≠ g) : IsRelPrime f g :=
  isRelPrime_of_irreducible_of_leadingCoeff_pos_of_ne
    (hS.irreducible_of_mem hf) (hS.irreducible_of_mem hg)
    (hS.leadingCoeff_pos_of_mem hf) (hS.leadingCoeff_pos_of_mem hg) hne

/-- Prime-by-prime local criterion over `n ≥ 1` (`ℕ`) for `IsSchinzelFamily`: `S` is an admissible
Schinzel family if and only if each `f ∈ S` has positive leading coefficient and is irreducible,
and for every prime `p` there exists `n ≥ 1` with `p ∤ f(n)` for all `f ∈ S`. -/
theorem isSchinzelFamily_iff_forall_prime {S : Finset ℤ[X]} :
    IsSchinzelFamily S ↔
      (∀ f ∈ S, 0 < f.leadingCoeff ∧ Irreducible f) ∧
        ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ ∀ f ∈ S, ¬ ((p : ℤ) ∣ f.eval (n : ℤ)) := by
  rw [isSchinzelFamily_iff, hasNoFixedPrimeDivisor_iff_forall_prime_nat]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ exists_congr fun n ↦
    and_congr_right fun _ ↦ ?_
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [_root_.Polynomial.eval_prod, prime_dvd_finset_prod_iff S (fun f ↦ f.eval (n : ℤ)) hpZ]
  push Not
  rfl

/-- Prime-by-prime local criterion over `ℤ` for `IsSchinzelFamily`. -/
theorem isSchinzelFamily_iff_forall_prime_int {S : Finset ℤ[X]} :
    IsSchinzelFamily S ↔
      (∀ f ∈ S, 0 < f.leadingCoeff ∧ Irreducible f) ∧
        ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ f ∈ S, ¬ ((p : ℤ) ∣ f.eval n) := by
  rw [isSchinzelFamily_iff, hasNoFixedPrimeDivisor_iff_forall_prime_int]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ exists_congr fun n ↦ ?_
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [_root_.Polynomial.eval_prod, prime_dvd_finset_prod_iff S (fun f ↦ f.eval n) hpZ]
  push Not
  rfl

/-- Residue-field (`ZMod p`) local criterion for `IsSchinzelFamily`: for every prime `p`, there
exists a residue class `r : ZMod p` at which no `f ∈ S` vanishes modulo `p`. -/
theorem isSchinzelFamily_iff_zmod {S : Finset ℤ[X]} :
    IsSchinzelFamily S ↔
      (∀ f ∈ S, 0 < f.leadingCoeff ∧ Irreducible f) ∧
        ∀ p : ℕ, p.Prime →
          ∃ r : ZMod p, ∀ f ∈ S, (f.map (Int.castRingHom (ZMod p))).eval r ≠ 0 := by
  rw [isSchinzelFamily_iff_forall_prime_int]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(n : ZMod p), fun f hf ↦ ?_⟩
    rw [ne_eq, eval_zmod_eq_zero_iff_dvd']
    exact hn f hf
  · rintro ⟨r, hr⟩
    refine ⟨(r.val : ℤ), fun f hf ↦ ?_⟩
    rw [← eval_zmod_eq_zero_iff_dvd']
    have hcast : ((r.val : ℤ) : ZMod p) = r := by simp
    rw [hcast]
    exact hr f hf

/-! ### 4. Simultaneous Prime Values (`HasInfinitelyManySimultaneousPrimes`) -/

/-- A finite family `S : Finset ℤ[X]` *has infinitely many simultaneous prime values* if there are
infinitely many positive integers `n ≥ 1` at which every `f ∈ S` evaluates to a positive prime
integer. -/
@[expose]
def HasInfinitelyManySimultaneousPrimes (S : Finset ℤ[X]) : Prop :=
  {n : ℕ | 1 ≤ n ∧ ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}.Infinite

/-- Definitional equality for `PaperLib.Polynomial.HasInfinitelyManySimultaneousPrimes`. -/
lemma hasInfinitelyManySimultaneousPrimes_def (S : Finset ℤ[X]) :
    HasInfinitelyManySimultaneousPrimes S =
      {n : ℕ | 1 ≤ n ∧ ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}.Infinite :=
  rfl

/-- Unfolding characterization of `PaperLib.Polynomial.HasInfinitelyManySimultaneousPrimes`. -/
@[grind =]
theorem hasInfinitelyManySimultaneousPrimes_iff {S : Finset ℤ[X]} :
    HasInfinitelyManySimultaneousPrimes S ↔
      {n : ℕ | 1 ≤ n ∧ ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}.Infinite :=
  Iff.rfl

/-- Equivalence expressing simultaneous positive prime values via `Nat.Prime (f.eval n).toNat`. -/
theorem hasInfinitelyManySimultaneousPrimes_iff_natPrime {S : Finset ℤ[X]} :
    HasInfinitelyManySimultaneousPrimes S ↔
      {n : ℕ | 1 ≤ n ∧
        ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ (f.eval (n : ℤ)).toNat.Prime}.Infinite := by
  have heq :
      {n : ℕ | 1 ≤ n ∧ ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} =
        {n : ℕ | 1 ≤ n ∧ ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ (f.eval (n : ℤ)).toNat.Prime} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ forall₂_congr fun f _ ↦ ?_
    constructor
    · rintro ⟨hpos, hp⟩
      refine ⟨hpos, ?_⟩
      rwa [Int.prime_iff_natAbs_prime, ← Int.toNat_of_nonneg (by omega : 0 ≤ f.eval (n : ℤ)),
        Int.natAbs_natCast] at hp
    · rintro ⟨hpos, hp⟩
      refine ⟨hpos, ?_⟩
      rw [Int.prime_iff_natAbs_prime, ← Int.toNat_of_nonneg (by omega : 0 ≤ f.eval (n : ℤ)),
        Int.natAbs_natCast]
      exact hp
  rw [hasInfinitelyManySimultaneousPrimes_iff, heq]

/-- Universal quantifier characterization of `HasInfinitelyManySimultaneousPrimes`. -/
theorem hasInfinitelyManySimultaneousPrimes_iff_forall_exists {S : Finset ℤ[X]} :
    HasInfinitelyManySimultaneousPrimes S ↔
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ)) := by
  rw [hasInfinitelyManySimultaneousPrimes_iff, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨n, hn, hgt⟩ := h (max N 1)
    exact ⟨n, le_trans (le_max_left _ _) hgt.le, hn.1, hn.2⟩
  · intro h N
    obtain ⟨n, hge, h1, hS⟩ := h (N + 1)
    exact ⟨n, ⟨h1, hS⟩, by omega⟩

/-- Filter `Frequently` characterization of `HasInfinitelyManySimultaneousPrimes`. -/
theorem hasInfinitelyManySimultaneousPrimes_iff_frequently {S : Finset ℤ[X]} :
    HasInfinitelyManySimultaneousPrimes S ↔
      ∃ᶠ n : ℕ in atTop, ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ)) := by
  rw [hasInfinitelyManySimultaneousPrimes_iff_forall_exists, Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨n, hge, -, hS⟩ := h N
    exact ⟨n, hge, hS⟩
  · intro h N
    obtain ⟨n, hge, hS⟩ := h (max N 1)
    exact ⟨n, le_trans (le_max_left _ _) hge, le_trans (le_max_right _ _) hge, hS⟩

/-- For a singleton `{f}`, `HasInfinitelyManySimultaneousPrimes {f}` coincides with
`HasInfinitelyManyPrimeValues f`. -/
theorem hasInfinitelyManySimultaneousPrimes_singleton_iff {f : ℤ[X]} :
    HasInfinitelyManySimultaneousPrimes ({f} : Finset ℤ[X]) ↔
      HasInfinitelyManyPrimeValues f := by
  simp [hasInfinitelyManySimultaneousPrimes_iff, hasInfinitelyManyPrimeValues_iff]

/-- The empty family `∅ : Finset ℤ[X]` vacuously has infinitely many simultaneous prime values. -/
theorem hasInfinitelyManySimultaneousPrimes_empty :
    HasInfinitelyManySimultaneousPrimes (∅ : Finset ℤ[X]) := by
  rw [hasInfinitelyManySimultaneousPrimes_iff_forall_exists]
  exact fun N ↦ ⟨max N 1, le_max_left _ _, le_max_right _ _, by simp⟩

/-- Downward monotonicity of `HasInfinitelyManySimultaneousPrimes`: if `T ⊆ S` and `S` has
infinitely many simultaneous prime values, then so does `T`. -/
theorem HasInfinitelyManySimultaneousPrimes.subset {S T : Finset ℤ[X]}
    (hS : HasInfinitelyManySimultaneousPrimes S) (hTS : T ⊆ S) :
    HasInfinitelyManySimultaneousPrimes T := by
  rw [hasInfinitelyManySimultaneousPrimes_iff] at hS ⊢
  refine hS.mono ?_
  rintro n ⟨hn1, hn2⟩
  exact ⟨hn1, fun f hf ↦ hn2 f (hTS hf)⟩

/-- Every polynomial `f ∈ S` in a family with infinitely many simultaneous prime values individually
has infinitely many prime values. -/
theorem HasInfinitelyManySimultaneousPrimes.hasInfinitelyManyPrimeValues_of_mem
    {S : Finset ℤ[X]} (hS : HasInfinitelyManySimultaneousPrimes S) {f : ℤ[X]} (hf : f ∈ S) :
    HasInfinitelyManyPrimeValues f :=
  hasInfinitelyManySimultaneousPrimes_singleton_iff.mp
    (hS.subset (Finset.singleton_subset_iff.mpr hf))

/-- Necessity of Schinzel's product fixed-divisor condition: if every `f ∈ S` has positive degree
and a prime `p` divides `(∏ f ∈ S, f).eval n` for all `n ≥ 1`, then `S` attains simultaneous
positive prime values at only finitely many `n ≥ 1`. -/
theorem not_hasInfinitelyManySimultaneousPrimes_of_fixed_prime_divisor {S : Finset ℤ[X]}
    (hdeg : ∀ f ∈ S, 0 < f.natDegree) {p : ℕ} (hp : p.Prime)
    (hdvd : ∀ n : ℕ, 1 ≤ n → (p : ℤ) ∣ (∏ f ∈ S, f).eval (n : ℤ)) :
    ¬ HasInfinitelyManySimultaneousPrimes S := by
  have hfin_each : ∀ f ∈ S, {n : ℕ | f.eval (n : ℤ) = (p : ℤ)}.Finite := fun f hf ↦ by
    have hne : f - C (p : ℤ) ≠ 0 := by
      intro h0
      have hd : (f - C (p : ℤ)).natDegree = f.natDegree := _root_.Polynomial.natDegree_sub_C
      rw [h0, _root_.Polynomial.natDegree_zero] at hd
      have := hdeg f hf
      omega
    have hZ : {z : ℤ | f.eval z = (p : ℤ)}.Finite := by
      refine ((f - C (p : ℤ)).roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, _root_.Polynomial.mem_roots hne,
        _root_.Polynomial.IsRoot.def, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_C,
        sub_eq_zero]
      exact hz
    exact hZ.preimage Nat.cast_injective.injOn
  have hfin_union : (⋃ f ∈ (S : Set ℤ[X]), {n : ℕ | f.eval (n : ℤ) = (p : ℤ)}).Finite :=
    S.finite_toSet.biUnion fun f hf ↦ hfin_each f (Finset.mem_coe.mp hf)
  rw [hasInfinitelyManySimultaneousPrimes_iff]
  intro hinf
  refine hinf (hfin_union.subset fun n hn ↦ ?_)
  rcases hn with ⟨hn1, hpr⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_prod : (p : ℤ) ∣ ∏ f ∈ S, f.eval (n : ℤ) := by
    simpa [_root_.Polynomial.eval_prod] using hdvd n hn1
  obtain ⟨f, hfS, hpf⟩ :=
    (prime_dvd_finset_prod_iff S (fun f ↦ f.eval (n : ℤ)) hpZ).mp hdvd_prod
  obtain ⟨hpos, hfprime⟩ := hpr f hfS
  rcases hpf with ⟨k, hk⟩
  rcases hfprime.irreducible.isUnit_or_isUnit hk with hu | hu
  · have : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.mp hu
    have hp2 := hp.two_le
    omega
  · rcases Int.isUnit_iff.mp hu with rfl | rfl
    · simp only [mul_one] at hk
      exact Set.mem_biUnion hfS hk
    · have : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      omega

/-! ### 5. Canonical Open Conjecture (`PaperLib.Polynomial.SchinzelHypothesisH`) & Corollaries -/

/-- **Schinzel's Hypothesis H (1958)**: for every finite admissible family `S : Finset ℤ[X]` of
irreducible integer polynomials with positive leading coefficients whose product `∏ f ∈ S, f` has
no fixed prime divisor (`IsSchinzelFamily S`), there exist infinitely many positive integers
`n ≥ 1` at which all polynomials `f ∈ S` simultaneously attain positive prime values
(`HasInfinitelyManySimultaneousPrimes S`).

Reference: A. Schinzel and W. Sierpiński, *"Sur certaines hypothèses concernant les nombres
premiers"*, Acta Arithmetica **4** (1958), 185–208.

Stated as a canonical `Prop` under standard Lean axioms following Mathlib's `RiemannHypothesis`
pattern. -/
@[expose]
def SchinzelHypothesisH : Prop :=
  ∀ S : Finset ℤ[X], IsSchinzelFamily S → HasInfinitelyManySimultaneousPrimes S

/-- Definitional equality for `PaperLib.Polynomial.SchinzelHypothesisH`. -/
lemma schinzelHypothesisH_def :
    SchinzelHypothesisH =
      (∀ S : Finset ℤ[X], IsSchinzelFamily S → HasInfinitelyManySimultaneousPrimes S) :=
  rfl

/-- Unfolding characterization of `PaperLib.Polynomial.SchinzelHypothesisH`. -/
@[grind =]
theorem schinzelHypothesisH_iff :
    SchinzelHypothesisH ↔
      ∀ S : Finset ℤ[X], IsSchinzelFamily S → HasInfinitelyManySimultaneousPrimes S :=
  Iff.rfl

/-- Indexed-tuple consequence of `SchinzelHypothesisH`: for any `m : ℕ` and any tuple
`P : Fin m → ℤ[X]` (without requiring `P` injective) of irreducible polynomials with positive
leading coefficients whose product `∏ i, P i` has no fixed prime divisor, there are infinitely many
`n ≥ 1` at which all `P i(n)` are simultaneously positive primes. -/
theorem SchinzelHypothesisH.infinite_simultaneous_primes_tuple (hH : SchinzelHypothesisH)
    {m : ℕ} {P : Fin m → ℤ[X]}
    (hirr : ∀ i : Fin m, 0 < (P i).leadingCoeff ∧ Irreducible (P i))
    (hprod : HasNoFixedPrimeDivisor (∏ i : Fin m, P i)) :
    {n : ℕ | 1 ≤ n ∧
      ∀ i : Fin m, 0 < (P i).eval (n : ℤ) ∧ Prime ((P i).eval (n : ℤ))}.Infinite := by
  set S : Finset ℤ[X] := Finset.univ.image P
  have hS : IsSchinzelFamily S := by
    rw [isSchinzelFamily_iff]
    refine ⟨?_, (hasNoFixedPrimeDivisor_prod_univ_iff_image P).mp hprod⟩
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact hirr i
  have hinf := hasInfinitelyManySimultaneousPrimes_iff.mp (hH S hS)
  have heq :
      {n : ℕ | 1 ≤ n ∧ ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} =
        {n : ℕ | 1 ≤ n ∧
          ∀ i : Fin m, 0 < (P i).eval (n : ℤ) ∧ Prime ((P i).eval (n : ℤ))} := by
    ext n
    simp [S]
  rwa [heq] at hinf

/-- Unbounded-witness form of `SchinzelHypothesisH.infinite_simultaneous_primes_tuple`: above every
threshold `N : ℕ`, there exists `n ≥ N` (`n ≥ 1`) at which every `P i(n)` is a positive prime. -/
theorem SchinzelHypothesisH.exists_simultaneous_primes_tuple_gt (hH : SchinzelHypothesisH)
    {m : ℕ} {P : Fin m → ℤ[X]}
    (hirr : ∀ i : Fin m, 0 < (P i).leadingCoeff ∧ Irreducible (P i))
    (hprod : HasNoFixedPrimeDivisor (∏ i : Fin m, P i)) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∀ i : Fin m, 0 < (P i).eval (n : ℤ) ∧ Prime ((P i).eval (n : ℤ)) := by
  have hinf := Set.infinite_iff_exists_gt.mp
    (hH.infinite_simultaneous_primes_tuple hirr hprod) (max N 1)
  obtain ⟨n, hn, hgt⟩ := hinf
  exact ⟨n, le_trans (le_max_left _ _) hgt.le, hn.1, hn.2⟩

/-- Unconditional equivalence between `SchinzelHypothesisH` (over `Finset ℤ[X]`) and the indexed
`Fin m → ℤ[X]` tuple formulation (with no injectivity assumption on `P`). -/
theorem schinzelHypothesisH_iff_tuple :
    SchinzelHypothesisH ↔
      ∀ (m : ℕ) (P : Fin m → ℤ[X]),
        (∀ i : Fin m, 0 < (P i).leadingCoeff ∧ Irreducible (P i)) →
        HasNoFixedPrimeDivisor (∏ i : Fin m, P i) →
        {n : ℕ | 1 ≤ n ∧
          ∀ i : Fin m, 0 < (P i).eval (n : ℤ) ∧ Prime ((P i).eval (n : ℤ))}.Infinite := by
  constructor
  · intro hH m P hirr hprod
    exact hH.infinite_simultaneous_primes_tuple hirr hprod
  · intro htuple S hS
    set L : List ℤ[X] := S.toList
    set P : Fin L.length → ℤ[X] := L.get
    have himg : Finset.univ.image P = S := by
      ext f
      simp only [Finset.mem_image, Finset.mem_univ, true_and, P]
      rw [← List.mem_iff_get, Finset.mem_toList]
    have hirr : ∀ i : Fin L.length, 0 < (P i).leadingCoeff ∧ Irreducible (P i) := fun i ↦ by
      have hiS : P i ∈ S := by
        rw [← himg]
        exact Finset.mem_image_of_mem P (Finset.mem_univ i)
      exact hS.1 (P i) hiS
    have hprod : HasNoFixedPrimeDivisor (∏ i : Fin L.length, P i) := by
      rw [hasNoFixedPrimeDivisor_prod_univ_iff_image, himg]
      exact hS.2
    have hinf := htuple L.length P hirr hprod
    rw [hasInfinitelyManySimultaneousPrimes_iff]
    have heq :
        {n : ℕ | 1 ≤ n ∧
            ∀ i : Fin L.length, 0 < (P i).eval (n : ℤ) ∧ Prime ((P i).eval (n : ℤ))} =
          {n : ℕ | 1 ≤ n ∧ ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} := by
      rw [← himg]
      ext n
      simp
    rwa [← heq]

/-- Conditional consequence: Schinzel's Hypothesis H implies Bunyakovsky's conjecture (the
singleton case `S = {f}`). -/
theorem SchinzelHypothesisH.bunyakovskyConjecture (hH : SchinzelHypothesisH) :
    BunyakovskyConjecture := by
  rw [bunyakovskyConjecture_iff]
  intro f hf
  exact hasInfinitelyManySimultaneousPrimes_singleton_iff.mp
    (hH {f} (isSchinzelFamily_singleton_iff.mpr hf))

/-- The twin-prime polynomial pair `{X, X + C 2}` is an admissible Schinzel family. -/
theorem isSchinzelFamily_twin_primes :
    IsSchinzelFamily ({X, X + C 2} : Finset ℤ[X]) := by
  have hne : (X : ℤ[X]) ≠ X + C 2 := by
    intro h
    have h0 := congrArg (_root_.Polynomial.eval 0) h
    simp at h0
  rw [isSchinzelFamily_iff]
  refine ⟨?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf2
    · exact ⟨isBunyakovsky_X.leadingCoeff_pos, isBunyakovsky_X.irreducible⟩
    · rw [Finset.mem_singleton.mp hf2]
      exact ⟨(isBunyakovsky_X_add_C 2).leadingCoeff_pos, (isBunyakovsky_X_add_C 2).irreducible⟩
  · rw [Finset.prod_pair hne]
    exact hasNoFixedPrimeDivisor_of_coprime_eval (a := 1) (b := 2) (by norm_num; decide)

/-- Conditional consequence (Twin Prime Conjecture): Schinzel's Hypothesis H implies there are
infinitely many primes `p` such that `p + 2` is also prime. -/
theorem SchinzelHypothesisH.twin_primes (hH : SchinzelHypothesisH) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  have hinf := hasInfinitelyManySimultaneousPrimes_iff_natPrime.mp
    (hH {X, X + C 2} isSchinzelFamily_twin_primes)
  refine hinf.mono fun p hp ↦ ?_
  have hp1 := (hp.2 X (by simp)).2
  have hp2 := (hp.2 (X + C 2) (by simp)).2
  have hev1 : (X : ℤ[X]).eval (p : ℤ) = (p : ℤ) := by simp
  have hev2 : (X + C 2 : ℤ[X]).eval (p : ℤ) = ((p + 2 : ℕ) : ℤ) := by simp
  rw [hev1, Int.toNat_natCast] at hp1
  rw [hev2, Int.toNat_natCast] at hp2
  exact ⟨hp1, hp2⟩

/-- The Sophie Germain polynomial pair `{X, C 2 * X + 1}` is an admissible Schinzel family. -/
theorem isSchinzelFamily_sophie_germain :
    IsSchinzelFamily ({X, C 2 * X + 1} : Finset ℤ[X]) := by
  have hne : (X : ℤ[X]) ≠ C 2 * X + 1 := by
    intro h
    have h0 := congrArg (_root_.Polynomial.eval 0) h
    simp at h0
  have hb2 : IsBunyakovsky (C 2 * X + 1 : ℤ[X]) := by
    simpa using isBunyakovsky_C_mul_X_add_C (a := 2) (b := 1) (by omega) (by decide)
  rw [isSchinzelFamily_iff]
  refine ⟨?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf2
    · exact ⟨isBunyakovsky_X.leadingCoeff_pos, isBunyakovsky_X.irreducible⟩
    · rw [Finset.mem_singleton.mp hf2]
      exact ⟨hb2.leadingCoeff_pos, hb2.irreducible⟩
  · rw [Finset.prod_pair hne]
    exact hasNoFixedPrimeDivisor_of_coprime_eval (a := 1) (b := 2) (by norm_num; decide)

/-- Conditional consequence (Sophie Germain Primes Conjecture): Schinzel's Hypothesis H implies
there are infinitely many primes `p` such that `2 * p + 1` is also prime. -/
theorem SchinzelHypothesisH.sophie_germain_primes (hH : SchinzelHypothesisH) :
    {p : ℕ | p.Prime ∧ (2 * p + 1).Prime}.Infinite := by
  have hinf := hasInfinitelyManySimultaneousPrimes_iff_natPrime.mp
    (hH {X, C 2 * X + 1} isSchinzelFamily_sophie_germain)
  refine hinf.mono fun p hp ↦ ?_
  have hp1 := (hp.2 X (by simp)).2
  have hp2 := (hp.2 (C 2 * X + 1) (by simp)).2
  have hev1 : (X : ℤ[X]).eval (p : ℤ) = (p : ℤ) := by simp
  have hev2 : (C 2 * X + 1 : ℤ[X]).eval (p : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by simp
  rw [hev1, Int.toNat_natCast] at hp1
  rw [hev2, Int.toNat_natCast] at hp2
  exact ⟨hp1, hp2⟩

/-! ### 6. Unconditional Theorems & Sharpness Witnesses -/

/-- **Unconditional Linear Singleton Case of Schinzel's Hypothesis H (Dirichlet's Theorem)**:
every singleton admissible Schinzel family `{f}` of degree `1` has infinitely many simultaneous
prime values. -/
theorem IsSchinzelFamily.hasInfinitelyManySimultaneousPrimes_singleton_of_natDegree_eq_one
    {f : ℤ[X]} (hS : IsSchinzelFamily ({f} : Finset ℤ[X])) (hdeg : f.natDegree = 1) :
    HasInfinitelyManySimultaneousPrimes ({f} : Finset ℤ[X]) := by
  rw [hasInfinitelyManySimultaneousPrimes_singleton_iff]
  exact (isSchinzelFamily_singleton_iff.mp hS).hasInfinitelyManyPrimeValues_of_natDegree_eq_one
    hdeg

/-- Positive Bunyakovsky witness for `X + 1 : ℤ[X]`. -/
theorem isBunyakovsky_X_add_one : IsBunyakovsky (X + 1 : ℤ[X]) := by
  simpa using isBunyakovsky_X_add_C 1

/-- Parity obstruction on the product `X * (X + 1)`: `2` divides `n * (n + 1)` for every `n : ℤ`. -/
theorem two_dvd_eval_X_mul_X_add_one (n : ℤ) :
    (2 : ℤ) ∣ (X * (X + 1) : ℤ[X]).eval n := by
  simp only [eval_mul, eval_X, eval_add, eval_one]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

/-- Sharpness witness: although `X` and `X + 1` are individually Bunyakovsky polynomials, the pair
`{X, X + 1}` fails `IsSchinzelFamily` because `2` is a fixed prime divisor of `X * (X + 1)`. -/
theorem not_isSchinzelFamily_X_pair_X_add_one :
    ¬ IsSchinzelFamily ({X, X + 1} : Finset ℤ[X]) := by
  have hne : (X : ℤ[X]) ≠ X + 1 := by
    intro h
    have h0 := congrArg (_root_.Polynomial.eval 0) h
    simp at h0
  intro hS
  have hprod : HasNoFixedPrimeDivisor (X * (X + 1) : ℤ[X]) := by
    simpa [Finset.prod_pair hne] using hS.hasNoFixedPrimeDivisor_prod
  have h2 : (2 : ℕ) = 1 :=
    (hasNoFixedPrimeDivisor_iff.mp hprod) 2 fun n _ ↦ two_dvd_eval_X_mul_X_add_one (n : ℤ)
  omega

/-- Exact simultaneous-prime locus of `{X, X + 1}`: `n = 2` is the unique positive integer at which
both `X` and `X + 1` take positive prime values (`2` and `3`). -/
theorem setOf_simultaneous_primes_X_pair_X_add_one :
    {n : ℕ | 1 ≤ n ∧
      ∀ f ∈ ({X, X + 1} : Finset ℤ[X]), 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} = {2} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, eval_X, eval_add, eval_one]
  constructor
  · rintro ⟨_, ⟨_, hp_n⟩, ⟨_, hp_n1⟩⟩
    have hnp : n.Prime := Nat.prime_iff_prime_int.mpr hp_n
    have hn1p : (n + 1).Prime := by
      have : Prime ((n + 1 : ℕ) : ℤ) := by simpa using hp_n1
      exact Nat.prime_iff_prime_int.mpr this
    have hdvdZ : (2 : ℤ) ∣ ((n * (n + 1) : ℕ) : ℤ) := by
      simpa using two_dvd_eval_X_mul_X_add_one (n : ℤ)
    have hdvdN : 2 ∣ n * (n + 1) := Int.natCast_dvd_natCast.mp hdvdZ
    rcases Nat.prime_two.dvd_mul.mp hdvdN with h2n | h2n1
    · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hnp).mp h2n).symm
    · have h2eq : 2 = n + 1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn1p).mp h2n1
      exact False.elim (hnp.ne_one (by omega))
  · rintro rfl
    refine ⟨by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · simpa using Nat.prime_iff_prime_int.mp Nat.prime_two
    · have hp3 : Prime (3 : ℤ) := by simpa using Nat.prime_iff_prime_int.mp Nat.prime_three
      simpa using hp3

/-- Sharpness witness: `{X, X + 1}` fails `HasInfinitelyManySimultaneousPrimes` even though both
members are Bunyakovsky polynomials. -/
theorem not_hasInfinitelyManySimultaneousPrimes_X_pair_X_add_one :
    ¬ HasInfinitelyManySimultaneousPrimes ({X, X + 1} : Finset ℤ[X]) := by
  rw [hasInfinitelyManySimultaneousPrimes_iff, setOf_simultaneous_primes_X_pair_X_add_one]
  exact Set.not_infinite.mpr (Set.finite_singleton 2)

/-- Concrete prime-GCD certificate witness: for `P(X) = X ^ 2 + 2 * X + 2`, `gcd(P(1), P(2)) =
gcd(5, 10) = 5` is a prime rather than `1`, and `5 ∤ P(3) = 17` certifies
`HasNoFixedPrimeDivisor P` via `hasNoFixedPrimeDivisor_of_gcd_eval_dvd_prime`. -/
theorem hasNoFixedPrimeDivisor_sq_add_two_X_add_two :
    HasNoFixedPrimeDivisor (X ^ 2 + C 2 * X + C 2 : ℤ[X]) :=
  hasNoFixedPrimeDivisor_of_gcd_eval_dvd_prime (a := 1) (b := 2) (c := 3) (p := 5)
    (by norm_num) (by norm_num; decide) (by norm_num)

end PaperLib.Polynomial
