module

public import PaperLib.NumberTheory.QuadraticForm.GaussComposition
public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Defs
public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant

import Mathlib.Data.Nat.Factorization.Basic

/-!
# General Ambiguous Reduced Form Count and Müller's Conductor Recurrence

This module proves under standard Lean axioms the exact count of primitive ambiguous reduced binary
quadratic forms (and `2`-torsion of the Picard group `Pic O`) for every negative quadratic
discriminant `-q` (including non-fundamental discriminants), together with the algebraic conductor
descent recurrence connecting `TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor` to
`ModularForm.mullerFactor` and `ModularForm.mullerBinaryConst`.

## Main declarations

* `TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor`: dyadic genus factor (`1`, `2`, or `4`)
  governing `2`-torsion for arbitrary negative quadratic discriminants `-q`.
* `TauCeti.BinaryQuadraticForm.two_mul_card_ambiguousReducedForms`:
  `2 * #(ambiguousReducedForms q) = twoTorsionTwoFactor q * 2 ^ #(q.primeFactors.erase 2)` for
  every nonzero `q` with `(-q) % 4 = 0 ∨ (-q) % 4 = 1`.
* `TauCeti.BinaryQuadraticForm.two_mul_card_pic_twoTorsion`: corresponding `2`-torsion cardinality
  of `Pic (QuadraticOrder.numberFieldOrder (-q) _)`.
* `ModularForm.mullerCoprimeLocalFactor`, `ModularForm.mullerPartialFactor`,
  `ModularForm.mullerPartialConst`: partial coprime-sieved Müller local factors and constants.
* `ModularForm.mullerPartialConst_one`: `mullerPartialConst q 1 = mullerBinaryConst q`.
* `ModularForm.mullerPartialConst_coprime_conductor`: identification of `mullerPartialConst q M`
  when `M.primeFactors = (-q).conductorPart.primeFactors` with the ambiguous-form Euler product.
* `ModularForm.mullerPartialConst_recurrence`: algebraic conductor-descent recurrence
  `mullerPartialConst q M = mullerPartialConst q (p * M) + (1 / p ^ 2) * ...`.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

public section

open Finset

namespace TauCeti.BinaryQuadraticForm

/-! ### 1. Dyadic Genus Factor and Unitary Divisor Counting -/

/-- The dyadic `2`-torsion factor (`1`, `2`, or `4`) in the genus formula
`2 * #(ambiguousReducedForms q) = twoTorsionTwoFactor q * 2 ^ #(q.primeFactors.erase 2)` for an
arbitrary negative quadratic discriminant `-q`. -/
def twoTorsionTwoFactor (q : ℕ) : ℕ :=
  if q % 2 = 1 then 1
  else if q.factorization 2 = 2 then
    if (q / 4) % 4 = 3 then 1 else 2
  else if q.factorization 2 ≤ 4 then 2
  else 4

/-- Defining formula for `TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor`. -/
theorem twoTorsionTwoFactor_def (q : ℕ) :
    twoTorsionTwoFactor q =
      if q % 2 = 1 then 1
      else if q.factorization 2 = 2 then
        if (q / 4) % 4 = 3 then 1 else 2
      else if q.factorization 2 ≤ 4 then 2
      else 4 := by rfl

/-- For odd `q`, `twoTorsionTwoFactor q = 1`. -/
@[simp]
theorem twoTorsionTwoFactor_of_odd {q : ℕ} (hq : q % 2 = 1) :
    twoTorsionTwoFactor q = 1 := by simp [twoTorsionTwoFactor_def, hq]

/-- When `q.factorization 2 = 2`, `twoTorsionTwoFactor q` is `1` if `(q / 4) % 4 = 3` and `2`
otherwise. -/
@[simp]
theorem twoTorsionTwoFactor_of_factorization_two_eq_two {q : ℕ} (h2 : q.factorization 2 = 2) :
    twoTorsionTwoFactor q = if (q / 4) % 4 = 3 then 1 else 2 := by
  have hdvd : 2 ∣ q := (Nat.prime_two.dvd_iff_one_le_factorization
    (by rintro rfl; simp at h2)).mpr (by omega)
  simp [twoTorsionTwoFactor_def, show q % 2 ≠ 1 by omega, h2]

/-- When `3 ≤ q.factorization 2 ≤ 4`, `twoTorsionTwoFactor q = 2`. -/
@[simp]
theorem twoTorsionTwoFactor_of_factorization_two_ge_three_le_four {q : ℕ}
    (hlo : 3 ≤ q.factorization 2) (hhi : q.factorization 2 ≤ 4) :
    twoTorsionTwoFactor q = 2 := by
  have hdvd : 2 ∣ q := (Nat.prime_two.dvd_iff_one_le_factorization
    (by rintro rfl; simp at hlo)).mpr (by omega)
  simp [twoTorsionTwoFactor_def, show q % 2 ≠ 1 by omega, show q.factorization 2 ≠ 2 by omega, hhi]

/-- When `5 ≤ q.factorization 2`, `twoTorsionTwoFactor q = 4`. -/
@[simp]
theorem twoTorsionTwoFactor_of_five_le_factorization_two {q : ℕ}
    (h5 : 5 ≤ q.factorization 2) : twoTorsionTwoFactor q = 4 := by
  have hdvd : 2 ∣ q := (Nat.prime_two.dvd_iff_one_le_factorization
    (by rintro rfl; simp at h5)).mpr (by omega)
  simp [twoTorsionTwoFactor_def, show q % 2 ≠ 1 by omega, show q.factorization 2 ≠ 2 by omega,
    show ¬ q.factorization 2 ≤ 4 by omega]

private def unitaryDivisors (N : ℕ) : Finset ℕ :=
  N.divisors.filter fun d ↦ d.Coprime (N / d)

private lemma mem_unitaryDivisors {N d : ℕ} :
    d ∈ unitaryDivisors N ↔ d ∣ N ∧ N ≠ 0 ∧ d.Coprime (N / d) := by
  simp only [unitaryDivisors, mem_filter, Nat.mem_divisors, and_assoc]

private lemma prime_dvd_finset_prod_iff {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    {r : ℕ} (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨a, mem_insert_self _ _, h1⟩)
      (fun ⟨i, hi, h2⟩ ↦ ⟨i, mem_insert_of_mem hi, h2⟩),
      fun ⟨i, hi, h2⟩ ↦ (mem_insert.mp hi).elim (fun heq ↦ Or.inl (heq ▸ h2))
        (fun his ↦ Or.inr ⟨i, his, h2⟩)⟩

private lemma prod_primeFactors_pow_eq_self {N : ℕ} (hN : N ≠ 0) :
    ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN

private lemma prime_dvd_prod_primeFactors_pow {N r : ℕ} (hN : N ≠ 0) {S : Finset ℕ}
    (hS : S ⊆ N.primeFactors) (hr : r.Prime) :
    r ∣ (∏ p ∈ S, p ^ N.factorization p) ↔ r ∈ S := by
  rw [prime_dvd_finset_prod_iff hr]
  refine ⟨fun ⟨p, hpS, hrp⟩ ↦ ?_, fun hrS ↦ ⟨r, hrS, ?_⟩⟩
  · have hpp := Nat.prime_of_mem_primeFactors (hS hpS)
    exact ((Nat.prime_dvd_prime_iff_eq hr hpp).mp (hr.dvd_of_dvd_pow hrp)) ▸ hpS
  · have hpos := hr.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors (hS hrS))
    exact dvd_pow_self r (by omega)

private lemma card_unitaryDivisors {N : ℕ} (hN : N ≠ 0) :
    #(unitaryDivisors N) = 2 ^ #N.primeFactors := by
  rw [← Finset.card_powerset]; symm
  refine Finset.card_bij' (fun S _ ↦ ∏ p ∈ S, p ^ N.factorization p) (fun d _ ↦ d.primeFactors)
    ?_ ?_ ?_ ?_
  · intro S hS
    have hS' := Finset.mem_powerset.mp hS
    set d := ∏ p ∈ S, p ^ N.factorization p
    set d' := ∏ p ∈ N.primeFactors \ S, p ^ N.factorization p
    have hprod : d * d' = N := by
      have h1 := Finset.prod_sdiff hS' (f := fun p ↦ p ^ N.factorization p)
      rw [mul_comm] at h1; exact h1.trans (prod_primeFactors_pow_eq_self hN)
    have hd0 : d ≠ 0 := by intro h; rw [h, zero_mul] at hprod; exact hN hprod.symm
    have hdiv : N / d = d' := by
      rw [← hprod, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
    refine mem_unitaryDivisors.mpr ⟨⟨d', hprod.symm⟩, hN, ?_⟩
    rw [hdiv]
    refine Nat.coprime_of_dvd' fun p hp hpd hpd' ↦ ?_
    exact absurd ((prime_dvd_prod_primeFactors_pow hN hS' hp).mp hpd)
      (Finset.mem_sdiff.mp ((prime_dvd_prod_primeFactors_pow hN sdiff_subset hp).mp hpd')).2
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_unitaryDivisors.mp hd).1 hN)
  · intro S hS
    have hS' := Finset.mem_powerset.mp hS
    have hd0 : ∏ p ∈ S, p ^ N.factorization p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS' hp)).ne_zero
    ext r; rw [Nat.mem_primeFactors]
    exact ⟨fun ⟨hr, hd, _⟩ ↦ (prime_dvd_prod_primeFactors_pow hN hS' hr).mp hd, fun hrS ↦
      let hr := Nat.prime_of_mem_primeFactors (hS' hrS)
      ⟨hr, (prime_dvd_prod_primeFactors_pow hN hS' hr).mpr hrS, hd0⟩⟩
  · intro d hd
    obtain ⟨hdvd, -, hcop⟩ := mem_unitaryDivisors.mp hd
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hN hdvd
    have hq0 : N / d ≠ 0 := by
      intro h0; have := Nat.mul_div_cancel' hdvd; rw [h0, mul_zero] at this; exact hN this.symm
    conv_rhs => rw [← prod_primeFactors_pow_eq_self hd0]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnotq : ¬ p ∣ N / d := fun hpq ↦ (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpq)
    rw [← Nat.mul_div_cancel' hdvd, Nat.factorization_mul hd0 hq0, add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnotq, add_zero]

private lemma two_mul_card_unitaryDivisors_lt {N : ℕ} (hN : 2 ≤ N) :
    2 * #{d ∈ unitaryDivisors N | d < N / d} = 2 ^ #N.primeFactors := by
  have hN0 : N ≠ 0 := by omega
  have hpart : unitaryDivisors N =
      {d ∈ unitaryDivisors N | d < N / d} ∪ {d ∈ unitaryDivisors N | N / d < d} := by
    ext d; simp only [mem_union, mem_filter]
    refine ⟨fun hd ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    obtain ⟨hdvd, -, hcop⟩ := mem_unitaryDivisors.mp hd
    rcases lt_trichotomy d (N / d) with hlt | heq | hgt
    · exact Or.inl ⟨hd, hlt⟩
    · exfalso
      have hcop' : d.Coprime d := by rwa [← heq] at hcop
      have hd1 : d = 1 := by rw [← Nat.gcd_self d]; exact hcop'.gcd_eq_one
      have := Nat.mul_div_cancel' hdvd; rw [← heq, hd1, mul_one] at this; omega
    · exact Or.inr ⟨hd, hgt⟩
  have hdisj : Disjoint {d ∈ unitaryDivisors N | d < N / d}
      {d ∈ unitaryDivisors N | N / d < d} :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ (lt_asymm h1 h2).elim
  have hbij : #{d ∈ unitaryDivisors N | d < N / d} = #{d ∈ unitaryDivisors N | N / d < d} :=
    Finset.card_bij' (fun d _ ↦ N / d) (fun d _ ↦ N / d)
      (fun d hd ↦ by
        obtain ⟨hdu, hlt⟩ := mem_filter.mp hd; obtain ⟨hdvd, -, hcop⟩ := mem_unitaryDivisors.mp hdu
        have hdd := Nat.div_div_self hdvd hN0
        exact mem_filter.mpr ⟨mem_unitaryDivisors.mpr
          ⟨Nat.div_dvd_of_dvd hdvd, hN0, hdd.symm ▸ hcop.symm⟩, hdd.symm ▸ hlt⟩)
      (fun d hd ↦ by
        obtain ⟨hdu, hgt⟩ := mem_filter.mp hd; obtain ⟨hdvd, -, hcop⟩ := mem_unitaryDivisors.mp hdu
        have hdd := Nat.div_div_self hdvd hN0
        exact mem_filter.mpr ⟨mem_unitaryDivisors.mpr
          ⟨Nat.div_dvd_of_dvd hdvd, hN0, hdd.symm ▸ hcop.symm⟩, hdd.symm ▸ hgt⟩)
      (fun d hd ↦ Nat.div_div_self (mem_unitaryDivisors.mp (mem_filter.mp hd).1).1 hN0)
      (fun d hd ↦ Nat.div_div_self (mem_unitaryDivisors.mp (mem_filter.mp hd).1).1 hN0)
  have hcard := congrArg Finset.card hpart
  rw [card_union_of_disjoint hdisj, ← hbij, card_unitaryDivisors hN0] at hcard; omega

/-! ### 2. General Ambiguous Reduced Form Count -/

private lemma div_natAbs_eq_of_mul_eq {n : ℕ} {d q : ℤ} (hd : 0 < d) (hmul : d * q = n) :
    d.natAbs ∣ n ∧ ((n / d.natAbs : ℕ) : ℤ) = q := by
  have hd_nat : (d.natAbs : ℤ) = d := by rw [Int.natCast_natAbs, abs_of_pos hd]
  have hdvd : d.natAbs ∣ n := by rw [← Int.natCast_dvd_natCast, hd_nat]; exact ⟨q, hmul.symm⟩
  have hmul' : (d.natAbs : ℤ) * (n / d.natAbs : ℕ) = n := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  exact ⟨hdvd, mul_left_cancel₀ hd.ne' ((hd_nat ▸ hmul').trans hmul.symm)⟩

private lemma not_dvd_abc_of_isPrimitive {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive)
    {p : ℕ} (hp : p.Prime) : ¬ ((p : ℤ) ∣ f.a ∧ (p : ℤ) ∣ f.b ∧ (p : ℤ) ∣ f.c) := fun h ↦
  hp.not_dvd_one ((isPrimitive_iff f).mp hf ▸ (dvd_content_iff f p).mpr h)

private lemma a_odd_of_eq_c_and_even_b {f : BinaryQuadraticForm ℤ} (hprim : f.IsPrimitive)
    (hac : f.a = f.c) (h2b : (2 : ℤ) ∣ f.b) : f.a % 2 = 1 := by
  by_contra hae
  have h2a : (2 : ℤ) ∣ f.a := Int.dvd_of_emod_eq_zero (by omega)
  exact not_dvd_abc_of_isPrimitive hprim Nat.prime_two ⟨h2a, h2b, hac ▸ h2a⟩

private lemma c_odd_of_b_eq_a_and_even_b {f : BinaryQuadraticForm ℤ} (hprim : f.IsPrimitive)
    (hba : f.b = f.a) (h2b : (2 : ℤ) ∣ f.b) : f.c % 2 = 1 := by
  by_contra hce
  have h2c : (2 : ℤ) ∣ f.c := Int.dvd_of_emod_eq_zero (by omega)
  exact not_dvd_abc_of_isPrimitive hprim Nat.prime_two ⟨hba ▸ h2b, h2b, h2c⟩

private lemma coprime_of_mul_eq_odd {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive)
    {x y : ℤ} (hx : 0 < x) {n : ℕ} (hnodd : n % 2 = 1) (hmul : x * y = n)
    (hdiv : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ x → (p : ℤ) ∣ y →
      (p : ℤ) ∣ f.a ∧ (p : ℤ) ∣ f.b ∧ (p : ℤ) ∣ f.c) :
    x.natAbs.Coprime (n / x.natAbs) := by
  obtain ⟨-, hq⟩ := div_natAbs_eq_of_mul_eq hx hmul
  have hx_nat : (x.natAbs : ℤ) = x := by rw [Int.natCast_natAbs, abs_of_pos hx]
  refine Nat.coprime_of_dvd' fun p hp hpx hpq ↦ ?_
  have hpxZ : (p : ℤ) ∣ x := hx_nat ▸ Int.natCast_dvd_natCast.mpr hpx
  have hpyZ : (p : ℤ) ∣ y := hq ▸ Int.natCast_dvd_natCast.mpr hpq
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ n := Int.natCast_dvd_natCast.mp (hmul ▸ dvd_mul_of_dvd_left hpxZ y)
    omega
  exact absurd (hdiv p hp hp2 hpxZ hpyZ) (not_dvd_abc_of_isPrimitive hf hp)

private lemma exists_half_b_of_mem_ambiguous_four_mul {k : ℕ} (hk0 : k ≠ 0)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ TauCeti.ambiguousReducedForms (4 * k)) :
    ∃ β : ℤ, f.b = 2 * β ∧ f.a * f.c - β ^ 2 = k ∧ 0 < f.a ∧ IsReducedForm f ∧
      f.IsPrimitive ∧ TauCeti.IsAmbiguousBoundary f := by
  obtain ⟨hmem, hamb⟩ := TauCeti.mem_ambiguousReducedForms_iff.mp hf
  obtain ⟨hd, hred, hprim⟩ := (TauCeti.mem_primitiveReducedForms (by omega)).mp hmem
  have ha_pos := a_pos_of_mem_reducedForms
    (TauCeti.primitiveReducedForms_subset_reducedForms _ hmem)
  have hd' : f.b ^ 2 - 4 * f.a * f.c = -(4 * (k : ℤ)) := by simpa [discrim_def, discrim] using hd
  obtain ⟨β, hβ⟩ : 2 ∣ f.b :=
    Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * f.a * f.c - 2 * k, by linarith⟩
  exact ⟨β, hβ, mul_left_cancel₀ (four_ne_zero (α := ℤ))
    (by linear_combination -hd' + (f.b + 2 * β) * hβ), ha_pos, hred, hprim, hamb⟩

private lemma amb_mod3_mem_and_inv {n : ℕ} (hn3 : n % 4 = 3)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ TauCeti.ambiguousReducedForms n) :
    let d := if f.b = f.a then f.a.natAbs else (2 * f.a - f.b).natAbs
    (d ∈ unitaryDivisors n ∧ d < n / d) ∧
      (let q : ℤ := (n / d : ℕ)
       (if 3 * (d : ℤ) ≤ q then (⟨d, d, (d + q) / 4⟩ : BinaryQuadraticForm ℤ)
        else ⟨(d + q) / 4, (q - d) / 2, (d + q) / 4⟩) = f) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hmem, hamb⟩ := TauCeti.mem_ambiguousReducedForms_iff.mp hf
  obtain ⟨hd, hred, hprim⟩ := (TauCeti.mem_primitiveReducedForms hn0).mp hmem
  have ha_pos := a_pos_of_mem_reducedForms
    (TauCeti.primitiveReducedForms_subset_reducedForms n hmem)
  obtain ⟨hba, hac, hsign⟩ := isReducedForm_iff.mp hred
  have hd' : f.b ^ 2 - 4 * f.a * f.c = -(n : ℤ) := by simpa [discrim_def, discrim] using hd
  have hb0 : f.b ≠ 0 := fun h ↦ by
    have : (4 : ℤ) ∣ (n : ℤ) := ⟨f.a * f.c, by rw [h] at hd'; linarith⟩; omega
  dsimp only
  by_cases hba_eq : f.b = f.a
  · rw [ite_eq_left hba_eq]
    have hmul : f.a * (4 * f.c - f.a) = n := by linear_combination -hd' + (f.b + f.a) * hba_eq
    obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq ha_pos hmul
    have hcop := coprime_of_mul_eq_odd hprim ha_pos (by omega) hmul fun p hp hp2 hpa hp4 ↦ by
      have hcop4 : IsCoprime (p : ℤ) 4 := by
        rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num]
        exact (Nat.isCoprime_iff_coprime.mpr
          ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)).pow_right
      have hpc : (p : ℤ) ∣ f.c := hcop4.dvd_of_dvd_mul_left
        (by simpa [sub_add_cancel] using dvd_add hp4 hpa)
      exact ⟨hpa, hba_eq.symm ▸ hpa, hpc⟩
    refine ⟨⟨mem_unitaryDivisors.mpr ⟨hdvd, hn0, hcop⟩, ?_⟩, ?_⟩
    · exact_mod_cast (by rw [Int.natCast_natAbs, abs_of_pos ha_pos, hq]; omega :
        (f.a.natAbs : ℤ) < (n / f.a.natAbs : ℕ))
    · rw [Int.natCast_natAbs, abs_of_pos ha_pos, hq, ite_eq_left (by omega)]
      ext <;> dsimp only <;> omega
  · rw [ite_eq_right hba_eq]
    have hac_eq := (TauCeti.isAmbiguousBoundary_iff.mp hamb).resolve_left hb0 |>.resolve_left hba_eq
    have hb_nonneg := hsign (Or.inr hac_eq)
    have hb_lt := lt_of_le_of_ne ((abs_of_nonneg hb_nonneg) ▸ hba) hba_eq
    have hb_pos := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
    have hmul : (2 * f.a - f.b) * (2 * f.a + f.b) = n := by
      linear_combination -hd' + 4 * f.a * hac_eq
    obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq (by omega : 0 < 2 * f.a - f.b) hmul
    have hcop := coprime_of_mul_eq_odd hprim (by omega) (by omega) hmul fun p hp hp2 hpm hpp ↦ by
      have hcop2 : IsCoprime (p : ℤ) 2 :=
        Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
      have hpa : (p : ℤ) ∣ f.a :=
        (show IsCoprime (p : ℤ) 4 from by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact hcop2.pow_right).dvd_of_dvd_mul_left
          (by have := dvd_add hpm hpp
              rwa [show 2 * f.a - f.b + (2 * f.a + f.b) = 4 * f.a by ring] at this)
      have hpb : (p : ℤ) ∣ f.b := hcop2.dvd_of_dvd_mul_left
        (by have := dvd_sub hpp hpm
            rwa [show 2 * f.a + f.b - (2 * f.a - f.b) = 2 * f.b by ring] at this)
      exact ⟨hpa, hpb, hac_eq ▸ hpa⟩
    refine ⟨⟨mem_unitaryDivisors.mpr ⟨hdvd, hn0, hcop⟩, ?_⟩, ?_⟩
    · exact_mod_cast (by rw [Int.natCast_natAbs, abs_of_pos (by omega), hq]; omega :
        ((2 * f.a - f.b).natAbs : ℤ) < (n / (2 * f.a - f.b).natAbs : ℕ))
    · rw [Int.natCast_natAbs, abs_of_pos (by omega), hq, ite_eq_right (by omega)]
      ext <;> dsimp only <;> omega

private lemma card_ambiguous_mod_four_eq_three {n : ℕ} (hn3 : n % 4 = 3) :
    #(TauCeti.ambiguousReducedForms n) = #{d ∈ unitaryDivisors n | d < n / d} := by
  have hn0 : n ≠ 0 := by omega
  have hmod {d : ℕ} (hd : d ∣ n) :
      ((d : ℤ) + (n / d : ℕ)) % 4 = 0 ∧ ((n / d : ℕ) - (d : ℤ)) % 2 = 0 := by
    have hm4 : (d % 4) * ((n / d) % 4) % 4 = 3 := by
      rw [← Nat.mul_mod, Nat.mul_div_cancel' hd, hn3]
    have := Nat.mod_lt d (by decide : 0 < 4); have := Nat.mod_lt (n / d) (by decide : 0 < 4)
    interval_cases h1 : d % 4 <;> interval_cases h2 : (n / d) % 4 <;> simp_all <;> omega
  refine Finset.card_bij'
    (fun f _ ↦ if f.b = f.a then f.a.natAbs else (2 * f.a - f.b).natAbs)
    (fun d _ ↦ let q : ℤ := (n / d : ℕ)
      if 3 * (d : ℤ) ≤ q then ⟨d, d, (d + q) / 4⟩ else ⟨(d + q) / 4, (q - d) / 2, (d + q) / 4⟩)
    (fun f hf ↦ mem_filter.mpr (amb_mod3_mem_and_inv hn3 hf).1) ?_
    (fun f hf ↦ (amb_mod3_mem_and_inv hn3 hf).2) ?_
  · intro d hd
    obtain ⟨hdu, hlt⟩ := mem_filter.mp hd; obtain ⟨hdvd, -, hcop⟩ := mem_unitaryDivisors.mp hdu
    have hd_pos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
    have hmul : (d : ℤ) * (n / d : ℕ) = n := by exact_mod_cast Nat.mul_div_cancel' hdvd
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    obtain ⟨hmod4, hmod2⟩ := hmod hdvd
    have hltZ : (d : ℤ) < (n / d : ℕ) := by exact_mod_cast hlt
    have h4 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod4)
    have h2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod2)
    refine TauCeti.mem_ambiguousReducedForms_iff.mpr
      ⟨(TauCeti.mem_primitiveReducedForms hn0).mpr ?_, ?_⟩
    · dsimp only; split_ifs with h3d
      · exact ⟨by simp only [discrim_def, discrim]; linear_combination -(d : ℤ) * h4 - hmul,
          isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_of_pos (by positivity)],
            by dsimp only; omega, fun _ ↦ by dsimp only; positivity⟩,
          isPrimitive_of_linearCombination_eq_one _ (u - v) 0 (4 * v)
            (by dsimp only; linear_combination huv + v * h4)⟩
      · exact ⟨by simp only [discrim_def, discrim]; apply mul_left_cancel₀ (four_ne_zero (α := ℤ))
                  linear_combination
                    (2 * (((n / d : ℕ) - (d : ℤ)) / 2) + ((n / d : ℕ) - (d : ℤ))) * h2 -
                    (4 * (((d : ℤ) + (n / d : ℕ)) / 4) + (d : ℤ) + (n / d : ℕ)) * h4 - 4 * hmul,
          isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_of_nonneg (by omega)]; omega, le_rfl,
            fun _ ↦ by dsimp only; omega⟩,
          isPrimitive_of_linearCombination_eq_one _ (2 * (u + v)) (v - u) 0 (by
            dsimp only; apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
            linear_combination 2 * huv + (u + v) * h4 + (v - u) * h2)⟩
    · dsimp only [TauCeti.isAmbiguousBoundary_iff]; split_ifs <;> simp
  · intro d hd
    obtain ⟨hmod4, hmod2⟩ := hmod (mem_unitaryDivisors.mp (mem_filter.mp hd).1).1
    have h4 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod4)
    have h2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod2)
    dsimp only; split_ifs with h3d hbeq hbeq'
    · simp
    · exact absurd rfl hbeq
    · exfalso; have : ((n / d : ℕ) - (d : ℤ)) / 2 = ((d : ℤ) + (n / d : ℕ)) / 4 := hbeq'; linarith
    · rw [show 2 * (((d : ℤ) + (n / d : ℕ)) / 4) - ((n / d : ℕ) - (d : ℤ)) / 2 = d by linarith]
      exact Int.natAbs_natCast d

private lemma card_ambiguous_four_mul_b_eq_zero {k : ℕ} (hk2 : 2 ≤ k) :
    #{f ∈ TauCeti.ambiguousReducedForms (4 * k) | f.b = 0} =
      #{d ∈ unitaryDivisors k | d < k / d} := by
  have hk0 : k ≠ 0 := by omega
  refine Finset.card_bij' (fun f _ ↦ f.a.natAbs) (fun d _ ↦ ⟨d, 0, (k / d : ℕ)⟩) ?_ ?_ ?_
    (fun d _ ↦ Int.natAbs_natCast d)
  · intro f hf
    obtain ⟨hfamb, hb0⟩ := mem_filter.mp hf
    obtain ⟨β, hβ, hk_eq, ha_pos, hred, hprim, -⟩ :=
      exists_half_b_of_mem_ambiguous_four_mul hk0 hfamb
    have hac_prod : f.a * f.c = k := by rw [show β = 0 by omega] at hk_eq; linarith
    obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq ha_pos hac_prod
    have ha_nat : (f.a.natAbs : ℤ) = f.a := by rw [Int.natCast_natAbs, abs_of_pos ha_pos]
    have hcop : f.a.natAbs.Coprime (k / f.a.natAbs) := Nat.coprime_of_dvd' fun p hp hpa hpq ↦
      False.elim <| not_dvd_abc_of_isPrimitive hprim hp
        ⟨ha_nat ▸ Int.natCast_dvd_natCast.mpr hpa, hb0 ▸ dvd_zero _,
          hq ▸ Int.natCast_dvd_natCast.mpr hpq⟩
    have hac_ne : f.a ≠ f.c := fun heq ↦ by
      have hqeq : k / f.a.natAbs = f.a.natAbs := Int.natCast_inj.mp (by rw [hq, ha_nat, heq])
      have ha1 : f.a.natAbs = 1 := by
        rw [← Nat.gcd_self f.a.natAbs]; exact (hqeq ▸ hcop).gcd_eq_one
      have : (k : ℤ) = 1 := by rw [← hac_prod, ← heq, show f.a = 1 by omega]; ring
      omega
    refine mem_filter.mpr ⟨mem_unitaryDivisors.mpr ⟨hdvd, hk0, hcop⟩, ?_⟩
    exact_mod_cast (by
      rw [ha_nat, hq]
      exact lt_of_le_of_ne (isReducedForm_iff.mp hred).2.1 hac_ne :
      (f.a.natAbs : ℤ) < (k / f.a.natAbs : ℕ))
  · intro d hd
    obtain ⟨hdu, hlt⟩ := mem_filter.mp hd; obtain ⟨hdvd, -, hcop⟩ := mem_unitaryDivisors.mp hdu
    have hd_pos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hk0)
    have hmul : (d : ℤ) * (k / d : ℕ) = k := by exact_mod_cast Nat.mul_div_cancel' hdvd
    have hltZ : (d : ℤ) < (k / d : ℕ) := by exact_mod_cast hlt
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    refine mem_filter.mpr ⟨TauCeti.mem_ambiguousReducedForms_iff.mpr
      ⟨(TauCeti.mem_primitiveReducedForms (by omega)).mpr
        ⟨by simp only [discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]
            linear_combination -4 * hmul,
         isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_zero]; positivity, hltZ.le, fun _ ↦ le_rfl⟩,
         isPrimitive_of_linearCombination_eq_one _ u 0 v (by simpa using huv)⟩,
        TauCeti.isAmbiguousBoundary_iff.mpr (Or.inl rfl)⟩, rfl⟩
  · intro f hf
    obtain ⟨hfamb, hb0⟩ := mem_filter.mp hf
    obtain ⟨β, hβ, hk_eq, ha_pos, -, -, -⟩ := exists_half_b_of_mem_ambiguous_four_mul hk0 hfamb
    obtain ⟨-, hc_eq⟩ := div_natAbs_eq_of_mul_eq ha_pos
      (by rw [show β = 0 by omega] at hk_eq; linarith : f.a * f.c = k)
    ext <;> simp [abs_of_pos ha_pos, hb0, hc_eq]

private lemma card_ambiguous_four_mul_mod_three {m : ℕ} (hm3 : m % 4 = 3) :
    #(TauCeti.ambiguousReducedForms (4 * m)) = #{d ∈ unitaryDivisors m | d < m / d} := by
  have hm0 : m ≠ 0 := by omega
  have hall_b0 : TauCeti.ambiguousReducedForms (4 * m) =
      {f ∈ TauCeti.ambiguousReducedForms (4 * m) | f.b = 0} := by
    ext f; simp only [mem_filter]
    refine ⟨fun hf ↦ ⟨hf, ?_⟩, And.left⟩
    obtain ⟨β, hβ, hm_eq, -, -, hprim, hamb⟩ := exists_half_b_of_mem_ambiguous_four_mul hm0 hf
    rcases TauCeti.isAmbiguousBoundary_iff.mp hamb with hb0 | hba_eq | hac_eq
    · exact hb0
    · exfalso
      have h1 : β * (2 * f.c - β) = (m : ℤ) := by linear_combination hm_eq + f.c * (hba_eq - hβ)
      have hc_odd := c_odd_of_b_eq_a_and_even_b hprim hba_eq ⟨β, hβ⟩
      have hβ_odd : β % 2 = 1 := by
        by_contra hβe
        have : (2 : ℤ) ∣ (m : ℤ) := h1 ▸ dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (by omega)) _
        omega
      have hmod4 : (β * (2 * f.c - β)) % 4 = 1 := by
        have hβ4 : β % 4 = 1 ∨ β % 4 = 3 := by omega
        rw [Int.mul_emod, Int.sub_emod, show (2 * f.c) % 4 = 2 by omega]
        rcases hβ4 with h | h <;> rw [h] <;> decide
      rw [h1] at hmod4; omega
    · exfalso
      have h1 : (f.a - β) * (f.a + β) = (m : ℤ) := by linear_combination hm_eq + f.a * hac_eq
      have ha_odd := a_odd_of_eq_c_and_even_b hprim hac_eq ⟨β, hβ⟩
      have hβ_even : β % 2 = 0 := by
        by_contra hβo
        have : (2 : ℤ) ∣ (m : ℤ) := h1 ▸ dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (by omega)) _
        omega
      have hmod4 : ((f.a - β) * (f.a + β)) % 4 = 1 := by
        have ha4 : f.a % 4 = 1 ∨ f.a % 4 = 3 := by omega
        have hβ4 : β % 4 = 0 ∨ β % 4 = 2 := by omega
        rw [Int.mul_emod, Int.sub_emod, Int.add_emod]
        rcases ha4 with h | h <;> rcases hβ4 with hb | hb <;> rw [h, hb] <;> decide
      rw [h1] at hmod4; omega
  rw [hall_b0, card_ambiguous_four_mul_b_eq_zero (by omega)]

private lemma amb_mod1_mem_and_inv {m : ℕ} (hm1 : m % 4 = 1)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ TauCeti.ambiguousReducedForms (4 * m)) :
    let d := if f.b = 0 then f.a.natAbs
      else if f.b = f.a then (2 * f.c - f.a / 2).natAbs else (f.a + f.b / 2).natAbs
    d ∈ unitaryDivisors m ∧
      (let q : ℤ := (m / d : ℕ)
       (if (d : ℤ) ≤ q then (⟨d, 0, q⟩ : BinaryQuadraticForm ℤ)
        else if 3 * q ≤ d then ⟨2 * q, 2 * q, (d + q) / 2⟩
        else ⟨(d + q) / 2, d - q, (d + q) / 2⟩) = f) := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨β, hβ, hm_eq, ha_pos, hred, hprim, hamb⟩ :=
    exists_half_b_of_mem_ambiguous_four_mul hm0 hf
  obtain ⟨hba, hac, hsign⟩ := isReducedForm_iff.mp hred
  dsimp only
  by_cases hb0 : f.b = 0
  · rw [ite_eq_left hb0]
    have hmul : f.a * f.c = m := by rw [show β = 0 by omega] at hm_eq; linarith
    obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq ha_pos hmul
    have hcop := coprime_of_mul_eq_odd hprim ha_pos (by omega) hmul
      fun _ _ _ hpa hpc ↦ ⟨hpa, hb0 ▸ dvd_zero _, hpc⟩
    refine ⟨mem_unitaryDivisors.mpr ⟨hdvd, hm0, hcop⟩, ?_⟩
    rw [Int.natCast_natAbs, abs_of_pos ha_pos, hq, ite_eq_left hac]; ext <;> simp [hb0]
  · rw [ite_eq_right hb0]
    by_cases hba_eq : f.b = f.a
    · rw [ite_eq_left hba_eq, show f.a / 2 = β by omega]
      have hmul : (2 * f.c - β) * β = m := by linear_combination hm_eq + f.c * (hba_eq - hβ)
      obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq (by omega : 0 < 2 * f.c - β) hmul
      have hcop := coprime_of_mul_eq_odd hprim (by omega) (by omega) hmul fun p hp hp2 hp1 hpβ ↦ by
        have hcop2 : IsCoprime (p : ℤ) 2 :=
          Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
        have hpc : (p : ℤ) ∣ f.c := hcop2.dvd_of_dvd_mul_left
          (by simpa [sub_add_cancel] using dvd_add hp1 hpβ)
        have hpb : (p : ℤ) ∣ f.b := hβ ▸ dvd_mul_of_dvd_right hpβ 2
        exact ⟨hba_eq ▸ hpb, hpb, hpc⟩
      refine ⟨mem_unitaryDivisors.mpr ⟨hdvd, hm0, hcop⟩, ?_⟩
      rw [Int.natCast_natAbs, abs_of_pos (by omega), hq,
        ite_eq_right (by omega), ite_eq_left (by omega)]
      ext <;> dsimp only <;> omega
    · rw [ite_eq_right hba_eq, show f.b / 2 = β by omega]
      have hac_eq := (TauCeti.isAmbiguousBoundary_iff.mp hamb).resolve_left hb0
        |>.resolve_left hba_eq
      have hb_nonneg := hsign (Or.inr hac_eq)
      have hb_lt := lt_of_le_of_ne ((abs_of_nonneg hb_nonneg) ▸ hba) hba_eq
      have hmul : (f.a + β) * (f.a - β) = m := by linear_combination hm_eq + f.a * hac_eq
      obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq (by omega : 0 < f.a + β) hmul
      have hcop := coprime_of_mul_eq_odd hprim (by omega) (by omega) hmul fun p hp hp2 hpp hpm ↦ by
        have hcop2 : IsCoprime (p : ℤ) 2 :=
          Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
        have hpa : (p : ℤ) ∣ f.a := hcop2.dvd_of_dvd_mul_left
          (by have := dvd_add hpp hpm
              rwa [show f.a + β + (f.a - β) = 2 * f.a by ring] at this)
        have h2β : (p : ℤ) ∣ 2 * β := by
          have := dvd_sub hpp hpm; rwa [show f.a + β - (f.a - β) = 2 * β by ring] at this
        exact ⟨hpa, hβ ▸ h2β, hac_eq ▸ hpa⟩
      refine ⟨mem_unitaryDivisors.mpr ⟨hdvd, hm0, hcop⟩, ?_⟩
      rw [Int.natCast_natAbs, abs_of_pos (by omega), hq,
        ite_eq_right (by omega), ite_eq_right (by omega)]
      ext <;> dsimp only <;> omega

private lemma card_ambiguous_four_mul_mod_one {m : ℕ} (hm1 : m % 4 = 1) :
    #(TauCeti.ambiguousReducedForms (4 * m)) = #(unitaryDivisors m) := by
  have hm0 : m ≠ 0 := by omega
  have hmod {d : ℕ} (hd : d ∣ m) :
      (((d : ℤ) + (m / d : ℕ)) / 2) % 2 = 1 ∧ ((d : ℤ) + (m / d : ℕ)) % 2 = 0 := by
    have hm4 : (d % 4) * ((m / d) % 4) % 4 = 1 := by
      rw [← Nat.mul_mod, Nat.mul_div_cancel' hd, hm1]
    have := Nat.mod_lt d (by decide : 0 < 4); have := Nat.mod_lt (m / d) (by decide : 0 < 4)
    interval_cases h1 : d % 4 <;> interval_cases h2 : (m / d) % 4 <;> simp_all <;> omega
  refine Finset.card_bij'
    (fun f _ ↦ if f.b = 0 then f.a.natAbs
      else if f.b = f.a then (2 * f.c - f.a / 2).natAbs else (f.a + f.b / 2).natAbs)
    (fun d _ ↦ let q : ℤ := (m / d : ℕ)
      if (d : ℤ) ≤ q then ⟨d, 0, q⟩
      else if 3 * q ≤ d then ⟨2 * q, 2 * q, (d + q) / 2⟩ else ⟨(d + q) / 2, d - q, (d + q) / 2⟩)
    (fun f hf ↦ (amb_mod1_mem_and_inv hm1 hf).1) ?_
    (fun f hf ↦ (amb_mod1_mem_and_inv hm1 hf).2) ?_
  · intro d hd
    obtain ⟨hdvd, -, hcop⟩ := mem_unitaryDivisors.mp hd
    have hd_pos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm0)
    have hq_pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd) hd_pos
    have hmul : (d : ℤ) * (m / d : ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hdvd
    obtain ⟨hsum_odd, hsum_even⟩ := hmod hdvd
    have hsum2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hsum_even)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have hcop_2 : IsCoprime (((d : ℤ) + (m / d : ℕ)) / 2) (2 : ℤ) :=
      ⟨1, -((((d : ℤ) + (m / d : ℕ)) / 2) / 2), by omega⟩
    refine TauCeti.mem_ambiguousReducedForms_iff.mpr
      ⟨(TauCeti.mem_primitiveReducedForms (by omega)).mpr ?_, ?_⟩
    · dsimp only; split_ifs with hdq h3q
      · exact ⟨by simp only [discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]
                  linear_combination -4 * hmul,
          isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_zero]; positivity, hdq, fun _ ↦ le_rfl⟩,
          isPrimitive_of_linearCombination_eq_one _ u 0 v (by simpa using huv)⟩
      · obtain ⟨x, y, hxy⟩ := hcop_2.symm.mul_left
          (⟨v - u, 2 * u, by linear_combination huv + u * hsum2⟩ :
            IsCoprime ((m / d : ℕ) : ℤ) (((d : ℤ) + (m / d : ℕ)) / 2))
        exact ⟨by simp only [discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]
                  linear_combination -4 * (m / d : ℕ) * hsum2 - 4 * hmul,
          isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_of_pos (by positivity)],
            by dsimp only; omega, fun _ ↦ by dsimp only; positivity⟩,
          isPrimitive_of_linearCombination_eq_one _ x 0 y (by simpa using hxy)⟩
      · have hm := Int.mul_ediv_cancel'
          (Int.dvd_of_emod_eq_zero (by omega : ((d : ℤ) - (m / d : ℕ)) % 2 = 0))
        obtain ⟨x, y, hxy⟩ := hcop_2.mul_right
          (⟨u + v, u - v, mul_left_cancel₀ (two_ne_zero (α := ℤ))
            (by linear_combination 2 * huv + (u + v) * hsum2 + (u - v) * hm)⟩ :
            IsCoprime (((d : ℤ) + (m / d : ℕ)) / 2) (((d : ℤ) - (m / d : ℕ)) / 2))
        exact ⟨by simp only [discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]
                  linear_combination -(2 * (((d : ℤ) + (m / d : ℕ)) / 2) + d + (m / d : ℕ)) *
                    hsum2 - 4 * hmul,
          isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_of_pos (by omega)]; omega, le_rfl,
            fun _ ↦ by dsimp only; omega⟩,
          isPrimitive_of_linearCombination_eq_one _ x y 0
            (by dsimp only; linear_combination hxy - y * hm)⟩
    · dsimp only [TauCeti.isAmbiguousBoundary_iff]; split_ifs <;> simp
  · intro d hd
    obtain ⟨hdvd, -, -⟩ := mem_unitaryDivisors.mp hd
    have hdZ : 0 < (d : ℤ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm0)
    have hqZ : 0 < ((m / d : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd)
        (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm0))
    have hsum2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hmod hdvd).2)
    dsimp only
    by_cases hdq : (d : ℤ) ≤ (m / d : ℕ)
    · rw [ite_eq_left hdq]; simp
    · by_cases h3q : 3 * ((m / d : ℕ) : ℤ) ≤ d
      · rw [ite_eq_right hdq, ite_eq_left h3q]
        simp only [show (2 : ℤ) * (m / d : ℕ) ≠ 0 by omega, ↓reduceIte]
        apply Int.natCast_inj.mp; rw [Int.natCast_natAbs, abs_of_pos (by omega)]; omega
      · rw [ite_eq_right hdq, ite_eq_right h3q]
        simp only [show (d : ℤ) - (m / d : ℕ) ≠ 0 by omega,
          show (d : ℤ) - (m / d : ℕ) ≠ ((d : ℤ) + (m / d : ℕ)) / 2 by omega, ↓reduceIte]
        apply Int.natCast_inj.mp; rw [Int.natCast_natAbs, abs_of_pos (by omega)]; omega

private lemma eight_dvd_of_mem_ambiguous_b_ne_zero {k : ℕ} (hk0 : k ≠ 0) (hkeven : 2 ∣ k)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ TauCeti.ambiguousReducedForms (4 * k)) (hb0 : f.b ≠ 0) :
    8 ∣ k := by
  obtain ⟨β, hβ, hk_eq, -, -, hprim, hamb⟩ := exists_half_b_of_mem_ambiguous_four_mul hk0 hf
  have h2kZ : (2 : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hkeven
  rcases (TauCeti.isAmbiguousBoundary_iff.mp hamb).resolve_left hb0 with hba_eq | hac_eq
  · have h1 : β * (2 * f.c - β) = (k : ℤ) := by linear_combination hk_eq + f.c * (hba_eq - hβ)
    have hc_odd := c_odd_of_b_eq_a_and_even_b hprim hba_eq ⟨β, hβ⟩
    have hβ_even : 2 ∣ β := by
      by_contra hβo
      have hprod : (β * (2 * f.c - β)) % 2 = 1 := by
        rw [Int.mul_emod, show β % 2 = 1 by omega, show (2 * f.c - β) % 2 = 1 by omega]; decide
      rw [h1] at hprod; omega
    obtain ⟨u, rfl⟩ := hβ_even
    have hu_even : 2 ∣ u * (f.c - u) := by
      rcases Int.emod_two_eq_zero_or_one u with hu | hu
      · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hu) _
      · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _
    obtain ⟨t, ht⟩ := hu_even
    have h8k : ((8 : ℕ) : ℤ) ∣ (k : ℤ) := ⟨t, by push_cast; linarith⟩
    exact Int.natCast_dvd_natCast.mp h8k
  · have h1 : (f.a - β) * (f.a + β) = (k : ℤ) := by linear_combination hk_eq + f.a * hac_eq
    have ha_odd := a_odd_of_eq_c_and_even_b hprim hac_eq ⟨β, hβ⟩
    have hβ_odd : β % 2 = 1 := by
      by_contra hβe
      have hprod : ((f.a - β) * (f.a + β)) % 2 = 1 := by
        rw [Int.mul_emod, show (f.a - β) % 2 = 1 by omega, show (f.a + β) % 2 = 1 by omega]; decide
      rw [h1] at hprod; omega
    have hmod8 : ((f.a - β) * (f.a + β)) % 8 = 0 := by
      have ha8 : f.a % 8 = 1 ∨ f.a % 8 = 3 ∨ f.a % 8 = 5 ∨ f.a % 8 = 7 := by omega
      have hβ8 : β % 8 = 1 ∨ β % 8 = 3 ∨ β % 8 = 5 ∨ β % 8 = 7 := by omega
      rw [Int.mul_emod, Int.sub_emod, Int.add_emod]
      rcases ha8 with h | h | h | h <;> rcases hβ8 with hb | hb | hb | hb <;>
        rw [h, hb] <;> decide
    rw [h1] at hmod8
    exact Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero hmod8)

private lemma amb_eight_mem_and_inv {r : ℕ} (hr0 : r ≠ 0)
    {f : BinaryQuadraticForm ℤ}
    (hf : f ∈ {f ∈ TauCeti.ambiguousReducedForms (4 * (4 * r)) | f.b ≠ 0}) :
    let u := if f.b = f.a then (f.a / 4).natAbs else ((f.a - f.b / 2) / 2).natAbs
    (u ∈ unitaryDivisors r ∧ u < r / u) ∧
      (let v : ℤ := (r / u : ℕ)
       (if 3 * (u : ℤ) ≤ v then (⟨4 * u, 4 * u, u + v⟩ : BinaryQuadraticForm ℤ)
        else ⟨u + v, 2 * (v - u), u + v⟩) = f) := by
  obtain ⟨hfamb, hb0⟩ := mem_filter.mp hf
  obtain ⟨β, hβ, hk_eq, ha_pos, hred, hprim, hamb⟩ :=
    exists_half_b_of_mem_ambiguous_four_mul (by omega) hfamb
  obtain ⟨hba, hac, hsign⟩ := isReducedForm_iff.mp hred
  have hk' : f.a * f.c - β ^ 2 = 4 * (r : ℤ) := by push_cast at hk_eq; linarith
  dsimp only
  by_cases hba_eq : f.b = f.a
  · rw [ite_eq_left hba_eq]
    have h1 : β * (2 * f.c - β) = 4 * (r : ℤ) := by linear_combination hk' + f.c * (hba_eq - hβ)
    have hβ_even : 2 ∣ β := by
      by_contra hβo
      have hprod : (β * (2 * f.c - β)) % 2 = 1 := by
        rw [Int.mul_emod, show β % 2 = 1 by omega, show (2 * f.c - β) % 2 = 1 by omega]; decide
      rw [h1] at hprod; omega
    obtain ⟨u, hu⟩ := hβ_even
    rw [show f.a / 4 = u by omega]
    have hmul : u * (f.c - u) = r :=
      mul_left_cancel₀ (four_ne_zero (α := ℤ)) (by rw [hu] at h1; linarith)
    have hu_pos : 0 < u := by omega
    obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq hu_pos hmul
    have hu_nat : (u.natAbs : ℤ) = u := by rw [Int.natCast_natAbs, abs_of_pos hu_pos]
    have hcop : u.natAbs.Coprime (r / u.natAbs) := Nat.coprime_of_dvd' fun p hp hpu hpv ↦ by
      have hpuZ : (p : ℤ) ∣ u := hu_nat ▸ Int.natCast_dvd_natCast.mpr hpu
      have hpvZ : (p : ℤ) ∣ f.c - u := hq ▸ Int.natCast_dvd_natCast.mpr hpv
      have hpbZ : (p : ℤ) ∣ f.b := by
        rw [hβ, hu, ← mul_assoc]; exact dvd_mul_of_dvd_right hpuZ 4
      exact False.elim <| not_dvd_abc_of_isPrimitive hprim hp
        ⟨hba_eq ▸ hpbZ, hpbZ, by simpa [sub_add_cancel] using dvd_add hpvZ hpuZ⟩
    refine ⟨⟨mem_unitaryDivisors.mpr ⟨hdvd, hr0, hcop⟩, ?_⟩, ?_⟩
    · exact_mod_cast (by rw [hu_nat, hq]; omega : (u.natAbs : ℤ) < (r / u.natAbs : ℕ))
    · rw [hu_nat, hq, ite_eq_left (by omega)]; ext <;> dsimp only <;> omega
  · rw [ite_eq_right hba_eq, show f.b / 2 = β by omega]
    have hac_eq := (TauCeti.isAmbiguousBoundary_iff.mp hamb).resolve_left hb0 |>.resolve_left hba_eq
    have hb_nonneg := hsign (Or.inr hac_eq)
    have hb_lt := lt_of_le_of_ne ((abs_of_nonneg hb_nonneg) ▸ hba) hba_eq
    have hb_pos := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
    have h1 : (f.a - β) * (f.a + β) = 4 * (r : ℤ) := by linear_combination hk' + f.a * hac_eq
    have ha_odd := a_odd_of_eq_c_and_even_b hprim hac_eq ⟨β, hβ⟩
    have hβ_odd : β % 2 = 1 := by
      by_contra hβe
      have hprod : ((f.a - β) * (f.a + β)) % 2 = 1 := by
        rw [Int.mul_emod, show (f.a - β) % 2 = 1 by omega, show (f.a + β) % 2 = 1 by omega]; decide
      rw [h1] at hprod; omega
    set u : ℤ := (f.a - β) / 2; set v : ℤ := (f.a + β) / 2
    have h2u : 2 * u = f.a - β := by omega
    have h2v : 2 * v = f.a + β := by omega
    have hmul : u * v = r := mul_left_cancel₀ (four_ne_zero (α := ℤ)) (by nlinarith)
    have hu_pos : 0 < u := by omega
    obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq hu_pos hmul
    have hu_nat : (u.natAbs : ℤ) = u := by rw [Int.natCast_natAbs, abs_of_pos hu_pos]
    have hcop : u.natAbs.Coprime (r / u.natAbs) := Nat.coprime_of_dvd' fun p hp hpu hpv ↦ by
      have hpuZ : (p : ℤ) ∣ u := hu_nat ▸ Int.natCast_dvd_natCast.mpr hpu
      have hpvZ : (p : ℤ) ∣ v := hq ▸ Int.natCast_dvd_natCast.mpr hpv
      have hpaZ : (p : ℤ) ∣ f.a := by
        have := dvd_add hpuZ hpvZ; rwa [show u + v = f.a by omega] at this
      have hpbZ : (p : ℤ) ∣ f.b := by
        have := dvd_sub hpvZ hpuZ; rw [show v - u = β by omega] at this
        exact hβ ▸ dvd_mul_of_dvd_right this 2
      exact False.elim <| not_dvd_abc_of_isPrimitive hprim hp ⟨hpaZ, hpbZ, hac_eq ▸ hpaZ⟩
    refine ⟨⟨mem_unitaryDivisors.mpr ⟨hdvd, hr0, hcop⟩, ?_⟩, ?_⟩
    · exact_mod_cast (by rw [hu_nat, hq]; omega : (u.natAbs : ℤ) < (r / u.natAbs : ℕ))
    · rw [hu_nat, hq, ite_eq_right (by omega)]; ext <;> dsimp only <;> omega

private lemma card_ambiguous_four_mul_b_ne_zero_of_eight_dvd {r : ℕ} (hr0 : r ≠ 0)
    (hreven : 2 ∣ r) :
    #{f ∈ TauCeti.ambiguousReducedForms (4 * (4 * r)) | f.b ≠ 0} =
      #{u ∈ unitaryDivisors r | u < r / u} := by
  have hsum_odd {u : ℕ} (hu : u ∈ unitaryDivisors r) : ((u : ℤ) + (r / u : ℕ)) % 2 = 1 := by
    obtain ⟨hdvd, -, hcop⟩ := mem_unitaryDivisors.mp hu
    rcases Nat.prime_two.dvd_mul.mp ((Nat.mul_div_cancel' hdvd).symm ▸ hreven) with h2u | h2v
    · have : ¬ 2 ∣ r / u :=
        fun hv ↦ Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2u hv)
      omega
    · have : ¬ 2 ∣ u :=
        fun hu' ↦ Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hu' h2v)
      omega
  refine Finset.card_bij'
    (fun f _ ↦ if f.b = f.a then (f.a / 4).natAbs else ((f.a - f.b / 2) / 2).natAbs)
    (fun u _ ↦ let v : ℤ := (r / u : ℕ)
      if 3 * (u : ℤ) ≤ v then ⟨4 * u, 4 * u, u + v⟩ else ⟨u + v, 2 * (v - u), u + v⟩)
    (fun f hf ↦ mem_filter.mpr (amb_eight_mem_and_inv hr0 hf).1) ?_
    (fun f hf ↦ (amb_eight_mem_and_inv hr0 hf).2) ?_
  · intro u hu
    obtain ⟨huu, hlt⟩ := mem_filter.mp hu; obtain ⟨hdvd, -, hcop⟩ := mem_unitaryDivisors.mp huu
    have hu_pos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hr0)
    have hmul : (u : ℤ) * (r / u : ℕ) = r := by exact_mod_cast Nat.mul_div_cancel' hdvd
    have hltZ : (u : ℤ) < (r / u : ℕ) := by exact_mod_cast hlt
    have hodd := hsum_odd huu
    obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have hcop2 : IsCoprime ((u : ℤ) + (r / u : ℕ)) (2 : ℤ) :=
      ⟨1, -(((u : ℤ) + (r / u : ℕ)) / 2), by omega⟩
    refine mem_filter.mpr ⟨TauCeti.mem_ambiguousReducedForms_iff.mpr
      ⟨(TauCeti.mem_primitiveReducedForms (by omega)).mpr ?_, ?_⟩, ?_⟩
    · dsimp only; split_ifs with h3u
      · obtain ⟨s, t, hst⟩ :=
          (show IsCoprime (4 : ℤ) ((u : ℤ) + (r / u : ℕ)) from by
            rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact hcop2.symm.pow_left).mul_left
          (⟨x - y, y, by linear_combination hxy⟩ : IsCoprime (u : ℤ) ((u : ℤ) + (r / u : ℕ)))
        exact ⟨by simp only [discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]
                  linear_combination -16 * hmul,
          isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_of_pos (by positivity)],
            by dsimp only; omega, fun _ ↦ by dsimp only; positivity⟩,
          isPrimitive_of_linearCombination_eq_one _ s 0 t (by simpa using hst)⟩
      · have ⟨a, b, hab⟩ := hcop2
        have hcop_uv : IsCoprime ((u : ℤ) + (r / u : ℕ)) ((r / u : ℕ) - (u : ℤ)) :=
          ⟨a + b * (x + y), b * (y - x), by linear_combination hab + 2 * b * hxy⟩
        obtain ⟨s, t, hst⟩ := hcop2.mul_right hcop_uv
        exact ⟨by simp only [discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]
                  linear_combination -16 * hmul,
          isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_of_pos (by omega)]; omega, le_rfl,
            fun _ ↦ by dsimp only; omega⟩,
          isPrimitive_of_linearCombination_eq_one _ s t 0 (by simpa using hst)⟩
    · dsimp only [TauCeti.isAmbiguousBoundary_iff]; split_ifs <;> simp
    · dsimp only; split_ifs <;> (dsimp only; omega)
  · intro u hu
    have hltZ : (u : ℤ) < (r / u : ℕ) := by exact_mod_cast (mem_filter.mp hu).2
    dsimp only; split_ifs with h3u hbeq hbeq'
    · rw [show 4 * (u : ℤ) / 4 = u by omega]; exact Int.natAbs_natCast u
    · exact absurd rfl hbeq
    · exfalso; have : 2 * ((r / u : ℕ) - (u : ℤ)) = (u : ℤ) + (r / u : ℕ) := hbeq'; omega
    · rw [show ((u : ℤ) + (r / u : ℕ) - 2 * ((r / u : ℕ) - (u : ℤ)) / 2) / 2 = u by omega]
      exact Int.natAbs_natCast u

private lemma primeFactors_erase_two_eq_of_mul_two_pow {q m s : ℕ} (hm0 : m ≠ 0)
    (hm_odd : m % 2 = 1) (hq : q = 2 ^ s * m) : q.primeFactors.erase 2 = m.primeFactors := by
  have h2notin : 2 ∉ m.primeFactors := fun h ↦ by have := Nat.dvd_of_mem_primeFactors h; omega
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [pow_zero, one_mul] at hq; rw [hq, Finset.erase_eq_of_notMem h2notin]
  · rw [hq, Nat.primeFactors_mul (pow_ne_zero s (by decide)) hm0, Nat.primeFactors_pow 2 hs0,
      Nat.prime_two.primeFactors, Finset.singleton_union, Finset.erase_insert h2notin]

/-- Exact genus count of primitive ambiguous reduced binary quadratic forms for every negative
quadratic discriminant `-q` (`q ≠ 0`, `(-q) % 4 ∈ {0, 1}`):
`2 * #(ambiguousReducedForms q) = twoTorsionTwoFactor q * 2 ^ #(q.primeFactors.erase 2)`. -/
theorem two_mul_card_ambiguousReducedForms {q : ℕ} (hq0 : q ≠ 0)
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) :
    2 * #(TauCeti.ambiguousReducedForms q) =
      twoTorsionTwoFactor q * 2 ^ #(q.primeFactors.erase 2) := by
  by_cases hqodd : q % 2 = 1
  · have h2notin : 2 ∉ q.primeFactors := fun h ↦ by have := Nat.dvd_of_mem_primeFactors h; omega
    rw [twoTorsionTwoFactor_of_odd hqodd, one_mul, Finset.erase_eq_of_notMem h2notin,
      card_ambiguous_mod_four_eq_three (by omega), two_mul_card_unitaryDivisors_lt (by omega)]
  · have h4dvd : 4 ∣ q := by omega
    set k : ℕ := q / 4; have hqk : q = 4 * k := (Nat.mul_div_cancel' h4dvd).symm
    have hk0 : k ≠ 0 := by omega
    set s : ℕ := k.factorization 2
    set m : ℕ := k / 2 ^ s
    have hkm : k = 2 ^ s * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)).symm
    have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hkm; exact hk0 hkm
    have hm_odd : m % 2 = 1 := by
      have h2m : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hk0
      omega
    have hfacq : q.factorization 2 = s + 2 := by
      rw [hqk, show (4 : ℕ) = 2 ^ 2 by rfl, Nat.factorization_mul (by decide) hk0,
        add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]; ring
    rw [primeFactors_erase_two_eq_of_mul_two_pow hm0 hm_odd (s := s + 2)
      (by rw [hqk, hkm, pow_add]; ring)]
    rcases eq_or_ne s 0 with hs0 | hspos
    · have hkm' : k = m := by rw [hkm, hs0, pow_zero, one_mul]
      rw [twoTorsionTwoFactor_of_factorization_two_eq_two (by omega), show q / 4 = m by omega]
      rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with hm1 | hm3
      · rw [ite_eq_right (by omega), hqk, hkm',
          card_ambiguous_four_mul_mod_one hm1, card_unitaryDivisors hm0]
      · rw [ite_eq_left hm3, one_mul, hqk, hkm',
          card_ambiguous_four_mul_mod_three hm3, two_mul_card_unitaryDivisors_lt (by omega)]
    · have hkeven : 2 ∣ k := hkm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hspos) m
      have h2m : 2 ∉ m.primeFactors := fun h ↦ by have := Nat.dvd_of_mem_primeFactors h; omega
      have hcardk : #k.primeFactors = #m.primeFactors + 1 := by
        rw [hkm, Nat.primeFactors_mul (pow_ne_zero s (by decide)) hm0,
          Nat.primeFactors_pow 2 hspos, Nat.prime_two.primeFactors, Finset.singleton_union,
          Finset.card_insert_of_notMem h2m]
      have hsplit : #(TauCeti.ambiguousReducedForms (4 * k)) =
          #{f ∈ TauCeti.ambiguousReducedForms (4 * k) | f.b = 0} +
            #{f ∈ TauCeti.ambiguousReducedForms (4 * k) | f.b ≠ 0} :=
        (Finset.card_filter_add_card_filter_not
          (p := fun f : BinaryQuadraticForm ℤ ↦ f.b = 0)).symm
      have hb0_card : 2 * #{f ∈ TauCeti.ambiguousReducedForms (4 * k) | f.b = 0} =
          2 * 2 ^ #m.primeFactors := by
        have hk2 : 2 ≤ k := by have := Nat.pos_of_ne_zero hm0; omega
        rw [card_ambiguous_four_mul_b_eq_zero hk2, two_mul_card_unitaryDivisors_lt hk2,
          hcardk, pow_succ']
      by_cases hs2 : s ≤ 2
      · rw [twoTorsionTwoFactor_of_factorization_two_ge_three_le_four (by omega) (by omega),
          hqk, hsplit]
        have hzero : #{f ∈ TauCeti.ambiguousReducedForms (4 * k) | f.b ≠ 0} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro f hf hb0
          have h8 : 2 ^ 3 ∣ k := eight_dvd_of_mem_ambiguous_b_ne_zero hk0 hkeven hf hb0
          have := (Nat.prime_two.pow_dvd_iff_le_factorization hk0).mp h8; omega
        omega
      · rw [twoTorsionTwoFactor_of_five_le_factorization_two (by omega)]
        set r : ℕ := 2 ^ (s - 2) * m
        have hkr : k = 4 * r := by
          have : s = (s - 2) + 2 := by omega
          rw [hkm, this, pow_add]; ring
        have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hkr; exact hk0 hkr
        have hreven : 2 ∣ r := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m
        have hcardr : #r.primeFactors = #m.primeFactors + 1 := by
          rw [Nat.primeFactors_mul (pow_ne_zero (s - 2) (by decide)) hm0,
            Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, Finset.singleton_union,
            Finset.card_insert_of_notMem h2m]
        have hbne_card : 2 * #{f ∈ TauCeti.ambiguousReducedForms (4 * k) | f.b ≠ 0} =
            2 * 2 ^ #m.primeFactors := by
          have hr2 : 2 ≤ r := by have := Nat.pos_of_ne_zero hm0; omega
          rw [hkr, card_ambiguous_four_mul_b_ne_zero_of_eight_dvd hr0 hreven,
            two_mul_card_unitaryDivisors_lt hr2, hcardr, pow_succ']
        rw [hqk, hsplit]; omega

/-- Exact `2`-torsion cardinality of `Pic (QuadraticOrder.numberFieldOrder (-q) _)` for every
negative quadratic discriminant `-q`. -/
theorem two_mul_card_pic_twoTorsion {q : ℕ} [NeZero q]
    [Fact ((-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1)] :
    2 * Nat.card (MonoidHom.ker (powMonoidHom 2 :
      GlobalNumberFields.Pic (QuadraticOrder.numberFieldOrder (-(q : ℤ)) Fact.out) →*
        GlobalNumberFields.Pic (QuadraticOrder.numberFieldOrder (-(q : ℤ)) Fact.out))) =
      twoTorsionTwoFactor q * 2 ^ #(q.primeFactors.erase 2) := by
  rw [Nat.card_congr (picTwoTorsionEquivAmbiguous q), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact two_mul_card_ambiguousReducedForms (NeZero.ne q) Fact.out

end TauCeti.BinaryQuadraticForm

/-! ### 3. Partial Coprime-Sieved Müller Constant and Conductor Descent Recurrence -/

namespace ModularForm

/-- Local coprime-sieved Müller factor at prime `p` for discriminant `-q`:
`twoTorsionTwoFactor q * (1 - 1 / 2)` at `p = 2` and `2 * (1 - 1 / p)` for odd `p`. -/
noncomputable def mullerCoprimeLocalFactor (q p : ℕ) : ℝ :=
  if p = 2 then (TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor q : ℝ) * (1 - 1 / 2)
  else 2 * (1 - 1 / (p : ℝ))

/-- Defining formula for `ModularForm.mullerCoprimeLocalFactor`. -/
theorem mullerCoprimeLocalFactor_def (q p : ℕ) :
    mullerCoprimeLocalFactor q p =
      if p = 2 then (TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor q : ℝ) * (1 - 1 / 2)
      else 2 * (1 - 1 / (p : ℝ)) := by rfl

/-- Evaluation of `ModularForm.mullerCoprimeLocalFactor` at `p = 2`. -/
@[simp]
theorem mullerCoprimeLocalFactor_two (q : ℕ) :
    mullerCoprimeLocalFactor q 2 =
      (TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor q : ℝ) * (1 - 1 / 2) := by
  simp [mullerCoprimeLocalFactor_def]

/-- Evaluation of `ModularForm.mullerCoprimeLocalFactor` at `p ≠ 2`. -/
@[simp]
theorem mullerCoprimeLocalFactor_of_ne_two (q : ℕ) {p : ℕ} (hp : p ≠ 2) :
    mullerCoprimeLocalFactor q p = 2 * (1 - 1 / (p : ℝ)) := by
  simp [mullerCoprimeLocalFactor_def, hp]

/-- Partial Müller factor `∏_{p ∣ q} (if p ∈ M.primeFactors then coprime else local)`. -/
noncomputable def mullerPartialFactor (q M : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors,
    if p ∈ M.primeFactors then mullerCoprimeLocalFactor q p
    else mullerLocalFactor p (q.factorization p)

/-- Defining formula for `ModularForm.mullerPartialFactor`. -/
theorem mullerPartialFactor_def (q M : ℕ) :
    mullerPartialFactor q M =
      ∏ p ∈ q.primeFactors,
        if p ∈ M.primeFactors then mullerCoprimeLocalFactor q p
        else mullerLocalFactor p (q.factorization p) := by rfl

/-- For `M ≠ 0`, `mullerPartialFactor q M` uses the divisibility predicate `p ∣ M`. -/
theorem mullerPartialFactor_eq_dvd (q : ℕ) {M : ℕ} (hM : M ≠ 0) :
    mullerPartialFactor q M =
      ∏ p ∈ q.primeFactors,
        if p ∣ M then mullerCoprimeLocalFactor q p
        else mullerLocalFactor p (q.factorization p) := by
  rw [mullerPartialFactor_def]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hiff : p ∈ M.primeFactors ↔ p ∣ M := by
    simp [Nat.mem_primeFactors, Nat.prime_of_mem_primeFactors hp, hM]
  simp only [hiff]

/-- Partial coprime-sieved Müller binary constant at discriminant `-q` and sieve modulus `M`. -/
noncomputable def mullerPartialConst (q M : ℕ) : ℝ :=
  12 * (mullerPartialFactor q M / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹

/-- Defining formula for `ModularForm.mullerPartialConst`. -/
theorem mullerPartialConst_def (q M : ℕ) :
    mullerPartialConst q M =
      12 * (mullerPartialFactor q M / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹ := by
  rfl

/-- At `M = 1`, `mullerPartialConst q 1` equals `mullerBinaryConst q`. -/
theorem mullerPartialConst_one {q : ℕ} (hq : q ≠ 0) :
    mullerPartialConst q 1 = mullerBinaryConst q := by
  rw [mullerPartialConst_def, mullerBinaryConst_def, mullerFactor_def,
    ite_eq_right hq, mullerPartialFactor_def]
  simp only [Nat.primeFactors_one, Finset.notMem_empty, ↓reduceIte]

private lemma eq_conductorPart_sq_mul_natAbs {q : ℕ} (hq0 : q ≠ 0)
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) :
    q = (-(q : ℤ)).conductorPart ^ 2 * (-(q : ℤ)).fundamentalDiscrPart.natAbs := by
  simpa [Int.natAbs_mul, Int.natAbs_pow] using
    congrArg Int.natAbs (Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hq4 (by omega))

private lemma primeFactors_eq_conductor_union_fundamental {q : ℕ} (hq0 : q ≠ 0)
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) :
    q.primeFactors = (-(q : ℤ)).conductorPart.primeFactors ∪
      (-(q : ℤ)).fundamentalDiscrPart.natAbs.primeFactors := by
  have hc0 := Int.conductorPart_ne_zero hq4 (by omega)
  have hd0 := Int.natAbs_ne_zero.mpr (Int.fundamentalDiscrPart_ne_zero (D := -(q : ℤ)) (by omega))
  conv_lhs => rw [eq_conductorPart_sq_mul_natAbs hq0 hq4]
  rw [Nat.primeFactors_mul (pow_ne_zero 2 hc0) hd0, Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]

private lemma factorization_eq_of_not_dvd_conductor {q p : ℕ} (hq0 : q ≠ 0)
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1)
    (hp : p ∈ q.primeFactors) (hpc : p ∉ (-(q : ℤ)).conductorPart.primeFactors) :
    q.factorization p = (-(q : ℤ)).fundamentalDiscrPart.natAbs.factorization p := by
  have hc0 := Int.conductorPart_ne_zero hq4 (by omega)
  have hd0 := Int.natAbs_ne_zero.mpr (Int.fundamentalDiscrPart_ne_zero (D := -(q : ℤ)) (by omega))
  have hnotc : ¬ p ∣ (-(q : ℤ)).conductorPart := fun h ↦
    hpc (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hc0⟩)
  conv_lhs => rw [eq_conductorPart_sq_mul_natAbs hq0 hq4]
  rw [Nat.factorization_mul (pow_ne_zero 2 hc0) hd0, add_apply, Nat.factorization_pow,
    smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hnotc, mul_zero,
    zero_add]

private lemma factorization_fundamental_odd {D₀ : ℤ} (hfund : D₀.IsFundamentalDiscr)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ D₀.natAbs) :
    D₀.natAbs.factorization p = 1 := by
  have h0 : D₀.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hfund.ne_zero
  have hle : D₀.natAbs.factorization p ≤ 1 := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hfund with ⟨-, hsf⟩ | ⟨h4, hsf, -⟩
    · exact (Int.squarefree_natAbs.mpr hsf).natFactorization_le_one p
    · obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h4
      rw [hm, Int.mul_ediv_cancel_left m (by decide : (4 : ℤ) ≠ 0)] at hsf
      have hm0 : m.natAbs ≠ 0 :=
        fun h ↦ hfund.ne_zero (by rw [hm, Int.natAbs_eq_zero.mp h, mul_zero])
      have hna : D₀.natAbs = 4 * m.natAbs := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs hm
      rw [hna, Nat.factorization_mul (by decide) hm0, add_apply,
        show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_of_ne hp2, zero_add]
      exact (Int.squarefree_natAbs.mpr hsf).natFactorization_le_one p
  have hge := hp.factorization_pos_of_dvd h0 hpd; omega

private lemma mullerLocalFactor_two_eq_twoTorsionTwoFactor_of_not_dvd_conductor {q : ℕ}
    (hq0 : q ≠ 0) (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1)
    (h2q : 2 ∈ q.primeFactors) (h2c : 2 ∉ (-(q : ℤ)).conductorPart.primeFactors) :
    mullerLocalFactor 2 (q.factorization 2) =
      (TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor q : ℝ) := by
  have hD0 : (-(q : ℤ)) ≠ 0 := by omega
  have hfund := Int.isFundamentalDiscr_fundamentalDiscrPart hD0
  have hc0 := Int.conductorPart_ne_zero hq4 hD0
  have hfac := factorization_eq_of_not_dvd_conductor hq0 hq4 h2q h2c
  have h2d : 2 ∣ (-(q : ℤ)).fundamentalDiscrPart.natAbs := Nat.dvd_of_mem_primeFactors
    ((Finset.mem_union.mp (primeFactors_eq_conductor_union_fundamental hq0 hq4 ▸ h2q)).resolve_left
      h2c)
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hfund with ⟨hm4, -⟩ | ⟨h4, hsf, hm⟩
  · exfalso; have : (2 : ℤ) ∣ (-(q : ℤ)).fundamentalDiscrPart := Int.natCast_dvd.mpr h2d; omega
  · obtain ⟨m, hm_eq⟩ := Int.dvd_of_emod_eq_zero h4
    rw [hm_eq, Int.mul_ediv_cancel_left m (by decide : (4 : ℤ) ≠ 0)] at hsf hm
    have hDneg : (-(q : ℤ)).fundamentalDiscrPart < 0 := by
      have hmul := Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hq4 hD0
      have hcpos : (0 : ℤ) < ((-(q : ℤ)).conductorPart : ℤ) ^ 2 :=
        sq_pos_of_pos (Nat.cast_pos.mpr (Int.conductorPart_pos hq4 hD0))
      have hqpos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
      nlinarith
    have hmneg : m < 0 := by linarith
    set k : ℕ := m.natAbs
    have hmk : m = -(k : ℤ) := by omega
    have hk_sf : Squarefree k := by simpa [k] using Int.squarefree_natAbs.mpr hsf
    have hk0 : k ≠ 0 := hk_sf.ne_zero
    have hna : (-(q : ℤ)).fundamentalDiscrPart.natAbs = 4 * k := by
      simpa [Int.natAbs_mul, k] using congrArg Int.natAbs hm_eq
    have hfac2 : q.factorization 2 = 2 + k.factorization 2 := by
      rw [hfac, hna, Nat.factorization_mul (by decide) hk0, add_apply,
        show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same]
    have hkle := hk_sf.natFactorization_le_one 2
    rcases hm with hm2 | hm3
    · have := Nat.prime_two.factorization_pos_of_dvd hk0 (by omega : 2 ∣ k)
      have hqf : q.factorization 2 = 3 := by omega
      rw [hqf, mullerLocalFactor_def,
        TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor_of_factorization_two_ge_three_le_four
          (by omega) (by omega)]
      norm_num
    · have hkf : k.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      have hqf : q.factorization 2 = 2 := by omega
      have hcodd : (-(q : ℤ)).conductorPart % 2 = 1 := by
        have : ¬ 2 ∣ (-(q : ℤ)).conductorPart := fun h ↦
          h2c (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hc0⟩)
        omega
      have hq4_eq : q / 4 = (-(q : ℤ)).conductorPart ^ 2 * k := by
        have : q = 4 * ((-(q : ℤ)).conductorPart ^ 2 * k) := by
          conv_lhs => rw [eq_conductorPart_sq_mul_natAbs hq0 hq4, hna]
          ring
        omega
      have hq4mod : (q / 4) % 4 = 1 := by
        rw [hq4_eq, Nat.mul_mod, show k % 4 = 1 by omega, mul_one, Nat.mod_mod, sq, Nat.mul_mod]
        rcases (show (-(q : ℤ)).conductorPart % 4 = 1 ∨ (-(q : ℤ)).conductorPart % 4 = 3 by omega)
          with h | h <;> rw [h]
      rw [hqf, mullerLocalFactor_def,
        TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor_of_factorization_two_eq_two hqf]
      norm_num [hq4mod]

/-- When `M.primeFactors = (-q).conductorPart.primeFactors`, `mullerPartialConst q M` equals the
ambiguous-form Euler product constant. -/
theorem mullerPartialConst_coprime_conductor {q : ℕ} (hq0 : q ≠ 0)
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) {M : ℕ}
    (hM : M.primeFactors = (-(q : ℤ)).conductorPart.primeFactors) :
    mullerPartialConst q M =
      24 * (#(TauCeti.ambiguousReducedForms q) : ℝ) / (q : ℝ) *
        (∏ p ∈ (-(q : ℤ)).conductorPart.primeFactors,
          (1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
        (∏ p ∈ (-(q : ℤ)).fundamentalDiscrPart.natAbs.primeFactors \
            (-(q : ℤ)).conductorPart.primeFactors,
          (1 + 1 / (p : ℝ))⁻¹) := by
  set c := (-(q : ℤ)).conductorPart
  set d0 := (-(q : ℤ)).fundamentalDiscrPart.natAbs
  have hpf_eq := primeFactors_eq_conductor_union_fundamental hq0 hq4
  have hpf_sdiff : q.primeFactors = c.primeFactors ∪ (d0.primeFactors \ c.primeFactors) := by
    rw [hpf_eq, Finset.union_sdiff_self_eq_union]
  have hfactor : mullerPartialFactor q M =
      (TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor q : ℝ) *
        (2 : ℝ) ^ #(q.primeFactors.erase 2) *
        ∏ p ∈ c.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [mullerPartialFactor_def, hM]
    have hsplit : ∀ p ∈ q.primeFactors,
        (if p ∈ c.primeFactors then mullerCoprimeLocalFactor q p
         else mullerLocalFactor p (q.factorization p)) =
          (if p = 2 then (TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor q : ℝ) else 2) *
          (if p ∈ c.primeFactors then (1 - 1 / (p : ℝ)) else 1) := by
      intro p hp
      by_cases hpc : p ∈ c.primeFactors
      · simp only [hpc, ↓reduceIte, mullerCoprimeLocalFactor_def]
        split_ifs with hp2 <;> [subst hp2; rfl]; norm_num
      · simp only [hpc, ↓reduceIte, mul_one]
        by_cases hp2 : p = 2
        · subst hp2; rw [ite_eq_left rfl]
          exact mullerLocalFactor_two_eq_twoTorsionTwoFactor_of_not_dvd_conductor hq0 hq4 hp hpc
        · rw [ite_eq_right hp2]
          have hpd0 := Nat.dvd_of_mem_primeFactors
            ((Finset.mem_union.mp (hpf_eq ▸ hp)).resolve_left hpc)
          have hfac1 : q.factorization p = 1 := by
            rw [factorization_eq_of_not_dvd_conductor hq0 hq4 hp hpc]
            exact factorization_fundamental_odd
              (Int.isFundamentalDiscr_fundamentalDiscrPart (by omega))
              (Nat.prime_of_mem_primeFactors hp) hp2 hpd0
          rw [hfac1, mullerLocalFactor_def]; simp [hp2]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    congr 1
    · by_cases h2q : 2 ∈ q.primeFactors
      · rw [← Finset.mul_prod_erase _ _ h2q, ite_eq_left rfl]
        congr 1
        rw [Finset.prod_congr rfl fun p hp ↦ ite_eq_right (Finset.mem_erase.mp hp).1,
          Finset.prod_const]
      · have hqodd : q % 2 = 1 := by
          by_contra h; exact h2q (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hq0⟩)
        rw [TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor_of_odd hqodd, Nat.cast_one, one_mul,
          Finset.erase_eq_of_notMem h2q,
          Finset.prod_congr rfl fun p hp ↦ ite_eq_right (fun h : p = 2 ↦ h2q (h ▸ hp)),
          Finset.prod_const]
    · have hc_sub : c.primeFactors ⊆ q.primeFactors := by
        rw [hpf_eq]; exact Finset.subset_union_left
      rw [← Finset.prod_filter]; congr 1
      ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hc_sub h
  have hamb : (2 : ℝ) * (#(TauCeti.ambiguousReducedForms q) : ℝ) =
      (TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor q : ℝ) *
        (2 : ℝ) ^ #(q.primeFactors.erase 2) := by
    exact_mod_cast TauCeti.BinaryQuadraticForm.two_mul_card_ambiguousReducedForms hq0 hq4
  have heuler :
      (∏ p ∈ c.primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹) =
      (∏ p ∈ c.primeFactors, (1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
        (∏ p ∈ d0.primeFactors \ c.primeFactors, (1 + 1 / (p : ℝ))⁻¹) := by
    conv_lhs => rw [hpf_sdiff, Finset.prod_union Finset.disjoint_sdiff]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1m : 1 - 1 / (p : ℝ) ≠ 0 := by
      have : 1 / (p : ℝ) < 1 := (div_lt_one hpR).mpr (by linarith); linarith
    have h1p : 1 + 1 / (p : ℝ) ≠ 0 := by positivity
    have hdiff : 1 - 1 / (p : ℝ) ^ 2 = (1 - 1 / (p : ℝ)) * (1 + 1 / (p : ℝ)) := by field_simp; ring
    rw [hdiff, mul_inv]; field_simp
  rw [mullerPartialConst_def, hfactor, ← hamb]
  calc
    12 * (2 * (#(TauCeti.ambiguousReducedForms q) : ℝ) *
        (∏ p ∈ c.primeFactors, (1 - 1 / (p : ℝ))) / (q : ℝ)) *
      ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹
      = 24 * (#(TauCeti.ambiguousReducedForms q) : ℝ) / (q : ℝ) *
        ((∏ p ∈ c.primeFactors, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹)) := by ring
    _ = _ := by rw [heuler, mul_assoc]

private lemma twoTorsionTwoFactor_div_sq_of_odd {q p : ℕ} (hq0 : q ≠ 0) (hp : p.Prime)
    (hp2 : p ≠ 2) (hdvd : p ^ 2 ∣ q) :
    TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor (q / p ^ 2) =
      TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor q := by
  set q' := q / p ^ 2
  have hq : q = p ^ 2 * q' := (Nat.mul_div_cancel' hdvd).symm
  have hq'0 : q' ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hq0 hq
  have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have hp2_mod4 : p ^ 2 % 4 = 1 := by
    rw [sq, Nat.mul_mod]; rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h <;> rw [h]
  have hmod2 : q % 2 = q' % 2 := by
    rw [hq, Nat.mul_mod, show p ^ 2 % 2 = 1 by omega, one_mul, Nat.mod_mod]
  have hfac2 : q.factorization 2 = q'.factorization 2 := by
    rw [hq, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hq'0, add_apply,
      hp.factorization_pow, Finsupp.single_eq_of_ne hp2.symm, zero_add]
  simp only [TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor_def, hmod2, hfac2]
  by_cases hodd : q' % 2 = 1
  · simp [hodd]
  · simp only [hodd, ↓reduceIte]
    by_cases hf2 : q'.factorization 2 = 2
    · simp only [hf2, ↓reduceIte]
      have h4q' : 2 ^ 2 ∣ q' := (Nat.prime_two.pow_dvd_iff_le_factorization hq'0).mpr (by omega)
      obtain ⟨t, ht⟩ := h4q'
      have hqt : q = 4 * (p ^ 2 * t) := by rw [hq, ht]; ring
      have hdiv4 : (q / 4) % 4 = (q' / 4) % 4 := by
        rw [hqt, Nat.mul_div_cancel_left _ (by decide : 0 < 4), ht,
          show (2 : ℕ) ^ 2 = 4 by rfl, Nat.mul_div_cancel_left _ (by decide : 0 < 4),
          Nat.mul_mod, hp2_mod4, one_mul, Nat.mod_mod]
      rw [hdiv4]
    · simp [hf2]

private lemma local_recurrence_at_two {q : ℕ} (hq0 : q ≠ 0)
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1)
    (h2c : 2 ∣ (-(q : ℤ)).conductorPart) :
    let e := q.factorization 2
    (e = 2 → mullerLocalFactor 2 2 = mullerCoprimeLocalFactor q 2 + (1 + 1 / (2 : ℝ))) ∧
    (3 ≤ e → mullerLocalFactor 2 e =
      mullerCoprimeLocalFactor q 2 + mullerLocalFactor 2 (e - 2)) := by
  have hD0 : (-(q : ℤ)) ≠ 0 := by omega
  constructor
  · intro he2
    obtain ⟨c1, hc1⟩ := h2c
    set D₀ := (-(q : ℤ)).fundamentalDiscrPart
    have hDfac : (-(q : ℤ)) = ((-(q : ℤ)).conductorPart : ℤ) ^ 2 * D₀ :=
      Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hq4 hD0
    have hq4_discr : (-((q / 4 : ℕ) : ℤ)) % 4 = 0 ∨ (-((q / 4 : ℕ) : ℤ)) % 4 = 1 := by
      have hsq := (Int.isFundamentalDiscr_fundamentalDiscrPart hD0).isQuadraticDiscr.sq_mul (c1 : ℤ)
      have h4 : (-(q : ℤ)) = 4 * ((c1 : ℤ) ^ 2 * D₀) := by rw [hDfac, hc1]; push_cast; ring
      have h4q : 4 ∣ q := Int.natCast_dvd_natCast.mp ⟨-((c1 : ℤ) ^ 2 * D₀), by push_cast; linarith⟩
      have hq4Z : 4 * ((q / 4 : ℕ) : ℤ) = (q : ℤ) := by exact_mod_cast Nat.mul_div_cancel' h4q
      have hneg : (-((q / 4 : ℕ) : ℤ)) = (c1 : ℤ) ^ 2 * D₀ := by linarith
      rwa [hneg]
    have h4q : 2 ^ 2 ∣ q := (Nat.prime_two.pow_dvd_iff_le_factorization hq0).mpr (by omega)
    have hnot8 : ¬ 2 ^ 3 ∣ q := fun h8 ↦ by
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hq0).mp h8; omega
    have hq4_mod3 : (q / 4) % 4 = 3 := by omega
    rw [mullerLocalFactor_def, mullerCoprimeLocalFactor_two,
      TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor_of_factorization_two_eq_two he2]
    norm_num [hq4_mod3]
  · intro he3
    by_cases he4 : q.factorization 2 ≤ 4
    · rw [mullerCoprimeLocalFactor_two,
        TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor_of_factorization_two_ge_three_le_four
          he3 he4]
      rcases (show q.factorization 2 = 3 ∨ q.factorization 2 = 4 by omega) with h | h <;>
        rw [h] <;> simp [mullerLocalFactor_def] <;> norm_num
    · rw [mullerCoprimeLocalFactor_two,
        TauCeti.BinaryQuadraticForm.twoTorsionTwoFactor_of_five_le_factorization_two (by omega),
        mullerLocalFactor_def, mullerLocalFactor_def]
      simp only [show q.factorization 2 ≠ 0 by omega, show q.factorization 2 ≠ 1 by omega,
        show q.factorization 2 ≠ 2 by omega, show q.factorization 2 - 2 ≠ 0 by omega,
        show q.factorization 2 - 2 ≠ 1 by omega, show q.factorization 2 - 2 ≠ 2 by omega,
        ↓reduceIte]
      rw [Nat.cast_sub (by omega)]; norm_num; ring

/-- Algebraic conductor-descent recurrence for `ModularForm.mullerPartialConst`: for any prime `p`
dividing the conductor `(-q).conductorPart` with `¬ p ∣ M`,
`mullerPartialConst q M = mullerPartialConst q (p * M) +`
`(1 / p ^ 2) * mullerPartialConst (q / p ^ 2) M`. -/
theorem mullerPartialConst_recurrence {q M p : ℕ} (hq0 : q ≠ 0)
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) (hp : p.Prime)
    (hpc : p ∣ (-(q : ℤ)).conductorPart) (hpM : ¬ p ∣ M) :
    mullerPartialConst q M =
      mullerPartialConst q (p * M) + (1 / (p : ℝ) ^ 2) * mullerPartialConst (q / p ^ 2) M := by
  have hM0 : M ≠ 0 := fun h ↦ hpM (h ▸ dvd_zero p)
  have hp2_dvd : p ^ 2 ∣ q := by
    rw [eq_conductorPart_sq_mul_natAbs hq0 hq4]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpc 2) _
  set q' := q / p ^ 2
  have hqq' : q = p ^ 2 * q' := (Nat.mul_div_cancel' hp2_dvd).symm
  have hq'0 : q' ≠ 0 := by intro h; rw [h, mul_zero] at hqq'; exact hq0 hqq'
  have hpq : p ∈ q.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by decide)) hp2_dvd, hq0⟩
  have hpnotM : p ∉ M.primeFactors := fun h ↦ hpM (Nat.dvd_of_mem_primeFactors h)
  have hpf_pM : (p * M).primeFactors = insert p M.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hM0, hp.primeFactors, Finset.singleton_union]
  have he2 : 2 ≤ q.factorization p := (hp.pow_dvd_iff_le_factorization hq0).mp hp2_dvd
  have hfac_q' (r : ℕ) : q'.factorization r =
      if r = p then q.factorization p - 2 else q.factorization r := by
    have hmul : q.factorization r = (p ^ 2).factorization r + q'.factorization r := by
      conv_lhs => rw [hqq']
      rw [Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hq'0, add_apply]
    rw [hp.factorization_pow] at hmul
    split_ifs with hrp
    · subst hrp; rw [Finsupp.single_eq_same] at hmul; omega
    · rw [Finsupp.single_eq_of_ne hrp] at hmul; omega
  have hpf_erase : q'.primeFactors.erase p = q.primeFactors.erase p := by
    ext r; simp only [Finset.mem_erase, Nat.mem_primeFactors, ne_eq]
    refine ⟨fun ⟨hrp, hr, hrd, _⟩ ↦ ⟨hrp, hr, dvd_trans hrd (Nat.div_dvd_of_dvd hp2_dvd), hq0⟩,
      fun ⟨hrp, hr, hrd, _⟩ ↦ ⟨hrp, hr, ?_, hq'0⟩⟩
    exact (((Nat.coprime_primes hr hp).mpr hrp).pow_right 2).dvd_of_dvd_mul_left (hqq' ▸ hrd)
  have hrest_eq : ∀ r ∈ q.primeFactors.erase p,
      (if r ∈ M.primeFactors then mullerCoprimeLocalFactor q' r
       else mullerLocalFactor r (q'.factorization r)) =
      (if r ∈ M.primeFactors then mullerCoprimeLocalFactor q r
       else mullerLocalFactor r (q.factorization r)) := by
    intro r hr
    have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
    rw [hfac_q' r, ite_eq_right hrp]
    split_ifs with hrM
    · by_cases hr2 : r = 2
      · subst hr2
        rw [mullerCoprimeLocalFactor_two, mullerCoprimeLocalFactor_two,
          twoTorsionTwoFactor_div_sq_of_odd hq0 hp hrp.symm hp2_dvd]
      · rw [mullerCoprimeLocalFactor_of_ne_two _ hr2, mullerCoprimeLocalFactor_of_ne_two _ hr2]
    · rfl
  set R_fac : ℝ := ∏ r ∈ q.primeFactors.erase p,
    if r ∈ M.primeFactors then mullerCoprimeLocalFactor q r
    else mullerLocalFactor r (q.factorization r)
  set R_eul : ℝ := ∏ r ∈ q.primeFactors.erase p, (1 + 1 / (r : ℝ))⁻¹
  have hqR : (q : ℝ) = (p : ℝ) ^ 2 * (q' : ℝ) := by exact_mod_cast hqq'
  have hpR_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq'R_ne : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq'0
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h1p_ne : 1 + 1 / (p : ℝ) ≠ 0 := by positivity
  have hscale (A B : ℝ) : (1 / (p : ℝ) ^ 2) * (12 * (A / (q' : ℝ)) * B) = 12 / (q : ℝ) * A * B := by
    rw [hqR]; field_simp
  have hLHS : mullerPartialConst q M =
      12 / (q : ℝ) * R_fac * R_eul *
        (mullerLocalFactor p (q.factorization p) * (1 + 1 / (p : ℝ))⁻¹) := by
    rw [mullerPartialConst_def, mullerPartialFactor_def,
      ← Finset.mul_prod_erase _ _ hpq, ite_eq_right hpnotM, ← Finset.mul_prod_erase _ _ hpq]; ring
  have hRHS1 : mullerPartialConst q (p * M) =
      12 / (q : ℝ) * R_fac * R_eul *
        (mullerCoprimeLocalFactor q p * (1 + 1 / (p : ℝ))⁻¹) := by
    have hprod_pM : (∏ r ∈ q.primeFactors.erase p,
        if r ∈ (p * M).primeFactors then mullerCoprimeLocalFactor q r
        else mullerLocalFactor r (q.factorization r)) = R_fac :=
      Finset.prod_congr rfl fun r hr ↦ by
        simp only [hpf_pM, Finset.mem_insert, (Finset.mem_erase.mp hr).1, false_or]
    rw [mullerPartialConst_def, mullerPartialFactor_def,
      ← Finset.mul_prod_erase _ _ hpq, hprod_pM,
      ite_eq_left (hpf_pM ▸ Finset.mem_insert_self p _), ← Finset.mul_prod_erase _ _ hpq]; ring
  have hlocal :
      mullerLocalFactor p (q.factorization p) * (1 + 1 / (p : ℝ))⁻¹ =
        mullerCoprimeLocalFactor q p * (1 + 1 / (p : ℝ))⁻¹ +
        (if q.factorization p = 2 then 1
         else mullerLocalFactor p (q.factorization p - 2) * (1 + 1 / (p : ℝ))⁻¹) := by
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨h2eq, h3ge⟩ := local_recurrence_at_two hq0 hq4 hpc
      by_cases heq2 : q.factorization 2 = 2
      · rw [ite_eq_left heq2, heq2, h2eq heq2]; push_cast; field_simp
      · rw [ite_eq_right heq2, h3ge (by omega)]; ring
    · by_cases heq2 : q.factorization p = 2
      · rw [ite_eq_left heq2, heq2, mullerLocalFactor_def, mullerCoprimeLocalFactor_of_ne_two _ hp2]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hp2]; field_simp; ring
      · rw [ite_eq_right heq2, mullerLocalFactor_def, mullerLocalFactor_def,
          mullerCoprimeLocalFactor_of_ne_two _ hp2]
        simp only [show q.factorization p ≠ 0 by omega, show q.factorization p - 2 ≠ 0 by omega,
          hp2, ↓reduceIte]
        rw [Nat.cast_sub (by omega)]; norm_num; ring
  have hRHS2 : (1 / (p : ℝ) ^ 2) * mullerPartialConst q' M =
      12 / (q : ℝ) * R_fac * R_eul *
        (if q.factorization p = 2 then 1
         else mullerLocalFactor p (q.factorization p - 2) * (1 + 1 / (p : ℝ))⁻¹) := by
    by_cases heq2 : q.factorization p = 2
    · have hpnotq' : p ∉ q'.primeFactors := fun h ↦ by
        have := hp.factorization_pos_of_dvd hq'0 (Nat.dvd_of_mem_primeFactors h)
        rw [hfac_q' p, ite_eq_left rfl] at this; omega
      have hpf_q' : q'.primeFactors = q.primeFactors.erase p := by
        rw [← Finset.erase_eq_of_notMem hpnotq', hpf_erase]
      rw [ite_eq_left heq2, mullerPartialConst_def, mullerPartialFactor_def, hpf_q',
        Finset.prod_congr rfl hrest_eq, hscale]; ring
    · have hpq' : p ∈ q'.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, (hp.dvd_iff_one_le_factorization hq'0).mpr (by rw [hfac_q' p, ite_eq_left rfl]; omega),
          hq'0⟩
      rw [ite_eq_right heq2, mullerPartialConst_def, mullerPartialFactor_def,
        ← Finset.mul_prod_erase _ _ hpq', ite_eq_right hpnotM, hfac_q' p, ite_eq_left rfl,
        hpf_erase, Finset.prod_congr rfl hrest_eq, ← Finset.mul_prod_erase _ _ hpq', hpf_erase,
        hscale]; ring
  rw [hLHS, hRHS1, hRHS2, ← mul_add, ← hlocal]

end ModularForm
