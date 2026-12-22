module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible

import TauCeti.RingTheory.Polynomial.Factors

/-!
# Factorization of $X^{q^n} - X$ and Gauss's Necklace Enumeration

Over any finite field `K` of cardinality `q = Nat.card K`, the monic irreducible polynomials of
degree dividing `n` (`Polynomial.monicIrreduciblesOfDegree` from
`TauCeti.RingTheory.Polynomial.Monic.Irreducible`) govern the prime decomposition of
`X ^ q ^ n - X`. Applying Möbius inversion to the resulting degree-sum identity yields Gauss's exact
formula, divisibility properties, and sharp quantitative bounds for the number
`monicIrreducibleCount K n` of monic irreducible polynomials of degree `n` over `K`, together with
the enumeration of field-extension primitive generators of any field extension `L / K` with `L`
finite.

## Main declarations

* `Polynomial.monicIrreducibleCount`: the cardinality
  `Nat.card (monicIrreduciblesOfDegree R d)` over any semiring `R`.
* `Polynomial.monicIrreduciblesFinset`: the canonical `Finset R[X]` of monic irreducible polynomials
  of degree `d` over any finite semiring `R` (built on `TauCeti`'s
  `Polynomial.finite_monicIrreduciblesOfDegree`), with `Polynomial.card_monicIrreduciblesFinset`.
* `Polynomial.monic_X_pow_natCard_pow_sub_X`, `Polynomial.separable_X_pow_natCard_pow_sub_X`,
  `Polynomial.squarefree_X_pow_natCard_pow_sub_X`, `Polynomial.natDegree_X_pow_natCard_pow_sub_X`:
  monicity, separability, squarefreeness, and degree `q ^ n` of `X ^ q ^ n - X` for `0 < n`.
* `Polynomial.X_pow_natCard_pow_sub_X_eq_prod`: canonical divisor-grouped factorization
  `X ^ q ^ n - X = ∏ d ∈ n.divisors, ∏ f ∈ monicIrreduciblesFinset K d, f` for `0 < n`.
* `Polynomial.sum_divisors_mul_monicIrreducibleCount`: the divisor-sum degree identity
  `∑ d ∈ n.divisors, d * monicIrreducibleCount K d = Nat.card K ^ n` for `0 < n`.
* `Polynomial.mul_monicIrreducibleCount_eq_sum_moebius_divisors`,
  `Polynomial.mul_monicIrreducibleCount_eq_sum_moebius_antidiagonal`,
  `Polynomial.dvd_sum_moebius_divisors_natCard_pow`: Gauss's Möbius inversion formulas and integer
  divisibility `(n : ℤ) ∣ ∑ d ∈ n.divisors, μ (n / d) * (Nat.card K : ℤ) ^ d`.
* `Polynomial.monicIrreducibleCount_one`, `Polynomial.two_mul_monicIrreducibleCount_two`,
  `Polynomial.monicIrreducibleCount_two`, `Polynomial.prime_mul_monicIrreducibleCount`,
  `Polynomial.monicIrreducibleCount_prime`: exact evaluations in degree `1`, degree `2`, and
  arbitrary prime degree `l`.
* `Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount`,
  `Polynomial.mul_monicIrreducibleCount_le_natCard_pow`,
  `Polynomial.two_mul_monicIrreducibleCount_le_two_mul_natCard_pow`,
  `Polynomial.monicIrreducibleCount_pos`,
  `Polynomial.two_mul_monicIrreducibleCount_eq_natCard_pow_iff`: sharp two-sided bounds
  `q ^ n ≤ 2 * n * N_K(n) ≤ 2 * q ^ n`, positivity `0 < N_K(n)`, and equality characterization
  `2 * n * N_K(n) = q ^ n ↔ q = 2 ∧ n = 2`.
* `FiniteField.natCard_adjoin_simple_eq_top`, `FiniteField.intCast_natCard_adjoin_simple_eq_top`,
  `FiniteField.natCard_adjoin_simple_eq_top_pos`: exact enumeration of primitive field generators
  `{x : L // K⟮x⟯ = ⊤}` of a field extension `L / K` with `L` finite, without redundant finiteness
  assumptions on `K`.

## References

* Emerson León, Julián Pulido, *Combinatorial Relationship Between Finite Fields and Fixed
  Points of Functions Going Up and Down*, arXiv:2111.13745 (2021) (source licensed under CC BY
  4.0).
-/

public section

open scoped ArithmeticFunction.Moebius IntermediateField

namespace Polynomial

/-! ### Monic Irreducible Polynomials of Prescribed Degree -/

section Semiring

variable (R : Type*) [Semiring R]

/-- The number of monic irreducible polynomials of natural degree `d` over `R`, defined via
`Nat.card` on `Polynomial.monicIrreduciblesOfDegree R d` (evaluating to `0` if infinite). -/
noncomputable def monicIrreducibleCount (d : ℕ) : ℕ :=
  Nat.card (monicIrreduciblesOfDegree R d)

/-- Unfolding identity for `Polynomial.monicIrreducibleCount`. -/
theorem monicIrreducibleCount_def (d : ℕ) :
    monicIrreducibleCount R d = Nat.card (monicIrreduciblesOfDegree R d) := by
  rfl

/-- Over any semiring `R`, the count of monic irreducible polynomials of degree `0` vanishes. -/
@[simp]
theorem monicIrreducibleCount_zero : monicIrreducibleCount R 0 = 0 := by
  simp [monicIrreducibleCount, monicIrreduciblesOfDegree_zero]

variable {R} in
/-- The sets `monicIrreduciblesOfDegree R d` for distinct degrees `d` are pairwise disjoint. -/
theorem disjoint_monicIrreduciblesOfDegree {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (monicIrreduciblesOfDegree R d₁) (monicIrreduciblesOfDegree R d₂) :=
  Set.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne ((mem_monicIrreduciblesOfDegree_iff.mp hf₁).2.2.symm.trans
      (mem_monicIrreduciblesOfDegree_iff.mp hf₂).2.2)

/-- The finite set of monic irreducible polynomials of natural degree `d` over a finite semiring
`R`, built from `Polynomial.finite_monicIrreduciblesOfDegree`. -/
noncomputable def monicIrreduciblesFinset [Finite R] (d : ℕ) : Finset R[X] :=
  (finite_monicIrreduciblesOfDegree R d).toFinset

/-- Unfolding identity for `Polynomial.monicIrreduciblesFinset`. -/
theorem monicIrreduciblesFinset_def [Finite R] (d : ℕ) :
    monicIrreduciblesFinset R d = (finite_monicIrreduciblesOfDegree R d).toFinset := by
  rfl

variable {R} in
/-- Membership in `Polynomial.monicIrreduciblesFinset R d` characterizes monic irreducible
polynomials of natural degree `d`. -/
@[simp, grind =]
theorem mem_monicIrreduciblesFinset [Finite R] {d : ℕ} {f : R[X]} :
    f ∈ monicIrreduciblesFinset R d ↔ f.Monic ∧ Irreducible f ∧ f.natDegree = d := by
  simp [monicIrreduciblesFinset]

/-- Coercing `Polynomial.monicIrreduciblesFinset R d` to `Set R[X]` recovers
`Polynomial.monicIrreduciblesOfDegree R d`. -/
@[simp]
theorem coe_monicIrreduciblesFinset [Finite R] (d : ℕ) :
    (monicIrreduciblesFinset R d : Set R[X]) = monicIrreduciblesOfDegree R d :=
  Set.Finite.coe_toFinset (finite_monicIrreduciblesOfDegree R d)

/-- Over any finite semiring `R`, the finset of degree-`0` monic irreducible polynomials is empty.
-/
@[simp]
theorem monicIrreduciblesFinset_zero [Finite R] :
    monicIrreduciblesFinset R 0 = ∅ := by
  ext f
  simp [monicIrreduciblesFinset]

/-- The cardinality of `Polynomial.monicIrreduciblesFinset R d` equals
`Polynomial.monicIrreducibleCount R d`. -/
@[simp]
theorem card_monicIrreduciblesFinset [Finite R] (d : ℕ) :
    (monicIrreduciblesFinset R d).card = monicIrreducibleCount R d := by
  rw [monicIrreduciblesFinset, monicIrreducibleCount, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (finite_monicIrreduciblesOfDegree R d)]

variable {R} in
/-- The finsets `monicIrreduciblesFinset R d` for distinct degrees `d` are pairwise disjoint. -/
theorem disjoint_monicIrreduciblesFinset [Finite R] {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (monicIrreduciblesFinset R d₁) (monicIrreduciblesFinset R d₂) :=
  Finset.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne ((mem_monicIrreduciblesFinset.mp hf₁).2.2.symm.trans
      (mem_monicIrreduciblesFinset.mp hf₂).2.2)

end Semiring

section Witnesses

/-- Positive `[Nontrivial]` witness: `X : ℚ[X]` is a monic irreducible polynomial of degree `1`. -/
theorem X_mem_monicIrreduciblesOfDegree_rat : (X : ℚ[X]) ∈ monicIrreduciblesOfDegree ℚ 1 :=
  mem_monicIrreduciblesOfDegree_iff.mpr ⟨monic_X, irreducible_X, natDegree_X⟩

/-- Negative `[Nontrivial]` witness: `X ^ 2 : ℚ[X]` is monic of degree `2` but reducible, so it
does not lie in `monicIrreduciblesOfDegree ℚ 2`. -/
theorem X_sq_notMem_monicIrreduciblesOfDegree_rat :
    (X ^ 2 : ℚ[X]) ∉ monicIrreduciblesOfDegree ℚ 2 := fun h ↦
  not_irreducible_pow (by decide) (mem_monicIrreduciblesOfDegree_iff.mp h).2.1

/-- Non-vacuity witness: `monicIrreduciblesOfDegree ℚ 1` is nonempty. -/
theorem exists_mem_monicIrreduciblesOfDegree_rat : ∃ f : ℚ[X], f ∈ monicIrreduciblesOfDegree ℚ 1 :=
  ⟨X, X_mem_monicIrreduciblesOfDegree_rat⟩

/-- Non-tautology witness: `monicIrreduciblesOfDegree ℚ 2` does not contain every polynomial in
`ℚ[X]`. -/
theorem exists_notMem_monicIrreduciblesOfDegree_rat :
    ∃ f : ℚ[X], f ∉ monicIrreduciblesOfDegree ℚ 2 :=
  ⟨X ^ 2, X_sq_notMem_monicIrreduciblesOfDegree_rat⟩

end Witnesses

/-! ### Canonical Divisor Factorization of $X^{q^n} - X$ -/

section Factorization

variable (K : Type*) [Field K] [Finite K]

/-- For every `0 < n`, the polynomial `X ^ Nat.card K ^ n - X` over a finite field `K` is monic. -/
theorem monic_X_pow_natCard_pow_sub_X {n : ℕ} (hn : 0 < n) :
    (X ^ Nat.card K ^ n - X : K[X]).Monic :=
  monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Nat.one_lt_pow hn.ne' Finite.one_lt_card)

/-- For every `0 < n`, the polynomial `X ^ Nat.card K ^ n - X` over a finite field `K` has natural
degree `Nat.card K ^ n`. -/
theorem natDegree_X_pow_natCard_pow_sub_X {n : ℕ} (hn : 0 < n) :
    (X ^ Nat.card K ^ n - X : K[X]).natDegree = Nat.card K ^ n :=
  natDegree_X_pow_sub_X (Nat.one_lt_pow hn.ne' Finite.one_lt_card)

/-- For every `0 < n`, the polynomial `X ^ Nat.card K ^ n - X` over a finite field `K` is
separable, as its formal derivative equals `-1`. -/
theorem separable_X_pow_natCard_pow_sub_X {n : ℕ} (hn : 0 < n) :
    (X ^ Nat.card K ^ n - X : K[X]).Separable := by
  have := Fintype.ofFinite K
  obtain ⟨p, _, k, _, hcard⟩ := FiniteField.card' K
  rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
  exact galois_poly_separable p _ (dvd_pow_self p (mul_ne_zero k.ne_zero hn.ne'))

/-- For every `0 < n`, the polynomial `X ^ Nat.card K ^ n - X` over a finite field `K` is
squarefree in `K[X]`. -/
theorem squarefree_X_pow_natCard_pow_sub_X {n : ℕ} (hn : 0 < n) :
    Squarefree (X ^ Nat.card K ^ n - X : K[X]) :=
  (separable_X_pow_natCard_pow_sub_X K hn).squarefree

/-- **Canonical Divisor Factorization of $X^{q^n} - X$**: over any finite field `K` and for any
positive integer `n`, `X ^ Nat.card K ^ n - X` equals the product over all positive divisors
`d ∣ n` of the monic irreducible polynomials of degree `d` in `K[X]`. -/
theorem X_pow_natCard_pow_sub_X_eq_prod {n : ℕ} (hn : 0 < n) :
    (X ^ Nat.card K ^ n - X : K[X]) =
      ∏ d ∈ n.divisors, ∏ f ∈ monicIrreduciblesFinset K d, f := by
  classical
  set P : K[X] := X ^ Nat.card K ^ n - X
  have hsq : Squarefree P := squarefree_X_pow_natCard_pow_sub_X K hn
  have hfin := Factors.finite hsq.ne_zero
  let _ : Fintype P.Factors := Fintype.ofFinite _
  have hassoc : Associated (∏ p : P.Factors, (p : K[X])) P := Factors.associated_prod hsq
  have hmonL : (∏ p : P.Factors, (p : K[X])).Monic :=
    monic_prod_of_monic _ _ fun p _ ↦ p.monic
  have hprod_factors : P = ∏ p : P.Factors, (p : K[X]) :=
    eq_of_monic_of_associated (monic_X_pow_natCard_pow_sub_X K hn) hmonL hassoc.symm
  have hbij : ∏ d ∈ n.divisors, ∏ f ∈ monicIrreduciblesFinset K d, f =
      ∏ f ∈ n.divisors.biUnion (monicIrreduciblesFinset K), f :=
    (Finset.prod_biUnion fun _ _ _ _ hne ↦ disjoint_monicIrreduciblesFinset hne).symm
  rw [hprod_factors, hbij]
  refine Finset.prod_bij (fun (p : P.Factors) _ ↦ (p : K[X])) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p _
    rw [Finset.mem_biUnion]
    refine ⟨(p : K[X]).natDegree, Nat.mem_divisors.mpr
      ⟨p.irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr p.dvd, hn.ne'⟩, ?_⟩
    exact mem_monicIrreduciblesFinset.mpr ⟨p.monic, p.irreducible, rfl⟩
  · intro p₁ _ p₂ _ h
    exact Subtype.ext h
  · intro f hf
    rw [Finset.mem_biUnion] at hf
    obtain ⟨d, hd, hfd⟩ := hf
    obtain ⟨hmon, hirr, hdeg⟩ := mem_monicIrreduciblesFinset.mp hfd
    have hdvd : f ∣ P :=
      hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hdeg ▸ Nat.dvd_of_mem_divisors hd)
    exact ⟨⟨f, hirr, hmon, hdvd⟩, Finset.mem_univ _, rfl⟩

/-- **Degree-Sum Identity for Monic Irreducible Polynomials**: over any finite field `K` of
cardinality `q = Nat.card K` and for any `0 < n`, summing `d * monicIrreducibleCount K d` over all
positive divisors `d` of `n` yields `q ^ n`. -/
theorem sum_divisors_mul_monicIrreducibleCount {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * monicIrreducibleCount K d = Nat.card K ^ n := by
  have hprod := congrArg natDegree (X_pow_natCard_pow_sub_X_eq_prod K hn)
  rw [natDegree_X_pow_natCard_pow_sub_X K hn, natDegree_prod_of_monic _ _ fun d _ ↦
    monic_prod_of_monic _ _ fun f hf ↦ (mem_monicIrreduciblesFinset.mp hf).1] at hprod
  rw [hprod]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [natDegree_prod_of_monic _ _ fun f hf ↦ (mem_monicIrreduciblesFinset.mp hf).1,
    Finset.sum_congr rfl fun f hf ↦ (mem_monicIrreduciblesFinset.mp hf).2.2,
    Finset.sum_const, smul_eq_mul, mul_comm, card_monicIrreduciblesFinset]

end Factorization

/-! ### Gauss's Necklace Formula and Sharp Quantitative Bounds -/

section GaussFormula

private lemma sum_Icc_pow_lt {q m : ℕ} (hq : 2 ≤ q) :
    ∑ k ∈ Finset.Icc 1 m, (q : ℤ) ^ k < (q : ℤ) ^ (m + 1) := by
  induction m with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by simp
    rw [hempty, Finset.sum_empty, zero_add, pow_one]
    omega
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp; omega
    rw [hins, Finset.sum_insert (by simp)]
    have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hpow_pos : (0 : ℤ) < (q : ℤ) ^ (m + 1) := pow_pos (by omega) _
    have h2 : (q : ℤ) ^ (m + 1) * 2 ≤ (q : ℤ) ^ (m + 2) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hq2 hpow_pos.le
    linarith

private lemma sum_properDivisors_pow_lt {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) :
    ∑ d ∈ n.properDivisors, (q : ℤ) ^ d < (q : ℤ) ^ (n - 1) := by
  have hsub : n.properDivisors ⊆ Finset.Icc 1 (n / 2) := by
    intro d hd
    rw [Nat.mem_properDivisors] at hd
    rw [Finset.mem_Icc]
    refine ⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), ?_⟩
    obtain ⟨k, hk⟩ := hd.1
    rcases k with _ | _ | k
    · omega
    · omega
    · exact (Nat.le_div_iff_mul_le two_pos).mpr
        (calc d * 2 ≤ d * (k + 2) := Nat.mul_le_mul_left d (by omega)
          _ = n := hk.symm)
  have h1 : ∑ d ∈ n.properDivisors, (q : ℤ) ^ d ≤ ∑ k ∈ Finset.Icc 1 (n / 2), (q : ℤ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg (by omega) _
  have h2 : ∑ k ∈ Finset.Icc 1 (n / 2), (q : ℤ) ^ k < (q : ℤ) ^ (n / 2 + 1) :=
    sum_Icc_pow_lt hq
  have h3 : (q : ℤ) ^ (n / 2 + 1) ≤ (q : ℤ) ^ (n - 1) :=
    pow_le_pow_right₀ (by omega) (by omega)
  linarith

variable (K : Type*) [Field K] [Finite K]

/-- **Gauss's Möbius Inversion Formula (Antidiagonal Form)**: for every finite field `K` and
positive integer `n`, `(n * monicIrreducibleCount K n : ℤ)` equals
`∑ x ∈ n.divisorsAntidiagonal, μ x.1 * (Nat.card K : ℤ) ^ x.2`. -/
theorem mul_monicIrreducibleCount_eq_sum_moebius_antidiagonal {n : ℕ} (hn : 0 < n) :
    (n * monicIrreducibleCount K n : ℤ) =
      ∑ x ∈ n.divisorsAntidiagonal, μ x.1 * (Nat.card K : ℤ) ^ x.2 := by
  have hinv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (R := ℤ) (f := fun d ↦ (d * monicIrreducibleCount K d : ℤ))
    (g := fun m ↦ (Nat.card K : ℤ) ^ m)
  refine (hinv.mp (fun m hm ↦ ?_) n hn).symm
  exact_mod_cast sum_divisors_mul_monicIrreducibleCount K hm

/-- **Gauss's Möbius Inversion Formula (Divisor Form)**: for every finite field `K` and positive
integer `n`, `(n * monicIrreducibleCount K n : ℤ)` equals
`∑ d ∈ n.divisors, μ (n / d) * (Nat.card K : ℤ) ^ d`. -/
theorem mul_monicIrreducibleCount_eq_sum_moebius_divisors {n : ℕ} (hn : 0 < n) :
    (n * monicIrreducibleCount K n : ℤ) =
      ∑ d ∈ n.divisors, μ (n / d) * (Nat.card K : ℤ) ^ d := by
  rw [mul_monicIrreducibleCount_eq_sum_moebius_antidiagonal K hn,
    Nat.sum_divisorsAntidiagonal' (f := fun a b ↦ μ a * (Nat.card K : ℤ) ^ b)]

/-- For every finite field `K` and positive integer `n`, the integer `n` divides the Möbius sum
`∑ d ∈ n.divisors, μ (n / d) * (Nat.card K : ℤ) ^ d`. -/
theorem dvd_sum_moebius_divisors_natCard_pow {n : ℕ} (hn : 0 < n) :
    (n : ℤ) ∣ ∑ d ∈ n.divisors, μ (n / d) * (Nat.card K : ℤ) ^ d :=
  ⟨monicIrreducibleCount K n, (mul_monicIrreducibleCount_eq_sum_moebius_divisors K hn).symm⟩

/-- Over a finite field `K`, the number of monic linear irreducible polynomials equals
`Nat.card K`. -/
@[simp]
theorem monicIrreducibleCount_one : monicIrreducibleCount K 1 = Nat.card K := by
  simpa using sum_divisors_mul_monicIrreducibleCount K one_pos

/-- For any prime `l` and finite field `K`, `l * monicIrreducibleCount K l` equals
`Nat.card K ^ l - Nat.card K`. -/
theorem prime_mul_monicIrreducibleCount {l : ℕ} (hl : l.Prime) :
    l * monicIrreducibleCount K l = Nat.card K ^ l - Nat.card K := by
  have h := sum_divisors_mul_monicIrreducibleCount K hl.pos
  rw [hl.divisors, Finset.sum_pair hl.one_lt.ne, one_mul, monicIrreducibleCount_one] at h
  omega

/-- For any prime `l` and finite field `K`, the number of monic irreducible polynomials of degree
`l` equals `(Nat.card K ^ l - Nat.card K) / l`. -/
theorem monicIrreducibleCount_prime {l : ℕ} (hl : l.Prime) :
    monicIrreducibleCount K l = (Nat.card K ^ l - Nat.card K) / l := by
  rw [← prime_mul_monicIrreducibleCount K hl, Nat.mul_div_cancel_left _ hl.pos]

/-- Over a finite field `K`, twice the number of monic irreducible quadratics equals
`Nat.card K ^ 2 - Nat.card K`. -/
theorem two_mul_monicIrreducibleCount_two :
    2 * monicIrreducibleCount K 2 = Nat.card K ^ 2 - Nat.card K :=
  prime_mul_monicIrreducibleCount K Nat.prime_two

/-- Over a finite field `K`, the number of monic irreducible quadratics equals
`(Nat.card K ^ 2 - Nat.card K) / 2`. -/
theorem monicIrreducibleCount_two :
    monicIrreducibleCount K 2 = (Nat.card K ^ 2 - Nat.card K) / 2 :=
  monicIrreducibleCount_prime K Nat.prime_two

/-- **Upper Bound on Monic Irreducible Polynomials**: for every finite field `K` and `0 < n`,
`n * monicIrreducibleCount K n ≤ Nat.card K ^ n`. -/
theorem mul_monicIrreducibleCount_le_natCard_pow {n : ℕ} (hn : 0 < n) :
    n * monicIrreducibleCount K n ≤ Nat.card K ^ n := by
  rw [← sum_divisors_mul_monicIrreducibleCount K hn]
  exact Finset.single_le_sum (f := fun d ↦ d * monicIrreducibleCount K d)
    (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')

/-- Scaled upper bound matching `q ^ n ≤ 2 * n * N_K(n) ≤ 2 * q ^ n` for `0 < n`. -/
theorem two_mul_monicIrreducibleCount_le_two_mul_natCard_pow {n : ℕ} (hn : 0 < n) :
    2 * n * monicIrreducibleCount K n ≤ 2 * Nat.card K ^ n := by
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 (mul_monicIrreducibleCount_le_natCard_pow K hn)

/-- For every finite field `K` and degree `n ≥ 3`, the lower bound is strict:
`Nat.card K ^ n < 2 * n * monicIrreducibleCount K n`. -/
theorem natCard_pow_lt_two_mul_monicIrreducibleCount_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Nat.card K ^ n < 2 * n * monicIrreducibleCount K n := by
  set q := Nat.card K
  have hq : 2 ≤ q := Finite.one_lt_card
  have hmoeb := mul_monicIrreducibleCount_eq_sum_moebius_divisors K (by omega : 0 < n)
  rw [← Nat.cons_self_properDivisors (by omega : n ≠ 0), Finset.sum_cons,
    Nat.div_self (by omega : 0 < n), ArithmeticFunction.moebius_apply_one, one_mul] at hmoeb
  have hlow : -∑ d ∈ n.properDivisors, (q : ℤ) ^ d ≤
      ∑ d ∈ n.properDivisors, μ (n / d) * (q : ℤ) ^ d := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hmu : -1 ≤ μ (n / d) := neg_le_of_abs_le ArithmeticFunction.abs_moebius_le_one
    have hpow : (0 : ℤ) ≤ (q : ℤ) ^ d := pow_nonneg (by omega) _
    nlinarith
  have hgeom : ∑ d ∈ n.properDivisors, (q : ℤ) ^ d < (q : ℤ) ^ (n - 1) :=
    sum_properDivisors_pow_lt hq hn
  have h2qn1 : 2 * (q : ℤ) ^ (n - 1) ≤ (q : ℤ) ^ n := by
    have hqn : (q : ℤ) ^ n = (q : ℤ) * (q : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    rw [hqn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (pow_nonneg (by omega) _)
  exact_mod_cast (show (q : ℤ) ^ n < ((2 * n * monicIrreducibleCount K n : ℕ) : ℤ) by
    push_cast; linarith)

/-- **Sharp Lower Bound on Monic Irreducible Polynomials**: for every finite field `K` and positive
integer `n`, `Nat.card K ^ n ≤ 2 * n * monicIrreducibleCount K n`. -/
theorem natCard_pow_le_two_mul_monicIrreducibleCount {n : ℕ} (hn : 0 < n) :
    Nat.card K ^ n ≤ 2 * n * monicIrreducibleCount K n := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [monicIrreducibleCount_one]
  · rcases eq_or_ne n 2 with rfl | hn2
    · have h2 := two_mul_monicIrreducibleCount_two K
      have hmul : 2 * 2 * monicIrreducibleCount K 2 = 2 * (Nat.card K ^ 2 - Nat.card K) := by
        rw [mul_assoc, h2]
      have hsq : Nat.card K * 2 ≤ Nat.card K ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left _ hq
      omega
    · exact (natCard_pow_lt_two_mul_monicIrreducibleCount_of_three_le K (by omega)).le

/-- Over any finite field `K`, there is at least one monic irreducible polynomial of every positive
degree `n`. -/
theorem monicIrreducibleCount_pos {n : ℕ} (hn : 0 < n) :
    0 < monicIrreducibleCount K n := by
  have hpos : 0 < Nat.card K ^ n := pow_pos Nat.card_pos n
  have hle := natCard_pow_le_two_mul_monicIrreducibleCount K hn
  by_contra h0
  have heq : monicIrreducibleCount K n = 0 := by omega
  rw [heq, mul_zero] at hle
  omega

/-- **Sharp Equality Characterization**: for a finite field `K` and `0 < n`, equality
`2 * n * monicIrreducibleCount K n = Nat.card K ^ n` holds if and only if `Nat.card K = 2` and
`n = 2`. -/
theorem two_mul_monicIrreducibleCount_eq_natCard_pow_iff {n : ℕ} (hn : 0 < n) :
    2 * n * monicIrreducibleCount K n = Nat.card K ^ n ↔ Nat.card K = 2 ∧ n = 2 := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  constructor
  · intro heq
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [monicIrreducibleCount_one] at heq; omega
    · rcases eq_or_ne n 2 with rfl | hn2
      · refine ⟨?_, rfl⟩
        have h2 := two_mul_monicIrreducibleCount_two K
        have hmul : 2 * 2 * monicIrreducibleCount K 2 = 2 * (Nat.card K ^ 2 - Nat.card K) := by
          rw [mul_assoc, h2]
        rw [hmul] at heq
        have hle : Nat.card K ≤ Nat.card K ^ 2 := Nat.le_self_pow (by decide) (Nat.card K)
        have h_eq : Nat.card K ^ 2 = 2 * Nat.card K := by omega
        rw [sq] at h_eq
        nlinarith
      · exfalso
        exact (natCard_pow_lt_two_mul_monicIrreducibleCount_of_three_le K (by omega)).ne' heq
  · rintro ⟨hq2, rfl⟩
    have h2 := two_mul_monicIrreducibleCount_two K
    rw [hq2] at h2 ⊢
    omega

end GaussFormula

/-! ### Specializations to Prime Fields `ZMod p` -/

section ZMod

/-- For every prime `p` and positive degree `d`, there is at least one monic irreducible
polynomial of degree `d` over `ZMod p`. -/
theorem one_le_ncard_monicIrreduciblesOfDegree (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d) :
    1 ≤ (monicIrreduciblesOfDegree (ZMod p) d).ncard := by
  have hpos : 0 < monicIrreducibleCount (ZMod p) d := monicIrreducibleCount_pos (ZMod p) hd
  rw [monicIrreducibleCount_def, Nat.card_coe_set_eq] at hpos
  exact hpos

/-- The number of monic irreducible quadratic polynomials over `ZMod p` equals `p * (p - 1) / 2`. -/
theorem ncard_monicIrreduciblesOfDegree_two_zmod (p : ℕ) [Fact p.Prime] :
    (monicIrreduciblesOfDegree (ZMod p) 2).ncard = p * (p - 1) / 2 := by
  have h := monicIrreducibleCount_two (ZMod p)
  rw [monicIrreducibleCount_def, Nat.card_coe_set_eq, Nat.card_zmod] at h
  rw [h]
  have hsq : p ^ 2 - p = p * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, sq]
  rw [hsq]

/-- The number of monic irreducible cubic polynomials over `ZMod p` equals
`p * (p ^ 2 - 1) / 3`. -/
theorem ncard_monicIrreduciblesOfDegree_three_zmod (p : ℕ) [Fact p.Prime] :
    (monicIrreduciblesOfDegree (ZMod p) 3).ncard = p * (p ^ 2 - 1) / 3 := by
  have h := monicIrreducibleCount_prime (ZMod p) Nat.prime_three
  rw [monicIrreducibleCount_def, Nat.card_coe_set_eq, Nat.card_zmod] at h
  rw [h]
  have hcb : p ^ 3 - p = p * (p ^ 2 - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
  rw [hcb]

/-- For every prime `p`, there are at least `2` monic irreducible cubic polynomials over
`ZMod p`. -/
theorem two_le_ncard_monicIrreduciblesOfDegree_three_zmod (p : ℕ) [Fact p.Prime] :
    2 ≤ (monicIrreduciblesOfDegree (ZMod p) 3).ncard := by
  rw [ncard_monicIrreduciblesOfDegree_three_zmod]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hnum : 6 ≤ p * (p ^ 2 - 1) := by
    have hsq : 3 ≤ p ^ 2 - 1 := by
      have : 4 ≤ p ^ 2 := by nlinarith
      omega
    nlinarith
  omega

end ZMod

end Polynomial

/-! ### Enumeration of Field-Extension Primitive Generators -/

namespace FiniteField

open _root_.Polynomial

/-- **Enumeration of Field-Extension Primitive Generators**: for any field extension `L / K` with
`L` finite, the number of primitive generators `{x : L // K⟮x⟯ = ⊤}` equals
`Module.finrank K L * monicIrreducibleCount K (Module.finrank K L)`. -/
theorem natCard_adjoin_simple_eq_top (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] :
    Nat.card {x : L // K⟮x⟯ = ⊤} =
      Module.finrank K L * monicIrreducibleCount K (Module.finrank K L) := by
  classical
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : FiniteDimensional K L := Module.Finite.of_finite
  let _ : Fintype L := Fintype.ofFinite L
  set n := Module.finrank K L
  have hn : 0 < n := Module.finrank_pos
  let S : Finset L := Finset.univ.filter fun x : L ↦ K⟮x⟯ = ⊤
  have hScard : Nat.card {x : L // K⟮x⟯ = ⊤} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hScard, ← card_monicIrreduciblesFinset K n]
  let π : L → K[X] := fun x ↦ minpoly K x
  have hmaps : ∀ x ∈ S, π x ∈ monicIrreduciblesFinset K n := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    exact mem_monicIrreduciblesFinset.mpr
      ⟨minpoly.monic hint, minpoly.irreducible hint,
        (Field.primitive_element_iff_minpoly_natDegree_eq K x).mp hx.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ f ∈ monicIrreduciblesFinset K n,
      (S.filter fun x ↦ π x = f).card = n := by
    intro f hf
    obtain ⟨hmon, hirr, hdeg⟩ := mem_monicIrreduciblesFinset.mp hf
    have hdvd : f ∣ X ^ Nat.card K ^ n - X :=
      hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hdeg ▸ dvd_rfl)
    have hLcard : Fintype.card L = Nat.card K ^ n := by
      rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K) (V := L)]
    have hsplits_big : ((X ^ Nat.card K ^ n - X : K[X]).map (algebraMap K L)).Splits := by
      rw [← hLcard]
      exact (FiniteField.isSplittingField_sub L K).splits
    have hne_big : ((X ^ Nat.card K ^ n - X : K[X]).map (algebraMap K L)) ≠ 0 :=
      Polynomial.map_ne_zero (X_pow_sub_X_ne_zero (Nat.one_lt_pow hn.ne' Finite.one_lt_card))
    have hsplits_f : (f.map (algebraMap K L)).Splits :=
      hsplits_big.of_dvd hne_big (Polynomial.map_dvd _ hdvd)
    have hsep_f : f.Separable :=
      (separable_X_pow_natCard_pow_sub_X K hn).of_dvd hdvd
    have hfib_eq : S.filter (fun x ↦ π x = f) = (f.rootSet L).toFinset := by
      ext x
      simp only [S, π, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        mem_rootSet_of_ne hirr.ne_zero]
      constructor
      · rintro ⟨_, hmin⟩
        rw [← hmin, minpoly.aeval]
      · intro haeval
        have hmin : minpoly K x = f :=
          (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
        exact ⟨(Field.primitive_element_iff_minpoly_natDegree_eq K x).mpr (hmin.symm ▸ hdeg), hmin⟩
    rw [hfib_eq, Set.toFinset_card, card_rootSet_eq_natDegree hsep_f hsplits_f, hdeg]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Möbius Formula for Field-Extension Primitive Generators**: for any field extension `L / K`
with `L` finite, `(Nat.card {x : L // K⟮x⟯ = ⊤} : ℤ)` equals
`∑ d ∈ (Module.finrank K L).divisors, μ (Module.finrank K L / d) * (Nat.card K : ℤ) ^ d`. -/
theorem intCast_natCard_adjoin_simple_eq_top
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] :
    (Nat.card {x : L // K⟮x⟯ = ⊤} : ℤ) =
      ∑ d ∈ (Module.finrank K L).divisors,
        μ (Module.finrank K L / d) * (Nat.card K : ℤ) ^ d := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : FiniteDimensional K L := Module.Finite.of_finite
  rw [natCard_adjoin_simple_eq_top K L, Nat.cast_mul,
    mul_monicIrreducibleCount_eq_sum_moebius_divisors K Module.finrank_pos]

/-- Every field extension `L / K` with `L` finite admits a positive number of primitive field
generators. -/
theorem natCard_adjoin_simple_eq_top_pos
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] :
    0 < Nat.card {x : L // K⟮x⟯ = ⊤} := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : FiniteDimensional K L := Module.Finite.of_finite
  rw [natCard_adjoin_simple_eq_top K L]
  exact Nat.mul_pos Module.finrank_pos (monicIrreducibleCount_pos K Module.finrank_pos)

end FiniteField
