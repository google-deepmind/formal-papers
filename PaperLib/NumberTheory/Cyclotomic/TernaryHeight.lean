module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Polynomial Coefficient Ranges, Heights, Diameters, and Ternary Inclusion-Exclusion Polynomials

This module introduces general coefficient-range invariants (`Polynomial.coeffSet`,
`Polynomial.coeffMax`, `Polynomial.coeffMin`, `Polynomial.coeffDiameter`,
`Polynomial.coeffHeight`), specializes them to cyclotomic polynomials
(`Polynomial.cyclotomicHeight`, `Polynomial.cyclotomicDiameter`), defines the ternary
inclusion-exclusion polynomial `Polynomial.inclusionExclusionTernary` ($Q_{\{p,q,r\}}$) for
integers $p, q, r$, proves its foundational product, degree, palindromicity, and linear height
bounds, and records the Bachman–Bao–Wu conjecture (`Polynomial.TernaryCyclotomicHeightConjecture`)
on realized heights below $M(p) = \max_{q, r} A(pqr)$.

## Main declarations

- `Polynomial.coeffSet`, `Polynomial.coeffMax`, `Polynomial.coeffMin`,
  `Polynomial.coeffDiameter`, `Polynomial.coeffHeight`: finite coefficient value sets, extrema,
  diameters, and $\ell^\infty$ heights of polynomials.
- `Polynomial.cyclotomicHeight`, `Polynomial.cyclotomicDiameter`: cyclotomic height $A(n)$ and
  diameter $D(n)$.
- `Polynomial.inclusionExclusionTernary`: the ternary inclusion-exclusion polynomial
  $Q_{\{p,q,r\}}(X) = \prod_{1 < d_p \mid p} \prod_{1 < d_q \mid q} \prod_{1 < d_r \mid r}
  \Phi_{d_p d_q d_r}(X)$.
- `Polynomial.inclusionExclusionTernary_prime`, `Polynomial.inclusionExclusionTernary_mul_eq`,
  `Polynomial.natDegree_inclusionExclusionTernary`,
  `Polynomial.coeff_zero_inclusionExclusionTernary`,
  `Polynomial.reverse_inclusionExclusionTernary`,
  `Polynomial.coeffHeight_inclusionExclusionTernary_le`: prime specialization to $\Phi_{pqr}$,
  defining rational identity, degree $(p - 1)(q - 1)(r - 1)$, constant term $1$, palindromicity,
  and the linear height bound $A(\{p,q,r\}) \le 2p$.
- `Polynomial.ternaryCyclotomicMaxHeight`, `Polynomial.TernaryCyclotomicHeightConjecture`:
  maximal ternary height $M(p)$ for an odd prime $p$ and the Bachman–Bao–Wu height-spectrum
  conjecture (2025).

## References

* Gennady Bachman, *On Heights and Diameters of Ternary Cyclotomic and Inclusion-Exclusion
  Polynomials*, arXiv:2602.07727 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open Finset

section CoeffInvariants

/-- The finite set of coefficients `f.coeff m` for `0 ≤ m ≤ f.natDegree`. -/
def coeffSet {R : Type*} [Semiring R] [DecidableEq R] (f : R[X]) : Finset R :=
  (Finset.range (f.natDegree + 1)).image f.coeff

theorem coeffSet_def {R : Type*} [Semiring R] [DecidableEq R] (f : R[X]) :
    f.coeffSet = (Finset.range (f.natDegree + 1)).image f.coeff := by
  rfl

/-- The coefficient set `f.coeffSet` is nonempty for any polynomial `f`. -/
theorem coeffSet_nonempty {R : Type*} [Semiring R] [DecidableEq R] (f : R[X]) :
    f.coeffSet.Nonempty := by
  rw [coeffSet_def]
  exact ⟨f.coeff 0, Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.succ_pos _))⟩

theorem mem_coeffSet {R : Type*} [Semiring R] [DecidableEq R] {f : R[X]} {c : R} :
    c ∈ f.coeffSet ↔ ∃ m ≤ f.natDegree, f.coeff m = c := by
  simp [coeffSet_def]

/-- Every coefficient at degree `m ≤ f.natDegree` lies in `f.coeffSet`. -/
theorem coeff_mem_coeffSet {R : Type*} [Semiring R] [DecidableEq R] {f : R[X]} {m : ℕ}
    (hm : m ≤ f.natDegree) : f.coeff m ∈ f.coeffSet :=
  mem_coeffSet.2 ⟨m, hm, rfl⟩

/-- Every nonzero coefficient of `f` lies in `f.coeffSet`. -/
theorem coeff_mem_coeffSet_of_ne_zero {R : Type*} [Semiring R] [DecidableEq R] {f : R[X]}
    {m : ℕ} (hm : f.coeff m ≠ 0) : f.coeff m ∈ f.coeffSet :=
  coeff_mem_coeffSet (le_natDegree_of_ne_zero hm)

@[simp]
theorem coeffSet_zero {R : Type*} [Semiring R] [DecidableEq R] :
    (0 : R[X]).coeffSet = {0} := by
  ext c
  simp [mem_coeffSet, eq_comm]

/-- Negating a polynomial over a ring negates every element of its coefficient set. -/
theorem coeffSet_neg {R : Type*} [Ring R] [DecidableEq R] (f : R[X]) :
    (-f).coeffSet = f.coeffSet.image (-·) := by
  ext c
  simp [mem_coeffSet]

/-- Reversing a polynomial preserves its coefficient set whenever `f = 0` or `f.coeff 0 ≠ 0`. -/
theorem coeffSet_reverse {R : Type*} [Semiring R] [DecidableEq R] {f : R[X]}
    (hf : f = 0 ∨ f.coeff 0 ≠ 0) : f.reverse.coeffSet = f.coeffSet := by
  rcases hf with rfl | h0
  · simp
  have htr : f.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.2 (Or.inr h0)
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, htr, Nat.sub_zero]
  ext c
  simp only [mem_coeffSet, hdeg, coeff_reverse]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨revAt f.natDegree m, ?_, rfl⟩
    rw [revAt_le hm]
    exact Nat.sub_le _ _
  · rintro ⟨m, hm, rfl⟩
    refine ⟨revAt f.natDegree m, ?_, ?_⟩
    · rw [revAt_le hm]
      exact Nat.sub_le _ _
    · rw [revAt_invol]

/-- The maximum coefficient `max_{0 ≤ m ≤ deg f} a_m` of a polynomial over an ordered semiring. -/
def coeffMax {R : Type*} [Semiring R] [LinearOrder R] (f : R[X]) : R :=
  f.coeffSet.max' f.coeffSet_nonempty

/-- The minimum coefficient `min_{0 ≤ m ≤ deg f} a_m` of a polynomial over an ordered semiring. -/
def coeffMin {R : Type*} [Semiring R] [LinearOrder R] (f : R[X]) : R :=
  f.coeffSet.min' f.coeffSet_nonempty

theorem coeffMax_def {R : Type*} [Semiring R] [LinearOrder R] (f : R[X]) :
    f.coeffMax = f.coeffSet.max' f.coeffSet_nonempty := by
  rfl

theorem coeffMin_def {R : Type*} [Semiring R] [LinearOrder R] (f : R[X]) :
    f.coeffMin = f.coeffSet.min' f.coeffSet_nonempty := by
  rfl

/-- The maximum coefficient `f.coeffMax` belongs to `f.coeffSet`. -/
theorem coeffMax_mem {R : Type*} [Semiring R] [LinearOrder R] (f : R[X]) :
    f.coeffMax ∈ f.coeffSet :=
  Finset.max'_mem _ _

/-- The minimum coefficient `f.coeffMin` belongs to `f.coeffSet`. -/
theorem coeffMin_mem {R : Type*} [Semiring R] [LinearOrder R] (f : R[X]) :
    f.coeffMin ∈ f.coeffSet :=
  Finset.min'_mem _ _

/-- Every member of `f.coeffSet` is bounded above by `f.coeffMax`. -/
theorem le_coeffMax_of_mem {R : Type*} [Semiring R] [LinearOrder R] {f : R[X]} {c : R}
    (hc : c ∈ f.coeffSet) : c ≤ f.coeffMax :=
  Finset.le_max' _ _ hc

/-- Every member of `f.coeffSet` is bounded below by `f.coeffMin`. -/
theorem coeffMin_le_of_mem {R : Type*} [Semiring R] [LinearOrder R] {f : R[X]} {c : R}
    (hc : c ∈ f.coeffSet) : f.coeffMin ≤ c :=
  Finset.min'_le _ _ hc

/-- Every coefficient `f.coeff m` for `m ≤ f.natDegree` is at most `f.coeffMax`. -/
theorem coeff_le_coeffMax {R : Type*} [Semiring R] [LinearOrder R] {f : R[X]} {m : ℕ}
    (hm : m ≤ f.natDegree) : f.coeff m ≤ f.coeffMax :=
  le_coeffMax_of_mem (coeff_mem_coeffSet hm)

/-- Every coefficient `f.coeff m` for `m ≤ f.natDegree` is at least `f.coeffMin`. -/
theorem coeffMin_le_coeff {R : Type*} [Semiring R] [LinearOrder R] {f : R[X]} {m : ℕ}
    (hm : m ≤ f.natDegree) : f.coeffMin ≤ f.coeff m :=
  coeffMin_le_of_mem (coeff_mem_coeffSet hm)

/-- The minimum coefficient is at most the maximum coefficient. -/
theorem coeffMin_le_coeffMax {R : Type*} [Semiring R] [LinearOrder R] (f : R[X]) :
    f.coeffMin ≤ f.coeffMax :=
  coeffMin_le_of_mem (coeffMax_mem f)

theorem coeffMax_le_iff {R : Type*} [Semiring R] [LinearOrder R] {f : R[X]} {b : R} :
    f.coeffMax ≤ b ↔ ∀ c ∈ f.coeffSet, c ≤ b :=
  Finset.max'_le_iff _ _

theorem le_coeffMin_iff {R : Type*} [Semiring R] [LinearOrder R] {f : R[X]} {b : R} :
    b ≤ f.coeffMin ↔ ∀ c ∈ f.coeffSet, b ≤ c :=
  Finset.le_min'_iff _ _

/-- For an ordered ring `R`, the maximum coefficient of `-f` equals `-f.coeffMin`. -/
theorem coeffMax_neg {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    (f : R[X]) : (-f).coeffMax = -f.coeffMin := by
  apply le_antisymm
  · rw [coeffMax_le_iff]
    intro c hc
    rw [coeffSet_neg, Finset.mem_image] at hc
    rcases hc with ⟨d, hd, rfl⟩
    exact neg_le_neg (coeffMin_le_of_mem hd)
  · have hmem : -f.coeffMin ∈ (-f).coeffSet := by
      rw [coeffSet_neg]
      exact Finset.mem_image_of_mem _ (coeffMin_mem f)
    exact le_coeffMax_of_mem hmem

/-- For an ordered ring `R`, the minimum coefficient of `-f` equals `-f.coeffMax`. -/
theorem coeffMin_neg {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    (f : R[X]) : (-f).coeffMin = -f.coeffMax := by
  have h := coeffMax_neg (-f)
  rw [neg_neg] at h
  exact (neg_eq_iff_eq_neg.2 h).symm

/-- Reversing `f` preserves `coeffMax` when `f = 0` or `f.coeff 0 ≠ 0`. -/
theorem coeffMax_reverse {R : Type*} [Semiring R] [LinearOrder R] {f : R[X]}
    (hf : f = 0 ∨ f.coeff 0 ≠ 0) : f.reverse.coeffMax = f.coeffMax := by
  simp only [coeffMax_def, coeffSet_reverse hf]

/-- Reversing `f` preserves `coeffMin` when `f = 0` or `f.coeff 0 ≠ 0`. -/
theorem coeffMin_reverse {R : Type*} [Semiring R] [LinearOrder R] {f : R[X]}
    (hf : f = 0 ∨ f.coeff 0 ≠ 0) : f.reverse.coeffMin = f.coeffMin := by
  simp only [coeffMin_def, coeffSet_reverse hf]

/-- The coefficient diameter `coeffMax f - coeffMin f` of a polynomial over an ordered ring. -/
def coeffDiameter {R : Type*} [Ring R] [LinearOrder R] (f : R[X]) : R :=
  f.coeffMax - f.coeffMin

theorem coeffDiameter_def {R : Type*} [Ring R] [LinearOrder R] (f : R[X]) :
    f.coeffDiameter = f.coeffMax - f.coeffMin := by
  rfl

/-- The coefficient diameter `f.coeffDiameter` is nonnegative over an ordered ring. -/
theorem coeffDiameter_nonneg {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    (f : R[X]) : 0 ≤ f.coeffDiameter :=
  sub_nonneg.2 (coeffMin_le_coeffMax f)

/-- Negating a polynomial over an ordered ring preserves its coefficient diameter. -/
theorem coeffDiameter_neg {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    (f : R[X]) : (-f).coeffDiameter = f.coeffDiameter := by
  rw [coeffDiameter_def, coeffDiameter_def, coeffMax_neg, coeffMin_neg]
  abel

/-- Reversing a polynomial preserves its coefficient diameter whenever `f = 0` or
`f.coeff 0 ≠ 0`. -/
theorem coeffDiameter_reverse {R : Type*} [Ring R] [LinearOrder R] {f : R[X]}
    (hf : f = 0 ∨ f.coeff 0 ≠ 0) : f.reverse.coeffDiameter = f.coeffDiameter := by
  rw [coeffDiameter_def, coeffDiameter_def, coeffMax_reverse hf, coeffMin_reverse hf]

/-- The height `max_m |a_m|` of an integer polynomial. -/
def coeffHeight (f : ℤ[X]) : ℕ :=
  (Finset.range (f.natDegree + 1)).sup fun m ↦ (f.coeff m).natAbs

theorem coeffHeight_def (f : ℤ[X]) :
    f.coeffHeight = (Finset.range (f.natDegree + 1)).sup fun m ↦ (f.coeff m).natAbs := by
  rfl

/-- Every coefficient of `f : ℤ[X]` has absolute value at most `f.coeffHeight`. -/
theorem natAbs_coeff_le_coeffHeight (f : ℤ[X]) (m : ℕ) :
    (f.coeff m).natAbs ≤ f.coeffHeight := by
  by_cases hm : m ≤ f.natDegree
  · exact Finset.le_sup (f := fun k ↦ (f.coeff k).natAbs)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hm), Int.natAbs_zero]
    exact Nat.zero_le _

theorem coeffHeight_le_iff {f : ℤ[X]} {b : ℕ} :
    f.coeffHeight ≤ b ↔ ∀ m ≤ f.natDegree, (f.coeff m).natAbs ≤ b := by
  simp [coeffHeight_def, Finset.sup_le_iff]

/-- Some index `m ≤ f.natDegree` attains `(f.coeff m).natAbs = f.coeffHeight`. -/
theorem exists_natAbs_coeff_eq_coeffHeight (f : ℤ[X]) :
    ∃ m ≤ f.natDegree, (f.coeff m).natAbs = f.coeffHeight := by
  have hne : (Finset.range (f.natDegree + 1)).Nonempty :=
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  obtain ⟨m, hm, hmax⟩ :=
    Finset.exists_mem_eq_sup (Finset.range (f.natDegree + 1)) hne fun k ↦ (f.coeff k).natAbs
  exact ⟨m, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm), hmax.symm⟩

/-- Expresses `f.coeffHeight` as `max f.coeffMax (-f.coeffMin)`. -/
theorem coeffHeight_eq_max_coeffMax_neg_coeffMin (f : ℤ[X]) :
    (f.coeffHeight : ℤ) = max f.coeffMax (-f.coeffMin) := by
  apply le_antisymm
  · obtain ⟨m, hm, hmq⟩ := exists_natAbs_coeff_eq_coeffHeight f
    have hmax : f.coeff m ≤ f.coeffMax := coeff_le_coeffMax hm
    have hmin : f.coeffMin ≤ f.coeff m := coeffMin_le_coeff hm
    omega
  · rw [max_le_iff]
    constructor
    · obtain ⟨m, _, hm⟩ := mem_coeffSet.1 (coeffMax_mem f)
      rw [← hm]
      have hle := natAbs_coeff_le_coeffHeight f m
      omega
    · obtain ⟨m, _, hm⟩ := mem_coeffSet.1 (coeffMin_mem f)
      rw [← hm]
      have hle := natAbs_coeff_le_coeffHeight f m
      omega

@[simp]
theorem coeffHeight_zero : (0 : ℤ[X]).coeffHeight = 0 := by
  simp [coeffHeight_def]

@[simp]
theorem coeffHeight_neg (f : ℤ[X]) : (-f).coeffHeight = f.coeffHeight := by
  simp [coeffHeight_def]

/-- Reversing `f : ℤ[X]` preserves its height when `f = 0` or `f.coeff 0 ≠ 0`. -/
theorem coeffHeight_reverse {f : ℤ[X]} (hf : f = 0 ∨ f.coeff 0 ≠ 0) :
    f.reverse.coeffHeight = f.coeffHeight := by
  apply Int.ofNat.inj
  change (f.reverse.coeffHeight : ℤ) = (f.coeffHeight : ℤ)
  rw [coeffHeight_eq_max_coeffMax_neg_coeffMin, coeffHeight_eq_max_coeffMax_neg_coeffMin,
    coeffMax_reverse hf, coeffMin_reverse hf]

/-- The height $A(n) = \max_m \lvert a_m \rvert$ of the $n$-th cyclotomic polynomial $\Phi_n$. -/
noncomputable def cyclotomicHeight (n : ℕ) : ℕ :=
  (cyclotomic n ℤ).coeffHeight

/-- The diameter $D(n) = A^+(n) - A^-(n)$ of the $n$-th cyclotomic polynomial $\Phi_n$. -/
noncomputable def cyclotomicDiameter (n : ℕ) : ℕ :=
  (cyclotomic n ℤ).coeffDiameter.toNat

theorem cyclotomicHeight_def (n : ℕ) :
    cyclotomicHeight n = (cyclotomic n ℤ).coeffHeight := by
  rfl

theorem cyclotomicDiameter_def (n : ℕ) :
    cyclotomicDiameter n = (cyclotomic n ℤ).coeffDiameter.toNat := by
  rfl

@[simp]
theorem natCast_cyclotomicDiameter (n : ℕ) :
    (cyclotomicDiameter n : ℤ) = (cyclotomic n ℤ).coeffDiameter := by
  rw [cyclotomicDiameter_def, Int.toNat_of_nonneg (coeffDiameter_nonneg _)]

/-- Every cyclotomic polynomial $\Phi_n$ ($n \in \mathbb{N}$) has height at least $1$. -/
theorem one_le_cyclotomicHeight (n : ℕ) : 1 ≤ cyclotomicHeight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 := natAbs_coeff_le_coeffHeight (cyclotomic 0 ℤ) 0
    simpa [cyclotomicHeight_def] using h0
  · rcases eq_or_ne n 1 with rfl | hn1
    · have h0 := natAbs_coeff_le_coeffHeight (cyclotomic 1 ℤ) 0
      simpa [cyclotomicHeight_def] using h0
    · have h1 : 1 < n := lt_of_le_of_ne (Nat.pos_of_ne_zero hn) hn1.symm
      have h0 := natAbs_coeff_le_coeffHeight (cyclotomic n ℤ) 0
      rw [cyclotomic_coeff_zero ℤ h1] at h0
      exact h0

end CoeffInvariants

section InclusionExclusionTernary

/-- The ternary inclusion-exclusion polynomial $Q_{\{p,q,r\}}(X)$ defined over any commutative
ring $R$ by $\prod_{1 < d_p \mid p} \prod_{1 < d_q \mid q} \prod_{1 < d_r \mid r}
\Phi_{d_p d_q d_r}(X)$. When $p, q, r \ge 1$ are pairwise coprime, it equals
$\frac{(X^{pqr} - 1)(X^p - 1)(X^q - 1)(X^r - 1)}{(X^{pq} - 1)(X^{qr} - 1)(X^{rp} - 1)(X - 1)}$,
and when $p, q, r$ are distinct primes it reduces to $\Phi_{pqr}(X)$. -/
noncomputable def inclusionExclusionTernary (p q r : ℕ) (R : Type*) [CommRing R] : R[X] :=
  ∏ dp ∈ p.divisors.erase 1, ∏ dq ∈ q.divisors.erase 1, ∏ dr ∈ r.divisors.erase 1,
    cyclotomic (dp * dq * dr) R

theorem inclusionExclusionTernary_def (p q r : ℕ) (R : Type*) [CommRing R] :
    inclusionExclusionTernary p q r R =
      ∏ dp ∈ p.divisors.erase 1, ∏ dq ∈ q.divisors.erase 1, ∏ dr ∈ r.divisors.erase 1,
        cyclotomic (dp * dq * dr) R := by
  rfl

@[simp]
theorem map_inclusionExclusionTernary (p q r : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) :
    map f (inclusionExclusionTernary p q r R) = inclusionExclusionTernary p q r S := by
  simp [inclusionExclusionTernary_def, Polynomial.map_prod]

/-- The ternary inclusion-exclusion polynomial `inclusionExclusionTernary p q r R` is monic. -/
theorem inclusionExclusionTernary_monic (p q r : ℕ) (R : Type*) [CommRing R] :
    (inclusionExclusionTernary p q r R).Monic := by
  rw [inclusionExclusionTernary_def]
  exact monic_prod_of_monic _ _ fun _ _ ↦
    monic_prod_of_monic _ _ fun _ _ ↦
      monic_prod_of_monic _ _ fun _ _ ↦ cyclotomic.monic _ _

/-- Over a nontrivial commutative ring `R`, `inclusionExclusionTernary p q r R` is nonzero. -/
theorem inclusionExclusionTernary_ne_zero (p q r : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    inclusionExclusionTernary p q r R ≠ 0 :=
  (inclusionExclusionTernary_monic p q r R).ne_zero

/-- Swapping the first two parameters leaves `inclusionExclusionTernary` unchanged. -/
theorem inclusionExclusionTernary_swap_left (p q r : ℕ) (R : Type*) [CommRing R] :
    inclusionExclusionTernary p q r R = inclusionExclusionTernary q p r R := by
  rw [inclusionExclusionTernary_def, inclusionExclusionTernary_def, Finset.prod_comm]
  refine Finset.prod_congr rfl fun dq _ ↦ Finset.prod_congr rfl fun dp _ ↦
    Finset.prod_congr rfl fun dr _ ↦ ?_
  rw [mul_comm dq dp]

/-- Swapping the last two parameters leaves `inclusionExclusionTernary` unchanged. -/
theorem inclusionExclusionTernary_swap_right (p q r : ℕ) (R : Type*) [CommRing R] :
    inclusionExclusionTernary p q r R = inclusionExclusionTernary p r q R := by
  rw [inclusionExclusionTernary_def, inclusionExclusionTernary_def]
  refine Finset.prod_congr rfl fun dp _ ↦ ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun dr _ ↦ Finset.prod_congr rfl fun dq _ ↦ ?_
  rw [mul_right_comm]

/-- When $p, q, r$ are primes, $Q_{\{p,q,r\}}(X)$ reduces to the cyclotomic polynomial
$\Phi_{pqr}(X)$. -/
theorem inclusionExclusionTernary_prime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (R : Type*) [CommRing R] :
    inclusionExclusionTernary p q r R = cyclotomic (p * q * r) R := by
  rw [inclusionExclusionTernary_def, hp.divisors, hq.divisors, hr.divisors,
    Finset.erase_insert (Finset.mem_singleton.not.2 hp.ne_one.symm),
    Finset.erase_insert (Finset.mem_singleton.not.2 hq.ne_one.symm),
    Finset.erase_insert (Finset.mem_singleton.not.2 hr.ne_one.symm)]
  simp

private theorem prod_divisors_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ d ∈ (a * b).divisors, f d) =
      ∏ da ∈ a.divisors, ∏ db ∈ b.divisors, f (da * db) := by
  rw [← Finset.prod_product']
  refine Finset.prod_nbij' (fun d ↦ (d.gcd a, d.gcd b)) (fun ab ↦ ab.1 * ab.2)
    (fun d hd ↦ ?_) (fun ab hab' ↦ ?_) (fun d hd ↦ ?_) (fun ab hab' ↦ ?_) (fun d hd ↦ ?_)
  · simp only [Finset.mem_product, Nat.mem_divisors] at hd ⊢
    exact ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩
  · simp only [Finset.mem_product, Nat.mem_divisors] at hab' ⊢
    exact ⟨mul_dvd_mul hab'.1.1 hab'.2.1, mul_ne_zero hab'.1.2 hab'.2.2⟩
  · exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).2 (Nat.mem_divisors.1 hd).1
  · simp only [Finset.mem_product, Nat.mem_divisors] at hab'
    ext1 <;> dsimp
    · rw [mul_comm ab.1 ab.2,
        Nat.Coprime.gcd_mul_left_cancel ab.1 (hab.coprime_dvd_right hab'.2.1).symm,
        Nat.gcd_eq_left hab'.1.1]
    · rw [Nat.Coprime.gcd_mul_left_cancel ab.2 (hab.symm.coprime_dvd_right hab'.1.1).symm,
        Nat.gcd_eq_left hab'.2.1]
  · dsimp only
    rw [(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).2 (Nat.mem_divisors.1 hd).1]

private theorem prod_divisors_triple_coprime {p q r : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ d ∈ (p * q * r).divisors, f d) =
      ∏ dp ∈ p.divisors, ∏ dq ∈ q.divisors, ∏ dr ∈ r.divisors, f (dp * dq * dr) := by
  rw [prod_divisors_mul_coprime (mul_ne_zero hp hq) hr (hrp.symm.mul_left hqr),
    prod_divisors_mul_coprime hp hq hpq fun dpq ↦ ∏ dr ∈ r.divisors, f (dpq * dr)]

private theorem prod_divisors_split {n : ℕ} (hn : n ≠ 0) {M : Type*} [CommMonoid M]
    (f : ℕ → M) :
    (∏ d ∈ n.divisors, f d) = f 1 * ∏ d ∈ n.divisors.erase 1, f d := by
  rw [← Finset.prod_erase_mul n.divisors f (Nat.one_mem_divisors.2 hn), mul_comm]

/-- For pairwise coprime positive integers $p, q, r$ and any commutative ring $R$,
$Q_{\{p,q,r\}}(X)(X^{pq}-1)(X^{qr}-1)(X^{rp}-1)(X-1) = (X^{pqr}-1)(X^p-1)(X^q-1)(X^r-1)$. -/
theorem inclusionExclusionTernary_mul_eq {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    (R : Type*) [CommRing R] :
    inclusionExclusionTernary p q r R * (X ^ (p * q) - 1) * (X ^ (q * r) - 1) *
        (X ^ (r * p) - 1) * (X - 1) =
      (X ^ (p * q * r) - 1) * (X ^ p - 1) * (X ^ q - 1) * (X ^ r - 1) := by
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : q ≠ 0 := hq.ne'
  have hr0 : r ≠ 0 := hr.ne'
  rw [← prod_cyclotomic_eq_X_pow_sub_one (mul_pos hp hq) R,
    ← prod_cyclotomic_eq_X_pow_sub_one (mul_pos hq hr) R,
    ← prod_cyclotomic_eq_X_pow_sub_one (mul_pos hr hp) R,
    ← cyclotomic_one R,
    ← prod_cyclotomic_eq_X_pow_sub_one (mul_pos (mul_pos hp hq) hr) R,
    ← prod_cyclotomic_eq_X_pow_sub_one hp R,
    ← prod_cyclotomic_eq_X_pow_sub_one hq R,
    ← prod_cyclotomic_eq_X_pow_sub_one hr R]
  rw [prod_divisors_triple_coprime hp0 hq0 hr0 hpq hqr hrp (fun d ↦ cyclotomic d R),
    prod_divisors_mul_coprime hp0 hq0 hpq (fun d ↦ cyclotomic d R),
    prod_divisors_mul_coprime hq0 hr0 hqr (fun d ↦ cyclotomic d R),
    prod_divisors_mul_coprime hr0 hp0 hrp (fun d ↦ cyclotomic d R)]
  let P : ℕ → ℕ → ℕ → R[X] := fun dp dq dr ↦ cyclotomic (dp * dq * dr) R
  let Ep := p.divisors.erase 1
  let Eq := q.divisors.erase 1
  let Er := r.divisors.erase 1
  let Q := ∏ dp ∈ Ep, ∏ dq ∈ Eq, ∏ dr ∈ Er, P dp dq dr
  let Apq := ∏ dp ∈ Ep, ∏ dq ∈ Eq, P dp dq 1
  let Aqr := ∏ dq ∈ Eq, ∏ dr ∈ Er, P 1 dq dr
  let Arp := ∏ dp ∈ Ep, ∏ dr ∈ Er, P dp 1 dr
  let Bp := ∏ dp ∈ Ep, P dp 1 1
  let Bq := ∏ dq ∈ Eq, P 1 dq 1
  let Br := ∏ dr ∈ Er, P 1 1 dr
  let C1 := P 1 1 1
  have hQ : inclusionExclusionTernary p q r R = Q := by rfl
  have h111 : C1 = cyclotomic 1 R := by simp [C1, P]
  have hpqr_eq :
      (∏ dp ∈ p.divisors, ∏ dq ∈ q.divisors, ∏ dr ∈ r.divisors, P dp dq dr) =
        Q * Apq * Aqr * Arp * Bp * Bq * Br * C1 := by
    simp only [prod_divisors_split hp0, prod_divisors_split hq0, prod_divisors_split hr0,
      Finset.prod_mul_distrib]
    simp only [Ep, Eq, Er, Q, Apq, Aqr, Arp, Bp, Bq, Br, C1]
    ring
  have hpq_eq : (∏ dp ∈ p.divisors, ∏ dq ∈ q.divisors, cyclotomic (dp * dq) R) =
      Apq * Bp * Bq * C1 := by
    simp only [prod_divisors_split hp0, prod_divisors_split hq0, Finset.prod_mul_distrib]
    simp only [Ep, Eq, Apq, Bp, Bq, C1, P, mul_one]
    ring
  have hqr_eq : (∏ dq ∈ q.divisors, ∏ dr ∈ r.divisors, cyclotomic (dq * dr) R) =
      Aqr * Bq * Br * C1 := by
    simp only [prod_divisors_split hq0, prod_divisors_split hr0, Finset.prod_mul_distrib]
    simp only [Eq, Er, Aqr, Bq, Br, C1, P, one_mul]
    ring
  have hrp_eq : (∏ dr ∈ r.divisors, ∏ dp ∈ p.divisors, cyclotomic (dr * dp) R) =
      Arp * Br * Bp * C1 := by
    simp only [prod_divisors_split hr0, prod_divisors_split hp0, Finset.prod_mul_distrib]
    simp only [Er, Ep, Arp, Br, Bp, C1, P, mul_one, one_mul]
    have hswap : (∏ dr ∈ r.divisors.erase 1, ∏ dp ∈ p.divisors.erase 1, cyclotomic (dr * dp) R) =
        ∏ dp ∈ p.divisors.erase 1, ∏ dr ∈ r.divisors.erase 1, cyclotomic (dp * dr) R := by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun dp _ ↦ Finset.prod_congr rfl fun dr _ ↦ by rw [mul_comm]
    rw [hswap]
    ring
  have hp_eq : (∏ dp ∈ p.divisors, cyclotomic dp R) = Bp * C1 := by
    rw [prod_divisors_split hp0]
    simp [Ep, Bp, C1, P, mul_comm]
  have hq_eq : (∏ dq ∈ q.divisors, cyclotomic dq R) = Bq * C1 := by
    rw [prod_divisors_split hq0]
    simp [Eq, Bq, C1, P, mul_comm]
  have hr_eq : (∏ dr ∈ r.divisors, cyclotomic dr R) = Br * C1 := by
    rw [prod_divisors_split hr0]
    simp [Er, Br, C1, P, mul_comm]
  rw [hQ, hpqr_eq, hpq_eq, hqr_eq, hrp_eq, hp_eq, hq_eq, hr_eq, ← h111]
  ring

private theorem sum_totient_erase_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors.erase 1, d.totient = n - 1 := by
  have h := Nat.sum_totient n
  rw [← Finset.add_sum_erase n.divisors Nat.totient (Nat.one_mem_divisors.2 (by omega)),
    Nat.totient_one] at h
  omega

/-- For pairwise coprime $p, q, r \ge 1$ over a nontrivial commutative ring $R$, the degree of
$Q_{\{p,q,r\}}$ equals $(p - 1)(q - 1)(r - 1)$. -/
theorem natDegree_inclusionExclusionTernary {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    (R : Type*) [CommRing R] [Nontrivial R] :
    (inclusionExclusionTernary p q r R).natDegree = (p - 1) * (q - 1) * (r - 1) := by
  rw [inclusionExclusionTernary_def]
  have hmon1 : ∀ dp ∈ p.divisors.erase 1,
      (∏ dq ∈ q.divisors.erase 1, ∏ dr ∈ r.divisors.erase 1, cyclotomic (dp * dq * dr) R).Monic :=
    fun _ _ ↦ monic_prod_of_monic _ _ fun _ _ ↦ monic_prod_of_monic _ _ fun _ _ ↦
      cyclotomic.monic _ _
  rw [natDegree_prod_of_monic _ _ hmon1]
  trans ∑ dp ∈ p.divisors.erase 1, ∑ dq ∈ q.divisors.erase 1, ∑ dr ∈ r.divisors.erase 1,
      (dp * dq * dr).totient
  · refine Finset.sum_congr rfl fun dp _ ↦ ?_
    rw [natDegree_prod_of_monic _ _ fun dq _ ↦
      monic_prod_of_monic _ _ fun _ _ ↦ cyclotomic.monic _ _]
    refine Finset.sum_congr rfl fun dq _ ↦ ?_
    rw [natDegree_prod_of_monic _ _ fun dr _ ↦ cyclotomic.monic _ _]
    exact Finset.sum_congr rfl fun dr _ ↦ natDegree_cyclotomic _ R
  · have htot : ∀ dp ∈ p.divisors.erase 1, ∀ dq ∈ q.divisors.erase 1,
        ∀ dr ∈ r.divisors.erase 1,
        (dp * dq * dr).totient = dp.totient * dq.totient * dr.totient := by
      intro dp hdp dq hdq dr hdr
      have hdp' := (Nat.mem_divisors.1 (Finset.mem_erase.1 hdp).2).1
      have hdq' := (Nat.mem_divisors.1 (Finset.mem_erase.1 hdq).2).1
      have hdr' := (Nat.mem_divisors.1 (Finset.mem_erase.1 hdr).2).1
      have h12 : dp.Coprime dq := hpq.coprime_dvd_left hdp' |>.coprime_dvd_right hdq'
      have h13 : (dp * dq).Coprime dr :=
        (hrp.symm.coprime_dvd_left hdp' |>.coprime_dvd_right hdr').mul_left
          (hqr.coprime_dvd_left hdq' |>.coprime_dvd_right hdr')
      rw [Nat.totient_mul h13, Nat.totient_mul h12]
    calc
      ∑ dp ∈ p.divisors.erase 1, ∑ dq ∈ q.divisors.erase 1, ∑ dr ∈ r.divisors.erase 1,
          (dp * dq * dr).totient
          = ∑ dp ∈ p.divisors.erase 1, ∑ dq ∈ q.divisors.erase 1, ∑ dr ∈ r.divisors.erase 1,
              dp.totient * dq.totient * dr.totient := by
            refine Finset.sum_congr rfl fun dp hdp ↦ Finset.sum_congr rfl fun dq hdq ↦
              Finset.sum_congr rfl fun dr hdr ↦ htot dp hdp dq hdq dr hdr
      _ = (∑ dp ∈ p.divisors.erase 1, dp.totient) *
            (∑ dq ∈ q.divisors.erase 1, dq.totient) *
            (∑ dr ∈ r.divisors.erase 1, dr.totient) := by
            symm
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul_sum _ _ _ _
      _ = (p - 1) * (q - 1) * (r - 1) := by
            rw [sum_totient_erase_one hp, sum_totient_erase_one hq, sum_totient_erase_one hr]

/-- The constant coefficient of `inclusionExclusionTernary p q r R` is $1$ for all
$p, q, r \in \mathbb{N}$ and any commutative ring $R$. -/
theorem coeff_zero_inclusionExclusionTernary (p q r : ℕ) (R : Type*) [CommRing R] :
    (inclusionExclusionTernary p q r R).coeff 0 = 1 := by
  rw [inclusionExclusionTernary_def, coeff_zero_prod]
  refine Finset.prod_eq_one fun dp hdp ↦ ?_
  rw [coeff_zero_prod]
  refine Finset.prod_eq_one fun dq hdq ↦ ?_
  rw [coeff_zero_prod]
  refine Finset.prod_eq_one fun dr hdr ↦ ?_
  have hdp1 : 1 < dp := by
    have hmem := Finset.mem_erase.1 hdp
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  have hdq1 : 1 < dq := by
    have hmem := Finset.mem_erase.1 hdq
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  have hdr1 : 1 < dr := by
    have hmem := Finset.mem_erase.1 hdr
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  exact cyclotomic_coeff_zero R
    (lt_of_lt_of_le (by decide : 1 < 8) (Nat.mul_le_mul (Nat.mul_le_mul hdp1 hdq1) hdr1))

private theorem reverse_geom_sum_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, (X : ℤ[X]) ^ i).reverse = ∑ i ∈ Finset.range n, X ^ i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hdeg : (∑ i ∈ Finset.range n, (X : ℤ[X]) ^ i).natDegree = n - 1 := by
    have hle : (∑ i ∈ Finset.range n, (X : ℤ[X]) ^ i).natDegree ≤ n - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      rw [natDegree_X_pow]
      exact Nat.le_pred_of_lt (Finset.mem_range.1 hi)
    refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    simp [hn]
  ext m
  rw [coeff_reverse, hdeg]
  simp only [finsetSum_coeff, coeff_X_pow]
  by_cases hm : m ≤ n - 1
  · have hm' : m < n := Nat.lt_of_le_of_lt hm (Nat.pred_lt hn.ne')
    have hr : revAt (n - 1) m = n - 1 - m := revAt_le hm
    have hr' : n - 1 - m < n := by omega
    rw [hr]
    simp [hm', hr']
  · rw [revAt_eq_self_of_lt (by omega : n - 1 < m)]

private theorem reverse_prod_of_domain {ι : Type*} {s : Finset ι}
    {f : ι → ℤ[X]} (hf : ∀ i ∈ s, (f i).reverse = f i) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [← C_1, reverse_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, reverse_mul_of_domain, hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- For every $n \ge 2$, the integer cyclotomic polynomial $\Phi_n \in \mathbb{Z}[X]$ is
palindromic (`reverse (cyclotomic n ℤ) = cyclotomic n ℤ`). -/
theorem reverse_cyclotomic_int {n : ℕ} (hn : 2 ≤ n) :
    (cyclotomic n ℤ).reverse = cyclotomic n ℤ := by
  induction n using Nat.strong_induction_on with | _ n ih
  have hn0 : 0 < n := by omega
  have hprod := prod_cyclotomic_eq_geom_sum hn0 ℤ
  rw [← Nat.insert_self_properDivisors hn0.ne'] at hprod
  have hnot : n ∉ n.properDivisors.erase 1 := fun h ↦
    Nat.self_notMem_properDivisors (Finset.mem_erase.1 h).2
  have hsplit : (insert n n.properDivisors).erase 1 = insert n (n.properDivisors.erase 1) := by
    ext d
    have hn1 : n ≠ 1 := by omega
    simp only [Finset.mem_erase, Finset.mem_insert]
    by_cases hdn : d = n <;> simp [hdn, hn1]
  rw [hsplit, Finset.prod_insert hnot] at hprod
  let P : ℤ[X] := ∏ d ∈ n.properDivisors.erase 1, cyclotomic d ℤ
  have hP_ne : P ≠ 0 :=
    (monic_prod_of_monic _ _ fun _ _ ↦ cyclotomic.monic _ ℤ).ne_zero
  have hP_rev : P.reverse = P := by
    refine reverse_prod_of_domain fun d hd ↦ ?_
    have hmem := Finset.mem_erase.1 hd
    have hne1 : d ≠ 1 := hmem.1
    have hlt : d < n := (Nat.mem_properDivisors.1 hmem.2).2
    have hpos : 0 < d := Nat.pos_of_mem_properDivisors hmem.2
    exact ih d hlt (by omega)
  have hrev := congr_arg reverse hprod
  rw [reverse_mul_of_domain, hP_rev, reverse_geom_sum_eq, ← hprod] at hrev
  exact mul_right_cancel₀ hP_ne hrev

/-- Over $\mathbb{Z}$, `inclusionExclusionTernary p q r ℤ` is palindromic for all
$p, q, r \in \mathbb{N}$. -/
theorem reverse_inclusionExclusionTernary (p q r : ℕ) :
    (inclusionExclusionTernary p q r ℤ).reverse = inclusionExclusionTernary p q r ℤ := by
  rw [inclusionExclusionTernary_def]
  refine reverse_prod_of_domain fun dp hdp ↦ reverse_prod_of_domain fun dq hdq ↦
    reverse_prod_of_domain fun dr hdr ↦ reverse_cyclotomic_int ?_
  have hdp1 : 1 < dp := by
    have hmem := Finset.mem_erase.1 hdp
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  have hdq1 : 1 < dq := by
    have hmem := Finset.mem_erase.1 hdq
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  have hdr1 : 1 < dr := by
    have hmem := Finset.mem_erase.1 hdr
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  exact lt_of_lt_of_le (by decide : 1 < 8) (Nat.mul_le_mul (Nat.mul_le_mul hdp1 hdq1) hdr1)

private theorem coeff_mul_X_pow_sub_one {f : ℤ[X]} {N m : ℕ} (hm : m < N) :
    (f * (X ^ N - 1)).coeff m = -f.coeff m := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
  simp [hm.not_ge]

private theorem ternary_sum_injOn {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) :
    Set.InjOn (fun x : ℕ × ℕ × ℕ ↦ x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q))
      ↑(Finset.range p ×ˢ (Finset.range q ×ˢ Finset.range r)) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  rintro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h₁ h₂
  have hi : i₁ = i₂ := by
    have hz : ((i₁ * (q * r) + j₁ * (r * p) + k₁ * (p * q) : ℕ) : ZMod p) =
        ((i₂ * (q * r) + j₂ * (r * p) + k₂ * (p * q) : ℕ) : ZMod p) := congrArg Nat.cast heq
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul, add_zero] at hz
    rw [← Nat.cast_mul q r] at hz
    have hunit : IsUnit ((q * r : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime (q * r) p).2 (hpq.symm.mul_left hrp)
    have hz' : (i₁ : ZMod p) = (i₂ : ZMod p) := hunit.mul_right_cancel hz
    exact ZMod.val_natCast_of_lt h₁.1 ▸ ZMod.val_natCast_of_lt h₂.1 ▸ congrArg ZMod.val hz'
  have hj : j₁ = j₂ := by
    have hz : ((i₁ * (q * r) + j₁ * (r * p) + k₁ * (p * q) : ℕ) : ZMod q) =
        ((i₂ * (q * r) + j₂ * (r * p) + k₂ * (p * q) : ℕ) : ZMod q) := congrArg Nat.cast heq
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, zero_add,
      add_zero] at hz
    rw [← Nat.cast_mul r p] at hz
    have hunit : IsUnit ((r * p : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime (r * p) q).2 (hqr.symm.mul_left hpq)
    have hz' : (j₁ : ZMod q) = (j₂ : ZMod q) := hunit.mul_right_cancel hz
    exact ZMod.val_natCast_of_lt h₁.2.1 ▸ ZMod.val_natCast_of_lt h₂.2.1 ▸ congrArg ZMod.val hz'
  have hk : k₁ = k₂ := by
    have hz : ((i₁ * (q * r) + j₁ * (r * p) + k₁ * (p * q) : ℕ) : ZMod r) =
        ((i₂ * (q * r) + j₂ * (r * p) + k₂ * (p * q) : ℕ) : ZMod r) := congrArg Nat.cast heq
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, zero_add,
      add_zero] at hz
    rw [← Nat.cast_mul p q] at hz
    have hunit : IsUnit ((p * q : ℕ) : ZMod r) :=
      (ZMod.isUnit_iff_coprime (p * q) r).2 (hrp.symm.mul_left hqr)
    have hz' : (k₁ : ZMod r) = (k₂ : ZMod r) := hunit.mul_right_cancel hz
    exact ZMod.val_natCast_of_lt h₁.2.2 ▸ ZMod.val_natCast_of_lt h₂.2.2 ▸ congrArg ZMod.val hz'
  exact Prod.ext hi (Prod.ext hj hk)

private theorem natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- For pairwise coprime integers $p, q, r \ge 1$, the height of
`inclusionExclusionTernary p q r ℤ` is at most $2p$. -/
theorem coeffHeight_inclusionExclusionTernary_le {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) :
    (inclusionExclusionTernary p q r ℤ).coeffHeight ≤ 2 * p := by
  have hp0 : 0 < p := hp
  have hq0 : 0 < q := hq
  have hr0 : 0 < r := hr
  let Q := inclusionExclusionTernary p q r ℤ
  have hmul := inclusionExclusionTernary_mul_eq hp0 hq0 hr0 hpq hqr hrp ℤ
  have hXp : (X ^ p - 1 : ℤ[X]) = (∑ t ∈ Finset.range p, X ^ t) * (X - 1) := by
    rw [geom_sum_mul]
  rw [hXp] at hmul
  have hcancel : Q * (X ^ (p * q) - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) =
      (X ^ (p * q * r) - 1) * (∑ t ∈ Finset.range p, X ^ t) * (X ^ q - 1) * (X ^ r - 1) := by
    apply mul_right_cancel₀ (by simpa using X_sub_C_ne_zero (1 : ℤ))
    calc
      Q * (X ^ (p * q) - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X - 1)
          = (X ^ (p * q * r) - 1) * ((∑ t ∈ Finset.range p, X ^ t) * (X - 1)) * (X ^ q - 1) *
              (X ^ r - 1) := hmul
      _ = (X ^ (p * q * r) - 1) * (∑ t ∈ Finset.range p, X ^ t) * (X ^ q - 1) * (X ^ r - 1) *
            (X - 1) := by ring
  let G1 : ℤ[X] := ∑ i ∈ Finset.range p, (X ^ (q * r)) ^ i
  let G2 : ℤ[X] := ∑ j ∈ Finset.range q, (X ^ (r * p)) ^ j
  let G3 : ℤ[X] := ∑ k ∈ Finset.range r, (X ^ (p * q)) ^ k
  have hG1 : G1 * (X ^ (q * r) - 1) = X ^ (p * q * r) - 1 := by
    rw [geom_sum_mul, ← pow_mul, mul_comm (q * r) p, ← mul_assoc]
  have hG2 : G2 * (X ^ (r * p) - 1) = X ^ (p * q * r) - 1 := by
    rw [geom_sum_mul, ← pow_mul]
    ring_nf
  have hG3 : G3 * (X ^ (p * q) - 1) = X ^ (p * q * r) - 1 := by
    rw [geom_sum_mul, ← pow_mul]
  let G := G1 * (G2 * G3)
  have hcube : Q * (X ^ (p * q * r) - 1) ^ 3 =
      ((∑ t ∈ Finset.range p, X ^ t) * ((X ^ q - 1) * (X ^ r - 1) * G)) *
        (X ^ (p * q * r) - 1) := by
    calc
      Q * (X ^ (p * q * r) - 1) ^ 3
          = Q * ((X ^ (p * q * r) - 1) * (X ^ (p * q * r) - 1) *
              (X ^ (p * q * r) - 1)) := by ring
      _ = Q * ((G3 * (X ^ (p * q) - 1)) * (G1 * (X ^ (q * r) - 1)) *
            (G2 * (X ^ (r * p) - 1))) := by rw [hG3, hG1, hG2]
      _ = (Q * (X ^ (p * q) - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1)) *
            (G1 * G2 * G3) := by ring
      _ = ((X ^ (p * q * r) - 1) * (∑ t ∈ Finset.range p, X ^ t) * (X ^ q - 1) *
              (X ^ r - 1)) * (G1 * G2 * G3) := by rw [hcancel]
      _ = ((∑ t ∈ Finset.range p, X ^ t) * ((X ^ q - 1) * (X ^ r - 1) * G)) *
            (X ^ (p * q * r) - 1) := by
          simp only [G]
          ring
  have hG_expand : G = ∑ x ∈ Finset.range p ×ˢ (Finset.range q ×ˢ Finset.range r),
      X ^ (x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q)) := by
    calc
      G = G1 * (∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
            (X ^ (r * p)) ^ j * (X ^ (p * q)) ^ k) := by
          simp only [G, G2, G3, Finset.sum_mul_sum]
      _ = ∑ i ∈ Finset.range p, (X ^ (q * r)) ^ i *
            (∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
              (X ^ (r * p)) ^ j * (X ^ (p * q)) ^ k) := by
          simp only [G1, Finset.sum_mul]
      _ = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
            (X ^ (q * r)) ^ i * ((X ^ (r * p)) ^ j * (X ^ (p * q)) ^ k) := by
          simp only [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
            X ^ (i * (q * r) + j * (r * p) + k * (p * q)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [← pow_mul, ← pow_add, mul_comm i (q * r), mul_comm j (r * p),
            mul_comm k (p * q), add_assoc]
      _ = ∑ x ∈ Finset.range p ×ˢ (Finset.range q ×ˢ Finset.range r),
            X ^ (x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q)) := by
          symm
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_product]
  have hG_coeff : ∀ n : ℕ, 0 ≤ G.coeff n ∧ G.coeff n ≤ 1 := by
    intro n
    rw [hG_expand, finsetSum_coeff]
    simp only [coeff_X_pow]
    have hinj := ternary_sum_injOn hp0 hq0 hr0 hpq hqr hrp
    by_cases hex : ∃ x ∈ Finset.range p ×ˢ (Finset.range q ×ˢ Finset.range r),
        x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q) = n
    · obtain ⟨x₀, hx₀, hx₀eq⟩ := hex
      have hsum : (∑ x ∈ Finset.range p ×ˢ (Finset.range q ×ˢ Finset.range r),
          if n = x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q) then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_eq_single x₀]
        · simp [hx₀eq]
        · intro y hy hyne
          have hne : n ≠ y.1 * (q * r) + y.2.1 * (r * p) + y.2.2 * (p * q) := by
            intro hyeq
            exact hyne (hinj hy hx₀ (hyeq.symm.trans hx₀eq.symm))
          simp [hne]
        · intro hx₀n
          exact absurd hx₀ hx₀n
      rw [hsum]
      omega
    · have hsum : (∑ x ∈ Finset.range p ×ˢ (Finset.range q ×ˢ Finset.range r),
          if n = x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q) then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hne : n ≠ y.1 * (q * r) + y.2.1 * (r * p) + y.2.2 * (p * q) :=
          fun hyeq ↦ hex ⟨y, hy, hyeq.symm⟩
        simp [hne]
      rw [hsum]
      omega
  let H := (X ^ q - 1) * (X ^ r - 1) * G
  have hH_bound : ∀ u : ℕ, (H.coeff u).natAbs ≤ 2 := by
    intro u
    have hH_eq : H = G * X ^ (q + r) - G * X ^ q - G * X ^ r + G := by
      have hmul_qr : (X ^ q - 1 : ℤ[X]) * (X ^ r - 1) = X ^ (q + r) - X ^ q - X ^ r + 1 := by
        rw [pow_add]
        ring
      simp only [H, hmul_qr]
      ring
    rw [hH_eq, coeff_add, coeff_sub, coeff_sub, coeff_mul_X_pow', coeff_mul_X_pow',
      coeff_mul_X_pow']
    have h1 := hG_coeff (u - (q + r))
    have h2 := hG_coeff (u - q)
    have h3 := hG_coeff (u - r)
    have h4 := hG_coeff u
    split_ifs <;> omega
  rw [coeffHeight_le_iff]
  intro m hm
  have hdeg : Q.natDegree = (p - 1) * (q - 1) * (r - 1) :=
    natDegree_inclusionExclusionTernary hp hq hr hpq hqr hrp ℤ
  have hm_lt : m < p * q * r := by
    have h1 : p - 1 < p := Nat.sub_lt hp0 Nat.zero_lt_one
    have h2 : q - 1 < q := Nat.sub_lt hq0 Nat.zero_lt_one
    have h3 : r - 1 < r := Nat.sub_lt hr0 Nat.zero_lt_one
    have hmul_lt : (p - 1) * (q - 1) * (r - 1) < p * q * r := by
      rcases eq_or_ne p 1 with rfl | hp1
      · simp only [Nat.sub_self, zero_mul]
        exact Nat.mul_pos (Nat.mul_pos hp0 hq0) hr0
      rcases eq_or_ne q 1 with rfl | hq1
      · simp only [Nat.sub_self, mul_zero, zero_mul]
        exact Nat.mul_pos (Nat.mul_pos hp0 hq0) hr0
      have hpq_pos : 0 < (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
      calc
        (p - 1) * (q - 1) * (r - 1) < (p - 1) * (q - 1) * r := Nat.mul_lt_mul_of_pos_left h3 hpq_pos
        _ ≤ p * q * r := Nat.mul_le_mul_right r (Nat.mul_le_mul h1.le h2.le)
    rw [hdeg] at hm
    exact lt_of_le_of_lt hm hmul_lt
  have hlhs : (Q * (X ^ (p * q * r) - 1) ^ 3).coeff m = -Q.coeff m := by
    rw [pow_succ, ← mul_assoc, coeff_mul_X_pow_sub_one hm_lt,
      pow_two, ← mul_assoc, coeff_mul_X_pow_sub_one hm_lt,
      coeff_mul_X_pow_sub_one hm_lt]
    ring
  have hrhs : (((∑ t ∈ Finset.range p, X ^ t) * H) * (X ^ (p * q * r) - 1)).coeff m =
      -((∑ t ∈ Finset.range p, X ^ t) * H).coeff m :=
    coeff_mul_X_pow_sub_one hm_lt
  have hcoeff_eq : Q.coeff m = ((∑ t ∈ Finset.range p, X ^ t) * H).coeff m := by
    have := congrArg (fun f : ℤ[X] ↦ f.coeff m) hcube
    rw [hlhs, hrhs] at this
    exact neg_inj.1 this
  rw [hcoeff_eq, Finset.sum_mul, finsetSum_coeff]
  have hterm : ∀ t ∈ Finset.range p, ((X ^ t * H).coeff m).natAbs ≤ 2 := by
    intro t _
    rw [coeff_X_pow_mul']
    split_ifs
    · exact hH_bound (m - t)
    · simp
  have hsum2 : ∑ t ∈ Finset.range p, ((X ^ t * H).coeff m).natAbs ≤
      ∑ _t ∈ Finset.range p, 2 := Finset.sum_le_sum hterm
  exact (natAbs_sum_le _ _).trans (hsum2.trans_eq (by simp [mul_comm]))

/-- For distinct primes `p, q, r`, the cyclotomic height `A(pqr)` satisfies `A(pqr) ≤ 2p`. -/
theorem cyclotomicHeight_ternary_le {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    cyclotomicHeight (p * q * r) ≤ 2 * p := by
  rw [cyclotomicHeight_def, ← inclusionExclusionTernary_prime hp hq hr ℤ]
  exact coeffHeight_inclusionExclusionTernary_le hp.one_le hq.one_le hr.one_le
    ((Nat.coprime_primes hp hq).2 hpq) ((Nat.coprime_primes hq hr).2 hqr)
    ((Nat.coprime_primes hr hp).2 hrp)

end InclusionExclusionTernary

section Conjecture

/-- For an odd prime $p$, $M(p) = \max_{p < q < r} A(pqr)$ is the maximum height of a ternary
cyclotomic polynomial $\Phi_{pqr}$ over primes $p < q < r$. -/
noncomputable def ternaryCyclotomicMaxHeight (p : ℕ) : ℕ :=
  sSup {h : ℕ | ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ h = cyclotomicHeight (p * q * r)}

theorem ternaryCyclotomicMaxHeight_def (p : ℕ) :
    ternaryCyclotomicMaxHeight p =
      sSup {h : ℕ | ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
        h = cyclotomicHeight (p * q * r)} := by
  rfl

/-- For prime `p`, the set of ternary cyclotomic heights `A(pqr)` over primes `p < q < r` is
bounded above. -/
theorem ternaryCyclotomicMaxHeight_bddAbove {p : ℕ} (hp : p.Prime) :
    BddAbove {h : ℕ | ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      h = cyclotomicHeight (p * q * r)} := by
  refine ⟨2 * p, ?_⟩
  rintro h ⟨q, r, hq, hr, hpq, hqr, rfl⟩
  exact cyclotomicHeight_ternary_le hp hq hr hpq.ne hqr.ne (hpq.trans hqr).ne'

/-- For any `p`, there exist primes `p < q < r`, so the ternary height set is nonempty. -/
theorem ternaryCyclotomicMaxHeight_nonempty (p : ℕ) :
    {h : ℕ | ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      h = cyclotomicHeight (p * q * r)}.Nonempty := by
  obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
  obtain ⟨r, hrq, hr⟩ := Nat.exists_infinite_primes (q + 1)
  exact ⟨cyclotomicHeight (p * q * r), q, r, hq, hr, by omega, by omega, rfl⟩

/-- For prime `p`, `ternaryCyclotomicMaxHeight p` is attained by some primes `p < q < r`. -/
theorem ternaryCyclotomicMaxHeight_mem {p : ℕ} (hp : p.Prime) :
    ternaryCyclotomicMaxHeight p ∈
      {h : ℕ | ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
        h = cyclotomicHeight (p * q * r)} :=
  Nat.sSup_mem (ternaryCyclotomicMaxHeight_nonempty p) (ternaryCyclotomicMaxHeight_bddAbove hp)

/-- For prime `p`, `ternaryCyclotomicMaxHeight p ≤ 2 * p`. -/
theorem ternaryCyclotomicMaxHeight_le {p : ℕ} (hp : p.Prime) :
    ternaryCyclotomicMaxHeight p ≤ 2 * p := by
  obtain ⟨q, r, hq, hr, hpq, hqr, heq⟩ := ternaryCyclotomicMaxHeight_mem hp
  rw [heq]
  exact cyclotomicHeight_ternary_le hp hq hr hpq.ne hqr.ne (hpq.trans hqr).ne'

/-- Every ternary cyclotomic height `A(pqr)` with primes `p < q < r` is at most `M(p)`. -/
theorem le_ternaryCyclotomicMaxHeight {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    cyclotomicHeight (p * q * r) ≤ ternaryCyclotomicMaxHeight p :=
  le_csSup (ternaryCyclotomicMaxHeight_bddAbove hp) ⟨q, r, hq, hr, hpq, hqr, rfl⟩

/-- **Bachman–Bao–Wu Conjecture** (2025): for every odd prime $p$ and every integer $h$ with
$1 \le h \le M(p) = \max_{q, r} A(pqr)$, the equation $A(pqr) = h$ is soluble in arbitrarily
large primes $q < r$. -/
def TernaryCyclotomicHeightConjecture : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ h : ℕ, 1 ≤ h → h ≤ ternaryCyclotomicMaxHeight p →
    ∀ N : ℕ, ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicHeight (p * q * r) = h

theorem ternaryCyclotomicHeightConjecture_def :
    TernaryCyclotomicHeightConjecture ↔
      ∀ p : ℕ, p.Prime → 2 < p → ∀ h : ℕ, 1 ≤ h → h ≤ ternaryCyclotomicMaxHeight p →
        ∀ N : ℕ, ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧
          cyclotomicHeight (p * q * r) = h := by
  rfl

end Conjecture

end Polynomial
