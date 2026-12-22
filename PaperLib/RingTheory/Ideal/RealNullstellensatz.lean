/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Sign.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Order.Zorn
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.Order.Ring.Ordering.Extension
import TauCeti.Algebra.Polynomial.Sturm.Infinity
import TauCeti.Algebra.Polynomial.Sturm.Tarski
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots
import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine

/-!
# Real Radical Ideals and the Real Nullstellensatz

This module defines the real radical of an ideal in a commutative ring and proves the Real
Nullstellensatz ( Dubois--Risler--Krivine--Stengle ) over an arbitrary real closed ordered field:
for any ideal `I` of `MvPolynomial σ R` over a finite variable set `σ`, the vanishing ideal of
`MvPolynomial.zeroLocus R I` equals `PaperLib.Ideal.realRadical I`. As a key intermediate theorem,
we also establish existential sign-condition transfer along ring homomorphisms between real closed
ordered fields via univariate BKR sign determination and Sturm--Tarski remainder sequences. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Ideal.realRadical`: the real radical of an ideal `I` in a commutative ring `R`,
  consisting of all `x : R` such that `x ^ (2 * k) + s ∈ I` for some `k : ℕ` and sum of squares `s`.

## Main results

* `PaperLib.Ideal.mem_realRadical_iff`, `PaperLib.Ideal.one_mem_realRadical_iff`: membership and
  unit-membership characterizations for `PaperLib.Ideal.realRadical`.
* `PaperLib.Ideal.le_realRadical`, `PaperLib.Ideal.radical_le_realRadical`,
  `PaperLib.Ideal.realRadical_mono`, `PaperLib.Ideal.realRadical_idem`: structural closure and
  idempotence properties of the real radical.
* `PaperLib.Ideal.exists_isPrime_le_of_notMem_realRadical`: every element outside the real radical
  is separated from the ideal by a real prime ideal (`P.IsPrime` with `realRadical P = P`).
* `PaperLib.MvPolynomial.exists_eval_sign_eq_of_isRealClosed`: existential transfer of simultaneous
  polynomial sign conditions along any ring homomorphism between real closed ordered fields.
* `PaperLib.MvPolynomial.realRadical_le_vanishingIdeal_zeroLocus`,
  `PaperLib.MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical`: the Real Nullstellensatz over a
  real closed ordered field.

## References

* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][bochnak_coste_roy_1998] (1998),
  Ergebnisse der Mathematik und ihrer Grenzgebiete (3), Vol. 36, Springer-Verlag, Berlin,
  Section 4.1, Theorem 4.1.4, doi:10.1007/978-3-662-03718-8, ISBN 3-540-64663-9.
* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu_pollack_roy_2006]
  (2006), 2nd ed., Springer, Berlin, Chapters 2 and 10, doi:10.1007/3-540-33099-2.
* [A. Prestel, C. N. Delzell, *Positive Polynomials*][prestel_delzell_2001] (2001), Springer
  Monographs in Mathematics, Springer-Verlag, Berlin, Chapter 4, doi:10.1007/978-3-662-04648-7.
* Fedor Part, Neil Thapen, Iddo Tzameret, *First-Order Reasoning and Efficient Semi-Algebraic
  Proofs*, arXiv:2105.07531 (2021) (source licensed under CC BY 4.0).

## Tags

real radical, real Nullstellensatz, real closed field, sums of squares, Tarski--Seidenberg
-/

public section

universe u₁ u₂

namespace PaperLib.Ideal

section CommRing

variable {R : Type*} [CommRing R]

/-- Helper predicate: `z` differs from a member of `I` by an additive sum of squares. -/
private def InSumSqDiff (I : Ideal R) (z : R) : Prop :=
  ∃ t : R, IsSumSq t ∧ z + t ∈ I

private theorem inSumSqDiff_zero (I : Ideal R) : InSumSqDiff I 0 :=
  ⟨0, IsSumSq.zero, by simp⟩

private theorem inSumSqDiff_add {I : Ideal R} {a b : R}
    (ha : InSumSqDiff I a) (hb : InSumSqDiff I b) : InSumSqDiff I (a + b) := by
  rcases ha with ⟨ta, hta, hma⟩
  rcases hb with ⟨tb, htb, hmb⟩
  refine ⟨ta + tb, hta.add htb, ?_⟩
  have hsum : a + b + (ta + tb) = (a + ta) + (b + tb) := by ring
  rw [hsum]
  exact I.add_mem hma hmb

private theorem inSumSqDiff_nsmul {I : Ideal R} {a : R} (ha : InSumSqDiff I a) (n : ℕ) :
    InSumSqDiff I (n • a) := by
  induction n with
  | zero => simpa using inSumSqDiff_zero I
  | succ n ih =>
    rw [succ_nsmul]
    exact inSumSqDiff_add ih ha

private theorem inSumSqDiff_sum {ι : Type*} {I : Ideal R} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, InSumSqDiff I (f i)) : InSumSqDiff I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using inSumSqDiff_zero I
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inSumSqDiff_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isSumSq_sq (a : R) : IsSumSq (a ^ 2) := by
  rw [sq]
  exact IsSumSq.mul_self a

private theorem isSumSq_pow {s : R} (hs : IsSumSq s) (n : ℕ) : IsSumSq (s ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hs

private theorem inSumSqDiff_sq_mul {I : Ideal R} {a : R} (ha : InSumSqDiff I a) (r : R) :
    InSumSqDiff I (r ^ 2 * a) := by
  rcases ha with ⟨t, ht, hm⟩
  refine ⟨r ^ 2 * t, (isSumSq_sq r).mul ht, ?_⟩
  have heq : r ^ 2 * a + r ^ 2 * t = r ^ 2 * (a + t) := by ring
  rw [heq]
  exact I.mul_mem_left (r ^ 2) hm

private theorem exists_pos_even_pow_add_sumSq {I : Ideal R} {x : R}
    (hx : ∃ k : ℕ, ∃ s : R, IsSumSq s ∧ x ^ (2 * k) + s ∈ I) :
    ∃ k : ℕ, 0 < k ∧ ∃ s : R, IsSumSq s ∧ x ^ (2 * k) + s ∈ I := by
  rcases hx with ⟨k, s, hs, hm⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, Nat.zero_lt_one, x ^ 2 * s, (isSumSq_sq x).mul hs, ?_⟩
    simp only [mul_zero, pow_zero] at hm
    have heq : x ^ (2 * 1) + x ^ 2 * s = x ^ 2 * (1 + s) := by ring
    rw [heq]
    exact I.mul_mem_left (x ^ 2) hm
  · exact ⟨k, hk, s, hs, hm⟩

/-- The real radical of an ideal `I` in a commutative ring `R`, consisting of all `x : R` such that
`x ^ (2 * k) + s ∈ I` for some natural number `k` and sum of squares `s`. -/
def realRadical (I : Ideal R) : Ideal R where
  carrier := { x : R | ∃ k : ℕ, ∃ s : R, IsSumSq s ∧ x ^ (2 * k) + s ∈ I }
  zero_mem' := ⟨1, 0, IsSumSq.zero, by simp⟩
  smul_mem' c {x} hx := by
    obtain ⟨k, hk, s, hs, hm⟩ := exists_pos_even_pow_add_sumSq hx
    refine ⟨k, (c ^ k) ^ 2 * s, (isSumSq_sq (c ^ k)).mul hs, ?_⟩
    have heq : (c • x) ^ (2 * k) + (c ^ k) ^ 2 * s = c ^ (2 * k) * (x ^ (2 * k) + s) := by
      simp only [smul_eq_mul]
      ring
    rw [heq]
    exact I.mul_mem_left (c ^ (2 * k)) hm
  add_mem' {x y} hx hy := by
    rcases hx with ⟨k, sx, hsx, hmx⟩
    rcases hy with ⟨l, sy, hsy, hmy⟩
    let N := k + l
    have hdiff : InSumSqDiff I ((x + y) ^ (2 * N) + (x + -y) ^ (2 * N)) := by
      rw [add_pow, add_pow, ← Finset.sum_add_distrib]
      refine inSumSqDiff_sum (Finset.range (2 * N + 1)) _ fun m hm ↦ ?_
      rcases Nat.even_or_odd m with ⟨j, rfl⟩ | hodd
      · have hle : j + j ≤ 2 * N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        have hjN : j ≤ N := by omega
        have hsub : 2 * N - (j + j) = 2 * (N - j) := by omega
        have hneg : (-y) ^ (2 * N - (j + j)) = y ^ (2 * (N - j)) := by
          rw [hsub, pow_mul, neg_sq, pow_mul]
        have hterm :
            x ^ (j + j) * y ^ (2 * N - (j + j)) * ((2 * N).choose (j + j) : R) +
              x ^ (j + j) * (-y) ^ (2 * N - (j + j)) * ((2 * N).choose (j + j) : R) =
              (2 * (2 * N).choose (j + j)) • (x ^ (2 * j) * y ^ (2 * (N - j))) := by
          rw [hneg, hsub, ← two_mul j, nsmul_eq_mul]
          push_cast
          ring
        rw [hterm]
        refine inSumSqDiff_nsmul ?_ _
        by_cases hkj : k ≤ j
        · have hxj : x ^ (2 * j) * y ^ (2 * (N - j)) =
              (x ^ (j - k) * y ^ (N - j)) ^ 2 * x ^ (2 * k) := by
            have hj_eq : 2 * j = 2 * (j - k) + 2 * k := by omega
            rw [hj_eq, pow_add]
            ring
          rw [hxj]
          exact inSumSqDiff_sq_mul ⟨sx, hsx, hmx⟩ _
        · have hlN : l ≤ N - j := by omega
          have hyj : x ^ (2 * j) * y ^ (2 * (N - j)) =
              (x ^ j * y ^ (N - j - l)) ^ 2 * y ^ (2 * l) := by
            have hN_eq : 2 * (N - j) = 2 * (N - j - l) + 2 * l := by omega
            rw [hN_eq, pow_add]
            ring
          rw [hyj]
          exact inSumSqDiff_sq_mul ⟨sy, hsy, hmy⟩ _
      · have hle : m ≤ 2 * N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        have hodd_sub : Odd (2 * N - m) := by
          rcases hodd with ⟨j, rfl⟩
          refine ⟨N - j - 1, ?_⟩
          omega
        rw [Odd.neg_pow hodd_sub]
        have hzero :
            x ^ m * y ^ (2 * N - m) * ((2 * N).choose m : R) +
              x ^ m * -(y ^ (2 * N - m)) * ((2 * N).choose m : R) = 0 := by ring
        rw [hzero]
        exact inSumSqDiff_zero I
    rcases hdiff with ⟨t, ht, hmt⟩
    refine ⟨N, ((x - y) ^ N) ^ 2 + t, (isSumSq_sq ((x - y) ^ N)).add ht, ?_⟩
    have heq : (x + y) ^ (2 * N) + (((x - y) ^ N) ^ 2 + t) =
        (x + y) ^ (2 * N) + (x + -y) ^ (2 * N) + t := by ring
    rwa [heq]

/-- Membership characterization for `PaperLib.Ideal.realRadical`. -/
theorem mem_realRadical_iff {I : Ideal R} {x : R} :
    x ∈ realRadical I ↔ ∃ k : ℕ, ∃ s : R, IsSumSq s ∧ x ^ (2 * k) + s ∈ I :=
  Iff.rfl

/-- `1` belongs to `realRadical I` if and only if `-1` is congruent modulo `I` to a sum of
squares, i.e., `1 + s ∈ I` for some sum of squares `s`. -/
theorem one_mem_realRadical_iff {I : Ideal R} :
    (1 : R) ∈ realRadical I ↔ ∃ s : R, IsSumSq s ∧ 1 + s ∈ I := by
  rw [mem_realRadical_iff]
  refine ⟨?_, fun ⟨s, hs, hm⟩ ↦ ⟨0, s, hs, by simpa using hm⟩⟩
  rintro ⟨k, s, hs, hm⟩
  exact ⟨s, hs, by simpa using hm⟩

/-- Every ideal is contained in its real radical. -/
theorem le_realRadical (I : Ideal R) : I ≤ realRadical I := by
  intro x hx
  refine ⟨1, 0, IsSumSq.zero, ?_⟩
  simpa [sq] using I.mul_mem_left x hx

/-- The classical radical of an ideal is contained in its real radical. -/
theorem radical_le_realRadical (I : Ideal R) : I.radical ≤ realRadical I := by
  rintro x ⟨m, hm⟩
  refine ⟨m, 0, IsSumSq.zero, ?_⟩
  have heq : x ^ (2 * m) + 0 = (x ^ m) ^ 2 := by ring
  rw [heq, sq]
  exact I.mul_mem_left (x ^ m) hm

/-- Taking the real radical is monotone with respect to ideal inclusion. -/
theorem realRadical_mono {I J : Ideal R} (h : I ≤ J) : realRadical I ≤ realRadical J := by
  rintro x ⟨k, s, hs, hm⟩
  exact ⟨k, s, hs, h hm⟩

/-- The real radical operation is idempotent. -/
theorem realRadical_idem (I : Ideal R) : realRadical (realRadical I) = realRadical I := by
  refine le_antisymm ?_ (le_realRadical (realRadical I))
  intro x hx
  rcases hx with ⟨k, s, hs, hmem⟩
  obtain ⟨m, hm_pos, t, ht, hmt⟩ := exists_pos_even_pow_add_sumSq hmem
  have hdecomp : ∃ s' : R, IsSumSq s' ∧
      (x ^ (2 * k) + s) ^ (2 * m) = x ^ (2 * (2 * k * m)) + s' := by
    rw [add_pow, Finset.sum_range_succ]
    refine ⟨∑ j ∈ Finset.range (2 * m),
        (x ^ (2 * k)) ^ j * s ^ (2 * m - j) * ((2 * m).choose j : R), ?_, ?_⟩
    · refine IsSumSq.sum fun j _ ↦ ?_
      have hx_sq : IsSumSq ((x ^ (2 * k)) ^ j) := by
        have heq : (x ^ (2 * k)) ^ j = (x ^ (k * j)) ^ 2 := by ring
        rw [heq]
        exact isSumSq_sq _
      exact ((hx_sq.mul (isSumSq_pow hs _)).mul (IsSumSq.natCast _))
    · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      have hexp : (x ^ (2 * k)) ^ (2 * m) = x ^ (2 * (2 * k * m)) := by ring
      rw [hexp, add_comm]
  rcases hdecomp with ⟨s', hs', heq⟩
  refine ⟨2 * k * m, s' + t, hs'.add ht, ?_⟩
  have htot : x ^ (2 * (2 * k * m)) + (s' + t) = (x ^ (2 * k) + s) ^ (2 * m) + t := by
    linear_combination -heq
  rwa [htot]

/-- Every element `q ∉ realRadical I` can be separated from `I` by a prime ideal `P ≥ I` that is
equal to its own real radical. -/
theorem exists_isPrime_le_of_notMem_realRadical {I : Ideal R} {q : R}
    (hq : q ∉ realRadical I) :
    ∃ P : Ideal R, P.IsPrime ∧ I ≤ P ∧ realRadical P = P ∧ q ∉ P := by
  let S : Set (Ideal R) := { J | realRadical I ≤ J ∧ realRadical J = J ∧ q ∉ J }
  have hI_mem : realRadical I ∈ S := ⟨le_rfl, realRadical_idem I, hq⟩
  obtain ⟨P, hIP, hPS, hPmax⟩ := zorn_le_nonempty₀ S
    (fun c hcS hchain y hy ↦ by
      refine ⟨sSup c, ?_, fun z hz ↦ le_sSup hz⟩
      have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
      have hrad_le : realRadical I ≤ sSup c := le_trans (hcS hy).1 (le_sSup hy)
      have hq_not : q ∉ sSup c := by
        intro hq_mem
        obtain ⟨J, hJc, hqJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hdir).mp hq_mem
        exact (hcS hJc).2.2 hqJ
      have hrad_eq : realRadical (sSup c) = sSup c := by
        refine le_antisymm ?_ (le_realRadical _)
        rintro x ⟨k, s, hs, hx_mem⟩
        obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hdir).mp hx_mem
        have hx_rad : x ∈ realRadical J := ⟨k, s, hs, hxJ⟩
        rw [(hcS hJc).2.1] at hx_rad
        exact le_sSup hJc hx_rad
      exact ⟨hrad_le, hrad_eq, hq_not⟩)
    (realRadical I) hI_mem
  have hP_prime : P.IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨fun htop ↦ hPS.2.2 (htop ▸ Submodule.mem_top), fun {a b} hab ↦ ?_⟩
    by_contra! hnot
    rcases hnot with ⟨ha, hb⟩
    let Ja := realRadical (P ⊔ Ideal.span {a})
    let Jb := realRadical (P ⊔ Ideal.span {b})
    have hPa : P ≤ Ja := le_trans le_sup_left (le_realRadical _)
    have hPb : P ≤ Jb := le_trans le_sup_left (le_realRadical _)
    have haJa : a ∈ Ja := le_realRadical _ ( Ideal.mem_sup_right (Ideal.mem_span_singleton_self a) )
    have hbJb : b ∈ Jb := le_realRadical _ ( Ideal.mem_sup_right (Ideal.mem_span_singleton_self b) )
    have hqa : q ∈ Ja := by
      by_contra hqa_not
      have hJaS : Ja ∈ S := ⟨le_trans hPS.1 hPa, realRadical_idem _, hqa_not⟩
      exact ha (hPmax hJaS hPa haJa)
    have hqb : q ∈ Jb := by
      by_contra hqb_not
      have hJbS : Jb ∈ S := ⟨le_trans hPS.1 hPb, realRadical_idem _, hqb_not⟩
      exact hb (hPmax hJbS hPb hbJb)
    obtain ⟨k₁, s₁, hs₁, hm₁⟩ := hqa
    obtain ⟨k₂, s₂, hs₂, hm₂⟩ := hqb
    obtain ⟨p₁, hp₁, u₁, hu₁, heq₁⟩ := Submodule.mem_sup.mp hm₁
    obtain ⟨p₂, hp₂, u₂, hu₂, heq₂⟩ := Submodule.mem_sup.mp hm₂
    obtain ⟨r₁, rfl⟩ := Ideal.mem_span_singleton'.mp hu₁
    obtain ⟨r₂, rfl⟩ := Ideal.mem_span_singleton'.mp hu₂
    have hprodP : (q ^ (2 * k₁) + s₁) * (q ^ (2 * k₂) + s₂) ∈ P := by
      rw [← heq₁, ← heq₂]
      have hexp : (p₁ + r₁ * a) * (p₂ + r₂ * b) =
          p₁ * (p₂ + r₂ * b) + (r₁ * a) * p₂ + (r₁ * r₂) * (a * b) := by ring
      rw [hexp]
      refine P.add_mem (P.add_mem (P.mul_mem_right _ hp₁) (P.mul_mem_left _ hp₂)) ?_
      exact P.mul_mem_left _ hab
    have hq_rad : q ∈ realRadical P := by
      refine ⟨k₁ + k₂, (q ^ k₁) ^ 2 * s₂ + (q ^ k₂) ^ 2 * s₁ + s₁ * s₂,
        (((isSumSq_sq (q ^ k₁)).mul hs₂).add ((isSumSq_sq (q ^ k₂)).mul hs₁)).add (hs₁.mul hs₂), ?_⟩
      have hprod_eq : q ^ (2 * (k₁ + k₂)) + ((q ^ k₁) ^ 2 * s₂ + (q ^ k₂) ^ 2 * s₁ + s₁ * s₂) =
          (q ^ (2 * k₁) + s₁) * (q ^ (2 * k₂) + s₂) := by ring
      rwa [hprod_eq]
    rw [hPS.2.1] at hq_rad
    exact hPS.2.2 hq_rad
  exact ⟨P, hP_prime, le_trans (le_realRadical I) hIP, hPS.2.1, hPS.2.2⟩

end CommRing

end PaperLib.Ideal

namespace PaperLib.MvPolynomial

open Polynomial SignType TauCeti.SignDetermination TauCeti.Sturm
open scoped Matrix

/-- Any ring homomorphism from a real closed ordered field into a nontrivial strictly ordered ring
is strictly monotone, because nonnegative elements of the domain are squares. -/
private theorem strictMono_of_isRealClosed {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [CommRing R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    (ι : R₁ →+* R₂) : StrictMono ι := by
  intro a b hab
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨u, hu⟩ := IsSquare.of_nonneg hsub_pos.le
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hu
    exact hsub_pos.ne' hu
  have hιu : ι u ≠ 0 := fun h ↦ hu0 (ι.injective (by simpa using h))
  have hpos : 0 < ι u * ι u := mul_self_pos.mpr hιu
  have heq : ι b - ι a = ι u * ι u := by
    rw [← map_sub, hu, map_mul]
  exact sub_pos.mp (heq ▸ hpos)

section PseudoSturm

variable {A : Type*} [CommRing A]

/-- Finite set of coefficients of `G : A[X]` up to `G.natDegree`. -/
private noncomputable def coeffsOf (G : A[X]) : Finset A :=
  by classical exact (Finset.range (G.natDegree + 1)).image G.coeff

/-- Truncate `G : A[X]` to degree at most `d`. -/
private noncomputable def truncDeg (d : ℕ) (G : A[X]) : A[X] :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (G.coeff k)

private theorem coeff_truncDeg (d : ℕ) (G : A[X]) (k : ℕ) :
    (truncDeg d G).coeff k = if k ≤ d then G.coeff k else 0 := by
  induction d with
  | zero =>
    unfold truncDeg
    rw [Finset.range_one, Finset.sum_singleton, coeff_monomial]
    by_cases hk : k = 0
    · subst hk; simp
    · have hk' : ¬ k ≤ 0 := by omega
      have hk0 : ¬ (0 = k) := by omega
      simp [hk', hk0]
  | succ d ih =>
    have hstep : truncDeg (d + 1) G =
      truncDeg d G + Polynomial.monomial (d + 1) (G.coeff (d + 1)) := by
      simp [truncDeg, Finset.sum_range_succ]
    rw [hstep, coeff_add, ih, coeff_monomial]
    by_cases hkd : k ≤ d
    · have hk1 : k ≤ d + 1 := by omega
      have hne : ¬ (d + 1 = k) := by omega
      simp [hkd, hk1, hne]
    · by_cases heq : d + 1 = k
      · subst heq
        simp [hkd]
      · have hk1 : ¬ k ≤ d + 1 := by omega
        simp [hkd, heq, hk1]

private theorem map_truncDeg_eq {K : Type*} [Semiring K] (φ : A →+* K) (d : ℕ) (G : A[X])
    (hvan : ∀ k, d < k → φ (G.coeff k) = 0) :
    (truncDeg d G).map φ = G.map φ := by
  ext k
  rw [coeff_map, coeff_map, coeff_truncDeg]
  split_ifs with hkd
  · rfl
  · rw [map_zero, (hvan k (Nat.lt_of_not_ge hkd)).symm]

private theorem sign_coeff_eq_of_coeffsOf {R₁ R₂ : Type*}
    [Semiring R₁] [LinearOrder R₁] [Semiring R₂] [LinearOrder R₂]
    {φ₁ : A →+* R₁} {φ₂ : A →+* R₂} {G : A[X]}
    (hS : ∀ a ∈ coeffsOf G, sign (φ₁ a) = sign (φ₂ a)) (k : ℕ) :
    sign (φ₁ (G.coeff k)) = sign (φ₂ (G.coeff k)) := by
  classical
  by_cases hk : k ≤ G.natDegree
  · refine hS (G.coeff k) ?_
    unfold coeffsOf
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk),
      RingHom.map_zero, RingHom.map_zero, sign_zero, sign_zero]

private theorem map_eq_zero_iff_of_coeffsOf {R₁ R₂ : Type*}
    [Semiring R₁] [LinearOrder R₁] [Semiring R₂] [LinearOrder R₂]
    {φ₁ : A →+* R₁} {φ₂ : A →+* R₂} {G : A[X]}
    (hS : ∀ a ∈ coeffsOf G, sign (φ₁ a) = sign (φ₂ a)) :
    G.map φ₁ = 0 ↔ G.map φ₂ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext k
    rw [coeff_map, coeff_zero]
    have hs := sign_coeff_eq_of_coeffsOf hS k
    have hk0 : φ₁ (G.coeff k) = 0 := by simpa [coeff_map] using congrArg (fun p ↦ p.coeff k) h
    rw [hk0, sign_zero] at hs
    exact sign_eq_zero_iff.mp hs.symm
  · ext k
    rw [coeff_map, coeff_zero]
    have hs := sign_coeff_eq_of_coeffsOf hS k
    have hk0 : φ₂ (G.coeff k) = 0 := by simpa [coeff_map] using congrArg (fun p ↦ p.coeff k) h
    rw [hk0, sign_zero] at hs
    exact sign_eq_zero_iff.mp hs

private theorem natDegree_map_eq_of_coeffsOf {R₁ R₂ : Type*}
    [Semiring R₁] [LinearOrder R₁] [Semiring R₂] [LinearOrder R₂]
    {φ₁ : A →+* R₁} {φ₂ : A →+* R₂} {G : A[X]}
    (hS : ∀ a ∈ coeffsOf G, sign (φ₁ a) = sign (φ₂ a)) :
    (G.map φ₁).natDegree = (G.map φ₂).natDegree := by
  have hzero_iff : ∀ k, (G.map φ₁).coeff k = 0 ↔ (G.map φ₂).coeff k = 0 := fun k ↦
    ⟨fun h ↦ by
        rw [coeff_map] at h ⊢
        exact sign_eq_zero_iff.mp (by rw [← sign_coeff_eq_of_coeffsOf hS k, h, sign_zero]),
      fun h ↦ by
        rw [coeff_map] at h ⊢
        exact sign_eq_zero_iff.mp (by rw [sign_coeff_eq_of_coeffsOf hS k, h, sign_zero])⟩
  refine le_antisymm ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact (hzero_iff k).mpr (coeff_eq_zero_of_natDegree_lt hk)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact (hzero_iff k).mp (coeff_eq_zero_of_natDegree_lt hk)

private theorem sign_leadingCoeff_map_eq_of_coeffsOf {R₁ R₂ : Type*}
    [Semiring R₁] [LinearOrder R₁] [Semiring R₂] [LinearOrder R₂]
    {φ₁ : A →+* R₁} {φ₂ : A →+* R₂} {G : A[X]}
    (hS : ∀ a ∈ coeffsOf G, sign (φ₁ a) = sign (φ₂ a)) :
    sign (G.map φ₁).leadingCoeff = sign (G.map φ₂).leadingCoeff := by
  rw [leadingCoeff, leadingCoeff, natDegree_map_eq_of_coeffsOf hS, coeff_map, coeff_map]
  exact sign_coeff_eq_of_coeffsOf hS _

/-- Positive-square-scaled polynomial pseudo-division over a commutative ring `A`, indexed by an
upper bound `M` on the degree of `P'`. -/
private noncomputable def pseudoRem (dQ : ℕ) (c : A) (Q' : A[X]) :
    ℕ → A[X] → A × A[X] × A[X]
  | 0, P' =>
    if dQ = 0 then
      (c ^ 2, C (c * P'.coeff 0), C (c ^ 2) * P' - C (c * P'.coeff 0) * Q')
    else
      (1, 0, P')
  | M + 1, P' =>
    if dQ ≤ M + 1 then
      let U₀ := C (c * P'.coeff (M + 1)) * X ^ (M + 1 - dQ)
      let P₁ := C (c ^ 2) * P' - U₀ * Q'
      let res := pseudoRem dQ c Q' M P₁
      (res.1 * c ^ 2, C res.1 * U₀ + res.2.1, res.2.2)
    else
      (1, 0, P')

private theorem pseudoRem_spec (dQ : ℕ) (c : A) (Q' : A[X])
    (hQ_deg : ∀ k, dQ < k → Q'.coeff k = 0) (hQ_lead : Q'.coeff dQ = c) :
    ∀ (M : ℕ) (P' : A[X]), (∀ k, M < k → P'.coeff k = 0) →
      let res := pseudoRem dQ c Q' M P'
      (∃ s : ℕ, res.1 = (c ^ 2) ^ s) ∧
        C res.1 * P' = res.2.1 * Q' + res.2.2 ∧
        (∀ k, dQ ≤ k → res.2.2.coeff k = 0) := by
  intro M
  induction M with
  | zero =>
    intro P' hP_deg
    unfold pseudoRem
    split_ifs with hdQ
    · subst hdQ
      refine ⟨⟨1, by ring⟩, by ring, fun k _ ↦ ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [coeff_sub, coeff_C_mul, coeff_C_mul, hQ_lead]
        ring
      · rw [coeff_sub, coeff_C_mul, coeff_C_mul, hP_deg k hk, hQ_deg k hk]
        ring
    · refine ⟨⟨0, by simp⟩, by simp, fun k hk ↦ hP_deg k (by omega)⟩
  | succ M ih =>
    intro P' hP_deg
    unfold pseudoRem
    split_ifs with hdQ
    · let U₀ := C (c * P'.coeff (M + 1)) * X ^ (M + 1 - dQ)
      let P₁ := C (c ^ 2) * P' - U₀ * Q'
      have hP₁_deg : ∀ k, M < k → P₁.coeff k = 0 := by
        intro k hk
        change (C (c ^ 2) * P' - (C (c * P'.coeff (M + 1)) * X ^ (M + 1 - dQ)) * Q').coeff k = 0
        rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk'
        · split_ifs with hcond
          · rw [show M + 1 - (M + 1 - dQ) = dQ by omega, hQ_lead]
            ring
          · omega
        · rw [hP_deg k hk', mul_zero]
          split_ifs with hcond
          · rw [hQ_deg _ (by omega), mul_zero, sub_self]
          · rw [mul_zero, sub_self]
      obtain ⟨⟨s, ha⟩, hid, hR_deg⟩ := ih P₁ hP₁_deg
      refine ⟨⟨s + 1, ?_⟩, ?_, hR_deg⟩
      · change (pseudoRem dQ c Q' M P₁).1 * c ^ 2 = (c ^ 2) ^ (s + 1)
        rw [ha]
        ring
      · have hid' : C (pseudoRem dQ c Q' M P₁).1 * (C (c ^ 2) * P' - U₀ * Q') =
            (pseudoRem dQ c Q' M P₁).2.1 * Q' + (pseudoRem dQ c Q' M P₁).2.2 := hid
        change C ((pseudoRem dQ c Q' M P₁).1 * c ^ 2) * P' =
          (C (pseudoRem dQ c Q' M P₁).1 * U₀ + (pseudoRem dQ c Q' M P₁).2.1) * Q' +
            (pseudoRem dQ c Q' M P₁).2.2
        rw [map_mul]
        linear_combination hid'
    · refine ⟨⟨0, by simp⟩, by simp, fun k hk ↦ hP_deg k (by omega)⟩

/-- Construct a list of polynomials in `A[X]` and a finite set of tracked coefficients in `A`
whose specializations at `φ₂` (and any sign-equivalent `φ₁`) form a valid Sturm--Tarski signed
remainder tail starting with `P, Q`. -/
private noncomputable def buildPseudoTail {R₂ : Type*} [Field R₂]
    (φ₂ : A →+* R₂) : ℕ → A[X] → A[X] → List A[X] × Finset A
  | 0, P, Q => by classical exact ([P, Q], coeffsOf P ∪ coeffsOf Q)
  | fuel + 1, P, Q => by
    classical
    let dP := (P.map φ₂).natDegree
    let dQ := (Q.map φ₂).natDegree
    let P' := truncDeg dP P
    let Q' := truncDeg dQ Q
    let c := Q'.coeff dQ
    let res := pseudoRem dQ c Q' dP P'
    let Rn := -res.2.2
    let baseS := coeffsOf P ∪ coeffsOf Q ∪ coeffsOf Rn
    exact if Rn.map φ₂ = 0 then
      ([P, Q], baseS)
    else
      let recRes := buildPseudoTail φ₂ fuel Q Rn
      (P :: recRes.1, baseS ∪ recRes.2)

private theorem buildPseudoTail_head {R₂ : Type*} [Field R₂] (φ₂ : A →+* R₂) :
    ∀ (fuel : ℕ) (P Q : A[X]), ∃ rest, (buildPseudoTail φ₂ fuel P Q).1 = P :: Q :: rest := by
  classical
  intro fuel
  induction fuel with
  | zero => intro P Q; exact ⟨[], rfl⟩
  | succ fuel ih =>
    intro P Q
    dsimp [buildPseudoTail]
    split_ifs
    · exact ⟨[], rfl⟩
    · obtain ⟨rest, hrest⟩ := ih Q _
      exact ⟨_ :: rest, by rw [hrest]⟩

private theorem buildPseudoTail_coeffs_subset {R₂ : Type*} [Field R₂]
    (φ₂ : A →+* R₂) :
    ∀ (fuel : ℕ) (P Q : A[X]) (G : A[X]),
      G ∈ (buildPseudoTail φ₂ fuel P Q).1 → coeffsOf G ⊆ (buildPseudoTail φ₂ fuel P Q).2 := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro P Q G hG
    dsimp [buildPseudoTail] at hG ⊢
    rcases List.mem_cons.mp hG with rfl | hG
    · exact Finset.subset_union_left
    · rcases List.mem_cons.mp hG with rfl | hG
      · exact Finset.subset_union_right
      · cases hG
  | succ fuel ih =>
    intro P Q G hG
    dsimp [buildPseudoTail] at hG ⊢
    split_ifs at hG ⊢ with hzero
    · rcases List.mem_cons.mp hG with rfl | hG
      · exact Finset.subset_union_left.trans Finset.subset_union_left
      · rcases List.mem_cons.mp hG with rfl | hG
        · exact Finset.subset_union_right.trans Finset.subset_union_left
        · cases hG
    · rcases List.mem_cons.mp hG with rfl | hG
      · exact (Finset.subset_union_left.trans Finset.subset_union_left).trans
          Finset.subset_union_left
      · exact (ih Q _ G hG).trans Finset.subset_union_right

private theorem buildPseudoTail_isSigned {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    (φ₁ : A →+* R₁) (φ₂ : A →+* R₂) :
    ∀ (fuel : ℕ) (P Q : A[X]),
      P.map φ₂ ≠ 0 → Q.map φ₂ ≠ 0 → (Q.map φ₂).natDegree < fuel →
      (∀ a ∈ (buildPseudoTail φ₂ fuel P Q).2, sign (φ₁ a) = sign (φ₂ a)) →
      IsSignedRemainderSeq (((buildPseudoTail φ₂ fuel P Q).1).map (Polynomial.map φ₁)) ∧
        IsSignedRemainderSeq (((buildPseudoTail φ₂ fuel P Q).1).map (Polynomial.map φ₂)) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ hlt
    omega
  | succ fuel ih =>
    intro P Q hP₂ hQ₂ hlt hS
    dsimp [buildPseudoTail] at hS ⊢
    let dP := (P.map φ₂).natDegree
    let dQ := (Q.map φ₂).natDegree
    let P' := truncDeg dP P
    let Q' := truncDeg dQ Q
    let c := Q'.coeff dQ
    let res := pseudoRem dQ c Q' dP P'
    let Rn := -res.2.2
    have hQ'_deg : ∀ k, dQ < k → Q'.coeff k = 0 := fun k hk ↦ by
      dsimp [Q']
      rw [coeff_truncDeg]
      split_ifs with hle
      · exact False.elim (hk.not_ge hle)
      · rfl
    have hP'_deg : ∀ k, dP < k → P'.coeff k = 0 := fun k hk ↦ by
      dsimp [P']
      rw [coeff_truncDeg]
      split_ifs with hle
      · exact False.elim (hk.not_ge hle)
      · rfl
    obtain ⟨⟨s, ha⟩, hid, hR_deg⟩ := pseudoRem_spec dQ c Q' hQ'_deg rfl dP P' hP'_deg
    have hc_eq : c = Q.coeff dQ := by
      dsimp [c, Q']
      rw [coeff_truncDeg]
      split_ifs with hle
      · rfl
      · exact False.elim (hle le_rfl)
    have hc₂ : φ₂ c ≠ 0 := by
      rw [hc_eq, ← coeff_map]
      exact leadingCoeff_ne_zero.mpr hQ₂
    have ha₂_pos : 0 < φ₂ res.1 := by
      rw [ha, map_pow, map_pow]
      exact pow_pos (sq_pos_of_ne_zero hc₂) s
    have hP'_map₂ : P'.map φ₂ = P.map φ₂ :=
      map_truncDeg_eq φ₂ dP P fun k hk ↦ by
        rw [← coeff_map]
        exact coeff_eq_zero_of_natDegree_lt hk
    have hQ'_map₂ : Q'.map φ₂ = Q.map φ₂ :=
      map_truncDeg_eq φ₂ dQ Q fun k hk ↦ by
        rw [← coeff_map]
        exact coeff_eq_zero_of_natDegree_lt hk
    split_ifs at hS ⊢ with hRn₂
    · have hSP : ∀ a ∈ coeffsOf P, sign (φ₁ a) = sign (φ₂ a) := fun a ha ↦
        hS a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
      have hSQ : ∀ a ∈ coeffsOf Q, sign (φ₁ a) = sign (φ₂ a) := fun a ha ↦
        hS a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
      have hSRn : ∀ a ∈ coeffsOf Rn, sign (φ₁ a) = sign (φ₂ a) := fun a ha ↦
        hS a (Finset.mem_union_right _ ha)
      have hP₁ : P.map φ₁ ≠ 0 := (map_eq_zero_iff_of_coeffsOf hSP).not.mpr hP₂
      have hRn₁ : Rn.map φ₁ = 0 := (map_eq_zero_iff_of_coeffsOf hSRn).mpr hRn₂
      have hc₁ : φ₁ c ≠ 0 := by
        have hs_c : sign (φ₁ c) = sign (φ₂ c) := by
          rw [hc_eq]
          exact sign_coeff_eq_of_coeffsOf hSQ dQ
        exact fun h0 ↦ hc₂ (sign_eq_zero_iff.mp (by rw [← hs_c, h0, sign_zero]))
      have ha₁_pos : 0 < φ₁ res.1 := by
        rw [ha, map_pow, map_pow]
        exact pow_pos (sq_pos_of_ne_zero hc₁) s
      have hP'_map₁ : P'.map φ₁ = P.map φ₁ :=
        map_truncDeg_eq φ₁ dP P fun k hk ↦ by
          have hs_k := sign_coeff_eq_of_coeffsOf hSP k
          have h₂0 : φ₂ (P.coeff k) = 0 := by
            rw [← coeff_map]
            exact coeff_eq_zero_of_natDegree_lt hk
          rw [h₂0, sign_zero] at hs_k
          exact sign_eq_zero_iff.mp hs_k
      have hQ'_map₁ : Q'.map φ₁ = Q.map φ₁ :=
        map_truncDeg_eq φ₁ dQ Q fun k hk ↦ by
          have hs_k := sign_coeff_eq_of_coeffsOf hSQ k
          have h₂0 : φ₂ (Q.coeff k) = 0 := by
            rw [← coeff_map]
            exact coeff_eq_zero_of_natDegree_lt hk
          rw [h₂0, sign_zero] at hs_k
          exact sign_eq_zero_iff.mp hs_k
      have hdvd₁ : Q.map φ₁ ∣ P.map φ₁ := by
        have hm := congrArg (Polynomial.map φ₁) hid
        simp only [Polynomial.map_mul, map_C, Polynomial.map_add, hP'_map₁, hQ'_map₁] at hm
        have hR₁ : res.2.2.map φ₁ = 0 := by
          have := congrArg Neg.neg hRn₁
          simpa [Rn, Polynomial.map_neg] using this
        rw [hR₁, add_zero] at hm
        refine ⟨C (φ₁ res.1)⁻¹ * res.2.1.map φ₁, ?_⟩
        calc P.map φ₁ = C (φ₁ res.1)⁻¹ * (C (φ₁ res.1) * P.map φ₁) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha₁_pos.ne', map_one, one_mul]
          _ = Q.map φ₁ * (C (φ₁ res.1)⁻¹ * res.2.1.map φ₁) := by rw [hm]; ring
      have hdvd₂ : Q.map φ₂ ∣ P.map φ₂ := by
        have hm := congrArg (Polynomial.map φ₂) hid
        simp only [Polynomial.map_mul, map_C, Polynomial.map_add, hP'_map₂, hQ'_map₂] at hm
        have hR₂ : res.2.2.map φ₂ = 0 := by
          have := congrArg Neg.neg hRn₂
          simpa [Rn, Polynomial.map_neg] using this
        rw [hR₂, add_zero] at hm
        refine ⟨C (φ₂ res.1)⁻¹ * res.2.1.map φ₂, ?_⟩
        calc P.map φ₂ = C (φ₂ res.1)⁻¹ * (C (φ₂ res.1) * P.map φ₂) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha₂_pos.ne', map_one, one_mul]
          _ = Q.map φ₂ * (C (φ₂ res.1)⁻¹ * res.2.1.map φ₂) := by rw [hm]; ring
      exact ⟨IsSignedRemainderSeq.pair hP₁ hdvd₁, IsSignedRemainderSeq.pair hP₂ hdvd₂⟩
    · have hSP : ∀ a ∈ coeffsOf P, sign (φ₁ a) = sign (φ₂ a) := fun a ha ↦
        hS a (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
      have hSQ : ∀ a ∈ coeffsOf Q, sign (φ₁ a) = sign (φ₂ a) := fun a ha ↦
        hS a (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
      have hSrec : ∀ a ∈ (buildPseudoTail φ₂ fuel Q Rn).2, sign (φ₁ a) = sign (φ₂ a) :=
        fun a ha ↦ hS a (Finset.mem_union_right _ ha)
      have hdQ_pos : 0 < dQ := by
        by_contra hdQ0
        have hdQ_eq : dQ = 0 := by omega
        apply hRn₂
        ext k
        rw [coeff_zero]
        change ((-res.2.2).map φ₂).coeff k = 0
        rw [coeff_map, coeff_neg, hR_deg k (by omega), neg_zero, RingHom.map_zero]
      have hRn_deg : (Rn.map φ₂).natDegree < fuel := by
        have hle : (Rn.map φ₂).natDegree ≤ dQ - 1 := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro k hk
          change ((-res.2.2).map φ₂).coeff k = 0
          rw [coeff_map, coeff_neg, hR_deg k (by omega), neg_zero, RingHom.map_zero]
        omega
      obtain ⟨hrec₁, hrec₂⟩ := ih Q Rn hQ₂ hRn₂ hRn_deg hSrec
      obtain ⟨rest, hrest⟩ := buildPseudoTail_head φ₂ fuel Q Rn
      have hP₁ : P.map φ₁ ≠ 0 := (map_eq_zero_iff_of_coeffsOf hSP).not.mpr hP₂
      have hc₁ : φ₁ c ≠ 0 := by
        have hs_c : sign (φ₁ c) = sign (φ₂ c) := by
          rw [hc_eq]
          exact sign_coeff_eq_of_coeffsOf hSQ dQ
        exact fun h0 ↦ hc₂ (sign_eq_zero_iff.mp (by rw [← hs_c, h0, sign_zero]))
      have ha₁_pos : 0 < φ₁ res.1 := by
        rw [ha, map_pow, map_pow]
        exact pow_pos (sq_pos_of_ne_zero hc₁) s
      have hP'_map₁ : P'.map φ₁ = P.map φ₁ :=
        map_truncDeg_eq φ₁ dP P fun k hk ↦ by
          have hs_k := sign_coeff_eq_of_coeffsOf hSP k
          have h₂0 : φ₂ (P.coeff k) = 0 := by
            rw [← coeff_map]
            exact coeff_eq_zero_of_natDegree_lt hk
          rw [h₂0, sign_zero] at hs_k
          exact sign_eq_zero_iff.mp hs_k
      have hQ'_map₁ : Q'.map φ₁ = Q.map φ₁ :=
        map_truncDeg_eq φ₁ dQ Q fun k hk ↦ by
          have hs_k := sign_coeff_eq_of_coeffsOf hSQ k
          have h₂0 : φ₂ (Q.coeff k) = 0 := by
            rw [← coeff_map]
            exact coeff_eq_zero_of_natDegree_lt hk
          rw [h₂0, sign_zero] at hs_k
          exact sign_eq_zero_iff.mp hs_k
      have hrel₁ : IsRemainder (P.map φ₁) (Q.map φ₁) (Rn.map φ₁) := by
        refine IsRemainder.of_identity (φ₁ res.1) 1 (res.2.1.map φ₁) ha₁_pos zero_lt_one ?_
        have hm := congrArg (Polynomial.map φ₁) hid
        simp only [Polynomial.map_mul, map_C, Polynomial.map_add, hP'_map₁, hQ'_map₁] at hm
        dsimp [Rn]
        rw [Polynomial.map_neg, map_one, one_mul, sub_neg_eq_add]
        exact hm
      have hrel₂ : IsRemainder (P.map φ₂) (Q.map φ₂) (Rn.map φ₂) := by
        refine IsRemainder.of_identity (φ₂ res.1) 1 (res.2.1.map φ₂) ha₂_pos zero_lt_one ?_
        have hm := congrArg (Polynomial.map φ₂) hid
        simp only [Polynomial.map_mul, map_C, Polynomial.map_add, hP'_map₂, hQ'_map₂] at hm
        dsimp [Rn]
        rw [Polynomial.map_neg, map_one, one_mul, sub_neg_eq_add]
        exact hm
      rw [hrest] at hrec₁ hrec₂ ⊢
      simp only [List.map_cons] at hrec₁ hrec₂ ⊢
      exact ⟨IsSignedRemainderSeq.cons hP₁ hrel₁ hrec₁,
        IsSignedRemainderSeq.cons hP₂ hrel₂ hrec₂⟩

/-- Finite set of coefficients in `A` whose signs determine `tarskiQuery (P.map φ) (F.map φ)` for a
root polynomial `P` with `P.map φ₂ ≠ 0` and query `F`. -/
private noncomputable def tarskiCoeffs {R₂ : Type*} [Field R₂] (φ₂ : A →+* R₂)
    (P F : A[X]) : Finset A := by
  classical
  let Q₀ := F * P.derivative
  exact if Q₀.map φ₂ = 0 then
    coeffsOf P ∪ coeffsOf Q₀
  else
    let res := buildPseudoTail φ₂ ((Q₀.map φ₂).natDegree + 1) P Q₀
    coeffsOf F ∪ res.2

private theorem tarskiQuery_map_eq_of_tarskiCoeffs {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    (φ₁ : A →+* R₁) (φ₂ : A →+* R₂) {P F : A[X]} (hP₂ : P.map φ₂ ≠ 0)
    (hS : ∀ a ∈ tarskiCoeffs φ₂ P F, sign (φ₁ a) = sign (φ₂ a)) :
    tarskiQuery (P.map φ₁) (F.map φ₁) = tarskiQuery (P.map φ₂) (F.map φ₂) := by
  classical
  dsimp [tarskiCoeffs] at hS
  let Q₀ := F * P.derivative
  have hQ₀_map₁ : Q₀.map φ₁ = F.map φ₁ * (P.map φ₁).derivative := by
    simp [Q₀, Polynomial.derivative_map]
  have hQ₀_map₂ : Q₀.map φ₂ = F.map φ₂ * (P.map φ₂).derivative := by
    simp [Q₀, Polynomial.derivative_map]
  split_ifs at hS with hQ₀₂
  · have hSP : ∀ a ∈ coeffsOf P, sign (φ₁ a) = sign (φ₂ a) := fun a ha ↦
      hS a (Finset.mem_union_left _ ha)
    have hSQ₀ : ∀ a ∈ coeffsOf Q₀, sign (φ₁ a) = sign (φ₂ a) := fun a ha ↦
      hS a (Finset.mem_union_right _ ha)
    have hP₁ : P.map φ₁ ≠ 0 := (map_eq_zero_iff_of_coeffsOf hSP).not.mpr hP₂
    have hQ₀₁ : Q₀.map φ₁ = 0 := (map_eq_zero_iff_of_coeffsOf hSQ₀).mpr hQ₀₂
    have hseed₁ : IsTarskiSeed (P.map φ₁) (F.map φ₁) 0 := by
      rw [← hQ₀₁, hQ₀_map₁]
      exact IsTarskiSeed.mul_derivative _ _
    have hseed₂ : IsTarskiSeed (P.map φ₂) (F.map φ₂) 0 := by
      rw [← hQ₀₂, hQ₀_map₂]
      exact IsTarskiSeed.mul_derivative _ _
    have h1 := sum_sign_univ (IsSignedRemainderSeq.singleton hP₁) (by simpa using hseed₁)
    have h2 := sum_sign_univ (IsSignedRemainderSeq.singleton hP₂) (by simpa using hseed₂)
    rw [tarskiQuery_eq_sum, tarskiQuery_eq_sum, ← h1, ← h2]
    simp
  · let fuel := (Q₀.map φ₂).natDegree + 1
    let res := buildPseudoTail φ₂ fuel P Q₀
    have hSres : ∀ a ∈ res.2, sign (φ₁ a) = sign (φ₂ a) := fun a ha ↦
      hS a (Finset.mem_union_right _ ha)
    obtain ⟨hseq₁, hseq₂⟩ := buildPseudoTail_isSigned φ₁ φ₂ fuel P Q₀ hP₂ hQ₀₂
      (Nat.lt_succ_self _) hSres
    obtain ⟨rest, hrest⟩ := buildPseudoTail_head φ₂ fuel P Q₀
    have hseed₁ : IsTarskiSeed (P.map φ₁) (F.map φ₁) (Q₀.map φ₁) := by
      rw [hQ₀_map₁]
      exact IsTarskiSeed.mul_derivative _ _
    have hseed₂ : IsTarskiSeed (P.map φ₂) (F.map φ₂) (Q₀.map φ₂) := by
      rw [hQ₀_map₂]
      exact IsTarskiSeed.mul_derivative _ _
    have htop : signVariationsAtTop (res.1.map (Polynomial.map φ₁)) =
        signVariationsAtTop (res.1.map (Polynomial.map φ₂)) := by
      rw [signVariationsAtTop_def, signVariationsAtTop_def]
      apply List.signVariations_congr
      simp only [List.map_map, Function.comp_def]
      refine List.map_congr_left fun G hG ↦ ?_
      exact sign_leadingCoeff_map_eq_of_coeffsOf fun a ha ↦
        hSres a (buildPseudoTail_coeffs_subset φ₂ fuel P Q₀ G hG ha)
    have hbot : signVariationsAtBot (res.1.map (Polynomial.map φ₁)) =
        signVariationsAtBot (res.1.map (Polynomial.map φ₂)) := by
      rw [signVariationsAtBot_def, signVariationsAtBot_def]
      apply List.signVariations_congr
      simp only [List.map_map, Function.comp_def]
      refine List.map_congr_left fun G hG ↦ ?_
      have hSG : ∀ a ∈ coeffsOf G, sign (φ₁ a) = sign (φ₂ a) := fun a ha ↦
        hSres a (buildPseudoTail_coeffs_subset φ₂ fuel P Q₀ G hG ha)
      rw [sign_mul, sign_mul, sign_leadingCoeff_map_eq_of_coeffsOf hSG,
        natDegree_map_eq_of_coeffsOf hSG]
      have hpar : ∀ k : ℕ, sign ((-1 : R₁) ^ k) = sign ((-1 : R₂) ^ k) := by
        intro k
        rcases Nat.even_or_odd k with hk | hk
        · rw [hk.neg_one_pow, hk.neg_one_pow, sign_one, sign_one]
        · rw [hk.neg_one_pow, hk.neg_one_pow, Left.sign_neg, Left.sign_neg, sign_one, sign_one]
      rw [hpar]
    rw [hrest] at hseq₁ hseq₂ htop hbot
    simp only [List.map_cons] at hseq₁ hseq₂ htop hbot
    have h1 := sum_sign_univ hseq₁ (by simpa using hseed₁)
    have h2 := sum_sign_univ hseq₂ (by simpa using hseed₂)
    rw [tarskiQuery_eq_sum, tarskiQuery_eq_sum, ← h1, ← h2, hbot, htop]

end PseudoSturm

/-- Univariate induction step: simultaneous sign conditions over `Fin n` lift to `Fin (n + 1)`
between real closed ordered fields. -/
private theorem exists_eval_sign_eq_fin {R₁ : Type u₁} {R₂ : Type u₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    (ι : R₁ →+* R₂) :
    ∀ (n : ℕ) {J : Type u₁} [Finite J]
      (P : J → MvPolynomial (Fin n) R₁) (x₂ : Fin n → R₂),
      ∃ x₁ : Fin n → R₁, ∀ j,
        sign (MvPolynomial.eval x₁ (P j)) = sign (MvPolynomial.eval₂ ι x₂ (P j)) := by
  classical
  have hmono : StrictMono ι := strictMono_of_isRealClosed ι
  intro n
  induction n with
  | zero =>
    intro J _ P x₂
    refine ⟨Fin.elim0, fun j ↦ ?_⟩
    have hconst : ∀ f : MvPolynomial (Fin 0) R₁,
        MvPolynomial.eval₂ ι x₂ f = ι (MvPolynomial.eval Fin.elim0 f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i _ => exact Fin.elim0 i
    rw [hconst (P j), hmono.sign_comp]
  | succ n ih =>
    intro J _ P x₂
    cases nonempty_fintype J
    let A := MvPolynomial (Fin n) R₁
    let φ₂ : A →+* R₂ := MvPolynomial.eval₂Hom ι (Fin.tail x₂)
    let t₂ : R₂ := x₂ 0
    let Q_A : J → A[X] := fun j ↦ MvPolynomial.finSuccEquiv R₁ n (P j)
    let Q₂ : J → R₂[X] := fun j ↦ (Q_A j).map φ₂
    let σ : J → SignType := fun j ↦ sign ((Q₂ j).eval t₂)
    have hQ₂_eval : ∀ j, (Q₂ j).eval t₂ = MvPolynomial.eval₂ ι x₂ (P j) := by
      intro j
      have hcons : Fin.cons t₂ (Fin.tail x₂) = x₂ := Fin.cons_self_tail x₂
      simpa [Q₂, Q_A, φ₂, t₂, hcons] using
        MvPolynomial.polynomial_eval_map_finSuccEquiv ι (Fin.tail x₂) t₂ (P j)
    let P_prod : A[X] :=
      ∏ j ∈ Finset.univ.filter (fun j ↦ (Q_A j).map φ₂ ≠ 0), Q_A j
    have hP_prod_map₂ : P_prod.map φ₂ = sampleProduct Q₂ := by
      simp [P_prod, sampleProduct_def, Polynomial.map_prod, Q₂]
    have hP_prod_ne₂ : P_prod.map φ₂ ≠ 0 := by
      rw [hP_prod_map₂]
      exact sampleProduct_ne_zero Q₂
    let D_prod : A[X] := P_prod.derivative
    let F_exp : (J → Fin 3) → A[X] := fun e ↦ ∏ j, (Q_A j) ^ (e j).val
    let S_inputs : Finset A := Finset.univ.biUnion fun j ↦ coeffsOf (Q_A j)
    let S_roots : Finset A := Finset.univ.biUnion fun e ↦ tarskiCoeffs φ₂ P_prod (F_exp e)
    let S_deriv : Finset A :=
      if D_prod.map φ₂ = 0 then coeffsOf D_prod
      else Finset.univ.biUnion fun e ↦ tarskiCoeffs φ₂ D_prod (F_exp e)
    let S_all : Finset A := S_inputs ∪ S_roots ∪ S_deriv
    obtain ⟨y₁, hy₁⟩ := ih (fun a : S_all ↦ a.val) (Fin.tail x₂)
    let φ₁ : A →+* R₁ := MvPolynomial.eval₂Hom (RingHom.id R₁) y₁
    have hS_all : ∀ a ∈ S_all, sign (φ₁ a) = sign (φ₂ a) := fun a ha ↦ by
      have h1 : φ₁ a = MvPolynomial.eval y₁ a := MvPolynomial.eval₂_id a
      have h2 : φ₂ a = MvPolynomial.eval₂ ι (Fin.tail x₂) a := rfl
      rw [h1, h2]
      exact hy₁ ⟨a, ha⟩
    have hS_in : ∀ j, ∀ a ∈ coeffsOf (Q_A j), sign (φ₁ a) = sign (φ₂ a) := fun j a ha ↦
      hS_all a (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩)))
    let Q₁ : J → R₁[X] := fun j ↦ (Q_A j).map φ₁
    have hQ_zero_iff : ∀ j, Q₁ j = 0 ↔ Q₂ j = 0 := fun j ↦
      map_eq_zero_iff_of_coeffsOf (hS_in j)
    have hP_prod_map₁ : P_prod.map φ₁ = sampleProduct Q₁ := by
      have hfilt : (Finset.univ.filter fun j ↦ Q₁ j ≠ 0) =
          Finset.univ.filter (fun j ↦ (Q_A j).map φ₂ ≠ 0) := by
        ext j
        simp [Q₂, hQ_zero_iff j]
      simp [P_prod, sampleProduct_def, Polynomial.map_prod, Q₁, hfilt]
    suffices h_uni : ∃ t₁ : R₁, ∀ j, sign ((Q₁ j).eval t₁) = σ j by
      obtain ⟨t₁, ht₁⟩ := h_uni
      refine ⟨Fin.cons t₁ y₁, fun j ↦ ?_⟩
      have hQ₁_eval : (Q₁ j).eval t₁ = MvPolynomial.eval (Fin.cons t₁ y₁) (P j) := by
        simpa [Q₁, Q_A, φ₁, MvPolynomial.eval₂_id] using
          MvPolynomial.polynomial_eval_map_finSuccEquiv (RingHom.id R₁) y₁ t₁ (P j)
      rw [← hQ₁_eval, ht₁ j, ← hQ₂_eval j]
    obtain ⟨y₂, hy₂_mem, hy₂_sign⟩ := exists_mem_signSamples_sign_eq Q₂ t₂
    have hy₂_σ : ∀ j, sign ((Q₂ j).eval y₂) = σ j := hy₂_sign
    rcases (sampleProduct Q₂).mem_signSamples y₂ |>.mp hy₂_mem with
        hroot | hderiv | hbot_pt | htop_pt
    · -- Case 1: `y₂` is a root of `sampleProduct Q₂`.
      have hpos₂ : 0 < Finset.signCount (sampleProduct Q₂).roots.toFinset Q₂ σ :=
        (Finset.signCount_pos _ _ _).mpr ⟨y₂, hroot, hy₂_σ⟩
      have htq_eq : (fun e : J → Fin 3 ↦
          (tarskiQuery (sampleProduct Q₁) (∏ j, Q₁ j ^ (e j).val) : ℚ)) =
          fun e : J → Fin 3 ↦
            (tarskiQuery (sampleProduct Q₂) (∏ j, Q₂ j ^ (e j).val) : ℚ) := by
        ext e
        have hF₁ : (F_exp e).map φ₁ = ∏ j, Q₁ j ^ (e j).val := by
          simp [F_exp, Polynomial.map_prod, Q₁]
        have hF₂ : (F_exp e).map φ₂ = ∏ j, Q₂ j ^ (e j).val := by
          simp [F_exp, Polynomial.map_prod, Q₂]
        rw [← hP_prod_map₁, ← hP_prod_map₂, ← hF₁, ← hF₂]
        exact congrArg Int.cast (tarskiQuery_map_eq_of_tarskiCoeffs φ₁ φ₂ hP_prod_ne₂ fun a ha ↦
          hS_all a (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, ha⟩))))
      have hcnt_eq : (Finset.signCount (sampleProduct Q₁).roots.toFinset Q₁ σ : ℚ) =
          (Finset.signCount (sampleProduct Q₂).roots.toFinset Q₂ σ : ℚ) := by
        have hm₁ := congrFun (Polynomial.fullInverse_mulVec_tarskiQuery (sampleProduct Q₁) Q₁) σ
        have hm₂ := congrFun (Polynomial.fullInverse_mulVec_tarskiQuery (sampleProduct Q₂) Q₂) σ
        rw [← hm₁, ← hm₂, htq_eq]
      have hpos₁ : 0 < Finset.signCount (sampleProduct Q₁).roots.toFinset Q₁ σ := by
        exact_mod_cast (hcnt_eq ▸ (Nat.cast_pos.mpr hpos₂))
      obtain ⟨t₁, _, ht₁⟩ := (Finset.signCount_pos _ _ _).mp hpos₁
      exact ⟨t₁, ht₁⟩
    · -- Case 2: `y₂` is a root of `(sampleProduct Q₂).derivative`.
      have hD_map₂ : D_prod.map φ₂ = (sampleProduct Q₂).derivative := by
        rw [← hP_prod_map₂]
        exact (Polynomial.derivative_map P_prod φ₂).symm
      have hD_map₁ : D_prod.map φ₁ = (sampleProduct Q₁).derivative := by
        rw [← hP_prod_map₁]
        exact (Polynomial.derivative_map P_prod φ₁).symm
      have hD_ne₂ : D_prod.map φ₂ ≠ 0 := by
        intro h0
        rw [← hD_map₂, h0] at hderiv
        simp at hderiv
      have hpos₂ : 0 < Finset.signCount (D_prod.map φ₂).roots.toFinset Q₂ σ := by
        rw [hD_map₂]
        exact (Finset.signCount_pos _ _ _).mpr ⟨y₂, hderiv, hy₂_σ⟩
      have htq_eq : (fun e : J → Fin 3 ↦
          (tarskiQuery (D_prod.map φ₁) (∏ j, Q₁ j ^ (e j).val) : ℚ)) =
          fun e : J → Fin 3 ↦
            (tarskiQuery (D_prod.map φ₂) (∏ j, Q₂ j ^ (e j).val) : ℚ) := by
        ext e
        have hF₁ : (F_exp e).map φ₁ = ∏ j, Q₁ j ^ (e j).val := by
          simp [F_exp, Polynomial.map_prod, Q₁]
        have hF₂ : (F_exp e).map φ₂ = ∏ j, Q₂ j ^ (e j).val := by
          simp [F_exp, Polynomial.map_prod, Q₂]
        rw [← hF₁, ← hF₂]
        refine congrArg Int.cast (tarskiQuery_map_eq_of_tarskiCoeffs φ₁ φ₂ hD_ne₂ fun a ha ↦ ?_)
        refine hS_all a (Finset.mem_union_right _ ?_)
        dsimp [S_deriv]
        split_ifs with h0
        · exact False.elim (hD_ne₂ h0)
        · exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, ha⟩
      have hcnt_eq : (Finset.signCount (D_prod.map φ₁).roots.toFinset Q₁ σ : ℚ) =
          (Finset.signCount (D_prod.map φ₂).roots.toFinset Q₂ σ : ℚ) := by
        have hm₁ := congrFun (Polynomial.fullInverse_mulVec_tarskiQuery (D_prod.map φ₁) Q₁) σ
        have hm₂ := congrFun (Polynomial.fullInverse_mulVec_tarskiQuery (D_prod.map φ₂) Q₂) σ
        rw [← hm₁, ← hm₂, htq_eq]
      have hpos₁ : 0 < Finset.signCount (D_prod.map φ₁).roots.toFinset Q₁ σ := by
        exact_mod_cast (hcnt_eq ▸ (Nat.cast_pos.mpr hpos₂))
      obtain ⟨t₁, _, ht₁⟩ := (Finset.signCount_pos _ _ _).mp hpos₁
      exact ⟨t₁, ht₁⟩
    · -- Case 3: `y₂` is the negative outer sample `-((∑ z ∈ roots, |z|) + 1)`.
      obtain ⟨B₁, hB₁⟩ := List.exists_signs_atBot ((Finset.univ : Finset J).toList.map Q₁)
      refine ⟨B₁ - 1, fun j ↦ ?_⟩
      have hmem₁ : Q₁ j ∈ (Finset.univ : Finset J).toList.map Q₁ :=
        List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
      have hs₁ := hB₁ (Q₁ j) hmem₁ (B₁ - 1) (sub_one_lt B₁)
      rw [hs₁, ← hy₂_σ j]
      by_cases hQj : Q₂ j = 0
      · have hQ₁j : Q₁ j = 0 := (hQ_zero_iff j).mpr hQj
        simp [hQj, hQ₁j]
      · obtain ⟨B₂, hB₂⟩ := Polynomial.exists_sign_atBot (Q₂ j)
        let w := min y₂ B₂ - 1
        have hwB₂ : w < B₂ := lt_of_lt_of_le (sub_one_lt _) (min_le_right _ _)
        have hwy₂ : w ≤ y₂ := (sub_one_lt _).le.trans (min_le_left _ _)
        have hno_root : ∀ z ∈ Set.Icc w y₂, (Q₂ j).eval z ≠ 0 := by
          intro z hz hz0
          have hpz : (sampleProduct Q₂).eval z = 0 :=
            eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q₂ hQj) hz0
          have hz_mem : z ∈ (sampleProduct Q₂).roots.toFinset :=
            Multiset.mem_toFinset.mpr ((mem_roots (sampleProduct_ne_zero Q₂)).mpr hpz)
          have habs : |z| ≤ ∑ u ∈ (sampleProduct Q₂).roots.toFinset, |u| :=
            Finset.single_le_sum (fun u _ ↦ abs_nonneg u) hz_mem
          have hneg_abs := neg_abs_le z
          have hlt : y₂ < z := by linarith [hbot_pt]
          exact hlt.not_ge hz.2
        have hconst := (Q₂ j).sign_eval_const hwy₂ hno_root
        rw [← hconst, hB₂ w hwB₂, sign_mul, sign_mul,
          sign_leadingCoeff_map_eq_of_coeffsOf (hS_in j),
          natDegree_map_eq_of_coeffsOf (hS_in j)]
        rcases Nat.even_or_odd (Q₂ j).natDegree with hk | hk
        · rw [hk.neg_one_pow, hk.neg_one_pow, sign_one, sign_one]
        · rw [hk.neg_one_pow, hk.neg_one_pow, Left.sign_neg, Left.sign_neg, sign_one, sign_one]
    · -- Case 4: `y₂` is the positive outer sample `(∑ z ∈ roots, |z|) + 1`.
      obtain ⟨B₁, hB₁⟩ := List.exists_signs_atTop ((Finset.univ : Finset J).toList.map Q₁)
      refine ⟨B₁ + 1, fun j ↦ ?_⟩
      have hmem₁ : Q₁ j ∈ (Finset.univ : Finset J).toList.map Q₁ :=
        List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
      have hs₁ := hB₁ (Q₁ j) hmem₁ (B₁ + 1) (lt_add_one B₁)
      rw [hs₁, ← hy₂_σ j]
      by_cases hQj : Q₂ j = 0
      · have hQ₁j : Q₁ j = 0 := (hQ_zero_iff j).mpr hQj
        simp [hQj, hQ₁j]
      · obtain ⟨B₂, hB₂⟩ := Polynomial.exists_sign_atTop (Q₂ j)
        let w := max y₂ B₂ + 1
        have hwB₂ : B₂ < w := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
        have hy₂w : y₂ ≤ w := (le_max_left _ _).trans (lt_add_one _).le
        have hno_root : ∀ z ∈ Set.Icc y₂ w, (Q₂ j).eval z ≠ 0 := by
          intro z hz hz0
          have hpz : (sampleProduct Q₂).eval z = 0 :=
            eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q₂ hQj) hz0
          have hz_mem : z ∈ (sampleProduct Q₂).roots.toFinset :=
            Multiset.mem_toFinset.mpr ((mem_roots (sampleProduct_ne_zero Q₂)).mpr hpz)
          have habs : |z| ≤ ∑ u ∈ (sampleProduct Q₂).roots.toFinset, |u| :=
            Finset.single_le_sum (fun u _ ↦ abs_nonneg u) hz_mem
          have hle_abs := le_abs_self z
          have hlt : z < y₂ := by linarith [htop_pt]
          exact hlt.not_ge hz.1
        have hconst := (Q₂ j).sign_eval_const hy₂w hno_root
        rw [hconst, hB₂ w hwB₂, sign_leadingCoeff_map_eq_of_coeffsOf (hS_in j)]

/-- **Existential Sign Transfer between Real Closed Fields.** Given a ring homomorphism
`ι : R₁ →+* R₂` between real closed ordered fields, a finite variable set `σ`, and a finite family
`P : J → MvPolynomial σ R₁`, any sign assignment realized at a point `x₂ : σ → R₂` is also realized
at a point `x₁ : σ → R₁`. -/
theorem exists_eval_sign_eq_of_isRealClosed {R₁ : Type u₁} {R₂ : Type u₂} {σ J : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    [Finite σ] [Finite J] (ι : R₁ →+* R₂) (P : J → MvPolynomial σ R₁) (x₂ : σ → R₂) :
    ∃ x₁ : σ → R₁, ∀ j,
      SignType.sign (MvPolynomial.eval x₁ (P j)) =
        SignType.sign (MvPolynomial.eval₂ ι x₂ (P j)) := by
  classical
  obtain ⟨m, ⟨eJ⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let P' : ULift.{u₁} (Fin m) → MvPolynomial (Fin n) R₁ :=
    fun idx ↦ MvPolynomial.rename e (P (eJ.symm idx.down))
  let x₂' : Fin n → R₂ := x₂ ∘ e.symm
  obtain ⟨x₁', hx₁'⟩ := exists_eval_sign_eq_fin ι n P' x₂'
  refine ⟨x₁' ∘ e, fun j ↦ ?_⟩
  have hspec := hx₁' (ULift.up (eJ j))
  have hev₁ : MvPolynomial.eval (x₁' ∘ e) (P j) =
      MvPolynomial.eval x₁' (P' (ULift.up (eJ j))) := by
    simp [P', MvPolynomial.eval_rename]
  have hev₂ : MvPolynomial.eval₂ ι x₂ (P j) =
      MvPolynomial.eval₂ ι x₂' (P' (ULift.up (eJ j))) := by
    simp [P', x₂', MvPolynomial.eval₂_rename, Function.comp_def]
  rw [hev₁, hev₂, hspec]

/-- Over any strictly ordered field `R`, the real radical of an ideal `I` of `MvPolynomial σ R`
vanishes at every point of `MvPolynomial.zeroLocus R I`. -/
theorem realRadical_le_vanishingIdeal_zeroLocus {R σ : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (I : Ideal (MvPolynomial σ R)) :
    PaperLib.Ideal.realRadical I ≤
      MvPolynomial.vanishingIdeal R (MvPolynomial.zeroLocus R I) := by
  have hsum_nonneg : ∀ t : MvPolynomial σ R, IsSumSq t → ∀ x : σ → R,
      0 ≤ MvPolynomial.aeval x t := by
    intro t ht x
    induction ht with
    | zero => simp
    | @sq_add a _ _ ih =>
      rw [map_add, map_mul]
      exact add_nonneg (mul_self_nonneg _) ih
  rintro p ⟨k, s, hs, hm⟩ x hx
  have hev : MvPolynomial.aeval x (p ^ (2 * k) + s) = 0 := hx _ hm
  rw [map_add, map_pow] at hev
  have hs_nonneg : 0 ≤ MvPolynomial.aeval x s := hsum_nonneg s hs x
  have hpow_sq : (MvPolynomial.aeval x p) ^ (2 * k) = ((MvPolynomial.aeval x p) ^ k) ^ 2 := by
    ring
  have hpow_nonneg : 0 ≤ (MvPolynomial.aeval x p) ^ (2 * k) := by
    rw [hpow_sq]
    exact sq_nonneg _
  have hpow_zero : (MvPolynomial.aeval x p) ^ (2 * k) = 0 :=
    le_antisymm (by linarith) hpow_nonneg
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [mul_zero, pow_zero] at hpow_zero
    exact False.elim (one_ne_zero hpow_zero)
  · exact (pow_eq_zero_iff (by omega)).mp hpow_zero

private theorem lift_isSumSq_quotient {A : Type*} [CommRing A] (P : Ideal A) {t : A ⧸ P}
    (ht : IsSumSq t) : ∃ tA : A, IsSumSq tA ∧ Ideal.Quotient.mk P tA = t := by
  induction ht with
  | zero => exact ⟨0, IsSumSq.zero, map_zero _⟩
  | @sq_add a _ _ ih =>
    obtain ⟨aA, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨sA, hsA, rfl⟩ := ih
    exact ⟨aA * aA + sA, IsSumSq.sq_add aA hsA, by simp⟩

/-- If `P` is a prime ideal of `A` satisfying `realRadical P = P`, then `-1` is not a sum of
squares in `FractionRing (A ⧸ P)`. -/
private theorem isPreordering_sumSq_fractionRing_quotient {A : Type*} [CommRing A]
    (P : Ideal A) [P.IsPrime] (hP : PaperLib.Ideal.realRadical P = P) :
    (Subsemiring.sumSq (FractionRing (A ⧸ P))).IsPreordering where
  mem_of_isSquare hx := Subsemiring.mem_sumSq.mpr hx.isSumSq
  neg_one_notMem := by
    rw [Subsemiring.mem_sumSq]
    intro hs
    let D := A ⧸ P
    let K := FractionRing D
    have hclear : ∀ {x : K}, IsSumSq x →
        ∃ (d : D) (t : D), d ≠ 0 ∧ IsSumSq t ∧
          (algebraMap D K d) ^ 2 * x = algebraMap D K t := by
      intro x hx
      induction hx with
      | zero =>
        exact ⟨1, 0, one_ne_zero, IsSumSq.zero, by simp⟩
      | @sq_add a s _ ih =>
        obtain ⟨d₂, t₂, hd₂, ht₂, heq₂⟩ := ih
        obtain ⟨⟨n₁, d₁⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors D) a
        have hd₁ : (d₁ : D) ≠ 0 := nonZeroDivisors.ne_zero d₁.property
        have hd₁K : algebraMap D K (d₁ : D) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d₁.property
        refine ⟨(d₁ : D) * d₂, (n₁ * d₂) * (n₁ * d₂) + (d₁ : D) ^ 2 * t₂,
          mul_ne_zero hd₁ hd₂,
          IsSumSq.sq_add (n₁ * d₂) ((PaperLib.Ideal.isSumSq_sq (d₁ : D)).mul ht₂), ?_⟩
        have hmk : IsLocalization.mk' K n₁ d₁ * algebraMap D K (d₁ : D) = algebraMap D K n₁ :=
          (mul_comm _ _).trans (IsLocalization.mk'_spec' K n₁ d₁)
        simp only [map_mul, map_pow, map_add]
        calc (algebraMap D K (d₁ : D) * algebraMap D K d₂) ^ 2 *
              (IsLocalization.mk' K n₁ d₁ * IsLocalization.mk' K n₁ d₁ + s)
            = (IsLocalization.mk' K n₁ d₁ * algebraMap D K (d₁ : D)) *
                (IsLocalization.mk' K n₁ d₁ * algebraMap D K (d₁ : D)) *
                (algebraMap D K d₂) ^ 2 +
              (algebraMap D K (d₁ : D)) ^ 2 * ((algebraMap D K d₂) ^ 2 * s) := by ring
          _ = algebraMap D K n₁ * algebraMap D K d₂ *
                (algebraMap D K n₁ * algebraMap D K d₂) +
              algebraMap D K (d₁ : D) ^ 2 * algebraMap D K t₂ := by
              rw [hmk, heq₂]
              ring
    obtain ⟨d, t, hd_ne, ht, heq⟩ := hclear hs
    have hdt0 : d ^ 2 + t = 0 := by
      apply IsFractionRing.injective D K
      rw [map_add, map_pow, map_zero]
      linear_combination -heq
    obtain ⟨dA, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨tA, htA, rfl⟩ := lift_isSumSq_quotient P ht
    have hmemP : dA ^ (2 * 1) + tA ∈ P := by
      rw [mul_one, ← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow]
      exact hdt0
    have hd_rad : dA ∈ PaperLib.Ideal.realRadical P := ⟨1, tA, htA, hmemP⟩
    rw [hP] at hd_rad
    exact hd_ne ((Ideal.Quotient.eq_zero_iff_mem).mpr hd_rad)

/-- **The Real Nullstellensatz.** Over any real closed ordered field `R` and finite variable set
`σ`, the vanishing ideal of the zero locus `MvPolynomial.zeroLocus R I` equals
`PaperLib.Ideal.realRadical I`. -/
theorem vanishingIdeal_zeroLocus_eq_realRadical {R σ : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) :
    MvPolynomial.vanishingIdeal R (MvPolynomial.zeroLocus R I) =
      PaperLib.Ideal.realRadical I := by
  refine le_antisymm ?_ (realRadical_le_vanishingIdeal_zeroLocus I)
  intro q hq_van
  by_contra hq_not
  obtain ⟨P, hP_prime, hIP, hP_rad, hqP⟩ :=
    PaperLib.Ideal.exists_isPrime_le_of_notMem_realRadical hq_not
  have : P.IsPrime := hP_prime
  let D := MvPolynomial σ R ⧸ P
  let K := FractionRing D
  have hpre : (Subsemiring.sumSq K).IsPreordering :=
    isPreordering_sumSq_fractionRing_quotient P hP_rad
  obtain ⟨oK, hsoK, _⟩ := hpre.exists_linearOrder
  let : LinearOrder K := oK
  have : IsStrictOrderedRing K := hsoK
  obtain ⟨F, fF, oF, hsoF, hrcF, ιKF, _, _⟩ := TauCeti.RealClosure.exists_realClosure K
  let : Field F := fF
  let : LinearOrder F := oF
  have : IsStrictOrderedRing F := hsoF
  have : IsRealClosed F := hrcF
  let π : MvPolynomial σ R →+* F := ιKF.comp ((algebraMap D K).comp (Ideal.Quotient.mk P))
  let ιRF : R →+* F := π.comp MvPolynomial.C
  let xF : σ → F := fun i ↦ π (MvPolynomial.X i)
  have hπ_eq : ∀ f : MvPolynomial σ R, MvPolynomial.eval₂ ιRF xF f = π f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C r => simp [ιRF]
    | add f₁ f₂ hf₁ hf₂ => simp [hf₁, hf₂]
    | mul_X f₁ i hf₁ => simp [hf₁, xF]
  have hnoeth : IsNoetherianRing (MvPolynomial σ R) := inferInstance
  obtain ⟨S, hS_span⟩ := (isNoetherianRing_iff_ideal_fg (MvPolynomial σ R)).mp hnoeth I
  let fam : Option S → MvPolynomial σ R := fun o ↦
    match o with
    | none => q
    | some g => g.val
  obtain ⟨xR, hxR⟩ := exists_eval_sign_eq_of_isRealClosed ιRF fam xF
  have hxR_zero : xR ∈ MvPolynomial.zeroLocus R I := by
    rw [← hS_span, MvPolynomial.zeroLocus_span]
    intro g hg
    have hsign := hxR (some ⟨g, hg⟩)
    have hπg : π g = 0 := by
      simp only [π, RingHom.comp_apply]
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (hIP (hS_span ▸ Ideal.subset_span hg)),
        map_zero, map_zero]
    dsimp only [fam] at hsign
    rw [hπ_eq g, hπg, sign_zero] at hsign
    simpa [MvPolynomial.aeval_def] using sign_eq_zero_iff.mp hsign
  have hqxR : MvPolynomial.eval xR q = 0 := by
    simpa [MvPolynomial.aeval_def] using hq_van xR hxR_zero
  have hsign_q := hxR none
  dsimp only [fam] at hsign_q
  rw [hqxR, sign_zero, hπ_eq q] at hsign_q
  have hπq0 : π q = 0 := sign_eq_zero_iff.mp hsign_q.symm
  have hmk_q : Ideal.Quotient.mk P q = 0 :=
    (IsFractionRing.injective D K) (ιKF.injective (by simpa [π] using hπq0))
  exact hqP ((Ideal.Quotient.eq_zero_iff_mem).mp hmk_q)

-- Non-vacuity and sharpness witness: in `ℚ[X₀, X₁]`, `X₀` and `X₁` belong to the real radical of
-- `⟨X₀ ^ 2 + X₁ ^ 2⟩`, whereas `1` does not (and in `ℝ[X₀, X₁]` the vanishing ideal of `{0}` is
-- `realRadical ⟨X₀ ^ 2 + X₁ ^ 2⟩ = ⟨X₀, X₁⟩`).
example :
    let p : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {p}
    MvPolynomial.X 0 ∈ PaperLib.Ideal.realRadical I ∧
      (1 : MvPolynomial (Fin 2) ℚ) ∉ PaperLib.Ideal.realRadical I := by
  let p : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {p}
  refine ⟨⟨1, MvPolynomial.X 1 ^ 2, ?_, ?_⟩, ?_⟩
  · rw [sq]
    exact IsSumSq.mul_self _
  · exact Ideal.subset_span (Set.mem_singleton p)
  · intro h1
    have hvan := realRadical_le_vanishingIdeal_zeroLocus I h1 (fun _ ↦ (0 : ℚ))
    have h0 : (fun _ : Fin 2 ↦ (0 : ℚ)) ∈ MvPolynomial.zeroLocus ℚ I := by
      rw [MvPolynomial.zeroLocus_span]
      rintro q hq
      rcases Set.mem_singleton_iff.mp hq with rfl
      simp [p]
    have h10 : MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : ℚ)) (1 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hvan h0
    simp at h10

end PaperLib.MvPolynomial
