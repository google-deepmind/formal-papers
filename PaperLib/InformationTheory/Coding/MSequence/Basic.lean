module

public import PaperLib.FieldTheory.Finite.OrderCount
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Binary LFSRs, Primitive Polynomials, and Binary $m$-Sequences

This module develops the algebraic and finite-field theory of primitive polynomials over
$\mathbb{F}_2$ (`ZMod 2`) and binary maximal-length linear feedback shift register sequences
($m$-sequences) under standard Lean axioms:

1. **Primitive binary polynomials (`PaperLib.InformationTheory.IsPrimitiveBinaryPoly`)**: defines
   a degree-`n` primitive binary polynomial `f : (ZMod 2)[X]` (`1 ≤ n`, `f.natDegree = n`,
   `Irreducible f`, and `orderOf (PaperLib.Polynomial.quotientXUnit f 1 hf0) = 2 ^ n - 1`),
   establishes projection APIs (including automatic monicity over `ZMod 2`), proves root-order and
   `IsPrimitiveRoot` characterizations in `AdjoinRoot f`, establishes cyclotomic
   (`f ∣ cyclotomic (2 ^ n - 1)`) and elementary divisibility (`f ∣ 1 - X ^ (2 ^ n - 1)` and
   non-divisibility for smaller positive exponents) equivalences, and proves unconditional
   existence for all `n ≥ 1`.
2. **Binary $m$-sequences and finite-field trace representation
   (`PaperLib.InformationTheory.IsBinaryMSequence`)**: defines binary $m$-sequences of order `n` as
   nonzero solutions `m : ℕ → ZMod 2` of order-`n` linear recurrences over `ZMod 2` with primitive
   characteristic polynomial, proves the trace representation
   `m i = Algebra.trace (ZMod 2) K (β * α ^ i)` in `K = AdjoinRoot E.charPoly` via
   `AdjoinRoot.powerBasis'`, `traceForm_nondegenerate`, and finite-field cardinality, and
   establishes the converse and two-way equivalence over arbitrary finite extensions `F / ZMod 2` of
   degree `n`.
3. **Golomb randomness properties and unconditional existence**: proves full period `2 ^ n - 1`
   (`PaperLib.InformationTheory.IsBinaryMSequence.periodic`), non-fixity under nontrivial shifts
   `1 ≤ τ < 2 ^ n - 1` (`PaperLib.InformationTheory.IsBinaryMSequence.shift_ne_self`), exact shift
   minimal period (`PaperLib.InformationTheory.IsBinaryMSequence.minimalPeriod_eq`), the
   shift-and-add property (`PaperLib.InformationTheory.IsBinaryMSequence.shift_and_add`), and the
   balance counts `2 ^ (n - 1)` ones and `2 ^ (n - 1) - 1` zeros per period
   (`PaperLib.InformationTheory.IsBinaryMSequence.card_filter_eq_one` and
   `PaperLib.InformationTheory.IsBinaryMSequence.card_filter_eq_zero`), together with unconditional
   existence (`PaperLib.InformationTheory.exists_isBinaryMSequence`).
4. **Concrete witnesses over `ZMod 2`**: certifies `X ^ 3 + X ^ 2 + 1` as primitive of degree `3`
   and its period-`7` sequence as a binary $m$-sequence, and separates non-primitive `X ^ 3 + 1`,
   the zero sequence, and constant sequences.

## Main definitions

* `PaperLib.InformationTheory.IsPrimitiveBinaryPoly`: predicate for degree-`n` primitive binary
  polynomials over `ZMod 2` (`PaperLib.InformationTheory.isPrimitiveBinaryPoly_def`,
  `PaperLib.InformationTheory.isPrimitiveBinaryPoly_iff`, and projection lemmas).
* `PaperLib.InformationTheory.IsBinaryMSequence`: predicate for order-`n` binary $m$-sequences
  (`PaperLib.InformationTheory.isBinaryMSequence_def`,
  `PaperLib.InformationTheory.isBinaryMSequence_iff`, and order bounds).
* `PaperLib.InformationTheory.witnessRecurrence3` and `PaperLib.InformationTheory.witnessMSeq3`:
  order-`3` linear recurrence with characteristic polynomial `X ^ 3 + X ^ 2 + 1` and its
  canonical period-`7` binary $m$-sequence (`PaperLib.InformationTheory.witnessMSeq3_def`).

## Main results

* `PaperLib.InformationTheory.IsPrimitiveBinaryPoly.orderOf_root_eq` and
  `PaperLib.InformationTheory.IsPrimitiveBinaryPoly.isPrimitiveRoot_root`: root-order and
  `IsPrimitiveRoot` characterizations in `AdjoinRoot f`.
* `PaperLib.InformationTheory.isPrimitiveBinaryPoly_iff_cyclotomic` and
  `PaperLib.InformationTheory.isPrimitiveBinaryPoly_iff_not_dvd_one_sub_X_pow`: cyclotomic and
  elementary divisibility characterizations of primitive binary polynomials.
* `PaperLib.InformationTheory.card_primitiveBinaryPolys` and
  `PaperLib.InformationTheory.exists_isPrimitiveBinaryPoly`: exact count `(2 ^ n - 1).totient / n`
  and unconditional existence of primitive binary polynomials for all `n ≥ 1`.
* `PaperLib.InformationTheory.IsBinaryMSequence.exists_trace_repr`,
  `PaperLib.InformationTheory.isBinaryMSequence_of_trace_repr`, and
  `PaperLib.InformationTheory.isBinaryMSequence_iff_exists_trace_repr`: finite-field trace
  representation of binary $m$-sequences and its two-way characterization.
* `PaperLib.InformationTheory.IsBinaryMSequence.periodic`,
  `PaperLib.InformationTheory.IsBinaryMSequence.shift_ne_self`,
  `PaperLib.InformationTheory.IsBinaryMSequence.exists_shift_ne`,
  `PaperLib.InformationTheory.IsBinaryMSequence.minimalPeriod_eq`,
  `PaperLib.InformationTheory.IsBinaryMSequence.shift_and_add`,
  `PaperLib.InformationTheory.IsBinaryMSequence.card_filter_eq_one`,
  `PaperLib.InformationTheory.IsBinaryMSequence.card_filter_eq_zero`, and
  `PaperLib.InformationTheory.exists_isBinaryMSequence`: Golomb periodicity, shift-and-add,
  balance counts, and unconditional existence of binary $m$-sequences.
* `PaperLib.InformationTheory.isPrimitiveBinaryPoly_X_cube_add_X_sq_add_one`,
  `PaperLib.InformationTheory.isBinaryMSequence_witness3`,
  `PaperLib.InformationTheory.not_isPrimitiveBinaryPoly_X_cube_add_one`,
  `PaperLib.InformationTheory.not_isBinaryMSequence_zero`, and
  `PaperLib.InformationTheory.not_isBinaryMSequence_const_one`: concrete positive and negative
  separation witnesses over `ZMod 2`.

## References

* S. W. Golomb, *Shift Register Sequences*, Holden-Day, 1967 (3rd rev. ed., World Scientific, 2014,
  doi:10.1142/9361).
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications, Vol. 20, Cambridge University Press, 1997, ISBN 978-0-521-39231-0,
  doi:10.1017/cbo9780511525926.
* M. Goresky and A. Klapper, *Algebraic Shift Register Sequences*, Cambridge University Press, 2012,
  ISBN 978-1-107-01499-2, doi:10.1017/cbo9781139057448.
* Zhixiong Chen, Zhihua Niu, Yuqi Sang, Chenhuang Wu, *Arithmetic Autocorrelation of Binary
  $m$-Sequences*, arXiv:2111.11176 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.InformationTheory

open _root_.Polynomial

/-! ### 1. Primitive Binary Polynomials over `ZMod 2` -/

section PrimitiveBinaryPoly

private lemma zmod_two_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  revert c hc
  decide

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private lemma irreducible_monic_zmod_two {f : (ZMod 2)[X]} (hf : Irreducible f) : f.Monic :=
  zmod_two_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero)

private lemma one_le_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ 2 ^ n - 1 := by
  have hpow : 2 ≤ 2 ^ n := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hn)
  omega

private lemma two_pow_sub_one_ne_zero {n : ℕ} (hn : 1 ≤ n) : 2 ^ n - 1 ≠ 0 := by
  have h := one_le_two_pow_sub_one hn
  omega

private lemma coprime_two_pow_sub_one_card_zmod {n : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime (2 ^ n - 1) (Nat.card (ZMod 2)) := by
  rw [Nat.card_zmod, Nat.coprime_two_right, Nat.odd_iff]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [pow_succ']
  omega

/-- A binary polynomial `f : (ZMod 2)[X]` is a *primitive binary polynomial* of degree `n` if
`1 ≤ n`, `f.natDegree = n`, `f` is irreducible over `ZMod 2`, and the residue class of `X` in
`((ZMod 2)[X] ⧸ Ideal.span {f ^ 1})ˣ` has multiplicative order `2 ^ n - 1`. -/
@[expose] def IsPrimitiveBinaryPoly (f : (ZMod 2)[X]) (n : ℕ) : Prop :=
  1 ≤ n ∧ f.natDegree = n ∧ Irreducible f ∧
    ∃ hf0 : f.eval 0 ≠ 0, orderOf (PaperLib.Polynomial.quotientXUnit f 1 hf0) = 2 ^ n - 1

/-- Defining equation for `IsPrimitiveBinaryPoly`. -/
theorem isPrimitiveBinaryPoly_def (f : (ZMod 2)[X]) (n : ℕ) :
    IsPrimitiveBinaryPoly f n =
      (1 ≤ n ∧ f.natDegree = n ∧ Irreducible f ∧
        ∃ hf0 : f.eval 0 ≠ 0, orderOf (PaperLib.Polynomial.quotientXUnit f 1 hf0) = 2 ^ n - 1) :=
  rfl

/-- Characterization of `IsPrimitiveBinaryPoly`. -/
@[grind =]
theorem isPrimitiveBinaryPoly_iff {f : (ZMod 2)[X]} {n : ℕ} :
    IsPrimitiveBinaryPoly f n ↔
      1 ≤ n ∧ f.natDegree = n ∧ Irreducible f ∧
        ∃ hf0 : f.eval 0 ≠ 0, orderOf (PaperLib.Polynomial.quotientXUnit f 1 hf0) = 2 ^ n - 1 :=
  Iff.rfl

/-- A primitive binary polynomial of degree `n` has positive degree `0 < n`. -/
theorem IsPrimitiveBinaryPoly.pos_deg {f : (ZMod 2)[X]} {n : ℕ}
    (hf : IsPrimitiveBinaryPoly f n) : 0 < n :=
  hf.1

/-- A primitive binary polynomial of degree `n` satisfies `1 ≤ n`. -/
theorem IsPrimitiveBinaryPoly.one_le {f : (ZMod 2)[X]} {n : ℕ}
    (hf : IsPrimitiveBinaryPoly f n) : 1 ≤ n :=
  hf.1

/-- The natural degree of a primitive binary polynomial of degree `n` equals `n`. -/
theorem IsPrimitiveBinaryPoly.natDegree_eq {f : (ZMod 2)[X]} {n : ℕ}
    (hf : IsPrimitiveBinaryPoly f n) : f.natDegree = n :=
  hf.2.1

/-- A primitive binary polynomial is irreducible over `ZMod 2`. -/
theorem IsPrimitiveBinaryPoly.irreducible {f : (ZMod 2)[X]} {n : ℕ}
    (hf : IsPrimitiveBinaryPoly f n) : Irreducible f :=
  hf.2.2.1

/-- Every primitive binary polynomial over `ZMod 2` is monic. -/
theorem IsPrimitiveBinaryPoly.monic {f : (ZMod 2)[X]} {n : ℕ}
    (hf : IsPrimitiveBinaryPoly f n) : f.Monic :=
  irreducible_monic_zmod_two hf.irreducible

/-- A primitive binary polynomial has nonzero constant term `f.eval 0 ≠ 0`. -/
theorem IsPrimitiveBinaryPoly.eval_zero_ne_zero {f : (ZMod 2)[X]} {n : ℕ}
    (hf : IsPrimitiveBinaryPoly f n) : f.eval 0 ≠ 0 :=
  hf.2.2.2.1

/-- For a primitive binary polynomial `f` of degree `n`, the multiplicative order of `X` modulo
`f ^ 1` equals `2 ^ n - 1`. -/
theorem IsPrimitiveBinaryPoly.orderOf_quotientXUnit_eq {f : (ZMod 2)[X]} {n : ℕ}
    (hf : IsPrimitiveBinaryPoly f n) :
    orderOf (PaperLib.Polynomial.quotientXUnit f 1 hf.eval_zero_ne_zero) = 2 ^ n - 1 :=
  hf.2.2.2.2

/-- In `AdjoinRoot f`, the canonical root `AdjoinRoot.root f` of a primitive binary polynomial `f`
of degree `n` has multiplicative order `2 ^ n - 1`. -/
theorem IsPrimitiveBinaryPoly.orderOf_root_eq {f : (ZMod 2)[X]} {n : ℕ}
    (hf : IsPrimitiveBinaryPoly f n) :
    orderOf (AdjoinRoot.root f) = 2 ^ n - 1 := by
  have : Fact (Irreducible f) := ⟨hf.irreducible⟩
  have hα : Polynomial.aeval (AdjoinRoot.root f) f = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [← PaperLib.Polynomial.orderOf_quotientXUnit_one_eq_orderOf_root hf.irreducible
    hf.eval_zero_ne_zero hα, hf.orderOf_quotientXUnit_eq]

/-- In `AdjoinRoot f`, `AdjoinRoot.root f` is a primitive `(2 ^ n - 1)`-th root of unity. -/
theorem IsPrimitiveBinaryPoly.isPrimitiveRoot_root {f : (ZMod 2)[X]} {n : ℕ}
    (hf : IsPrimitiveBinaryPoly f n) :
    IsPrimitiveRoot (AdjoinRoot.root f) (2 ^ n - 1) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [← hf.orderOf_root_eq, pow_orderOf_eq_one]
  · rw [← hf.orderOf_root_eq]
    exact orderOf_dvd_of_pow_eq_one hl

/-- Cyclotomic characterization: `f : (ZMod 2)[X]` is a primitive binary polynomial of degree `n`
if and only if `1 ≤ n`, `f.natDegree = n`, `Irreducible f`, and
`f ∣ Polynomial.cyclotomic (2 ^ n - 1) (ZMod 2)`. -/
theorem isPrimitiveBinaryPoly_iff_cyclotomic (f : (ZMod 2)[X]) (n : ℕ) :
    IsPrimitiveBinaryPoly f n ↔
      1 ≤ n ∧ f.natDegree = n ∧ Irreducible f ∧
        f ∣ Polynomial.cyclotomic (2 ^ n - 1) (ZMod 2) := by
  rw [isPrimitiveBinaryPoly_iff]
  refine and_congr_right fun hn ↦ and_congr_right fun _ ↦ and_congr_right fun hirr ↦ ?_
  exact Polynomial.orderOf_quotientXUnit_one_eq_iff_dvd_cyclotomic hirr
    (one_le_two_pow_sub_one hn) (coprime_two_pow_sub_one_card_zmod hn)

/-- Elementary divisibility characterization: `f : (ZMod 2)[X]` is a primitive binary polynomial
of degree `n` if and only if `1 ≤ n`, `f.natDegree = n`, `Irreducible f`,
`f ∣ 1 - X ^ (2 ^ n - 1)`, and `¬ f ∣ 1 - X ^ i` for all `1 ≤ i < 2 ^ n - 1`. -/
theorem isPrimitiveBinaryPoly_iff_not_dvd_one_sub_X_pow (f : (ZMod 2)[X]) (n : ℕ) :
    IsPrimitiveBinaryPoly f n ↔
      1 ≤ n ∧ f.natDegree = n ∧ Irreducible f ∧
        f ∣ 1 - X ^ (2 ^ n - 1) ∧ ∀ i, 1 ≤ i → i < 2 ^ n - 1 → ¬ f ∣ 1 - X ^ i := by
  rw [isPrimitiveBinaryPoly_iff]
  refine and_congr_right fun hn ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hpos : 1 ≤ 2 ^ n - 1 := one_le_two_pow_sub_one hn
  constructor
  · rintro ⟨hf0, hord⟩
    exact ((Polynomial.orderOf_quotientXUnit_one_eq_iff hf0).mp hord).2
  · rintro ⟨hdvd, hnot⟩
    have hf0 : f.eval 0 ≠ 0 := by
      intro h0
      rcases hdvd with ⟨q, hq⟩
      have hev := congr_arg (Polynomial.eval 0) hq
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (by omega), sub_zero, Polynomial.eval_mul, h0, zero_mul] at hev
      exact one_ne_zero hev
    exact ⟨hf0, (Polynomial.orderOf_quotientXUnit_one_eq_iff hf0).mpr ⟨hpos, hdvd, hnot⟩⟩

private theorem orderOf_zmod_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n)
    (hcop : Nat.Coprime (2 ^ n - 1) (Nat.card (ZMod 2))) :
    orderOf (ZMod.unitOfCoprime (Nat.card (ZMod 2)) hcop.symm) = n := by
  have he : 2 ≤ 2 ^ n - 1 := by
    have h4 : 4 ≤ 2 ^ n := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hn)
    omega
  have hcop' : Nat.Coprime (2 ^ n - 1) 2 := by simpa [Nat.card_zmod] using hcop
  have hunit : ZMod.unitOfCoprime (Nat.card (ZMod 2)) hcop.symm =
      ZMod.unitOfCoprime 2 hcop'.symm := by
    ext
    simp
  rw [hunit, Nat.orderOf_zmod_eq_least he hcop']
  refine ⟨by omega, ?_, fun i hi1 hin hmod ↦ ?_⟩
  · rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide))]
  · have hdvd : 2 ^ n - 1 ∣ 2 ^ i - 1 :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow i 2 (by decide))).mp hmod.symm
    have hpos_i : 0 < 2 ^ i - 1 := one_le_two_pow_sub_one hi1
    have hle : 2 ^ n - 1 ≤ 2 ^ i - 1 := Nat.le_of_dvd hpos_i hdvd
    have hpow_lt : 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by decide) hin
    omega

private theorem isPrimitiveBinaryPoly_X_add_one :
    IsPrimitiveBinaryPoly (X + 1 : (ZMod 2)[X]) 1 := by
  have hdeg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
  have hirr : Irreducible (X + 1 : (ZMod 2)[X]) := by
    have hsub : (X + 1 : (ZMod 2)[X]) = X - C (-1 : ZMod 2) := by
      rw [sub_eq_add_neg, ← map_neg, show (-(-1 : ZMod 2)) = 1 from rfl, map_one]
    rw [hsub]
    exact Polynomial.irreducible_X_sub_C (-1 : ZMod 2)
  have h0 : (X + 1 : (ZMod 2)[X]).eval 0 ≠ 0 := by simp
  refine ⟨le_rfl, hdeg, hirr, h0, ?_⟩
  rw [show (2 ^ 1 - 1 : ℕ) = 1 by rfl, Polynomial.orderOf_quotientXUnit_one_eq_one_iff]
  refine ⟨1, ?_⟩
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_ofNat]
    have h2' : (2 : ZMod 2) = 0 := rfl
    rw [h2', map_zero]
  calc (1 - X : (ZMod 2)[X])
      = (X + 1) * 1 - 2 * X := by ring
    _ = (X + 1) * 1 := by rw [h2, zero_mul, sub_zero]

/-- Exact enumeration of primitive binary polynomials: for every `n ≥ 1`, the number of monic
irreducible binary polynomials of degree `n` that are primitive equals
`(2 ^ n - 1).totient / n`. -/
theorem card_primitiveBinaryPolys (n : ℕ) (hn : 1 ≤ n)
    [DecidablePred fun f : (ZMod 2)[X] ↦ IsPrimitiveBinaryPoly f n] :
    ((Polynomial.monicIrreduciblesFinset (ZMod 2) n).filter
      (fun f ↦ IsPrimitiveBinaryPoly f n)).card = (2 ^ n - 1).totient / n := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hfilt : (Polynomial.monicIrreduciblesFinset (ZMod 2) 1).filter
        (fun f ↦ IsPrimitiveBinaryPoly f 1) = {(X + 1 : (ZMod 2)[X])} := by
      ext f
      simp only [Finset.mem_filter, Polynomial.mem_monicIrreduciblesFinset,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hmon, _, hdeg⟩, hf⟩
        ext k
        rcases lt_trichotomy k 1 with hk | rfl | hk
        · have hk0 : k = 0 := by omega
          subst hk0
          have hc0 : f.coeff 0 = 1 :=
            zmod_two_eq_one_of_ne_zero (by simpa [Polynomial.coeff_zero_eq_eval_zero] using
              hf.eval_zero_ne_zero)
          simp [hc0]
        · have hc1 : f.coeff 1 = 1 := hdeg ▸ hmon.leadingCoeff
          simp [hc1, Polynomial.coeff_one]
        · have hlt : (X + 1 : (ZMod 2)[X]).natDegree < k := by
            have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hk),
            Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      · rintro rfl
        exact ⟨⟨isPrimitiveBinaryPoly_X_add_one.monic, isPrimitiveBinaryPoly_X_add_one.irreducible,
          isPrimitiveBinaryPoly_X_add_one.natDegree_eq⟩, isPrimitiveBinaryPoly_X_add_one⟩
    have hcard : ((Polynomial.monicIrreduciblesFinset (ZMod 2) 1).filter
        (fun f ↦ IsPrimitiveBinaryPoly f 1)).card = 1 := by
      convert Finset.card_singleton (X + 1 : (ZMod 2)[X])
    rw [hcard]
    decide
  · have he : 2 ≤ 2 ^ n - 1 := by
      have h4 : 4 ≤ 2 ^ n := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hn2)
      omega
    have hcop : Nat.Coprime (2 ^ n - 1) (Nat.card (ZMod 2)) :=
      coprime_two_pow_sub_one_card_zmod hn
    have hfilt : (Polynomial.monicIrreduciblesFinset (ZMod 2) n).filter
        (fun f ↦ IsPrimitiveBinaryPoly f n) =
        (Polynomial.monicIrreduciblesFinset (ZMod 2) n).filter
          (fun g ↦ ∃ hg0 : g.eval 0 ≠ 0,
            orderOf (PaperLib.Polynomial.quotientXUnit g 1 hg0) = 2 ^ n - 1) := by
      ext f
      simp only [Finset.mem_filter, Polynomial.mem_monicIrreduciblesFinset,
        isPrimitiveBinaryPoly_iff]
      constructor
      · rintro ⟨⟨hmon, hirr, hdeg⟩, _, _, _, hord⟩
        exact ⟨⟨hmon, hirr, hdeg⟩, hord⟩
      · rintro ⟨⟨hmon, hirr, hdeg⟩, hord⟩
        exact ⟨⟨hmon, hirr, hdeg⟩, hn, hdeg, hirr, hord⟩
    have hcard := Polynomial.card_monicIrreduciblesFinset_orderOf_eq
      (K := ZMod 2) he hcop hn
    rw [orderOf_zmod_two_pow_sub_one hn2 hcop] at hcard
    simp only [ite_true] at hcard
    convert hcard using 2

/-- Unconditional existence: for every `n ≥ 1`, there exists a primitive binary polynomial
`f : (ZMod 2)[X]` of degree `n`. -/
theorem exists_isPrimitiveBinaryPoly (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (ZMod 2)[X], IsPrimitiveBinaryPoly f n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨X + 1, isPrimitiveBinaryPoly_X_add_one⟩
  · classical
    have he : 2 ≤ 2 ^ n - 1 := by
      have h4 : 4 ≤ 2 ^ n := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hn2)
      omega
    have hcop : Nat.Coprime (2 ^ n - 1) (Nat.card (ZMod 2)) :=
      coprime_two_pow_sub_one_card_zmod hn
    have hpos := Polynomial.card_monicIrreduciblesFinset_orderOf_eq_pos
      (K := ZMod 2) he hcop
    rw [orderOf_zmod_two_pow_sub_one hn2 hcop] at hpos
    obtain ⟨f, hfmem⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Polynomial.mem_monicIrreduciblesFinset] at hfmem
    exact ⟨f, hn, hfmem.1.2.2, hfmem.1.2.1, hfmem.2⟩

end PrimitiveBinaryPoly

/-! ### 2. Binary $m$-Sequences and Finite-Field Trace Representation -/

section TraceRepresentation

private lemma pow_order_eq_sum_charPoly {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (E : LinearRecurrence (ZMod 2)) {α : K} (hα : Polynomial.aeval α E.charPoly = 0) :
    α ^ E.order = ∑ j : Fin E.order, (E.coeffs j) • α ^ (j : ℕ) := by
  rw [LinearRecurrence.charPoly, map_sub, Polynomial.aeval_monomial, map_one, one_mul,
    map_sum, sub_eq_zero] at hα
  rw [hα]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.aeval_monomial, Algebra.smul_def]

private lemma trace_seq_isSolution {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (E : LinearRecurrence (ZMod 2)) {α : K} (hα : Polynomial.aeval α E.charPoly = 0) (β : K) :
    E.IsSolution (fun i ↦ Algebra.trace (ZMod 2) K (β * α ^ i)) := by
  intro i
  have hpow := pow_order_eq_sum_charPoly E hα
  have hmul : β * α ^ (i + E.order) =
      ∑ j : Fin E.order, (E.coeffs j) • (β * α ^ (i + (j : ℕ))) := by
    calc β * α ^ (i + E.order)
        = β * α ^ i * α ^ E.order := by rw [pow_add, mul_assoc]
      _ = β * α ^ i * ∑ j : Fin E.order, (E.coeffs j) • α ^ (j : ℕ) := by rw [hpow]
      _ = ∑ j : Fin E.order, β * α ^ i * ((E.coeffs j) • α ^ (j : ℕ)) := Finset.mul_sum ..
      _ = ∑ j : Fin E.order, (E.coeffs j) • (β * α ^ (i + (j : ℕ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.mul_smul_comm, pow_add, mul_assoc]
  dsimp only
  rw [hmul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul]

private lemma eq_zero_of_trace_mul_pow_eq_zero {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {α β : K} (hadj : Algebra.adjoin (ZMod 2) {α} = ⊤)
    (htr : ∀ i : ℕ, Algebra.trace (ZMod 2) K (β * α ^ i) = 0) : β = 0 := by
  have : Module.Finite (ZMod 2) K := Module.Finite.of_finite
  refine (traceForm_nondegenerate (ZMod 2) K).1 β fun y ↦ ?_
  have hy_mem : y ∈ Algebra.adjoin (ZMod 2) {α} := by
    rw [hadj]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_mem
  obtain ⟨p, hp⟩ := hy_mem
  rw [← hp]
  change (Algebra.traceForm (ZMod 2) K) β (Polynomial.aeval α p) = 0
  rw [Polynomial.aeval_eq_sum_range, Algebra.traceForm_apply, Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [Algebra.mul_smul_comm, LinearMap.map_smul, smul_eq_mul, htr i, mul_zero]

/-- A binary sequence `m : ℕ → ZMod 2` is a *binary $m$-sequence* (maximal-length LFSR sequence)
of order `n` if `1 ≤ n` and `m` is a nonzero solution of a linear recurrence `E` over `ZMod 2` of
order `n` whose characteristic polynomial `E.charPoly` is a primitive binary polynomial of degree
`n`. -/
@[expose] def IsBinaryMSequence (n : ℕ) (m : ℕ → ZMod 2) : Prop :=
  1 ≤ n ∧ ∃ E : LinearRecurrence (ZMod 2),
    E.order = n ∧ IsPrimitiveBinaryPoly E.charPoly n ∧ E.IsSolution m ∧ m ≠ 0

/-- Defining equation for `IsBinaryMSequence`. -/
theorem isBinaryMSequence_def (n : ℕ) (m : ℕ → ZMod 2) :
    IsBinaryMSequence n m =
      (1 ≤ n ∧ ∃ E : LinearRecurrence (ZMod 2),
        E.order = n ∧ IsPrimitiveBinaryPoly E.charPoly n ∧ E.IsSolution m ∧ m ≠ 0) :=
  rfl

/-- Characterization of `IsBinaryMSequence`. -/
@[grind =]
theorem isBinaryMSequence_iff {n : ℕ} {m : ℕ → ZMod 2} :
    IsBinaryMSequence n m ↔
      1 ≤ n ∧ ∃ E : LinearRecurrence (ZMod 2),
        E.order = n ∧ IsPrimitiveBinaryPoly E.charPoly n ∧ E.IsSolution m ∧ m ≠ 0 :=
  Iff.rfl

/-- The order `n` of a binary $m$-sequence is strictly positive (`0 < n`). -/
theorem IsBinaryMSequence.pos_order {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) : 0 < n :=
  hm.1

/-- The order `n` of a binary $m$-sequence satisfies `1 ≤ n`. -/
theorem IsBinaryMSequence.one_le_order {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) : 1 ≤ n :=
  hm.1

/-- **Trace representation of binary $m$-sequences**: if `m : ℕ → ZMod 2` is a binary $m$-sequence
of order `n`, then for a witnessing linear recurrence `E` of order `n` with primitive
characteristic polynomial, in the finite field `K = AdjoinRoot E.charPoly` with primitive root
`α = AdjoinRoot.root E.charPoly`, there exists a nonzero element `β : K` such that
`m i = Algebra.trace (ZMod 2) K (β * α ^ i)` for all `i : ℕ`. -/
theorem IsBinaryMSequence.exists_trace_repr {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) :
    ∃ E : LinearRecurrence (ZMod 2),
      E.order = n ∧ IsPrimitiveBinaryPoly E.charPoly n ∧ E.IsSolution m ∧
      ∃ β : AdjoinRoot E.charPoly, β ≠ 0 ∧
        ∀ i : ℕ, m i = Algebra.trace (ZMod 2) (AdjoinRoot E.charPoly)
          (β * AdjoinRoot.root E.charPoly ^ i) := by
  rcases hm with ⟨_hn, E, hord, hprim, hsol, hm0⟩
  let K := AdjoinRoot E.charPoly
  let α : K := AdjoinRoot.root E.charPoly
  have : Fact (Irreducible E.charPoly) := ⟨hprim.irreducible⟩
  have hmon : E.charPoly.Monic := E.charPoly_monic
  let pb : PowerBasis (ZMod 2) K := AdjoinRoot.powerBasis' hmon
  have : Module.Finite (ZMod 2) K := pb.finite
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have hα : Polynomial.aeval α E.charPoly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  let T : K →ₗ[ZMod 2] E.solSpace :=
    { toFun := fun β ↦ ⟨fun i ↦ Algebra.trace (ZMod 2) K (β * α ^ i),
        trace_seq_isSolution E hα β⟩
      map_add' := fun β₁ β₂ ↦ by
        ext i
        simp [add_mul, map_add]
      map_smul' := fun c β ↦ by
        ext i
        simp [Algebra.smul_mul_assoc] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro β hβ
    have htr : ∀ i : ℕ, Algebra.trace (ZMod 2) K (β * α ^ i) = 0 := fun i ↦
      congrFun (Subtype.ext_iff.mp hβ) i
    exact eq_zero_of_trace_mul_pow_eq_zero (AdjoinRoot.adjoinRoot_eq_top (f := E.charPoly)) htr
  have hfin_K : Module.finrank (ZMod 2) K = n := by
    rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hprim.natDegree_eq]
  have hcard_K : Nat.card K = 2 ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hfin_K]
  have hcard_sol : Nat.card E.solSpace = 2 ^ n := by
    rw [Nat.card_congr E.toInit.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, hord]
  have : Finite E.solSpace := Finite.of_equiv _ E.toInit.symm.toEquiv
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype E.solSpace := Fintype.ofFinite E.solSpace
  have hT_bij : Function.Bijective T := (Fintype.bijective_iff_injective_and_card T).mpr
    ⟨hT_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_K, hcard_sol]⟩
  obtain ⟨β, hβ_eq⟩ := hT_bij.2 ⟨m, hsol⟩
  have hm_eq : ∀ i : ℕ, m i = Algebra.trace (ZMod 2) K (β * α ^ i) := fun i ↦
    (congrFun (Subtype.ext_iff.mp hβ_eq) i).symm
  have hβ_ne : β ≠ 0 := by
    rintro rfl
    apply hm0
    ext i
    simp [hm_eq i]
  exact ⟨E, hord, hprim, hsol, β, hβ_ne, hm_eq⟩

/-- **Converse of the trace representation**: for any finite field `F` over `ZMod 2` of
dimension `Module.finrank (ZMod 2) F = n`, any primitive `(2 ^ n - 1)`-th root of unity `α : F`,
and any nonzero `β : F`, the sequence `m i = Algebra.trace (ZMod 2) F (β * α ^ i)` is a binary
$m$-sequence of order `n`. -/
theorem isBinaryMSequence_of_trace_repr {n : ℕ} {m : ℕ → ZMod 2}
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hfin : Module.finrank (ZMod 2) F = n)
    {α β : F} (hα : IsPrimitiveRoot α (2 ^ n - 1)) (hβ : β ≠ 0)
    (hm : ∀ i : ℕ, m i = Algebra.trace (ZMod 2) F (β * α ^ i)) :
    IsBinaryMSequence n m := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  have hcard_F : Nat.card F = 2 ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hfin]
  have hn : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    have h1 : 1 < Nat.card F := Finite.one_lt_card
    rw [hcard_F, hn_eq, pow_zero] at h1
    omega
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  set f := minpoly (ZMod 2) α
  have hf_mon : f.Monic := minpoly.monic hint
  have hf_irr : Irreducible f := minpoly.irreducible hint
  have hα_ne : α ≠ 0 := hα.ne_zero (two_pow_sub_one_ne_zero hn)
  have hdeg : f.natDegree = n := by
    let L := IntermediateField.adjoin (ZMod 2) {α}
    have hfin_L : Module.finrank (ZMod 2) L = f.natDegree :=
      IntermediateField.adjoin.finrank hint
    have hle_n : f.natDegree ≤ n := by
      rw [← hfin_L, ← hfin]
      exact Submodule.finrank_le L.toSubmodule
    have : Finite L := Subtype.finite
    have : Module.Finite (ZMod 2) L := Module.Finite.of_finite
    have hcard_L : Nat.card L = 2 ^ f.natDegree := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hfin_L]
    let φ : Fin (2 ^ n - 1) → Lˣ := fun k ↦
      Units.mk0 ⟨α ^ (k : ℕ), pow_mem (IntermediateField.mem_adjoin_simple_self (ZMod 2) α) _⟩
        (fun h ↦ pow_ne_zero _ hα_ne (congrArg Subtype.val h))
    have hφ_inj : Function.Injective φ := by
      intro k₁ k₂ hk
      have hpow : α ^ (k₁ : ℕ) = α ^ (k₂ : ℕ) :=
        congrArg (fun u : Lˣ ↦ ((u : L) : F)) hk
      exact Fin.ext (hα.pow_inj k₁.isLt k₂.isLt hpow)
    have hle_units : 2 ^ n - 1 ≤ 2 ^ f.natDegree - 1 := by
      have hle_card := Nat.card_le_card_of_injective φ hφ_inj
      rwa [Nat.card_fin, Nat.card_units, hcard_L] at hle_card
    have hpow_n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hpow_d : 1 ≤ 2 ^ f.natDegree := Nat.one_le_pow f.natDegree 2 (by decide)
    have hpow_le : 2 ^ n ≤ 2 ^ f.natDegree := by omega
    exact le_antisymm hle_n ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le)
  have hprim_irr : PaperLib.Polynomial.IsPrimitiveIrreducible f := by
    rw [PaperLib.Polynomial.isPrimitiveIrreducible_iff_orderOf_root hf_mon hf_irr
      (minpoly.aeval (ZMod 2) α), Nat.card_zmod, hdeg]
    exact hα.eq_orderOf.symm
  have hord_f :
      orderOf (PaperLib.Polynomial.quotientXUnit f 1 hprim_irr.eval_zero_ne_zero) =
        2 ^ n - 1 := by
    have hord := hprim_irr.orderOf_quotientXUnit_one
    rwa [Nat.card_zmod, hdeg] at hord
  have hprim : IsPrimitiveBinaryPoly f n :=
    ⟨hn, hdeg, hf_irr, hprim_irr.eval_zero_ne_zero, hord_f⟩
  let E : LinearRecurrence (ZMod 2) :=
    { order := n
      coeffs := fun i ↦ f.coeff (i : ℕ) }
  have hchar : E.charPoly = f := by
    ext k
    rw [LinearRecurrence.charPoly, Polynomial.coeff_sub, Polynomial.coeff_monomial_apply,
      Polynomial.finsetSum_coeff]
    change (if k = n then 1 else 0) -
      ∑ x : Fin n, (Polynomial.monomial (x : ℕ) (f.coeff (x : ℕ))).coeff k = f.coeff k
    rcases lt_trichotomy k n with hk | hkn | hk
    · have hsum : (∑ x : Fin n, (Polynomial.monomial (x : ℕ) (f.coeff (x : ℕ))).coeff k) =
          f.coeff k := by
        simp_rw [Polynomial.coeff_monomial_apply]
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
        · simp
        · intro j _ hj
          have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) hmem
      split_ifs with h
      · omega
      · rw [hsum, zero_sub]
        have h2 : (2 : ZMod 2) = 0 := rfl
        calc -f.coeff k
            = f.coeff k - 2 * f.coeff k := by ring
          _ = f.coeff k - 0 * f.coeff k := by rw [h2]
          _ = f.coeff k := by ring
    · have hsum : (∑ x : Fin n, (Polynomial.monomial (x : ℕ) (f.coeff (x : ℕ))).coeff k) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Polynomial.coeff_monomial_apply]
        split_ifs with hj
        · omega
        · rfl
      rw [ite_eq_left hkn, hsum, sub_zero, hkn, ← hdeg]
      exact hf_mon.leadingCoeff.symm
    · have hsum : (∑ x : Fin n, (Polynomial.monomial (x : ℕ) (f.coeff (x : ℕ))).coeff k) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Polynomial.coeff_monomial_apply]
        split_ifs with hj
        · omega
        · rfl
      split_ifs with h
      · omega
      · rw [hsum, sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hk)]
  have hα_char : Polynomial.aeval α E.charPoly = 0 := by
    rw [hchar]
    exact minpoly.aeval (ZMod 2) α
  have hsol : E.IsSolution m := by
    have htr := trace_seq_isSolution E hα_char β
    convert htr using 1
    ext i
    exact hm i
  have hadj_top : Algebra.adjoin (ZMod 2) {α} = ⊤ := by
    let L := IntermediateField.adjoin (ZMod 2) {α}
    have hL_sub : L.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq
      ((IntermediateField.adjoin.finrank hint).trans (hdeg.trans hfin.symm))
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact Subalgebra.toSubmodule_injective hL_sub
  have hm0 : m ≠ 0 := by
    intro hzero
    apply hβ
    refine eq_zero_of_trace_mul_pow_eq_zero hadj_top fun i ↦ ?_
    rw [← hm i, hzero, Pi.zero_apply]
  exact ⟨hn, E, rfl, hchar ▸ hprim, hsol, hm0⟩

/-- **Two-way trace characterization of binary $m$-sequences**: `m : ℕ → ZMod 2` is a binary
$m$-sequence of order `n` if and only if there exists a finite extension `F / ZMod 2` of degree
`n`, a primitive `(2 ^ n - 1)`-th root of unity `α : F`, and `β ≠ 0` in `F` such that
`m i = Algebra.trace (ZMod 2) F (β * α ^ i)` for all `i : ℕ`. -/
theorem isBinaryMSequence_iff_exists_trace_repr (n : ℕ) (m : ℕ → ZMod 2) :
    IsBinaryMSequence n m ↔
      ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Algebra (ZMod 2) F),
        Module.finrank (ZMod 2) F = n ∧
        ∃ α β : F, IsPrimitiveRoot α (2 ^ n - 1) ∧ β ≠ 0 ∧
          ∀ i : ℕ, m i = Algebra.trace (ZMod 2) F (β * α ^ i) := by
  constructor
  · intro hm
    obtain ⟨E, _, hprim, _, β, hβ, hm_eq⟩ := hm.exists_trace_repr
    have : Fact (Irreducible E.charPoly) := ⟨hprim.irreducible⟩
    let pb : PowerBasis (ZMod 2) (AdjoinRoot E.charPoly) :=
      AdjoinRoot.powerBasis' E.charPoly_monic
    have : Module.Finite (ZMod 2) (AdjoinRoot E.charPoly) := pb.finite
    have : Finite (AdjoinRoot E.charPoly) := Module.finite_of_finite (ZMod 2)
    have hfin : Module.finrank (ZMod 2) (AdjoinRoot E.charPoly) = n := by
      rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hprim.natDegree_eq]
    exact ⟨AdjoinRoot E.charPoly, inferInstance, inferInstance, inferInstance, hfin,
      AdjoinRoot.root E.charPoly, β, hprim.isPrimitiveRoot_root, hβ, hm_eq⟩
  · rintro ⟨F, _, _, _, hfin, α, β, hα, hβ, hm_eq⟩
    exact isBinaryMSequence_of_trace_repr hfin hα hβ hm_eq

end TraceRepresentation

/-! ### 3. Periodicity, Shift-and-Add, Balance, and Existence -/

section StructuralProperties

private lemma exists_pow_eq_of_ne_zero {f : (ZMod 2)[X]} {n : ℕ}
    (hf : IsPrimitiveBinaryPoly f n) {x : AdjoinRoot f} (hx : x ≠ 0) :
    ∃ k < 2 ^ n - 1, AdjoinRoot.root f ^ k = x := by
  have : Fact (Irreducible f) := ⟨hf.irreducible⟩
  let pb : PowerBasis (ZMod 2) (AdjoinRoot f) := AdjoinRoot.powerBasis' hf.monic
  have : Module.Finite (ZMod 2) (AdjoinRoot f) := pb.finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod 2)
  have hfin : Module.finrank (ZMod 2) (AdjoinRoot f) = n := by
    rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hf.natDegree_eq]
  have hcard : Nat.card (AdjoinRoot f)ˣ = 2 ^ n - 1 := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hfin]
  have hprim := hf.isPrimitiveRoot_root
  have hα_ne : AdjoinRoot.root f ≠ 0 := hprim.ne_zero (two_pow_sub_one_ne_zero hf.one_le)
  let φ : Fin (2 ^ n - 1) → (AdjoinRoot f)ˣ := fun k ↦
    Units.mk0 (AdjoinRoot.root f ^ (k : ℕ)) (pow_ne_zero _ hα_ne)
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ hk
    exact Fin.ext (hprim.pow_inj k₁.isLt k₂.isLt (congrArg Units.val hk))
  let _ : Fintype (AdjoinRoot f)ˣ := Fintype.ofFinite (AdjoinRoot f)ˣ
  have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin, hcard]⟩
  obtain ⟨k, hk⟩ := hφ_bij.2 (Units.mk0 x hx)
  exact ⟨k.val, k.isLt, congrArg Units.val hk⟩

/-- Every binary $m$-sequence of order `n` is periodic with period `2 ^ n - 1`. -/
theorem IsBinaryMSequence.periodic {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) (i : ℕ) : m (i + (2 ^ n - 1)) = m i := by
  obtain ⟨E, _, hprim, _, β, _, hm_eq⟩ := hm.exists_trace_repr
  have : Fact (Irreducible E.charPoly) := ⟨hprim.irreducible⟩
  have hpow : AdjoinRoot.root E.charPoly ^ (2 ^ n - 1) = 1 :=
    hprim.isPrimitiveRoot_root.pow_eq_one
  rw [hm_eq (i + (2 ^ n - 1)), hm_eq i, pow_add, hpow, mul_one]

/-- No nontrivial shift `1 ≤ τ < 2 ^ n - 1` fixes a binary $m$-sequence of order `n`. -/
theorem IsBinaryMSequence.shift_ne_self {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    (fun i ↦ m (i + τ)) ≠ m := by
  intro heq
  obtain ⟨E, _, hprim, _, β, hβ, hm_eq⟩ := hm.exists_trace_repr
  let K := AdjoinRoot E.charPoly
  let α : K := AdjoinRoot.root E.charPoly
  have : Fact (Irreducible E.charPoly) := ⟨hprim.irreducible⟩
  have : Module.Finite (ZMod 2) K := (AdjoinRoot.powerBasis' E.charPoly_monic).finite
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have htr : ∀ i : ℕ, Algebra.trace (ZMod 2) K ((β * (α ^ τ - 1)) * α ^ i) = 0 := by
    intro i
    have hi := congrFun heq i
    rw [hm_eq (i + τ), hm_eq i, ← sub_eq_zero, ← map_sub] at hi
    convert hi using 2
    ring
  have hzero : β * (α ^ τ - 1) = 0 :=
    eq_zero_of_trace_mul_pow_eq_zero (AdjoinRoot.adjoinRoot_eq_top (f := E.charPoly)) htr
  have hpow : α ^ τ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hβ)
  have hdvd : 2 ^ n - 1 ∣ τ := hprim.orderOf_root_eq ▸ orderOf_dvd_of_pow_eq_one hpow
  have hle : 2 ^ n - 1 ≤ τ := Nat.le_of_dvd hτ1 hdvd
  omega

/-- For every nontrivial shift `1 ≤ τ < 2 ^ n - 1`, there exists an index `i` where
`m (i + τ) ≠ m i`. -/
theorem IsBinaryMSequence.exists_shift_ne {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    ∃ i : ℕ, m (i + τ) ≠ m i :=
  Function.ne_iff.mp (hm.shift_ne_self hτ1 hτ2)

/-- The minimal period of a binary $m$-sequence of order `n` under the unit shift
`fun u i ↦ u (i + 1)` equals `2 ^ n - 1`. -/
theorem IsBinaryMSequence.minimalPeriod_eq {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) :
    Function.minimalPeriod (fun (u : ℕ → ZMod 2) i ↦ u (i + 1)) m = 2 ^ n - 1 := by
  let sh : (ℕ → ZMod 2) → (ℕ → ZMod 2) := fun u i ↦ u (i + 1)
  have hiter : ∀ k : ℕ, sh^[k] m = fun i ↦ m (i + k) := by
    intro k
    induction k with
    | zero => ext i; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext i
      simp [sh, add_assoc, add_comm 1 k]
  have hpos_T : 0 < 2 ^ n - 1 := one_le_two_pow_sub_one hm.one_le_order
  have hper_pt : Function.IsPeriodicPt sh (2 ^ n - 1) m := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    exact funext hm.periodic
  have hle : Function.minimalPeriod sh m ≤ 2 ^ n - 1 := hper_pt.minimalPeriod_le hpos_T
  have hpos_min : 0 < Function.minimalPeriod sh m := hper_pt.minimalPeriod_pos hpos_T
  refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
  have hfix : (fun i ↦ m (i + Function.minimalPeriod sh m)) = m := by
    rw [← hiter]
    exact Function.iterate_minimalPeriod
  exact hm.shift_ne_self hpos_min hlt hfix

/-- **Shift-and-add property**: for any binary $m$-sequence `m` of order `n` and any shift
`1 ≤ τ < 2 ^ n - 1`, there exists `1 ≤ τ' < 2 ^ n - 1` such that `m i + m (i + τ) = m (i + τ')`
for all `i : ℕ`. -/
theorem IsBinaryMSequence.shift_and_add {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    ∃ τ', 1 ≤ τ' ∧ τ' < 2 ^ n - 1 ∧ ∀ i, m i + m (i + τ) = m (i + τ') := by
  obtain ⟨E, _, hprim, _, β, _, hm_eq⟩ := hm.exists_trace_repr
  let K := AdjoinRoot E.charPoly
  let α : K := AdjoinRoot.root E.charPoly
  have : Fact (Irreducible E.charPoly) := ⟨hprim.irreducible⟩
  have hprim_root := hprim.isPrimitiveRoot_root
  have hα_ne : α ≠ 0 := hprim_root.ne_zero (two_pow_sub_one_ne_zero hm.one_le_order)
  have hchar2 : (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) K) 2]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, map_zero]
  have hsum_ne : (1 : K) + α ^ τ ≠ 0 := by
    intro h0
    have hpow : α ^ τ = 1 := by
      calc α ^ τ = (1 + α ^ τ) + 1 - 2 * 1 := by ring
        _ = 0 + 1 - 0 * 1 := by rw [h0, hchar2]
        _ = 1 := by ring
    have hdvd : 2 ^ n - 1 ∣ τ := hprim.orderOf_root_eq ▸ orderOf_dvd_of_pow_eq_one hpow
    have hle : 2 ^ n - 1 ≤ τ := Nat.le_of_dvd hτ1 hdvd
    omega
  obtain ⟨τ', hτ'2, hpow_eq⟩ := exists_pow_eq_of_ne_zero hprim hsum_ne
  have hτ'1 : 1 ≤ τ' := by
    by_contra h0
    have hτ'0 : τ' = 0 := by omega
    rw [hτ'0, pow_zero] at hpow_eq
    have hα_zero : α ^ τ = 0 := by
      rw [← add_sub_cancel_left 1 (α ^ τ), ← hpow_eq, sub_self]
    exact pow_ne_zero τ hα_ne hα_zero
  refine ⟨τ', hτ'1, hτ'2, fun i ↦ ?_⟩
  rw [hm_eq i, hm_eq (i + τ), hm_eq (i + τ'), ← map_add]
  congr 1
  calc β * α ^ i + β * α ^ (i + τ)
      = β * α ^ i * (1 + α ^ τ) := by rw [pow_add]; ring
    _ = β * α ^ i * α ^ τ' := by rw [hpow_eq]
    _ = β * α ^ (i + τ') := by rw [pow_add]; ring

/-- **Balance property (ones)**: in one full period `Finset.range (2 ^ n - 1)` of a binary
$m$-sequence `m` of order `n`, the value `1` occurs `2 ^ (n - 1)` times. -/
theorem IsBinaryMSequence.card_filter_eq_one {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) :
    ((Finset.range (2 ^ n - 1)).filter (fun i ↦ m i = 1)).card = 2 ^ (n - 1) := by
  classical
  obtain ⟨E, _, hprim, _, β, hβ, hm_eq⟩ := hm.exists_trace_repr
  let K := AdjoinRoot E.charPoly
  let α : K := AdjoinRoot.root E.charPoly
  have : Fact (Irreducible E.charPoly) := ⟨hprim.irreducible⟩
  let pb : PowerBasis (ZMod 2) K := AdjoinRoot.powerBasis' E.charPoly_monic
  have : Module.Finite (ZMod 2) K := pb.finite
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  have hfin_K : Module.finrank (ZMod 2) K = n := by
    rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hprim.natDegree_eq]
  have hcard_K : Fintype.card K = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, hfin_K]
  let tr : K →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) K
  have htr_surj : Function.Surjective tr := Algebra.trace_surjective (ZMod 2) K
  have hrange : LinearMap.range tr = ⊤ := LinearMap.range_eq_top.mpr htr_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker tr
  rw [hrange, finrank_top, Module.finrank_self, hfin_K] at hrk
  have hker_fin : Module.finrank (ZMod 2) (LinearMap.ker tr) = n - 1 := by omega
  have hker_card : Nat.card (LinearMap.ker tr) = 2 ^ (n - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hker_fin]
  have hα_ne : α ≠ 0 :=
    hprim.isPrimitiveRoot_root.ne_zero (two_pow_sub_one_ne_zero hm.one_le_order)
  let S₁ := (Finset.range (2 ^ n - 1)).filter (fun i ↦ m i = 1)
  let T₁ := (Finset.univ.erase (0 : K)).filter (fun x ↦ tr x = 1)
  have hbij : S₁.card = T₁.card := by
    refine Finset.card_bij (fun i _ ↦ β * α ^ i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨mul_ne_zero hβ (pow_ne_zero i hα_ne), Finset.mem_univ _⟩,
        by simpa [tr, hm_eq i] using hi.2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have hpow : α ^ i₁ = α ^ i₂ := mul_left_cancel₀ hβ heq
      exact hprim.isPrimitiveRoot_root.pow_inj hi₁.1 hi₂.1 hpow
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_erase] at hx
      have hbx_ne : β⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hβ) hx.1.1
      obtain ⟨k, hk_lt, hk_pow⟩ := exists_pow_eq_of_ne_zero hprim hbx_ne
      refine ⟨k, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hk_lt, ?_⟩
        rw [hm_eq k, hk_pow, mul_inv_cancel_left₀ hβ]
        exact hx.2
      · rw [hk_pow, mul_inv_cancel_left₀ hβ]
  have hT_eq : T₁ = Finset.univ.filter (fun x : K ↦ tr x = 1) := by
    ext x
    simp only [T₁, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rintro rfl
    simp at h
  have hpart : (Finset.univ.filter (fun x : K ↦ tr x = 0)).card +
      (Finset.univ.filter (fun x : K ↦ tr x = 1)).card = Fintype.card K := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact zmod_two_eq_zero_or_one (tr x)
    · rw [Finset.disjoint_filter]
      intro x _ h0 h1
      rw [h0] at h1
      exact zero_ne_one h1
  have hker_fintype : (Finset.univ.filter (fun x : K ↦ tr x = 0)).card = 2 ^ (n - 1) := by
    have heq_card : (Finset.univ.filter (fun x : K ↦ tr x = 0)).card =
        Fintype.card ↥tr.ker := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp [LinearMap.mem_ker]
    exact heq_card.trans (Nat.card_eq_fintype_card.symm.trans hker_card)
  have htwo_pow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm.one_le_order
    rw [Nat.add_sub_cancel, pow_succ', two_mul]
  rw [hbij, hT_eq]
  omega

/-- **Balance property (zeros)**: in one full period `Finset.range (2 ^ n - 1)` of a binary
$m$-sequence `m` of order `n`, the value `0` occurs `2 ^ (n - 1) - 1` times. -/
theorem IsBinaryMSequence.card_filter_eq_zero {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) :
    ((Finset.range (2 ^ n - 1)).filter (fun i ↦ m i = 0)).card = 2 ^ (n - 1) - 1 := by
  have hpart : ((Finset.range (2 ^ n - 1)).filter (fun i ↦ m i = 0)).card +
      ((Finset.range (2 ^ n - 1)).filter (fun i ↦ m i = 1)).card = 2 ^ n - 1 := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : (Finset.range (2 ^ n - 1)).filter (fun i ↦ m i = 0) ∪
          (Finset.range (2 ^ n - 1)).filter (fun i ↦ m i = 1) = Finset.range (2 ^ n - 1) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi
          rcases zmod_two_eq_zero_or_one (m i) with h0 | h1
          · exact Or.inl ⟨hi, h0⟩
          · exact Or.inr ⟨hi, h1⟩
      rw [hunion, Finset.card_range]
    · rw [Finset.disjoint_filter]
      intro i _ h0 h1
      rw [h0] at h1
      exact zero_ne_one h1
  rw [hm.card_filter_eq_one] at hpart
  have htwo_pow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm.one_le_order
    rw [Nat.add_sub_cancel, pow_succ', two_mul]
  have hle_pow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  omega

/-- Unconditional existence: for every `n ≥ 1`, there exists a binary $m$-sequence
`m : ℕ → ZMod 2` of order `n`. -/
theorem exists_isBinaryMSequence (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ → ZMod 2, IsBinaryMSequence n m := by
  obtain ⟨f, hf⟩ := exists_isPrimitiveBinaryPoly n hn
  have : Fact (Irreducible f) := ⟨hf.irreducible⟩
  let pb : PowerBasis (ZMod 2) (AdjoinRoot f) := AdjoinRoot.powerBasis' hf.monic
  have : Module.Finite (ZMod 2) (AdjoinRoot f) := pb.finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod 2)
  have hfin : Module.finrank (ZMod 2) (AdjoinRoot f) = n := by
    rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hf.natDegree_eq]
  refine ⟨fun i ↦ Algebra.trace (ZMod 2) (AdjoinRoot f) (1 * AdjoinRoot.root f ^ i), ?_⟩
  exact isBinaryMSequence_of_trace_repr hfin hf.isPrimitiveRoot_root one_ne_zero fun _ ↦ rfl

end StructuralProperties

/-! ### 4. Concrete Non-Vacuity and Negative Separation Witnesses over `ZMod 2` -/

section Witnesses

/-- Positive polynomial witness: `X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]` is a primitive binary
polynomial of degree `3`. -/
theorem isPrimitiveBinaryPoly_X_cube_add_X_sq_add_one :
    IsPrimitiveBinaryPoly (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) 3 := by
  set f : (ZMod 2)[X] := X ^ 3 + X ^ 2 + 1
  have hdeg : f.natDegree = 3 := by
    dsimp [f]
    compute_degree!
  have hirr : Irreducible f := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) ?_
    intro a ha
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at ha
    revert a ha
    decide
  have hf0 : f.eval 0 ≠ 0 := by simp [f]
  have hdvd7 : orderOf (PaperLib.Polynomial.quotientXUnit f 1 hf0) ∣ 7 := by
    have hdvd := PaperLib.Polynomial.orderOf_quotientXUnit_one_dvd hirr hf0
    rwa [Nat.card_zmod, hdeg] at hdvd
  have hne1 : orderOf (PaperLib.Polynomial.quotientXUnit f 1 hf0) ≠ 1 := by
    rw [ne_eq, Polynomial.orderOf_quotientXUnit_one_eq_one_iff]
    intro hdvd
    have h1X : (1 - X : (ZMod 2)[X]) ≠ 0 := by
      intro h0
      have hev := congr_arg (Polynomial.eval 0) h0
      simp at hev
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd h1X
    have hdeg1 : (1 - X : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
    omega
  have hord : orderOf (PaperLib.Polynomial.quotientXUnit f 1 hf0) = 2 ^ 3 - 1 :=
    (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd7 |>.resolve_left hne1
  exact ⟨by decide, hdeg, hirr, hf0, hord⟩

/-- Order-`3` binary linear recurrence `m (i + 3) = m i + m (i + 2)` with characteristic
polynomial `X ^ 3 + X ^ 2 + 1`. -/
@[expose] def witnessRecurrence3 : LinearRecurrence (ZMod 2) where
  order := 3
  coeffs := ![1, 0, 1]

private lemma witnessRecurrence3_charPoly :
    witnessRecurrence3.charPoly = (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) := by
  ext k
  rw [LinearRecurrence.charPoly, Polynomial.coeff_sub, Polynomial.coeff_monomial_apply,
    Polynomial.finsetSum_coeff]
  change (if k = 3 then 1 else 0) -
    ∑ x : Fin 3, (Polynomial.monomial (x : ℕ) ((![1, 0, 1] : Fin 3 → ZMod 2) x)).coeff k =
    (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).coeff k
  rw [Fin.sum_univ_three]
  simp only [Polynomial.coeff_monomial_apply]
  rcases lt_trichotomy k 3 with hk | rfl | hk
  · interval_cases k <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · have hdeg : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree < k := by
      have h3 : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    have h0 : (k = 3) = False := eq_false (by omega)
    have h1 : (k = 2) = False := eq_false (by omega)
    have h2 : (k = 0) = False := eq_false (by omega)
    simp [h0, h1, h2]

/-- Canonical period-`7` binary $m$-sequence of order `3` generated by `X ^ 3 + X ^ 2 + 1` from
initial state `(1, 0, 0)`. -/
@[expose] def witnessMSeq3 : ℕ → ZMod 2 :=
  witnessRecurrence3.mkSol ![1, 0, 0]

/-- Defining equation for `witnessMSeq3`. -/
theorem witnessMSeq3_def : witnessMSeq3 = witnessRecurrence3.mkSol ![1, 0, 0] :=
  rfl

/-- Positive $m$-sequence witness: `witnessMSeq3` is a binary $m$-sequence of order `3`. -/
theorem isBinaryMSequence_witness3 : IsBinaryMSequence 3 witnessMSeq3 := by
  refine ⟨by decide, witnessRecurrence3, rfl, ?_,
    witnessRecurrence3.is_sol_mkSol ![1, 0, 0], ?_⟩
  · rw [witnessRecurrence3_charPoly]
    exact isPrimitiveBinaryPoly_X_cube_add_X_sq_add_one
  · intro h0
    have hval := congrFun h0 0
    have hinit : witnessMSeq3 0 = 1 := by
      rw [witnessMSeq3_def]
      convert LinearRecurrence.mkSol_eq_init witnessRecurrence3
        (![1, 0, 0] : Fin witnessRecurrence3.order → ZMod 2) ⟨0, by decide⟩
      rfl
    rw [hval, Pi.zero_apply] at hinit
    exact zero_ne_one hinit

/-- Negative polynomial witness: `X ^ 3 + 1 : (ZMod 2)[X]` is reducible over `ZMod 2` and hence
not a primitive binary polynomial of degree `3`. -/
theorem not_isPrimitiveBinaryPoly_X_cube_add_one :
    ¬ IsPrimitiveBinaryPoly (X ^ 3 + 1 : (ZMod 2)[X]) 3 := by
  intro hf
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_ofNat]
    have h2' : (2 : ZMod 2) = 0 := rfl
    rw [h2', map_zero]
  have hfac : (X ^ 3 + 1 : (ZMod 2)[X]) = (X + 1) * (X ^ 2 + X + 1) := by
    calc (X ^ 3 + 1 : (ZMod 2)[X])
        = (X + 1) * (X ^ 2 + X + 1) - 2 * (X ^ 2 + X) := by ring
      _ = (X + 1) * (X ^ 2 + X + 1) := by rw [h2, zero_mul, sub_zero]
  rcases hf.irreducible.isUnit_or_isUnit hfac with hu | hu
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
    omega
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2' : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    omega

/-- Negative sequence witness: the identically zero sequence is not a binary $m$-sequence of any
order `n`. -/
theorem not_isBinaryMSequence_zero (n : ℕ) : ¬ IsBinaryMSequence n 0 := by
  rintro ⟨_, _, _, _, _, hne⟩
  exact hne rfl

/-- Negative sequence witness: the constant `1` sequence is not a binary $m$-sequence of any order
`n ≥ 2` (since its minimal period is `1 < 2 ^ n - 1`). -/
theorem not_isBinaryMSequence_const_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsBinaryMSequence n (fun _ ↦ 1) := by
  intro hm
  have hlt : 1 < 2 ^ n - 1 := by
    have h4 : 4 ≤ 2 ^ n := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hn)
    omega
  exact hm.shift_ne_self le_rfl hlt rfl

end Witnesses

end PaperLib.InformationTheory
