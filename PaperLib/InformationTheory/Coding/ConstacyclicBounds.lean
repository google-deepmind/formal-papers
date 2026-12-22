module

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.BCHBound
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Euclidean Duality, Distance Bounds, and CRT Decomposition for Constacyclic Codes

Algebraic duality, root-based minimum-distance bounds, and Chinese Remainder Theorem (CRT)
decompositions connecting cyclic and constacyclic linear codes over fields and commutative rings:

1. **Euclidean duals of constacyclic codes**: the right `c`-constacyclic shift and right
   `c⁻¹`-constacyclic shift are mutually adjoint under the Euclidean dot product
   (`InformationTheory.dotProduct_constacyclicShiftEquiv`), so the Euclidean dual of any
   `c`-constacyclic code is `c⁻¹`-constacyclic
   (`InformationTheory.isConstacyclicCode_euclideanDual`). Over a field `F`, when
   `f * g = X ^ n - C (c : F)` (`n ≠ 0`), the Euclidean dual of `TauCeti.cyclicCodeOfGenPoly n g`
   equals `TauCeti.cyclicCodeOfGenPoly n f.reverse`
   (`InformationTheory.euclideanDual_constacyclicCodeOfGenPoly_of_mul_eq` and
   `InformationTheory.euclideanDual_constacyclicCodeOfGenPoly_of_dvd`).
2. **BCH bound for constacyclic codes**: consecutive roots of the form `α * η ^ (b + j)` for
   `α ≠ 0` and a primitive `n`-th root of unity `η` in an extension field `K` force Hamming weight
   at least `m + 1` (`InformationTheory.constacyclic_bch_le_hammingNorm`), yielding the constacyclic
   BCH minimum-distance bound (`InformationTheory.constacyclic_bch_le_hammingMinDist`).
3. **Hartmann–Tzeng bound for cyclic codes**: a two-dimensional arithmetic progression of roots
   `α ^ (a + k + j * b)` (`0 ≤ k < δ - 1`, `0 ≤ j ≤ s`, `2 ≤ δ`, `Nat.gcd b n < δ`) of a primitive
   `n`-th root of unity `α` forces Hamming weight and minimum distance at least `δ + s`
   (`InformationTheory.hartmann_tzeng_le_hammingNorm`,
   `InformationTheory.hartmann_tzeng_le_hammingMinDist`).
4. **CRT decomposition into constacyclic codes**: when `X ^ m - 1` splits over `F` via `m`
   distinct `m`-th roots of unity `ζ : Fin m → Fˣ`, the ambient cyclic quotient algebra
   `F[X] ⧸ (X ^ (m * n) - 1)` is canonically isomorphic to the product of constacyclic quotient
   algebras `∏ i, F[X] ⧸ (X ^ n - C (ζ i))` (`InformationTheory.cyclicCRTQuotEquiv`). For `m = 2`
   and `(2 : F) ≠ 0`, the `(u + v | u - v)` construction (`InformationTheory.plotkinDiffJoin`)
   decomposes `TauCeti.cyclicCodeOfGenPoly (2 * n) (g₁ * g₂)` into a cyclic component (`g₁ ∣ X^n-1`)
   and a negacyclic component (`g₂ ∣ X^n+1`)
   (`InformationTheory.cyclicCodeOfGenPoly_two_mul_eq_plotkinDiffJoin`).
5. **Concrete sharpness witnesses** over `ZMod 5` and `ZMod 11` establishing exact minimum Hamming
   distances and strict improvement of the Hartmann–Tzeng bound over consecutive-root BCH.

## Main declarations

* `InformationTheory.dotProduct_constacyclicShiftEquiv`,
  `InformationTheory.isConstacyclicCode_iff_map_eq`,
  `InformationTheory.isConstacyclicCode_euclideanDual`,
  `InformationTheory.isConstacyclicCode_euclideanDual_iff`,
  `InformationTheory.reverse_X_pow_sub_C_unit`,
  `InformationTheory.reverse_dvd_X_pow_sub_C_inv`,
  `InformationTheory.euclideanDual_constacyclicCodeOfGenPoly_of_mul_eq`,
  `InformationTheory.euclideanDual_constacyclicCodeOfGenPoly_of_dvd`.
* `InformationTheory.constacyclic_bch_le_hammingNorm`,
  `InformationTheory.constacyclic_bch_le_hammingMinDist_of_mul_pow`,
  `InformationTheory.constacyclic_bch_le_hammingMinDist`,
  `InformationTheory.constacyclic_bch_le_hammingMinDist_of_dvd`.
* `InformationTheory.hartmann_tzeng_le_hammingNorm`,
  `InformationTheory.hartmann_tzeng_le_hammingMinDist`,
  `InformationTheory.hartmann_tzeng_le_hammingMinDist_of_dvd`.
* `InformationTheory.cyclicCRTQuotEquiv`, `InformationTheory.cyclicCRTQuotEquiv_mk`,
  `InformationTheory.plotkinDiffMap`, `InformationTheory.plotkinDiffJoin`,
  `InformationTheory.mem_plotkinDiffJoin`, `InformationTheory.finrank_plotkinDiffJoin`,
  `InformationTheory.euclideanDual_plotkinDiffJoin`,
  `InformationTheory.cyclicCodeOfGenPoly_two_mul_eq_plotkinDiffJoin`.
* `InformationTheory.euclideanDual_genPoly_X_sub_two_zmod_five`,
  `InformationTheory.hammingMinDist_genPoly_X_sub_two_zmod_five`,
  `InformationTheory.hammingMinDist_hartmann_tzeng_zmod_eleven`.

## Source correspondence

* Krishna and Sarwate, *Pseudocyclic maximum-distance-separable codes*, IEEE Transactions on
  Information Theory 36(4), 1990, pp. 880–884 (constacyclic BCH bound and Euclidean duality).
* Huffman and Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press, 2003,
  Theorem 4.5.6 (Hartmann–Tzeng bound).
* Hughes, *Constacyclic codes, cocycles and a u + v | u - v construction*, IEEE Transactions on
  Information Theory 46(2), 2000, pp. 674–680 (CRT decomposition and difference Plotkin join).

## References

* Rongxing Qiu, Weijun Fang, *New constructions of MDS symbol-pair codes via simple-root cyclic
  codes*, arXiv:2503.20137 (2025) (source licensed under CC0 1.0).
-/

public section

namespace InformationTheory

open Finset Polynomial
open scoped Matrix

/-! ### 1. Euclidean dual of constacyclic codes -/

section ConstacyclicEuclideanDual

/-- Pairing `constacyclicShiftEquiv R n c u` with `constacyclicShiftEquiv R n c⁻¹ v` preserves the
Euclidean dot product over any commutative semiring `R`. -/
theorem dotProduct_constacyclicShiftEquiv {R : Type*} [CommSemiring R] {n : ℕ} (c : Rˣ)
    (u v : Fin n → R) :
    TauCeti.constacyclicShiftEquiv R n c u ⬝ᵥ TauCeti.constacyclicShiftEquiv R n c⁻¹ v =
      u ⬝ᵥ v := by
  simp only [dotProduct, TauCeti.constacyclicShiftEquiv_apply]
  have hterm : ∀ i : Fin n,
      (if (i : ℕ) = 0 then u ((TauCeti.cyclicShiftPerm n).symm i) * (c : R)
        else u ((TauCeti.cyclicShiftPerm n).symm i)) *
      (if (i : ℕ) = 0 then v ((TauCeti.cyclicShiftPerm n).symm i) * ((c⁻¹ : Rˣ) : R)
        else v ((TauCeti.cyclicShiftPerm n).symm i)) =
      u ((TauCeti.cyclicShiftPerm n).symm i) * v ((TauCeti.cyclicShiftPerm n).symm i) := fun i ↦ by
    split_ifs
    · calc
        (u _ * (c : R)) * (v _ * ((c⁻¹ : Rˣ) : R))
            = (u _ * v _) * ((c : R) * ((c⁻¹ : Rˣ) : R)) := by ring
        _ = u _ * v _ := by rw [Units.mul_inv, mul_one]
    · rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (TauCeti.cyclicShiftPerm n).symm (fun j ↦ u j * v j)

private lemma dotProduct_constacyclicShift_local {R : Type*} [CommSemiring R] {n : ℕ} (c : Rˣ)
    (u v : Fin n → R) :
    TauCeti.constacyclicShift R n c u ⬝ᵥ TauCeti.constacyclicShift R n c⁻¹ v = u ⬝ᵥ v :=
  dotProduct_constacyclicShiftEquiv c u v

/-- Over a commutative semiring `R`, a linear code `C` is `c`-constacyclic if and only if
`C.map (constacyclicShift R n c) = C`. -/
theorem isConstacyclicCode_iff_map_eq {R : Type*} [CommSemiring R] {n : ℕ} {c : Rˣ}
    {C : TauCeti.LinearCode R (Fin n)} :
    TauCeti.IsConstacyclicCode c C ↔ C.map (TauCeti.constacyclicShift R n c) = C := by
  constructor
  · intro hC
    refine le_antisymm (TauCeti.isConstacyclicCode_iff_map_le.mp hC) fun v hv ↦ ?_
    cases n with
    | zero => exact ⟨v, hv, Subsingleton.elim _ _⟩
    | succ m =>
      have hpow : ((TauCeti.constacyclicShiftEquiv R (m + 1) c) ^ m) v ∈ C :=
        hC.isQuasiTwistedCode m v hv
      refine ⟨((c⁻¹ : Rˣ) : R) • (((TauCeti.constacyclicShiftEquiv R (m + 1) c) ^ m) v),
        C.smul_mem _ hpow, ?_⟩
      ext i
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change ((c⁻¹ : Rˣ) : R) *
        (TauCeti.constacyclicShiftEquiv R (m + 1) c
          (((TauCeti.constacyclicShiftEquiv R (m + 1) c) ^ m) v) i) = v i
      have hiter :
          TauCeti.constacyclicShiftEquiv R (m + 1) c
            (((TauCeti.constacyclicShiftEquiv R (m + 1) c) ^ m) v) =
          ((TauCeti.constacyclicShiftEquiv R (m + 1) c) ^ (m + 1)) v := by
        rw [pow_succ']; rfl
      rw [hiter, TauCeti.constacyclicShiftEquiv_pow_self]
      calc
        ((c⁻¹ : Rˣ) : R) * (v i * (c : R)) = v i * (((c⁻¹ : Rˣ) : R) * (c : R)) := by ring
        _ = v i := by rw [Units.inv_mul, mul_one]
  · exact fun h ↦ TauCeti.isConstacyclicCode_iff_map_le.mpr h.le

/-- If `C` is a `c`-constacyclic code over a commutative semiring `R`, then its Euclidean dual
`Submodule.euclideanDual C` is `c⁻¹`-constacyclic. -/
theorem isConstacyclicCode_euclideanDual {R : Type*} [CommSemiring R] {n : ℕ} {c : Rˣ}
    {C : TauCeti.LinearCode R (Fin n)} (hC : TauCeti.IsConstacyclicCode c C) :
    TauCeti.IsConstacyclicCode c⁻¹ (Submodule.euclideanDual C) := by
  have hmap : C.map (TauCeti.constacyclicShift R n c) = C := isConstacyclicCode_iff_map_eq.mp hC
  intro y hy
  rw [Submodule.mem_euclideanDual] at hy ⊢
  intro x hx
  rw [← hmap, Submodule.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rw [dotProduct_constacyclicShift_local]
  exact hy u hu

/-- Over a field `F`, `Submodule.euclideanDual C` is `c⁻¹`-constacyclic if and only if `C` is
`c`-constacyclic. -/
theorem isConstacyclicCode_euclideanDual_iff {F : Type*} [Field F] {n : ℕ} {c : Fˣ}
    {C : TauCeti.LinearCode F (Fin n)} :
    TauCeti.IsConstacyclicCode c⁻¹ (Submodule.euclideanDual C) ↔
      TauCeti.IsConstacyclicCode c C := by
  refine ⟨fun h ↦ ?_, isConstacyclicCode_euclideanDual⟩
  have h2 := isConstacyclicCode_euclideanDual h
  simpa only [inv_inv, Submodule.euclideanDual_euclideanDual] using h2

/-- Over any nontrivial commutative ring `R`, the reciprocal polynomial of `X ^ n - C (c : R)` is
`C (-(c : R)) * (X ^ n - C ((c⁻¹ : Rˣ) : R))`. -/
theorem reverse_X_pow_sub_C_unit {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (c : Rˣ) :
    (X ^ n - C (c : R)).reverse = C (-(c : R)) * (X ^ n - C ((c⁻¹ : Rˣ) : R)) := by
  have hsub : (X ^ n - C (c : R) : R[X]) = X ^ n + C (-(c : R)) := by
    rw [map_neg, sub_eq_add_neg]
  have hrev_pow : (X ^ n : R[X]).reverse = 1 := by
    rw [← one_mul (X ^ n : R[X]), reverse_mul_X_pow, ← C_1, reverse_C, C_1]
  have hmul : -(c : R) * ((c⁻¹ : Rˣ) : R) = -1 := by rw [neg_mul, Units.mul_inv]
  have hneg1 : (C (-1 : R) : R[X]) = -1 := by rw [map_neg, C_1]
  rw [hsub, reverse_add_C, hrev_pow, natDegree_X_pow, mul_sub, ← C_mul, hmul, hneg1]
  ring

private lemma eval_zero_ne_zero_of_dvd_X_pow_sub_C_unit {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {c : Rˣ} {f : R[X]} (hf : f ∣ X ^ n - C (c : R)) : f.eval 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := hf
  intro h0
  have hev := congrArg (Polynomial.eval 0) hg
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul, h0, zero_mul,
    zero_pow (NeZero.ne n), zero_sub] at hev
  exact c.ne_zero (neg_eq_zero.mp hev)

private lemma natDegree_reverse_of_dvd_X_pow_sub_C_unit {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {c : Rˣ} {f : R[X]} (hf : f ∣ X ^ n - C (c : R)) :
    f.reverse.natDegree = f.natDegree := by
  have hc0 : f.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using eval_zero_ne_zero_of_dvd_X_pow_sub_C_unit hf
  rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0),
    Nat.sub_zero]

private lemma reverse_reverse_of_dvd_X_pow_sub_C_unit {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {c : Rˣ} {f : R[X]} (hf : f ∣ X ^ n - C (c : R)) :
    f.reverse.reverse = f := by
  ext k
  rw [coeff_reverse, coeff_reverse, natDegree_reverse_of_dvd_X_pow_sub_C_unit hf, revAt_invol]

/-- Over an integral domain `R`, if `f * g = X ^ n - C (c : R)`, then
`f.reverse ∣ X ^ n - C ((c⁻¹ : Rˣ) : R)`. -/
theorem reverse_dvd_X_pow_sub_C_inv {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {c : Rˣ}
    {f g : R[X]} (hfg : f * g = X ^ n - C (c : R)) :
    f.reverse ∣ X ^ n - C ((c⁻¹ : Rˣ) : R) := by
  refine ⟨C (-((c⁻¹ : Rˣ) : R)) * g.reverse, ?_⟩
  have hmul : -((c⁻¹ : Rˣ) : R) * -(c : R) = 1 := by rw [neg_mul_neg, Units.inv_mul]
  calc
    X ^ n - C ((c⁻¹ : Rˣ) : R)
        = C (-((c⁻¹ : Rˣ) : R) * -(c : R)) * (X ^ n - C ((c⁻¹ : Rˣ) : R)) := by
          rw [hmul, C_1, one_mul]
    _ = C (-((c⁻¹ : Rˣ) : R)) * (C (-(c : R)) * (X ^ n - C ((c⁻¹ : Rˣ) : R))) := by
          rw [C_mul, mul_assoc]
    _ = C (-((c⁻¹ : Rˣ) : R)) * (f * g).reverse := by rw [hfg, reverse_X_pow_sub_C_unit]
    _ = f.reverse * (C (-((c⁻¹ : Rˣ) : R)) * g.reverse) := by
          rw [reverse_mul_of_domain, mul_left_comm]

private lemma reflect_eq_reverse_mul_X_pow_local {R : Type*} [Semiring R] {N : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ N) :
    Polynomial.reflect N p = p.reverse * X ^ (N - p.natDegree) := by
  ext m
  rw [coeff_reflect, coeff_mul_X_pow']
  split_ifs with hm
  · rw [coeff_reverse]
    by_cases hmN : m ≤ N
    · rw [revAt_le hmN, revAt_le (by omega)]; congr 1; omega
    · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hmN), revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · have hmN : m ≤ N := by omega
    rw [revAt_le hmN, coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma coeff_mul_reflect_eq_dotProduct_local {R : Type*} [CommSemiring R] {n : ℕ} [NeZero n]
    (x y : Fin n → R) :
    (TauCeti.codewordToPoly x *
      Polynomial.reflect (n - 1) (TauCeti.codewordToPoly y)).coeff (n - 1) = x ⬝ᵥ y := by
  have hsucc : (n - 1).succ = n := Nat.succ_pred_eq_of_pos (NeZero.pos n)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (TauCeti.codewordToPoly x).coeff i *
      (Polynomial.reflect (n - 1) (TauCeti.codewordToPoly y)).coeff j),
    hsucc, dotProduct, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev : revAt (n - 1) (n - 1 - (i : ℕ)) = (i : ℕ) := by
    rw [revAt_le (Nat.sub_le _ _)]; omega
  rw [TauCeti.coeff_codewordToPoly, coeff_reflect, hrev, TauCeti.coeff_codewordToPoly]

/-- **Euclidean dual of a constacyclic code**: over a field `F` (`n ≠ 0`), if `c : Fˣ` and
`f * g = X ^ n - C (c : F)`, then
`Submodule.euclideanDual (cyclicCodeOfGenPoly n g) = cyclicCodeOfGenPoly n f.reverse`. -/
theorem euclideanDual_constacyclicCodeOfGenPoly_of_mul_eq {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {c : Fˣ} {f g : F[X]} (hfg : f * g = X ^ n - C (c : F)) :
    Submodule.euclideanDual (TauCeti.cyclicCodeOfGenPoly n g) =
      TauCeti.cyclicCodeOfGenPoly n f.reverse := by
  have hpos : 0 < n := NeZero.pos n
  have hf_dvd : f ∣ X ^ n - C (c : F) := ⟨g, hfg.symm⟩
  have hg_dvd : g ∣ X ^ n - C (c : F) := ⟨f, by rw [← hfg, mul_comm]⟩
  have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_C hf_dvd
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_C hg_dvd
  have hfrev_dvd : f.reverse ∣ X ^ n - C ((c⁻¹ : Fˣ) : F) := reverse_dvd_X_pow_sub_C_inv hfg
  have hle : TauCeti.cyclicCodeOfGenPoly n f.reverse ≤
      Submodule.euclideanDual (TauCeti.cyclicCodeOfGenPoly n g) := by
    intro y hy
    rw [Submodule.mem_euclideanDual]
    intro x hx
    rw [← coeff_mul_reflect_eq_dotProduct_local x y]
    obtain ⟨q₁, hq₁⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hx
    obtain ⟨q₂, hq₂⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hy
    set a := TauCeti.codewordToPoly x
    set b := TauCeti.codewordToPoly y
    have ha_deg : a.natDegree ≤ n - 1 :=
      Nat.le_sub_one_of_lt (TauCeti.natDegree_codewordToPoly_lt x)
    have hb_deg : b.natDegree ≤ n - 1 :=
      Nat.le_sub_one_of_lt (TauCeti.natDegree_codewordToPoly_lt y)
    have href := reflect_eq_reverse_mul_X_pow_local hb_deg
    have hbrev : b.reverse = f * q₂.reverse := by
      rw [hq₂, reverse_mul_of_domain, reverse_reverse_of_dvd_X_pow_sub_C_unit hf_dvd]
    obtain ⟨r, hr⟩ : (X ^ n - C (c : F)) ∣ a * Polynomial.reflect (n - 1) b :=
      ⟨q₁ * q₂.reverse * X ^ (n - 1 - b.natDegree), by rw [hq₁, href, hbrev, ← hfg]; ring⟩
    rw [hr]
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hXn0 : (X ^ n - C (c : F)) ≠ 0 := (monic_X_pow_sub_C (c : F) (NeZero.ne n)).ne_zero
      have hXn_deg : (X ^ n - C (c : F)).natDegree = n := natDegree_X_pow_sub_C (a := (c : F))
      have hab_ne : a * Polynomial.reflect (n - 1) b ≠ 0 := hr ▸ mul_ne_zero hXn0 hr0
      have hbref_deg : (Polynomial.reflect (n - 1) b).natDegree ≤ n - 1 := by
        rw [href]
        calc
          (b.reverse * X ^ (n - 1 - b.natDegree)).natDegree
              ≤ b.reverse.natDegree + (X ^ (n - 1 - b.natDegree) : F[X]).natDegree :=
            natDegree_mul_le
          _ ≤ b.natDegree + (n - 1 - b.natDegree) :=
            Nat.add_le_add (reverse_natDegree_le b) (natDegree_X_pow_le _)
          _ = n - 1 := Nat.add_sub_cancel' hb_deg
      have hr_bound : n + r.natDegree ≤ (n - 1) + (n - 1) := by
        calc
          n + r.natDegree = ((X ^ n - C (c : F)) * r).natDegree := by
            rw [natDegree_mul hXn0 hr0, hXn_deg]
          _ = a.natDegree + (Polynomial.reflect (n - 1) b).natDegree := by
            rw [← hr, natDegree_mul (left_ne_zero_of_mul hab_ne) (right_ne_zero_of_mul hab_ne)]
          _ ≤ (n - 1) + (n - 1) := Nat.add_le_add ha_deg hbref_deg
      have hr_lt : r.natDegree < n - 1 := by omega
      have hnot_le : ¬ n ≤ n - 1 := by omega
      rw [sub_mul, coeff_sub, coeff_X_pow_mul', coeff_C_mul]
      simp [hnot_le, coeff_eq_zero_of_natDegree_lt hr_lt]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hsum_deg : f.natDegree + g.natDegree = n := by
    rw [← natDegree_mul hf0 hg0, hfg, natDegree_X_pow_sub_C (a := (c : F))]
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (TauCeti.cyclicCodeOfGenPoly n g)
  rw [TauCeti.finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd, Fintype.card_fin] at hdual_dim
  rw [TauCeti.finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hfrev_dvd,
    natDegree_reverse_of_dvd_X_pow_sub_C_unit hf_dvd]
  omega

/-- Over a field `F` (`n ≠ 0`), if `g ∣ X ^ n - C (c : F)` for a unit `c : Fˣ`, then the Euclidean
dual of `cyclicCodeOfGenPoly n g` equals
`cyclicCodeOfGenPoly n ((X ^ n - C (c : F)) / g).reverse`. -/
theorem euclideanDual_constacyclicCodeOfGenPoly_of_dvd {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {c : Fˣ} {g : F[X]} (hg : g ∣ X ^ n - C (c : F)) :
    Submodule.euclideanDual (TauCeti.cyclicCodeOfGenPoly n g) =
      TauCeti.cyclicCodeOfGenPoly n ((X ^ n - C (c : F)) / g).reverse :=
  euclideanDual_constacyclicCodeOfGenPoly_of_mul_eq
    (by
      rw [mul_comm]
      exact EuclideanDomain.mul_div_cancel' (TauCeti.ne_zero_of_dvd_X_pow_sub_C hg) hg)

end ConstacyclicEuclideanDual

/-! ### 2. BCH bound for constacyclic codes -/

section ConstacyclicBCH

variable {F K : Type*} [Field F] [DecidableEq F] [Field K] [Algebra F K]

/-- **Word-level constacyclic BCH bound**: if `v : Fin n → F` is nonzero, `α ∈ K` is nonzero, `η`
is a primitive `n`-th root of unity in `K`, and `codewordToPoly v` vanishes at `m` consecutive
points `α * η ^ (b + j)` (`0 ≤ j < m`), then `m + 1 ≤ hammingNorm v`. -/
theorem constacyclic_bch_le_hammingNorm {n : ℕ} [NeZero n] {α η : K} (hα : α ≠ 0)
    (hη : IsPrimitiveRoot η n) {b m : ℕ} {v : Fin n → F} (hv : v ≠ 0)
    (hroots : ∀ j ∈ Finset.range m, aeval (α * η ^ (b + j)) (TauCeti.codewordToPoly v) = 0) :
    m + 1 ≤ hammingNorm v := by
  classical
  let v' : Fin n → K := fun k ↦ algebraMap F K (v k) * α ^ (k : ℕ)
  have hzero_iff : ∀ k : Fin n, v' k = 0 ↔ v k = 0 := fun k ↦ by
    simp only [v', mul_eq_zero, pow_eq_zero_iff', hα, false_and, or_false, map_eq_zero]
  have hnorm : hammingNorm v' = hammingNorm v := by
    simp only [hammingNorm]
    congr 1
    ext k
    simp [hzero_iff k]
  have hv' : v' ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    exact fun h0 ↦ hk ((hzero_iff k).mp (congrFun h0 k))
  have hroots' : ∀ j ∈ Finset.range m, aeval (η ^ (b + j)) (TauCeti.codewordToPoly v') = 0 := by
    intro j hj
    rw [TauCeti.aeval_codewordToPoly]
    have hprev := hroots j hj
    rw [TauCeti.aeval_codewordToPoly] at hprev
    simpa only [v', RingHom.id_apply, Algebra.algebraMap_self, mul_pow, mul_assoc] using hprev
  rw [← hnorm]
  exact TauCeti.add_one_le_hammingNorm_of_aeval_primitiveRoot_pow_eq_zero hη hv' hroots'

/-- **Constacyclic BCH bound** (coset-of-roots form): if `α ≠ 0`, `η` is a primitive `n`-th root
of unity in `K`, `2 ≤ δ`, `cyclicCodeOfGenPoly n g ≠ ⊥`, and `g` vanishes at `α * η ^ (b + i)` for
all `0 ≤ i < δ - 1`, then `(cyclicCodeOfGenPoly n g).hammingMinDist ≥ δ`. -/
theorem constacyclic_bch_le_hammingMinDist_of_mul_pow {n : ℕ} [NeZero n] {α η : K} (hα : α ≠ 0)
    (hη : IsPrimitiveRoot η n) {b δ : ℕ} (hδ : 2 ≤ δ) {g : F[X]}
    (hne : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥)
    (hroots : ∀ i ∈ Finset.range (δ - 1), aeval (α * η ^ (b + i)) g = 0) :
    δ ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  have hne' : (TauCeti.cyclicCodeOfGenPoly n g).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne (Submodule.ext fun v ↦
      by simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp hbot v)
  refine (Set.le_hammingMinDist_iff_hammingNorm hne').mpr fun v hv hv0 ↦ ?_
  obtain ⟨q, hq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hv
  have hv_roots : ∀ i ∈ Finset.range (δ - 1),
      aeval (α * η ^ (b + i)) (TauCeti.codewordToPoly v) = 0 := fun i hi ↦ by
    rw [hq, map_mul, hroots i hi, zero_mul]
  have hbound := constacyclic_bch_le_hammingNorm hα hη hv0 hv_roots
  omega

/-- **Constacyclic BCH bound** (primitive `(r * n)`-th root form): if `α ∈ K` is a primitive
`(r * n)`-th root of unity (`n ≠ 0`, `r ≠ 0`), `2 ≤ δ`, `cyclicCodeOfGenPoly n g ≠ ⊥`, and `g`
vanishes at `α ^ (a + r * i)` for all `0 ≤ i < δ - 1`, then the minimum Hamming distance of
`cyclicCodeOfGenPoly n g` is at least `δ`. -/
theorem constacyclic_bch_le_hammingMinDist {n r : ℕ} [NeZero n] [NeZero r] {α : K}
    (hα : IsPrimitiveRoot α (r * n)) {a δ : ℕ} (hδ : 2 ≤ δ) {g : F[X]}
    (hne : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥)
    (hroots : ∀ i ∈ Finset.range (δ - 1), aeval (α ^ (a + r * i)) g = 0) :
    δ ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  have hrn : r * n ≠ 0 := mul_ne_zero (NeZero.ne r) (NeZero.ne n)
  have hα_ne : α ^ a ≠ 0 := pow_ne_zero a (hα.ne_zero hrn)
  have hη : IsPrimitiveRoot (α ^ r) n := by
    have hdvd := hα.pow_of_dvd (NeZero.ne r) (dvd_mul_right r n)
    rwa [Nat.mul_div_right n (NeZero.pos r)] at hdvd
  refine constacyclic_bch_le_hammingMinDist_of_mul_pow (b := 0) hα_ne hη hδ hne fun i hi ↦ ?_
  simpa only [zero_add, ← pow_mul, ← pow_add] using hroots i hi

/-- **Constacyclic BCH bound** for a proper divisor `g ∣ X ^ n - C c₀` (`g.natDegree < n`). -/
theorem constacyclic_bch_le_hammingMinDist_of_dvd {n r : ℕ} [NeZero n] [NeZero r] {α : K}
    (hα : IsPrimitiveRoot α (r * n)) {a δ : ℕ} (hδ : 2 ≤ δ) {c₀ : F} {g : F[X]}
    (hg : g ∣ X ^ n - C c₀) (hdeg : g.natDegree < n)
    (hroots : ∀ i ∈ Finset.range (δ - 1), aeval (α ^ (a + r * i)) g = 0) :
    δ ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  have hne : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥ := by
    intro hbot
    have hfr := TauCeti.finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg
    rw [hbot, finrank_bot] at hfr
    omega
  exact constacyclic_bch_le_hammingMinDist hα hδ hne hroots

end ConstacyclicBCH

/-! ### 3. Hartmann–Tzeng bound for cyclic codes -/

section HartmannTzeng

variable {F K : Type*} [Field F] [DecidableEq F] [Field K] [Algebra F K]

private lemma card_filter_pow_mul_eq_le_gcd [DecidableEq K] {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) (b : ℕ) (W : Finset (Fin n)) (i₀ : Fin n) :
    (W.filter (fun i : Fin n ↦ α ^ (b * (i : ℕ)) = α ^ (b * (i₀ : ℕ)))).card ≤ Nat.gcd b n := by
  let g := Nat.gcd b n
  have hn_pos : 0 < n := NeZero.pos n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b hn_pos
  let m := n / g
  have hmg : g * m = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right b n)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmg; omega
  have hcop : Nat.Coprime m (b / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hα_ne : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  let q : Fin n → Fin g := fun i ↦
    ⟨(i : ℕ) / m, Nat.div_lt_of_lt_mul (by rw [mul_comm, hmg]; exact i.isLt)⟩
  have hinj_le : ∀ {i₁ i₂ : Fin n}, i₁ ≤ i₂ →
      α ^ (b * (i₁ : ℕ)) = α ^ (b * (i₂ : ℕ)) → q i₁ = q i₂ → i₁ = i₂ := by
    intro i₁ i₂ hle hpow hq
    have hq_val : (i₁ : ℕ) / m = (i₂ : ℕ) / m := congrArg Fin.val hq
    have hi₁_eq : m * ((i₂ : ℕ) / m) + (i₁ : ℕ) % m = (i₁ : ℕ) :=
      hq_val ▸ Nat.div_add_mod (i₁ : ℕ) m
    have hi₂_eq : m * ((i₂ : ℕ) / m) + (i₂ : ℕ) % m = (i₂ : ℕ) := Nat.div_add_mod (i₂ : ℕ) m
    have hrem₁ : (i₁ : ℕ) % m < m := Nat.mod_lt _ hm_pos
    have hrem₂ : (i₂ : ℕ) % m < m := Nat.mod_lt _ hm_pos
    have hle_val : (i₁ : ℕ) ≤ (i₂ : ℕ) := hle
    have hdiff_lt : (i₂ : ℕ) - (i₁ : ℕ) < m := by omega
    have hpow_diff : α ^ (b * ((i₂ : ℕ) - (i₁ : ℕ))) = 1 := by
      have hexp : b * (i₂ : ℕ) = b * (i₁ : ℕ) + b * ((i₂ : ℕ) - (i₁ : ℕ)) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hle_val]
      have hmul_eq : α ^ (b * (i₁ : ℕ)) * α ^ (b * ((i₂ : ℕ) - (i₁ : ℕ))) =
          α ^ (b * (i₁ : ℕ)) * 1 := by
        rw [← pow_add, ← hexp, hpow, mul_one]
      exact mul_left_cancel₀ (pow_ne_zero _ hα_ne) hmul_eq
    have hdvd_n : n ∣ b * ((i₂ : ℕ) - (i₁ : ℕ)) := hα.dvd_of_pow_eq_one _ hpow_diff
    have hdvd_gm : g * m ∣ g * ((b / g) * ((i₂ : ℕ) - (i₁ : ℕ))) := by
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left b n), hmg]
      exact hdvd_n
    have hdvd_m : m ∣ (b / g) * ((i₂ : ℕ) - (i₁ : ℕ)) :=
      Nat.dvd_of_mul_dvd_mul_left hg_pos hdvd_gm
    have hdvd_diff : m ∣ (i₂ : ℕ) - (i₁ : ℕ) := hcop.dvd_of_dvd_mul_left hdvd_m
    have hzero : (i₂ : ℕ) - (i₁ : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
    exact Fin.ext (by omega)
  let Z₀ := W.filter (fun i : Fin n ↦ α ^ (b * (i : ℕ)) = α ^ (b * (i₀ : ℕ)))
  have hinj : Set.InjOn q Z₀ := by
    intro i₁ hi₁ i₂ hi₂ hq
    have hp₁ : α ^ (b * (i₁ : ℕ)) = α ^ (b * (i₀ : ℕ)) :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
    have hp₂ : α ^ (b * (i₂ : ℕ)) = α ^ (b * (i₀ : ℕ)) :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
    rcases le_total i₁ i₂ with hle | hle
    · exact hinj_le hle (hp₁.trans hp₂.symm) hq
    · exact (hinj_le hle (hp₂.trans hp₁.symm) hq.symm).symm
  calc
    Z₀.card ≤ (Finset.univ : Finset (Fin g)).card :=
      Finset.card_le_card_of_injOn q (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = g := Fintype.card_fin g

/-- **Word-level Hartmann–Tzeng bound**: if `α ∈ K` is a primitive `n`-th root of unity, `2 ≤ δ`,
`Nat.gcd b n < δ`, and a nonzero word `v : Fin n → F` satisfies
`aeval (α ^ (a + k + j * b)) (codewordToPoly v) = 0` for all `0 ≤ k < δ - 1` and `0 ≤ j ≤ s`,
then `δ + s ≤ hammingNorm v`. -/
theorem hartmann_tzeng_le_hammingNorm {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {a b δ s : ℕ} (hδ : 2 ≤ δ) (hb : Nat.gcd b n < δ) {v : Fin n → F} (hv : v ≠ 0)
    (hroots : ∀ k ∈ Finset.range (δ - 1), ∀ j ∈ Finset.range (s + 1),
      aeval (α ^ (a + k + j * b)) (TauCeti.codewordToPoly v) = 0) :
    δ + s ≤ hammingNorm v := by
  classical
  have hbch : δ ≤ hammingNorm v := by
    have h0 : ∀ k ∈ Finset.range (δ - 1), aeval (α ^ (a + k)) (TauCeti.codewordToPoly v) = 0 := by
      intro k hk
      simpa only [zero_mul, add_zero] using hroots k hk 0 (Finset.mem_range.mpr (Nat.succ_pos s))
    have h1 := TauCeti.add_one_le_hammingNorm_of_aeval_primitiveRoot_pow_eq_zero hα hv h0
    omega
  by_contra hlt
  set W : Finset (Fin n) := Finset.univ.filter (fun i ↦ v i ≠ 0)
  have hWcard : W.card = hammingNorm v := by simp [W, hammingNorm]
  set w : ℕ := W.card
  have hw_ge : δ ≤ w := hWcard ▸ hbch
  have hw_lt : w < δ + s := hWcard ▸ Nat.lt_of_not_ge hlt
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀W⟩ := hWne
  set Z₀ : Finset (Fin n) := W.filter (fun i ↦ α ^ (b * (i : ℕ)) = α ^ (b * (i₀ : ℕ)))
  have hZ₀_sub : Z₀ ⊆ W := Finset.filter_subset _ W
  have hZ₀_le : Z₀.card ≤ δ - 1 := by
    have hcard : Z₀.card ≤ Nat.gcd b n := card_filter_pow_mul_eq_le_gcd hα b W i₀
    omega
  have hsdiff_card : w - (δ - 1) ≤ (W \ Z₀).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hZ₀_sub]
    omega
  obtain ⟨S, hS_sub_sdiff, hScard⟩ := Finset.exists_subset_card_eq hsdiff_card
  have hS_sub_W : S ⊆ W := hS_sub_sdiff.trans Finset.sdiff_subset
  have hS_le_s : S.card ≤ s := by omega
  set U : Finset (Fin n) := W \ S
  have hUcard : U.card = δ - 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub_W, hScard]
    omega
  have hi₀Z₀ : i₀ ∈ Z₀ := Finset.mem_filter.mpr ⟨hi₀W, rfl⟩
  have hi₀_not_S : i₀ ∉ S := fun hiS ↦ (Finset.mem_sdiff.mp (hS_sub_sdiff hiS)).2 hi₀Z₀
  have hi₀U : i₀ ∈ U := Finset.mem_sdiff.mpr ⟨hi₀W, hi₀_not_S⟩
  let P : K[X] := ∏ u ∈ S, (X - C (α ^ (b * (u : ℕ))))
  have hP_deg : P.natDegree = S.card := by
    rw [natDegree_prod_of_monic S _ fun u _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hP_eval_zero : ∀ u ∈ S, P.eval (α ^ (b * (u : ℕ))) = 0 := fun u hu ↦ by
    rw [eval_prod]
    exact Finset.prod_eq_zero hu (by simp)
  have hP_eval_i₀_ne : P.eval (α ^ (b * (i₀ : ℕ))) ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro u hu
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro heq
    have huZ₀ : u ∈ Z₀ := Finset.mem_filter.mpr ⟨hS_sub_W hu, heq.symm⟩
    exact (Finset.mem_sdiff.mp (hS_sub_sdiff hu)).2 huZ₀
  have hsum_U_zero : ∀ k ∈ Finset.range (δ - 1),
      ∑ i ∈ U, (algebraMap F K (v i) * α ^ (a * (i : ℕ)) *
        P.eval (α ^ (b * (i : ℕ)))) * (α ^ (i : ℕ)) ^ k = 0 := by
    intro k hk
    have hlin : ∑ j ∈ Finset.range (S.card + 1),
        P.coeff j * aeval (α ^ (a + k + j * b)) (TauCeti.codewordToPoly v) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < s + 1 := by rw [Finset.mem_range] at hj; omega
      rw [hroots k hk j (Finset.mem_range.mpr hj_lt), mul_zero]
    have hexpand : ∑ j ∈ Finset.range (S.card + 1),
        P.coeff j * aeval (α ^ (a + k + j * b)) (TauCeti.codewordToPoly v) =
      ∑ i ∈ W, (algebraMap F K (v i) * α ^ (a * (i : ℕ)) *
        P.eval (α ^ (b * (i : ℕ)))) * (α ^ (i : ℕ)) ^ k := by
      have hfilter : ∀ j : ℕ,
          aeval (α ^ (a + k + j * b)) (TauCeti.codewordToPoly v) =
            ∑ i ∈ W, algebraMap F K (v i) * (α ^ (a + k + j * b)) ^ (i : ℕ) := fun j ↦ by
        rw [TauCeti.aeval_codewordToPoly, ← Finset.sum_filter_of_ne (p := fun i ↦ v i ≠ 0)]
        intro i _ hne h0
        simp [h0] at hne
      simp_rw [hfilter, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hPeval : P.eval (α ^ (b * (i : ℕ))) =
          ∑ j ∈ Finset.range (S.card + 1), P.coeff j * (α ^ (b * (i : ℕ))) ^ j := by
        rw [Polynomial.eval_eq_sum_range, hP_deg]
      rw [hPeval, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : (a + k + j * b) * (i : ℕ) =
          a * (i : ℕ) + b * (i : ℕ) * j + (i : ℕ) * k := by ring
      rw [← pow_mul, hexp, pow_add, pow_add, pow_mul, pow_mul]
      ring
    rw [hexpand] at hlin
    have hsplit : W = U ∪ S := (Finset.sdiff_union_of_subset hS_sub_W).symm
    rw [hsplit, Finset.sum_union Finset.sdiff_disjoint] at hlin
    have hS_sum : ∑ i ∈ S, (algebraMap F K (v i) * α ^ (a * (i : ℕ)) *
        P.eval (α ^ (b * (i : ℕ)))) * (α ^ (i : ℕ)) ^ k = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by rw [hP_eval_zero u hu, mul_zero, zero_mul]
    rw [hS_sum, add_zero] at hlin
    exact hlin
  set m : ℕ := δ - 1
  let e : Fin m ≃o U := Finset.orderIsoOfFin U hUcard
  let x : Fin m → K := fun r ↦ α ^ ((e r : Fin n) : ℕ)
  let y : Fin m → K := fun r ↦
    algebraMap F K (v (e r)) * α ^ (a * ((e r : Fin n) : ℕ)) *
      P.eval (α ^ (b * ((e r : Fin n) : ℕ)))
  have hmulVec : (Matrix.vandermonde x)ᵀ *ᵥ y = 0 := by
    ext k
    have hzero := hsum_U_zero (k : ℕ) (Finset.mem_range.mpr k.isLt)
    rw [← Finset.sum_coe_sort U] at hzero
    have hequiv : ∑ i : U, (algebraMap F K (v i) * α ^ (a * ((i : Fin n) : ℕ)) *
        P.eval (α ^ (b * ((i : Fin n) : ℕ)))) * (α ^ ((i : Fin n) : ℕ)) ^ (k : ℕ) =
        ∑ r : Fin m, y r * x r ^ (k : ℕ) :=
      (Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl).symm
    rw [hequiv] at hzero
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    rw [← hzero]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hdet_ne : Matrix.det (Matrix.vandermonde x) ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun r₁ _ ↦ Finset.prod_ne_zero_iff.mpr fun r₂ hr₂ ↦ ?_
    rw [Finset.mem_Ioi] at hr₂
    apply sub_ne_zero.mpr
    intro heq
    have hlt_fin : (e r₁ : Fin n) < (e r₂ : Fin n) := e.strictMono hr₂
    have hinj := hα.pow_inj (e r₁).val.isLt (e r₂).val.isLt heq.symm
    exact Nat.ne_of_lt hlt_fin hinj
  have hdet_t_ne : Matrix.det (Matrix.vandermonde x)ᵀ ≠ 0 := by
    rw [Matrix.det_transpose]; exact hdet_ne
  have hy0 : y = 0 := by
    have h : ((Matrix.vandermonde x)ᵀ)⁻¹ *ᵥ ((Matrix.vandermonde x)ᵀ *ᵥ y) = 0 := by
      rw [hmulVec, Matrix.mulVec_zero]
    have hinv := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_t_ne)
    simpa [Matrix.mulVec_mulVec, hinv] using h
  let r₀ : Fin m := e.symm ⟨i₀, hi₀U⟩
  have hyr₀ : y r₀ = 0 := congrFun hy0 r₀
  have her₀ : (e r₀ : Fin n) = i₀ := congrArg Subtype.val (e.apply_symm_apply ⟨i₀, hi₀U⟩)
  dsimp only [y] at hyr₀
  rw [her₀] at hyr₀
  have hvi₀_ne : algebraMap F K (v i₀) ≠ 0 :=
    (map_ne_zero_iff (algebraMap F K) (RingHom.injective _)).mpr (Finset.mem_filter.mp hi₀W).2
  have hα_pow_ne : α ^ (a * (i₀ : ℕ)) ≠ 0 := pow_ne_zero _ (hα.ne_zero (NeZero.ne n))
  exact mul_ne_zero (mul_ne_zero hvi₀_ne hα_pow_ne) hP_eval_i₀_ne hyr₀

/-- **Hartmann–Tzeng bound** for cyclic codes: if `α ∈ K` is a primitive `n`-th root of unity,
`2 ≤ δ`, `Nat.gcd b n < δ`, `cyclicCodeOfGenPoly n g ≠ ⊥`, and `g` vanishes at
`α ^ (a + k + j * b)` for all `0 ≤ k < δ - 1` and `0 ≤ j ≤ s`, then the minimum Hamming distance
of `cyclicCodeOfGenPoly n g` is at least `δ + s`. -/
theorem hartmann_tzeng_le_hammingMinDist {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {a b δ s : ℕ} (hδ : 2 ≤ δ) (hb : Nat.gcd b n < δ) {g : F[X]}
    (hne : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥)
    (hroots : ∀ k ∈ Finset.range (δ - 1), ∀ j ∈ Finset.range (s + 1),
      aeval (α ^ (a + k + j * b)) g = 0) :
    δ + s ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  have hne' : (TauCeti.cyclicCodeOfGenPoly n g).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne (Submodule.ext fun v ↦
      by simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp hbot v)
  refine (Set.le_hammingMinDist_iff_hammingNorm hne').mpr fun v hv hv0 ↦ ?_
  obtain ⟨q, hq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hv
  refine hartmann_tzeng_le_hammingNorm (a := a) hα hδ hb hv0 fun k hk j hj ↦ ?_
  rw [hq, map_mul, hroots k hk j hj, zero_mul]

/-- **Hartmann–Tzeng bound** for a proper divisor `g ∣ X ^ n - 1` (`g.natDegree < n`). -/
theorem hartmann_tzeng_le_hammingMinDist_of_dvd {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {a b δ s : ℕ} (hδ : 2 ≤ δ) (hb : Nat.gcd b n < δ) {g : F[X]}
    (hg : g ∣ X ^ n - 1) (hdeg : g.natDegree < n)
    (hroots : ∀ k ∈ Finset.range (δ - 1), ∀ j ∈ Finset.range (s + 1),
      aeval (α ^ (a + k + j * b)) g = 0) :
    δ + s ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  have hne : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥ := by
    intro hbot
    have hfr := TauCeti.finrank_cyclicCodeOfGenPoly hg
    rw [hbot, finrank_bot] at hfr
    omega
  exact hartmann_tzeng_le_hammingMinDist hα hδ hb hne hroots

end HartmannTzeng

/-! ### 4. CRT decomposition of cyclic codes into constacyclic codes -/

section CRTDecomposition

private lemma isCoprime_X_pow_sub_C_of_ne {F : Type*} [Field F] (n : ℕ) {a b : F} (hab : a ≠ b) :
    IsCoprime (X ^ n - C a) (X ^ n - C b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hsub : C (b - a)⁻¹ * (X ^ n - C a) + -C (b - a)⁻¹ * (X ^ n - C b) =
      C (b - a)⁻¹ * C (b - a) := by
    rw [C_sub]
    ring
  rw [hsub, ← C_mul, inv_mul_cancel₀ hba, C_1]

private lemma X_pow_mul_sub_one_eq_prod {F : Type*} [Field F] {m : ℕ} [NeZero m] (n : ℕ)
    {ζ : Fin m → Fˣ} (hζ_inj : Function.Injective ζ) (hζ_pow : ∀ i : Fin m, ζ i ^ m = 1) :
    (X ^ (m * n) - 1 : F[X]) = ∏ i : Fin m, (X ^ n - C (ζ i : F)) := by
  let P : F[X] := ∏ i : Fin m, (X - C (ζ i : F))
  have hcop : Pairwise (Function.onFun IsCoprime fun i : Fin m ↦ (X - C (ζ i : F))) :=
    fun i j hij ↦ by
      have hne : (ζ i : F) ≠ (ζ j : F) := fun h ↦ hij (hζ_inj (Units.ext h))
      simpa only [pow_one] using isCoprime_X_pow_sub_C_of_ne 1 hne
  have hdvd : P ∣ (X ^ m - 1 : F[X]) := by
    refine Fintype.prod_dvd_of_coprime hcop fun i ↦ dvd_iff_isRoot.mpr ?_
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, ← Units.val_pow_eq_pow_val, hζ_pow i,
      Units.val_one, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  have hP_deg : P.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hXm_monic : (X ^ m - 1 : F[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne m)
  have hXm_deg : (X ^ m - 1 : F[X]).natDegree = m := by
    rw [← C_1, natDegree_X_pow_sub_C (a := (1 : F))]
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hXm_monic.ne_zero)
  have hq_deg : q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [hXm_deg, natDegree_mul hP_monic.ne_zero hq0, hP_deg] at hdeg
    omega
  have hq_monic : q.Monic := by
    rw [Monic.def]
    calc
      q.leadingCoeff = P.leadingCoeff * q.leadingCoeff := by rw [hP_monic.leadingCoeff, one_mul]
      _ = (X ^ m - 1 : F[X]).leadingCoeff := by rw [← leadingCoeff_mul, ← hq]
      _ = 1 := hXm_monic.leadingCoeff
  have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hq_monic hq_deg
  have hXm_eq : (X ^ m - 1 : F[X]) = P := by simpa [hq1] using hq
  have hcomp := congrArg (fun p : F[X] ↦ p.comp (X ^ n)) hXm_eq
  rw [sub_comp, pow_comp, X_comp, one_comp, ← pow_mul, Nat.mul_comm n m] at hcomp
  rw [hcomp]
  dsimp only [P]
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sub_comp, X_comp, C_comp]

/-- **CRT decomposition of ambient cyclic polynomial quotients**: given `m` pairwise distinct `m`-th
roots of unity `ζ : Fin m → Fˣ` over a field `F` (`m ≠ 0`), the cyclic ambient algebra
`F[X] ⧸ (X ^ (m * n) - 1)` is canonically isomorphic as a ring to the product of constacyclic
ambient algebras `∀ i : Fin m, F[X] ⧸ (X ^ n - C (ζ i : F))`. -/
noncomputable def cyclicCRTQuotEquiv {F : Type*} [Field F] {m : ℕ} [NeZero m] (n : ℕ)
    {ζ : Fin m → Fˣ} (hζ_inj : Function.Injective ζ) (hζ_pow : ∀ i : Fin m, ζ i ^ m = 1) :
    (F[X] ⧸ Ideal.span ({X ^ (m * n) - 1} : Set F[X])) ≃+*
      (∀ i : Fin m, F[X] ⧸ Ideal.span ({X ^ n - C (ζ i : F)} : Set F[X])) := by
  let I : Fin m → Ideal F[X] := fun i ↦ Ideal.span ({X ^ n - C (ζ i : F)} : Set F[X])
  have hcop_poly : Pairwise (Function.onFun IsCoprime fun i : Fin m ↦ (X ^ n - C (ζ i : F))) :=
    fun i j hij ↦ isCoprime_X_pow_sub_C_of_ne n (fun h ↦ hij (hζ_inj (Units.ext h)))
  have hcop_ideal : Pairwise (Function.onFun IsCoprime I) := fun i j hij ↦
    (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop_poly hij)
  have hspan_eq : Ideal.span ({X ^ (m * n) - 1} : Set F[X]) = ⨅ i : Fin m, I i := by
    ext p
    simp only [I, Ideal.mem_span_singleton, Ideal.mem_iInf,
      X_pow_mul_sub_one_eq_prod n hζ_inj hζ_pow]
    exact ⟨fun hdvd i ↦ dvd_trans
        (Finset.dvd_prod_of_mem (fun j : Fin m ↦ X ^ n - C (ζ j : F)) (Finset.mem_univ i)) hdvd,
      Fintype.prod_dvd_of_coprime hcop_poly⟩
  exact (Ideal.quotEquivOfEq hspan_eq).trans (Ideal.quotientInfRingEquivPiQuotient I hcop_ideal)

/-- On residue classes `Ideal.Quotient.mk _ p`, `cyclicCRTQuotEquiv` acts componentwise as canonical
reduction modulo `X ^ n - C (ζ i : F)`. -/
@[simp]
theorem cyclicCRTQuotEquiv_mk {F : Type*} [Field F] {m : ℕ} [NeZero m] (n : ℕ)
    {ζ : Fin m → Fˣ} (hζ_inj : Function.Injective ζ) (hζ_pow : ∀ i : Fin m, ζ i ^ m = 1)
    (p : F[X]) (i : Fin m) :
    cyclicCRTQuotEquiv n hζ_inj hζ_pow (Ideal.Quotient.mk _ p) i = Ideal.Quotient.mk _ p := by
  rw [cyclicCRTQuotEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact Ideal.quotientInfRingEquivPiQuotient_mk_apply _ p i

/-- The `R`-linear `(u + v | u - v)` Plotkin-difference map
`((Fin n → R) × (Fin n → R)) →ₗ[R] (Fin (2 * n) → R)` over a ring `R`. -/
def plotkinDiffMap (R : Type*) [Ring R] (n : ℕ) :
    ((Fin n → R) × (Fin n → R)) →ₗ[R] (Fin (2 * n) → R) where
  toFun p k :=
    if hk : (k : ℕ) < n then p.1 ⟨(k : ℕ), hk⟩ + p.2 ⟨(k : ℕ), hk⟩
    else p.1 ⟨(k : ℕ) - n, by omega⟩ - p.2 ⟨(k : ℕ) - n, by omega⟩
  map_add' p q := funext fun k ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs
    · exact add_add_add_comm _ _ _ _
    · exact add_sub_add_comm _ _ _ _
  map_smul' a p := funext fun k ↦ by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · exact (mul_add a _ _).symm
    · exact (mul_sub a _ _).symm

/-- Defining equation for `plotkinDiffMap`. -/
theorem plotkinDiffMap_def (R : Type*) [Ring R] (n : ℕ) (p : (Fin n → R) × (Fin n → R))
    (k : Fin (2 * n)) :
    plotkinDiffMap R n p k =
      if hk : (k : ℕ) < n then p.1 ⟨(k : ℕ), hk⟩ + p.2 ⟨(k : ℕ), hk⟩
      else p.1 ⟨(k : ℕ) - n, by omega⟩ - p.2 ⟨(k : ℕ) - n, by omega⟩ := (rfl)

/-- Left-half coordinate evaluation of `plotkinDiffMap R n (u, v)`. -/
@[simp, grind =]
theorem plotkinDiffMap_apply_left {R : Type*} [Ring R] {n : ℕ} (u v : Fin n → R) (i : Fin n) :
    plotkinDiffMap R n (u, v) ⟨(i : ℕ), by omega⟩ = u i + v i := by
  simp [plotkinDiffMap_def, i.isLt]

/-- Right-half coordinate evaluation of `plotkinDiffMap R n (u, v)`. -/
@[simp, grind =]
theorem plotkinDiffMap_apply_right {R : Type*} [Ring R] {n : ℕ} (u v : Fin n → R) (i : Fin n) :
    plotkinDiffMap R n (u, v) ⟨n + (i : ℕ), by omega⟩ = u i - v i := by
  have hnot : ¬ n + (i : ℕ) < n := by omega
  simp [plotkinDiffMap_def, hnot]

/-- The `(u + v | u - v)` **Plotkin-difference join** of two length-`n` linear codes `C₁, C₂` over a
ring `R`, producing a length-`2 * n` linear code. -/
def plotkinDiffJoin {R : Type*} [Ring R] {n : ℕ} (C₁ C₂ : TauCeti.LinearCode R (Fin n)) :
    TauCeti.LinearCode R (Fin (2 * n)) :=
  (C₁.prod C₂).map (plotkinDiffMap R n)

/-- Defining equation for `plotkinDiffJoin`. -/
theorem plotkinDiffJoin_def {R : Type*} [Ring R] {n : ℕ} (C₁ C₂ : TauCeti.LinearCode R (Fin n)) :
    plotkinDiffJoin C₁ C₂ = (C₁.prod C₂).map (plotkinDiffMap R n) := (rfl)

/-- Coordinate characterization of membership in `plotkinDiffJoin C₁ C₂`. -/
theorem mem_plotkinDiffJoin {R : Type*} [Ring R] {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode R (Fin n)} {w : Fin (2 * n) → R} :
    w ∈ plotkinDiffJoin C₁ C₂ ↔
      ∃ u ∈ C₁, ∃ v ∈ C₂,
        (∀ i : Fin n, w ⟨(i : ℕ), by omega⟩ = u i + v i) ∧
        (∀ i : Fin n, w ⟨n + (i : ℕ), by omega⟩ = u i - v i) := by
  rw [plotkinDiffJoin_def, Submodule.mem_map]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨u, hu, v, hv, fun i ↦ plotkinDiffMap_apply_left u v i,
      fun i ↦ plotkinDiffMap_apply_right u v i⟩
  · rintro ⟨u, hu, v, hv, hleft, hright⟩
    refine ⟨(u, v), ⟨hu, hv⟩, funext fun k ↦ ?_⟩
    by_cases hk : (k : ℕ) < n
    · exact (plotkinDiffMap_apply_left u v ⟨(k : ℕ), hk⟩).trans (hleft ⟨(k : ℕ), hk⟩).symm
    · let i : Fin n := ⟨(k : ℕ) - n, by omega⟩
      have hk_eq : k = ⟨n + (i : ℕ), by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hk_eq, plotkinDiffMap_apply_right, hright i]

private lemma plotkinDiffMap_injective {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (n : ℕ) :
    Function.Injective (plotkinDiffMap F n) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  have hleft : ∀ i : Fin n, u₁ i + v₁ i = u₂ i + v₂ i := fun i ↦ by
    simpa only [plotkinDiffMap_apply_left] using congrFun heq ⟨(i : ℕ), by omega⟩
  have hright : ∀ i : Fin n, u₁ i - v₁ i = u₂ i - v₂ i := fun i ↦ by
    simpa only [plotkinDiffMap_apply_right] using congrFun heq ⟨n + (i : ℕ), by omega⟩
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · have hsum : (2 : F) * u₁ i = (2 : F) * u₂ i := by
      have h1 := hleft i; have h2' := hright i
      linear_combination h1 + h2'
    exact mul_left_cancel₀ h2 hsum
  · have hdiff : (2 : F) * v₁ i = (2 : F) * v₂ i := by
      have h1 := hleft i; have h2' := hright i
      linear_combination h1 - h2'
    exact mul_left_cancel₀ h2 hdiff

/-- Over a field `F` of characteristic different from `2`, the dimension of `plotkinDiffJoin C₁ C₂`
equals `finrank F C₁ + finrank F C₂`. -/
theorem finrank_plotkinDiffJoin {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    (C₁ C₂ : TauCeti.LinearCode F (Fin n)) :
    Module.finrank F (plotkinDiffJoin C₁ C₂) = Module.finrank F C₁ + Module.finrank F C₂ := by
  let eProd : ↥(C₁.prod C₂) ≃ₗ[F] (↥C₁ × ↥C₂) :=
    { toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun y ↦ ⟨(y.1.val, y.2.val), ⟨y.1.property, y.2.property⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [plotkinDiffJoin_def,
    (Submodule.equivMapOfInjective (plotkinDiffMap F n) (plotkinDiffMap_injective h2 n)
      (C₁.prod C₂)).symm.finrank_eq,
    eProd.finrank_eq, Module.finrank_prod]

private lemma dotProduct_plotkinDiffMap {R : Type*} [CommRing R] {n : ℕ}
    (u₁ v₁ u₂ v₂ : Fin n → R) :
    plotkinDiffMap R n (u₁, v₁) ⬝ᵥ plotkinDiffMap R n (u₂, v₂) =
      2 * (u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂) := by
  let hequiv : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    (finSumFinEquiv (m := n) (n := n)).trans (finCongr (by omega))
  rw [dotProduct, ← Equiv.sum_comp hequiv, Fintype.sum_sum_type]
  have hleft : ∀ i : Fin n, hequiv (Sum.inl i) = ⟨(i : ℕ), by omega⟩ := fun i ↦ by
    ext; simp [hequiv]
  have hright : ∀ i : Fin n, hequiv (Sum.inr i) = ⟨n + (i : ℕ), by omega⟩ := fun i ↦ by
    ext; simp [hequiv]; omega
  simp_rw [hleft, hright, plotkinDiffMap_apply_left, plotkinDiffMap_apply_right]
  rw [← Finset.sum_add_distrib, dotProduct, dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Over a field `F` with `(2 : F) ≠ 0`, `Submodule.euclideanDual` commutes with `plotkinDiffJoin`.
-/
theorem euclideanDual_plotkinDiffJoin {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    (C₁ C₂ : TauCeti.LinearCode F (Fin n)) :
    Submodule.euclideanDual (plotkinDiffJoin C₁ C₂) =
      plotkinDiffJoin (Submodule.euclideanDual C₁) (Submodule.euclideanDual C₂) := by
  have hle : plotkinDiffJoin (Submodule.euclideanDual C₁) (Submodule.euclideanDual C₂) ≤
      Submodule.euclideanDual (plotkinDiffJoin C₁ C₂) := by
    rw [plotkinDiffJoin_def, Submodule.map_le_iff_le_comap]
    rintro ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩
    rw [Submodule.mem_comap, Submodule.mem_euclideanDual]
    intro x hx
    rw [plotkinDiffJoin_def, Submodule.mem_map] at hx
    obtain ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩ := hx
    rw [dotProduct_plotkinDiffMap, Submodule.mem_euclideanDual.mp hu₂ u₁ hu₁,
      Submodule.mem_euclideanDual.mp hv₂ v₁ hv₁, add_zero, mul_zero]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hd := Submodule.finrank_add_finrank_euclideanDual (plotkinDiffJoin C₁ C₂)
  have hd₁ := Submodule.finrank_add_finrank_euclideanDual C₁
  have hd₂ := Submodule.finrank_add_finrank_euclideanDual C₂
  rw [finrank_plotkinDiffJoin h2, Fintype.card_fin] at hd
  rw [Fintype.card_fin] at hd₁ hd₂
  rw [finrank_plotkinDiffJoin h2]
  omega

private lemma codewordToPoly_two_mul_split {R : Type*} [Semiring R] {n : ℕ}
    (w : Fin (2 * n) → R) :
    TauCeti.codewordToPoly w =
      TauCeti.codewordToPoly (fun i : Fin n ↦ w ⟨(i : ℕ), by omega⟩) +
        X ^ n * TauCeti.codewordToPoly (fun i : Fin n ↦ w ⟨n + (i : ℕ), by omega⟩) := by
  ext m
  rw [coeff_add, coeff_X_pow_mul']
  by_cases hm₁ : m < n
  · have hm₂ : m < 2 * n := by omega
    have hnot : ¬ n ≤ m := by omega
    simp only [hnot, ↓reduceIte, add_zero]
    rw [show m = (⟨m, hm₂⟩ : Fin (2 * n)).val from rfl, TauCeti.coeff_codewordToPoly,
      show (⟨m, hm₂⟩ : Fin (2 * n)).val = (⟨m, hm₁⟩ : Fin n).val from rfl,
      TauCeti.coeff_codewordToPoly]
  · by_cases hm₂ : m < 2 * n
    · have hle : n ≤ m := by omega
      have hsub_lt : m - n < n := by omega
      simp only [hle, ↓reduceIte]
      rw [TauCeti.coeff_codewordToPoly_of_ge _ hle, zero_add,
        show m = (⟨m, hm₂⟩ : Fin (2 * n)).val from rfl, TauCeti.coeff_codewordToPoly,
        show (⟨m, hm₂⟩ : Fin (2 * n)).val - n = (⟨m - n, hsub_lt⟩ : Fin n).val from rfl,
        TauCeti.coeff_codewordToPoly]
      congr 1
      ext
      dsimp
      omega
    · have hle₁ : n ≤ m := by omega
      have hle₂ : 2 * n ≤ m := by omega
      have hle₃ : n ≤ m - n := by omega
      simp only [hle₁, ↓reduceIte]
      rw [TauCeti.coeff_codewordToPoly_of_ge _ hle₂,
        TauCeti.coeff_codewordToPoly_of_ge _ hle₁,
        TauCeti.coeff_codewordToPoly_of_ge _ hle₃, add_zero]

/-- **CRT / Plotkin-difference decomposition of length-`2 * n` cyclic codes**: over a field `F`
with `(2 : F) ≠ 0`, if `g₁ ∣ X ^ n - 1` and `g₂ ∣ X ^ n + 1`, then the cyclic code
`cyclicCodeOfGenPoly (2 * n) (g₁ * g₂)` equals
`plotkinDiffJoin (cyclicCodeOfGenPoly n g₁) (cyclicCodeOfGenPoly n g₂)`. -/
theorem cyclicCodeOfGenPoly_two_mul_eq_plotkinDiffJoin {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {n : ℕ} {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n + 1) :
    TauCeti.cyclicCodeOfGenPoly (2 * n) (g₁ * g₂) =
      plotkinDiffJoin (TauCeti.cyclicCodeOfGenPoly n g₁) (TauCeti.cyclicCodeOfGenPoly n g₂) := by
  have hcop_Xn : IsCoprime (X ^ n - 1 : F[X]) (X ^ n + 1 : F[X]) := by
    have hne : (1 : F) ≠ -1 := fun h ↦ h2 (by linear_combination h)
    simpa only [C_1, map_neg, sub_neg_eq_add] using isCoprime_X_pow_sub_C_of_ne n hne
  have hcop : IsCoprime g₁ g₂ :=
    (hcop_Xn.of_isCoprime_of_dvd_left hg₁).of_isCoprime_of_dvd_right hg₂
  ext w
  rw [TauCeti.mem_cyclicCodeOfGenPoly, mem_plotkinDiffJoin]
  constructor
  · intro hw
    have hw₁ : g₁ ∣ TauCeti.codewordToPoly w := dvd_of_mul_right_dvd hw
    have hw₂ : g₂ ∣ TauCeti.codewordToPoly w := dvd_of_mul_left_dvd hw
    let w₀ : Fin n → F := fun i ↦ w ⟨(i : ℕ), by omega⟩
    let w₁ : Fin n → F := fun i ↦ w ⟨n + (i : ℕ), by omega⟩
    let u : Fin n → F := (2 : F)⁻¹ • (w₀ + w₁)
    let v : Fin n → F := (2 : F)⁻¹ • (w₀ - w₁)
    have huv_add : u + v = w₀ := funext fun i ↦ by
      simp only [u, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (2 : F)⁻¹ * (w₀ i + w₁ i) + (2 : F)⁻¹ * (w₀ i - w₁ i)
            = ((2 : F)⁻¹ * 2) * w₀ i := by ring
        _ = w₀ i := by rw [inv_mul_cancel₀ h2, one_mul]
    have huv_sub : u - v = w₁ := funext fun i ↦ by
      simp only [u, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (2 : F)⁻¹ * (w₀ i + w₁ i) - (2 : F)⁻¹ * (w₀ i - w₁ i)
            = ((2 : F)⁻¹ * 2) * w₁ i := by ring
        _ = w₁ i := by rw [inv_mul_cancel₀ h2, one_mul]
    have hw_poly : TauCeti.codewordToPoly w =
        (TauCeti.codewordToPoly u + TauCeti.codewordToPoly v) +
          X ^ n * (TauCeti.codewordToPoly u - TauCeti.codewordToPoly v) := by
      rw [codewordToPoly_two_mul_split w]
      change TauCeti.codewordToPoly w₀ + X ^ n * TauCeti.codewordToPoly w₁ = _
      rw [← huv_add, ← huv_sub, map_add, map_sub]
    have hu_mem : u ∈ TauCeti.cyclicCodeOfGenPoly n g₁ := by
      rw [TauCeti.mem_cyclicCodeOfGenPoly]
      have hid : C (2 : F) * TauCeti.codewordToPoly u =
          TauCeti.codewordToPoly w -
            (X ^ n - 1) * (TauCeti.codewordToPoly u - TauCeti.codewordToPoly v) := by
        rw [hw_poly, map_ofNat]; ring
      have hdvd2 : g₁ ∣ C (2 : F) * TauCeti.codewordToPoly u := by
        rw [hid]; exact dvd_sub hw₁ (dvd_mul_of_dvd_left hg₁ _)
      have hunit : TauCeti.codewordToPoly u =
          C (2 : F)⁻¹ * (C (2 : F) * TauCeti.codewordToPoly u) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h2, C_1, one_mul]
      rw [hunit]
      exact dvd_mul_of_dvd_right hdvd2 _
    have hv_mem : v ∈ TauCeti.cyclicCodeOfGenPoly n g₂ := by
      rw [TauCeti.mem_cyclicCodeOfGenPoly]
      have hid : C (2 : F) * TauCeti.codewordToPoly v =
          TauCeti.codewordToPoly w -
            (X ^ n + 1) * (TauCeti.codewordToPoly u - TauCeti.codewordToPoly v) := by
        rw [hw_poly, map_ofNat]; ring
      have hdvd2 : g₂ ∣ C (2 : F) * TauCeti.codewordToPoly v := by
        rw [hid]; exact dvd_sub hw₂ (dvd_mul_of_dvd_left hg₂ _)
      have hunit : TauCeti.codewordToPoly v =
          C (2 : F)⁻¹ * (C (2 : F) * TauCeti.codewordToPoly v) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h2, C_1, one_mul]
      rw [hunit]
      exact dvd_mul_of_dvd_right hdvd2 _
    exact ⟨u, hu_mem, v, hv_mem, fun i ↦ (congrFun huv_add i).symm,
      fun i ↦ (congrFun huv_sub i).symm⟩
  · rintro ⟨u, hu, v, hv, hleft, hright⟩
    rw [TauCeti.mem_cyclicCodeOfGenPoly] at hu hv
    have hw_poly : TauCeti.codewordToPoly w =
        (TauCeti.codewordToPoly u + TauCeti.codewordToPoly v) +
          X ^ n * (TauCeti.codewordToPoly u - TauCeti.codewordToPoly v) := by
      rw [codewordToPoly_two_mul_split w,
        show (fun i : Fin n ↦ w ⟨(i : ℕ), by omega⟩) = u + v from funext hleft,
        show (fun i : Fin n ↦ w ⟨n + (i : ℕ), by omega⟩) = u - v from funext hright,
        map_add, map_sub]
    have hdvd₁ : g₁ ∣ TauCeti.codewordToPoly w := by
      have hid : TauCeti.codewordToPoly w =
          C (2 : F) * TauCeti.codewordToPoly u +
            (X ^ n - 1) * (TauCeti.codewordToPoly u - TauCeti.codewordToPoly v) := by
        rw [hw_poly, map_ofNat]; ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_left hg₁ _)
    have hdvd₂ : g₂ ∣ TauCeti.codewordToPoly w := by
      have hid : TauCeti.codewordToPoly w =
          C (2 : F) * TauCeti.codewordToPoly v +
            (X ^ n + 1) * (TauCeti.codewordToPoly u - TauCeti.codewordToPoly v) := by
        rw [hw_poly, map_ofNat]; ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_left hg₂ _)
    exact hcop.mul_dvd hdvd₁ hdvd₂

end CRTDecomposition

/-! ### 5. Concrete sharpness witnesses -/

section Witnesses

local instance instFactPrimeFiveBounds : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeElevenBounds : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete Euclidean-duality witness over `ZMod 5`: the Euclidean dual of the length-`2`
negacyclic (`4`-constacyclic) code generated by `X - C 2` equals the code generated by
`(X + C 2).reverse`. -/
theorem euclideanDual_genPoly_X_sub_two_zmod_five :
    Submodule.euclideanDual (TauCeti.cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5))) =
      TauCeti.cyclicCodeOfGenPoly 2 (X + C (2 : ZMod 5)).reverse := by
  refine euclideanDual_constacyclicCodeOfGenPoly_of_mul_eq (c := TauCeti.fourUnitZModFive) ?_
  rw [TauCeti.coe_fourUnitZModFive]
  calc
    (X + C (2 : ZMod 5)) * (X - C (2 : ZMod 5))
        = X ^ 2 - C ((2 : ZMod 5) * 2) := by rw [C_mul]; ring
    _ = X ^ 2 - C (4 : ZMod 5) := by congr 2

/-- Concrete constacyclic BCH sharpness witness over `ZMod 5`: `2 : ZMod 5` is a primitive `4`-th
root of unity (`r = 2, n = 2`), and the negacyclic code `cyclicCodeOfGenPoly 2 (X - C 2)` attains
exact minimum Hamming distance `2`. -/
theorem hammingMinDist_genPoly_X_sub_two_zmod_five :
    (TauCeti.cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5)) :
      Set (Fin 2 → ZMod 5)).hammingMinDist = 2 := by
  have hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨(by decide : (2 : ZMod 5) ^ (2 * 2) = 1), fun l hl ↦ ?_⟩
    by_contra hndvd
    have hlt : l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
    have hpow : (2 : ZMod 5) ^ (l % 4) = 1 := by
      have hdiv := Nat.div_add_mod l 4
      have h1 : (2 : ZMod 5) ^ l = ((2 : ZMod 5) ^ 4) ^ (l / 4) * (2 : ZMod 5) ^ (l % 4) := by
        conv_lhs => rw [← hdiv, pow_add, pow_mul]
      have h4 : (2 : ZMod 5) ^ 4 = 1 := by decide
      simpa [h4] using h1.symm.trans hl
    rcases hlt with h | h | h
    · rw [h] at hpow; exact (by decide : (2 : ZMod 5) ^ 1 ≠ 1) hpow
    · rw [h] at hpow; exact (by decide : (2 : ZMod 5) ^ 2 ≠ 1) hpow
    · rw [h] at hpow; exact (by decide : (2 : ZMod 5) ^ 3 ≠ 1) hpow
  have hdvd : (X - C (2 : ZMod 5)) ∣ X ^ 2 - C (4 : ZMod 5) :=
    TauCeti.X_sub_two_dvd_X_sq_sub_four_zmod_five
  have hdeg : (X - C (2 : ZMod 5)).natDegree < 2 := by rw [natDegree_X_sub_C]; omega
  have hge : 2 ≤ (TauCeti.cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5)) :
      Set (Fin 2 → ZMod 5)).hammingMinDist := by
    refine constacyclic_bch_le_hammingMinDist_of_dvd (r := 2) (a := 1) hprim le_rfl hdvd hdeg ?_
    intro i hi
    rw [Finset.range_one, Finset.mem_singleton] at hi
    subst hi
    simp
  have hmem : (![3, 1] : Fin 2 → ZMod 5) ∈
      TauCeti.cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5)) := by
    rw [TauCeti.mem_cyclicCodeOfGenPoly]
    refine ⟨1, ?_⟩
    have h3 : (3 : ZMod 5) = -2 := by decide
    have hp : X - C (2 : ZMod 5) = C 3 + X := by rw [h3, map_neg]; ring
    have hdeg' : (C (3 : ZMod 5) + X).natDegree < 2 := by
      rw [← hp, natDegree_X_sub_C]; omega
    have hv_eq : (![3, 1] : Fin 2 → ZMod 5) = TauCeti.polyToCodeword 2 (C 3 + X) := by
      ext ⟨i, hi⟩
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl <;> simp
    rw [mul_one, hp, hv_eq, TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hdeg']
  have hv0 : (![3, 1] : Fin 2 → ZMod 5) ≠ 0 := fun h ↦
    (by decide : (3 : ZMod 5) ≠ 0) (congrFun h 0)
  have hle : (TauCeti.cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5)) :
      Set (Fin 2 → ZMod 5)).hammingMinDist ≤ 2 := by
    calc
      _ ≤ hammingNorm (![3, 1] : Fin 2 → ZMod 5) :=
        Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hmem hv0
      _ = 2 := by decide
  exact le_antisymm hle hge

/-- Concrete Hartmann–Tzeng sharpness witness over `ZMod 11` (`n = 5`, primitive root `α = 4`,
defining zeros `α ^ 1 = 4` and `α ^ 3 = 9` with non-consecutive exponents `{1, 3}`): whereas
consecutive-root BCH only yields `≥ 2`, the Hartmann–Tzeng bound (`δ = 2, s = 1, a = 1, b = 2`)
gives `≥ 3`, which is attained with equality by codeword `![3, 9, 1, 0, 0]`. -/
theorem hammingMinDist_hartmann_tzeng_zmod_eleven :
    (TauCeti.cyclicCodeOfGenPoly 5 ((X - C (4 : ZMod 11)) * (X - C (9 : ZMod 11))) :
      Set (Fin 5 → ZMod 11)).hammingMinDist = 3 := by
  have hprim : IsPrimitiveRoot (4 : ZMod 11) 5 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨(by decide : (4 : ZMod 11) ^ 5 = 1), fun l hl ↦ ?_⟩
    by_contra hndvd
    have hrem : l % 5 = 1 ∨ l % 5 = 2 ∨ l % 5 = 3 ∨ l % 5 = 4 := by omega
    have hpow : (4 : ZMod 11) ^ (l % 5) = 1 := by
      have hdiv := Nat.div_add_mod l 5
      have h1 : (4 : ZMod 11) ^ l = ((4 : ZMod 11) ^ 5) ^ (l / 5) * (4 : ZMod 11) ^ (l % 5) := by
        conv_lhs => rw [← hdiv, pow_add, pow_mul]
      have h5 : (4 : ZMod 11) ^ 5 = 1 := by decide
      simpa [h5] using h1.symm.trans hl
    rcases hrem with h | h | h | h
    · rw [h] at hpow; exact (by decide : (4 : ZMod 11) ^ 1 ≠ 1) hpow
    · rw [h] at hpow; exact (by decide : (4 : ZMod 11) ^ 2 ≠ 1) hpow
    · rw [h] at hpow; exact (by decide : (4 : ZMod 11) ^ 3 ≠ 1) hpow
    · rw [h] at hpow; exact (by decide : (4 : ZMod 11) ^ 4 ≠ 1) hpow
  have hmem : (![3, 9, 1, 0, 0] : Fin 5 → ZMod 11) ∈
      TauCeti.cyclicCodeOfGenPoly 5 ((X - C (4 : ZMod 11)) * (X - C (9 : ZMod 11))) := by
    rw [TauCeti.mem_cyclicCodeOfGenPoly]
    refine ⟨1, ?_⟩
    have h1 : (4 : ZMod 11) * 9 = 3 := by decide
    have h2 : -((4 : ZMod 11) + 9) = 9 := by decide
    have hp : (X - C (4 : ZMod 11)) * (X - C (9 : ZMod 11)) = C 3 + C 9 * X + X ^ 2 := by
      calc
        (X - C (4 : ZMod 11)) * (X - C (9 : ZMod 11))
            = C ((4 : ZMod 11) * 9) + C (-((4 : ZMod 11) + 9)) * X + X ^ 2 := by
              rw [C_mul, map_neg, C_add]; ring
        _ = C 3 + C 9 * X + X ^ 2 := by rw [h1, h2]
    have hdeg' : (C (3 : ZMod 11) + C 9 * X + X ^ 2).natDegree < 5 := by
      rw [← hp]
      calc
        ((X - C (4 : ZMod 11)) * (X - C (9 : ZMod 11))).natDegree
            ≤ (X - C (4 : ZMod 11)).natDegree + (X - C (9 : ZMod 11)).natDegree :=
          natDegree_mul_le
        _ < 5 := by rw [natDegree_X_sub_C, natDegree_X_sub_C]; omega
    have hv_eq : (![3, 9, 1, 0, 0] : Fin 5 → ZMod 11) =
        TauCeti.polyToCodeword 5 (C 3 + C 9 * X + X ^ 2) := by
      ext ⟨i, hi⟩
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hi' with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [mul_one, hp, hv_eq, TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hdeg']
  have hv0 : (![3, 9, 1, 0, 0] : Fin 5 → ZMod 11) ≠ 0 := fun h ↦
    (by decide : (3 : ZMod 11) ≠ 0) (congrFun h 0)
  have hne : TauCeti.cyclicCodeOfGenPoly 5
      ((X - C (4 : ZMod 11)) * (X - C (9 : ZMod 11))) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv0 hmem
  have hge : 2 + 1 ≤ (TauCeti.cyclicCodeOfGenPoly 5
      ((X - C (4 : ZMod 11)) * (X - C (9 : ZMod 11))) :
      Set (Fin 5 → ZMod 11)).hammingMinDist := by
    refine hartmann_tzeng_le_hammingMinDist (a := 1) (b := 2) (δ := 2) (s := 1)
      hprim le_rfl (by decide) hne ?_
    intro k hk j hj
    rw [Finset.range_one, Finset.mem_singleton] at hk
    subst hk
    have hj' : j = 0 ∨ j = 1 := by rw [Finset.mem_range] at hj; omega
    rcases hj' with rfl | rfl
    · simp
    · have hpow : (4 : ZMod 11) ^ (1 + 0 + 1 * 2) = 9 := by decide
      simp [hpow]
  have hle : (TauCeti.cyclicCodeOfGenPoly 5
      ((X - C (4 : ZMod 11)) * (X - C (9 : ZMod 11))) :
      Set (Fin 5 → ZMod 11)).hammingMinDist ≤ 3 := by
    calc
      _ ≤ hammingNorm (![3, 9, 1, 0, 0] : Fin 5 → ZMod 11) :=
        Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hmem hv0
      _ = 3 := by decide
  omega

end Witnesses

end InformationTheory
