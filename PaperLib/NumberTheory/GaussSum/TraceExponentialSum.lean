module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.GaussSum

import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Finite-Field Trace Additive Characters and Polynomial Exponential Sums

This module develops the canonical trace additive character `FiniteField.traceAddChar` on fields of
characteristic `p`, bridges it to Frobenius-invariance of Gauss sums in
`TauCeti.NumberTheory.GaussSum.Basic`, establishes complete and punctured character orthogonality
relations and constructive coprime power permutations over finite fields, and formalizes univariate
polynomial exponential sums (`Polynomial.expSum` and `Polynomial.expSumNeZero`), linear
Hasse–Davenport–Weil evaluations, odd-polynomial real-valuedness, and monomial linear independence.

## Main declarations

- `FiniteField.algebraMap_trace_zmod_eq_sum_pow`,
  `FiniteField.eq_zero_of_forall_trace_mul_eq_zero`, `FiniteField.exists_trace_mul_ne_zero`,
  `FiniteField.trace_zmod_surjective`: Frobenius expansion, nondegeneracy, and surjectivity of
  `Algebra.trace (ZMod p) Fq`.
- `FiniteField.traceAddChar`, `FiniteField.traceAddChar_def`, `FiniteField.traceAddChar_apply`,
  `FiniteField.traceAddChar_eq_exp`, `FiniteField.star_traceAddChar`,
  `FiniteField.norm_traceAddChar`, `FiniteField.traceAddChar_eq_one_iff`,
  `FiniteField.traceAddChar_ne_one`, `FiniteField.isPrimitive_traceAddChar`: the canonical trace
  additive character $\psi_0 : \mathbb{F}_q \to \mathbb{C}$ and its basic properties.
- `FiniteField.traceAddChar_pow_char`, `FiniteField.gaussSum_pow_char_traceAddChar`: Frobenius
  invariance $\psi_0(x^p) = \psi_0(x)$ and Gauss-sum invariance
  $g(\chi^p, \psi_0) = g(\chi, \psi_0)$ via `TauCeti.apply_pow_char_of_trace` and
  `MulChar.gaussSum_pow_char_left`.
- `FiniteField.sum_traceAddChar_mul`, `FiniteField.sum_erase_zero_traceAddChar_mul`,
  `FiniteField.sum_units_traceAddChar_mul`: complete and punctured character orthogonality over
  `Fq`, `Finset.univ.erase 0`, and `Fqˣ`.
- `FiniteField.unitsPowEquiv`, `FiniteField.units_pow_bijective_of_coprime`,
  `FiniteField.powEquiv`, `FiniteField.pow_bijective_of_coprime`,
  `FiniteField.sum_erase_zero_traceAddChar_mul_pow`: constructive coprime power automorphisms and
  permutations on `Fqˣ` and `Fq`, and punctured coprime power character sums.
- `Polynomial.expSum`, `Polynomial.expSumNeZero`, `Polynomial.expSumNeZero_eq_sub`,
  `Polynomial.expSum_C`, `Polynomial.expSum_zero`, `Polynomial.expSumNeZero_C`,
  `Polynomial.expSumNeZero_zero`, `Polynomial.expSum_C_mul_X_add_C`,
  `Polynomial.expSum_of_natDegree_le_one`, `Polynomial.expSum_eq_zero_of_natDegree_eq_one`,
  `Polynomial.norm_expSum_le_sub_one_mul_sqrt_of_natDegree_eq_one`: polynomial exponential sums,
  linear evaluations, and the linear Hasse–Davenport–Weil bound.
- `Polynomial.star_expSum_of_eval_neg`, `Polynomial.expSum_im_eq_zero_of_eval_neg`,
  `Polynomial.coe_re_expSum_of_eval_neg`, `Polynomial.expSum_im_eq_zero_of_comp_neg_X_eq_neg`,
  `Polynomial.coe_re_expSum_of_comp_neg_X_eq_neg`, `Polynomial.norm_expSum_eq_abs_re_of_eval_neg`:
  conjugation invariance and real-valuedness of exponential sums of odd polynomials.
- `Polynomial.linearIndependent_X_pow_of_injective`, `Polynomial.linearIndependent_X_pow_fin`:
  linear independence of monomial families `i ↦ X ^ d i` and `Fin k ↦ X ^ i.val` over `[Ring R]`.

## References

* Mehdi Makhul, Arne Winterhof, *Normality of the Thue-Morse function for finite fields along
  polynomial values*, arXiv:2106.12218 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-!
### Finite-field trace additive character, Frobenius invariance, and coprime power permutations
-/

namespace FiniteField

attribute [local instance] ZMod.algebra

section TraceAndAddChar

/-- In a finite field `Fq` of prime characteristic `p`, the trace map to `ZMod p` satisfies the
explicit Frobenius sum formula
`algebraMap (ZMod p) Fq (Algebra.trace (ZMod p) Fq x) = ∑ k ∈ range finrank, x ^ (p ^ k)`. -/
theorem algebraMap_trace_zmod_eq_sum_pow (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Finite Fq] [CharP Fq p] (x : Fq) :
    algebraMap (ZMod p) Fq (Algebra.trace (ZMod p) Fq x) =
      ∑ k ∈ range (Module.finrank (ZMod p) Fq), x ^ (p ^ k) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) Fq x, Nat.card_zmod]

/-- The trace pairing `(a, x) ↦ Tr(a * x)` on a finite field `Fq` of prime characteristic `p` is
nondegenerate: if `Algebra.trace (ZMod p) Fq (a * x) = 0` for all `x : Fq`, then `a = 0`. -/
theorem eq_zero_of_forall_trace_mul_eq_zero (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Finite Fq] [CharP Fq p] {a : Fq}
    (h : ∀ x : Fq, Algebra.trace (ZMod p) Fq (a * x) = 0) :
    a = 0 := by
  have htr := (traceForm_nondegenerate (ZMod p) Fq).1 a
  simp_rw [Algebra.traceForm_apply] at htr
  exact htr h

/-- For any nonzero element `a : Fq` of a finite field of prime characteristic `p`, there exists
`x : Fq` such that `Algebra.trace (ZMod p) Fq (a * x) ≠ 0`. -/
theorem exists_trace_mul_ne_zero (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Finite Fq] [CharP Fq p] {a : Fq} (ha : a ≠ 0) :
    ∃ x : Fq, Algebra.trace (ZMod p) Fq (a * x) ≠ 0 := by
  by_contra! h
  exact ha (eq_zero_of_forall_trace_mul_eq_zero p h)

/-- The trace map `Algebra.trace (ZMod p) Fq : Fq →ₗ[ZMod p] ZMod p` on a finite field of prime
characteristic `p` is surjective. -/
theorem trace_zmod_surjective (p : ℕ) [Fact p.Prime] (Fq : Type*) [Field Fq] [Finite Fq]
    [CharP Fq p] :
    Function.Surjective (Algebra.trace (ZMod p) Fq) := by
  intro c
  obtain ⟨x, hx⟩ := exists_trace_mul_ne_zero p (one_ne_zero (α := Fq))
  rw [one_mul] at hx
  refine ⟨(c * (Algebra.trace (ZMod p) Fq x)⁻¹) • x, ?_⟩
  rw [LinearMap.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]

/-- The canonical additive character `ψ₀ : AddChar Fq ℂ` on a field `Fq` of characteristic `p`,
defined by composing `ZMod.stdAddChar` on `ZMod p` with `Algebra.trace (ZMod p) Fq`. -/
noncomputable def traceAddChar (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [CharP Fq p] :
    AddChar Fq ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) Fq).toAddMonoidHom

/-- Explicit unfolding of `FiniteField.traceAddChar`. -/
lemma traceAddChar_def (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [CharP Fq p] :
    traceAddChar p Fq =
      ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) Fq).toAddMonoidHom :=
  rfl

/-- Evaluation of `FiniteField.traceAddChar` as `ZMod.stdAddChar` applied to
`Algebra.trace (ZMod p) Fq x`. -/
@[simp, grind =]
lemma traceAddChar_apply (p : ℕ) [NeZero p] {Fq : Type*} [Field Fq] [CharP Fq p] (x : Fq) :
    traceAddChar p Fq x = ZMod.stdAddChar (Algebra.trace (ZMod p) Fq x) :=
  rfl

/-- Exponential representation of `FiniteField.traceAddChar`:
`traceAddChar p Fq x = exp (2 * π * I * (Algebra.trace (ZMod p) Fq x).val / p)`. -/
theorem traceAddChar_eq_exp (p : ℕ) [NeZero p] {Fq : Type*} [Field Fq] [CharP Fq p] (x : Fq) :
    traceAddChar p Fq x =
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) Fq x).val : ℂ) / p) := by
  simpa [traceAddChar_apply] using
    ZMod.stdAddChar_coe (N := p) ((Algebra.trace (ZMod p) Fq x).val : ℤ)

/-- Complex conjugation sends `traceAddChar p Fq x` to `traceAddChar p Fq (-x)`. -/
@[grind =]
theorem star_traceAddChar (p : ℕ) [NeZero p] {Fq : Type*} [Field Fq] [CharP Fq p] (x : Fq) :
    star (traceAddChar p Fq x) = traceAddChar p Fq (-x) := by
  rw [traceAddChar_apply, traceAddChar_apply, map_neg, RCLike.star_def, ZMod.stdAddChar_apply,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]

/-- Every value of `FiniteField.traceAddChar` has complex norm `1`. -/
@[grind =]
theorem norm_traceAddChar (p : ℕ) [NeZero p] {Fq : Type*} [Field Fq] [CharP Fq p] (x : Fq) :
    ‖traceAddChar p Fq x‖ = 1 := by
  rw [traceAddChar_apply, ZMod.stdAddChar_apply, Circle.norm_coe]

/-- `traceAddChar p Fq x = 1` if and only if `Algebra.trace (ZMod p) Fq x = 0`. -/
@[grind =]
theorem traceAddChar_eq_one_iff (p : ℕ) [NeZero p] {Fq : Type*} [Field Fq] [CharP Fq p]
    (x : Fq) :
    traceAddChar p Fq x = 1 ↔ Algebra.trace (ZMod p) Fq x = 0 := by
  rw [traceAddChar_apply, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
    ZMod.injective_stdAddChar.eq_iff]

/-- On a finite field `Fq` of prime characteristic `p`, `traceAddChar p Fq` is nontrivial
(`traceAddChar p Fq ≠ 1`). -/
theorem traceAddChar_ne_one (p : ℕ) [Fact p.Prime] (Fq : Type*) [Field Fq] [Finite Fq]
    [CharP Fq p] :
    traceAddChar p Fq ≠ 1 := by
  rw [AddChar.ne_one_iff]
  obtain ⟨x, hx⟩ := trace_zmod_surjective p Fq 1
  exact ⟨x, by rw [Ne, traceAddChar_eq_one_iff, hx]; exact one_ne_zero⟩

/-- On a finite field `Fq` of prime characteristic `p`, `traceAddChar p Fq` is primitive. -/
theorem isPrimitive_traceAddChar (p : ℕ) [Fact p.Prime] (Fq : Type*) [Field Fq] [Finite Fq]
    [CharP Fq p] :
    (traceAddChar p Fq).IsPrimitive :=
  AddChar.IsPrimitive.of_ne_one (traceAddChar_ne_one p Fq)

/-- Frobenius invariance of `traceAddChar`: on any field `Fq` of prime characteristic `p`,
`traceAddChar p Fq (x ^ p) = traceAddChar p Fq x` for all `x : Fq`. -/
@[grind =]
theorem traceAddChar_pow_char (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [CharP Fq p]
    (x : Fq) :
    traceAddChar p Fq (x ^ p) = traceAddChar p Fq x :=
  TauCeti.apply_pow_char_of_trace (g := ⇑(ZMod.stdAddChar (N := p)))
    (traceAddChar_apply p) x

/-- Frobenius invariance of Gauss sums against `traceAddChar`: for any multiplicative character
`χ : MulChar Fq ℂ` on a finite field `Fq` of characteristic `p`,
`gaussSum (χ ^ p) (traceAddChar p Fq) = gaussSum χ (traceAddChar p Fq)`. -/
theorem gaussSum_pow_char_traceAddChar (p : ℕ) [NeZero p] {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] (χ : MulChar Fq ℂ) :
    gaussSum (χ ^ p) (traceAddChar p Fq) = gaussSum χ (traceAddChar p Fq) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  exact χ.gaussSum_pow_char_left (traceAddChar_pow_char p)

end TraceAndAddChar

section OrthogonalityAndPowerPermutations

/-- Complete character orthogonality for `traceAddChar` over a finite field `Fq` of prime
characteristic `p`:
`∑ x : Fq, traceAddChar p Fq (b * x) = if b = 0 then #Fq else 0` (using decidable equality). -/
theorem sum_traceAddChar_mul (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (b : Fq) :
    ∑ x : Fq, traceAddChar p Fq (b * x) = if b = 0 then (Fintype.card Fq : ℂ) else 0 := by
  simp_rw [mul_comm b]
  simpa using AddChar.sum_mulShift b (isPrimitive_traceAddChar p Fq)

/-- Punctured character orthogonality for `traceAddChar` over `Finset.univ.erase 0`:
`∑ a ∈ univ.erase 0, traceAddChar p Fq (b * a) = if b = 0 then #Fq - 1 else -1`. -/
theorem sum_erase_zero_traceAddChar_mul (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [CharP Fq p] (b : Fq) :
    ∑ a ∈ univ.erase (0 : Fq), traceAddChar p Fq (b * a) =
      if b = 0 then (Fintype.card Fq : ℂ) - 1 else -1 := by
  have hfull := sum_traceAddChar_mul p b
  have hadd := Finset.add_sum_erase (univ : Finset Fq) (fun a ↦ traceAddChar p Fq (b * a))
    (mem_univ (0 : Fq))
  rw [mul_zero, AddChar.map_zero_eq_one] at hadd
  rw [← hadd] at hfull
  split_ifs at hfull ⊢ <;> linear_combination hfull

private lemma sum_univ_erase_zero_eq_sum_units {Fq M : Type*} [GroupWithZero Fq] [Fintype Fq]
    [DecidableEq Fq] [Fintype Fqˣ] [AddCommMonoid M] (f : Fq → M) :
    ∑ a ∈ univ.erase (0 : Fq), f a = ∑ u : Fqˣ, f u :=
  Finset.sum_bij (fun a ha ↦ Units.mk0 a (mem_erase.mp ha).1)
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
    (fun u _ ↦ ⟨(u : Fq), mem_erase.mpr ⟨Units.ne_zero u, mem_univ _⟩, Units.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Punctured character orthogonality for `traceAddChar` over the unit group `Fqˣ`:
`∑ u : Fqˣ, traceAddChar p Fq (b * u) = if b = 0 then #Fq - 1 else -1`. -/
theorem sum_units_traceAddChar_mul (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (b : Fq) :
    ∑ u : Fqˣ, traceAddChar p Fq (b * (u : Fq)) =
      if b = 0 then (Fintype.card Fq : ℂ) - 1 else -1 := by
  classical
  rw [← sum_erase_zero_traceAddChar_mul p b, sum_univ_erase_zero_eq_sum_units]

/-- Bézout power identity `(u ^ m.gcdA (q - 1)) ^ m = u` in `Fqˣ` when `m.Coprime (q - 1)`. -/
lemma units_zpow_gcdA_pow {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ}
    (hm : m.Coprime (Fintype.card Fq - 1)) (u : Fqˣ) :
    (u ^ m.gcdA (Fintype.card Fq - 1)) ^ m = u := by
  have hbez := Nat.gcd_eq_gcd_ab m (Fintype.card Fq - 1)
  rw [hm.gcd_eq_one, Nat.cast_one] at hbez
  have hcard : u ^ (Fintype.card Fq - 1) = 1 := by
    classical
    rw [← Fintype.card_units]
    exact pow_card_eq_one
  have h1 : (u ^ m.gcdA (Fintype.card Fq - 1)) ^ m =
      u ^ ((m : ℤ) * m.gcdA (Fintype.card Fq - 1)) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have h2 : u ^ (((Fintype.card Fq - 1 : ℕ) : ℤ) * m.gcdB (Fintype.card Fq - 1)) = 1 := by
    rw [zpow_mul, zpow_natCast, hcard, one_zpow]
  rw [h1, ← mul_one (u ^ ((m : ℤ) * m.gcdA (Fintype.card Fq - 1))), ← h2, ← zpow_add, ← hbez,
    zpow_one]

/-- When `m.Coprime (Fintype.card Fq - 1)`, the `m`-th power map `u ↦ u ^ m` is a multiplicative
automorphism of `Fqˣ` with explicit Bézout inverse `u ↦ u ^ m.gcdA (Fintype.card Fq - 1)`. -/
def unitsPowEquiv {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ}
    (hm : m.Coprime (Fintype.card Fq - 1)) : Fqˣ ≃* Fqˣ where
  toFun u := u ^ m
  invFun u := u ^ m.gcdA (Fintype.card Fq - 1)
  left_inv u := by
    dsimp only
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact units_zpow_gcdA_pow hm u
  right_inv u := units_zpow_gcdA_pow hm u
  map_mul' _ _ := mul_pow _ _ m

/-- Forward evaluation of `unitsPowEquiv`: sends a unit `u` to `u ^ m`. -/
@[simp, grind =]
lemma unitsPowEquiv_apply {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ}
    (hm : m.Coprime (Fintype.card Fq - 1)) (u : Fqˣ) :
    unitsPowEquiv hm u = u ^ m :=
  rfl

/-- Inverse evaluation of `unitsPowEquiv`: sends a unit `u` to
`u ^ m.gcdA (Fintype.card Fq - 1)`. -/
@[simp, grind =]
lemma unitsPowEquiv_symm_apply {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ}
    (hm : m.Coprime (Fintype.card Fq - 1)) (u : Fqˣ) :
    (unitsPowEquiv hm).symm u = u ^ m.gcdA (Fintype.card Fq - 1) :=
  rfl

/-- When `m.Coprime (Fintype.card Fq - 1)`, the `m`-th power map `u ↦ u ^ m` on `Fqˣ` is
bijective. -/
theorem units_pow_bijective_of_coprime {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ}
    (hm : m.Coprime (Fintype.card Fq - 1)) :
    Function.Bijective (fun u : Fqˣ ↦ u ^ m) :=
  (unitsPowEquiv hm).bijective

/-- Polynomial inverse power identity on `Fq` when `m ≠ 0` and `m.Coprime (q - 1)`. -/
lemma pow_inv_coprime {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ} (hm0 : m ≠ 0)
    (hm : m.Coprime (Fintype.card Fq - 1)) (x : Fq) :
    (x ^ ((m : ZMod (Fintype.card Fq - 1))⁻¹.val + (Fintype.card Fq - 1))) ^ m = x := by
  have hn_pos : 1 ≤ Fintype.card Fq - 1 := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  set n := Fintype.card Fq - 1
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (by omega), zero_pow hm0]
  · let u : Fqˣ := Units.mk0 x hx
    have hcard : u ^ n = 1 := by
      classical
      rw [show n = Fintype.card Fqˣ by rw [Fintype.card_units]]
      exact pow_card_eq_one
    have : NeZero n := ⟨by omega⟩
    have hval := congrArg ZMod.val (ZMod.mul_inv_of_unit (m : ZMod n)
      ((ZMod.isUnit_iff_coprime m n).mpr hm))
    rw [ZMod.val_mul] at hval
    have hmod : (((m : ZMod n)⁻¹.val + n) * m) % n = 1 % n := by
      calc (((m : ZMod n)⁻¹.val + n) * m) % n
          = (m * (m : ZMod n)⁻¹.val) % n := by
              rw [add_mul, Nat.add_mul_mod_self_left, mul_comm]
        _ = ((m : ZMod n).val * (m : ZMod n)⁻¹.val) % n := by
              rw [ZMod.val_natCast, Nat.mod_mul_mod]
        _ = 1 % n := hval.trans (by simpa using ZMod.val_natCast (n := n) 1)
    have hpow_u : (u ^ ((m : ZMod n)⁻¹.val + n)) ^ m = u := by
      rw [← pow_mul, ← Nat.div_add_mod (((m : ZMod n)⁻¹.val + n) * m) n, hmod, pow_add, pow_mul,
        hcard, one_pow, one_mul]
      rcases eq_or_lt_of_le hn_pos with h1 | hgt
      · rw [← h1, Nat.mod_self, pow_zero, ← hcard, ← h1, pow_one]
      · rw [Nat.mod_eq_of_lt hgt, pow_one]
    simpa [u] using congrArg Units.val hpow_u

/-- When `m ≠ 0` and `m.Coprime (Fintype.card Fq - 1)`, the `m`-th power map `x ↦ x ^ m` is a
permutation of `Fq` with explicit polynomial inverse
`x ↦ x ^ ((m : ZMod (Fintype.card Fq - 1))⁻¹.val + (Fintype.card Fq - 1))`. -/
def powEquiv {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ} (hm0 : m ≠ 0)
    (hm : m.Coprime (Fintype.card Fq - 1)) : Fq ≃ Fq where
  toFun x := x ^ m
  invFun x := x ^ ((m : ZMod (Fintype.card Fq - 1))⁻¹.val + (Fintype.card Fq - 1))
  left_inv x := by
    dsimp only
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_inv_coprime hm0 hm x
  right_inv x := pow_inv_coprime hm0 hm x

/-- Forward evaluation of `powEquiv`: sends `x` to `x ^ m`. -/
@[simp, grind =]
lemma powEquiv_apply {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ} (hm0 : m ≠ 0)
    (hm : m.Coprime (Fintype.card Fq - 1)) (x : Fq) :
    powEquiv hm0 hm x = x ^ m :=
  rfl

/-- Inverse evaluation of `powEquiv`: sends `x` to
`x ^ ((m : ZMod (Fintype.card Fq - 1))⁻¹.val + (Fintype.card Fq - 1))`. -/
@[simp, grind =]
lemma powEquiv_symm_apply {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ} (hm0 : m ≠ 0)
    (hm : m.Coprime (Fintype.card Fq - 1)) (x : Fq) :
    (powEquiv hm0 hm).symm x =
      x ^ ((m : ZMod (Fintype.card Fq - 1))⁻¹.val + (Fintype.card Fq - 1)) :=
  rfl

/-- When `m ≠ 0` and `m.Coprime (Fintype.card Fq - 1)`, the `m`-th power map `x ↦ x ^ m` on `Fq`
is bijective. -/
theorem pow_bijective_of_coprime {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ} (hm0 : m ≠ 0)
    (hm : m.Coprime (Fintype.card Fq - 1)) :
    Function.Bijective (fun x : Fq ↦ x ^ m) :=
  (powEquiv hm0 hm).bijective

/-- When `m.Coprime (Fintype.card Fq - 1)`, for every `c : Fq`,
`∑ a ∈ univ.erase 0, traceAddChar p Fq (c * a ^ m) = if c = 0 then #Fq - 1 else -1`. -/
theorem sum_erase_zero_traceAddChar_mul_pow (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [CharP Fq p] {m : ℕ}
    (hm : m.Coprime (Fintype.card Fq - 1)) (c : Fq) :
    ∑ a ∈ univ.erase (0 : Fq), traceAddChar p Fq (c * a ^ m) =
      if c = 0 then (Fintype.card Fq : ℂ) - 1 else -1 := by
  classical
  rw [← sum_units_traceAddChar_mul p c, sum_univ_erase_zero_eq_sum_units]
  exact Fintype.sum_equiv (unitsPowEquiv hm).toEquiv _ _ fun _ ↦ by simp

end OrthogonalityAndPowerPermutations

end FiniteField

/-!
### Polynomial exponential sums, linear Weil bound, odd polynomials, and monomial independence
-/

namespace Polynomial

section ExpSum

/-- For a finite field `Fq` of characteristic `p` and `f : Fq[X]`, the polynomial exponential sum
`Polynomial.expSum p Fq f` is `∑ x : Fq, FiniteField.traceAddChar p Fq (f.eval x)`. -/
noncomputable def expSum (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq] [CharP Fq p]
    (f : Fq[X]) : ℂ :=
  ∑ x : Fq, FiniteField.traceAddChar p Fq (f.eval x)

/-- Explicit unfolding of `Polynomial.expSum`. -/
lemma expSum_def (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq] [CharP Fq p]
    (f : Fq[X]) :
    expSum p Fq f = ∑ x : Fq, FiniteField.traceAddChar p Fq (f.eval x) :=
  rfl

/-- For a finite field `Fq` of characteristic `p` and `f : Fq[X]`, the punctured polynomial
exponential sum `Polynomial.expSumNeZero p Fq f` is
`∑ a ∈ univ.erase 0, FiniteField.traceAddChar p Fq (f.eval a)`. -/
noncomputable def expSumNeZero (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (f : Fq[X]) : ℂ :=
  ∑ a ∈ univ.erase (0 : Fq), FiniteField.traceAddChar p Fq (f.eval a)

/-- Explicit unfolding of `Polynomial.expSumNeZero`. -/
lemma expSumNeZero_def (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (f : Fq[X]) :
    expSumNeZero p Fq f = ∑ a ∈ univ.erase (0 : Fq), FiniteField.traceAddChar p Fq (f.eval a) :=
  rfl

/-- The punctured polynomial exponential sum `expSumNeZero p Fq f` equals
`expSum p Fq f - FiniteField.traceAddChar p Fq (f.eval 0)`. -/
theorem expSumNeZero_eq_sub (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (f : Fq[X]) :
    expSumNeZero p Fq f = expSum p Fq f - FiniteField.traceAddChar p Fq (f.eval 0) := by
  rw [expSumNeZero_def, expSum_def]
  exact eq_sub_of_add_eq' (Finset.add_sum_erase (univ : Finset Fq)
    (fun a : Fq ↦ FiniteField.traceAddChar p Fq (f.eval a)) (mem_univ (0 : Fq)))

/-- For a constant polynomial `C c : Fq[X]`, `expSum p Fq (C c) = #Fq * traceAddChar p Fq c`. -/
@[simp, grind =]
theorem expSum_C (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq] [CharP Fq p] (c : Fq) :
    expSum p Fq (C c) = (Fintype.card Fq : ℂ) * FiniteField.traceAddChar p Fq c := by
  simp [expSum_def]

/-- For the zero polynomial in `Fq[X]`, `expSum p Fq 0 = #Fq`. -/
@[simp, grind =]
theorem expSum_zero (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq] [CharP Fq p] :
    expSum p Fq 0 = (Fintype.card Fq : ℂ) := by
  simpa using expSum_C p Fq 0

/-- For a constant polynomial `C c : Fq[X]`,
`expSumNeZero p Fq (C c) = (#Fq - 1) * traceAddChar p Fq c`. -/
@[simp, grind =]
theorem expSumNeZero_C (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (c : Fq) :
    expSumNeZero p Fq (C c) =
      ((Fintype.card Fq : ℂ) - 1) * FiniteField.traceAddChar p Fq c := by
  rw [expSumNeZero_eq_sub, expSum_C, eval_C]
  ring

/-- For the zero polynomial in `Fq[X]`, `expSumNeZero p Fq 0 = #Fq - 1`. -/
@[simp, grind =]
theorem expSumNeZero_zero (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] :
    expSumNeZero p Fq 0 = (Fintype.card Fq : ℂ) - 1 := by
  simpa using expSumNeZero_C p Fq 0

/-- Exponential sum of a linear polynomial `C b * X + C c` over `Fq`:
`expSum p Fq (C b * X + C c) = if b = 0 then #Fq * traceAddChar p Fq c else 0`. -/
theorem expSum_C_mul_X_add_C (p : ℕ) [Fact p.Prime] (Fq : Type*) [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (b c : Fq) :
    expSum p Fq (C b * X + C c) =
      if b = 0 then (Fintype.card Fq : ℂ) * FiniteField.traceAddChar p Fq c else 0 := by
  rw [expSum_def]
  have hcongr : ∀ x : Fq, FiniteField.traceAddChar p Fq ((C b * X + C c).eval x) =
      FiniteField.traceAddChar p Fq (b * x) * FiniteField.traceAddChar p Fq c := fun x ↦ by
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C, AddChar.map_add_eq_mul]
  simp_rw [hcongr, ← Finset.sum_mul, FiniteField.sum_traceAddChar_mul p b]
  split_ifs <;> ring

/-- For any polynomial `f : Fq[X]` of degree `f.natDegree ≤ 1`,
`expSum p Fq f = if f.coeff 1 = 0 then #Fq * traceAddChar p Fq (f.coeff 0) else 0`. -/
theorem expSum_of_natDegree_le_one (p : ℕ) [Fact p.Prime] (Fq : Type*) [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] {f : Fq[X]} (hf : f.natDegree ≤ 1) :
    expSum p Fq f =
      if f.coeff 1 = 0 then
        (Fintype.card Fq : ℂ) * FiniteField.traceAddChar p Fq (f.coeff 0)
      else 0 := by
  have hdecomp : f = C (f.coeff 1) * X + C (f.coeff 0) := by
    ext (_ | _ | n)
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  conv_lhs => rw [hdecomp]
  exact expSum_C_mul_X_add_C p Fq (f.coeff 1) (f.coeff 0)

/-- For any linear polynomial `f : Fq[X]` with `f.natDegree = 1`, `expSum p Fq f = 0`. -/
theorem expSum_eq_zero_of_natDegree_eq_one (p : ℕ) [Fact p.Prime] (Fq : Type*) [Field Fq]
    [Fintype Fq] [CharP Fq p] {f : Fq[X]} (hf : f.natDegree = 1) :
    expSum p Fq f = 0 := by
  classical
  have hc1 : f.coeff 1 ≠ 0 :=
    hf ▸ leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  rw [expSum_of_natDegree_le_one p Fq hf.le, ite_eq_right hc1]

/-- Hasse–Davenport–Weil bound for linear polynomials: for `f : Fq[X]` with `f.natDegree = 1`,
`‖expSum p Fq f‖ ≤ (f.natDegree - 1) * Real.sqrt (#Fq)`. -/
theorem norm_expSum_le_sub_one_mul_sqrt_of_natDegree_eq_one (p : ℕ) [Fact p.Prime] (Fq : Type*)
    [Field Fq] [Fintype Fq] [CharP Fq p] {f : Fq[X]} (hf : f.natDegree = 1) :
    ‖expSum p Fq f‖ ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card Fq : ℝ) := by
  simp [expSum_eq_zero_of_natDegree_eq_one p Fq hf, hf]

/-- If `g : Fq[X]` satisfies `g.eval (-x) = -g.eval x` for all `x : Fq`, then `expSum p Fq g` is
invariant under complex conjugation: `star (expSum p Fq g) = expSum p Fq g`. -/
theorem star_expSum_of_eval_neg (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq]
    [CharP Fq p] {g : Fq[X]} (hg : ∀ x : Fq, g.eval (-x) = -g.eval x) :
    star (expSum p Fq g) = expSum p Fq g := by
  rw [expSum_def, star_sum]
  simp_rw [FiniteField.star_traceAddChar, ← hg]
  exact Fintype.sum_equiv (Equiv.neg Fq) _ _ fun _ ↦ rfl

/-- Real-valuedness of exponential sums of pointwise odd polynomials: if `g.eval (-x) = -g.eval x`
for all `x : Fq`, then `(expSum p Fq g).im = 0`. -/
theorem expSum_im_eq_zero_of_eval_neg (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq]
    [CharP Fq p] {g : Fq[X]} (hg : ∀ x : Fq, g.eval (-x) = -g.eval x) :
    (expSum p Fq g).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_expSum_of_eval_neg p Fq hg)

/-- If `g.eval (-x) = -g.eval x` for all `x : Fq`, then
`((expSum p Fq g).re : ℂ) = expSum p Fq g`. -/
theorem coe_re_expSum_of_eval_neg (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq] [Fintype Fq]
    [CharP Fq p] {g : Fq[X]} (hg : ∀ x : Fq, g.eval (-x) = -g.eval x) :
    (((expSum p Fq g).re : ℝ) : ℂ) = expSum p Fq g :=
  Complex.conj_eq_iff_re.mp (star_expSum_of_eval_neg p Fq hg)

/-- Real-valuedness of exponential sums of odd polynomials: if `g.comp (-X) = -g` in `Fq[X]`, then
`(expSum p Fq g).im = 0`. -/
theorem expSum_im_eq_zero_of_comp_neg_X_eq_neg (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq]
    [Fintype Fq] [CharP Fq p] {g : Fq[X]} (hg : g.comp (-X) = -g) :
    (expSum p Fq g).im = 0 :=
  expSum_im_eq_zero_of_eval_neg p Fq fun x ↦ by simpa using congrArg (Polynomial.eval x) hg

/-- If `g.comp (-X) = -g` in `Fq[X]`, then `((expSum p Fq g).re : ℂ) = expSum p Fq g`. -/
theorem coe_re_expSum_of_comp_neg_X_eq_neg (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq]
    [Fintype Fq] [CharP Fq p] {g : Fq[X]} (hg : g.comp (-X) = -g) :
    (((expSum p Fq g).re : ℝ) : ℂ) = expSum p Fq g :=
  coe_re_expSum_of_eval_neg p Fq fun x ↦ by simpa using congrArg (Polynomial.eval x) hg

/-- If `g.eval (-x) = -g.eval x` for all `x : Fq`, then
`‖expSum p Fq g‖ = |(expSum p Fq g).re|`. -/
theorem norm_expSum_eq_abs_re_of_eval_neg (p : ℕ) [NeZero p] (Fq : Type*) [Field Fq]
    [Fintype Fq] [CharP Fq p] {g : Fq[X]} (hg : ∀ x : Fq, g.eval (-x) = -g.eval x) :
    ‖expSum p Fq g‖ = |(expSum p Fq g).re| := by
  conv_lhs => rw [← coe_re_expSum_of_eval_neg p Fq hg]
  rw [Complex.norm_real, Real.norm_eq_abs]

end ExpSum

section MonomialLinearIndependence

/-- Over any ring `R`, for any injective degree map `d : ι → ℕ`, the monomial family
`i ↦ (X : R[X]) ^ d i` is `R`-linearly independent. -/
theorem linearIndependent_X_pow_of_injective {R ι : Type*} [Ring R] {d : ι → ℕ}
    (hd : Function.Injective d) :
    LinearIndependent R (fun i : ι ↦ (X : R[X]) ^ d i) := by
  rw [linearIndependent_iff']
  intro s c hc i his
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff (d i)) hc
  rw [finsetSum_coeff, coeff_zero] at hcoeff
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul, mul_boole] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j _ hji
    simp [show d i ≠ d j from fun h ↦ hji (hd h.symm)]
  · intro hnot
    exact (hnot his).elim

/-- For any `k : ℕ`, the monomials `1, X, ..., X ^ (k - 1)` indexed by `Fin k` are `R`-linearly
independent in `R[X]`. -/
theorem linearIndependent_X_pow_fin (R : Type*) [Ring R] (k : ℕ) :
    LinearIndependent R (fun i : Fin k ↦ (X : R[X]) ^ i.val) :=
  linearIndependent_X_pow_of_injective Fin.val_injective

end MonomialLinearIndependence

end Polynomial

/-!
### Concrete non-vacuity witnesses over `ZMod 5`
-/

section Examples

open Polynomial

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    Polynomial.expSum 5 (ZMod 5) (X + C 1) = 0 ∧
      (Polynomial.expSum 5 (ZMod 5) (X ^ 3)).im = 0 := by
  intro _
  refine ⟨?_, ?_⟩
  · exact Polynomial.expSum_eq_zero_of_natDegree_eq_one 5 (ZMod 5) (by compute_degree!)
  · exact Polynomial.expSum_im_eq_zero_of_eval_neg 5 (ZMod 5) (fun x ↦ by simp; ring)

end Examples
