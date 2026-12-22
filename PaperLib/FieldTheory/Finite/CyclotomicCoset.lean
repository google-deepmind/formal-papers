module

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.NumberTheory.Cyclotomic.Coset

import PaperLib.FieldTheory.Minpoly.Reciprocal
import PaperLib.InformationTheory.Coding.CyclicCode
import PaperLib.InformationTheory.Coding.GaloisCyclic
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Reciprocal Polynomials, $q$-Cyclotomic Coset Transversals, and Zero-Trace Expansions

Reusable algebraic and finite-field theory of normalized reciprocal polynomials, period and
transversal theory of $q$-cyclotomic cosets modulo $n$ ($\gcd(q, n) = 1$) building on
`ZMod.cyclotomicCoset` from `PaperLib.NumberTheory.Cyclotomic.Coset`, minimal polynomial
factorizations of $X^n - 1$, and Güneri's zero-trace criterion over finite fields:

1. **Normalized reciprocal polynomials (`Polynomial.reciprocal`,
   `Polynomial.IsNormSelfReciprocal`)**:
   for $f \in F[X]$ over a field $F$, $f^*(X) = f(0)^{-1} X^{\deg f} f(1/X)$ preserves monicity
   and irreducibility when $f(0) \neq 0$, satisfies $(f g)^* = f^* g^*$, $(X^n - 1)^* = X^n - 1$,
   and $\mu_{F, x^{-1}} = \mu_{F, x}^*$, and identifies normalized self-reciprocal minimal
   polynomials of roots of unity with self-opposite $q$-cyclotomic cosets ($B_a = B_{-a}$).
   `Polynomial.IsNormSelfReciprocal` enforces `f.coeff 0 ≠ 0 ∧ f.reciprocal = f` (so `0` is not
   self-reciprocal and every normalized self-reciprocal polynomial is monic). A `ZMod 3` witness
   shows that `X + 2` satisfies `Polynomial.IsNormSelfReciprocal` even though
   `(X + 2).reverse ≠ X + 2`.
2. **Minimal periods of $q$-cyclotomic cosets (`ZMod.cyclotomicCoset_period_spec`,
   `ZMod.pow_card_cyclotomicCoset`, `ZMod.cyclotomicCosetEquiv`,
   `ZMod.card_cyclotomicCoset_dvd_of_pow_mod`)**: for $\gcd(q, n) = 1$ ($n \ge 1$), the
   $q$-cyclotomic coset `ZMod.cyclotomicCoset n q a` has positive period $\delta_a = |B_a|$,
   bijects canonically with `Fin |B_a|` via $k \mapsto a q^k$, and satisfies $\delta_a \mid m$
   whenever $q^m \equiv 1 \pmod{n}$.
3. **Canonical coset leaders, transversals, and opposite-coset involution
   (`ZMod.cyclotomicCosetLeader`, `ZMod.cyclotomicCosetLeaders`,
   `ZMod.IsCyclotomicTransversal`, `ZMod.oppositeLeader`)**: minimum-representative coset
   leaders, arbitrary transversals $L$ satisfying $\sum_{l \in L} |B_l| = n$, and the
   opposite-coset involution $l \mapsto l' \in L$ with $B_{l'} = B_{-l}$ (showing in particular that
   the number of non-self-reciprocal singleton cosets is always even).
4. **Minimal polynomial factorization of $X^n - 1$ and Güneri's zero-trace theorem
   (`FiniteField.X_pow_sub_one_eq_prod_minpoly`, `FiniteField.reciprocal_minpoly_pow`,
   `FiniteField.isNormSelfReciprocal_minpoly_pow_iff`,
   `FiniteField.forall_trace_mul_pow_eq_zero_iff`)**:
   product factorization $X^n - 1 = \prod_{l \in L} \mu_{F, \alpha^l}$ via
   `ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset`, normalized self-reciprocity criteria, and
   the exact trace-vanishing equivalence
   $\mathrm{Tr}_{E/F}(\sum_j \lambda_j x^{k_j}) = 0 \ \forall x \in E \iff \forall j,\
   \mathrm{Tr}_{E / E^{q^{\delta_j}}}(\lambda_j) = 0$ (together with the nonzero-scalar form
   $\delta_j < m$ and positive/negative witnesses over `GaloisField 2 2` / `ZMod 2`).

## Main declarations

* `Polynomial.reciprocal`, `Polynomial.IsNormSelfReciprocal`,
  `Polynomial.not_isNormSelfReciprocal_zero`, `Polynomial.IsNormSelfReciprocal.monic`,
  `Polynomial.monic_reciprocal`,
  `Polynomial.reciprocal_reciprocal`, `Polynomial.reciprocal_mul`,
  `Polynomial.reciprocal_X_pow_sub_one`, `Polynomial.irreducible_reciprocal`,
  `Polynomial.minpoly_inv_eq_reciprocal`, `Polynomial.isNormSelfReciprocal_X_add_two_zmod_three`.
* `ZMod.card_cyclotomicCoset_pos`, `ZMod.cyclotomicCoset_period_spec`,
  `ZMod.pow_card_cyclotomicCoset`, `ZMod.mul_pow_eq_self_iff_card_cyclotomicCoset_dvd`,
  `ZMod.cyclotomicCosetEquiv`, `ZMod.coe_cyclotomicCosetEquiv_apply`,
  `ZMod.card_cyclotomicCoset_dvd_of_pow_mod`.
* `ZMod.cyclotomicCosetLeader`, `ZMod.cyclotomicCosetLeaders`, `ZMod.IsCyclotomicTransversal`,
  `ZMod.IsCyclotomicTransversal.sum_card_eq`, `ZMod.oppositeLeader`,
  `ZMod.even_card_filter_card_eq_one_and_disjoint`.
* `FiniteField.X_pow_sub_one_eq_prod_minpoly`, `FiniteField.natDegree_minpoly_pow_val`,
  `FiniteField.minpoly_pow_val_eq_iff`, `FiniteField.reciprocal_minpoly_pow`,
  `FiniteField.isNormSelfReciprocal_minpoly_pow_iff`,
  `FiniteField.forall_trace_mul_pow_eq_zero_iff`,
  `FiniteField.forall_trace_mul_pow_eq_zero_iff_of_ne_zero`,
  `FiniteField.exists_ne_zero_forall_trace_mul_pow_eq_zero_galoisField_two_two`,
  `FiniteField.not_forall_trace_mul_pow_eq_zero_of_ne_zero_galoisField_two_two`.

## References

* Zohreh Aliabadi, Tekgül Kalaycı, *A note on the hull and linear complementary pair of cyclic
  codes*, arXiv:2304.12229 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

/-! ### 1. Normalized Reciprocal Polynomials -/

namespace Polynomial

section Field

variable {F : Type*} [Field F]

/-- The normalized reciprocal polynomial `f^*(X) = f(0)⁻¹ * X ^ natDegree f * f(X⁻¹)` of a
polynomial `f ∈ F[X]` over a field `F`. -/
noncomputable def reciprocal (f : F[X]) : F[X] :=
  C (f.coeff 0)⁻¹ * f.reverse

/-- Defining equation for `Polynomial.reciprocal`. -/
theorem reciprocal_def (f : F[X]) : f.reciprocal = C (f.coeff 0)⁻¹ * f.reverse := by rfl

private lemma reciprocal_eq_galoisReciprocal_priv (f : F[X]) :
    f.reciprocal = f.galoisReciprocal (RingEquiv.refl F) := by
  simp [reciprocal_def, galoisReciprocal_def]

/-- The normalized reciprocal of `0` is `0`. -/
@[simp]
theorem reciprocal_zero : (0 : F[X]).reciprocal = 0 := by
  rw [reciprocal_eq_galoisReciprocal_priv, galoisReciprocal_zero]

/-- The normalized reciprocal of `1` is `1`. -/
@[simp]
theorem reciprocal_one : (1 : F[X]).reciprocal = 1 := by
  rw [reciprocal_eq_galoisReciprocal_priv, galoisReciprocal_one]

/-- The normalized reciprocal of a nonzero constant polynomial is `1`. -/
theorem reciprocal_C {c : F} (hc : c ≠ 0) : (C c).reciprocal = 1 := by
  rw [reciprocal_def, reverse_C, coeff_C_zero, ← C_mul, inv_mul_cancel₀ hc, C_1]

/-- When `f.coeff 0 ≠ 0`, `f.reciprocal` has the same `natDegree` as `f`. -/
theorem natDegree_reciprocal {f : F[X]} (hf0 : f.coeff 0 ≠ 0) :
    f.reciprocal.natDegree = f.natDegree := by
  rw [reciprocal_eq_galoisReciprocal_priv]
  exact natDegree_galoisReciprocal (RingEquiv.refl F) hf0

/-- Whenever `f.coeff 0 ≠ 0`, `f.reciprocal` is monic. -/
theorem monic_reciprocal {f : F[X]} (hf0 : f.coeff 0 ≠ 0) : f.reciprocal.Monic := by
  rw [reciprocal_eq_galoisReciprocal_priv]
  exact monic_galoisReciprocal (RingEquiv.refl F) hf0

/-- Whenever `f.coeff 0 ≠ 0`, `f.reciprocal ≠ 0`. -/
theorem reciprocal_ne_zero {f : F[X]} (hf0 : f.coeff 0 ≠ 0) : f.reciprocal ≠ 0 :=
  (monic_reciprocal hf0).ne_zero

/-- Constant term of `f.reciprocal`. -/
theorem coeff_zero_reciprocal (f : F[X]) :
    f.reciprocal.coeff 0 = (f.coeff 0)⁻¹ * f.leadingCoeff := by
  rw [reciprocal_def, coeff_C_mul, coeff_reverse, revAt_le (Nat.zero_le _), Nat.sub_zero,
    leadingCoeff]

/-- Constant term of `f.reciprocal` when `f` is monic. -/
theorem coeff_zero_reciprocal_of_monic {f : F[X]} (hf : f.Monic) :
    f.reciprocal.coeff 0 = (f.coeff 0)⁻¹ := by
  rw [coeff_zero_reciprocal f, hf.leadingCoeff, mul_one]

/-- Taking the normalized reciprocal twice recovers any monic polynomial with nonzero constant term.
-/
theorem reciprocal_reciprocal {f : F[X]} (hf : f.Monic) (hf0 : f.coeff 0 ≠ 0) :
    f.reciprocal.reciprocal = f := by
  have hrev_rev : f.reverse.reverse = f := by
    ext k
    rw [coeff_reverse, coeff_reverse, Polynomial.reverse_natDegree,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hf0), Nat.sub_zero, revAt_invol]
  rw [reciprocal_def, coeff_zero_reciprocal_of_monic hf, inv_inv, reciprocal_def,
    reverse_mul_of_domain, reverse_C, hrev_rev, ← mul_assoc,
    mul_comm (C (f.coeff 0)) (C (f.coeff 0)⁻¹), ← C_mul, inv_mul_cancel₀ hf0, C_1, one_mul]

/-- Normalized reciprocity is multiplicative on polynomials over a field. -/
theorem reciprocal_mul (f g : F[X]) :
    (f * g).reciprocal = f.reciprocal * g.reciprocal := by
  rw [reciprocal_def, reciprocal_def, reciprocal_def, mul_coeff_zero, mul_inv,
    mul_comm (f.coeff 0)⁻¹ (g.coeff 0)⁻¹, C_mul, reverse_mul_of_domain]
  ring

/-- Normalized reciprocity commutes with finite products of polynomials over a field. -/
theorem reciprocal_prod {ι : Type*} (s : Finset ι) (f : ι → F[X]) :
    (∏ i ∈ s, f i).reciprocal = ∏ i ∈ s, (f i).reciprocal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, reciprocal_mul, ih]

/-- For `n ≠ 0`, `X ^ n - 1` equals its own normalized reciprocal. -/
theorem reciprocal_X_pow_sub_one (n : ℕ) [NeZero n] :
    (X ^ n - 1 : F[X]).reciprocal = X ^ n - 1 := by
  rw [reciprocal_eq_galoisReciprocal_priv]
  exact galoisReciprocal_X_pow_sub_one (RingEquiv.refl F)

/-- Every divisor of `X ^ n - 1` (`n ≠ 0`) has nonzero constant term. -/
theorem coeff_zero_ne_zero_of_dvd_X_pow_sub_one {n : ℕ} [NeZero n] {f : F[X]}
    (hf : f ∣ X ^ n - 1) : f.coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]
  exact TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hf

/-- If `f * g = X ^ n - 1` (`n ≠ 0`), then `f.reciprocal * g.reciprocal = X ^ n - 1`. -/
theorem reciprocal_mul_reciprocal_of_mul_eq {n : ℕ} [NeZero n] {f g : F[X]}
    (hfg : f * g = X ^ n - 1) : f.reciprocal * g.reciprocal = X ^ n - 1 := by
  rw [reciprocal_eq_galoisReciprocal_priv, reciprocal_eq_galoisReciprocal_priv]
  exact galoisReciprocal_mul_eq_X_pow_sub_one (RingEquiv.refl F) hfg

/-- Every divisor `f ∣ X ^ n - 1` (`n ≠ 0`) has `f.reciprocal ∣ X ^ n - 1`. -/
theorem reciprocal_dvd_X_pow_sub_one {n : ℕ} [NeZero n] {f : F[X]} (hf : f ∣ X ^ n - 1) :
    f.reciprocal ∣ X ^ n - 1 := by
  rw [reciprocal_eq_galoisReciprocal_priv]
  exact galoisReciprocal_dvd_X_pow_sub_one (RingEquiv.refl F) hf

/-- For `f.coeff 0 ≠ 0` and a nonzero element `x` of an `F`-algebra `E`, `x` is a root of
`f.reciprocal` if and only if `x⁻¹` is a root of `f`. -/
theorem aeval_reciprocal_eq_zero_iff {E : Type*} [Field E] [Algebra F E] {f : F[X]}
    (hf0 : f.coeff 0 ≠ 0) {x : E} (hx : x ≠ 0) :
    aeval x f.reciprocal = 0 ↔ aeval x⁻¹ f = 0 := by
  rw [reciprocal_def, map_mul, aeval_C, TauCeti.aeval_reverse_eq_pow_mul f hx]
  have hc0 : algebraMap F E (f.coeff 0)⁻¹ ≠ 0 := by simp [hf0]
  have hpow : x ^ f.natDegree ≠ 0 := pow_ne_zero _ hx
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hpow, or_iff_right hc0]

/-- If `f ∈ F[X]` is irreducible with `f.coeff 0 ≠ 0`, then `f.reciprocal` is irreducible. -/
theorem irreducible_reciprocal {f : F[X]} (hf_irr : Irreducible f) (hf0 : f.coeff 0 ≠ 0) :
    Irreducible f.reciprocal := by
  have hrev_rev : f.reverse.reverse = f := by
    ext k
    rw [coeff_reverse, coeff_reverse, Polynomial.reverse_natDegree,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hf0), Nat.sub_zero, revAt_invol]
  have hrec0 : f.reciprocal.coeff 0 ≠ 0 := by
    rw [coeff_zero_reciprocal f]
    exact mul_ne_zero (inv_ne_zero hf0) (leadingCoeff_ne_zero.mpr hf_irr.ne_zero)
  refine ⟨fun hu ↦ hf_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · have hdeg0 : f.reciprocal.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_reciprocal hf0] at hdeg0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, coeff_zero_eq_eval_zero]
    exact isUnit_C.mpr (Ne.isUnit (by simpa [coeff_zero_eq_eval_zero] using hf0))
  · have ha0 : a.coeff 0 ≠ 0 := fun h ↦ hrec0 (by rw [hab, mul_coeff_zero, h, zero_mul])
    have hb0 : b.coeff 0 ≠ 0 := fun h ↦ hrec0 (by rw [hab, mul_coeff_zero, h, mul_zero])
    have hmul_f : (C (f.coeff 0) * a).reverse * b.reverse = f := by
      have h1 : f.reverse = (C (f.coeff 0) * a) * b := by
        rw [mul_assoc, ← hab, reciprocal_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hf0, C_1,
          one_mul]
      rw [← reverse_mul_of_domain, ← h1, hrev_rev]
    rcases hf_irr.isUnit_or_isUnit hmul_f.symm with hua | hub
    · left
      have hdeg : (C (f.coeff 0) * a).reverse.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hua
      have hca0 : (C (f.coeff 0) * a).coeff 0 ≠ 0 := by
        rw [coeff_C_mul]
        exact mul_ne_zero hf0 ha0
      rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hca0),
        Nat.sub_zero, natDegree_C_mul hf0] at hdeg
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      exact isUnit_C.mpr (Ne.isUnit ha0)
    · right
      have hdeg : b.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hub
      rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hb0),
        Nat.sub_zero] at hdeg
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      exact isUnit_C.mpr (Ne.isUnit hb0)

/-- For any nonzero integral element `x` of an `F`-algebra `E`, the minimal polynomial of `x⁻¹` is
the normalized reciprocal of the minimal polynomial of `x`. -/
theorem minpoly_inv_eq_reciprocal {E : Type*} [Field E] [Algebra F E] {x : E} (hx : x ≠ 0)
    (hx_int : IsIntegral F x) : minpoly F x⁻¹ = (minpoly F x).reciprocal := by
  rw [reciprocal_def]
  exact minpoly.inv_of_ne_zero hx hx_int

/-- A polynomial `f ∈ F[X]` is **normalized self-reciprocal** if `f.coeff 0 ≠ 0` and
`f.reciprocal = f`. -/
def IsNormSelfReciprocal (f : F[X]) : Prop :=
  f.coeff 0 ≠ 0 ∧ f.reciprocal = f

/-- Defining equation for `Polynomial.IsNormSelfReciprocal`. -/
theorem isNormSelfReciprocal_def {f : F[X]} :
    f.IsNormSelfReciprocal ↔ f.coeff 0 ≠ 0 ∧ f.reciprocal = f := Iff.rfl

/-- Unfolding `Polynomial.IsNormSelfReciprocal`. -/
@[simp, grind =]
theorem isNormSelfReciprocal_iff {f : F[X]} :
    f.IsNormSelfReciprocal ↔ f.coeff 0 ≠ 0 ∧ f.reciprocal = f := Iff.rfl

/-- `0` is not normalized self-reciprocal. -/
theorem not_isNormSelfReciprocal_zero : ¬ (0 : F[X]).IsNormSelfReciprocal := by
  simp

/-- Every normalized self-reciprocal polynomial has nonzero constant term. -/
theorem IsNormSelfReciprocal.coeff_zero_ne_zero {f : F[X]} (hf : f.IsNormSelfReciprocal) :
    f.coeff 0 ≠ 0 := hf.1

/-- Every normalized self-reciprocal polynomial equals its own normalized reciprocal. -/
theorem IsNormSelfReciprocal.reciprocal_eq {f : F[X]} (hf : f.IsNormSelfReciprocal) :
    f.reciprocal = f := hf.2

/-- Every normalized self-reciprocal polynomial is monic. -/
theorem IsNormSelfReciprocal.monic {f : F[X]} (hf : f.IsNormSelfReciprocal) : f.Monic :=
  hf.2 ▸ monic_reciprocal hf.1

private lemma isNormSelfReciprocal_iff_isGaloisSelfReciprocal_priv (f : F[X]) :
    f.IsNormSelfReciprocal ↔ f.IsGaloisSelfReciprocal (RingEquiv.refl F) := by
  rw [isNormSelfReciprocal_iff, isGaloisSelfReciprocal_iff, reciprocal_eq_galoisReciprocal_priv]
  refine ⟨fun ⟨hc0, heq⟩ ↦ ⟨?_, hc0, heq⟩, fun ⟨_, hc0, heq⟩ ↦ ⟨hc0, heq⟩⟩
  rw [← heq]
  exact monic_galoisReciprocal (RingEquiv.refl F) hc0

/-- `1` is normalized self-reciprocal. -/
theorem isNormSelfReciprocal_one : (1 : F[X]).IsNormSelfReciprocal :=
  (isNormSelfReciprocal_iff_isGaloisSelfReciprocal_priv 1).mpr
    (isGaloisSelfReciprocal_one (RingEquiv.refl F))

/-- For `n ≠ 0`, `X ^ n - 1` is normalized self-reciprocal. -/
theorem isNormSelfReciprocal_X_pow_sub_one (n : ℕ) [NeZero n] :
    (X ^ n - 1 : F[X]).IsNormSelfReciprocal :=
  (isNormSelfReciprocal_iff_isGaloisSelfReciprocal_priv _).mpr
    (isGaloisSelfReciprocal_X_pow_sub_one (RingEquiv.refl F))

/-- Products of normalized self-reciprocal polynomials are normalized self-reciprocal. -/
theorem IsNormSelfReciprocal.mul {f g : F[X]} (hf : f.IsNormSelfReciprocal)
    (hg : g.IsNormSelfReciprocal) : (f * g).IsNormSelfReciprocal :=
  (isNormSelfReciprocal_iff_isGaloisSelfReciprocal_priv _).mpr
    (((isNormSelfReciprocal_iff_isGaloisSelfReciprocal_priv f).mp hf).mul
      ((isNormSelfReciprocal_iff_isGaloisSelfReciprocal_priv g).mp hg))

/-- Finite products of normalized self-reciprocal polynomials are normalized self-reciprocal. -/
theorem IsNormSelfReciprocal.prod {ι : Type*} (s : Finset ι) (f : ι → F[X])
    (hf : ∀ i ∈ s, (f i).IsNormSelfReciprocal) :
    (∏ i ∈ s, f i).IsNormSelfReciprocal :=
  (isNormSelfReciprocal_iff_isGaloisSelfReciprocal_priv _).mpr
    (isGaloisSelfReciprocal_prod (RingEquiv.refl F) s f
      (fun i hi ↦ (isNormSelfReciprocal_iff_isGaloisSelfReciprocal_priv _).mp (hf i hi)))

/-- For a nonzero integral element `x`, `minpoly F x` is normalized self-reciprocal if and only if
`minpoly F x⁻¹ = minpoly F x`. -/
theorem isNormSelfReciprocal_minpoly_iff_minpoly_inv_eq {E : Type*} [Field E] [Algebra F E]
    {x : E} (hx : x ≠ 0) (hx_int : IsIntegral F x) :
    (minpoly F x).IsNormSelfReciprocal ↔ minpoly F x⁻¹ = minpoly F x := by
  have hc0 : (minpoly F x).coeff 0 ≠ 0 :=
    (minpoly.isUnit_coeff_zero_units (u := Units.mk0 x hx) hx_int).ne_zero
  rw [isNormSelfReciprocal_iff, and_iff_right hc0, minpoly_inv_eq_reciprocal hx hx_int]

/-- Witness over `ZMod 3` separating normalized self-reciprocity
(`f.coeff 0 ≠ 0 ∧ f.reciprocal = f`) from unnormalized reversal invariance (`f.reverse = f`):
`(X + 2 : (ZMod 3)[X]).IsNormSelfReciprocal`, whereas `(X + 2 : (ZMod 3)[X]).reverse ≠ X + 2`. -/
theorem isNormSelfReciprocal_X_add_two_zmod_three :
    (X + 2 : (ZMod 3)[X]).IsNormSelfReciprocal ∧
      (X + 2 : (ZMod 3)[X]).reverse ≠ X + 2 := by
  have h2C : (2 : (ZMod 3)[X]) = C (2 : ZMod 3) := (map_ofNat C 2).symm
  have hdeg : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by
    rw [h2C, natDegree_X_add_C]
  have hcoeff0 : (X + 2 : (ZMod 3)[X]).coeff 0 = 2 := by
    rw [h2C, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
  have hrev : (X + 2 : (ZMod 3)[X]).reverse = C (2 : ZMod 3) * X + 1 := by
    ext k
    rw [coeff_reverse]
    rcases k with _ | _ | k
    · rw [hdeg, revAt_le (Nat.zero_le 1), Nat.sub_zero, h2C, coeff_add, coeff_X_one,
        coeff_C_succ, add_zero, coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, zero_add,
        ← C_1, coeff_C_zero]
    · rw [hdeg, revAt_le le_rfl, Nat.sub_self, hcoeff0, coeff_add, coeff_C_mul_X,
        ← C_1, coeff_C_succ, add_zero]
      simp
    · have hk : 1 < k + 2 := by omega
      rw [hdeg, revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hk),
        coeff_add, coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero, zero_add,
        coeff_one, ite_eq_right (fun h ↦ by omega)]
  constructor
  · refine ⟨by rw [hcoeff0]; decide, ?_⟩
    rw [reciprocal_def, hcoeff0, hrev]
    have hinv : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
    rw [hinv, mul_add, mul_one, ← mul_assoc, ← C_mul]
    have h4 : (2 : ZMod 3) * 2 = 1 := by decide
    rw [h4, C_1, one_mul, h2C]
  · intro heq
    have hc1 := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 1) heq
    rw [hrev, coeff_add, coeff_C_mul_X, ← C_1, coeff_C_succ, add_zero,
      h2C, coeff_add, coeff_X_one, coeff_C_succ, add_zero] at hc1
    exact absurd hc1 (by decide)

end Field

end Polynomial

/-! ### 2. Minimal Periods of $q$-Cyclotomic Cosets Modulo $n$ -/

namespace ZMod

section CyclotomicCosetPeriod

/-- Every `q`-cyclotomic coset has positive cardinality when `n ≠ 0`. -/
theorem card_cyclotomicCoset_pos (n q : ℕ) [NeZero n] (a : ZMod n) :
    0 < (cyclotomicCoset n q a).card :=
  Finset.card_pos.mpr (cyclotomicCoset_nonempty n q a)

section Coprime

variable {n q : ℕ} [NeZero n] (hcop : q.Coprime n)

omit [NeZero n] in
private lemma pow_orderOf_unitOfCoprime :
    (q : ZMod n) ^ orderOf (ZMod.unitOfCoprime q hcop) = 1 := by
  have h1 : (ZMod.unitOfCoprime q hcop) ^ orderOf (ZMod.unitOfCoprime q hcop) = 1 :=
    pow_orderOf_eq_one _
  have h2 := congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) h1
  simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using h2

include hcop in
/-- Minimal-period specification for `ZMod.cyclotomicCoset n q a`: if `d` is its cardinality,
then `d` is the smallest positive integer with `a * q ^ d = a`, and `k ↦ a * q ^ k` maps `Fin d`
bijectively onto `ZMod.cyclotomicCoset n q a`. -/
theorem cyclotomicCoset_period_spec (a : ZMod n) :
    let d := (cyclotomicCoset n q a).card
    a * (q : ZMod n) ^ d = a ∧
      (∀ m : ℕ, 0 < m → (a * (q : ZMod n) ^ m = a ↔ d ∣ m)) ∧
      Function.Bijective (fun k : Fin d ↦ (⟨a * (q : ZMod n) ^ (k : ℕ),
        mem_cyclotomicCoset.mpr ⟨k, rfl⟩⟩ : cyclotomicCoset n q a)) := by
  have hex : ∃ m : ℕ, 0 < m ∧ a * (q : ZMod n) ^ m = a :=
    ⟨orderOf (ZMod.unitOfCoprime q hcop), orderOf_pos _, by
      rw [pow_orderOf_unitOfCoprime hcop, mul_one]⟩
  set d₀ : ℕ := Nat.find hex
  obtain ⟨hd₀_pos, hd₀_fix⟩ := Nat.find_spec hex
  have hd₀_min : ∀ m < d₀, 0 < m → a * (q : ZMod n) ^ m ≠ a :=
    fun m hm hpos hfix ↦ Nat.find_min hex hm ⟨hpos, hfix⟩
  have hmul : ∀ u : ℕ, a * (q : ZMod n) ^ (d₀ * u) = a := fun u ↦ by
    induction u with
    | zero => simp
    | succ u ih => rw [mul_add, mul_one, pow_add, ← mul_assoc, ih, hd₀_fix]
  have hmod : ∀ k : ℕ, a * (q : ZMod n) ^ (k % d₀) = a * (q : ZMod n) ^ k := by
    intro k
    conv_rhs => rw [← Nat.div_add_mod k d₀]
    rw [pow_add, ← mul_assoc, hmul (k / d₀)]
  have hiff : ∀ m : ℕ, a * (q : ZMod n) ^ m = a ↔ d₀ ∣ m := by
    refine fun m ↦ ⟨fun hm ↦ by_contra fun hndvd ↦ ?_, ?_⟩
    · refine hd₀_min (m % d₀) (Nat.mod_lt m hd₀_pos)
        (Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)) ?_
      rw [hmod m, hm]
    · rintro ⟨u, rfl⟩
      exact hmul u
  have hlt_imp : ∀ i j : Fin d₀, (i : ℕ) < (j : ℕ) →
      a * (q : ZMod n) ^ (i : ℕ) = a * (q : ZMod n) ^ (j : ℕ) → False := by
    intro i j hij_lt hij
    have hstep : a * (q : ZMod n) ^ ((j : ℕ) - (i : ℕ)) = a := by
      set ord := orderOf (ZMod.unitOfCoprime q hcop)
      have hord_pos : 0 < ord := orderOf_pos _
      obtain ⟨v, hv⟩ : ∃ v : ℕ, (i : ℕ) ≤ ord * v :=
        ⟨i, Nat.le_mul_of_pos_left _ hord_pos⟩
      have hexp1 : ((j : ℕ) - (i : ℕ)) + ord * v = (j : ℕ) + (ord * v - (i : ℕ)) := by omega
      have hexp2 : (i : ℕ) + (ord * v - (i : ℕ)) = ord * v := Nat.add_sub_cancel' hv
      calc
        a * (q : ZMod n) ^ ((j : ℕ) - (i : ℕ))
            = a * (q : ZMod n) ^ ((j : ℕ) - (i : ℕ)) * ((q : ZMod n) ^ ord) ^ v := by
              rw [pow_orderOf_unitOfCoprime hcop, one_pow, mul_one]
        _ = a * (q : ZMod n) ^ (((j : ℕ) - (i : ℕ)) + ord * v) := by
              rw [← pow_mul ((q : ZMod n)) ord v, mul_assoc, ← pow_add]
        _ = (a * (q : ZMod n) ^ (j : ℕ)) * (q : ZMod n) ^ (ord * v - (i : ℕ)) := by
              rw [hexp1, pow_add, mul_assoc]
        _ = (a * (q : ZMod n) ^ (i : ℕ)) * (q : ZMod n) ^ (ord * v - (i : ℕ)) := by
              rw [hij]
        _ = a * ((q : ZMod n) ^ ord) ^ v := by
              rw [mul_assoc, ← pow_add, hexp2, pow_mul]
        _ = a := by rw [pow_orderOf_unitOfCoprime hcop, one_pow, mul_one]
    have hdvd : d₀ ∣ (j : ℕ) - (i : ℕ) := (hiff _).mp hstep
    have hle : d₀ ≤ (j : ℕ) - (i : ℕ) := Nat.le_of_dvd (Nat.sub_pos_of_lt hij_lt) hdvd
    omega
  have hinj : Function.Injective (fun k : Fin d₀ ↦ a * (q : ZMod n) ^ (k : ℕ)) := by
    intro i j hij
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
    · exact False.elim (hlt_imp i j h hij)
    · exact Fin.ext h
    · exact False.elim (hlt_imp j i h hij.symm)
  have himg : cyclotomicCoset n q a =
      (Finset.univ : Finset (Fin d₀)).image (fun k : Fin d₀ ↦ a * (q : ZMod n) ^ (k : ℕ)) := by
    ext c
    rw [mem_cyclotomicCoset, Finset.mem_image]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k % d₀, Nat.mod_lt k hd₀_pos⟩, Finset.mem_univ _, ?_⟩,
      fun ⟨k, _, hk⟩ ↦ ⟨k, hk.symm⟩⟩
    rw [hmod k, hk]
  have hcard : (cyclotomicCoset n q a).card = d₀ := by
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  rw [hcard]
  refine ⟨hd₀_fix, fun m _ ↦ hiff m, fun i j hij ↦ hinj (congrArg Subtype.val hij), ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := mem_cyclotomicCoset.mp hc
  refine ⟨⟨k % d₀, Nat.mod_lt k hd₀_pos⟩, Subtype.ext ?_⟩
  change a * (q : ZMod n) ^ (k % d₀) = c
  rw [hmod k, hk]

include hcop in
/-- Raising `q` to the cardinality of `cyclotomicCoset n q a` fixes `a` modulo `n`. -/
theorem pow_card_cyclotomicCoset (a : ZMod n) :
    a * (q : ZMod n) ^ (cyclotomicCoset n q a).card = a :=
  (cyclotomicCoset_period_spec hcop a).1

include hcop in
/-- For `0 < m`, `a * q ^ m = a` in `ZMod n` if and only if `(cyclotomicCoset n q a).card ∣ m`. -/
theorem mul_pow_eq_self_iff_card_cyclotomicCoset_dvd (a : ZMod n) {m : ℕ} (hm : 0 < m) :
    a * (q : ZMod n) ^ m = a ↔ (cyclotomicCoset n q a).card ∣ m :=
  (cyclotomicCoset_period_spec hcop a).2.1 m hm

include hcop in
/-- Canonical bijection `Fin (cyclotomicCoset n q a).card ≃ cyclotomicCoset n q a` sending `k` to
`a * q ^ k`. -/
noncomputable def cyclotomicCosetEquiv (a : ZMod n) :
    Fin (cyclotomicCoset n q a).card ≃ cyclotomicCoset n q a :=
  Equiv.ofBijective _ (cyclotomicCoset_period_spec hcop a).2.2

include hcop in
/-- Evaluation of `ZMod.cyclotomicCosetEquiv`. -/
@[simp]
theorem coe_cyclotomicCosetEquiv_apply (a : ZMod n) (k : Fin (cyclotomicCoset n q a).card) :
    (cyclotomicCosetEquiv hcop a k : ZMod n) = a * (q : ZMod n) ^ (k : ℕ) := by rfl

include hcop in
/-- Whenever `0 < m` and `q ^ m ≡ 1 [MOD n]`, `(cyclotomicCoset n q a).card ∣ m`. -/
theorem card_cyclotomicCoset_dvd_of_pow_mod (a : ZMod n) {m : ℕ} (hm : 0 < m)
    (hmod : q ^ m ≡ 1 [MOD n]) : (cyclotomicCoset n q a).card ∣ m := by
  rw [← mul_pow_eq_self_iff_card_cyclotomicCoset_dvd hcop a hm]
  have hcast : ((q : ZMod n) ^ m) = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [hcast, mul_one]

end Coprime

end CyclotomicCosetPeriod

/-! ### 3. Coset Leaders, Transversals, and Opposite-Coset Involution -/

section CosetLeaders

/-- The canonical $q$-cyclotomic coset leader of `a` modulo `n`: the element of
`cyclotomicCoset n q a` with minimum `ZMod.val`. -/
def cyclotomicCosetLeader (n q : ℕ) [NeZero n] (a : ZMod n) : ZMod n :=
  let m := ((cyclotomicCoset n q a).image ZMod.val).min'
    (Finset.Nonempty.image (cyclotomicCoset_nonempty n q a) ZMod.val)
  (m : ZMod n)

/-- Defining equation for `ZMod.cyclotomicCosetLeader`. -/
theorem cyclotomicCosetLeader_def (n q : ℕ) [NeZero n] (a : ZMod n) :
    cyclotomicCosetLeader n q a =
      (((cyclotomicCoset n q a).image ZMod.val).min'
        (Finset.Nonempty.image (cyclotomicCoset_nonempty n q a) ZMod.val) : ZMod n) := by rfl

/-- Every canonical coset leader `cyclotomicCosetLeader n q a` belongs to `cyclotomicCoset n q a`.
-/
@[simp]
theorem cyclotomicCosetLeader_mem (n q : ℕ) [NeZero n] (a : ZMod n) :
    cyclotomicCosetLeader n q a ∈ cyclotomicCoset n q a := by
  have hmem : ((cyclotomicCoset n q a).image ZMod.val).min'
      (Finset.Nonempty.image (cyclotomicCoset_nonempty n q a) ZMod.val) ∈
      (cyclotomicCoset n q a).image ZMod.val :=
    Finset.min'_mem _ _
  obtain ⟨b, hb, hval⟩ := Finset.mem_image.mp hmem
  have hcast : ((b.val : ℕ) : ZMod n) = b := ZMod.natCast_zmod_val b
  rw [cyclotomicCosetLeader_def, ← hval, hcast]
  exact hb

/-- Every element `b ∈ cyclotomicCoset n q a` has `(cyclotomicCosetLeader n q a).val ≤ b.val`. -/
theorem cyclotomicCosetLeader_val_le (n q : ℕ) [NeZero n] {a b : ZMod n}
    (hb : b ∈ cyclotomicCoset n q a) :
    (cyclotomicCosetLeader n q a).val ≤ b.val := by
  have hmem : ((cyclotomicCoset n q a).image ZMod.val).min'
      (Finset.Nonempty.image (cyclotomicCoset_nonempty n q a) ZMod.val) ∈
      (cyclotomicCoset n q a).image ZMod.val :=
    Finset.min'_mem _ _
  obtain ⟨c, _, hval⟩ := Finset.mem_image.mp hmem
  have hlt : ((cyclotomicCoset n q a).image ZMod.val).min'
      (Finset.Nonempty.image (cyclotomicCoset_nonempty n q a) ZMod.val) < n := by
    rw [← hval]
    exact c.val_lt
  rw [cyclotomicCosetLeader_def, ZMod.val_natCast_of_lt hlt]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem ZMod.val hb)

/-- Under `q.Coprime n`, `a` and `b` have the same canonical coset leader iff they have the same
$q$-cyclotomic coset. -/
theorem cyclotomicCosetLeader_eq_iff {n q : ℕ} [NeZero n] (hcop : q.Coprime n)
    {a b : ZMod n} :
    cyclotomicCosetLeader n q a = cyclotomicCosetLeader n q b ↔
      cyclotomicCoset n q a = cyclotomicCoset n q b := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have ha : cyclotomicCosetLeader n q a ∈ cyclotomicCoset n q a :=
      cyclotomicCosetLeader_mem n q a
    have hb : cyclotomicCosetLeader n q a ∈ cyclotomicCoset n q b :=
      heq ▸ cyclotomicCosetLeader_mem n q b
    exact (cyclotomicCoset_eq_of_mem hcop ha).symm.trans (cyclotomicCoset_eq_of_mem hcop hb)
  · refine ZMod.val_injective n (le_antisymm ?_ ?_)
    · exact cyclotomicCosetLeader_val_le n q (heq ▸ cyclotomicCosetLeader_mem n q b)
    · exact cyclotomicCosetLeader_val_le n q (heq.symm ▸ cyclotomicCosetLeader_mem n q a)

/-- The set `B(n, q)` of all canonical $q$-cyclotomic coset leaders modulo `n`. -/
def cyclotomicCosetLeaders (n q : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.image (cyclotomicCosetLeader n q)

/-- Defining equation for `ZMod.cyclotomicCosetLeaders`. -/
theorem cyclotomicCosetLeaders_def (n q : ℕ) [NeZero n] :
    cyclotomicCosetLeaders n q = Finset.univ.image (cyclotomicCosetLeader n q) := by rfl

/-- Membership in `ZMod.cyclotomicCosetLeaders n q`. -/
theorem mem_cyclotomicCosetLeaders_iff (n q : ℕ) [NeZero n] (l : ZMod n) :
    l ∈ cyclotomicCosetLeaders n q ↔ ∃ a : ZMod n, cyclotomicCosetLeader n q a = l := by
  simp [cyclotomicCosetLeaders_def]

/-- Predicate asserting that `L : Finset (ZMod n)` is a complete transversal of the
`q`-cyclotomic cosets modulo `n`. -/
def IsCyclotomicTransversal (n q : ℕ) (L : Finset (ZMod n)) : Prop :=
  ∀ a : ZMod n, ∃! l ∈ L, l ∈ cyclotomicCoset n q a

/-- Defining equation for `ZMod.IsCyclotomicTransversal`. -/
theorem isCyclotomicTransversal_def (n q : ℕ) (L : Finset (ZMod n)) :
    IsCyclotomicTransversal n q L ↔ ∀ a : ZMod n, ∃! l ∈ L, l ∈ cyclotomicCoset n q a := Iff.rfl

/-- Unfolding `ZMod.IsCyclotomicTransversal`. -/
@[simp, grind =]
theorem isCyclotomicTransversal_iff (n q : ℕ) (L : Finset (ZMod n)) :
    IsCyclotomicTransversal n q L ↔ ∀ a : ZMod n, ∃! l ∈ L, l ∈ cyclotomicCoset n q a := Iff.rfl

/-- Under `q.Coprime n`, `cyclotomicCosetLeaders n q` is a complete transversal of the
`q`-cyclotomic cosets modulo `n`. -/
theorem isCyclotomicTransversal_cyclotomicCosetLeaders (n q : ℕ) [NeZero n]
    (hcop : q.Coprime n) :
    IsCyclotomicTransversal n q (cyclotomicCosetLeaders n q) := by
  intro a
  refine ⟨cyclotomicCosetLeader n q a,
    ⟨(mem_cyclotomicCosetLeaders_iff n q _).mpr ⟨a, rfl⟩, cyclotomicCosetLeader_mem n q a⟩,
    fun l ⟨hl_mem, hl_coset⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (mem_cyclotomicCosetLeaders_iff n q l).mp hl_mem
  have hcb : cyclotomicCoset n q (cyclotomicCosetLeader n q b) = cyclotomicCoset n q b :=
    cyclotomicCoset_eq_of_mem hcop (cyclotomicCosetLeader_mem n q b)
  have hca : cyclotomicCoset n q (cyclotomicCosetLeader n q b) = cyclotomicCoset n q a :=
    cyclotomicCoset_eq_of_mem hcop hl_coset
  exact (cyclotomicCosetLeader_eq_iff hcop).mpr (hcb.symm.trans hca)

section TransversalProperties

variable {n q : ℕ} [NeZero n] (hcop : q.Coprime n) {L : Finset (ZMod n)}
  (hL : IsCyclotomicTransversal n q L)

include hcop hL in
/-- Distinct elements of a transversal `L` have disjoint `q`-cyclotomic cosets. -/
theorem IsCyclotomicTransversal.pairwiseDisjoint :
    (L : Set (ZMod n)).PairwiseDisjoint (cyclotomicCoset n q) := by
  intro l₁ hl₁ l₂ hl₂ hne
  rcases cyclotomicCoset_eq_or_disjoint hcop l₁ l₂ with heq | hdisj
  · exfalso
    obtain ⟨l₀, _, huniq⟩ := hL l₁
    have h1 : l₁ = l₀ := huniq l₁ ⟨hl₁, self_mem_cyclotomicCoset n q l₁⟩
    have h2 : l₂ = l₀ := huniq l₂ ⟨hl₂, heq ▸ self_mem_cyclotomicCoset n q l₂⟩
    exact hne (h1.trans h2.symm)
  · exact hdisj

include hcop hL in
/-- The `q`-cyclotomic cosets indexed by a transversal `L` partition `Finset.univ`. -/
theorem IsCyclotomicTransversal.biUnion_eq_univ :
    L.biUnion (cyclotomicCoset n q) = Finset.univ := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  obtain ⟨l, ⟨hl_mem, hl_coset⟩, _⟩ := hL a
  refine ⟨l, hl_mem, ?_⟩
  rw [cyclotomicCoset_eq_of_mem hcop hl_coset]
  exact self_mem_cyclotomicCoset n q a

include hcop hL in
/-- The cardinalities of the `q`-cyclotomic cosets over a transversal `L` sum to `n`. -/
theorem IsCyclotomicTransversal.sum_card_eq :
    ∑ l ∈ L, (cyclotomicCoset n q l).card = n := by
  rw [← Finset.card_biUnion (IsCyclotomicTransversal.pairwiseDisjoint hcop hL),
    IsCyclotomicTransversal.biUnion_eq_univ hcop hL, Finset.card_univ, ZMod.card]

/-- Given a transversal `L` and `a : ZMod n`, `oppositeLeader n q L a` is the unique element of
`L` lying in `cyclotomicCoset n q (-a)`. -/
noncomputable def oppositeLeader (n q : ℕ) (L : Finset (ZMod n)) (a : ZMod n) : ZMod n :=
  let _ := Classical.decPred (fun l ↦ l ∈ L ∧ l ∈ cyclotomicCoset n q (-a))
  if h : ∃ l ∈ L, l ∈ cyclotomicCoset n q (-a) then Classical.choose h else 0

/-- Defining equation for `ZMod.oppositeLeader`. -/
theorem oppositeLeader_def (n q : ℕ) (L : Finset (ZMod n)) (a : ZMod n) :
    oppositeLeader n q L a =
      let _ := Classical.decPred (fun l ↦ l ∈ L ∧ l ∈ cyclotomicCoset n q (-a))
      if h : ∃ l ∈ L, l ∈ cyclotomicCoset n q (-a) then Classical.choose h else 0 := by rfl

omit [NeZero n] in
include hL in
/-- `oppositeLeader n q L a` belongs to `L`. -/
theorem oppositeLeader_mem (a : ZMod n) : oppositeLeader n q L a ∈ L := by
  classical
  obtain ⟨l, hl, _⟩ := hL (-a)
  by_cases hex : ∃ l ∈ L, l ∈ cyclotomicCoset n q (-a)
  · simp only [oppositeLeader_def, hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).1
  · exact False.elim (hex ⟨l, hl⟩)

omit [NeZero n] in
include hL in
/-- `oppositeLeader n q L a` lies in `cyclotomicCoset n q (-a)`. -/
theorem oppositeLeader_mem_neg (a : ZMod n) :
    oppositeLeader n q L a ∈ cyclotomicCoset n q (-a) := by
  classical
  obtain ⟨l, hl, _⟩ := hL (-a)
  by_cases hex : ∃ l ∈ L, l ∈ cyclotomicCoset n q (-a)
  · simp only [oppositeLeader_def, hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).2
  · exact False.elim (hex ⟨l, hl⟩)

include hcop hL in
/-- `cyclotomicCoset n q (oppositeLeader n q L a) = cyclotomicCoset n q (-a)`. -/
theorem cyclotomicCoset_oppositeLeader (a : ZMod n) :
    cyclotomicCoset n q (oppositeLeader n q L a) = cyclotomicCoset n q (-a) :=
  cyclotomicCoset_eq_of_mem hcop (oppositeLeader_mem_neg hL a)

include hcop hL in
/-- On `L`, `oppositeLeader n q L` is an involution. -/
theorem oppositeLeader_oppositeLeader {l : ZMod n} (hl : l ∈ L) :
    oppositeLeader n q L (oppositeLeader n q L l) = l := by
  obtain ⟨l₀, _, huniq⟩ := hL (-oppositeLeader n q L l)
  have h1 : oppositeLeader n q L (oppositeLeader n q L l) = l₀ :=
    huniq _ ⟨oppositeLeader_mem hL _, oppositeLeader_mem_neg hL _⟩
  have hl_neg : l ∈ cyclotomicCoset n q (-oppositeLeader n q L l) := by
    have hmem := oppositeLeader_mem_neg hL l
    rw [cyclotomicCoset_neg, Finset.mem_image] at hmem
    obtain ⟨c, hc, hceq⟩ := hmem
    rw [← hceq, neg_neg, cyclotomicCoset_eq_of_mem hcop hc]
    exact self_mem_cyclotomicCoset n q l
  have h2 : l = l₀ := huniq l ⟨hl, hl_neg⟩
  exact h1.trans h2.symm

include hcop hL in
/-- For `l ∈ L`, `oppositeLeader n q L l = l` iff
`cyclotomicCoset n q l = cyclotomicCoset n q (-l)`. -/
theorem oppositeLeader_eq_self_iff {l : ZMod n} (hl : l ∈ L) :
    oppositeLeader n q L l = l ↔ cyclotomicCoset n q l = cyclotomicCoset n q (-l) := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [← cyclotomicCoset_oppositeLeader hcop hL l, heq]
  · obtain ⟨l₀, _, huniq⟩ := hL (-l)
    exact (huniq _ ⟨oppositeLeader_mem hL l, oppositeLeader_mem_neg hL l⟩).trans
      (huniq l ⟨hl, heq ▸ self_mem_cyclotomicCoset n q l⟩).symm

include hcop hL in
/-- For `l ∈ L`, `oppositeLeader n q L l ≠ l` iff
`Disjoint (cyclotomicCoset n q l) (cyclotomicCoset n q (-l))`. -/
theorem oppositeLeader_ne_self_iff_disjoint {l : ZMod n} (hl : l ∈ L) :
    oppositeLeader n q L l ≠ l ↔
      Disjoint (cyclotomicCoset n q l) (cyclotomicCoset n q (-l)) := by
  rw [ne_eq, oppositeLeader_eq_self_iff hcop hL hl]
  rcases cyclotomicCoset_eq_or_disjoint hcop l (-l) with heq | hdisj
  · exact ⟨fun h ↦ absurd heq h, fun hdisj ↦ absurd heq (fun h ↦ Finset.disjoint_left.mp hdisj
      (self_mem_cyclotomicCoset n q l) (h ▸ self_mem_cyclotomicCoset n q l))⟩
  · exact ⟨fun _ ↦ hdisj, fun _ heq' ↦ Finset.disjoint_left.mp hdisj
      (self_mem_cyclotomicCoset n q l) (heq' ▸ self_mem_cyclotomicCoset n q l)⟩

include hcop hL in
/-- In any transversal `L`, the number of coset leaders `l ∈ L` whose `q`-cyclotomic coset has
size `1` and is disjoint from its opposite coset `cyclotomicCoset n q (-l)` is always even (and
in particular can never equal `1`). -/
theorem even_card_filter_card_eq_one_and_disjoint :
    let _ := Classical.decPred
      (fun l : ZMod n ↦ (cyclotomicCoset n q l).card = 1 ∧
        Disjoint (cyclotomicCoset n q l) (cyclotomicCoset n q (-l)))
    Even (L.filter fun l ↦ (cyclotomicCoset n q l).card = 1 ∧
      Disjoint (cyclotomicCoset n q l) (cyclotomicCoset n q (-l))).card := by
  intro d_inst
  set S := L.filter fun l ↦ (cyclotomicCoset n q l).card = 1 ∧
    Disjoint (cyclotomicCoset n q l) (cyclotomicCoset n q (-l))
  have hmem_opp : ∀ l ∈ S, oppositeLeader n q L l ∈ S := by
    intro l hl
    rw [Finset.mem_filter] at hl ⊢
    rcases hl with ⟨hlL, hcard1, hdisj⟩
    refine ⟨oppositeLeader_mem hL l, ?_, ?_⟩
    · rw [cyclotomicCoset_oppositeLeader hcop hL l, card_cyclotomicCoset_neg, hcard1]
    · rw [cyclotomicCoset_oppositeLeader hcop hL l]
      have hneg_opp : cyclotomicCoset n q (-(oppositeLeader n q L l)) =
          cyclotomicCoset n q l := by
        rw [← cyclotomicCoset_oppositeLeader hcop hL (oppositeLeader n q L l),
          oppositeLeader_oppositeLeader hcop hL hlL]
      rw [hneg_opp]
      exact hdisj.symm
  have hne_opp : ∀ l ∈ S, oppositeLeader n q L l ≠ l := by
    intro l hl
    rw [Finset.mem_filter] at hl
    exact (oppositeLeader_ne_self_iff_disjoint hcop hL hl.1).mpr hl.2.2
  have hinv_opp : ∀ l ∈ S, oppositeLeader n q L (oppositeLeader n q L l) = l :=
    fun l hl ↦ oppositeLeader_oppositeLeader hcop hL (Finset.mem_filter.mp hl).1
  set S₁ := S.filter (fun l ↦ l.val < (oppositeLeader n q L l).val)
  set S₂ := S.filter (fun l ↦ (oppositeLeader n q L l).val < l.val)
  have hdisj_12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro l _ h1 h2
    omega
  have hunion_12 : S₁ ∪ S₂ = S := by
    ext l
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hl ↦ ?_⟩
    have hval_ne : l.val ≠ (oppositeLeader n q L l).val :=
      fun heq ↦ (hne_opp l hl).symm (ZMod.val_injective n heq)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact Or.inl ⟨hl, hlt⟩
    · exact Or.inr ⟨hl, hgt⟩
  have hcard_eq : S₁.card = S₂.card := by
    refine Finset.card_bij (fun l _ ↦ oppositeLeader n q L l) ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_filter] at hl ⊢
      exact ⟨hmem_opp l hl.1, by rw [hinv_opp l hl.1]; exact hl.2⟩
    · intro l₁ hl₁ l₂ hl₂ heq
      have h1 := hinv_opp l₁ (Finset.mem_filter.mp hl₁).1
      have h2 := hinv_opp l₂ (Finset.mem_filter.mp hl₂).1
      rw [← h1, heq, h2]
    · intro l₂ hl₂
      rw [Finset.mem_filter] at hl₂
      refine ⟨oppositeLeader n q L l₂, Finset.mem_filter.mpr ⟨hmem_opp l₂ hl₂.1, ?_⟩,
        hinv_opp l₂ hl₂.1⟩
      rw [hinv_opp l₂ hl₂.1]
      exact hl₂.2
  change Even S.card
  rw [← hunion_12, Finset.card_union_of_disjoint hdisj_12, ← hcard_eq, ← two_mul]
  exact even_two_mul S₁.card

end TransversalProperties

end CosetLeaders

end ZMod

/-! ### 4. Minimal Polynomial Factorization of $X^n - 1$ and Güneri's Zero-Trace Theorem -/

namespace FiniteField

section MinpolyAndFactorization

private lemma coprime_card_of_isPrimitiveRoot {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) :
    (Fintype.card F).Coprime n := by
  obtain ⟨p, _, ⟨s, hspos⟩, hp, hcard⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have hcharE : CharP E p := charP_of_injective_ringHom (algebraMap F E).injective p
  have hndvd : ¬ p ∣ n := by
    rintro ⟨k, rfl⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ NeZero.ne (p * k) (by simp [hk0])
    have hpow : (α ^ k - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← pow_mul, mul_comm k p, hα.pow_eq_one, sub_self]
    have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
    have hsub0 : α ^ k - 1 = 0 := by_contra fun hne ↦ pow_ne_zero p hne hpow
    exact hα.pow_ne_one_of_pos_of_lt hk_pos.ne' hk_lt (sub_eq_zero.mp hsub0)
  rw [hcard]
  exact (Nat.coprime_pow_left_iff hspos p n).mpr (hp.coprime_iff_not_dvd.mpr hndvd)

private lemma X_pow_sub_one_eq_prod_linear {E : Type*} [Field E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) : (X ^ n - 1 : E[X]) = ∏ z : ZMod n, (X - C (α ^ z.val)) := by
  have hmon : (∏ z : ZMod n, (X - C (α ^ z.val))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (∏ z : ZMod n, (X - C (α ^ z.val))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]
    simp
  obtain ⟨q, hq⟩ : (∏ z : ZMod n, (X - C (α ^ z.val))) ∣ (X ^ n - 1 : E[X]) := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
        ((ZMod.pow_val_injective hα).ne hab)))) fun z _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
      ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  have hXn_mon : (X ^ n - 1 : E[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : E) (NeZero.ne n)
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C,
      natDegree_mul hmon.ne_zero (fun h ↦ hXn_mon.ne_zero (by simpa [h] using hq)), hdeg] at hd
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [hXn_mon.leadingCoeff, leadingCoeff_mul, hmon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg,
    show C (q.coeff 0) = (1 : E[X]) by
      simpa [Polynomial.leadingCoeff, hq_deg] using congrArg C hq_lc,
    mul_one]

section RootOfUnity

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

omit [Fintype F] in
private lemma isIntegral_of_isPrimitiveRoot {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) : IsIntegral F α :=
  ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n), by
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, hα.pow_eq_one, sub_self]⟩

private lemma map_minpoly_pow_val_eq_prod_cyclotomicCoset_aux {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (a : ZMod n) :
    (minpoly F (α ^ a.val)).map (algebraMap F E) =
      ∏ s ∈ ZMod.cyclotomicCoset n (Fintype.card F) a, (X - C (α ^ s.val)) := by
  let K := IntermediateField.adjoin F ({α} : Set E)
  have _ : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
      exact isIntegral_of_isPrimitiveRoot hα
  have _ : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  let α₀ : K := ⟨α, IntermediateField.subset_adjoin F _ (Set.mem_singleton α)⟩
  have hα₀ : IsPrimitiveRoot α₀ n :=
    { pow_eq_one := Subtype.ext hα.pow_eq_one
      dvd_of_pow_eq_one := fun l hl ↦ hα.dvd_of_pow_eq_one l (congrArg Subtype.val hl) }
  have hmin : minpoly F (α ^ a.val) = minpoly F (α₀ ^ a.val) := by
    have hval : K.val (α₀ ^ a.val) = α ^ a.val := by simp [α₀]
    rw [← hval]
    exact minpoly.algHom_eq K.val Subtype.val_injective (α₀ ^ a.val)
  have hK := ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset F hα₀ a
  have hmap := congrArg (Polynomial.map K.val.toRingHom) hK
  have hcomp : K.val.toRingHom.comp (algebraMap F K) = algebraMap F E :=
    RingHom.ext fun c ↦ K.val.commutes c
  rw [Polynomial.map_map, hcomp, ← hmin, Polynomial.map_prod] at hmap
  refine hmap.trans (Finset.prod_congr rfl fun s _ ↦ ?_)
  simp [α₀]

/-- Over a finite field `F`, the degree of `minpoly F (α ^ a.val)` for a primitive `n`-th root
of unity `α` equals the cardinality of the `Fintype.card F`-cyclotomic coset of `a` modulo `n`.
-/
theorem natDegree_minpoly_pow_val {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (a : ZMod n) :
    (minpoly F (α ^ a.val)).natDegree = (ZMod.cyclotomicCoset n (Fintype.card F) a).card := by
  have hdeg := congrArg Polynomial.natDegree
    (map_minpoly_pow_val_eq_prod_cyclotomicCoset_aux (F := F) hα a)
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)] at hdeg
  simp_rw [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hdeg
  exact hdeg

/-- Two powers `α ^ a.val` and `α ^ b.val` of a primitive `n`-th root of unity have the same
minimal polynomial over `F` if and only if `a ∈ ZMod.cyclotomicCoset n (Fintype.card F) b`. -/
theorem minpoly_pow_val_eq_iff {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {a b : ZMod n} :
    minpoly F (α ^ a.val) = minpoly F (α ^ b.val) ↔
      a ∈ ZMod.cyclotomicCoset n (Fintype.card F) b := by
  let K := IntermediateField.adjoin F ({α} : Set E)
  have _ : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
      exact isIntegral_of_isPrimitiveRoot hα
  have _ : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  let α₀ : K := ⟨α, IntermediateField.subset_adjoin F _ (Set.mem_singleton α)⟩
  have hα₀ : IsPrimitiveRoot α₀ n :=
    { pow_eq_one := Subtype.ext hα.pow_eq_one
      dvd_of_pow_eq_one := fun l hl ↦ hα.dvd_of_pow_eq_one l (congrArg Subtype.val hl) }
  have ha : minpoly F (α ^ a.val) = minpoly F (α₀ ^ a.val) := by
    have hval : K.val (α₀ ^ a.val) = α ^ a.val := by simp [α₀]
    rw [← hval]
    exact minpoly.algHom_eq K.val Subtype.val_injective (α₀ ^ a.val)
  have hb : minpoly F (α ^ b.val) = minpoly F (α₀ ^ b.val) := by
    have hval : K.val (α₀ ^ b.val) = α ^ b.val := by simp [α₀]
    rw [← hval]
    exact minpoly.algHom_eq K.val Subtype.val_injective (α₀ ^ b.val)
  rw [ha, hb]
  exact ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset F hα₀

omit [Fintype F] in
/-- The normalized reciprocal of `minpoly F (α ^ a.val)` is `minpoly F (α ^ (-a).val)`. -/
theorem reciprocal_minpoly_pow {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (a : ZMod n) :
    (minpoly F (α ^ a.val)).reciprocal = minpoly F (α ^ (-a).val) := by
  have hne : α ^ a.val ≠ 0 := pow_ne_zero _ (hα.ne_zero (NeZero.ne n))
  have hint : IsIntegral F (α ^ a.val) :=
    ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n), by
      rw [eval₂_sub, eval₂_X_pow, eval₂_one, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one,
        one_pow, sub_self]⟩
  rw [← minpoly_inv_eq_reciprocal hne hint]
  congr 1
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add, ← Nat.div_add_mod (a.val + (-a).val) n, pow_add, pow_mul, hα.pow_eq_one, one_pow,
    one_mul]
  have hdvd : n ∣ a.val + (-a).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp
  rw [Nat.mod_eq_zero_of_dvd hdvd, pow_zero]

/-- `minpoly F (α ^ a.val)` is normalized self-reciprocal if and only if
`ZMod.cyclotomicCoset n (Fintype.card F) a = ZMod.cyclotomicCoset n (Fintype.card F) (-a)`. -/
theorem isNormSelfReciprocal_minpoly_pow_iff {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (a : ZMod n) :
    (minpoly F (α ^ a.val)).IsNormSelfReciprocal ↔
      ZMod.cyclotomicCoset n (Fintype.card F) a =
        ZMod.cyclotomicCoset n (Fintype.card F) (-a) := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  have hne : α ^ a.val ≠ 0 := pow_ne_zero _ (hα.ne_zero (NeZero.ne n))
  have hint : IsIntegral F (α ^ a.val) :=
    ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n), by
      rw [eval₂_sub, eval₂_X_pow, eval₂_one, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one,
        one_pow, sub_self]⟩
  have hc0 : (minpoly F (α ^ a.val)).coeff 0 ≠ 0 :=
    (minpoly.isUnit_coeff_zero_units (u := Units.mk0 (α ^ a.val) hne) hint).ne_zero
  rw [Polynomial.isNormSelfReciprocal_iff, and_iff_right hc0, reciprocal_minpoly_pow hα a,
    minpoly_pow_val_eq_iff hα, eq_comm, ZMod.cyclotomicCoset_eq_iff_mem hcop]

/-- Factorization of `X ^ n - 1` into monic irreducible minimal polynomials over `F` indexed by
any complete transversal `L` of the `q`-cyclotomic cosets modulo `n`. -/
theorem X_pow_sub_one_eq_prod_minpoly {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L) :
    (X ^ n - 1 : F[X]) = ∏ l ∈ L, minpoly F (α ^ l.val) := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    X_pow_sub_one_eq_prod_linear hα, Polynomial.map_prod]
  simp_rw [map_minpoly_pow_val_eq_prod_cyclotomicCoset_aux hα]
  rw [← Finset.prod_biUnion (ZMod.IsCyclotomicTransversal.pairwiseDisjoint hcop hL),
    ZMod.IsCyclotomicTransversal.biUnion_eq_univ hcop hL]

end RootOfUnity

section ZeroTrace

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

private lemma coprime_pow_sub_one (q m : ℕ) (hq : 1 < q) (hm : 0 < m) :
    q.Coprime (q ^ m - 1) := by
  refine Nat.coprime_of_dvd fun p hp hdvd_q hdvd_sub ↦ ?_
  have hdvd_pow : p ∣ q ^ m := dvd_pow hdvd_q hm.ne'
  have hle : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hdvd_one : p ∣ 1 := by
    have hsub := Nat.dvd_sub hdvd_pow hdvd_sub
    simpa [Nat.sub_sub_self hle] using hsub
  exact hp.not_dvd_one hdvd_one

private lemma algebraMap_frobeniusPow_trace_eq {d : ℕ} (hd : d ∣ Module.finrank F E) (z : E) :
    (IntermediateField.frobeniusPow F E d).val
        (Algebra.trace (IntermediateField.frobeniusPow F E d) E z) =
      ∑ u ∈ Finset.range (Module.finrank F E / d), z ^ (Fintype.card F ^ (d * u)) := by
  let _ := Fintype.ofFinite (IntermediateField.frobeniusPow F E d)
  let _ := Fintype.ofFinite E
  have hcardK : Nat.card (IntermediateField.frobeniusPow F E d) = Nat.card F ^ d :=
    IntermediateField.natCard_frobeniusPow_of_dvd hd
  have hrank :
      Module.finrank (IntermediateField.frobeniusPow F E d) E = Module.finrank F E / d := by
    have hmul := Module.finrank_mul_finrank F (IntermediateField.frobeniusPow F E d) E
    rw [IntermediateField.finrank_frobeniusPow_of_dvd hd] at hmul
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd Module.finrank_pos
    exact Nat.eq_div_of_mul_eq_right hd_pos.ne' hmul
  change algebraMap (IntermediateField.frobeniusPow F E d) E
      (Algebra.trace (IntermediateField.frobeniusPow F E d) E z) = _
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hrank, ← Nat.card_eq_fintype_card, hcardK]
  simp_rw [Nat.card_eq_fintype_card, ← pow_mul]

omit [Fintype F] [Finite E] in
private lemma sum_pow_natCard_pow {ι : Type*} [Finite F] (s : Finset ι) (f : ι → E) (r : ℕ) :
    (∑ i ∈ s, f i) ^ (Nat.card F ^ r) = ∑ i ∈ s, f i ^ (Nat.card F ^ r) := by
  let _ := Fintype.ofFinite F
  have h := map_sum ((FiniteField.frobeniusAlgHom F E) ^ r) f s
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply] at h
  simp_rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply] at h
  exact h

/-- **Güneri's Zero-Trace Theorem (general form)**: for a finite field extension `E / F` of
degree `m = Module.finrank F E` with `q = Fintype.card F`, `n = q ^ m - 1`, and positive integers
`k₁, …, kₜ` in pairwise disjoint `q`-cyclotomic cosets modulo `n` of cardinalities `δⱼ = |B_{kⱼ}|`,
we have `Algebra.trace F E (∑ j, λⱼ x ^ kⱼ) = 0` for all `x : E` if and only if
`Algebra.trace (IntermediateField.frobeniusPow F E δⱼ) E λⱼ = 0` for all `j`. -/
theorem forall_trace_mul_pow_eq_zero_iff {t : ℕ} (k : Fin t → ℕ) (hk : ∀ j, 0 < k j)
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint
        (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) (k j₁))
        (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) (k j₂)))
    (lam : Fin t → E) :
    (∀ x : E, Algebra.trace F E (∑ j : Fin t, lam j * x ^ k j) = 0) ↔
      ∀ j : Fin t,
        Algebra.trace
          (IntermediateField.frobeniusPow F E
            (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1)
              (Fintype.card F) (k j)).card)
          E (lam j) = 0 := by
  classical
  let _ := Fintype.ofFinite E
  set q : ℕ := Fintype.card F
  set m : ℕ := Module.finrank F E
  set qm : ℕ := q ^ m
  set n : ℕ := qm - 1
  have hq : 1 < q := Fintype.one_lt_card
  have hm : 0 < m := Module.finrank_pos
  have hqm : 1 < qm := one_lt_pow₀ hq hm.ne'
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hqm
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hcop : q.Coprime n := coprime_pow_sub_one q m hq hm
  have hcardE : Fintype.card E = qm := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E),
      Nat.card_eq_fintype_card]
  have hmod_qm : qm ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hadd : (qm : ZMod n) = ((1 + n : ℕ) : ZMod n) := congrArg Nat.cast (by omega)
    rw [hadd]
    push_cast
    simp
  set d : Fin t → ℕ := fun j ↦ (ZMod.cyclotomicCoset n q (k j)).card
  have hd_pos : ∀ j, 0 < d j := fun j ↦ ZMod.card_cyclotomicCoset_pos n q (k j)
  have hd_dvd : ∀ j, d j ∣ m :=
    fun j ↦ ZMod.card_cyclotomicCoset_dvd_of_pow_mod hcop (k j) hm hmod_qm
  let exp : (j : Fin t) → Fin (d j) → ℕ := fun j s ↦
    let z : ZMod n := (k j : ZMod n) * (q : ZMod n) ^ (s : ℕ)
    if z.val = 0 then n else z.val
  have hexp_pos : ∀ j s, 0 < exp j s := fun j s ↦ by
    dsimp only [exp]
    split_ifs with h0
    · exact hn_pos
    · exact Nat.pos_of_ne_zero h0
  have hexp_le : ∀ j s, exp j s ≤ n := fun j s ↦ by
    dsimp only [exp]
    split_ifs
    · exact le_rfl
    · exact le_of_lt (ZMod.val_lt _)
  have hexp_cast : ∀ j s, (exp j s : ZMod n) = (k j : ZMod n) * (q : ZMod n) ^ (s : ℕ) :=
    fun j s ↦ by
      dsimp only [exp]
      split_ifs with h0
      · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val ((k j : ZMod n) * (q : ZMod n) ^ (s : ℕ)),
          h0, Nat.cast_zero]
      · exact ZMod.natCast_zmod_val _
  have hexp_inj : Function.Injective (fun p : (j : Fin t) × Fin (d j) ↦ exp p.1 p.2) := by
    rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ heq
    dsimp only at heq
    have hcast : (k j₁ : ZMod n) * (q : ZMod n) ^ (s₁ : ℕ) =
        (k j₂ : ZMod n) * (q : ZMod n) ^ (s₂ : ℕ) := by
      rw [← hexp_cast j₁ s₁, ← hexp_cast j₂ s₂, heq]
    by_cases hj : j₁ = j₂
    · subst hj
      have hbij := (ZMod.cyclotomicCosetEquiv hcop (k j₁)).injective
      have hs : s₁ = s₂ := hbij (Subtype.ext hcast)
      rw [hs]
    · exfalso
      have h1 : (k j₁ : ZMod n) * (q : ZMod n) ^ (s₁ : ℕ) ∈ ZMod.cyclotomicCoset n q (k j₁) :=
        ZMod.mem_cyclotomicCoset.mpr ⟨s₁, rfl⟩
      have h2 : (k j₁ : ZMod n) * (q : ZMod n) ^ (s₁ : ℕ) ∈ ZMod.cyclotomicCoset n q (k j₂) := by
        rw [hcast]
        exact ZMod.mem_cyclotomicCoset.mpr ⟨s₂, rfl⟩
      exact Finset.disjoint_left.mp (hdisj hj) h1 h2
  have hpow_step : ∀ (j : Fin t) (s : Fin (d j)) (u : ℕ) (x : E),
      x ^ (k j * q ^ ((s : ℕ) + d j * u)) = x ^ exp j s := by
    intro j s u x
    by_cases hx0 : x = 0
    · subst hx0
      have hne1 : k j * q ^ ((s : ℕ) + d j * u) ≠ 0 :=
        mul_ne_zero (hk j).ne' (pow_ne_zero _ (by omega))
      rw [zero_pow hne1, zero_pow (hexp_pos j s).ne']
    · have hxn : x ^ n = 1 := by
        have h1 := FiniteField.pow_card_sub_one_eq_one x hx0
        rwa [hcardE] at h1
      have hmod : k j * q ^ ((s : ℕ) + d j * u) ≡ exp j s [MOD n] := by
        rw [← ZMod.natCast_eq_natCast_iff, hexp_cast j s]
        push_cast
        have hstep_u : ∀ v : ℕ,
            (k j : ZMod n) * (q : ZMod n) ^ ((s : ℕ) + d j * v) =
              (k j : ZMod n) * (q : ZMod n) ^ (s : ℕ) := fun v ↦ by
          induction v with
          | zero => simp
          | succ v ih =>
            rw [mul_add, mul_one, ← add_assoc, pow_add, ← mul_assoc, ih]
            change (k j : ZMod n) * (q : ZMod n) ^ (s : ℕ) *
              (q : ZMod n) ^ (ZMod.cyclotomicCoset n q (k j)).card =
              (k j : ZMod n) * (q : ZMod n) ^ (s : ℕ)
            rw [mul_right_comm, ZMod.pow_card_cyclotomicCoset hcop (k j)]
        exact hstep_u u
      rw [← Nat.div_add_mod (k j * q ^ ((s : ℕ) + d j * u)) n, pow_add, pow_mul, hxn, one_pow,
        one_mul]
      conv_rhs => rw [← Nat.div_add_mod (exp j s) n, pow_add, pow_mul, hxn, one_pow, one_mul]
      rw [hmod]
  let P : E[X] := ∑ j : Fin t, ∑ s : Fin (d j),
    C (((IntermediateField.frobeniusPow F E (d j)).val
      (Algebra.trace (IntermediateField.frobeniusPow F E (d j)) E (lam j))) ^ (q ^ (s : ℕ))) *
      X ^ exp j s
  have hP_eval : ∀ x : E,
      algebraMap F E (Algebra.trace F E (∑ j : Fin t, lam j * x ^ k j)) = P.eval x := by
    intro x
    rw [FiniteField.algebraMap_trace_eq_sum_pow]
    simp_rw [sum_pow_natCard_pow, Nat.card_eq_fintype_card]
    dsimp only [P]
    rw [Finset.sum_comm (s := Finset.range m), Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : ∑ r ∈ Finset.range m, (lam j * x ^ k j) ^ (q ^ r) =
        ∑ s ∈ Finset.range (d j), ∑ u ∈ Finset.range (m / d j),
          (lam j * x ^ k j) ^ (q ^ (s + d j * u)) := by
      let e : Fin (d j) × Fin (m / d j) ≃ Fin m :=
        { toFun := fun ⟨s, u⟩ ↦ ⟨(s : ℕ) + d j * (u : ℕ), by
            have hs := s.isLt
            have hu := u.isLt
            have hmul : d j * (m / d j) = m := Nat.mul_div_cancel' (hd_dvd j)
            nlinarith⟩
          invFun := fun r ↦ ⟨⟨r % d j, Nat.mod_lt r (hd_pos j)⟩,
            ⟨r / d j, Nat.div_lt_of_lt_mul
              (by rw [Nat.mul_div_cancel' (hd_dvd j)]; exact r.isLt)⟩⟩
          left_inv := fun ⟨s, u⟩ ↦ by
            ext
            · dsimp
              rw [add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt s.isLt]
            · dsimp
              rw [add_comm, Nat.mul_add_div (hd_pos j), Nat.div_eq_of_lt s.isLt, add_zero]
          right_inv := fun r ↦ by
            ext
            dsimp
            exact Nat.mod_add_div r (d j) }
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [← Fin.sum_univ_eq_sum_range]
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv e _ _ fun ⟨s, u⟩ ↦ rfl).symm
    rw [hsplit, ← Fin.sum_univ_eq_sum_range, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, algebraMap_frobeniusPow_trace_eq (hd_dvd j) (lam j)]
    dsimp only [q]
    rw [← Nat.card_eq_fintype_card (α := F), sum_pow_natCard_pow,
      Nat.card_eq_fintype_card, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, hpow_step j s u x, ← pow_add, add_comm ((s : ℕ)) (d j * u)]
  have hP_deg : P.degree < (Fintype.card E : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro deg hdeg
    dsimp only [P]
    simp_rw [finsetSum_coeff, coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun heq ↦ ?_
    have hle := hexp_le j s
    omega
  have hP_iff : (∀ x : E, P.eval x = 0) ↔ P = 0 := by
    refine ⟨fun hall ↦ by_contra fun hP0 ↦ ?_, fun h0 x ↦ by rw [h0, eval_zero]⟩
    have hsub : (Finset.univ : Finset E) ⊆ P.roots.toFinset := fun x _ ↦
      Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr (hall x))
    have hcard_le : Fintype.card E ≤ P.roots.card :=
      (Finset.card_univ (α := E)).symm.trans_le
        ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots))
    have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    have hnat_lt : P.natDegree < Fintype.card E :=
      (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hP_deg
    omega
  constructor
  · intro hall
    have hP0 : P = 0 := hP_iff.mp fun x ↦ by
      rw [← hP_eval x, hall x, map_zero]
    intro j
    have hcoeff0 : P.coeff (exp j ⟨0, hd_pos j⟩) = 0 := by rw [hP0, coeff_zero]
    have hval_eq : P.coeff (exp j ⟨0, hd_pos j⟩) =
        (IntermediateField.frobeniusPow F E (d j)).val
          (Algebra.trace (IntermediateField.frobeniusPow F E (d j)) E (lam j)) := by
      dsimp only [P]
      simp_rw [finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single ⟨0, hd_pos j⟩]
        · simp
        · intro s _ hs0
          refine ite_eq_right fun h ↦ ?_
          have hpair : (⟨j, ⟨0, hd_pos j⟩⟩ : (j : Fin t) × Fin (d j)) = ⟨j, s⟩ :=
            @hexp_inj ⟨j, ⟨0, hd_pos j⟩⟩ ⟨j, s⟩ h
          cases hpair
          exact hs0 rfl
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ ?_
        have hfst : j' = j :=
          (congrArg Sigma.fst (@hexp_inj ⟨j, ⟨0, hd_pos j⟩⟩ ⟨j', s⟩ h)).symm
        exact hj' hfst
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hval_eq] at hcoeff0
    exact (IntermediateField.frobeniusPow F E (d j)).val.injective
      (hcoeff0.trans (map_zero _).symm)
  · intro htr x
    apply (algebraMap F E).injective
    rw [map_zero, hP_eval x]
    have hP0 : P = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      rw [htr j, map_zero, zero_pow (pow_ne_zero _ (by omega)), map_zero, zero_mul]
    rw [hP0, eval_zero]

/-- **Güneri's Zero-Trace Theorem (nonzero-scalar form)**: when `λⱼ ≠ 0` for every `j`,
`Algebra.trace F E (∑ j, λⱼ x ^ kⱼ) = 0` for all `x : E` if and only if
`|B_{kⱼ}| < Module.finrank F E` and
`Algebra.trace (IntermediateField.frobeniusPow F E |B_{kⱼ}|) E λⱼ = 0` for all `j`. -/
theorem forall_trace_mul_pow_eq_zero_iff_of_ne_zero {t : ℕ} (k : Fin t → ℕ) (hk : ∀ j, 0 < k j)
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint
        (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) (k j₁))
        (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) (k j₂)))
    (lam : Fin t → E) (hlam : ∀ j, lam j ≠ 0) :
    (∀ x : E, Algebra.trace F E (∑ j : Fin t, lam j * x ^ k j) = 0) ↔
      ∀ j : Fin t,
        (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1)
          (Fintype.card F) (k j)).card < Module.finrank F E ∧
        Algebra.trace
          (IntermediateField.frobeniusPow F E
            (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1)
              (Fintype.card F) (k j)).card)
          E (lam j) = 0 := by
  rw [forall_trace_mul_pow_eq_zero_iff k hk hdisj lam]
  refine forall_congr' fun j ↦ ⟨fun htr ↦ ⟨?_, htr⟩, fun h ↦ h.2⟩
  set q := Fintype.card F
  set m := Module.finrank F E
  set qm := q ^ m
  set n := qm - 1
  have hq : 1 < q := Fintype.one_lt_card
  have hm : 0 < m := Module.finrank_pos
  have hqm : 1 < qm := one_lt_pow₀ hq hm.ne'
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hqm
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hcop : q.Coprime n := coprime_pow_sub_one q m hq hm
  have hmod_qm : qm ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hadd : (qm : ZMod n) = ((1 + n : ℕ) : ZMod n) := congrArg Nat.cast (by omega)
    rw [hadd]
    push_cast
    simp
  set d := (ZMod.cyclotomicCoset n q (k j)).card
  have hd_dvd : d ∣ m := ZMod.card_cyclotomicCoset_dvd_of_pow_mod hcop (k j) hm hmod_qm
  have hd_le : d ≤ m := Nat.le_of_dvd hm hd_dvd
  refine lt_of_le_of_ne hd_le fun hdm ↦ hlam j ?_
  have hval := algebraMap_frobeniusPow_trace_eq (F := F) (E := E) hd_dvd (lam j)
  rw [htr, map_zero, hdm, Nat.div_self hm, Finset.sum_range_one, mul_zero, pow_zero,
    pow_one] at hval
  exact hval.symm

/-- Positive zero-trace witness over `ZMod 2` in `GaloisField 2 2`: for the exponent `k = 3`
(whose `2`-cyclotomic coset modulo `2 ^ 2 - 1 = 3` is `{0}` of cardinality `1 < 2`), there exists
a nonzero scalar `lam : GaloisField 2 2` such that
`Algebra.trace (ZMod 2) (GaloisField 2 2) (lam * x ^ 3) = 0` for all `x : GaloisField 2 2`. -/
theorem exists_ne_zero_forall_trace_mul_pow_eq_zero_galoisField_two_two :
    ∃ lam : GaloisField 2 2, lam ≠ 0 ∧
      ∀ x : GaloisField 2 2, Algebra.trace (ZMod 2) (GaloisField 2 2) (lam * x ^ 3) = 0 := by
  obtain ⟨lam, hne, htr⟩ := FiniteField.exists_trace_eq_zero_ne_zero_galoisField_two_two
  refine ⟨lam, hne, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp
  · have hx3 : x ^ 3 = 1 := by
      let _ := Fintype.ofFinite (GaloisField 2 2)
      have hcard : Fintype.card (GaloisField 2 2) = 4 := by
        rw [← Nat.card_eq_fintype_card]
        exact GaloisField.card 2 2 two_ne_zero
      have h1 := FiniteField.pow_card_sub_one_eq_one x hx
      rwa [hcard] at h1
    rw [hx3, mul_one, htr]

/-- Negative zero-trace witness over `ZMod 2` in `GaloisField 2 2`: for the exponent `k = 1`
(whose `2`-cyclotomic coset modulo `3` is `{1, 2}` of cardinality `2 = [𝔽₄ : 𝔽₂]`), no nonzero
scalar `lam : GaloisField 2 2` can make `Algebra.trace (ZMod 2) (GaloisField 2 2) (lam * x) = 0`
for all `x : GaloisField 2 2`. -/
theorem not_forall_trace_mul_pow_eq_zero_of_ne_zero_galoisField_two_two
    {lam : GaloisField 2 2} (hlam : lam ≠ 0) :
    ∃ x : GaloisField 2 2, Algebra.trace (ZMod 2) (GaloisField 2 2) (lam * x ^ 1) ≠ 0 := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  by_contra h
  push Not at h
  have htr := (forall_trace_mul_pow_eq_zero_iff_of_ne_zero
    (F := ZMod 2) (E := GaloisField 2 2) (t := 1) (fun _ ↦ 1) (fun _ ↦ Nat.one_pos)
    (fun i j hij ↦ absurd (Fin.ext (by omega)) hij) (fun _ ↦ lam) (fun _ ↦ hlam)).mp
    (fun x ↦ by simpa using h x) 0
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hm : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  have hcop : (2 : ℕ).Coprime 3 := by decide
  have hdvd : (ZMod.cyclotomicCoset 3 2 1).card ∣ 2 :=
    ZMod.card_cyclotomicCoset_dvd_of_pow_mod hcop 1 (by decide) (by decide : 2 ^ 2 ≡ 1 [MOD 3])
  have hpos : 0 < (ZMod.cyclotomicCoset 3 2 1).card := ZMod.card_cyclotomicCoset_pos 3 2 1
  have hne1 : (ZMod.cyclotomicCoset 3 2 1).card ≠ 1 := by
    intro h1
    have hpow := ZMod.pow_card_cyclotomicCoset hcop 1
    rw [h1, one_mul, pow_one] at hpow
    exact absurd hpow (by decide)
  have hcard : (ZMod.cyclotomicCoset (2 ^ 2 - 1) 2 1).card = 2 := by
    change (ZMod.cyclotomicCoset 3 2 1).card = 2
    have hle : (ZMod.cyclotomicCoset 3 2 1).card ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  rw [hq, hm, Nat.cast_one] at htr
  rw [hcard] at htr
  omega

end ZeroTrace

end MinpolyAndFactorization

end FiniteField
