/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.RingTheory.PowerSeries.DFinite
public import TauCeti.RingTheory.PowerSeries.Cartier

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Integer D-Finite Series, Algebraic-Substitution Closure, Extractions, and Mod-2 Complexity

This module extends `PaperLib.RingTheory.PowerSeries.DFinite` with closure properties of
D-finite formal power series and the Garrabrant–Pak modulo-2 subword complexity obstruction,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integer-coefficient D-finiteness (`PowerSeries.IsIntDFinite`)**: a formal power series
   `f : ℤ⟦X⟧` satisfies a backward polynomial recurrence `∑ i, pᵢ(n) * [X^{n - i}] f = 0` for
   all `n ≥ k` with `p₀ ≠ 0`. Reversing indices and clearing rational denominators shows that
   `IsIntDFinite f` is equivalent to `IsDFinite ℚ (map (Int.castRingHom ℚ) f)`.
2. **Stanley's algebraic-substitution closure**: over fields `k → K` with `[CharZero k]`, if
   `f : K⟦X⟧` is D-finite over `k` and `A : K⟦X⟧` is algebraic over `k[X]` with zero constant
   coefficient, then `f.subst A` is D-finite over `k`. Consequently, `IsIntDFinite` is closed
   under algebraic series, ring operations, integer scalar multiplication, polynomials, and
   substitution by algebraic integer series with zero constant term.
3. **Arithmetic-progression extractions (`PowerSeries.cartier`)**: over a characteristic-zero base
   field `k`, D-finiteness (and hence `IsIntDFinite`) is preserved by shifts (`cartier _ 1 r`),
   even and odd bisections (`cartier _ 2 0`, `cartier _ 2 1`), and extraction along any progression
   `n ↦ 2^m * n + r` (`cartier _ (2 ^ m) r`).
4. **Garrabrant–Pak mod-2 subword complexity bound**: if `f : ℤ⟦X⟧` is integer D-finite, then its
   modulo-2 coefficient word `w(n) = ([X^n] f : ZMod 2)` satisfies
   `oneSidedComplexity w L ≤ P * 2 ^ (L - (L - k) / P)` for some `k` and `P > 0`, whence
   `oneSidedComplexity w n / 2 ^ n → 0`. In particular, any integer series whose mod-2 coefficient
   sequence has full complexity `2 ^ n` is not D-finite.
5. **Examples**: `geomInt = ∑ Xⁿ` is integer D-finite, fixed by `PowerSeries.cartier ℤ 2 0`, and
   has mod-2 complexity identically `1`; `superExpInt = ∑ 2^(n²) Xⁿ` is not integer D-finite.

## Main definitions

* `PowerSeries.IsIntDFinite`: predicate asserting that an integer formal power series satisfies
  a nontrivial backward polynomial recurrence over `ℤ`.
* `PowerSeries.geomInt`: the integer geometric series `∑_{n ≥ 0} Xⁿ : ℤ⟦X⟧`.
* `PowerSeries.superExpInt`: the super-exponential integer series `∑_{n ≥ 0} 2^(n²) Xⁿ : ℤ⟦X⟧`.

## Main results

* `PowerSeries.isIntDFinite_def`, `PowerSeries.isIntDFinite_iff`,
  `PowerSeries.isIntDFinite_iff_isDFinite_rat`: equivalence of integer D-finiteness and rational
  D-finiteness.
* `PowerSeries.isDFinite_subst_of_isAlgebraic`, `PowerSeries.IsIntDFinite.of_isAlgebraic`,
  `PowerSeries.IsIntDFinite.add`, `PowerSeries.IsIntDFinite.neg`, `PowerSeries.IsIntDFinite.sub`,
  `PowerSeries.IsIntDFinite.smul`, `PowerSeries.IsIntDFinite.mul`,
  `PowerSeries.IsIntDFinite.polynomial`, `PowerSeries.IsIntDFinite.zero`,
  `PowerSeries.IsIntDFinite.one`, `PowerSeries.IsIntDFinite.subst_of_isAlgebraic`: Stanley's
  algebraic-substitution closure and ring/algebraic closure for `IsIntDFinite`.
* `PowerSeries.IsDFinite.cartier_one`, `PowerSeries.IsDFinite.cartier_two_zero`,
  `PowerSeries.IsDFinite.cartier_two_one`, `PowerSeries.IsDFinite.cartier_two_pow`,
  `PowerSeries.IsIntDFinite.cartier_two_zero`, `PowerSeries.IsIntDFinite.cartier_two_one`,
  `PowerSeries.IsIntDFinite.cartier_two_pow`: D-finiteness preservation under shifts, bisections,
  and `2^m`-progression Cartier extractions.
* `PowerSeries.oneSidedComplexity_modTwo_le_of_isIntDFinite`,
  `PowerSeries.tendsto_oneSidedComplexity_modTwo_div_two_pow_zero`,
  `PowerSeries.not_isIntDFinite_of_oneSidedComplexity_modTwo_eq_two_pow`: Garrabrant–Pak
  modulo-2 subword complexity bound and `o(2^n)` non-holonomicity criterion.
* `PowerSeries.geomInt_def`, `PowerSeries.coeff_geomInt`, `PowerSeries.isIntDFinite_geomInt`,
  `PowerSeries.cartier_two_zero_geomInt`, `PowerSeries.oneSidedComplexity_modTwo_geomInt`,
  `PowerSeries.superExpInt_def`, `PowerSeries.coeff_superExpInt`,
  `PowerSeries.map_superExpInt_rat`, `PowerSeries.not_isIntDFinite_superExpInt`: geometric and
  super-exponential integer series examples.

## References

* R. P. Stanley, *Differentiably Finite Power Series*, European Journal of Combinatorics **1**
  (1980), 175–188, doi:10.1016/s0195-6698(80)80051-5.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  doi:10.1017/cbo9780511609589.
* M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer, Vienna, 2011,
  doi:10.1007/978-3-7091-0445-3.
* Corentin Bodart, *A virtually nilpotent group whose Green series is not D-finite*,
  arXiv:2409.13395 (2024) (source licensed under CC BY 4.0).

## Tags

power series, D-finite, P-recursive, algebraic substitution, bisection, subword complexity
-/

public section

open scoped Polynomial PowerSeries LaurentSeries
open Filter

namespace PowerSeries

/-! ### Part 1: Integer-coefficient D-finiteness and equivalence with `IsDFinite ℚ` -/

section IntDFinite

/-- An integer formal power series `f : ℤ⟦X⟧` is *integer D-finite* if its coefficients satisfy a
nontrivial backward polynomial recurrence `∑ i ≤ k, pᵢ(n) * [X^{n - i}] f = 0` for all `n ≥ k`,
with integer polynomials `pᵢ ∈ ℤ[X]` and `p₀ ≠ 0`. -/
@[expose] def IsIntDFinite (f : ℤ⟦X⟧) : Prop :=
  ∃ (k : ℕ) (p : Fin (k + 1) → ℤ[X]), p 0 ≠ 0 ∧
    ∀ n : ℕ, k ≤ n → ∑ i : Fin (k + 1), (p i).eval (n : ℤ) * coeff (n - (i : ℕ)) f = 0

/-- Unfolding equality for `PowerSeries.IsIntDFinite`. -/
theorem isIntDFinite_def (f : ℤ⟦X⟧) :
    IsIntDFinite f = ∃ (k : ℕ) (p : Fin (k + 1) → ℤ[X]), p 0 ≠ 0 ∧
      ∀ n : ℕ, k ≤ n → ∑ i : Fin (k + 1), (p i).eval (n : ℤ) * coeff (n - (i : ℕ)) f = 0 :=
  rfl

/-- Unfolding equivalence for `PowerSeries.IsIntDFinite`. -/
theorem isIntDFinite_iff {f : ℤ⟦X⟧} :
    IsIntDFinite f ↔ ∃ (k : ℕ) (p : Fin (k + 1) → ℤ[X]), p 0 ≠ 0 ∧
      ∀ n : ℕ, k ≤ n → ∑ i : Fin (k + 1), (p i).eval (n : ℤ) * coeff (n - (i : ℕ)) f = 0 :=
  Iff.rfl

private theorem exists_clear_denom_poly_family {k : ℕ} (r : Fin (k + 1) → ℚ[X]) :
    ∃ (D : ℕ) (p : Fin (k + 1) → ℤ[X]), 0 < D ∧
      ∀ i : Fin (k + 1), (p i).map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * r i := by
  classical
  let D : ℕ := ∏ i : Fin (k + 1), ∏ d ∈ (r i).support, ((r i).coeff d).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun d _ ↦ Rat.den_pos ((r i).coeff d)
  let c : Fin (k + 1) → ℕ → ℤ := fun i d ↦
    ((D / ((r i).coeff d).den : ℕ) : ℤ) * ((r i).coeff d).num
  let p : Fin (k + 1) → ℤ[X] := fun i ↦
    ∑ d ∈ (r i).support, Polynomial.monomial d (c i d)
  refine ⟨D, p, hD_pos, fun i ↦ ?_⟩
  ext d
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  by_cases hd : d ∈ (r i).support
  · rw [Finset.sum_eq_single d (fun _ _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hd h)]
    simp only [↓reduceIte]
    have hdvd_i : ((r i).coeff d).den ∣ ∏ e ∈ (r i).support, ((r i).coeff e).den :=
      Finset.dvd_prod_of_mem _ hd
    have hdvd : ((r i).coeff d).den ∣ D :=
      hdvd_i.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hden_ne : (((r i).coeff d).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
    simp only [c, eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
    rw [div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]
  · rw [Finset.sum_eq_zero fun e he ↦ by simp [show d ≠ e from fun h ↦ hd (h ▸ he)],
      Polynomial.notMem_support_iff.mp hd, map_zero, mul_zero]

/-- An integer formal power series `f : ℤ⟦X⟧` is integer D-finite if and only if its image in
`ℚ⟦X⟧` is D-finite over `ℚ`. -/
theorem isIntDFinite_iff_isDFinite_rat (f : ℤ⟦X⟧) :
    IsIntDFinite f ↔ IsDFinite ℚ (map (Int.castRingHom ℚ) f) := by
  rw [isIntDFinite_iff, isDFinite_iff_isPRecursive, TauCeti.isPRecursive_iff]
  constructor
  · -- Step 1: Reverse and shift a backward integer recurrence into a forward `ℚ`-P-recurrence.
    rintro ⟨k, p, hp0, hrec⟩
    refine ⟨k, fun j ↦ Polynomial.taylor (k : ℚ) ((p (Fin.rev j)).map (Int.castRingHom ℚ)), ?_,
      fun m ↦ ?_⟩
    · dsimp only
      rw [Fin.rev_last]
      exact (Polynomial.taylor_eq_zero (k : ℚ) _).not.mpr
        ((Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℚ))).mpr hp0)
    · have h0 := congrArg (Int.castRingHom ℚ) (hrec (m + k) (Nat.le_add_left k m))
      rw [map_zero, map_sum, ← Equiv.sum_comp Fin.revPerm] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
      have hsub : m + k - (Fin.rev j : ℕ) = m + (j : ℕ) := by
        rw [Fin.val_rev]; omega
      simp only [Fin.revPerm_apply]
      rw [smul_eq_mul, coeff_map, map_mul, Polynomial.taylor_eval,
        show (m : ℚ) + (k : ℚ) = (Int.castRingHom ℚ) ((m + k : ℕ) : ℤ) by simp,
        Polynomial.eval_map_apply, hsub]
  · -- Step 2: Reverse, shift back, and clear rational denominators from a `ℚ`-P-recurrence.
    rintro ⟨k, q, hqk, hrec⟩
    let r : Fin (k + 1) → ℚ[X] := fun i ↦ Polynomial.taylor (-(k : ℚ)) (q (Fin.rev i))
    have hr0 : r 0 ≠ 0 := by
      dsimp only [r]
      rw [Fin.rev_zero]
      exact (Polynomial.taylor_eq_zero (-(k : ℚ)) _).not.mpr hqk
    obtain ⟨D, p, hD_pos, hp_eq⟩ := exists_clear_denom_poly_family r
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    refine ⟨k, p, fun hp0 ↦ hr0 ?_, fun n hn ↦ ?_⟩
    · have h0 := hp_eq 0
      rw [hp0, Polynomial.map_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (Polynomial.C_ne_zero.mpr hD_ne)
    · apply Int.cast_injective (α := ℚ)
      change (Int.castRingHom ℚ) _ = (Int.castRingHom ℚ) 0
      rw [map_zero, map_sum]
      have hsum : ∑ i : Fin (k + 1),
          (r i).eval (n : ℚ) * ((coeff (n - (i : ℕ)) f : ℤ) : ℚ) = 0 := by
        have h := hrec (n - k)
        rw [← Equiv.sum_comp Fin.revPerm] at h
        rw [← h]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
        have hidx : n - k + (Fin.rev i : ℕ) = n - (i : ℕ) := by
          rw [Fin.val_rev]; omega
        simp only [Fin.revPerm_apply]
        rw [smul_eq_mul, coeff_map, hidx, Polynomial.taylor_eval]
        congr 1
        congr 1
        rw [Nat.cast_sub hn]
        ring
      have hstep : ∑ i : Fin (k + 1), (Int.castRingHom ℚ)
            ((p i).eval (n : ℤ) * coeff (n - (i : ℕ)) f) =
          (D : ℚ) * ∑ i : Fin (k + 1),
            (r i).eval (n : ℚ) * ((coeff (n - (i : ℕ)) f : ℤ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, ← Polynomial.eval_map_apply, hp_eq i, Polynomial.eval_mul, Polynomial.eval_C,
          mul_assoc]
        rfl
      rw [hstep, hsum, mul_zero]

end IntDFinite

/-! ### Part 2: Stanley's algebraic-substitution closure and integer D-finite closure -/

section AlgebraicSubst

private theorem subst_zero_eq_C_const {R : Type*} [CommRing R] (f : R⟦X⟧) :
    f.subst (0 : R⟦X⟧) = C (constantCoeff f) := by
  ext n
  rw [coeff_subst_eq_sum_range f (map_zero _)]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [coeff_C, ite_eq_right fun h ↦ absurd h (Nat.succ_ne_zero n)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    cases j with
    | zero => simp [coeff_one]
    | succ j => rw [zero_pow (Nat.succ_ne_zero j), map_zero, smul_zero]

private theorem aeval_map_mem_adjoin {k K : Type*} [Field k] [Field K] [Algebra k K]
    (A : K⟦X⟧) (P : k[X]) :
    ((Polynomial.aeval A (P.map (algebraMap k K)) : K⟦X⟧) : K⸨X⸩) ∈
      IntermediateField.adjoin (RatFunc k) ({(A : K⸨X⸩)} : Set K⸨X⸩) := by
  set E := IntermediateField.adjoin (RatFunc k) ({(A : K⸨X⸩)} : Set K⸨X⸩)
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [Polynomial.map_add, map_add]
    exact E.add_mem ihP ihQ
  | monomial d c =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, PowerSeries.algebraMap_apply,
      PowerSeries.coe_mul, PowerSeries.coe_pow]
    have hc : ((C (algebraMap k K c) : K⟦X⟧) : K⸨X⸩) ∈ E := by
      have heq : ((C (algebraMap k K c) : K⟦X⟧) : K⸨X⸩) =
          algebraMap (RatFunc k) K⸨X⸩ (RatFunc.C c) := by
        rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K⸨X⸩]
        change ((C (algebraMap k K c) : K⟦X⟧) : K⸨X⸩) =
          ((algebraMap k[X] K⟦X⟧ (Polynomial.C c) : K⟦X⟧) : K⸨X⸩)
        rw [PowerSeries.algebraMap_apply', Polynomial.coe_C, PowerSeries.map_C]
      rw [heq]
      exact E.algebraMap_mem (RatFunc.C c)
    exact E.mul_mem hc (E.pow_mem (IntermediateField.mem_adjoin_simple_self _ _) d)

/-- **Stanley's algebraic-substitution closure.** Over fields `k → K` with `CharZero k`, if
`f : K⟦X⟧` is D-finite over `k` and `A : K⟦X⟧` is algebraic over `k[X]` with zero constant
coefficient, then the formal composition `f.subst A` is D-finite over `k`. -/
theorem isDFinite_subst_of_isAlgebraic {k K : Type*} [Field k] [Field K] [Algebra k K]
    [CharZero k] {f A : K⟦X⟧} (hf : IsDFinite k f) (hA : IsAlgebraic k[X] A)
    (hA0 : constantCoeff A = 0) : IsDFinite k (f.subst A) := by
  classical
  have : CharZero K := Algebra.charZero_of_charZero k K
  -- Step 1: Handle the degenerate cases `A = 0` or order `n = 0`.
  rcases eq_or_ne A 0 with rfl | hA_ne
  · rw [subst_zero_eq_C_const, ← Polynomial.coe_C]
    exact isDFinite_polynomial k _
  obtain ⟨n, p, hpn, hode⟩ := isDFinite_def.mp hf
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hf0 : f = 0 := by
      rw [Fin.sum_univ_one] at hode
      exact (smul_eq_zero.mp hode).resolve_left hpn
    rw [hf0, subst_zero]
    exact isDFinite_zero
  -- Step 2: Build `E = k(X)(A)` and the finite-dimensional `k(X)`-submodule `M = E⟨f^(i)(A)⟩`.
  have hA_subst : HasSubst A := HasSubst.of_constantCoeff_zero' hA0
  have hA_alg : IsAlgebraic (RatFunc k) (A : K⸨X⸩) := isAlgebraic_coe_iff.mpr hA
  set E := IntermediateField.adjoin (RatFunc k) ({(A : K⸨X⸩)} : Set K⸨X⸩)
  have hE_fin : Module.Finite (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin fun _ hx ↦
      (Set.mem_singleton_iff.mp hx) ▸ isAlgebraic_iff_isIntegral.mp hA_alg
  have hE_deriv : ∀ e ∈ E, LaurentSeries.derivative K e ∈ E :=
    LaurentSeries.derivative_mem_adjoin_of_isAlgebraic hA_alg
  let g : Fin n → K⸨X⸩ := fun i ↦ ((((d⁄dX)^[(i : ℕ)] f).subst A : K⟦X⟧) : K⸨X⸩)
  let M₀ : Submodule E K⸨X⸩ := Submodule.span E (Set.range g)
  let M : Submodule (RatFunc k) K⸨X⸩ := M₀.restrictScalars (RatFunc k)
  have hM_fin : Module.Finite (RatFunc k) M := by
    let Φ : (Fin n → E) →ₗ[RatFunc k] M :=
      { toFun := fun v ↦ ⟨∑ i : Fin n, v i • g i,
          M₀.sum_mem fun i _ ↦ M₀.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)⟩
        map_add' := fun v w ↦ Subtype.ext <| by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
        map_smul' := fun r v ↦ Subtype.ext <| by
          simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]; rfl }
    refine Module.Finite.of_surjective Φ fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun (R := E)).mp hy
    exact ⟨v, Subtype.ext hv⟩
  -- Step 3: Express `(f^(n))(A)` in `M₀` by substituting `A` into the linear ODE for `f`.
  let q : Fin (n + 1) → K⟦X⟧ := fun j ↦ Polynomial.aeval A ((p j).map (algebraMap k K))
  have hq_mem : ∀ j : Fin (n + 1), ((q j : K⟦X⟧) : K⸨X⸩) ∈ E := fun j ↦
    aeval_map_mem_adjoin A (p j)
  have hqn_ne : ((q (Fin.last n) : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
    have hp_map_ne : (p (Fin.last n)).map (algebraMap k K) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr hpn
    have htr : Transcendental K A := transcendental_of_constantCoeff_eq_zero hA0 hA_ne
    have hqn_ps : q (Fin.last n) ≠ 0 := fun h0 ↦ htr ⟨_, hp_map_ne, h0⟩
    intro h0
    exact hqn_ps (HahnSeries.ofPowerSeries_injective (h0.trans PowerSeries.coe_zero.symm))
  have hlast_mem : ((((d⁄dX)^[n] f).subst A : K⟦X⟧) : K⸨X⸩) ∈ M₀ := by
    have hsub := congrArg (substAlgHom hA_subst) hode
    rw [map_zero, map_sum] at hsub
    have hsub' : ∑ j : Fin (n + 1), q j * ((d⁄dX)^[(j : ℕ)] f).subst A = 0 := by
      rw [← hsub]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, coe_substAlgHom,
        PowerSeries.algebraMap_apply', ← Polynomial.polynomial_map_coe, subst_coe hA_subst]
    have hsub_L := congrArg (HahnSeries.ofPowerSeries ℤ K) hsub'
    rw [map_zero, map_sum, Fin.sum_univ_castSucc] at hsub_L
    simp only [map_mul, Fin.val_last, Fin.val_castSucc] at hsub_L
    have heq : ((q (Fin.last n) : K⟦X⟧) : K⸨X⸩) * ((((d⁄dX)^[n] f).subst A : K⟦X⟧) : K⸨X⸩) =
        -∑ j : Fin n, ((q j.castSucc : K⟦X⟧) : K⸨X⸩) * g j :=
      eq_neg_of_add_eq_zero_right (by simpa only [g] using hsub_L)
    let u : E := ⟨((q (Fin.last n) : K⟦X⟧) : K⸨X⸩), hq_mem (Fin.last n)⟩
    have hcomb : (∑ j : Fin n, (⟨((q j.castSucc : K⟦X⟧) : K⸨X⸩), hq_mem j.castSucc⟩ : E) • g j) ∈
        M₀ := M₀.sum_mem fun j _ ↦ M₀.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    have hres : (u⁻¹ : E) • -(∑ j : Fin n,
        (⟨((q j.castSucc : K⟦X⟧) : K⸨X⸩), hq_mem j.castSucc⟩ : E) • g j) ∈ M₀ :=
      M₀.smul_mem _ (M₀.neg_mem hcomb)
    convert hres using 1
    change ((((d⁄dX)^[n] f).subst A : K⟦X⟧) : K⸨X⸩) =
      ((q (Fin.last n) : K⟦X⟧) : K⸨X⸩)⁻¹ * -∑ j : Fin n, ((q j.castSucc : K⟦X⟧) : K⸨X⸩) * g j
    rw [← heq, inv_mul_cancel_left₀ hqn_ne]
  -- Step 4: Show `M` is closed under `LaurentSeries.derivative K` by induction on `Submodule.span`.
  have hdA_mem : ((d⁄dX A : K⟦X⟧) : K⸨X⸩) ∈ E := by
    rw [PowerSeries.coe_derivative]
    exact hE_deriv _ (IntermediateField.mem_adjoin_simple_self _ _)
  refine LaurentSeries.isDFinite_coe_iff.mp (LaurentSeries.isDFinite_iff_exists_finite_submodule.mpr
    ⟨M, hM_fin, Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩, fun y hy ↦ ?_⟩)
  change y ∈ M₀ at hy
  change LaurentSeries.derivative K y ∈ M₀
  induction hy using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    have hchain : LaurentSeries.derivative K (g i) =
        (⟨((d⁄dX A : K⟦X⟧) : K⸨X⸩), hdA_mem⟩ : E) •
          ((((d⁄dX)^[(i : ℕ) + 1] f).subst A : K⟦X⟧) : K⸨X⸩) := by
      change LaurentSeries.derivative K ((((d⁄dX)^[(i : ℕ)] f).subst A : K⟦X⟧) : K⸨X⸩) =
        ((d⁄dX A : K⟦X⟧) : K⸨X⸩) * ((((d⁄dX)^[(i : ℕ) + 1] f).subst A : K⟦X⟧) : K⸨X⸩)
      rw [← PowerSeries.coe_derivative, derivative_subst hA_subst,
        ← Function.iterate_succ_apply' (d⁄dX), PowerSeries.coe_mul, mul_comm]
    rw [hchain]
    refine M₀.smul_mem _ ?_
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hlt | heq
    · exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, hlt⟩, rfl⟩
    · rw [Nat.succ_eq_add_one] at heq; rwa [heq]
  | zero => simp
  | add _ _ _ _ hx hz => rw [map_add]; exact M₀.add_mem hx hz
  | smul e x hx' hx =>
    have hleib : LaurentSeries.derivative K (e • x) =
        (⟨LaurentSeries.derivative K (e : K⸨X⸩), hE_deriv e.val e.property⟩ : E) • x +
          e • LaurentSeries.derivative K x := by
      change LaurentSeries.derivative K ((e : K⸨X⸩) * x) =
        LaurentSeries.derivative K (e : K⸨X⸩) * x + (e : K⸨X⸩) * LaurentSeries.derivative K x
      exact LaurentSeries.derivative_mul (e : K⸨X⸩) x
    rw [hleib]
    exact M₀.add_mem (M₀.smul_mem _ hx') (M₀.smul_mem _ hx)

namespace IsIntDFinite

/-- Every integer power series whose image in `ℚ⟦X⟧` is algebraic over `ℚ[X]` is integer
D-finite. -/
theorem of_isAlgebraic {f : ℤ⟦X⟧} (hf : IsAlgebraic ℚ[X] (map (Int.castRingHom ℚ) f)) :
    IsIntDFinite f :=
  (isIntDFinite_iff_isDFinite_rat f).mpr (isDFinite_of_isAlgebraic hf)

/-- The zero integer power series is integer D-finite. -/
@[simp]
theorem zero : IsIntDFinite (0 : ℤ⟦X⟧) :=
  (isIntDFinite_iff_isDFinite_rat 0).mpr (by simpa only [map_zero] using isDFinite_zero)

/-- The constant integer power series `1` is integer D-finite. -/
@[simp]
theorem one : IsIntDFinite (1 : ℤ⟦X⟧) :=
  (isIntDFinite_iff_isDFinite_rat 1).mpr (by simpa only [map_one] using isDFinite_one)

/-- Every integer polynomial viewed in `ℤ⟦X⟧` is integer D-finite. -/
@[simp]
theorem polynomial (p : ℤ[X]) : IsIntDFinite (p : ℤ⟦X⟧) :=
  (isIntDFinite_iff_isDFinite_rat (p : ℤ⟦X⟧)).mpr (by
    rw [← Polynomial.polynomial_map_coe]
    exact isDFinite_polynomial ℚ _)

/-- The sum of two integer D-finite power series is integer D-finite. -/
protected theorem add {f g : ℤ⟦X⟧} (hf : IsIntDFinite f) (hg : IsIntDFinite g) :
    IsIntDFinite (f + g) :=
  (isIntDFinite_iff_isDFinite_rat _).mpr <| by
    rw [map_add]
    exact ((isIntDFinite_iff_isDFinite_rat f).mp hf).add ((isIntDFinite_iff_isDFinite_rat g).mp hg)

/-- The negation of an integer D-finite power series is integer D-finite. -/
protected theorem neg {f : ℤ⟦X⟧} (hf : IsIntDFinite f) : IsIntDFinite (-f) :=
  (isIntDFinite_iff_isDFinite_rat _).mpr <| by
    rw [map_neg]
    exact ((isIntDFinite_iff_isDFinite_rat f).mp hf).neg

/-- The difference of two integer D-finite power series is integer D-finite. -/
protected theorem sub {f g : ℤ⟦X⟧} (hf : IsIntDFinite f) (hg : IsIntDFinite g) :
    IsIntDFinite (f - g) :=
  (isIntDFinite_iff_isDFinite_rat _).mpr <| by
    rw [map_sub]
    exact ((isIntDFinite_iff_isDFinite_rat f).mp hf).sub ((isIntDFinite_iff_isDFinite_rat g).mp hg)

/-- An integer scalar multiple of an integer D-finite power series is integer D-finite. -/
protected theorem smul (c : ℤ) {f : ℤ⟦X⟧} (hf : IsIntDFinite f) : IsIntDFinite (c • f) :=
  (isIntDFinite_iff_isDFinite_rat _).mpr <| by
    have hmul : map (Int.castRingHom ℚ) (c • f) =
        ((Polynomial.C (c : ℚ) : ℚ[X]) : ℚ⟦X⟧) * map (Int.castRingHom ℚ) f := by
      ext n
      rw [coeff_map, map_zsmul, zsmul_eq_mul, map_mul, Polynomial.coe_C, coeff_C_mul, coeff_map]
      simp
    rw [hmul]
    exact (isDFinite_polynomial ℚ (Polynomial.C (c : ℚ))).mul
      ((isIntDFinite_iff_isDFinite_rat f).mp hf)

/-- The product of two integer D-finite power series is integer D-finite. -/
protected theorem mul {f g : ℤ⟦X⟧} (hf : IsIntDFinite f) (hg : IsIntDFinite g) :
    IsIntDFinite (f * g) :=
  (isIntDFinite_iff_isDFinite_rat _).mpr <| by
    rw [map_mul]
    exact ((isIntDFinite_iff_isDFinite_rat f).mp hf).mul ((isIntDFinite_iff_isDFinite_rat g).mp hg)

/-- Substituting an algebraic integer power series with zero constant term into an integer
D-finite power series yields an integer D-finite power series. -/
theorem subst_of_isAlgebraic {f A : ℤ⟦X⟧} (hf : IsIntDFinite f)
    (hA : IsAlgebraic ℚ[X] (map (Int.castRingHom ℚ) A)) (hA0 : constantCoeff A = 0) :
    IsIntDFinite (f.subst A) := by
  have hA_subst : HasSubst A := HasSubst.of_constantCoeff_zero' hA0
  have hA0' : constantCoeff (map (Int.castRingHom ℚ) A) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hA0,
      map_zero]
  rw [isIntDFinite_iff_isDFinite_rat]
  have hmap : map (Int.castRingHom ℚ) (f.subst A) =
      (map (Int.castRingHom ℚ) f).subst (map (Int.castRingHom ℚ) A) :=
    PowerSeries.map_subst hA_subst f
  rw [hmap]
  exact isDFinite_subst_of_isAlgebraic ((isIntDFinite_iff_isDFinite_rat f).mp hf) hA hA0'

end IsIntDFinite

end AlgebraicSubst

/-! ### Part 3: Even, odd, shift, and `2^m`-progression Cartier extractions -/

section DFiniteExtractions

private theorem comp_two_X_add_C_ne_zero {k : Type*} [Field k] [CharZero k] {P : k[X]}
    (hP : P ≠ 0) (b : k) : P.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C b) ≠ 0 := by
  intro h0
  have hinv := congrArg
    (fun Q : k[X] ↦ Q.comp (Polynomial.C (2⁻¹ : k) * (Polynomial.X - Polynomial.C b))) h0
  rw [Polynomial.comp_assoc, Polynomial.zero_comp] at hinv
  have hlin : (Polynomial.C (2 : k) * Polynomial.X + Polynomial.C b).comp
      (Polynomial.C (2⁻¹ : k) * (Polynomial.X - Polynomial.C b)) = Polynomial.X := by
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ two_ne_zero, Polynomial.C_1, one_mul,
      sub_add_cancel]
  rw [hlin, Polynomial.comp_X] at hinv
  exact hP hinv

private theorem sum_fin_parity_subset {M : Type*} [AddCommMonoid M]
    (s b : ℕ) (g : Fin (2 * s + b + 1) → M)
    (hoff : ∀ i : Fin (2 * s + b + 1), (i : ℕ) % 2 ≠ b → g i = 0) :
    ∑ i : Fin (2 * s + b + 1), g i =
      ∑ j : Fin (s + 1), g ⟨2 * (j : ℕ) + b, by omega⟩ := by
  let φ : Fin (s + 1) → Fin (2 * s + b + 1) := fun j ↦ ⟨2 * (j : ℕ) + b, by omega⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.image φ) (Finset.subset_univ _)]
  · exact Finset.sum_image fun x _ y _ hxy ↦
      Fin.ext (by have := congrArg Fin.val hxy; dsimp only [φ] at this; omega)
  · intro i _ hi
    apply hoff i
    intro hmod
    apply hi
    refine Finset.mem_image.mpr ⟨⟨(i : ℕ) / 2, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only [φ]
    omega

namespace IsDFinite

/-- Shifting a D-finite power series by `r` indices (`PowerSeries.cartier K 1 r`) preserves
D-finiteness. -/
theorem cartier_one {k K : Type*} [Field k] [CommRing K] [Algebra k K] {f : K⟦X⟧}
    (hf : IsDFinite k f) (r : ℕ) : IsDFinite k (cartier K 1 r f) := by
  convert hf.mk_coeff_add r using 1
  ext n
  simp [coeff_cartier]

/-- Over a characteristic-zero base field `k`, the even bisection `PowerSeries.cartier K 2 0 f` of
a D-finite power series `f : K⟦X⟧` is D-finite over `k`. -/
theorem cartier_two_zero {k K : Type*} [Field k] [CharZero k] [CommRing K] [Algebra k K]
    {f : K⟦X⟧} (hf : IsDFinite k f) : IsDFinite k (cartier K 2 0 f) := by
  -- Step 1: Isolate the even part `h(X) = (f(X) + f(-X)) / 2`, which remains D-finite.
  let h : K⟦X⟧ := ((Polynomial.C (2⁻¹ : k) : k[X]).map (algebraMap k K) : K⟦X⟧) *
    (f + rescale (algebraMap k K (-1)) f)
  have hh_df : IsDFinite k h :=
    (isDFinite_polynomial k _).mul (hf.add (hf.rescale (-1)))
  have hh_even : ∀ n : ℕ, coeff (2 * n) h = coeff (2 * n) f := fun n ↦ by
    dsimp only [h]
    rw [Polynomial.map_C, Polynomial.coe_C, coeff_C_mul, map_add, coeff_rescale, map_neg, map_one,
      Even.neg_one_pow (even_two_mul n), one_mul, ← two_mul, ← mul_assoc,
      ← map_ofNat (algebraMap k K) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
  have hh_odd : ∀ n : ℕ, coeff (2 * n + 1) h = 0 := fun n ↦ by
    dsimp only [h]
    rw [Polynomial.map_C, Polynomial.coe_C, coeff_C_mul, map_add, coeff_rescale, map_neg, map_one,
      Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul, add_neg_cancel, mul_zero]
  -- Step 2: Filter the P-recurrence for `h` by the parity of its order `r`.
  obtain ⟨r, q, hqr, hrec⟩ := TauCeti.isPRecursive_iff.mp (isDFinite_iff_isPRecursive.mp hh_df)
  rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
  · let p : Fin (s + 1) → k[X] := fun j ↦
      (q ⟨2 * (j : ℕ), by omega⟩).comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 0)
    refine isDFinite_iff_isPRecursive.mpr (TauCeti.isPRecursive_iff.mpr ⟨s, p, ?_, fun n ↦ ?_⟩)
    · exact comp_two_X_add_C_ne_zero (by simpa [Fin.last] using hqr) 0
    · rw [← hrec (2 * n)]
      symm
      rw [sum_fin_parity_subset s 0
        (fun i ↦ (q i).eval ((2 * n : ℕ) : k) • coeff (2 * n + (i : ℕ)) h)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show 2 * n + (2 * (j : ℕ) + 0) = 2 * (n + (j : ℕ)) by omega,
          hh_even, coeff_cartier]
        simp only [p, add_zero, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Nat.cast_mul, Nat.cast_ofNat]
      · intro i hi
        rw [show 2 * n + (i : ℕ) = 2 * (n + (i : ℕ) / 2) + 1 by omega, hh_odd, smul_zero]
  · let p : Fin (s + 2) → k[X] :=
      Fin.cases 0 fun j : Fin (s + 1) ↦
        (q ⟨2 * (j : ℕ) + 1, by omega⟩).comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
    refine isDFinite_iff_isPRecursive.mpr (TauCeti.isPRecursive_iff.mpr ⟨s + 1, p, ?_, fun n ↦ ?_⟩)
    · change (q ⟨2 * s + 1, by omega⟩).comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) ≠ 0
      exact comp_two_X_add_C_ne_zero (by simpa [Fin.last] using hqr) 1
    · rw [Fin.sum_univ_succ]
      simp only [p, Fin.cases_zero, Polynomial.eval_zero, zero_smul, zero_add, Fin.cases_succ,
        Fin.val_succ]
      rw [← hrec (2 * n + 1)]
      symm
      rw [sum_fin_parity_subset s 1
        (fun i : Fin (2 * s + 1 + 1) ↦
          (q i).eval ((2 * n + 1 : ℕ) : k) • coeff (2 * n + 1 + (i : ℕ)) h)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show 2 * n + 1 + (2 * (j : ℕ) + 1) = 2 * (n + ((j : ℕ) + 1)) by omega,
          hh_even, coeff_cartier]
        simp only [add_zero, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one]
      · intro i hi
        rw [show 2 * n + 1 + (i : ℕ) = 2 * (n + (i : ℕ) / 2) + 1 by omega, hh_odd, smul_zero]

/-- Over a characteristic-zero base field `k`, the odd bisection `PowerSeries.cartier K 2 1 f` of
a D-finite power series `f : K⟦X⟧` is D-finite over `k`. -/
theorem cartier_two_one {k K : Type*} [Field k] [CharZero k] [CommRing K] [Algebra k K]
    {f : K⟦X⟧} (hf : IsDFinite k f) : IsDFinite k (cartier K 2 1 f) := by
  have heq : cartier K 2 1 f = cartier K 2 0 (cartier K 1 1 f) := by
    ext n; simp [coeff_cartier]
  rw [heq]
  exact (hf.cartier_one 1).cartier_two_zero

/-- Over a characteristic-zero base field `k`, extracting coefficients along any arithmetic
progression `n ↦ 2^m * n + r` (`PowerSeries.cartier K (2 ^ m) r`) preserves D-finiteness. -/
theorem cartier_two_pow {k K : Type*} [Field k] [CharZero k] [CommRing K] [Algebra k K]
    {f : K⟦X⟧} (hf : IsDFinite k f) (m r : ℕ) : IsDFinite k (cartier K (2 ^ m) r f) := by
  induction m generalizing r f with
  | zero =>
    rw [pow_zero]
    exact hf.cartier_one r
  | succ m ihm =>
    rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
    · have heq : cartier K (2 ^ (m + 1)) (2 * s) f =
          cartier K (2 ^ m) s (cartier K 2 0 f) := by
        ext n
        simp only [coeff_cartier]
        exact congrArg (fun t ↦ coeff t f) (by rw [pow_succ]; ring)
      rw [heq]
      exact ihm hf.cartier_two_zero s
    · have heq : cartier K (2 ^ (m + 1)) (2 * s + 1) f =
          cartier K (2 ^ m) s (cartier K 2 1 f) := by
        ext n
        simp only [coeff_cartier]
        exact congrArg (fun t ↦ coeff t f) (by rw [pow_succ]; ring)
      rw [heq]
      exact ihm hf.cartier_two_one s

end IsDFinite

namespace IsIntDFinite

/-- The even bisection `PowerSeries.cartier ℤ 2 0` of an integer D-finite power series is integer
D-finite. -/
theorem cartier_two_zero {f : ℤ⟦X⟧} (hf : IsIntDFinite f) :
    IsIntDFinite (cartier ℤ 2 0 f) :=
  (isIntDFinite_iff_isDFinite_rat _).mpr <| by
    rw [map_cartier]
    exact ((isIntDFinite_iff_isDFinite_rat f).mp hf).cartier_two_zero

/-- The odd bisection `PowerSeries.cartier ℤ 2 1` of an integer D-finite power series is integer
D-finite. -/
theorem cartier_two_one {f : ℤ⟦X⟧} (hf : IsIntDFinite f) :
    IsIntDFinite (cartier ℤ 2 1 f) :=
  (isIntDFinite_iff_isDFinite_rat _).mpr <| by
    rw [map_cartier]
    exact ((isIntDFinite_iff_isDFinite_rat f).mp hf).cartier_two_one

/-- Extracting coefficients along any progression `n ↦ 2^m * n + r`
(`PowerSeries.cartier ℤ (2 ^ m) r`) preserves integer D-finiteness. -/
theorem cartier_two_pow {f : ℤ⟦X⟧} (hf : IsIntDFinite f) (m r : ℕ) :
    IsIntDFinite (cartier ℤ (2 ^ m) r f) :=
  (isIntDFinite_iff_isDFinite_rat _).mpr <| by
    rw [map_cartier]
    exact ((isIntDFinite_iff_isDFinite_rat f).mp hf).cartier_two_pow m r

end IsIntDFinite

end DFiniteExtractions

/-! ### Part 4: Garrabrant–Pak mod-2 subword complexity bound -/

section ModTwoComplexity

private theorem exists_nat_eval_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    ∃ n : ℕ, p.eval (n : ℤ) ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : ((Finset.range (p.natDegree + 1)).image (fun n : ℕ ↦ (n : ℤ))).val ⊆ p.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨n, _, rfl⟩ := hx
    exact (Polynomial.mem_roots hp).mpr (h n)
  have hle_m : ((Finset.range (p.natDegree + 1)).image (fun n : ℕ ↦ (n : ℤ))).val ≤ p.roots :=
    (Multiset.le_iff_subset (Finset.nodup _)).mpr hsub
  have hcard : p.natDegree + 1 ≤ p.roots.card := by
    have h1 := Multiset.card_le_card hle_m
    rw [Finset.card_val, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_range] at h1
    exact h1
  have hle := Polynomial.card_roots' p
  omega

private theorem modTwo_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private theorem ncard_biUnion_le_sum {α β : Type*} (s : Finset α)
    (A : α → Set β) :
    (⋃ a ∈ s, A a).ncard ≤ ∑ a ∈ s, (A a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le (A a) (⋃ b ∈ s, A b)).trans (Nat.add_le_add_left ih _)

private theorem exists_modTwo_periodic_recurrence {f : ℤ⟦X⟧} (hf : IsIntDFinite f) :
    ∃ (k P r₀ : ℕ) (i_min : Fin (k + 1)) (coeff₂ : Fin (k + 1) → ZMod 2),
      0 < P ∧ r₀ < P ∧ ∀ n : ℕ, k ≤ n → n % P = r₀ →
        ((coeff (n - (i_min : ℕ)) f : ℤ) : ZMod 2) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i_min < i),
            coeff₂ i * ((coeff (n - (i : ℕ)) f : ℤ) : ZMod 2) := by
  classical
  obtain ⟨k, p, hp0, hrec⟩ := hf
  -- Step 1: Find the minimal `2`-adic valuation `v` attained across all `p i (n)`.
  have hex : ∃ m : ℕ, ∃ (n : ℕ) (i : Fin (k + 1)),
      ¬ ((2 : ℤ) ^ (m + 1) ∣ (p i).eval (n : ℤ)) := by
    obtain ⟨n₀, hn₀⟩ := exists_nat_eval_ne_zero hp0
    let m₀ : ℕ := ((p 0).eval (n₀ : ℤ)).natAbs
    refine ⟨m₀, n₀, 0, fun hdvd ↦ ?_⟩
    have hnat : 2 ^ (m₀ + 1) ∣ m₀ := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] at h
      exact h
    have hle : 2 ^ (m₀ + 1) ≤ m₀ := Nat.le_of_dvd (Int.natAbs_pos.mpr hn₀) hnat
    have hpow : m₀ < 2 ^ (m₀ + 1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (Nat.le_succ m₀))
    omega
  let v : ℕ := Nat.find hex
  have hv_dvd : ∀ (n : ℕ) (i : Fin (k + 1)), (2 : ℤ) ^ v ∣ (p i).eval (n : ℤ) := by
    intro n i
    cases hv : v with
    | zero => simp
    | succ m =>
      have hnot := Nat.find_min hex (show m < v by omega)
      push Not at hnot
      exact hnot n i
  -- Step 2: Pick `(n₀, i_min)` witnessing exact `2`-adic valuation `v` with minimal index.
  obtain ⟨n₀, i₀, hi₀⟩ := Nat.find_spec hex
  let S₀ : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i ↦ ¬ ((2 : ℤ) ^ (v + 1) ∣ (p i).eval (n₀ : ℤ))
  have hS₀_ne : S₀.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let i_min : Fin (k + 1) := S₀.min' hS₀_ne
  have hi_min_not_dvd : ¬ ((2 : ℤ) ^ (v + 1) ∣ (p i_min).eval (n₀ : ℤ)) :=
    (Finset.mem_filter.mp (Finset.min'_mem S₀ hS₀_ne)).2
  have hi_lt_dvd : ∀ i : Fin (k + 1), i < i_min → (2 : ℤ) ^ (v + 1) ∣ (p i).eval (n₀ : ℤ) := by
    intro i hi
    by_contra hnd
    exact absurd (Finset.min'_le S₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩))
      (not_le.mpr hi)
  -- Step 3: Divide by `2^v`; along `n ≡ n₀ (mod 2^{v+1})`, parity agrees with `n₀`.
  let P : ℕ := 2 ^ (v + 1)
  have hP_pos : 0 < P := Nat.two_pow_pos (v + 1)
  let r₀ : ℕ := n₀ % P
  let c : Fin (k + 1) → ℕ → ℤ := fun i n ↦ (p i).eval (n : ℤ) / (2 : ℤ) ^ v
  have hc_mul : ∀ i n, (2 : ℤ) ^ v * c i n = (p i).eval (n : ℤ) := fun i n ↦
    Int.mul_ediv_cancel' (hv_dvd n i)
  have hc_mod : ∀ (n : ℕ) (i : Fin (k + 1)), n % P = r₀ →
      ((c i n : ZMod 2) = (c i n₀ : ZMod 2)) := by
    intro n i hmod
    have hsub_dvd : (P : ℤ) ∣ ((n : ℤ) - (n₀ : ℤ)) := by
      have h1 : (n : ℤ) ≡ (n₀ : ℤ) [ZMOD (P : ℤ)] := by
        change (n : ℤ) % (P : ℤ) = (n₀ : ℤ) % (P : ℤ); exact_mod_cast hmod
      exact Int.ModEq.dvd h1.symm
    have heval_dvd : (P : ℤ) ∣ ((p i).eval (n : ℤ) - (p i).eval (n₀ : ℤ)) :=
      hsub_dvd.trans (Polynomial.sub_dvd_eval_sub (n : ℤ) (n₀ : ℤ) (p i))
    have hc_dvd : (2 : ℤ) ∣ (c i n - c i n₀) := by
      rw [show (P : ℤ) = (2 : ℤ) ^ v * 2 by simp [P, pow_succ], ← hc_mul i n, ← hc_mul i n₀,
        ← mul_sub] at heval_dvd
      exact (mul_dvd_mul_iff_left (pow_ne_zero v (by norm_num : (2 : ℤ) ≠ 0))).mp heval_dvd
    have h0 : ((c i n - c i n₀ : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hc_dvd
    rwa [Int.cast_sub, sub_eq_zero] at h0
  have hc_min_one : (c i_min n₀ : ZMod 2) = 1 := by
    apply modTwo_eq_one_of_ne_zero
    intro h0
    apply hi_min_not_dvd
    rw [← hc_mul i_min n₀, pow_succ]
    exact mul_dvd_mul_left ((2 : ℤ) ^ v) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)
  have hc_lt_zero : ∀ i : Fin (k + 1), i < i_min → (c i n₀ : ZMod 2) = 0 := by
    intro i hi
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd _ 2]
    have hd := hi_lt_dvd i hi
    rw [← hc_mul i n₀, pow_succ] at hd
    exact (mul_dvd_mul_iff_left (pow_ne_zero v (by norm_num : (2 : ℤ) ≠ 0))).mp hd
  -- Step 4: Reduce the `2^v`-cancelled recurrence modulo `2` and isolate the `i_min` term.
  refine ⟨k, P, r₀, i_min, fun i ↦ (c i n₀ : ZMod 2), hP_pos, Nat.mod_lt n₀ hP_pos,
    fun n hkn hmod ↦ ?_⟩
  have hZ : ∑ i : Fin (k + 1), c i n * coeff (n - (i : ℕ)) f = 0 := by
    have hmul : (2 : ℤ) ^ v * ∑ i : Fin (k + 1), c i n * coeff (n - (i : ℕ)) f = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin (k + 1), (2 : ℤ) ^ v * (c i n * coeff (n - (i : ℕ)) f)
          = ∑ i : Fin (k + 1), (p i).eval (n : ℤ) * coeff (n - (i : ℕ)) f :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, hc_mul]
        _ = 0 := hrec n hkn
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero v (by norm_num))
  have hZ2 : ∑ i : Fin (k + 1), (c i n₀ : ZMod 2) * ((coeff (n - (i : ℕ)) f : ℤ) : ZMod 2) =
      0 := by
    have h := congrArg (Int.castRingHom (ZMod 2)) hZ
    rw [map_zero, map_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, eq_intCast]
    rw [hc_mod n i hmod]
  have hsplit : ∑ i : Fin (k + 1), (c i n₀ : ZMod 2) * ((coeff (n - (i : ℕ)) f : ℤ) : ZMod 2) =
      ((coeff (n - (i_min : ℕ)) f : ℤ) : ZMod 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i_min < i),
          (c i n₀ : ZMod 2) * ((coeff (n - (i : ℕ)) f : ℤ) : ZMod 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_min), hc_min_one, one_mul]
    congr 1
    symm
    refine Finset.sum_subset (fun i hi ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.ne', Finset.mem_univ i⟩) ?_
    intro i hi hnot
    rw [Finset.mem_erase] at hi
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    rw [hc_lt_zero i (lt_of_le_of_ne (hnot (Finset.mem_univ i)) hi.1), zero_mul]
  rw [hsplit] at hZ2
  have heq := eq_neg_of_add_eq_zero_left hZ2
  rwa [CharTwo.neg_eq] at heq

private theorem oneSidedComplexity_le_of_modTwo_periodic_recurrence (w : ℕ → ZMod 2)
    {k P r₀ : ℕ} {i_min : Fin (k + 1)} {coeff₂ : Fin (k + 1) → ZMod 2}
    (hP_pos : 0 < P) (hr₀_lt : r₀ < P)
    (hw_rec : ∀ n : ℕ, k ≤ n → n % P = r₀ →
      w (n - (i_min : ℕ)) = ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i_min < i),
        coeff₂ i * w (n - (i : ℕ)))
    (L : ℕ) :
    InfiniteWord.oneSidedComplexity w L ≤ P * 2 ^ (L - (L - k) / P) := by
  classical
  -- Step 1: Lower-bound the determined positions `D r ⊆ Fin L` for each residue `r : Fin P`.
  let D : Fin P → Finset (Fin L) := fun r ↦
    Finset.univ.filter fun t : Fin L ↦
      k ≤ (t : ℕ) + (i_min : ℕ) ∧ (t : ℕ) + (i_min : ℕ) < L ∧
        ((r : ℕ) + ((t : ℕ) + (i_min : ℕ))) % P = r₀
  have hD_card : ∀ r : Fin P, (L - k) / P ≤ (D r).card := by
    intro r
    let q : ℕ := (L - k) / P
    let d : ℕ := (r₀ + P - ((r : ℕ) + k) % P) % P
    have hd_lt : d < P := Nat.mod_lt _ hP_pos
    have hjm_lt : ∀ m : Fin q, k + (m : ℕ) * P + d < L := fun m ↦ by
      have hm : (m : ℕ) + 1 ≤ q := Nat.succ_le_of_lt m.isLt
      have hmul : ((m : ℕ) + 1) * P ≤ q * P := Nat.mul_le_mul_right P hm
      have hqP : q * P ≤ L - k := Nat.div_mul_le_self (L - k) P
      have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) m.isLt
      have hLk : k ≤ L := by
        by_contra hlt
        have hq0 : q = 0 := by simp [q, Nat.sub_eq_zero_of_le (le_of_not_ge hlt)]
        omega
      have hadd : k + (L - k) = L := Nat.add_sub_of_le hLk
      have h1 : (m : ℕ) * P + d < ((m : ℕ) + 1) * P := by rw [Nat.add_mul, one_mul]; omega
      omega
    have himin_le : (i_min : ℕ) ≤ k := Nat.lt_succ_iff.mp i_min.isLt
    let φ : Fin q → Fin L := fun m ↦
      ⟨k + (m : ℕ) * P + d - (i_min : ℕ), by have := hjm_lt m; omega⟩
    have hφ_mem : ∀ m : Fin q, φ m ∈ D r := fun m ↦ by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by dsimp only [φ]; omega,
        by have := hjm_lt m; dsimp only [φ]; omega, ?_⟩
      have hval : (φ m : ℕ) + (i_min : ℕ) = k + (m : ℕ) * P + d := by dsimp only [φ]; omega
      rw [hval]
      have hrem_lt : ((r : ℕ) + k) % P < P := Nat.mod_lt _ hP_pos
      calc ((r : ℕ) + (k + (m : ℕ) * P + d)) % P
          = (((r : ℕ) + k) + d + (m : ℕ) * P) % P := by congr 1; ring
        _ = (((r : ℕ) + k) + d) % P := Nat.add_mul_mod_self_right _ _ _
        _ = (((r : ℕ) + k) % P + d % P) % P := Nat.add_mod _ _ _
        _ = (((r : ℕ) + k) % P + (r₀ + P - ((r : ℕ) + k) % P) % P) % P := by
            dsimp only [d]; rw [Nat.mod_mod]
        _ = (((r : ℕ) + k) % P + (r₀ + P - ((r : ℕ) + k) % P)) % P := Nat.add_mod_mod _ _ _
        _ = (r₀ + P) % P := by congr 1; omega
        _ = r₀ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr₀_lt]
    have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by
      have hv : k + (m₁ : ℕ) * P + d - (i_min : ℕ) = k + (m₂ : ℕ) * P + d - (i_min : ℕ) :=
        congrArg Fin.val h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hP_pos (by omega))
    have hsub : Finset.univ.image φ ⊆ D r := fun x hx ↦ by
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx; exact hφ_mem m
    calc q = (Finset.univ : Finset (Fin q)).card := by simp
      _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ (D r).card := Finset.card_le_card hsub
  -- Step 2: Show each factor starting at `a ≡ r (mod P)` is determined outside `D r`.
  have huniq : ∀ (r : Fin P) (a b : ℕ), a % P = (r : ℕ) → b % P = (r : ℕ) →
      (∀ t : Fin L, t ∉ D r → w (a + (t : ℕ)) = w (b + (t : ℕ))) →
      InfiniteWord.infSlice w a L = InfiniteWord.infSlice w b L := by
    intro r a b ha hb hfree
    suffices hall : ∀ m < L, w (a + m) = w (b + m) by
      refine List.ext_getElem (by simp) fun m hm1 _ ↦ ?_
      rw [InfiniteWord.length_infSlice] at hm1
      rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
      exact hall m hm1
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hmem : (⟨m, hm⟩ : Fin L) ∈ D r
      · rw [Finset.mem_filter] at hmem
        obtain ⟨_, hkj, hjL, hjmod⟩ := hmem
        set j : ℕ := m + (i_min : ℕ)
        have hamod : (a + j) % P = r₀ := by
          rw [Nat.add_mod, ha, ← Nat.mod_eq_of_lt r.isLt, ← Nat.add_mod]; exact hjmod
        have hbmod : (b + j) % P = r₀ := by
          rw [Nat.add_mod, hb, ← Nat.mod_eq_of_lt r.isLt, ← Nat.add_mod]; exact hjmod
        rw [show a + m = a + j - (i_min : ℕ) by omega,
          show b + m = b + j - (i_min : ℕ) by omega,
          hw_rec (a + j) (by omega) hamod, hw_rec (b + j) (by omega) hbmod]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hilt : (i_min : ℕ) < (i : ℕ) := (Finset.mem_filter.mp hi).2
        rw [show a + j - (i : ℕ) = a + (j - (i : ℕ)) by omega,
          show b + j - (i : ℕ) = b + (j - (i : ℕ)) by omega,
          ih (j - (i : ℕ)) (by omega) (by omega)]
      · exact hfree ⟨m, hm⟩ hmem
  -- Step 3: Bound the cardinality of each residue class `A r` via projection off `D r`.
  let A : Fin P → Set (List (ZMod 2)) := fun r ↦
    {u | ∃ a : ℕ, a % P = (r : ℕ) ∧ InfiniteWord.infSlice w a L = u}
  have hA_card : ∀ r : Fin P, (A r).ncard ≤ 2 ^ (L - (L - k) / P) := by
    intro r
    let proj : List (ZMod 2) → ({t : Fin L // t ∉ D r} → ZMod 2) :=
      fun u t ↦ u.getD (t.val : ℕ) 0
    have hinj : Set.InjOn proj (A r) := by
      rintro u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩ hproj
      refine huniq r a b ha hb fun t ht ↦ ?_
      have h1 := congrFun hproj ⟨t, ht⟩
      dsimp only [proj] at h1
      have hlt : (t : ℕ) < (InfiniteWord.infSlice w a L).length := by
        rw [InfiniteWord.length_infSlice]; exact t.isLt
      have hlt' : (t : ℕ) < (InfiniteWord.infSlice w b L).length := by
        rw [InfiniteWord.length_infSlice]; exact t.isLt
      rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt',
        InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at h1
      exact h1
    have hcard_sub : Fintype.card {t : Fin L // t ∉ D r} = L - (D r).card := by
      have h1 : Fintype.card {t : Fin L // t ∉ D r} = ((D r)ᶜ : Finset (Fin L)).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨t, ht⟩ ↦ ⟨t, Finset.mem_compl.mpr ht⟩
            invFun := fun ⟨t, ht⟩ ↦ ⟨t, Finset.mem_compl.mp ht⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [h1, Finset.card_compl, Fintype.card_fin]
    calc (A r).ncard = (proj '' A r).ncard := (hinj.ncard_image).symm
      _ ≤ Fintype.card ({t : Fin L // t ∉ D r} → ZMod 2) :=
          (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
            (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
      _ = 2 ^ (L - (D r).card) := by rw [Fintype.card_fun, ZMod.card, hcard_sub]
      _ ≤ 2 ^ (L - (L - k) / P) :=
          Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (hD_card r) L)
  -- Step 4: Union over all `r : Fin P` to obtain the global complexity upper bound.
  have hcover : InfiniteWord.oneSidedLanguageOfLength w L ⊆ ⋃ r : Fin P, A r := by
    rintro u ⟨a, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨a % P, Nat.mod_lt a hP_pos⟩, a, rfl, rfl⟩
  have hA_fin : ∀ r : Fin P, (A r).Finite := fun r ↦
    (InfiniteWord.oneSidedLanguageOfLength_finite w L).subset fun u ⟨a, _, hu⟩ ↦ ⟨a, hu⟩
  have hbiUnion : (⋃ r : Fin P, A r) = ⋃ r ∈ (Finset.univ : Finset (Fin P)), A r := by
    ext u; simp
  rw [InfiniteWord.oneSidedComplexity_def]
  calc (InfiniteWord.oneSidedLanguageOfLength w L).ncard
      ≤ (⋃ r : Fin P, A r).ncard := Set.ncard_le_ncard hcover (Set.finite_iUnion hA_fin)
    _ = (⋃ r ∈ (Finset.univ : Finset (Fin P)), A r).ncard := by rw [hbiUnion]
    _ ≤ ∑ r : Fin P, (A r).ncard := ncard_biUnion_le_sum (Finset.univ : Finset (Fin P)) A
    _ ≤ ∑ _r : Fin P, 2 ^ (L - (L - k) / P) := Finset.sum_le_sum fun r _ ↦ hA_card r
    _ = P * 2 ^ (L - (L - k) / P) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Garrabrant–Pak mod-2 subword complexity bound.** If `f : ℤ⟦X⟧` is integer D-finite, then
there exist `k` and `P > 0` such that the length-`L` subword complexity of the modulo-2
coefficient sequence `n ↦ ([X^n] f : ZMod 2)` is bounded by `P * 2 ^ (L - (L - k) / P)` for every
`L : ℕ`. -/
theorem oneSidedComplexity_modTwo_le_of_isIntDFinite {f : ℤ⟦X⟧} (hf : IsIntDFinite f) :
    ∃ (k P : ℕ), 0 < P ∧ ∀ L : ℕ,
      InfiniteWord.oneSidedComplexity (fun n ↦ ((coeff n f : ℤ) : ZMod 2)) L ≤
        P * 2 ^ (L - (L - k) / P) := by
  obtain ⟨k, P, r₀, i_min, coeff₂, hP_pos, hr₀_lt, hrec⟩ :=
    exists_modTwo_periodic_recurrence hf
  exact ⟨k, P, hP_pos, oneSidedComplexity_le_of_modTwo_periodic_recurrence
    (fun n ↦ ((coeff n f : ℤ) : ZMod 2)) hP_pos hr₀_lt hrec⟩

/-- The modulo-2 subword complexity of an integer D-finite power series is `o(2^n)`. -/
theorem tendsto_oneSidedComplexity_modTwo_div_two_pow_zero {f : ℤ⟦X⟧} (hf : IsIntDFinite f) :
    Filter.Tendsto
      (fun n ↦ (InfiniteWord.oneSidedComplexity (fun m ↦ ((coeff m f : ℤ) : ZMod 2)) n : ℝ) /
        (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
  obtain ⟨k, P, hP_pos, hbound⟩ := oneSidedComplexity_modTwo_le_of_isIntDFinite hf
  have hdiv_top : Tendsto (fun n : ℕ ↦ (n - k) / P) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨k + M * P, fun n hn ↦ ?_⟩
    have h1 : M * P ≤ n - k := by omega
    exact (Nat.le_div_iff_mul_le hP_pos).mpr h1
  have hpow_top : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((n - k) / P)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hdiv_top
  have hupper_zero : Tendsto (fun n : ℕ ↦ (P : ℝ) / (2 : ℝ) ^ ((n - k) / P)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow_top
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hupper_zero
  have hle : (InfiniteWord.oneSidedComplexity (fun m ↦ ((coeff m f : ℤ) : ZMod 2)) n : ℝ) ≤
      (P : ℝ) * (2 : ℝ) ^ (n - (n - k) / P) := by
    exact_mod_cast hbound n
  have hsub_le : (n - k) / P ≤ n := (Nat.div_le_self (n - k) P).trans (Nat.sub_le n k)
  have hpow_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ ((n - k) / P) * (2 : ℝ) ^ (n - (n - k) / P) := by
    rw [← pow_add, Nat.add_sub_of_le hsub_le]
  calc (InfiniteWord.oneSidedComplexity (fun m ↦ ((coeff m f : ℤ) : ZMod 2)) n : ℝ) / (2 : ℝ) ^ n
      ≤ (P : ℝ) * (2 : ℝ) ^ (n - (n - k) / P) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hle (by positivity)
    _ = (P : ℝ) / (2 : ℝ) ^ ((n - k) / P) := by
        rw [hpow_eq, mul_div_mul_right _ _ (by positivity)]

/-- Any integer formal power series whose modulo-2 coefficient sequence has full subword
complexity `2 ^ n` for all `n` is not integer D-finite. -/
theorem not_isIntDFinite_of_oneSidedComplexity_modTwo_eq_two_pow {f : ℤ⟦X⟧}
    (h : ∀ n, InfiniteWord.oneSidedComplexity (fun m ↦ ((coeff m f : ℤ) : ZMod 2)) n = 2 ^ n) :
    ¬ IsIntDFinite f := by
  intro hf
  have h0 := tendsto_oneSidedComplexity_modTwo_div_two_pow_zero hf
  have h1 : Tendsto
      (fun n ↦ (InfiniteWord.oneSidedComplexity (fun m ↦ ((coeff m f : ℤ) : ZMod 2)) n : ℝ) /
        (2 : ℝ) ^ n)
      atTop (nhds 1) := by
    have hfun : (fun n ↦
        (InfiniteWord.oneSidedComplexity (fun m ↦ ((coeff m f : ℤ) : ZMod 2)) n : ℝ) /
          (2 : ℝ) ^ n) =
        fun _ ↦ (1 : ℝ) := by
      funext n
      rw [h n]
      push_cast
      exact div_self (by positivity)
    rw [hfun]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

end ModTwoComplexity

/-! ### Part 5: Geometric and super-exponential integer series examples -/

section Examples

/-- The integer geometric formal power series `∑_{n ≥ 0} Xⁿ ∈ ℤ⟦X⟧`. -/
@[expose] def geomInt : ℤ⟦X⟧ := mk fun _ ↦ 1

/-- Unfolding lemma for `PowerSeries.geomInt`. -/
theorem geomInt_def : geomInt = mk fun _ ↦ 1 := rfl

/-- Coefficient formula for `PowerSeries.geomInt`. -/
@[simp]
theorem coeff_geomInt (n : ℕ) : coeff n geomInt = 1 := coeff_mk n _

/-- The geometric series `geomInt = ∑ Xⁿ` is integer D-finite (`a_n - a_{n - 1} = 0`). -/
theorem isIntDFinite_geomInt : IsIntDFinite geomInt :=
  ⟨1, ![1, -1], by simp, fun n _ ↦ by
    simp [Fin.sum_univ_two]⟩

/-- `geomInt` is fixed by the even bisection `PowerSeries.cartier ℤ 2 0`. -/
theorem cartier_two_zero_geomInt : cartier ℤ 2 0 geomInt = geomInt := by
  ext n; simp [coeff_cartier]

/-- The modulo-2 coefficient sequence of `geomInt` has subword complexity identically `1`. -/
theorem oneSidedComplexity_modTwo_geomInt (n : ℕ) :
    InfiniteWord.oneSidedComplexity (fun m ↦ ((coeff m geomInt : ℤ) : ZMod 2)) n = 1 := by
  have hlang : InfiniteWord.oneSidedLanguageOfLength
      (fun m ↦ ((coeff m geomInt : ℤ) : ZMod 2)) n = {List.replicate n (1 : ZMod 2)} := by
    ext u
    simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      rw [InfiniteWord.getElem_infSlice, List.getElem_replicate, coeff_geomInt, Int.cast_one]
    · rintro rfl
      refine ⟨0, List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
      rw [InfiniteWord.getElem_infSlice, List.getElem_replicate, coeff_geomInt, Int.cast_one]
  rw [InfiniteWord.oneSidedComplexity_def, hlang, Set.ncard_singleton]

/-- The super-exponential integer power series `∑_{n ≥ 0} 2^(n²) Xⁿ ∈ ℤ⟦X⟧`. -/
@[expose] def superExpInt : ℤ⟦X⟧ := mk fun n ↦ (2 : ℤ) ^ (n ^ 2)

/-- Unfolding lemma for `PowerSeries.superExpInt`. -/
theorem superExpInt_def : superExpInt = mk fun n ↦ (2 : ℤ) ^ (n ^ 2) := rfl

/-- Coefficient formula for `PowerSeries.superExpInt`. -/
@[simp]
theorem coeff_superExpInt (n : ℕ) : coeff n superExpInt = (2 : ℤ) ^ (n ^ 2) := coeff_mk n _

/-- Mapping `superExpInt` into `ℚ⟦X⟧` recovers `PowerSeries.superExpSeries`. -/
theorem map_superExpInt_rat : map (Int.castRingHom ℚ) superExpInt = superExpSeries := by
  ext n
  simp [coeff_superExpSeries]

/-- The super-exponential series `superExpInt = ∑ 2^(n²) Xⁿ` is not integer D-finite. -/
theorem not_isIntDFinite_superExpInt : ¬ IsIntDFinite superExpInt := by
  rw [isIntDFinite_iff_isDFinite_rat, map_superExpInt_rat]
  exact not_isDFinite_superExpSeries

end Examples

end PowerSeries
