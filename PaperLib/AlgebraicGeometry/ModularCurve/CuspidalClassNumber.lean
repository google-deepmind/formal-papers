/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved. Released under Apache 2.0 license
as described in the file LICENSE. Authors: The PaperLib contributors -/
module

public import PaperLib.AlgebraicGeometry.ModularCurve.CuspidalGroup

import PaperLib.AlgebraicGeometry.EllipticCurve.ModularCurve.Gamma1SiegelSaturation
import Mathlib.Tactic.NormNum

/-!
# Takagi–Yu Cuspidal Class Number Formula for $X_1(p)$

For every prime $p \ge 5$, Takagi (1992) and Yu (1980) proved that the order of the cuspidal group
$\mathcal{C}(\Gamma_1(p))$ of the compactified modular curve $X_1(p)$ equals
\[
  h_1(p) = \Bigl( p \prod_{\substack{\chi \bmod p \\ \chi \ne 1,\, \chi(-1) = 1}}
    \frac{1}{4} B_{2,\chi} \Bigr)^2,
\]
formalized in `PaperLib.AlgebraicGeometry.ModularCurve.CuspidalGroup` as
`CongruenceSubgroup.takagiCuspidalFormula p`.

This module proves `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime` unconditionally
under standard Lean axioms from the prime-level Siegel-unit index and saturation theory in
`PaperLib.AlgebraicGeometry.EllipticCurve.ModularCurve.Gamma1SiegelSaturation`, derives its
finiteness, positivity, product/norm-square identities, Picard-group embedding, and full-lattice
generation corollaries, and proves direct level-$5$ base-case theorems alongside level-$3$ sharpness
witnesses for the hypothesis $5 \le p$ under standard Lean axioms.

## Main declarations

* `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`: unconditional theorem stating
  `(Nat.card (cuspidalGroup (Gamma1 p)) : ℂ) = takagiCuspidalFormula p` for every prime `p ≥ 5`.
* `CongruenceSubgroup.natCard_cuspidalGroup_Gamma1_prime_ne_zero`,
  `CongruenceSubgroup.natCard_cuspidalGroup_Gamma1_prime_pos`,
  `CongruenceSubgroup.finite_cuspidalGroup_Gamma1_prime`,
  `CongruenceSubgroup.natCard_cuspidalGroup_Gamma1_prime_eq`,
  `CongruenceSubgroup.natCard_cuspidalGroup_Gamma1_prime_eq_normSq`,
  `CongruenceSubgroup.natCard_cuspidalGroup_Gamma1_prime_eq_re`,
  `CongruenceSubgroup.finite_range_cuspidalGroupToPicZero_Gamma1_prime`,
  `CongruenceSubgroup.natCard_range_cuspidalGroupToPicZero_Gamma1_prime`,
  `CongruenceSubgroup.principalCuspidalDivisors_Gamma1_eq_range_of_det`,
  `CongruenceSubgroup.exists_pos_mul_takagiCuspidalFormula_eq_natAbs_det`:
  corollaries of the Takagi–Yu formula proved under standard Lean axioms.
* `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_five`,
  `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_five_pos`,
  `CongruenceSubgroup.finite_cuspidalGroup_Gamma1_five`,
  `CongruenceSubgroup.principalCuspidalDivisors_Gamma1_five_eq_top`: direct level-`5` base
  cases proved under standard Lean axioms.
* `CongruenceSubgroup.not_takagi_cuspidalClassNumber_Gamma1_three`,
  `CongruenceSubgroup.not_forall_prime_takagi_cuspidalClassNumber`,
  `CongruenceSubgroup.takagiCuspidalFormula_two`: level-`3` sharpness witnesses for
  `5 ≤ p` and exact level-`2` evaluation proved under standard Lean axioms.

## References

* Elvira Lupoian, *Modular Units on $X_{1}( p)$ and Quotients of the Cuspidal Group*,
  arXiv:2502.04084 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace CongruenceSubgroup

open Complex ModularForm Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
open TauCeti.RiemannSurface
open scoped MatrixGroups

/-! ### Takagi–Yu cuspidal class number formula -/

/-- **Takagi–Yu Cuspidal Class Number Formula for `X₁(p)` (T. Takagi 1992, J. Algebra 151(2),
348–374, Thm. 4.1; J. Yu 1980, Math. Ann. 252, 197–216, Thm. 5).** For every prime `p ≥ 5`, the
order of the cuspidal group `cuspidalGroup (Gamma1 p)` equals
`(p * ∏_{χ ≠ 1, χ(-1) = 1} (1/4) B_{2,χ})²` (formalized as `takagiCuspidalFormula p`). -/
theorem takagi_cuspidalClassNumber_Gamma1_prime {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    (Nat.card (cuspidalGroup (Gamma1 p)) : ℂ) = takagiCuspidalFormula p :=
  PaperLib.CongruenceSubgroup.natCard_cuspidalGroup_Gamma1_prime_eq_takagi hp hp5

/-! ### Corollaries of the Takagi–Yu formula -/

/-- For every prime `p ≥ 5`, `Nat.card (cuspidalGroup (Gamma1 p))` is nonzero. -/
theorem natCard_cuspidalGroup_Gamma1_prime_ne_zero {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.card (cuspidalGroup (Gamma1 p)) ≠ 0 := by
  intro h0
  have hcast : (Nat.card (cuspidalGroup (Gamma1 p)) : ℂ) = 0 := by simp [h0]
  rw [takagi_cuspidalClassNumber_Gamma1_prime hp hp5] at hcast
  exact takagiCuspidalFormula_ne_zero_of_prime hp hcast

/-- For every prime `p ≥ 5`, `Nat.card (cuspidalGroup (Gamma1 p))` is strictly positive. -/
theorem natCard_cuspidalGroup_Gamma1_prime_pos {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    0 < Nat.card (cuspidalGroup (Gamma1 p)) :=
  Nat.pos_of_ne_zero (natCard_cuspidalGroup_Gamma1_prime_ne_zero hp hp5)

/-- For every prime `p ≥ 5`, the cuspidal group `cuspidalGroup (Gamma1 p)` is finite. -/
theorem finite_cuspidalGroup_Gamma1_prime {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    Finite (cuspidalGroup (Gamma1 p)) :=
  Nat.finite_of_card_ne_zero (natCard_cuspidalGroup_Gamma1_prime_ne_zero hp hp5)

/-- Expanded `finprod` form of the Takagi–Yu cuspidal class number formula for `X₁(p)`. -/
theorem natCard_cuspidalGroup_Gamma1_prime_eq {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    (Nat.card (cuspidalGroup (Gamma1 p)) : ℂ) =
      ((p : ℂ) * ∏ᶠ χ : {χ : DirichletCharacter ℂ p // χ.Even ∧ χ ≠ 1},
        (1 / 4 : ℂ) * χ.val.generalizedBernoulli 2) ^ 2 :=
  (takagi_cuspidalClassNumber_Gamma1_prime hp hp5).trans (takagiCuspidalFormula_def p)

/-- Real-valued norm-square form of the Takagi–Yu cuspidal class number formula for `X₁(p)`. -/
theorem natCard_cuspidalGroup_Gamma1_prime_eq_normSq {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    (Nat.card (cuspidalGroup (Gamma1 p)) : ℝ) =
      Complex.normSq ((p : ℂ) * ∏ᶠ χ : {χ : DirichletCharacter ℂ p // χ.Even ∧ χ ≠ 1},
        (1 / 4 : ℂ) * χ.val.generalizedBernoulli 2) := by
  have heq := natCard_cuspidalGroup_Gamma1_prime_eq hp hp5
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) heq
  simpa [Complex.norm_natCast, Complex.normSq_eq_norm_sq] using hnorm

/-- Real-part identity for `Nat.card (cuspidalGroup (Gamma1 p))` from the Takagi–Yu formula. -/
theorem natCard_cuspidalGroup_Gamma1_prime_eq_re {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    (Nat.card (cuspidalGroup (Gamma1 p)) : ℝ) = (takagiCuspidalFormula p).re := by
  have hre := congrArg Complex.re (takagi_cuspidalClassNumber_Gamma1_prime hp hp5)
  simpa using hre

/-- For every prime `p ≥ 5`, the image of `cuspidalGroup (Gamma1 p)` inside `Pic⁰(X₁(p))`
is finite. -/
theorem finite_range_cuspidalGroupToPicZero_Gamma1_prime {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    Finite (cuspidalGroupToPicZero (Gamma1 p)).range := by
  have : Finite (cuspidalGroup (Gamma1 p)) := finite_cuspidalGroup_Gamma1_prime hp hp5
  exact Finite.of_surjective
    (fun x : cuspidalGroup (Gamma1 p) ↦
      (⟨cuspidalGroupToPicZero (Gamma1 p) x, x, rfl⟩ :
        (cuspidalGroupToPicZero (Gamma1 p)).range))
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

/-- For every prime `p ≥ 5`, the image of `cuspidalGroup (Gamma1 p)` inside `Pic⁰(X₁(p))`
has cardinality `takagiCuspidalFormula p`. -/
theorem natCard_range_cuspidalGroupToPicZero_Gamma1_prime {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    (Nat.card (cuspidalGroupToPicZero (Gamma1 p)).range : ℂ) = takagiCuspidalFormula p := by
  have heq : cuspidalGroup (Gamma1 p) ≃ (cuspidalGroupToPicZero (Gamma1 p)).range :=
    Equiv.ofBijective
      (fun x ↦ ⟨cuspidalGroupToPicZero (Gamma1 p) x, x, rfl⟩)
      ⟨fun _ _ h ↦ cuspidalGroupToPicZero_injective (Gamma1 p) (congrArg Subtype.val h),
        fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  rw [← Nat.card_congr heq]
  exact takagi_cuspidalClassNumber_Gamma1_prime hp hp5

/-- If modular units `u` on `X₁(p)` (`p ≥ 5` prime) have cusp-order determinant matching
`takagiCuspidalFormula p`, then `u` generates the entire group of principal cuspidal divisors
`principalCuspidalDivisors (Gamma1 p)`. -/
theorem principalCuspidalDivisors_Gamma1_eq_range_of_det {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c₀ : ((Gamma1 p).map sl2zToPSL2R).CuspOrbit}
    {c : ι → ((Gamma1 p).map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (u : ι → ModularForm.modularUnitSubgroup (Gamma1 p))
    (hdet : ((Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom (Gamma1 p) (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors (Gamma1 p)) : WeilDivisor _)
        (ofCusp (c i))).det.natAbs : ℂ) = takagiCuspidalFormula p) :
    (LinearMap.range (cuspidalDivisorsMap u)).toAddSubgroup =
      principalCuspidalDivisors (Gamma1 p) := by
  have hdet_ne : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom (Gamma1 p) (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors (Gamma1 p)) : WeilDivisor _)
        (ofCusp (c i))).det ≠ 0 := by
    intro h0
    apply takagiCuspidalFormula_ne_zero_of_prime hp
    rw [← hdet, h0, Int.natAbs_zero, Nat.cast_zero]
  have hcard : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom (Gamma1 p) (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors (Gamma1 p)) : WeilDivisor _)
        (ofCusp (c i))).det.natAbs = Nat.card (cuspidalGroup (Gamma1 p)) :=
    Nat.cast_injective (R := ℂ)
      (hdet.trans (takagi_cuspidalClassNumber_Gamma1_prime hp hp5).symm)
  exact range_cuspidalDivisorsMap_eq_of_natAbs_det_eq_natCard hc_inj hc_surj u hdet_ne hcard

/-- For any nondegenerate cusp-order determinant `|det M|` of modular units on `X₁(p)` (`p ≥ 5`
prime), `takagiCuspidalFormula p` divides `|det M|` as a positive integer multiple. -/
theorem exists_pos_mul_takagiCuspidalFormula_eq_natAbs_det {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c₀ : ((Gamma1 p).map sl2zToPSL2R).CuspOrbit}
    {c : ι → ((Gamma1 p).map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (u : ι → ModularForm.modularUnitSubgroup (Gamma1 p))
    (hdet : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom (Gamma1 p) (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors (Gamma1 p)) : WeilDivisor _)
        (ofCusp (c i))).det ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ (k : ℂ) * takagiCuspidalFormula p =
      ((Matrix.of fun i j : ι ↦ WeilDivisor.coeff
        ((ModularForm.modularUnitDivisorHom (Gamma1 p) (Additive.ofMul (u j)) :
          ModularForm.cuspidalDivisors (Gamma1 p)) : WeilDivisor _)
          (ofCusp (c i))).det.natAbs : ℂ) := by
  obtain ⟨k, hk⟩ := natCard_cuspidalGroup_dvd_natAbs_det hc_inj hc_surj u hdet
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    exact (Int.natAbs_ne_zero.mpr hdet) hk
  refine ⟨k, Nat.pos_of_ne_zero hk_ne, ?_⟩
  rw [← takagi_cuspidalClassNumber_Gamma1_prime hp hp5, ← Nat.cast_mul, mul_comm, ← hk]

/-! ### Direct base cases and sharpness witnesses under standard Lean axioms -/

/-- **Unconditional Level-`5` Base Case.** At `p = 5`, both `Nat.card (cuspidalGroup (Gamma1 5))`
and `takagiCuspidalFormula 5` equal `1` under standard Lean axioms. -/
theorem takagi_cuspidalClassNumber_Gamma1_five :
    (Nat.card (cuspidalGroup (Gamma1 5)) : ℂ) = takagiCuspidalFormula 5 := by
  rw [cuspidalGroup_Gamma1_five_trivial.2, takagiCuspidalFormula_five, Nat.cast_one]

/-- **Unconditional Positivity at Level `5`.** The cuspidal group `cuspidalGroup (Gamma1 5)` has
strictly positive cardinality under standard Lean axioms. -/
theorem takagi_cuspidalClassNumber_Gamma1_five_pos :
    0 < Nat.card (cuspidalGroup (Gamma1 5)) := by
  rw [cuspidalGroup_Gamma1_five_trivial.2]
  exact Nat.zero_lt_one

/-- **Unconditional Finiteness at Level `5`.** The cuspidal group `cuspidalGroup (Gamma1 5)` is
finite under standard Lean axioms. -/
theorem finite_cuspidalGroup_Gamma1_five : Finite (cuspidalGroup (Gamma1 5)) :=
  Nat.finite_of_card_ne_zero takagi_cuspidalClassNumber_Gamma1_five_pos.ne'

/-- **Unconditional Principal Cuspidal Divisors at Level `5`.** Every degree-zero cuspidal
divisor on `X₁(5)` is principal under standard Lean axioms. -/
theorem principalCuspidalDivisors_Gamma1_five_eq_top :
    principalCuspidalDivisors (Gamma1 5) = ⊤ := by
  have : Subsingleton (cuspidalGroup (Gamma1 5)) := cuspidalGroup_Gamma1_five_trivial.1
  rw [eq_top_iff]
  intro D _
  exact (QuotientAddGroup.eq_zero_iff D).mp (Subsingleton.elim _ _)

/-- **Sharpness of `5 ≤ p` at Prime `p = 3`.** Although `3` is an odd prime,
`Nat.card (cuspidalGroup (Gamma1 3)) = 1 ≠ 9 = takagiCuspidalFormula 3` under standard Lean
axioms. -/
theorem not_takagi_cuspidalClassNumber_Gamma1_three :
    (Nat.card (cuspidalGroup (Gamma1 3)) : ℂ) ≠ takagiCuspidalFormula 3 := by
  rw [cuspidalGroup_Gamma1_three_trivial.2, takagiCuspidalFormula_three, Nat.cast_one]
  norm_num

/-- **Failure of the Formula Across All Primes Without `5 ≤ p`.** There is no unconditional
extension of the Takagi–Yu formula to arbitrary primes `p` under standard Lean axioms. -/
theorem not_forall_prime_takagi_cuspidalClassNumber :
    ¬ ∀ (p : ℕ) [NeZero p], p.Prime →
      (Nat.card (cuspidalGroup (Gamma1 p)) : ℂ) = takagiCuspidalFormula p :=
  fun h ↦ not_takagi_cuspidalClassNumber_Gamma1_three (h 3 Nat.prime_three)

/-- **Evaluation of the Takagi Formula at `p = 2`.** Since `ZMod 2` admits no nontrivial even
Dirichlet characters, `takagiCuspidalFormula 2 = 4` under standard Lean axioms. -/
theorem takagiCuspidalFormula_two : takagiCuspidalFormula 2 = 4 := by
  have hempty : IsEmpty {χ : DirichletCharacter ℂ 2 // χ.Even ∧ χ ≠ 1} := by
    refine ⟨fun ⟨χ, _, hne⟩ ↦ hne ?_⟩
    refine DFunLike.ext _ _ fun x ↦ ?_
    fin_cases x
    · change χ 0 = (1 : DirichletCharacter ℂ 2) 0
      rw [MulChar.map_nonunit _ (by decide), MulChar.map_nonunit _ (by decide)]
    · change χ 1 = (1 : DirichletCharacter ℂ 2) 1
      rw [MulChar.map_one, MulChar.map_one]
  rw [takagiCuspidalFormula_def, finprod_of_isEmpty, mul_one]
  norm_num

end CongruenceSubgroup

end
