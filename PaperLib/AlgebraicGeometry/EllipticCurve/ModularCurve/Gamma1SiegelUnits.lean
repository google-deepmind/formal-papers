/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved. Released under Apache 2.0 license
as described in the file LICENSE. Authors: The PaperLib contributors -/
module

public import PaperLib.AlgebraicGeometry.ModularCurve.CuspidalGroup
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Congruence

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Level Siegel Units on the Modular Curve `X₁(p)`

For a prime $p \ge 5$, let $h := (p - 1) / 2$ and define the two families of level-$p$ Siegel
functions
$$E_a(\tau) := \prod_{k = 0}^{p - 1} g_{(a/p,\, k/p)}(\tau), \qquad
  F_a(\tau) := g_{(0,\, a/p)}(\tau) \qquad (1 \le a \le h).$$
A product $\prod_{a=1}^h E_a(\tau)^{e_a} \prod_{a=1}^h F_a(\tau)^{f_a}$ with integer exponents
$(e, f) \in \mathbb{Z}^h \times \mathbb{Z}^h$ descends to a modular unit on $X_1(p)$ if and only if
$(e, f)$ belongs to the index-$12 p^2$ sublattice `CongruenceSubgroup.gamma1SiegelLattice p`
defined by
$$12 \mid p \sum_{a=1}^h e_a + \sum_{a=1}^h f_a, \qquad
  p \mid \sum_{a=1}^h a^2 e_a, \qquad
  p \mid \sum_{a=1}^h a^2 f_a.$$
We establish exact $T$-transformation laws, both directions of the modular-unit characterization,
the resulting group homomorphism into `ModularForm.modularUnitSubgroup (Gamma1 p)` and its subgroup
of principal cuspidal divisors, and exact cusp-order formulas in terms of the second Bernoulli
polynomial $B_2(\{x\})$, together with the vanishing of the divisor of the all-ones product
$\prod_{a=1}^h E_a F_a$.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CongruenceSubgroup.siegelE`, `PaperLib.CongruenceSubgroup.siegelF`,
  `PaperLib.CongruenceSubgroup.siegelEFProd`: the Siegel building blocks $E_a$, $F_a$, and their
  integer-exponent products on $\mathbb{H}$.
* `PaperLib.CongruenceSubgroup.gamma1SiegelLattice`: the exponent lattice of index $12 p^2$.
* `PaperLib.CongruenceSubgroup.gamma1SiegelUnit`,
  `PaperLib.CongruenceSubgroup.gamma1SiegelUnitHom`,
  `PaperLib.CongruenceSubgroup.gamma1SiegelPrincipalDivisors`: bundled modular units and their
  principal cuspidal divisor subgroup.

## Main results

* `PaperLib.CongruenceSubgroup.index_gamma1SiegelLattice`: exact index $12 p^2$ of the exponent
  lattice.
* `PaperLib.CongruenceSubgroup.siegelF_apply_add_one`,
  `PaperLib.CongruenceSubgroup.siegelE_apply_add_one`: exact $T$-transformation formulas for $F_a$
  and $E_a$.
* `PaperLib.CongruenceSubgroup.isModularUnit_siegelEFProd_iff`: necessary and sufficient lattice
  criterion for a product of $E_a$ and $F_a$ to be a modular unit for $\Gamma_1(p)$.
* `PaperLib.CongruenceSubgroup.coeff_gamma1SiegelUnit_of_dvd`,
  `PaperLib.CongruenceSubgroup.coeff_gamma1SiegelUnit_of_not_dvd`,
  `PaperLib.CongruenceSubgroup.gamma1SiegelUnit_ones_divisor_eq_zero`: exact cusp-order formulas
  and triviality of the divisor of the all-ones product.

## References

* D. S. Kubert and S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Springer-Verlag, New York–Berlin, 1981.
* T. Takagi, *The cuspidal class number formula for the modular curves $X_1(p)$*, J. Algebra
  151(2) (1992), 348–374.
-/

public noncomputable section

open Complex hiding Gamma
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm MulAction
open OnePoint Set Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
open TauCeti.RiemannSurface UpperHalfPlane
open scoped MatrixGroups

namespace PaperLib.CongruenceSubgroup

/-! ### Prime-level Siegel functions `E_a`, `F_a`, and their products -/

/-- The level-`p` Siegel product `E_a(τ) = ∏_{k=0}^{p-1} g_{(a/p, k/p)}(τ)`. -/
def siegelE (p a : ℕ) (τ : ℂ) : ℂ :=
  ∏ k : Fin p, TauCeti.ModularForm.siegelFunction ![(a : ℝ) / p, (k : ℝ) / p] τ

/-- Unfolding definition of `CongruenceSubgroup.siegelE`. -/
theorem siegelE_def (p a : ℕ) (τ : ℂ) :
    siegelE p a τ =
      ∏ k : Fin p, TauCeti.ModularForm.siegelFunction ![(a : ℝ) / p, (k : ℝ) / p] τ := by
  rfl

/-- The level-`p` Siegel function `F_a(τ) = g_{(0, a/p)}(τ)`. -/
def siegelF (p a : ℕ) (τ : ℂ) : ℂ :=
  TauCeti.ModularForm.siegelFunction ![0, (a : ℝ) / p] τ

/-- Unfolding definition of `CongruenceSubgroup.siegelF`. -/
theorem siegelF_def (p a : ℕ) (τ : ℂ) :
    siegelF p a τ = TauCeti.ModularForm.siegelFunction ![0, (a : ℝ) / p] τ := by
  rfl

/-- The integer-exponent product
`∏_{a=1}^{(p-1)/2} E_a(τ)^{e_a} * ∏_{a=1}^{(p-1)/2} F_a(τ)^{f_a}`. -/
def siegelEFProd (p : ℕ) (e f : Fin ((p - 1) / 2) → ℤ) (τ : ℂ) : ℂ :=
  (∏ a : Fin ((p - 1) / 2), siegelE p (a.val + 1) τ ^ e a) *
    (∏ a : Fin ((p - 1) / 2), siegelF p (a.val + 1) τ ^ f a)

/-- Unfolding definition of `CongruenceSubgroup.siegelEFProd`. -/
theorem siegelEFProd_def (p : ℕ) (e f : Fin ((p - 1) / 2) → ℤ) (τ : ℂ) :
    siegelEFProd p e f τ =
      (∏ a : Fin ((p - 1) / 2), siegelE p (a.val + 1) τ ^ e a) *
        (∏ a : Fin ((p - 1) / 2), siegelF p (a.val + 1) τ ^ f a) := by
  rfl

private theorem div_prime_ne_intCast {p a : ℕ} (ha0 : 0 < a) (hap : a < p) (t : ℤ) :
    (a : ℝ) / (p : ℝ) ≠ (t : ℝ) := by
  intro h
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (0 : ℝ) < (t : ℝ) := by rw [← h]; positivity
  have h2 : (t : ℝ) < 1 := by rw [← h, div_lt_one hp0]; exact_mod_cast hap
  have ht0 : (0 : ℤ) < t := by exact_mod_cast h1
  have ht1 : t < 1 := by exact_mod_cast h2
  omega

private theorem siegelE_ne_zero {p a : ℕ} (ha0 : 0 < a) (hap : a < p) (τ : ℍ) :
    siegelE p a τ ≠ 0 := by
  rw [siegelE_def]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦
    TauCeti.ModularForm.siegelFunction_ne_zero (fun t ht ↦ ?_) τ.im_pos
  exact div_prime_ne_intCast ha0 hap (t 0) (by simpa using congrFun ht 0)

private theorem siegelF_ne_zero {p a : ℕ} (ha0 : 0 < a) (hap : a < p) (τ : ℍ) :
    siegelF p a τ ≠ 0 := by
  rw [siegelF_def]
  refine TauCeti.ModularForm.siegelFunction_ne_zero (fun t ht ↦ ?_) τ.im_pos
  exact div_prime_ne_intCast ha0 hap (t 1) (by simpa using congrFun ht 1)

/-- For every integer `p ≥ 5`, every integer-exponent product `siegelEFProd p e f` is nonvanishing
on `ℍ`. -/
theorem siegelEFProd_ne_zero {p : ℕ} (hp5 : 5 ≤ p)
    (e f : Fin ((p - 1) / 2) → ℤ) (τ : ℍ) : siegelEFProd p e f τ ≠ 0 := by
  rw [siegelEFProd_def]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ zpow_ne_zero _ ?_)
    (Finset.prod_ne_zero_iff.mpr fun a _ ↦ zpow_ne_zero _ ?_)
  · exact siegelE_ne_zero (Nat.succ_pos _) (by omega) τ
  · exact siegelF_ne_zero (Nat.succ_pos _) (by omega) τ

/-! ### Exponent lattice and its index `12 * p ^ 2` -/

/-- The exponent sublattice of `(Fin ((p - 1) / 2) → ℤ) × (Fin ((p - 1) / 2) → ℤ)` cutting out
`Γ₁(p)`-invariant products of `siegelE` and `siegelF`. -/
def gamma1SiegelLattice (p : ℕ) :
    AddSubgroup ((Fin ((p - 1) / 2) → ℤ) × (Fin ((p - 1) / 2) → ℤ)) where
  carrier := {ef |
    ((12 : ℤ) ∣ (p : ℤ) * (∑ a, ef.1 a) + ∑ a, ef.2 a) ∧
    ((p : ℤ) ∣ ∑ a, ((a.val + 1 : ℤ) ^ 2) * ef.1 a) ∧
    ((p : ℤ) ∣ ∑ a, ((a.val + 1 : ℤ) ^ 2) * ef.2 a)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib,
      mul_add] at hx hy ⊢
    refine ⟨?_, dvd_add hx.2.1 hy.2.1, dvd_add hx.2.2 hy.2.2⟩
    rw [show (p : ℤ) * ∑ a, x.1 a + (p : ℤ) * ∑ a, y.1 a + (∑ a, x.2 a + ∑ a, y.2 a) =
        ((p : ℤ) * ∑ a, x.1 a + ∑ a, x.2 a) + ((p : ℤ) * ∑ a, y.1 a + ∑ a, y.2 a) by ring]
    exact dvd_add hx.1 hy.1
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Finset.sum_neg_distrib,
      mul_neg] at hx ⊢
    refine ⟨?_, dvd_neg.mpr hx.2.1, dvd_neg.mpr hx.2.2⟩
    rw [show -((p : ℤ) * ∑ a, x.1 a) + -∑ a, x.2 a = -((p : ℤ) * ∑ a, x.1 a + ∑ a, x.2 a) by ring]
    exact dvd_neg.mpr hx.1

/-- Membership criterion in `CongruenceSubgroup.gamma1SiegelLattice`. -/
@[simp]
theorem mem_gamma1SiegelLattice {p : ℕ} {e f : Fin ((p - 1) / 2) → ℤ} :
    (e, f) ∈ gamma1SiegelLattice p ↔
      ((12 : ℤ) ∣ (p : ℤ) * (∑ a, e a) + ∑ a, f a) ∧
      ((p : ℤ) ∣ ∑ a, ((a.val + 1 : ℤ) ^ 2) * e a) ∧
      ((p : ℤ) ∣ ∑ a, ((a.val + 1 : ℤ) ^ 2) * f a) := Iff.rfl

private theorem prime_ge_five_mod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 2 = 1 ∧ p % 3 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  · intro h3
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem six_mul_sum_sq_succ (n : ℕ) :
    6 * ∑ i : Fin n, ((i.val + 1 : ℤ) ^ 2) = (n : ℤ) * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private theorem two_mul_sum_range (n : ℕ) :
    2 * ∑ i : Fin n, (i.val : ℤ) = (n : ℤ) * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private theorem six_mul_sum_sq_fin (n : ℕ) :
    6 * ∑ i : Fin n, ((i.val : ℤ) ^ 2) = (n : ℤ) * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

/-- For prime `p ≥ 5`, the all-ones exponent pair belongs to `gamma1SiegelLattice p`. -/
theorem ones_mem_gamma1SiegelLattice {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((fun _ ↦ (1 : ℤ)), (fun _ ↦ (1 : ℤ))) ∈ gamma1SiegelLattice p := by
  obtain ⟨hp2, hp3⟩ := prime_ge_five_mod hp hp5
  set h : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by omega
  have h6 : (6 : ℤ) ∣ (h : ℤ) * (h + 1) := by
    have h2 : (2 : ℤ) ∣ (h : ℤ) * (h + 1) := by
      rcases Nat.even_or_odd h with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (h + 1), by push_cast [hk]; ring⟩
      · exact ⟨h * (k + 1), by push_cast [hk]; ring⟩
    have h3 : (3 : ℤ) ∣ (h : ℤ) * (h + 1) := by
      have hm : h % 3 = 0 ∨ h % 3 = 2 := by omega
      rcases hm with hm | hm
      · exact ⟨((h / 3 : ℕ) : ℤ) * (h + 1), by
          have : (h : ℤ) = 3 * ((h / 3 : ℕ) : ℤ) := by omega
          calc (h : ℤ) * (h + 1) = (3 * ((h / 3 : ℕ) : ℤ)) * (h + 1) := by rw [this]
            _ = 3 * (((h / 3 : ℕ) : ℤ) * (h + 1)) := by ring⟩
      · exact ⟨(h : ℤ) * ((h + 1) / 3 : ℕ), by
          have : (h : ℤ) + 1 = 3 * ((h + 1) / 3 : ℕ) := by omega
          calc (h : ℤ) * (h + 1) = (h : ℤ) * (3 * ((h + 1) / 3 : ℕ)) := by rw [this]
            _ = 3 * ((h : ℤ) * ((h + 1) / 3 : ℕ)) := by ring⟩
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb⟩ := h3
    exact ⟨a - b, by linarith⟩
  obtain ⟨q, hq⟩ := h6
  rw [mem_gamma1SiegelLattice]
  have hsq : (p : ℤ) ∣ ∑ a : Fin h, ((a.val + 1 : ℤ) ^ 2) * 1 := by
    refine ⟨q, ?_⟩
    have h6s := six_mul_sum_sq_succ h
    have hpz : (2 * (h : ℤ) + 1) = (p : ℤ) := by exact_mod_cast hp_eq.symm
    simp only [mul_one]
    linarith [show (h : ℤ) * (h + 1) * (2 * h + 1) = 6 * ((p : ℤ) * q) by rw [hq, hpz]; ring]
  refine ⟨⟨q, ?_⟩, hsq, hsq⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hpz : (p : ℤ) = 2 * h + 1 := by exact_mod_cast hp_eq
  rw [hpz]
  linarith [show (2 * (h : ℤ) + 1) * h + h = 2 * ((h : ℤ) * (h + 1)) by ring]

private def gamma1SiegelModHom (p : ℕ) :
    ((Fin ((p - 1) / 2) → ℤ) × (Fin ((p - 1) / 2) → ℤ)) →+ ZMod 12 × ZMod p × ZMod p where
  toFun ef :=
    ((((p : ℤ) * (∑ a, ef.1 a) + ∑ a, ef.2 a : ℤ) : ZMod 12),
     (((∑ a, ((a.val + 1 : ℤ) ^ 2) * ef.1 a : ℤ) : ZMod p)),
     (((∑ a, ((a.val + 1 : ℤ) ^ 2) * ef.2 a : ℤ) : ZMod p)))
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib, mul_add,
      Int.cast_add]; ring

/-- For prime `p ≥ 5`, `gamma1SiegelLattice p` has index `12 * p ^ 2`. -/
theorem index_gamma1SiegelLattice {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gamma1SiegelLattice p).index = 12 * p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hker : (gamma1SiegelModHom p).ker = gamma1SiegelLattice p := by
    ext ⟨e, f⟩
    simp only [AddMonoidHom.mem_ker, gamma1SiegelModHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, mem_gamma1SiegelLattice]
    rfl
  have hsurj : Function.Surjective (gamma1SiegelModHom p) := by
    rintro ⟨x, y, z⟩
    have hh : 0 < (p - 1) / 2 := by omega
    let i0 : Fin ((p - 1) / 2) := ⟨0, hh⟩
    obtain ⟨hp2, hp3⟩ := prime_ge_five_mod hp hp5
    have h12 : (12 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 12 := (ZMod.natCast_eq_zero_iff 12 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hd
      rcases (show p = 5 ∨ p = 7 ∨ p = 11 by omega) with rfl | rfl | rfl <;> omega
    let c : ℤ := (x.val : ℤ)
    let a : ℤ := (((12 : ZMod p)⁻¹ * y).val : ℤ)
    let b : ℤ := (((12 : ZMod p)⁻¹ * (z - (c : ZMod p))).val : ℤ)
    refine ⟨(Pi.single i0 (12 * a), Pi.single i0 (c + 12 * b)), ?_⟩
    have hsum1 : (∑ i : Fin ((p - 1) / 2),
        (Pi.single i0 (12 * a) : Fin ((p - 1) / 2) → ℤ) i) = 12 * a := by
      simp
    have hsum2 : (∑ i : Fin ((p - 1) / 2),
        (Pi.single i0 (c + 12 * b) : Fin ((p - 1) / 2) → ℤ) i) = c + 12 * b := by
      simp
    have hsq1 : (∑ i : Fin ((p - 1) / 2),
        ((i.val + 1 : ℤ) ^ 2) * (Pi.single i0 (12 * a) : Fin ((p - 1) / 2) → ℤ) i) =
        12 * a := by
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hsq2 : (∑ i : Fin ((p - 1) / 2),
        ((i.val + 1 : ℤ) ^ 2) * (Pi.single i0 (c + 12 * b) : Fin ((p - 1) / 2) → ℤ) i) =
        c + 12 * b := by
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ i0) h
    ext
    · change ((((p : ℤ) * _ + _ : ℤ) : ZMod 12)) = x
      rw [hsum1, hsum2]
      push_cast
      have h12z : (12 : ZMod 12) = 0 := by decide
      simp [h12z, c]
    · change (((_ : ℤ) : ZMod p)) = y
      rw [hsq1]
      push_cast
      have ha : (a : ZMod p) = (12 : ZMod p)⁻¹ * y := by simp [a]
      rw [ha, ← mul_assoc, mul_inv_cancel₀ h12, one_mul]
    · change (((_ : ℤ) : ZMod p)) = z
      rw [hsq2]
      push_cast
      have hb : (b : ZMod p) = (12 : ZMod p)⁻¹ * (z - (c : ZMod p)) := by simp [b]
      rw [hb, ← mul_assoc, mul_inv_cancel₀ h12, one_mul, add_sub_cancel]
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj,
    Nat.card_congr (AddSubgroup.topEquiv.toEquiv), Nat.card_prod, Nat.card_prod,
    Nat.card_zmod, Nat.card_zmod]
  ring

/-! ### Exact `T`-transformation laws -/

/-- Exact `T`-transformation formula for `siegelF p a`. -/
theorem siegelF_apply_add_one (p a : ℕ) (τ : ℂ) :
    siegelF p a (τ + 1) = Complex.exp (Real.pi * Complex.I / 6) * siegelF p a τ := by
  rw [siegelF_def, siegelF_def, TauCeti.ModularForm.siegelFunction_apply_add_one]
  congr 2; ext j; fin_cases j <;> simp

/-- Exact `T`-transformation formula for `siegelE p a` when `p` is prime and `a < p`. -/
theorem siegelE_apply_add_one {p a : ℕ} (hp : p.Prime) (ha : a < p) {τ : ℂ} (hτ : 0 < τ.im) :
    siegelE p a (τ + 1) =
      Complex.exp ((p : ℂ) * (Real.pi * Complex.I / 6)) * (-1 : ℂ) ^ a *
        Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 / p) * siegelE p a τ := by
  have hp0 : 0 < p := hp.pos
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  rw [siegelE_def, siegelE_def]
  simp_rw [TauCeti.ModularForm.siegelFunction_apply_add_one, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hterm (k : Fin p) :
      TauCeti.ModularForm.siegelFunction
          ![(![((a : ℝ) / p), ((k : ℝ) / p)] : Fin 2 → ℝ) 0,
            (![((a : ℝ) / p), ((k : ℝ) / p)] : Fin 2 → ℝ) 0 +
              (![((a : ℝ) / p), ((k : ℝ) / p)] : Fin 2 → ℝ) 1] τ =
        (if p ≤ k.val + a then (-1 : ℂ) * Complex.exp (Real.pi * Complex.I * (a : ℂ) / p) else 1) *
          TauCeti.ModularForm.siegelFunction
            ![(a : ℝ) / p, (((k.val + a) % p : ℕ) : ℝ) / p] τ := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    split_ifs with hge
    · have hmod : (k.val + a) % p = k.val + a - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      have hvec : ![(a : ℝ) / p, (a : ℝ) / p + (k : ℝ) / p] =
          ![(a : ℝ) / p, (((k.val + a) % p : ℕ) : ℝ) / p] +
            fun j ↦ ((![0, 1] : Fin 2 → ℤ) j : ℝ) := by
        ext j; fin_cases j
        · simp
        · simp only [Pi.add_apply, hmod]
          rw [Nat.cast_sub hge]; push_cast; field_simp [hpR]; ring
      rw [hvec, TauCeti.ModularForm.siegelFunction_add_intCast _ ![0, 1] hτ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
        Int.cast_one, zero_mul, zero_sub, one_mul, mul_neg, neg_neg, zero_add, zpow_one]
      congr 2; congr 1; push_cast; ring
    · have hlt : k.val + a < p := Nat.lt_of_not_ge hge
      rw [one_mul, Nat.mod_eq_of_lt hlt]
      congr 1; ext j; fin_cases j
      · simp
      · simp only [Nat.cast_add]; ring_nf
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hcard : (Finset.univ.filter fun k : Fin p ↦ p ≤ k.val + a).card = a := by
    have hbij : (Finset.univ.filter fun k : Fin p ↦ p ≤ k.val + a).card =
        (Finset.Ico (p - a) p).card := by
      refine Finset.card_bij (fun k _ ↦ k.val) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Ico.mpr ⟨by omega, k.isLt⟩
      · rw [Finset.mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hfac :
      (∏ k : Fin p, if p ≤ k.val + a then
          (-1 : ℂ) * Complex.exp (Real.pi * Complex.I * (a : ℂ) / p) else 1) =
        (-1 : ℂ) ^ a * Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 / p) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard, mul_pow,
      ← exp_natCast_mul]
    congr 2; ring
  let σ : Fin p ≃ Fin p :=
    { toFun := fun k ↦ ⟨(k.val + a) % p, Nat.mod_lt _ hp0⟩
      invFun := fun k ↦ ⟨(k.val + (p - a)) % p, Nat.mod_lt _ hp0⟩
      left_inv := fun k ↦ Fin.ext <| by
        change ((k.val + a) % p + (p - a)) % p = k.val
        rw [Nat.mod_add_mod, show k.val + a + (p - a) = k.val + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.isLt]
      right_inv := fun k ↦ Fin.ext <| by
        change ((k.val + (p - a)) % p + a) % p = k.val
        rw [Nat.mod_add_mod, show k.val + (p - a) + a = k.val + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.isLt] }
  have hperm :
      (∏ k : Fin p, TauCeti.ModularForm.siegelFunction
          ![(a : ℝ) / p, (((k.val + a) % p : ℕ) : ℝ) / p] τ) =
        ∏ k : Fin p, TauCeti.ModularForm.siegelFunction ![(a : ℝ) / p, (k : ℝ) / p] τ :=
    Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  rw [hfac, hperm, ← exp_natCast_mul]; ring

/-! ### Forward and converse `Γ₁(p)`-invariance -/

private theorem gamma1_eq_gamma_mul_T_zpow (N : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    ∃ h ∈ Gamma N, γ = h * ModularGroup.T ^ (γ 0 1) := by
  let b : ℤ := γ 0 1
  let h : SL(2, ℤ) := γ * ModularGroup.T ^ (-b)
  refine ⟨h, ?_, by dsimp [h, b]; group⟩
  rw [CongruenceSubgroup.Gamma_mem]
  have h1 := (CongruenceSubgroup.Gamma1_mem N γ).mp hγ
  simp only [h, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_neg,
    Int.cast_zero, Int.cast_one, h1.1, h1.2.1, h1.2.2, b]
  refine ⟨by ring, by ring, by ring, by ring⟩

private theorem smul_T_zpow_invariant {f : ℍ → ℂ}
    (hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ) (k : ℤ) (τ : ℍ) :
    f (ModularGroup.T ^ k • τ) = f τ := by
  induction k using Int.induction_on generalizing τ with
  | zero => simp
  | succ n ih => rw [add_comm (n : ℤ) 1, _root_.zpow_add, zpow_one, mul_smul, hT, ih]
  | pred n ih =>
    have hinv : ∀ w : ℍ, f (ModularGroup.T⁻¹ • w) = f w := fun w ↦ by
      simpa [inv_smul_smul] using (hT (ModularGroup.T⁻¹ • w)).symm
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), _root_.zpow_add, _root_.zpow_neg_one, mul_smul,
      hinv, ih]

private abbrev efIdx (p : ℕ) := (Fin ((p - 1) / 2) × Fin p) ⊕ Fin ((p - 1) / 2)

private def efVec (p : ℕ) : efIdx p → Fin 2 → ℤ
  | Sum.inl (a, k) => ![(a.val + 1 : ℤ), (k.val : ℤ)]
  | Sum.inr a => ![0, (a.val + 1 : ℤ)]

private def efR (p : ℕ) (i : efIdx p) (j : Fin 2) : ℝ :=
  (efVec p i j : ℝ) / (p : ℝ)

private def efExp (p : ℕ) (e f : Fin ((p - 1) / 2) → ℤ) : efIdx p → ℤ
  | Sum.inl (a, _) => e a
  | Sum.inr a => f a

private theorem efR_inl (p : ℕ) (a : Fin ((p - 1) / 2)) (k : Fin p) :
    efR p (Sum.inl (a, k)) = ![((a.val + 1 : ℕ) : ℝ) / p, (k : ℝ) / p] := by
  ext j; fin_cases j <;> simp [efR, efVec]

private theorem efR_inr (p : ℕ) (a : Fin ((p - 1) / 2)) :
    efR p (Sum.inr a) = ![0, ((a.val + 1 : ℕ) : ℝ) / p] := by
  ext j; fin_cases j <;> simp [efR, efVec]

private theorem efR_not_int {p : ℕ} (hp5 : 5 ≤ p) (i : efIdx p) (t : Fin 2 → ℤ) :
    efR p i ≠ fun j ↦ (t j : ℝ) := by
  intro ht
  rcases i with ⟨a, k⟩ | a
  · rw [efR_inl] at ht
    exact div_prime_ne_intCast (p := p) (a := a.val + 1) (Nat.succ_pos _) (by omega) (t 0)
      (by simpa using congrFun ht 0)
  · rw [efR_inr] at ht
    exact div_prime_ne_intCast (p := p) (a := a.val + 1) (Nat.succ_pos _) (by omega) (t 1)
      (by simpa using congrFun ht 1)

private theorem siegelEFProd_eq_prod_efIdx (p : ℕ) (e f : Fin ((p - 1) / 2) → ℤ) (τ : ℂ) :
    siegelEFProd p e f τ =
      ∏ i : efIdx p, TauCeti.ModularForm.siegelFunction (efR p i) τ ^ efExp p e f i := by
  rw [siegelEFProd_def, Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [siegelE_def, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun k _ ↦ by rw [efR_inl, efExp]
  · refine Finset.prod_congr rfl fun a _ ↦ by rw [siegelF_def, efR_inr, efExp]

private theorem prod_zpow_eq_zpow_sum_ne_zero {ι : Type*} (s : Finset ι) {y : ℂ} (hy : y ≠ 0)
    (e : ι → ℤ) : (∏ i ∈ s, y ^ e i) = y ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hy]

private theorem siegelEFProd_apply_add_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (e f : Fin ((p - 1) / 2) → ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    siegelEFProd p e f (τ + 1) =
      (Complex.exp (Real.pi * Complex.I * (((p : ℤ) * (∑ a, e a) + ∑ a, f a : ℤ) : ℂ) / 6) *
        (-1 : ℂ) ^ (∑ a, (a.val + 1 : ℤ) * e a) *
        Complex.exp (Real.pi * Complex.I *
          ((∑ a, ((a.val + 1 : ℤ) ^ 2) * e a : ℤ) : ℂ) / p)) *
      siegelEFProd p e f τ := by
  rw [siegelEFProd_def, siegelEFProd_def]
  have hE :
      (∏ a : Fin ((p - 1) / 2), siegelE p (a.val + 1) (τ + 1) ^ e a) =
        (Complex.exp (Real.pi * Complex.I * (((p : ℤ) * ∑ a, e a : ℤ) : ℂ) / 6) *
          (-1 : ℂ) ^ (∑ a, (a.val + 1 : ℤ) * e a) *
          Complex.exp (Real.pi * Complex.I *
            ((∑ a, ((a.val + 1 : ℤ) ^ 2) * e a : ℤ) : ℂ) / p)) *
        (∏ a : Fin ((p - 1) / 2), siegelE p (a.val + 1) τ ^ e a) := by
    have hstep (a : Fin ((p - 1) / 2)) :
        siegelE p (a.val + 1) (τ + 1) ^ e a =
          (Complex.exp ((p : ℂ) * (Real.pi * Complex.I / 6)) ^ e a *
            ((-1 : ℂ) ^ (a.val + 1)) ^ e a *
            Complex.exp (Real.pi * Complex.I * ((a.val + 1 : ℕ) : ℂ) ^ 2 / p) ^ e a) *
          siegelE p (a.val + 1) τ ^ e a := by
      rw [siegelE_apply_add_one hp (by omega) hτ]; simp only [mul_zpow]
    simp_rw [hstep, Finset.prod_mul_distrib]
    congr 1
    have h1 : (∏ a : Fin ((p - 1) / 2),
          Complex.exp ((p : ℂ) * (Real.pi * Complex.I / 6)) ^ e a) =
        Complex.exp (Real.pi * Complex.I * (((p : ℤ) * ∑ a, e a : ℤ) : ℂ) / 6) := by
      simp_rw [← exp_intCast_mul, ← Complex.exp_sum, ← Finset.sum_mul]
      congr 1; push_cast; ring
    have h2 : (∏ a : Fin ((p - 1) / 2), ((-1 : ℂ) ^ (a.val + 1)) ^ e a) =
        (-1 : ℂ) ^ (∑ a : Fin ((p - 1) / 2), (a.val + 1 : ℤ) * e a) := by
      have hterm (a : Fin ((p - 1) / 2)) :
          ((-1 : ℂ) ^ (a.val + 1)) ^ e a = (-1 : ℂ) ^ ((a.val + 1 : ℤ) * e a) := by
        rw [← zpow_natCast, ← _root_.zpow_mul]; push_cast; rfl
      simp_rw [hterm]
      rw [prod_zpow_eq_zpow_sum_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)]
    have h3 : (∏ a : Fin ((p - 1) / 2),
          Complex.exp (Real.pi * Complex.I * ((a.val + 1 : ℕ) : ℂ) ^ 2 / p) ^ e a) =
        Complex.exp (Real.pi * Complex.I *
          ((∑ a : Fin ((p - 1) / 2), ((a.val + 1 : ℤ) ^ 2) * e a : ℤ) : ℂ) / p) := by
      simp_rw [← exp_intCast_mul, ← Complex.exp_sum]
      congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, h2, h3]
  have hF :
      (∏ a : Fin ((p - 1) / 2), siegelF p (a.val + 1) (τ + 1) ^ f a) =
        Complex.exp (Real.pi * Complex.I * ((∑ a, f a : ℤ) : ℂ) / 6) *
          ∏ a : Fin ((p - 1) / 2), siegelF p (a.val + 1) τ ^ f a := by
    simp_rw [siegelF_apply_add_one, mul_zpow, Finset.prod_mul_distrib]
    congr 1
    simp_rw [← exp_intCast_mul, ← Complex.exp_sum]
    congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hE, hF]
  have hadd :
      Complex.exp (Real.pi * Complex.I * (((p : ℤ) * ∑ a, e a : ℤ) : ℂ) / 6) *
          Complex.exp (Real.pi * Complex.I * ((∑ a, f a : ℤ) : ℂ) / 6) =
        Complex.exp (Real.pi * Complex.I * (((p : ℤ) * (∑ a, e a) + ∑ a, f a : ℤ) : ℂ) / 6) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = (Complex.exp (Real.pi * Complex.I * (((p : ℤ) * ∑ a, e a : ℤ) : ℂ) / 6) *
          Complex.exp (Real.pi * Complex.I * ((∑ a, f a : ℤ) : ℂ) / 6)) *
        (-1 : ℂ) ^ (∑ a, (a.val + 1 : ℤ) * e a) *
        Complex.exp (Real.pi * Complex.I *
          ((∑ a, ((a.val + 1 : ℤ) ^ 2) * e a : ℤ) : ℂ) / p) *
        ((∏ a, siegelE p (a.val + 1) τ ^ e a) * (∏ a, siegelF p (a.val + 1) τ ^ f a)) := by ring
    _ = _ := by rw [hadd]

private theorem neg_one_zpow_mul_exp_eq_one_of_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (e : Fin ((p - 1) / 2) → ℤ) (he : (p : ℤ) ∣ ∑ a, ((a.val + 1 : ℤ) ^ 2) * e a) :
    (-1 : ℂ) ^ (∑ a, (a.val + 1 : ℤ) * e a) *
      Complex.exp (Real.pi * Complex.I *
        ((∑ a, ((a.val + 1 : ℤ) ^ 2) * e a : ℤ) : ℂ) / p) = 1 := by
  obtain ⟨m, hm⟩ := he
  obtain ⟨hp2, _⟩ := prime_ge_five_mod hp hp5
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hexp :
      Complex.exp (Real.pi * Complex.I *
        ((∑ a, ((a.val + 1 : ℤ) ^ 2) * e a : ℤ) : ℂ) / p) = (-1 : ℂ) ^ m := by
    rw [hm]; push_cast
    rw [show Real.pi * Complex.I * ((p : ℂ) * (m : ℂ)) / (p : ℂ) =
        (m : ℂ) * (Real.pi * Complex.I) by field_simp [hpC],
      exp_intCast_mul, Complex.exp_pi_mul_I]
  rw [hexp, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have hpar : (2 : ℤ) ∣ (∑ a : Fin ((p - 1) / 2), (a.val + 1 : ℤ) * e a) + m := by
    have hdiff : (2 : ℤ) ∣ (∑ a : Fin ((p - 1) / 2), ((a.val + 1 : ℤ) ^ 2) * e a) -
        ∑ a : Fin ((p - 1) / 2), (a.val + 1 : ℤ) * e a := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun a _ ↦ ?_
      rw [show ((a.val + 1 : ℤ) ^ 2) * e a - (a.val + 1 : ℤ) * e a =
          ((a.val + 1 : ℤ) * (a.val : ℤ)) * e a by ring]
      refine dvd_mul_of_dvd_left ?_ _
      rcases Nat.even_or_odd a.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨(a.val + 1 : ℤ) * k, by push_cast [hk]; ring⟩
      · exact ⟨(k + 1 : ℤ) * a.val, by push_cast [hk]; ring⟩
    have hpm : (2 : ℤ) ∣ (p : ℤ) * m - m := by
      have : (2 : ℤ) ∣ (p : ℤ) - 1 := ⟨(p / 2 : ℕ), by omega⟩
      simpa [sub_mul, one_mul] using dvd_mul_of_dvd_left this m
    rw [hm] at hdiff
    obtain ⟨u, hu⟩ := hdiff
    obtain ⟨v, hv⟩ := hpm
    exact ⟨m - u + v, by linarith⟩
  obtain ⟨k, hk⟩ := hpar
  rw [hk, _root_.zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow]

private theorem prime_dvd_sum_fin {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) ∣ ∑ k : Fin p, (k.val : ℤ) := by
  obtain ⟨hp2, _⟩ := prime_ge_five_mod hp hp5
  refine ⟨((p - 1) / 2 : ℕ), ?_⟩
  have h2 := two_mul_sum_range p
  have hp1 : (p : ℤ) - 1 = 2 * ((p - 1) / 2 : ℕ) := by omega
  linarith [show (p : ℤ) * (p - 1) = 2 * ((p : ℤ) * ((p - 1) / 2 : ℕ)) by rw [hp1]; ring]

private theorem prime_dvd_sum_sq_fin {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) ∣ ∑ k : Fin p, ((k.val : ℤ) ^ 2) := by
  obtain ⟨hp2, hp3⟩ := prime_ge_five_mod hp hp5
  have h6 := six_mul_sum_sq_fin p
  have h6div : (6 : ℤ) ∣ ((p : ℤ) - 1) * (2 * p - 1) := by
    have h2 : (2 : ℤ) ∣ (p : ℤ) - 1 := ⟨((p - 1) / 2 : ℕ), by omega⟩
    have h3 : (3 : ℤ) ∣ ((p : ℤ) - 1) * (2 * p - 1) := by
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with hm | hm
      · exact dvd_mul_of_dvd_left (show (3 : ℤ) ∣ (p : ℤ) - 1 from ⟨((p - 1) / 3 : ℕ), by omega⟩) _
      · exact dvd_mul_of_dvd_right
          (show (3 : ℤ) ∣ 2 * (p : ℤ) - 1 from ⟨((2 * p - 1) / 3 : ℕ), by omega⟩) _
    obtain ⟨u, hu⟩ := dvd_mul_of_dvd_left h2 (2 * (p : ℤ) - 1)
    obtain ⟨v, hv⟩ := h3
    exact ⟨u - v, by linarith⟩
  obtain ⟨q, hq⟩ := h6div
  have hmul : (p : ℤ) * (p - 1) * (2 * p - 1) = 6 * ((p : ℤ) * q) := by
    rw [mul_assoc, hq]; ring
  exact ⟨q, by linarith⟩

/-- Every exponent pair `(e, f) ∈ gamma1SiegelLattice p` defines a modular unit for `Γ₁(p)`. -/
theorem isModularUnit_siegelEFProd_of_mem {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    {e f : Fin ((p - 1) / 2) → ℤ} (hef : (e, f) ∈ gamma1SiegelLattice p) :
    ModularForm.IsModularUnit (Gamma1 p) (fun τ : ℍ ↦ siegelEFProd p e f τ) := by
  obtain ⟨h12, he, hf⟩ := mem_gamma1SiegelLattice.mp hef
  obtain ⟨hp2, _⟩ := prime_ge_five_mod hp hp5
  have hgcd2 : Nat.gcd 2 p = 1 :=
    Nat.Coprime.gcd_eq_one (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp2)
  have hgcdp : ((Nat.gcd 2 p * p : ℕ) : ℤ) = (p : ℤ) := by rw [hgcd2, one_mul]
  have hsum_k := prime_dvd_sum_fin hp hp5
  have hsum_k2 := prime_dvd_sum_sq_fin hp hp5
  have h0 : ((Nat.gcd 2 p * p : ℕ) : ℤ) ∣ ∑ i : efIdx p, efExp p e f i * efVec p i 0 ^ 2 := by
    rw [hgcdp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [efExp, efVec, Matrix.cons_val_zero, zero_pow two_ne_zero, mul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    exact dvd_mul_right _ _
  have h1 : ((Nat.gcd 2 p * p : ℕ) : ℤ) ∣ ∑ i : efIdx p, efExp p e f i * efVec p i 1 ^ 2 := by
    rw [hgcdp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [efExp, efVec, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Finset.mul_sum]
    refine dvd_add (Finset.dvd_sum fun a _ ↦ dvd_mul_of_dvd_right hsum_k2 _) ?_
    simpa only [mul_comm] using hf
  have h01 : (p : ℤ) ∣ ∑ i : efIdx p, efExp p e f i * (efVec p i 0 * efVec p i 1) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [efExp, efVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.dvd_sum fun a _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    exact dvd_mul_of_dvd_right hsum_k _
  have hm12 : (12 : ℤ) ∣ ∑ i : efIdx p, efExp p e f i := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [efExp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    exact h12
  have hgamma : ∀ h ∈ Gamma p, ∀ τ : ℍ, siegelEFProd p e f ↑(h • τ) = siegelEFProd p e f τ := by
    intro h hh τ
    simp_rw [siegelEFProd_eq_prod_efIdx]
    exact TauCeti.ModularForm.prod_siegelFunction_div_zpow_smul_of_mem_Gamma
      Finset.univ (efVec p) (efExp p e f) h0 h1 h01 (dvd_mul_of_dvd_right hm12 _) hh τ
  have hT : ∀ τ : ℍ, siegelEFProd p e f ↑(ModularGroup.T • τ) = siegelEFProd p e f τ := by
    intro τ
    have hsm : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]
    rw [hsm, siegelEFProd_apply_add_one hp hp5 e f τ.im_pos, mul_assoc (Complex.exp _),
      neg_one_zpow_mul_exp_eq_one_of_dvd hp hp5 e he, mul_one]
    obtain ⟨k, hk⟩ := h12
    rw [hk]; push_cast
    rw [show Real.pi * Complex.I * (12 * (k : ℂ)) / 6 = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      exp_intCast_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow, one_mul]
  have hinv : ∀ γ ∈ Gamma1 p, ∀ τ : ℍ, siegelEFProd p e f ↑(γ • τ) = siegelEFProd p e f τ := by
    intro γ hγ τ
    obtain ⟨h, hh, hγ_eq⟩ := gamma1_eq_gamma_mul_T_zpow p hγ
    rw [hγ_eq, mul_smul, hgamma h hh,
      smul_T_zpow_invariant (f := fun z : ℍ ↦ siegelEFProd p e f z) hT]
  have hfun : (fun τ : ℍ ↦ siegelEFProd p e f τ) =
      fun τ : ℍ ↦ ∏ i : efIdx p, TauCeti.ModularForm.siegelFunction (efR p i) τ ^ efExp p e f i :=
    funext fun τ ↦ siegelEFProd_eq_prod_efIdx p e f τ
  rw [hfun]
  exact ModularForm.exists_meromorphicFunction_siegelProd Finset.univ (efR p) (efExp p e f)
    (fun i _ t ↦ efR_not_int hp5 i t)
      (fun γ hγ τ ↦ by simpa only [← siegelEFProd_eq_prod_efIdx] using hinv γ hγ τ)

private theorem exp_pi_mul_I_div_eq_one_dvd {p : ℕ} (hp0 : 0 < p) {N : ℤ}
    (h : Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / p) = 1) : (p : ℤ) ∣ N := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have hN : (N : ℂ) = (p : ℂ) * (k : ℂ) := by
    have h1 : (2 * Real.pi * Complex.I : ℂ) * ((N : ℂ) / p) =
        (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
      calc (2 * Real.pi * Complex.I : ℂ) * ((N : ℂ) / p)
          = 2 * Real.pi * Complex.I * (N : ℂ) / p := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
    have h2 : (N : ℂ) / p = (k : ℂ) := mul_left_cancel₀ hpi h1
    rw [div_eq_iff hpC] at h2
    rw [h2, mul_comm]
  exact ⟨k, by exact_mod_cast hN⟩

private theorem gamma1_T_invariance_constraints {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {e f : Fin ((p - 1) / 2) → ℤ}
    (hT : siegelEFProd p e f ↑(ModularGroup.T • UpperHalfPlane.I) =
      siegelEFProd p e f UpperHalfPlane.I) :
    ((12 : ℤ) ∣ (p : ℤ) * (∑ a, e a) + ∑ a, f a) ∧
    ((p : ℤ) ∣ ∑ a, ((a.val + 1 : ℤ) ^ 2) * e a) := by
  have hsm : ((ModularGroup.T • UpperHalfPlane.I : ℍ) : ℂ) = (UpperHalfPlane.I : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]
  rw [hsm, siegelEFProd_apply_add_one hp hp5 e f UpperHalfPlane.I.im_pos] at hT
  have hne := siegelEFProd_ne_zero hp5 e f UpperHalfPlane.I
  have hM :
      Complex.exp (Real.pi * Complex.I * (((p : ℤ) * (∑ a, e a) + ∑ a, f a : ℤ) : ℂ) / 6) *
        (-1 : ℂ) ^ (∑ a, (a.val + 1 : ℤ) * e a) *
        Complex.exp (Real.pi * Complex.I *
          ((∑ a, ((a.val + 1 : ℤ) ^ 2) * e a : ℤ) : ℂ) / p) = 1 :=
    mul_right_cancel₀ hne (by simpa [one_mul] using hT)
  have hM12 := congrArg (· ^ (12 : ℕ)) hM
  simp only [one_pow, mul_pow, ← exp_natCast_mul] at hM12
  have hK12 : Complex.exp ((12 : ℕ) * (Real.pi * Complex.I *
      (((p : ℤ) * (∑ a, e a) + ∑ a, f a : ℤ) : ℂ) / 6)) = 1 := by
    rw [show ((12 : ℕ) : ℂ) * (Real.pi * Complex.I *
        (((p : ℤ) * (∑ a, e a) + ∑ a, f a : ℤ) : ℂ) / 6) =
        (((p : ℤ) * (∑ a, e a) + ∑ a, f a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
      exp_intCast_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
  have hneg12 : ((-1 : ℂ) ^ (∑ a : Fin ((p - 1) / 2), (a.val + 1 : ℤ) * e a)) ^ (12 : ℕ) = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
      show (-1 : ℂ) ^ ((12 : ℕ) : ℤ) = 1 by norm_num, _root_.one_zpow]
  rw [hK12, hneg12, one_mul, one_mul] at hM12
  have he6 : (p : ℤ) ∣ 6 * ∑ a : Fin ((p - 1) / 2), ((a.val + 1 : ℤ) ^ 2) * e a := by
    refine exp_pi_mul_I_div_eq_one_dvd hp.pos ?_
    convert hM12 using 2; push_cast; ring
  have he : (p : ℤ) ∣ ∑ a : Fin ((p - 1) / 2), ((a.val + 1 : ℤ) ^ 2) * e a := by
    have hcop : IsCoprime (p : ℤ) (6 : ℤ) := by
      have : Nat.Coprime p 6 := hp.coprime_iff_not_dvd.mpr fun hd ↦ by
        have hle := Nat.le_of_dvd (by decide) hd
        rcases (show p = 5 ∨ p = 6 by omega) with rfl | rfl
        · norm_num at hd
        · exact absurd hp (by decide)
      exact_mod_cast this.isCoprime
    exact hcop.dvd_of_dvd_mul_left he6
  rw [mul_assoc, neg_one_zpow_mul_exp_eq_one_of_dvd hp hp5 e he, mul_one] at hM
  have h12 : (12 : ℤ) ∣ (p : ℤ) * (∑ a, e a) + ∑ a, f a := by
    refine exp_pi_mul_I_div_eq_one_dvd (by decide : 0 < 12) ?_
    convert hM using 2; push_cast; ring
  exact ⟨h12, he⟩

private theorem siegelFunction_lower_unipotent_smul {p : ℕ} (hp : p.Prime)
    {ε : ℂ} (γ : SL(2, ℤ)) (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (p : ℤ), 1])
    (hε : ∀ (r : Fin 2 → ℝ) (τ : ℍ),
      TauCeti.ModularForm.siegelFunction r ↑(γ • τ) =
        ε * TauCeti.ModularForm.siegelFunction
          (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ)
    (x y : ℤ) :
    TauCeti.ModularForm.siegelFunction ![(x : ℝ) / p,
      (y : ℝ) / p] ((γ • UpperHalfPlane.I : ℍ) : ℂ) =
      ε * (-1 : ℂ) ^ y * Complex.exp (-(Real.pi * Complex.I * (y : ℂ) ^ 2 / p)) *
        TauCeti.ModularForm.siegelFunction ![(x : ℝ) / p, (y : ℝ) / p] UpperHalfPlane.I := by
  rw [hε]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hmul : (![(x : ℝ) / p, (y : ℝ) / p] ᵥ*
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) =
      ![(x : ℝ) / p, (y : ℝ) / p] + fun j ↦ ((![y, 0] : Fin 2 → ℤ) j : ℝ) := by
    rw [hγ]
    ext j; fin_cases j
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.add_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', eq_intCast]
      change (x : ℝ) / p * (1 : ℤ) + (y : ℝ) / p * (p : ℤ) = (x : ℝ) / p + (y : ℤ)
      push_cast; field_simp [hpR]
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.add_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', eq_intCast]
      change (x : ℝ) / p * (0 : ℤ) + (y : ℝ) / p * (1 : ℤ) = (y : ℝ) / p + (0 : ℤ)
      push_cast; ring
  rw [hmul, TauCeti.ModularForm.siegelFunction_add_intCast _ ![y, 0] UpperHalfPlane.I.im_pos]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    zero_mul, zero_add, add_zero, Int.cast_zero, sub_zero]
  have hexp :
      Complex.exp (-(Real.pi * Complex.I * ((y : ℂ) * (((y : ℝ) / (p : ℝ) : ℝ) : ℂ)))) =
        Complex.exp (-(Real.pi * Complex.I * (y : ℂ) ^ 2 / p)) := by
    congr 1; push_cast; ring
  rw [hexp]; ring

private theorem siegelE_lower_unipotent_smul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {ε : ℂ} (γ : SL(2, ℤ)) (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (p : ℤ), 1])
    (hε : ∀ (r : Fin 2 → ℝ) (τ : ℍ),
      TauCeti.ModularForm.siegelFunction r ↑(γ • τ) =
        ε * TauCeti.ModularForm.siegelFunction
          (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ)
    (a : Fin ((p - 1) / 2)) :
    ∃ u : ℂ, u ^ 2 = 1 ∧
      siegelE p (a.val + 1) ((γ • UpperHalfPlane.I : ℍ) : ℂ) =
        ε ^ p * u * siegelE p (a.val + 1) UpperHalfPlane.I := by
  obtain ⟨q, hq⟩ := prime_dvd_sum_sq_fin hp hp5
  rw [siegelE_def, siegelE_def]
  have hstep (k : Fin p) :
      TauCeti.ModularForm.siegelFunction ![((a.val + 1 : ℕ) : ℝ) / p, (k : ℝ) / p]
          ((γ • UpperHalfPlane.I : ℍ) : ℂ) =
        ε * ((-1 : ℂ) ^ (k.val : ℤ) * Complex.exp (-(Real.pi * Complex.I * (k : ℂ) ^ 2 / p))) *
          TauCeti.ModularForm.siegelFunction ![((a.val + 1 : ℕ) : ℝ) / p, (k : ℝ) / p]
            UpperHalfPlane.I := by
    simpa [mul_assoc] using siegelFunction_lower_unipotent_smul hp γ hγ hε (a.val + 1 : ℕ) k.val
  simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨(∏ k : Fin p, (-1 : ℂ) ^ (k.val : ℤ)) *
      (∏ k : Fin p, Complex.exp (-(Real.pi * Complex.I * (k : ℂ) ^ 2 / p))), ?_, rfl⟩
  rw [mul_pow, ← Finset.prod_pow, ← Complex.exp_sum, ← exp_natCast_mul]
  have h1 : (∏ k : Fin p, ((-1 : ℂ) ^ (k.val : ℤ)) ^ 2) = 1 :=
    Finset.prod_eq_one fun k _ ↦ by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
        show (-1 : ℂ) ^ ((2 : ℕ) : ℤ) = 1 by norm_num, _root_.one_zpow]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have h2 : Complex.exp ((2 : ℕ) * ∑ k : Fin p, -(Real.pi * Complex.I * (k : ℂ) ^ 2 / p)) = 1 := by
    have hsum : (∑ k : Fin p, -(Real.pi * Complex.I * (k : ℂ) ^ 2 / p)) =
        -(Real.pi * Complex.I * ((∑ k : Fin p, ((k.val : ℤ) ^ 2) : ℤ) : ℂ) / p) := by
      simp only [Finset.sum_neg_distrib, Int.cast_sum, Int.cast_pow, Int.cast_natCast,
        Finset.mul_sum, Finset.sum_div]
    rw [hsum, hq]; push_cast
    rw [show (2 : ℂ) * -(Real.pi * Complex.I * ((p : ℂ) * (q : ℂ)) / (p : ℂ)) =
        ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hpC],
      exp_intCast_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
  rw [h1, h2, one_mul]

/-- Conversely, any `Γ₁(p)`-invariant product `siegelEFProd p e f` satisfies
`(e, f) ∈ gamma1SiegelLattice p`. -/
theorem mem_gamma1SiegelLattice_of_Gamma1_invariant {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {e f : Fin ((p - 1) / 2) → ℤ}
    (hinv : ∀ γ ∈ Gamma1 p, ∀ τ : ℍ, siegelEFProd p e f ↑(γ • τ) = siegelEFProd p e f τ) :
    (e, f) ∈ gamma1SiegelLattice p := by
  have hT_mem : ModularGroup.T ∈ Gamma1 p := by
    rw [CongruenceSubgroup.Gamma1_mem]; simp
  obtain ⟨h12, he⟩ :=
    gamma1_T_invariance_constraints hp hp5 (hinv ModularGroup.T hT_mem UpperHalfPlane.I)
  have hne := siegelEFProd_ne_zero hp5 e f UpperHalfPlane.I
  let γ : SL(2, ℤ) := ⟨!![1, 0; (p : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩
  have hγ_coe : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (p : ℤ), 1] := rfl
  have hγ_mem : γ ∈ Gamma1 p := by
    rw [CongruenceSubgroup.Gamma1_mem]; simp [γ]
  obtain ⟨ε, hε12, hε⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul γ
  have hε0 : ε ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at hε12; norm_num at hε12
  choose uE huE2 huE_eq using siegelE_lower_unipotent_smul hp hp5 γ hγ_coe hε
  have hF_γ (a : Fin ((p - 1) / 2)) :
      siegelF p (a.val + 1) ((γ • UpperHalfPlane.I : ℍ) : ℂ) =
        ε * (-1 : ℂ) ^ (a.val + 1 : ℤ) *
          Complex.exp (-(Real.pi * Complex.I * ((a.val + 1 : ℕ) : ℂ) ^ 2 / p)) *
          siegelF p (a.val + 1) UpperHalfPlane.I := by
    rw [siegelF_def, siegelF_def]
    simpa using siegelFunction_lower_unipotent_smul hp γ hγ_coe hε 0 (a.val + 1 : ℕ)
  have hγ_inv := hinv γ hγ_mem UpperHalfPlane.I
  rw [siegelEFProd_def, siegelEFProd_def] at hγ_inv
  have hEprod :
      (∏ a : Fin ((p - 1) / 2), siegelE p (a.val + 1) ((γ • UpperHalfPlane.I : ℍ) : ℂ) ^ e a) =
        (ε ^ ((p : ℤ) * ∑ a, e a) * ∏ a, uE a ^ e a) *
          ∏ a : Fin ((p - 1) / 2), siegelE p (a.val + 1) UpperHalfPlane.I ^ e a := by
    simp_rw [huE_eq, mul_zpow, Finset.prod_mul_distrib]
    congr 1; congr 1
    have hstep (a : Fin ((p - 1) / 2)) : (ε ^ p) ^ e a = ε ^ ((p : ℤ) * e a) := by
      rw [← zpow_natCast, ← _root_.zpow_mul]
    simp_rw [hstep, prod_zpow_eq_zpow_sum_ne_zero _ hε0, ← Finset.mul_sum]
  have hFprod :
      (∏ a : Fin ((p - 1) / 2), siegelF p (a.val + 1) ((γ • UpperHalfPlane.I : ℍ) : ℂ) ^ f a) =
        (ε ^ (∑ a, f a) * (∏ a, ((-1 : ℂ) ^ (a.val + 1 : ℤ)) ^ f a) *
          Complex.exp (-(Real.pi * Complex.I *
            ((∑ a, ((a.val + 1 : ℤ) ^ 2) * f a : ℤ) : ℂ) / p))) *
          ∏ a : Fin ((p - 1) / 2), siegelF p (a.val + 1) UpperHalfPlane.I ^ f a := by
    simp_rw [hF_γ, mul_zpow, Finset.prod_mul_distrib]
    congr 1
    rw [prod_zpow_eq_zpow_sum_ne_zero _ hε0]
    congr 1
    simp_rw [← exp_intCast_mul, ← Complex.exp_sum]
    congr 1; push_cast; simp only [Finset.mul_sum, Finset.sum_div]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hEprod, hFprod] at hγ_inv
  have hε_prod : ε ^ ((p : ℤ) * ∑ a, e a) * ε ^ (∑ a, f a) = 1 := by
    rw [← zpow_add₀ hε0]
    obtain ⟨k, hk⟩ := h12
    rw [hk, _root_.zpow_mul, show ε ^ (12 : ℤ) = 1 from by exact_mod_cast hε12, _root_.one_zpow]
  have hfac :
      (∏ a : Fin ((p - 1) / 2), uE a ^ e a) *
        (∏ a : Fin ((p - 1) / 2), ((-1 : ℂ) ^ (a.val + 1 : ℤ)) ^ f a) *
        Complex.exp (-(Real.pi * Complex.I *
          ((∑ a, ((a.val + 1 : ℤ) ^ 2) * f a : ℤ) : ℂ) / p)) = 1 := by
    apply mul_right_cancel₀ hne
    rw [siegelEFProd_def, one_mul]
    have hrearr :
        ∀ (a b c d x y z : ℂ), (a * b) * (c * d * x) * (y * z) =
          ((a * c) * y) * ((b * d * x) * z) :=
      fun _ _ _ _ _ _ _ ↦ by ring
    calc _ = (ε ^ ((p : ℤ) * ∑ a, e a) * ε ^ (∑ a, f a)) *
          ((∏ a, uE a ^ e a) * (∏ a, ((-1 : ℂ) ^ (a.val + 1 : ℤ)) ^ f a) *
            Complex.exp (-(Real.pi * Complex.I *
              ((∑ a, ((a.val + 1 : ℤ) ^ 2) * f a : ℤ) : ℂ) / p))) *
          ((∏ a, siegelE p (a.val + 1) UpperHalfPlane.I ^ e a) *
            (∏ a, siegelF p (a.val + 1) UpperHalfPlane.I ^ f a)) := by rw [hε_prod, one_mul]
      _ = _ := by rw [hrearr]; exact hγ_inv
  have hfac2 := congrArg (· ^ (2 : ℕ)) hfac
  simp only [one_pow, mul_pow, ← Finset.prod_pow, ← exp_natCast_mul] at hfac2
  have hu2 : (∏ a : Fin ((p - 1) / 2), (uE a ^ e a) ^ 2) = 1 :=
    Finset.prod_eq_one fun a _ ↦ by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, huE2 a,
        _root_.one_zpow]
  have hneg2 : (∏ a : Fin ((p - 1) / 2), (((-1 : ℂ) ^ (a.val + 1 : ℤ)) ^ f a) ^ 2) = 1 :=
    Finset.prod_eq_one fun a _ ↦ by
      rw [← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
        show (a.val + 1 : ℤ) * (f a * ((2 : ℕ) : ℤ)) = (2 : ℤ) * ((a.val + 1 : ℤ) * f a) by ring,
        _root_.zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow]
  rw [hu2, hneg2, one_mul, one_mul] at hfac2
  have hf_neg : (p : ℤ) ∣ -(∑ a : Fin ((p - 1) / 2), ((a.val + 1 : ℤ) ^ 2) * f a) := by
    refine exp_pi_mul_I_div_eq_one_dvd hp.pos ?_
    convert hfac2 using 2; push_cast; ring
  exact mem_gamma1SiegelLattice.mpr ⟨h12, he, dvd_neg.mp hf_neg⟩

/-- A product `siegelEFProd p e f` is a modular unit for `Γ₁(p)` if and only if
`(e, f) ∈ gamma1SiegelLattice p`. -/
theorem isModularUnit_siegelEFProd_iff {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    {e f : Fin ((p - 1) / 2) → ℤ} :
    ModularForm.IsModularUnit (Gamma1 p) (fun τ : ℍ ↦ siegelEFProd p e f τ) ↔
      (e, f) ∈ gamma1SiegelLattice p :=
  ⟨fun h ↦ mem_gamma1SiegelLattice_of_Gamma1_invariant hp hp5
      ((ModularForm.isModularUnit_iff_mdifferentiable (Gamma1 p)).mp h).2.2.1,
    isModularUnit_siegelEFProd_of_mem hp hp5⟩

/-! ### Bundled modular unit, homomorphism, and principal cuspidal divisor subgroup -/

private theorem meromorphicFunction_eq_of_eq_on_ofQuotient {H : Subgroup SL(2, ℤ)}
    {F G : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G := by
  apply MeromorphicFunction.ext
  intro x
  have hd : Dense (Set.range (ofQuotient (Γ := H.map sl2zToPSL2R))) :=
    Subgroup.CompactifiedQuotient.dense_range_ofQuotient
  have heq : Set.EqOn F G (Set.range (ofQuotient (Γ := H.map sl2zToPSL2R))) := by
    rintro _ ⟨q, rfl⟩
    exact Quotient.inductionOn q h
  exact congrFun (F.continuous.ext_on hd G.continuous heq) x

/-- The bundled modular unit on `X₁(p)` associated to `ef ∈ gamma1SiegelLattice p`. -/
def gamma1SiegelUnit {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (ef : gamma1SiegelLattice p) : ModularForm.modularUnitSubgroup (Gamma1 p) :=
  let h := (ModularForm.isModularUnit_def (Gamma1 p) _).mp
    (isModularUnit_siegelEFProd_of_mem hp hp5 ef.property)
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

/-- Evaluation of `gamma1SiegelUnit hp hp5 ef` on the upper half-plane. -/
theorem gamma1SiegelUnit_apply {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (ef : gamma1SiegelLattice p) (τ : ℍ) :
    ((gamma1SiegelUnit hp hp5 ef :
        (MeromorphicFunction ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
        MeromorphicFunction ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) =
      (siegelEFProd p ef.val.1 ef.val.2 τ : OnePoint ℂ) := by
  dsimp only [gamma1SiegelUnit]
  exact (Classical.choose_spec ((ModularForm.isModularUnit_def (Gamma1 p) _).mp
    (isModularUnit_siegelEFProd_of_mem hp hp5 ef.property))).2 τ

/-- The additive group homomorphism from `gamma1SiegelLattice p` into
`Additive (ModularForm.modularUnitSubgroup (Gamma1 p))`. -/
def gamma1SiegelUnitHom {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    gamma1SiegelLattice p →+ Additive (ModularForm.modularUnitSubgroup (Gamma1 p)) where
  toFun ef := Additive.ofMul (gamma1SiegelUnit hp hp5 ef)
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext; apply Units.ext
    apply meromorphicFunction_eq_of_eq_on_ofQuotient
    intro τ
    rw [toMul_ofMul, toMul_zero, OneMemClass.coe_one, Units.val_one,
      MeromorphicFunction.coe_one, gamma1SiegelUnit_apply, siegelEFProd_def]
    simp
  map_add' x y := by
    apply Additive.toMul.injective
    apply Subtype.ext; apply Units.ext
    apply meromorphicFunction_eq_of_eq_on_ofQuotient
    intro τ
    rw [toMul_ofMul, toMul_add, toMul_ofMul, toMul_ofMul,
      Subgroup.coe_mul, Units.val_mul,
      MeromorphicFunction.mul_apply_of_eq_coe (gamma1SiegelUnit_apply hp hp5 x τ)
        (gamma1SiegelUnit_apply hp hp5 y τ),
      gamma1SiegelUnit_apply]
    congr 1
    simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, siegelEFProd_def]
    have hE (a : Fin ((p - 1) / 2)) :
        siegelE p (a.val + 1) τ ^ (x.val.1 a + y.val.1 a) =
          siegelE p (a.val + 1) τ ^ x.val.1 a * siegelE p (a.val + 1) τ ^ y.val.1 a :=
      zpow_add₀ (siegelE_ne_zero (Nat.succ_pos _) (by omega) τ) _ _
    have hF (a : Fin ((p - 1) / 2)) :
        siegelF p (a.val + 1) τ ^ (x.val.2 a + y.val.2 a) =
          siegelF p (a.val + 1) τ ^ x.val.2 a * siegelF p (a.val + 1) τ ^ y.val.2 a :=
      zpow_add₀ (siegelF_ne_zero (Nat.succ_pos _) (by omega) τ) _ _
    simp_rw [hE, hF, Finset.prod_mul_distrib]; ring

/-- Evaluation of `gamma1SiegelUnitHom`. -/
@[simp]
theorem gamma1SiegelUnitHom_apply {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (ef : gamma1SiegelLattice p) :
    gamma1SiegelUnitHom hp hp5 ef = Additive.ofMul (gamma1SiegelUnit hp hp5 ef) := by
  rfl

/-- The subgroup of principal cuspidal divisors generated by prime-level Siegel units on `X₁(p)`. -/
def gamma1SiegelPrincipalDivisors {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    AddSubgroup (ModularForm.cuspidalDivisors (Gamma1 p)) :=
  ((ModularForm.modularUnitDivisorHom (Gamma1 p)).comp (gamma1SiegelUnitHom hp hp5)).range

/-- Prime-level Siegel principal divisors form a subgroup of
`principalCuspidalDivisors (Gamma1 p)`. -/
theorem gamma1SiegelPrincipalDivisors_le_principalCuspidalDivisors {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    gamma1SiegelPrincipalDivisors hp hp5 ≤ principalCuspidalDivisors (Gamma1 p) := by
  intro D hD
  rcases hD with ⟨ef, rfl⟩
  exact mem_principalCuspidalDivisors.mpr ⟨gamma1SiegelUnit hp hp5 ef, rfl⟩

/-- Membership criterion in `CongruenceSubgroup.gamma1SiegelPrincipalDivisors`. -/
@[simp]
theorem mem_gamma1SiegelPrincipalDivisors {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    {D : ModularForm.cuspidalDivisors (Gamma1 p)} :
    D ∈ gamma1SiegelPrincipalDivisors hp hp5 ↔
      ∃ ef : gamma1SiegelLattice p,
        ModularForm.modularUnitDivisorHom (Gamma1 p)
          (Additive.ofMul (gamma1SiegelUnit hp hp5 ef)) = D := by
  simp only [gamma1SiegelPrincipalDivisors, AddMonoidHom.mem_range, AddMonoidHom.comp_apply,
    gamma1SiegelUnitHom_apply]

/-! ### Bernoulli distribution sums and exact cusp-order formulas -/

private theorem sum_bernoulliFun_two_div {p : ℕ} (hp : 1 ≤ p) :
    ∑ k : Fin p, bernoulliFun 2 ((k : ℝ) / p) = 1 / (6 * (p : ℝ)) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∑ k : Fin p, (k : ℝ) = (p : ℝ) * (p - 1) / 2 := by
    have h := two_mul_sum_range p
    have hr : (2 : ℝ) * ∑ k : Fin p, (k : ℝ) = (p : ℝ) * (p - 1) := by exact_mod_cast h
    linarith
  have h2 : ∑ k : Fin p, (k : ℝ) ^ 2 = (p : ℝ) * (p - 1) * (2 * p - 1) / 6 := by
    have h := six_mul_sum_sq_fin p
    have hr : (6 : ℝ) * ∑ k : Fin p, (k : ℝ) ^ 2 = (p : ℝ) * (p - 1) * (2 * p - 1) := by
      exact_mod_cast h
    linarith
  simp_rw [bernoulliFun_two, Finset.sum_add_distrib, Finset.sum_sub_distrib, div_pow,
    ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2]
  field_simp [hpR]; ring

private theorem int_fract_div_eq_zmod_val {p : ℕ} [NeZero p] (n : ℤ) :
    Int.fract ((n : ℝ) / p) = ((n : ZMod p).val : ℝ) / p := by
  rw [Int.fract_div_intCast_eq_div_intCast_mod, ← ZMod.val_intCast n, Int.cast_natCast]

private theorem bernoulliFun_two_fract_neg (x : ℝ) :
    bernoulliFun 2 (Int.fract (-x)) = bernoulliFun 2 (Int.fract x) := by
  by_cases hx : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr hx, hx]
  · rw [Int.fract_neg hx, bernoulliFun_two, bernoulliFun_two]; ring

private theorem zmod_finEquiv_val {p : ℕ} [NeZero p] (k : Fin p) :
    (ZMod.finEquiv p k).val = k.val := by
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => rfl

private theorem zmod_finEquiv_apply {p : ℕ} [NeZero p] (k : Fin p) :
    ZMod.finEquiv p k = (k.val : ZMod p) := by
  rw [← ZMod.natCast_zmod_val (ZMod.finEquiv p k), zmod_finEquiv_val]

private theorem sum_bernoulliFun_two_half_mul {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    ∑ a : Fin ((p - 1) / 2),
        bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * c : ℝ) / p)) =
      -((p - 1 : ℝ) / (12 * (p : ℝ))) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp2, _⟩ := prime_ge_five_mod hp hp5
  have hc0 : (c : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hhalf :
      2 * ∑ a : Fin ((p - 1) / 2),
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * c : ℝ) / p)) =
        ∑ x : ZMod p, if x = 0 then 0 else bernoulliFun 2 ((x.val : ℝ) / p) := by
    let g : ZMod p → ℝ := fun x ↦ if x = 0 then 0 else bernoulliFun 2 ((x.val : ℝ) / p)
    have hperm : (∑ x : ZMod p, g x) = ∑ x : ZMod p, g (x * (c : ZMod p)) :=
      (Fintype.sum_equiv (Equiv.mulRight₀ (c : ZMod p) hc0) _ _ fun _ ↦ rfl).symm
    rw [hperm]
    let e : (Unit ⊕ Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) ≃ ZMod p :=
      (Equiv.ofBijective
        (Sum.elim (fun _ ↦ (0 : ZMod p))
          (Sum.elim (fun a : Fin ((p - 1) / 2) ↦ ((a.val + 1 : ℕ) : ZMod p))
            (fun a : Fin ((p - 1) / 2) ↦ -((a.val + 1 : ℕ) : ZMod p))))
        (by
          refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
          · intro x y hxy
            rcases x with ⟨⟩ | a | a <;> rcases y with ⟨⟩ | b | b
            · rfl
            · exfalso; dsimp at hxy
              have h0 : ((b.val + 1 : ℕ) : ZMod p) = 0 := hxy.symm
              have hd : p ∣ b.val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
              exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (by omega)
            · exfalso; dsimp at hxy
              have h0 : ((b.val + 1 : ℕ) : ZMod p) = 0 := neg_eq_zero.mp hxy.symm
              have hd : p ∣ b.val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
              exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (by omega)
            · exfalso; dsimp at hxy
              have hd : p ∣ a.val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hxy
              exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (by omega)
            · dsimp at hxy
              have hval := congrArg ZMod.val hxy
              rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
              exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
            · exfalso; dsimp at hxy
              have h0 : (((a.val + 1) + (b.val + 1) : ℕ) : ZMod p) = 0 := by
                rw [Nat.cast_add, hxy, neg_add_cancel]
              have hd : p ∣ (a.val + 1) + (b.val + 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
              exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
            · exfalso; dsimp at hxy
              have h0 : ((a.val + 1 : ℕ) : ZMod p) = 0 := neg_eq_zero.mp hxy
              have hd : p ∣ a.val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
              exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (by omega)
            · exfalso; dsimp at hxy
              have h0 : (((a.val + 1) + (b.val + 1) : ℕ) : ZMod p) = 0 := by
                rw [Nat.cast_add, ← hxy, add_neg_cancel]
              have hd : p ∣ (a.val + 1) + (b.val + 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
              exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
            · dsimp at hxy
              have hval := congrArg ZMod.val (neg_inj.mp hxy)
              rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
              exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
          · simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, ZMod.card]; omega))
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_unique (ι := Unit)]
    simp only [e, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, g, zero_mul, ite_true,
      zero_add]
    have hpos (a : Fin ((p - 1) / 2)) :
        (if ((a.val + 1 : ℕ) : ZMod p) * (c : ZMod p) = 0 then (0 : ℝ) else
          bernoulliFun 2 (((((a.val + 1 : ℕ) : ZMod p) * (c : ZMod p)).val : ℝ) / p)) =
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * c : ℝ) / p)) := by
      have ha0 : ((a.val + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ a.val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
        exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (by omega)
      simp only [mul_ne_zero ha0 hc0, ↓reduceIte]
      have hcast : (((a.val + 1 : ℤ) * c : ℤ) : ZMod p) =
          ((a.val + 1 : ℕ) : ZMod p) * (c : ZMod p) := by push_cast; rfl
      rw [← hcast, ← int_fract_div_eq_zmod_val]; push_cast; rfl
    have hneg (a : Fin ((p - 1) / 2)) :
        (if -((a.val + 1 : ℕ) : ZMod p) * (c : ZMod p) = 0 then (0 : ℝ) else
          bernoulliFun 2 ((((-((a.val + 1 : ℕ) : ZMod p) * (c : ZMod p)).val : ℝ) / p))) =
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * c : ℝ) / p)) := by
      have ha0 : -((a.val + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ a.val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (neg_eq_zero.mp h0)
        exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (by omega)
      simp only [mul_ne_zero ha0 hc0, ↓reduceIte]
      have hcast : (((-((a.val + 1 : ℤ) * c) : ℤ) : ZMod p)) =
          -((a.val + 1 : ℕ) : ZMod p) * (c : ZMod p) := by push_cast; ring
      rw [← hcast, ← int_fract_div_eq_zmod_val]
      have harg : ((-((a.val + 1 : ℤ) * c) : ℤ) : ℝ) / (p : ℝ) =
          -(((a.val + 1 : ℤ) * c : ℝ) / (p : ℝ)) := by push_cast; ring
      rw [harg, bernoulliFun_two_fract_neg]
    simp_rw [hpos, hneg]; ring
  have htot :
      (∑ x : ZMod p, if x = 0 then (0 : ℝ) else bernoulliFun 2 ((x.val : ℝ) / p)) =
        1 / (6 * (p : ℝ)) - 1 / 6 := by
    have hsum_all : (∑ x : ZMod p, bernoulliFun 2 ((x.val : ℝ) / p)) = 1 / (6 * (p : ℝ)) := by
      rw [← sum_bernoulliFun_two_div (by omega : 1 ≤ p)]
      exact (Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun k ↦ by
        rw [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, zmod_finEquiv_val]).symm
    have hsplit : (∑ x : ZMod p, bernoulliFun 2 ((x.val : ℝ) / p)) =
        bernoulliFun 2 (((0 : ZMod p).val : ℝ) / p) +
          ∑ x : ZMod p, if x = 0 then (0 : ℝ) else bernoulliFun 2 ((x.val : ℝ) / p) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    have h0 : bernoulliFun 2 (((0 : ZMod p).val : ℝ) / p) = 1 / 6 := by
      simp [bernoulliFun_two]
    linarith
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  rw [htot] at hhalf
  have hnum : (1 : ℝ) / (6 * (p : ℝ)) - 1 / 6 = 2 * -((p - 1 : ℝ) / (12 * (p : ℝ))) := by
    field_simp [hpR]; ring
  linarith

private theorem coeff_gamma1SiegelUnit_eq_sum {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (ef : gamma1SiegelLattice p) (γ : SL(2, ℤ)) :
    (WeilDivisor.coeff
        ((ModularForm.modularUnitDivisorHom (Gamma1 p)
          (Additive.ofMul (gamma1SiegelUnit hp hp5 ef)) :
          ModularForm.cuspidalDivisors (Gamma1 p)) : WeilDivisor _)
        (ofCusp ((Gamma1 p).cuspOrbitOfSL2Z γ)) : ℝ) =
      ((p / Nat.gcd p (γ 1 0).natAbs : ℝ) / 2) *
        ((∑ a : Fin ((p - 1) / 2), (ef.val.1 a : ℝ) *
            ∑ k : Fin p, bernoulliFun 2 (Int.fract
              ((((a.val + 1 : ℤ) * γ 0 0 + (k.val : ℤ) * γ 1 0 : ℤ) : ℝ) / p))) +
          ∑ a : Fin ((p - 1) / 2), (ef.val.2 a : ℝ) *
            bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * γ 1 0 : ℝ) / p))) := by
  obtain ⟨D, -, hDσ⟩ :=
    ((Gamma1 p).isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
      (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul (sl2zToPSL2R γ) ∞)
  have hDw := cuspDatum_width_Gamma1_eq (Or.inr hp5) γ D hDσ
  have hu_eq : ∀ τ : ℍ,
      ((gamma1SiegelUnit hp hp5 ef :
          (MeromorphicFunction ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
          MeromorphicFunction ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
        ((∏ i : efIdx p, TauCeti.ModularForm.siegelFunction (efR p i) τ ^
            efExp p ef.val.1 ef.val.2 i : ℂ) : OnePoint ℂ) := fun τ ↦ by
    rw [gamma1SiegelUnit_apply, siegelEFProd_eq_prod_efIdx]
  obtain ⟨k, hk_ord, hk_real⟩ := ModularForm.order_ofCusp_siegelProd Finset.univ (efR p)
    (efExp p ef.val.1 ef.val.2) (fun i _ t ↦ efR_not_int hp5 i t) hu_eq γ D hDσ
  have hcoeff : WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom (Gamma1 p)
        (Additive.ofMul (gamma1SiegelUnit hp hp5 ef)) :
        ModularForm.cuspidalDivisors (Gamma1 p)) : WeilDivisor _)
      (ofCusp ((Gamma1 p).cuspOrbitOfSL2Z γ)) = k := by
    apply WithTop.coe_injective
    have hk_ord' : MeromorphicFunction.order (ofCusp D.cuspOrbit)
        (((Additive.ofMul (gamma1SiegelUnit hp hp5 ef)).toMul :
          (MeromorphicFunction ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
          MeromorphicFunction ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient) =
        (k : WithTop ℤ) := hk_ord
    rw [ModularForm.coeff_modularUnitDivisorHom, ← hDw.2, hk_ord']
  rw [hcoeff, hk_real, hDw.1]
  congr 1
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [efExp, efR_inl, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_intCast]
    congr 2; push_cast; ring_nf
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [efExp, efR_inr, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_intCast, zero_mul,
      zero_add]
    congr 2; push_cast; ring_nf

/-- Exact cusp-order formula for `gamma1SiegelUnit hp hp5 ef` at cusps with `p ∣ γ 1 0`. -/
theorem coeff_gamma1SiegelUnit_of_dvd {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (ef : gamma1SiegelLattice p) (γ : SL(2, ℤ)) (hc : (p : ℤ) ∣ γ 1 0) :
    (WeilDivisor.coeff
        ((ModularForm.modularUnitDivisorHom (Gamma1 p)
          (Additive.ofMul (gamma1SiegelUnit hp hp5 ef)) :
          ModularForm.cuspidalDivisors (Gamma1 p)) : WeilDivisor _)
        (ofCusp ((Gamma1 p).cuspOrbitOfSL2Z γ)) : ℝ) =
      ∑ a : Fin ((p - 1) / 2), (ef.val.1 a : ℝ) *
        ((p : ℝ) / 2 * bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * γ 0 0 : ℝ) / p))) +
      ∑ a : Fin ((p - 1) / 2), (ef.val.2 a : ℝ) * (1 / 12) := by
  rw [coeff_gamma1SiegelUnit_eq_sum hp hp5 ef γ]
  obtain ⟨m, hm⟩ := hc
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hgcd : Nat.gcd p (γ 1 0).natAbs = p :=
    Nat.gcd_eq_left (Int.ofNat_dvd_left.mp (by exact ⟨m, hm⟩))
  have hw : ((p / Nat.gcd p (γ 1 0).natAbs : ℝ) / 2) = 1 / 2 := by
    rw [hgcd, div_self hpR]
  have hE (a : Fin ((p - 1) / 2)) :
      (∑ k : Fin p, bernoulliFun 2 (Int.fract
          ((((a.val + 1 : ℤ) * γ 0 0 + (k.val : ℤ) * γ 1 0 : ℤ) : ℝ) / p))) =
        (p : ℝ) * bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * γ 0 0 : ℝ) / p)) := by
    have hconst (k : Fin p) :
        Int.fract ((((a.val + 1 : ℤ) * γ 0 0 + (k.val : ℤ) * γ 1 0 : ℤ) : ℝ) / p) =
          Int.fract (((a.val + 1 : ℤ) * γ 0 0 : ℝ) / p) := by
      rw [hm, show ((((a.val + 1 : ℤ) * γ 0 0 + (k.val : ℤ) * ((p : ℤ) * m) : ℤ) : ℝ) / p) =
          (((a.val + 1 : ℤ) * γ 0 0 : ℝ) / p) + (((k.val : ℤ) * m : ℤ) : ℝ) by
            push_cast; field_simp [hpR],
        Int.fract_add_intCast]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hF (a : Fin ((p - 1) / 2)) :
      bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * γ 1 0 : ℝ) / p)) = 1 / 6 := by
    rw [hm, show (((a.val + 1 : ℤ) : ℝ) * (((p : ℤ) * m : ℤ) : ℝ) / (p : ℝ)) =
        (((a.val + 1 : ℤ) * m : ℤ) : ℝ) by push_cast; field_simp [hpR],
      Int.fract_intCast, bernoulliFun_two]; norm_num
  rw [hw]; simp_rw [hE, hF]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Exact cusp-order formula for `gamma1SiegelUnit hp hp5 ef` at cusps with `¬ p ∣ γ 1 0`. -/
theorem coeff_gamma1SiegelUnit_of_not_dvd {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (ef : gamma1SiegelLattice p) (γ : SL(2, ℤ)) (hc : ¬ (p : ℤ) ∣ γ 1 0) :
    (WeilDivisor.coeff
        ((ModularForm.modularUnitDivisorHom (Gamma1 p)
          (Additive.ofMul (gamma1SiegelUnit hp hp5 ef)) :
          ModularForm.cuspidalDivisors (Gamma1 p)) : WeilDivisor _)
        (ofCusp ((Gamma1 p).cuspOrbitOfSL2Z γ)) : ℝ) =
      ∑ a : Fin ((p - 1) / 2), (ef.val.1 a : ℝ) * (1 / 12) +
      ∑ a : Fin ((p - 1) / 2), (ef.val.2 a : ℝ) *
        ((p : ℝ) / 2 * bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * γ 1 0 : ℝ) / p))) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [coeff_gamma1SiegelUnit_eq_sum hp hp5 ef γ]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hgcd : Nat.gcd p (γ 1 0).natAbs = 1 :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ hc (Int.ofNat_dvd_left.mpr hd)).gcd_eq_one
  have hw : ((p / Nat.gcd p (γ 1 0).natAbs : ℝ) / 2) = (p : ℝ) / 2 := by
    rw [hgcd]; norm_num
  have hc0 : ((γ 1 0 : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hE (a : Fin ((p - 1) / 2)) :
      (∑ k : Fin p, bernoulliFun 2 (Int.fract
          ((((a.val + 1 : ℤ) * γ 0 0 + (k.val : ℤ) * γ 1 0 : ℤ) : ℝ) / p))) =
        1 / (6 * (p : ℝ)) := by
    simp_rw [int_fract_div_eq_zmod_val]
    let σ : Fin p ≃ ZMod p :=
      (ZMod.finEquiv p).toEquiv.trans
        ((Equiv.mulRight₀ ((γ 1 0 : ℤ) : ZMod p) hc0).trans
          (Equiv.addLeft (((a.val + 1 : ℤ) * γ 0 0 : ℤ) : ZMod p)))
    have hσ (k : Fin p) :
        ((((a.val + 1 : ℤ) * γ 0 0 + (k.val : ℤ) * γ 1 0 : ℤ) : ZMod p)) = σ k := by
      simp only [σ, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
        Equiv.mulRight₀_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        zmod_finEquiv_apply]
      rfl
    simp_rw [hσ]
    rw [Fintype.sum_equiv σ _ (fun x : ZMod p ↦ bernoulliFun 2 ((x.val : ℝ) / p)) fun _ ↦ rfl]
    rw [← sum_bernoulliFun_two_div (by omega : 1 ≤ p)]
    exact (Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun k ↦ by
      rw [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, zmod_finEquiv_val]).symm
  rw [hw]; simp_rw [hE]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ by field_simp [hpR]; ring
  · refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- The all-ones prime-level Siegel unit has trivial principal divisor on `X₁(p)`. -/
theorem gamma1SiegelUnit_ones_divisor_eq_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ModularForm.modularUnitDivisorHom (Gamma1 p)
      (Additive.ofMul (gamma1SiegelUnit hp hp5
        ⟨(fun _ ↦ 1, fun _ ↦ 1), ones_mem_gamma1SiegelLattice hp hp5⟩)) = 0 := by
  let ef : gamma1SiegelLattice p := ⟨(fun _ ↦ 1, fun _ ↦ 1), ones_mem_gamma1SiegelLattice hp hp5⟩
  apply Subtype.ext; apply WeilDivisor.ext; intro x
  rw [AddSubgroup.coe_zero, WeilDivisor.coeff_zero]
  cases x with
  | ofQuotient q =>
    have hmem := (ModularForm.mem_cuspidalDivisors.mp
      (ModularForm.modularUnitDivisorHom (Gamma1 p)
        (Additive.ofMul (gamma1SiegelUnit hp hp5 ef))).property).2
    by_contra hne
    have hsupp : ofQuotient q ∈
        ((ModularForm.modularUnitDivisorHom (Gamma1 p)
          (Additive.ofMul (gamma1SiegelUnit hp hp5 ef)) :
          ModularForm.cuspidalDivisors (Gamma1 p)) : WeilDivisor _).support :=
      WeilDivisor.mem_support_iff.mpr hne
    rcases hmem hsupp with ⟨C, hC⟩
    cases hC
  | ofCusp C =>
    obtain ⟨γ, rfl⟩ := Subgroup.cuspOrbitOfSL2Z_surjective (Gamma1 p) C
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero]
    obtain ⟨hp2, _⟩ := prime_ge_five_mod hp hp5
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
    have hh : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
      have : 2 * ((p - 1) / 2) = p - 1 := by omega
      have hr : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        have h1 : (1 : ℕ) ≤ p := by omega
        exact_mod_cast (by rw [this] : 2 * ((p - 1) / 2) = p - 1)
      linarith
    by_cases hc : (p : ℤ) ∣ γ 1 0
    · rw [coeff_gamma1SiegelUnit_of_dvd hp hp5 ef γ hc]
      have ha : ¬ (p : ℤ) ∣ γ 0 0 := by
        intro ha
        have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
          rw [← Matrix.det_fin_two]
          exact γ.property
        have h1 : (p : ℤ) ∣ 1 := by
          rw [← hdet]
          exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hc _)
        exact absurd (Int.le_of_dvd zero_lt_one h1) (by omega)
      simp only [ef, Int.cast_one, one_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [sum_bernoulliFun_two_half_mul hp hp5 ha, hh]
      field_simp [hpR]; ring
    · rw [coeff_gamma1SiegelUnit_of_not_dvd hp hp5 ef γ hc]
      simp only [ef, Int.cast_one, one_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [sum_bernoulliFun_two_half_mul hp hp5 hc, hh]
      field_simp [hpR]; ring

end PaperLib.CongruenceSubgroup

end
