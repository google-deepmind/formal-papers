/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Higher-Order Nörlund Bernoulli Numbers, Polynomials, and Generating Series

This module develops the unified algebraic, analytic, and combinatorial theory of Nörlund's
higher-order (generalized) Bernoulli objects over arbitrary commutative $\mathbb{Q}$-algebras
$R$, integers $m \in \mathbb{Z}$, and natural numbers $r \in \mathbb{N}$, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* unit packaging `PaperLib.Bernoulli.bernoulliUnit` and `PaperLib.Bernoulli.expDivXUnit` of
  `bernoulliPowerSeries R` and `PaperLib.PowerSeries.dividedExp R` in $(R\llbracket X
  \rrbracket)^\times$, together with the integer-power derivative rule and Bernoulli differential
  equation;
* canonical ring-order Nörlund Bernoulli generating series `PaperLib.Bernoulli.norlundSeries`
  $\mathcal{B}^{(\alpha)}_R(X) = (1 + (E_{\mathrm{div}}(X) - 1))^{-\alpha}$, numbers
  `PaperLib.Bernoulli.norlund` ($B_n^{(\alpha)}$), polynomials `PaperLib.Bernoulli.norlundPoly`
  ($B_n^{(\alpha)}(X)$), and bivariate generating series `PaperLib.Bernoulli.norlundPolySeries`,
  together with Appell shift, order-addition convolution, forward difference, formal derivative,
  and natural-order reflection symmetry;
* integer-order generalized Bernoulli numbers `PaperLib.Bernoulli.generalized` ($B_n^{(m)} \in
  \mathbb{Q}$ for $m \in \mathbb{Z}$), Nörlund's differential order-shift recurrence, and the
  negative-order Stirling bridge;
* natural-order specialization `PaperLib.Bernoulli.higherOrder` ($B_n^{(r)}$) and
  `PaperLib.Bernoulli.higherOrderSeries` ($\mathcal{B}^{(r)}_A(X)$), recursive binomial
  characterization, low-degree closed forms, and convergent complex and real Taylor expansions on
  $\|z\| < 2\pi$ and $(-2\pi, 2\pi)$;
* Nörlund's Stirling--Bernoulli convolution identity and its classical $r = 1$ specialization.

## References

* N. E. Nörlund, *Vorlesungen über Differenzenrechnung*, Die Grundlehren der mathematischen
  Wissenschaften, Vol. 13, Verlag von Julius Springer, Berlin, 1924, Ch. 6.
* L. Comtet, *Advanced Combinatorics*, Springer, 1974, `doi:10.1007/978-94-010-2196-8`.
* T. Arakawa, T. Ibukiyama, and M. Kaneko, *Bernoulli Numbers and Zeta Functions*, Springer, 2014,
  `doi:10.1007/978-4-431-54919-2`.
* K. Dilcher, *Sums of Products of Bernoulli Numbers*, J. Number Theory **60** (1996), 23–41,
  `doi:10.1006/jnth.1996.0110`.
* H. M. Srivastava, *Some formulas for the Bernoulli and Euler polynomials at rational arguments*,
  Math. Proc. Cambridge Philos. Soc. **129** (2000), 77–84, `doi:10.1017/s0305004100004412`.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), 2nd ed., Graduate Texts in Mathematics 84, Springer-Verlag, New York, Chapter 15
  (Bernoulli Numbers), `doi:10.1007/978-1-4757-2103-4`, ISBN 0-387-97329-X.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science*, 2nd ed., Addison-Wesley, 1994, Chapters 6 and 7, ISBN 978-0-201-55802-9.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), 2nd ed., Cambridge
  Studies in Advanced Mathematics, Vol. 49, Cambridge University Press, Ch. 1 and Ch. 5,
  ISBN 978-1-107-60262-5.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill Book Company,
  Chapter 10, ISBN 0-07-100276-6.
* Yahia Djemmada, Levent Kargın, Mümün Can, *Partial Deranged Bell Numbers and Their
  Combinatorial Properties*, arXiv:2507.21643 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset PowerSeries
open scoped Polynomial
open Bernoulli (bernoulliGenKernel bernoulliGenKernel_of_ne_zero
  hasSum_aeval_bernoulli_mul_pow_div_factorial
  summable_norm_aeval_bernoulli_mul_pow_div_factorial)

namespace PaperLib.Bernoulli

/-! ### 1. Divided exponential units and integer-power calculus -/

section Units

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The Bernoulli generating series `bernoulliPowerSeries R` packaged as a unit in
$(R\llbracket X \rrbracket)^\times$, with inverse `PaperLib.PowerSeries.dividedExp R`. -/
@[expose]
def bernoulliUnit : (R⟦X⟧)ˣ where
  val := bernoulliPowerSeries R
  inv := PaperLib.PowerSeries.dividedExp R
  val_inv := PaperLib.PowerSeries.bernoulliPowerSeries_mul_dividedExp R
  inv_val := PaperLib.PowerSeries.dividedExp_mul_bernoulliPowerSeries R

/-- Definitional formula for `PaperLib.Bernoulli.bernoulliUnit`. -/
theorem bernoulliUnit_def :
    bernoulliUnit R =
      ⟨bernoulliPowerSeries R, PaperLib.PowerSeries.dividedExp R,
        PaperLib.PowerSeries.bernoulliPowerSeries_mul_dividedExp R,
        PaperLib.PowerSeries.dividedExp_mul_bernoulliPowerSeries R⟩ :=
  rfl

/-- Underlying power series of `PaperLib.Bernoulli.bernoulliUnit R`. -/
@[simp, grind =]
theorem val_bernoulliUnit :
    ((bernoulliUnit R : (R⟦X⟧)ˣ) : R⟦X⟧) = bernoulliPowerSeries R :=
  rfl

/-- The divided exponential power series `PaperLib.PowerSeries.dividedExp R` packaged as a unit in
$(R\llbracket X \rrbracket)^\times$, inverse to `PaperLib.Bernoulli.bernoulliUnit R`. -/
@[expose]
def expDivXUnit : (R⟦X⟧)ˣ where
  val := PaperLib.PowerSeries.dividedExp R
  inv := bernoulliPowerSeries R
  val_inv := PaperLib.PowerSeries.dividedExp_mul_bernoulliPowerSeries R
  inv_val := PaperLib.PowerSeries.bernoulliPowerSeries_mul_dividedExp R

/-- Definitional formula for `PaperLib.Bernoulli.expDivXUnit`. -/
theorem expDivXUnit_def :
    expDivXUnit R =
      ⟨PaperLib.PowerSeries.dividedExp R, bernoulliPowerSeries R,
        PaperLib.PowerSeries.dividedExp_mul_bernoulliPowerSeries R,
        PaperLib.PowerSeries.bernoulliPowerSeries_mul_dividedExp R⟩ :=
  rfl

/-- Underlying power series of `PaperLib.Bernoulli.expDivXUnit R`. -/
@[simp, grind =]
theorem val_expDivXUnit :
    ((expDivXUnit R : (R⟦X⟧)ˣ) : R⟦X⟧) = PaperLib.PowerSeries.dividedExp R :=
  rfl

/-- The multiplicative inverse of `PaperLib.Bernoulli.bernoulliUnit R` is
`PaperLib.Bernoulli.expDivXUnit R`. -/
theorem inv_bernoulliUnit : (bernoulliUnit R)⁻¹ = expDivXUnit R :=
  Units.ext rfl

/-- The multiplicative inverse of `PaperLib.Bernoulli.expDivXUnit R` is
`PaperLib.Bernoulli.bernoulliUnit R`. -/
theorem inv_expDivXUnit : (expDivXUnit R)⁻¹ = bernoulliUnit R :=
  Units.ext rfl

end Units

section UnitCalculus

/-- Formal derivative power rule for integer powers of a unit power series
$u \in (R\llbracket X \rrbracket)^\times$:
$\frac{\mathrm{d}}{\mathrm{d}X} (u^k) = k u^{k - 1} u'$ for all $k \in \mathbb{Z}$. -/
theorem derivative_units_zpow {R : Type*} [CommRing R] (u : (R⟦X⟧)ˣ) (k : ℤ) :
    d⁄dX ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) =
      C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧) := by
  refine Int.induction_on k ?_ ?_ ?_
  · simp
  · intro i ih
    let m : ℤ := (i : ℤ)
    change d⁄dX ((u ^ (m + 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
      C ((m + 1 : ℤ) : R) * ((u ^ (m + 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧)
    rw [zpow_add, zpow_one, Units.val_mul, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
    have hu : (u : R⟦X⟧) * ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
        ((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← Units.val_mul, mul_comm u, ← zpow_add_one, sub_add_cancel]
    have hsub : ((u ^ (m + 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) = ((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [add_sub_cancel_right]
    rw [hsub, Int.cast_add, Int.cast_one, map_add, map_one]
    linear_combination (C (m : R) * d⁄dX (u : R⟦X⟧)) * hu
  · intro i ih
    let m : ℤ := -(i : ℤ)
    change d⁄dX ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
      C ((m - 1 : ℤ) : R) * ((u ^ (m - 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧)
    have hmul : (((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) * (u : R⟦X⟧) =
        ((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
    have hd := congrArg (PowerSeries.derivative (R := R)) hmul
    rw [Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul] at hd
    have hstep : (u : R⟦X⟧) * d⁄dX ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
        C ((m - 1 : ℤ) : R) * ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧) := by
      rw [Int.cast_sub, Int.cast_one, map_sub, map_one]
      linear_combination hd
    have hres := congrArg (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * ·) hstep
    have hinv1 : ((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * (u : R⟦X⟧) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hinv2 : ((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
        ((u ^ (m - 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add, add_comm (-1 : ℤ) (m - 1),
        ← sub_eq_add_neg]
    rw [← mul_assoc, hinv1, one_mul] at hres
    rw [hres]
    linear_combination (C ((m - 1 : ℤ) : R) * d⁄dX (u : R⟦X⟧)) * hinv2

/-- Differential equation satisfied by integer powers of `PaperLib.Bernoulli.bernoulliUnit R`
over any commutative $\mathbb{Q}$-algebra $R$:
$k B(X)^{k + 1} = k(1 - X) B(X)^k - X \frac{\mathrm{d}}{\mathrm{d}X}(B(X)^k)$. -/
theorem intCast_smul_bernoulliUnit_zpow_add_one (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℤ) :
    (k : R) • ((bernoulliUnit R ^ (k + 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
      (k : R) • (1 - PowerSeries.X) * ((bernoulliUnit R ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) -
        PowerSeries.X *
          PowerSeries.derivative ((bernoulliUnit R ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  let u := bernoulliUnit R
  have hsq : (u : R⟦X⟧) * (u : R⟦X⟧) =
      (1 - PowerSeries.X) * (u : R⟦X⟧) - PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧) := by
    simpa [u] using PowerSeries.bernoulliPowerSeries_sq R
  have hmul : PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧) =
      (1 - PowerSeries.X) * (u : R⟦X⟧) - (u : R⟦X⟧) * (u : R⟦X⟧) := by
    linear_combination hsq
  have h1 : ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * (u : R⟦X⟧) =
      ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
  have h2 : ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * ((u : R⟦X⟧) * (u : R⟦X⟧)) =
      ((u ^ (k + 1) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [← mul_assoc, h1, ← Units.val_mul, ← zpow_add_one]
  rw [derivative_units_zpow u k, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
  calc
    PowerSeries.C (k : R) * ((u ^ (k + 1) : (R⟦X⟧)ˣ) : R⟦X⟧)
        = PowerSeries.C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) *
            ((u : R⟦X⟧) * (u : R⟦X⟧)) := by rw [← h2]; ring
    _ = PowerSeries.C (k : R) * (1 - PowerSeries.X) *
            (((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * (u : R⟦X⟧)) -
          PowerSeries.C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) *
            (PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧)) := by
          rw [hmul]; ring
    _ = PowerSeries.C (k : R) * (1 - PowerSeries.X) * ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) -
          PowerSeries.X *
            (PowerSeries.C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) *
              PowerSeries.derivative (u : R⟦X⟧)) := by
          rw [h1]; ring

end UnitCalculus

/-! ### 2. Canonical ring-order Nörlund Bernoulli series, numbers, and polynomials -/

section NorlundRingOrder

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma constantCoeff_dividedExp_sub_one :
    PowerSeries.constantCoeff (PaperLib.PowerSeries.dividedExp R - 1) = 0 := by
  simp

private lemma hasSubst_dividedExp_sub_one :
    PowerSeries.HasSubst (PaperLib.PowerSeries.dividedExp R - 1) :=
  .of_constantCoeff_zero' constantCoeff_dividedExp_sub_one

/-- Canonical ring-order Nörlund Bernoulli generating series
$\mathcal{B}^{(\alpha)}_R(X) = (1 + (E_{\mathrm{div}}(X) - 1))^{-\alpha} \in R\llbracket X
\rrbracket$ for $\alpha \in R$ in any commutative $\mathbb{Q}$-algebra $R$. -/
@[expose]
noncomputable def norlundSeries (α : R) : R⟦X⟧ :=
  PowerSeries.oneAddPow (-α) (PaperLib.PowerSeries.dividedExp R - 1)

/-- Definitional unfolding of `PaperLib.Bernoulli.norlundSeries`. -/
theorem norlundSeries_def (α : R) :
    norlundSeries α = PowerSeries.oneAddPow (-α) (PaperLib.PowerSeries.dividedExp R - 1) :=
  rfl

/-- Constant coefficient $[X^0]\mathcal{B}^{(\alpha)}_R(X) = 1$. -/
@[simp, grind =]
theorem constantCoeff_norlundSeries (α : R) :
    PowerSeries.constantCoeff (norlundSeries α) = 1 :=
  PowerSeries.constantCoeff_oneAddPow (-α) constantCoeff_dividedExp_sub_one

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PaperLib.Bernoulli.norlundSeries`. -/
@[simp, grind =]
theorem map_norlundSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (α : R) :
    PowerSeries.map f (norlundSeries α) = norlundSeries (f α) := by
  rw [norlundSeries_def, norlundSeries_def,
    PowerSeries.map_oneAddPow f (-α) hasSubst_dividedExp_sub_one, map_neg, map_sub,
    PaperLib.PowerSeries.map_dividedExp, map_one]

/-- Multiplicative order-addition law in $R\llbracket X \rrbracket$:
$\mathcal{B}^{(\alpha + \beta)}_R(X) = \mathcal{B}^{(\alpha)}_R(X) \mathcal{B}^{(\beta)}_R(X)$.
-/
theorem norlundSeries_add (α β : R) :
    norlundSeries (α + β) = norlundSeries α * norlundSeries β := by
  rw [norlundSeries_def, norlundSeries_def, norlundSeries_def, neg_add,
    PowerSeries.oneAddPow_add (-α) (-β) hasSubst_dividedExp_sub_one]

/-- Order-$0$ specialization $\mathcal{B}^{(0)}_R(X) = 1$. -/
@[simp]
theorem norlundSeries_zero : norlundSeries (0 : R) = 1 := by
  rw [norlundSeries_def, neg_zero, PowerSeries.oneAddPow_zero hasSubst_dividedExp_sub_one]

/-- Negative natural-order specialization
$\mathcal{B}^{(-k)}_R(X) = E_{\mathrm{div}}(X)^k$. -/
theorem norlundSeries_neg_natCast (k : ℕ) :
    norlundSeries (-(k : R)) = PaperLib.PowerSeries.dividedExp R ^ k := by
  rw [norlundSeries_def, neg_neg, PowerSeries.oneAddPow_nat k hasSubst_dividedExp_sub_one,
    add_sub_cancel]

/-- Natural-order specialization $\mathcal{B}^{(l)}_R(X) = B_R(X)^l$. -/
theorem norlundSeries_natCast (l : ℕ) :
    norlundSeries (l : R) = bernoulliPowerSeries R ^ l := by
  have hu : IsUnit (PaperLib.PowerSeries.dividedExp R ^ l) :=
    PaperLib.PowerSeries.isUnit_dividedExp.pow l
  refine hu.mul_right_injective ?_
  dsimp only
  rw [← norlundSeries_neg_natCast (R := R) l, ← norlundSeries_add, neg_add_cancel,
    norlundSeries_zero, norlundSeries_neg_natCast, ← mul_pow,
    PaperLib.PowerSeries.dividedExp_mul_bernoulliPowerSeries, one_pow]

/-- Order-$1$ specialization $\mathcal{B}^{(1)}_R(X) = B_R(X)$. -/
@[simp]
theorem norlundSeries_one : norlundSeries (1 : R) = bernoulliPowerSeries R := by
  simpa using norlundSeries_natCast (R := R) 1

/-- Order-$-1$ specialization $\mathcal{B}^{(-1)}_R(X) = E_{\mathrm{div}}(X)$. -/
@[simp]
theorem norlundSeries_neg_one : norlundSeries (-1 : R) = PaperLib.PowerSeries.dividedExp R := by
  simpa using norlundSeries_neg_natCast (R := R) 1

/-- Integer-order unit identification $\mathcal{B}^{(m)}_R(X) = u_B^m$ in $R\llbracket X
\rrbracket$. -/
theorem norlundSeries_intCast (m : ℤ) :
    norlundSeries (m : R) = ((bernoulliUnit R ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  cases m with
  | ofNat l => simp [norlundSeries_natCast]
  | negSucc k =>
    rw [Int.cast_negSucc, norlundSeries_neg_natCast, zpow_negSucc, ← inv_pow, inv_bernoulliUnit,
      Units.val_pow_eq_pow_val, val_expDivXUnit]

/-- The $n$-th Nörlund higher-order Bernoulli number
$B_n^{(\alpha)} = n!\,[X^n]\mathcal{B}^{(\alpha)}_R(X) \in R$ of order $\alpha \in R$. -/
@[expose]
noncomputable def norlund (α : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (norlundSeries α)

/-- Definitional formula for `PaperLib.Bernoulli.norlund`. -/
theorem norlund_def (α : R) (n : ℕ) :
    norlund α n = (n.factorial : R) * PowerSeries.coeff n (norlundSeries α) :=
  rfl

/-- Coefficient extraction $[X^n]\mathcal{B}^{(\alpha)}_R(X) = (n!)^{-1} \cdot B_n^{(\alpha)}$. -/
theorem coeff_norlundSeries (α : R) (n : ℕ) :
    PowerSeries.coeff n (norlundSeries α) = (n.factorial : ℚ)⁻¹ • norlund α n := by
  rw [norlund_def, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PaperLib.Bernoulli.norlund`. -/
@[simp, grind =]
theorem map_norlund {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (α : R) (n : ℕ) :
    f (norlund α n) = norlund (f α) n := by
  rw [norlund_def, norlund_def, map_mul, map_natCast, ← PowerSeries.coeff_map, map_norlundSeries]

/-- Degree-$0$ evaluation $B_0^{(\alpha)} = 1$. -/
@[simp, grind =]
theorem norlund_zero_right (α : R) : norlund α 0 = 1 := by
  rw [norlund_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_norlundSeries]

/-- Order-$0$ evaluation $B_n^{(0)} = \delta_{n, 0}$. -/
@[simp, grind =]
theorem norlund_zero_left (n : ℕ) : norlund (0 : R) n = if n = 0 then 1 else 0 := by
  rw [norlund_def, norlundSeries_zero, PowerSeries.coeff_one]
  cases n <;> simp

/-- Order-$1$ specialization $B_n^{(1)} = \iota_R(B_n)$. -/
@[simp, grind =]
theorem norlund_one_left (n : ℕ) : norlund (1 : R) n = algebraMap ℚ R (bernoulli n) := by
  rw [norlund_def, norlundSeries_one, bernoulliPowerSeries, PowerSeries.coeff_mk,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Order-$-1$ specialization $B_n^{(-1)} = \iota_R\bigl(\frac{1}{n + 1}\bigr)$. -/
@[simp, grind =]
theorem norlund_neg_one_left (n : ℕ) :
    norlund (-1 : R) n = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) := by
  rw [norlund_def, norlundSeries_neg_one, PaperLib.PowerSeries.coeff_dividedExp,
    ← map_natCast (algebraMap ℚ R), ← map_mul, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Degree-$1$ closed formula $B_1^{(\alpha)} = -\frac{1}{2}\alpha$ for all $\alpha \in R$. -/
@[simp, grind =]
theorem norlund_one_right (α : R) : norlund α 1 = -((1 / 2 : ℚ) • α) := by
  have hderiv := congrArg (PowerSeries.coeff 0)
    (PowerSeries.derivative_oneAddPow (-α) hasSubst_dividedExp_sub_one)
  have h1F : (1 : R⟦X⟧) + (PaperLib.PowerSeries.dividedExp R - 1) =
      PaperLib.PowerSeries.dividedExp R := add_sub_cancel _ _
  rw [h1F, ← norlundSeries_def] at hderiv
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    PaperLib.PowerSeries.constantCoeff_dividedExp, one_mul, constantCoeff_norlundSeries,
    PowerSeries.constantCoeff_C, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_derivative, Nat.cast_zero, zero_add, mul_one, map_sub, PowerSeries.coeff_one,
    one_ne_zero, ↓reduceIte, sub_zero, PaperLib.PowerSeries.coeff_dividedExp] at hderiv
  rw [norlund_def, Nat.factorial_one, Nat.cast_one, one_mul, hderiv, Algebra.smul_def, neg_mul]
  norm_num [mul_comm]

/-- Binomial order-addition law for `PaperLib.Bernoulli.norlund`:
$B_n^{(\alpha + \beta)} = \sum_{k=0}^n \binom{n}{k} B_k^{(\alpha)} B_{n - k}^{(\beta)}$. -/
theorem norlund_add (α β : R) (n : ℕ) :
    norlund (α + β) n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * norlund α k * norlund β (n - k) := by
  have hc := congrArg (fun F : R⟦X⟧ ↦ (n.factorial : R) * PowerSeries.coeff n F)
    (norlundSeries_add α β)
  change norlund (α + β) n = (n.factorial : R) * PowerSeries.coeff n _ at hc
  rw [hc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [coeff_norlundSeries, coeff_norlundSeries, Algebra.smul_def, Algebra.smul_def]
  have hrat : (n.factorial : ℚ) * (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ =
      (n.choose k : ℚ) := by
    have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hle
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
    linarith
  have hmap := congrArg (algebraMap ℚ R) hrat
  rw [map_mul, map_mul, map_natCast, map_natCast] at hmap
  linear_combination norlund α k * norlund β (n - k) * hmap

/-- The $n$-th Nörlund higher-order Bernoulli polynomial
$B_n^{(\alpha)}(X) = \sum_{k=0}^n \binom{n}{k} B_k^{(\alpha)} X^{n - k} \in R[X]$. -/
@[expose]
noncomputable def norlundPoly (α : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : R) * norlund α k)

/-- Definitional formula for `PaperLib.Bernoulli.norlundPoly`. -/
theorem norlundPoly_def (α : R) (n : ℕ) :
    norlundPoly α n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : R) * norlund α k) :=
  rfl

/-- Reflected monomial-degree expansion
$B_n^{(\alpha)}(X) = \sum_{i=0}^n \binom{n}{i} B_{n - i}^{(\alpha)} X^i$ in $R[X]$. -/
theorem norlundPoly_eq_sum_monomial (α : R) (n : ℕ) :
    norlundPoly α n =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.monomial i ((n.choose i : R) * norlund α (n - i)) := by
  rw [← Finset.sum_range_reflect, Nat.add_succ_sub_one, add_zero, norlundPoly_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.choose_symm hle, Nat.sub_sub_self hle]

/-- Coefficient of $X^i$ in `PaperLib.Bernoulli.norlundPoly α n`. -/
theorem coeff_norlundPoly (α : R) (n i : ℕ) :
    (norlundPoly α n).coeff i =
      if i ≤ n then (n.choose i : R) * norlund α (n - i) else 0 := by
  rw [norlundPoly_eq_sum_monomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range_succ_iff]

/-- Evaluation of `PaperLib.Bernoulli.norlundPoly α n` at $x \in R$. -/
@[grind =]
theorem eval_norlundPoly (α : R) (n : ℕ) (x : R) :
    (norlundPoly α n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * norlund α k * x ^ (n - k) := by
  rw [norlundPoly_def, Polynomial.eval_finsetSum]
  simp [mul_assoc]

/-- Algebra evaluation of `PaperLib.Bernoulli.norlundPoly α n` at $x \in S$. -/
@[grind =]
theorem aeval_norlundPoly {S : Type*} [CommRing S] [Algebra R S] (α : R) (n : ℕ) (x : S) :
    Polynomial.aeval x (norlundPoly α n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : S) * algebraMap R S (norlund α k) * x ^ (n - k) := by
  rw [norlundPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.aeval_monomial, map_mul, map_natCast]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PaperLib.Bernoulli.norlundPoly`. -/
@[simp, grind =]
theorem map_norlundPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (α : R) (n : ℕ) :
    (norlundPoly α n).map f = norlundPoly (f α) n := by
  rw [norlundPoly_def, norlundPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, map_mul, map_natCast, map_norlund]

/-- At degree $n = 0$, $B_0^{(\alpha)}(X) = 1$. -/
@[simp, grind =]
theorem norlundPoly_zero_right (α : R) : norlundPoly α 0 = 1 := by
  simp [norlundPoly_def]

/-- At order $\alpha = 0$, $B_n^{(0)}(X) = X^n$. -/
@[simp, grind =]
theorem norlundPoly_zero_left (n : ℕ) : norlundPoly (0 : R) n = Polynomial.X ^ n := by
  ext i
  rw [coeff_norlundPoly, Polynomial.coeff_X_pow]
  by_cases hni : i = n
  · subst hni; simp
  · rw [ite_eq_right hni]
    split_ifs with hle
    · have hsub : n - i ≠ 0 := by omega
      rw [norlund_zero_left, ite_eq_right hsub, mul_zero]
    · rfl

/-- At order $\alpha = 1$, $B_n^{(1)}(X) = B_n(X)$ mapped to $R[X]$. -/
@[simp, grind =]
theorem norlundPoly_one_left (n : ℕ) :
    norlundPoly (1 : R) n = (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  ext i
  rw [coeff_norlundPoly, Polynomial.coeff_map, Polynomial.coeff_bernoulli]
  split_ifs <;> simp [norlund_one_left, mul_comm]

/-- At degree $n = 1$, $B_1^{(\alpha)}(X) = X - \frac{1}{2}\alpha$. -/
@[simp, grind =]
theorem norlundPoly_one_right (α : R) :
    norlundPoly α 1 = Polynomial.X - Polynomial.C ((1 / 2 : ℚ) • α) := by
  rw [norlundPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, norlund_zero_right, Nat.sub_zero,
    Polynomial.monomial_one_right_eq_X_pow, pow_one, Nat.choose_self, norlund_one_right,
    Nat.sub_self, Polynomial.monomial_zero_left, sub_eq_add_neg, map_neg]

/-- Evaluation at $0 \in R$ recovers `PaperLib.Bernoulli.norlund α n`. -/
@[simp, grind =]
theorem eval_zero_norlundPoly (α : R) (n : ℕ) : (norlundPoly α n).eval 0 = norlund α n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_norlundPoly, ite_eq_left (Nat.zero_le n),
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]

/-- Algebra evaluation at $0 \in S$ recovers `algebraMap R S (norlund α n)`. -/
@[simp, grind =]
theorem aeval_norlundPoly_zero {S : Type*} [CommRing S] [Algebra R S] (α : R) (n : ℕ) :
    Polynomial.aeval (0 : S) (norlundPoly α n) = algebraMap R S (norlund α n) := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.eval_zero_map,
    eval_zero_norlundPoly]

/-- Bivariate generating series
$\mathcal{B}^{(\alpha)}_R(x, X) = \mathcal{B}^{(\alpha)}_R(X) \exp_R(x X) \in R\llbracket X
\rrbracket$. -/
@[expose]
noncomputable def norlundPolySeries (α x : R) : R⟦X⟧ :=
  norlundSeries α * PowerSeries.rescale x (PowerSeries.exp R)

/-- Definitional formula for `PaperLib.Bernoulli.norlundPolySeries`. -/
theorem norlundPolySeries_def (α x : R) :
    norlundPolySeries α x = norlundSeries α * PowerSeries.rescale x (PowerSeries.exp R) :=
  rfl

private lemma coeff_mul_rescale_exp (f : R⟦X⟧) (x : R) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.rescale x (PowerSeries.exp R)) =
      (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * ((k.factorial : R) * PowerSeries.coeff k f) * x ^ (n - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.smul_def]
  have hchoose : ((n.choose k * k.factorial : ℕ) : ℚ) / (n.factorial : ℚ) =
      1 / ((n - k).factorial : ℚ) := by
    have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rw [div_eq_div_iff hn_ne hnk_ne, one_mul, ← Nat.cast_mul,
      Nat.choose_mul_factorial_mul_factorial hk]
  calc
    PowerSeries.coeff k f * (x ^ (n - k) * algebraMap ℚ R (1 / ((n - k).factorial : ℚ)))
      = algebraMap ℚ R (((n.choose k * k.factorial : ℕ) : ℚ) / (n.factorial : ℚ)) *
          PowerSeries.coeff k f * x ^ (n - k) := by rw [← hchoose]; ring
    _ = algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
          ((n.choose k : R) * ((k.factorial : R) * PowerSeries.coeff k f) * x ^ (n - k)) := by
          rw [div_eq_inv_mul, map_mul, Nat.cast_mul, map_mul, map_natCast, map_natCast]; ring

/-- Extracting $[X^n]\mathcal{B}^{(\alpha)}_R(x, X)$ yields
$(n!)^{-1} \cdot B_n^{(\alpha)}(x)$. -/
@[simp, grind =]
theorem coeff_norlundPolySeries (α x : R) (n : ℕ) :
    PowerSeries.coeff n (norlundPolySeries α x) =
      (n.factorial : ℚ)⁻¹ • (norlundPoly α n).eval x := by
  rw [norlundPolySeries_def, coeff_mul_rescale_exp, eval_norlundPoly]
  rfl

/-- Constant coefficient $[X^0]\mathcal{B}^{(\alpha)}_R(x, X) = 1$. -/
@[simp, grind =]
theorem constantCoeff_norlundPolySeries (α x : R) :
    PowerSeries.constantCoeff (norlundPolySeries α x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_norlundPolySeries,
    norlundPoly_zero_right, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul]

/-- At $x = 0$, $\mathcal{B}^{(\alpha)}_R(0, X) = \mathcal{B}^{(\alpha)}_R(X)$. -/
@[simp, grind =]
theorem norlundPolySeries_zero (α : R) : norlundPolySeries α (0 : R) = norlundSeries α := by
  rw [norlundPolySeries_def, PowerSeries.rescale_zero, RingHom.comp_apply,
    PowerSeries.constantCoeff_exp, map_one, mul_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PaperLib.Bernoulli.norlundPolySeries`. -/
@[simp, grind =]
theorem map_norlundPolySeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (α x : R) :
    PowerSeries.map f (norlundPolySeries α x) = norlundPolySeries (f α) (f x) := by
  rw [norlundPolySeries_def, norlundPolySeries_def, map_mul, map_norlundSeries,
    ← PowerSeries.rescale_map, PowerSeries.map_exp]

/-- Order-addition binomial convolution for `PaperLib.Bernoulli.norlundPoly` over $R$:
$B_n^{(\alpha + \beta)}(x + y) = \sum_{k=0}^n \binom{n}{k} B_k^{(\alpha)}(x)
B_{n - k}^{(\beta)}(y)$. -/
theorem eval_norlundPoly_add_order (α β : R) (n : ℕ) (x y : R) :
    (norlundPoly (α + β) n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (norlundPoly α k).eval x * (norlundPoly β (n - k)).eval y := by
  have hps : norlundPolySeries (α + β) (x + y) =
      norlundPolySeries α x * norlundPolySeries β y := by
    rw [norlundPolySeries_def, norlundPolySeries_def, norlundPolySeries_def, norlundSeries_add,
      ← PowerSeries.exp_mul_exp_eq_exp_add]
    ring
  have hc := congrArg (fun F : R⟦X⟧ ↦ (n.factorial : ℚ) • PowerSeries.coeff n F) hps
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_norlundPolySeries, smul_inv_smul₀ hn0, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [coeff_norlundPolySeries, coeff_norlundPolySeries, Algebra.smul_def, Algebra.smul_def,
    Algebra.smul_def, map_natCast]
  have hrat : (n.factorial : ℚ) * (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ =
      (n.choose k : ℚ) := by
    have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hle
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
    linarith
  have hmap := congrArg (algebraMap ℚ R) hrat
  rw [map_mul, map_mul, map_natCast, map_natCast] at hmap
  linear_combination (norlundPoly α k).eval x * (norlundPoly β (n - k)).eval y * hmap

/-- Order-addition binomial convolution under `Polynomial.aeval` over any $R$-algebra $S$. -/
theorem aeval_norlundPoly_add_order {S : Type*} [CommRing S] [Algebra R S]
    (α β : R) (n : ℕ) (x y : S) :
    Polynomial.aeval (x + y) (norlundPoly (α + β) n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : S) * Polynomial.aeval x (norlundPoly α k) *
          Polynomial.aeval y (norlundPoly β (n - k)) := by
  let f : R →+* S := algebraMap R S
  let _ : Algebra ℚ S := (f.comp (algebraMap ℚ R)).toAlgebra
  have heq : ∀ γ m (z : S),
      Polynomial.aeval z (norlundPoly γ m) = (norlundPoly (f γ) m).eval z := by
    intro γ m z
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, map_norlundPoly]
  simp only [heq, map_add]
  simpa using eval_norlundPoly_add_order (f α) (f β) n x y

/-- Appell binomial shift identity for `PaperLib.Bernoulli.norlundPoly` over $R$:
$B_n^{(\alpha)}(x + y) = \sum_{k=0}^n \binom{n}{k} B_k^{(\alpha)}(x) y^{n - k}$. -/
theorem eval_norlundPoly_add (α : R) (n : ℕ) (x y : R) :
    (norlundPoly α n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (norlundPoly α k).eval x * y ^ (n - k) := by
  simpa using eval_norlundPoly_add_order α 0 n x y

/-- Appell binomial shift identity under `Polynomial.aeval` over any $R$-algebra $S$. -/
theorem aeval_norlundPoly_add {S : Type*} [CommRing S] [Algebra R S]
    (α : R) (n : ℕ) (x y : S) :
    Polynomial.aeval (x + y) (norlundPoly α n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : S) * Polynomial.aeval x (norlundPoly α k) * y ^ (n - k) := by
  simpa using aeval_norlundPoly_add_order α 0 n x y

/-- Polynomial Appell translation identity in $R[X]$:
$B_n^{(\alpha)}(X + y) = \sum_{k=0}^n \binom{n}{k} y^{n - k} B_k^{(\alpha)}(X)$. -/
theorem norlundPoly_comp_X_add_C (α : R) (n : ℕ) (y : R) :
    (norlundPoly α n).comp (Polynomial.X + Polynomial.C y) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : R) * y ^ (n - k)) * norlundPoly α k := by
  have h := eval_norlundPoly_add (Polynomial.C α) n Polynomial.X (Polynomial.C y)
  have hmap : ∀ m (p : R[X]),
      ((norlundPoly α m).map Polynomial.C).eval p = (norlundPoly α m).comp p := fun m p ↦ by
    rw [Polynomial.eval_map]; rfl
  simp only [← map_norlundPoly (Polynomial.C (R := R)), hmap] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.comp_X, ← Polynomial.C_pow, map_mul, ← Polynomial.C_eq_natCast]
  ring

private lemma rescale_neg_one_bernoulliPowerSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.rescale (-1 : R) (bernoulliPowerSeries R) =
      bernoulliPowerSeries R * PowerSeries.exp R := by
  let G := bernoulliPowerSeries R
  let E := PowerSeries.exp R
  have hres := congrArg (PowerSeries.rescale (-1 : R)) (bernoulliPowerSeries_mul_exp_sub_one R)
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, map_neg, map_one] at hres
  have hexp_inv : E * PowerSeries.rescale (-1 : R) E = 1 := by
    have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := R) (1 : R) (-1 : R)
    simpa [PowerSeries.rescale_one, PowerSeries.rescale_zero] using h1
  have hmul : PowerSeries.rescale (-1 : R) G * (E - 1) = PowerSeries.X * E := by
    linear_combination -E * hres + PowerSeries.rescale (-1 : R) G * hexp_inv
  rw [← PowerSeries.X_mul_inj]
  linear_combination G * hmul - PowerSeries.rescale (-1 : R) G *
    bernoulliPowerSeries_mul_exp_sub_one R

/-- Reflection symmetry for natural-order Nörlund Bernoulli polynomials over $R$:
$B_n^{(r)}(r - x) = (-1)^n B_n^{(r)}(x)$. -/
theorem aeval_norlundPoly_sub_natCast {S : Type*} [CommRing S] [Algebra R S]
    (r n : ℕ) (x : S) :
    Polynomial.aeval ((r : S) - x) (norlundPoly (r : R) n) =
      (-1 : S) ^ n * Polynomial.aeval x (norlundPoly (r : R) n) := by
  let f : R →+* S := algebraMap R S
  let _ : Algebra ℚ S := (f.comp (algebraMap ℚ R)).toAlgebra
  have heval : ∀ (z : S),
      Polynomial.aeval z (norlundPoly (r : R) n) = (norlundPoly (r : S) n).eval z := by
    intro z
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, map_norlundPoly, map_natCast]
  rw [heval, heval]
  have hps : norlundPolySeries (r : S) ((r : S) - x) =
      PowerSeries.rescale (-1 : S) (norlundPolySeries (r : S) x) := by
    rw [norlundPolySeries_def, norlundPolySeries_def, norlundSeries_natCast, map_mul, map_pow,
      rescale_neg_one_bernoulliPowerSeries, mul_pow, PowerSeries.rescale_rescale, mul_neg,
      mul_one, mul_assoc, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.exp_mul_exp_eq_exp_add,
      sub_eq_add_neg]
  have hc := congrArg (fun F : S⟦X⟧ ↦ (n.factorial : ℚ) • PowerSeries.coeff n F) hps
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simpa [PowerSeries.coeff_rescale, coeff_norlundPolySeries, smul_inv_smul₀ hn0,
    mul_smul_comm] using hc

/-- Polynomial reflection symmetry in $R[X]$:
$B_n^{(r)}(r - X) = (-1)^n B_n^{(r)}(X)$ for $r \in \mathbb{N}$. -/
theorem norlundPoly_comp_C_sub_X_natCast (r n : ℕ) :
    (norlundPoly (r : R) n).comp (Polynomial.C (r : R) - Polynomial.X) =
      (-1) ^ n * norlundPoly (r : R) n := by
  have h := aeval_norlundPoly_sub_natCast (R := R) (S := R[X]) r n Polynomial.X
  have hcomp : Polynomial.aeval ((r : R[X]) - Polynomial.X) (norlundPoly (r : R) n) =
      (norlundPoly (r : R) n).comp (Polynomial.C (r : R) - Polynomial.X) := by
    rw [Polynomial.aeval_def]
    rfl
  rw [hcomp, Polynomial.aeval_X_left] at h
  exact h

/-- Unit-step forward difference of `PaperLib.Bernoulli.norlundPoly` under evaluation at $x \in R$:
$B_n^{(\alpha + 1)}(x + 1) - B_n^{(\alpha + 1)}(x) = n B_{n - 1}^{(\alpha)}(x)$ for $n \ge 1$
(and $0$ for $n = 0$). -/
theorem eval_norlundPoly_succ_add_one_sub (α : R) (n : ℕ) (x : R) :
    (norlundPoly (α + 1) n).eval (x + 1) - (norlundPoly (α + 1) n).eval x =
      if n = 0 then 0 else (n : R) * (norlundPoly α (n - 1)).eval x := by
  have hps : norlundPolySeries (α + 1) (x + 1) - norlundPolySeries (α + 1) x =
      PowerSeries.X * norlundPolySeries α x := by
    rw [norlundPolySeries_def, norlundPolySeries_def, norlundPolySeries_def,
      norlundSeries_add, norlundSeries_one, ← PowerSeries.exp_mul_exp_eq_exp_add x 1,
      PowerSeries.rescale_one, RingHom.id_apply]
    calc
      norlundSeries α * bernoulliPowerSeries R *
          (PowerSeries.rescale x (PowerSeries.exp R) * PowerSeries.exp R) -
        norlundSeries α * bernoulliPowerSeries R * PowerSeries.rescale x (PowerSeries.exp R) =
        norlundSeries α * (bernoulliPowerSeries R * (PowerSeries.exp R - 1)) *
          PowerSeries.rescale x (PowerSeries.exp R) := by ring
      _ = PowerSeries.X * (norlundSeries α * PowerSeries.rescale x (PowerSeries.exp R)) := by
          rw [bernoulliPowerSeries_mul_exp_sub_one]; ring
  cases n with
  | zero => simp
  | succ m =>
    have hc := congrArg (fun F : R⟦X⟧ ↦ ((m + 1).factorial : ℚ) • PowerSeries.coeff (m + 1) F)
      hps
    have hm1 : ((m + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [map_sub, coeff_norlundPolySeries, coeff_norlundPolySeries, smul_sub, smul_inv_smul₀ hm1,
      smul_inv_smul₀ hm1, PowerSeries.coeff_succ_X_mul, coeff_norlundPolySeries, smul_smul] at hc
    have hfac : ((m + 1).factorial : ℚ) * (m.factorial : ℚ)⁻¹ = ((m + 1 : ℕ) : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_cancel_right₀ hm0]
    rw [hfac, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at hc
    simpa using hc

/-- Unit-step forward difference of `PaperLib.Bernoulli.norlundPoly` in $R[X]$:
$B_n^{(\alpha + 1)}(X + 1) - B_n^{(\alpha + 1)}(X) = n B_{n - 1}^{(\alpha)}(X)$ for $n \ge 1$
(and $0$ for $n = 0$). -/
theorem norlundPoly_succ_comp_X_add_one_sub (α : R) (n : ℕ) :
    (norlundPoly (α + 1) n).comp (Polynomial.X + 1) - norlundPoly (α + 1) n =
      if n = 0 then 0 else Polynomial.C (n : R) * norlundPoly α (n - 1) := by
  have h := eval_norlundPoly_succ_add_one_sub (Polynomial.C α) n (Polynomial.X : R[X])
  have h1 : (norlundPoly (Polynomial.C α + 1) n).eval (Polynomial.X + 1) =
      (norlundPoly (α + 1) n).comp (Polynomial.X + 1) := by
    rw [← map_one (Polynomial.C (R := R)), ← map_add,
      ← map_norlundPoly (Polynomial.C (R := R)), Polynomial.eval_map]
    rfl
  have h2 : (norlundPoly (Polynomial.C α + 1) n).eval Polynomial.X = norlundPoly (α + 1) n := by
    rw [← map_one (Polynomial.C (R := R)), ← map_add,
      ← map_norlundPoly (Polynomial.C (R := R)), Polynomial.eval_map]
    exact Polynomial.comp_X
  have h3 : (norlundPoly (Polynomial.C α) (n - 1)).eval Polynomial.X = norlundPoly α (n - 1) := by
    rw [← map_norlundPoly (Polynomial.C (R := R)), Polynomial.eval_map]
    exact Polynomial.comp_X
  rw [h1, h2, h3] at h
  simpa using h

/-- Formal derivative of `PaperLib.Bernoulli.norlundPoly`:
$\frac{\mathrm{d}}{\mathrm{d}X} B_{n + 1}^{(\alpha)}(X) = (n + 1) B_n^{(\alpha)}(X)$ in
$R[X]$. -/
theorem derivative_norlundPoly_succ (α : R) (n : ℕ) :
    Polynomial.derivative (norlundPoly α (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : R) * norlundPoly α n := by
  rw [norlundPoly_def, norlundPoly_def, Polynomial.derivative_sum, Finset.sum_range_succ,
    Nat.sub_self, Polynomial.derivative_monomial, Nat.cast_zero, mul_zero,
    Polynomial.monomial_zero_right, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [Polynomial.derivative_monomial, Polynomial.C_mul_monomial,
    show n + 1 - k - 1 = n - k by omega]
  congr 1
  have hch : ((n + 1).choose k : R) * ((n + 1 - k : ℕ) : R) =
      ((n + 1 : ℕ) : R) * (n.choose k : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.choose_mul_succ_eq n k, mul_comm]
  linear_combination norlund α k * hch

end NorlundRingOrder

/-! ### 3. Integer-order generalized Bernoulli numbers -/

section IntegerOrder

/-- The $n$-th generalized (Nörlund) Bernoulli number $B_n^{(m)} \in \mathbb{Q}$ of integer
order $m \in \mathbb{Z}$, defined by specializing `PaperLib.Bernoulli.norlund` to
$(m : \mathbb{Q})$. -/
@[expose]
noncomputable def generalized (m : ℤ) (n : ℕ) : ℚ :=
  norlund (m : ℚ) n

/-- Definitional unit power characterization of `PaperLib.Bernoulli.generalized`:
$B_n^{(m)} = n!\,[X^n](u_B^m)$. -/
theorem generalized_def (m : ℤ) (n : ℕ) :
    generalized m n =
      (n.factorial : ℚ) * PowerSeries.coeff n (((bernoulliUnit ℚ ^ m : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) := by
  rw [generalized, norlund_def, norlundSeries_intCast]

/-- Generating series bridge over any commutative $\mathbb{Q}$-algebra $R$:
$[X^n](u_B^m) = \frac{B_n^{(m)}}{n!}$ in $R$. -/
theorem coeff_bernoulliUnit_zpow {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((bernoulliUnit R ^ m : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      algebraMap ℚ R (generalized m n / (n.factorial : ℚ)) := by
  have hm : (m : R) = algebraMap ℚ R (m : ℚ) := by simp
  rw [← norlundSeries_intCast, hm, ← map_norlundSeries (algebraMap ℚ R),
    PowerSeries.coeff_map, coeff_norlundSeries, generalized, smul_eq_mul, inv_mul_eq_div]

/-- Generating series bridge for negative integer powers of `PaperLib.Bernoulli.expDivXUnit R`:
$[X^n](u_E^{-m}) = \frac{B_n^{(m)}}{n!}$ in $R$. -/
theorem coeff_expDivXUnit_neg_zpow {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((expDivXUnit R ^ (-m) : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      algebraMap ℚ R (generalized m n / (n.factorial : ℚ)) := by
  have heq : expDivXUnit R ^ (-m) = bernoulliUnit R ^ m := by
    rw [← inv_bernoulliUnit, zpow_neg, inv_zpow, inv_inv]
  rw [heq, coeff_bernoulliUnit_zpow]

/-- Degree-$0$ evaluation $B_0^{(m)} = 1$ for every $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem generalized_zero_right (m : ℤ) : generalized m 0 = 1 :=
  norlund_zero_right (m : ℚ)

/-- Order-$0$ evaluation $B_n^{(0)} = \delta_{n, 0}$. -/
@[simp, grind =]
theorem generalized_zero_left (n : ℕ) : generalized 0 n = if n = 0 then 1 else 0 := by
  simp [generalized]

/-- Order-$1$ recovery of the classical Bernoulli numbers: $B_n^{(1)} = B_n$. -/
@[simp, grind =]
theorem generalized_one_left (n : ℕ) : generalized 1 n = bernoulli n := by
  simp [generalized]

/-- Order-$-1$ specialization $B_n^{(-1)} = \frac{1}{n + 1}$. -/
@[simp, grind =]
theorem generalized_neg_one_left (n : ℕ) : generalized (-1) n = 1 / (n + 1 : ℚ) := by
  simp [generalized]

/-- Degree-$1$ closed formula $B_1^{(m)} = -\frac{m}{2}$ for every $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem generalized_one_right (m : ℤ) : generalized m 1 = -(m : ℚ) / 2 := by
  rw [generalized, norlund_one_right, smul_eq_mul]
  ring

/-- Binomial order-addition law for `PaperLib.Bernoulli.generalized`:
$B_n^{(k + m)} = \sum_{i=0}^n \binom{n}{i} B_i^{(k)} B_{n - i}^{(m)}$. -/
theorem generalized_add_left (k m : ℤ) (n : ℕ) :
    generalized (k + m) n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * generalized k i * generalized m (n - i) := by
  simpa [generalized, Int.cast_add] using norlund_add (k : ℚ) (m : ℚ) n

/-- Nörlund's order-shift differential recurrence: for every nonzero $k \in \mathbb{Z}$ and
every $n \in \mathbb{N}$,
$B_n^{(k + 1)} = \left(1 - \frac{n}{k}\right) B_n^{(k)} - n B_{n - 1}^{(k)}$. -/
theorem generalized_succ_order {k : ℤ} (hk : k ≠ 0) (n : ℕ) :
    generalized (k + 1) n =
      (1 - (n : ℚ) / k) * generalized k n - (n : ℚ) * generalized k (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hcoeff := congrArg (PowerSeries.coeff (m + 1))
      (intCast_smul_bernoulliUnit_zpow_add_one ℚ k)
    simp only [smul_mul_assoc, sub_mul, one_mul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hcoeff
    rw [coeff_bernoulliUnit_zpow, coeff_bernoulliUnit_zpow, coeff_bernoulliUnit_zpow,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply] at hcoeff
    have hk0 : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ m
    rw [hfac] at hcoeff
    rw [Nat.add_sub_cancel]
    push_cast at hcoeff ⊢
    field_simp [hk0, hm0] at hcoeff ⊢
    linarith

/-- Stirling bridge for negative integer orders: for all $k, n \in \mathbb{N}$,
$\binom{n + k}{k} B_n^{(-k)} = \genfrac{\{}{\}}{0pt}{}{n + k}{k}$. -/
theorem choose_mul_generalized_neg_eq_stirlingSecond (k n : ℕ) :
    ((n + k).choose k : ℚ) * generalized (-(k : ℤ)) n =
      (Nat.stirlingSecond (n + k) k : ℚ) := by
  have hps :
      (PowerSeries.X : ℚ⟦X⟧) ^ k * PaperLib.PowerSeries.dividedExp ℚ ^ k =
        (k.factorial : ℚ) • PowerSeries.stirlingSecondPow ℚ k := by
    rw [← mul_pow, PaperLib.PowerSeries.X_mul_dividedExp_eq_exp_sub_one,
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
  have hc := congrArg (PowerSeries.coeff (n + k)) hps
  have hexp : PaperLib.PowerSeries.dividedExp ℚ ^ k =
      ((expDivXUnit ℚ ^ (k : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, val_expDivXUnit]
  have hneg : expDivXUnit ℚ ^ (k : ℤ) = bernoulliUnit ℚ ^ (-(k : ℤ)) := by
    rw [← inv_bernoulliUnit, inv_zpow, zpow_neg]
  rw [PowerSeries.coeff_X_pow_mul, hexp, hneg, coeff_bernoulliUnit_zpow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, Algebra.algebraMap_self,
    RingHom.id_apply, RingHom.id_apply] at hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n + k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  rw [Nat.cast_choose ℚ (Nat.le_add_left k n), Nat.add_sub_cancel]
  have hmul := congrArg (· * (((n + k).factorial : ℚ) / (k.factorial : ℚ))) hc
  field_simp [hn0, hk0, hnk0] at hmul ⊢
  linarith

end IntegerOrder

/-! ### 4. Natural-order specialization and low-degree evaluations -/

section HigherOrderNumbers

/-- Nörlund's higher-order (generalized) Bernoulli number $B_n^{(r)} \in \mathbb{Q}$ of order
$r \in \mathbb{N}$ and degree $n \in \mathbb{N}$, defined as the specialization of
`PaperLib.Bernoulli.norlund` to $(r : \mathbb{Q})$. -/
@[expose]
noncomputable def higherOrder (r n : ℕ) : ℚ :=
  norlund (r : ℚ) n

/-- Bridge between `PaperLib.Bernoulli.higherOrder` and `PaperLib.Bernoulli.norlund`. -/
theorem higherOrder_eq_norlund (r n : ℕ) : higherOrder r n = norlund (r : ℚ) n :=
  rfl

/-- Bridge between `PaperLib.Bernoulli.higherOrder` and `PaperLib.Bernoulli.generalized`. -/
theorem higherOrder_eq_generalized (r n : ℕ) : higherOrder r n = generalized (r : ℤ) n := by
  simp [higherOrder, generalized]

/-- Factorial-cleared coefficient characterization
$B_n^{(r)} = n!\,[X^n]\bigl(B_{\mathbb{Q}}(X)^r\bigr)$. -/
theorem higherOrder_eq_factorial_mul_coeff (r n : ℕ) :
    higherOrder r n = (n.factorial : ℚ) * PowerSeries.coeff n (bernoulliPowerSeries ℚ ^ r) := by
  rw [higherOrder_eq_norlund, norlund_def, norlundSeries_natCast]

/-- Order-$0$ boundary specialization $B_n^{(0)} = \delta_{n, 0}$. -/
@[simp, grind =]
theorem higherOrder_zero_left (n : ℕ) : higherOrder 0 n = if n = 0 then 1 else 0 := by
  simp [higherOrder]

/-- Degree-$0$ evaluation $B_0^{(r)} = 1$ for every order $r \in \mathbb{N}$. -/
@[simp, grind =]
theorem higherOrder_zero_right (r : ℕ) : higherOrder r 0 = 1 :=
  norlund_zero_right (r : ℚ)

/-- Order-$1$ recovery of the classical Bernoulli numbers: $B_n^{(1)} = B_n$. -/
@[simp, grind =]
theorem higherOrder_one_left (n : ℕ) : higherOrder 1 n = bernoulli n := by
  simp [higherOrder]

/-- Order-stepping binomial recurrence
$B_n^{(r + 1)} = \sum_{k = 0}^n \binom{n}{k} B_k^{(r)} B_{n - k}$. -/
theorem higherOrder_succ (r n : ℕ) :
    higherOrder (r + 1) n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * higherOrder r k * bernoulli (n - k) := by
  simpa [higherOrder, Nat.cast_add, Nat.cast_one, higherOrder_one_left] using
    norlund_add (r : ℚ) 1 n

/-- Pattern-matching characterization of `PaperLib.Bernoulli.higherOrder`. -/
theorem higherOrder_def (r n : ℕ) :
    higherOrder r n =
      match r with
      | 0 => if n = 0 then 1 else 0
      | r + 1 =>
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * higherOrder r k * bernoulli (n - k) := by
  cases r with
  | zero => exact higherOrder_zero_left n
  | succ r => exact higherOrder_succ r n

/-- Closed formula $B_1^{(r)} = -\frac{r}{2}$ for degree $1$ and all $r \in \mathbb{N}$. -/
theorem higherOrder_one_right (r : ℕ) : higherOrder r 1 = -(r : ℚ) / 2 := by
  rw [higherOrder, norlund_one_right, smul_eq_mul]
  ring

/-- Closed formula $B_2^{(r)} = \frac{r(3r - 1)}{12}$ for degree $2$ and all $r \in \mathbb{N}$. -/
theorem higherOrder_two_right (r : ℕ) : higherOrder r 2 = (r : ℚ) * (3 * (r : ℚ) - 1) / 12 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [higherOrder_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show 2 - 1 = 1 from rfl]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, higherOrder_zero_right, Nat.sub_zero,
      bernoulli_two, Nat.choose_one_right, Nat.cast_ofNat, higherOrder_one_right, bernoulli_one,
      Nat.choose_self, ih, Nat.sub_self, bernoulli_zero, mul_one, Nat.cast_add]
    ring

/-- Closed formula $B_3^{(r)} = -\frac{r^2(r - 1)}{8}$ for degree $3$ and all $r \in \mathbb{N}$.
-/
theorem higherOrder_three_right (r : ℕ) :
    higherOrder r 3 = -(r : ℚ) ^ 2 * ((r : ℚ) - 1) / 8 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [higherOrder_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
    simp only [Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      show Nat.choose 3 2 = 3 by decide, higherOrder_zero_right, higherOrder_one_right,
      higherOrder_two_right, ih, hb3, bernoulli_zero, bernoulli_one, bernoulli_two, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    ring

end HigherOrderNumbers

/-! ### 5. Formal exponential generating series and addition law -/

section FormalGeneratingSeries

private lemma div_factorial_mul_div_factorial_eq {n k : ℕ} (hk : k ≤ n) (a b : ℚ) :
    (a / (k.factorial : ℚ)) * (b / ((n - k).factorial : ℚ)) =
      ((n.choose k : ℚ) * a * b) / (n.factorial : ℚ) := by
  have hch : ((n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hfk hfnk) hfn, ← hch]
  ring

/-- The formal exponential generating series
$\sum_{n = 0}^\infty \iota_A(B_n^{(r)} / n!) X^n \in A\llbracket X \rrbracket$ of the order-$r$
Nörlund Bernoulli numbers over a commutative $\mathbb{Q}$-algebra $A$, defined as the
specialization of `PaperLib.Bernoulli.norlundSeries` to $(r : A)$. -/
@[expose]
noncomputable def higherOrderSeries (A : Type*) [CommRing A] [Algebra ℚ A] (r : ℕ) : A⟦X⟧ :=
  norlundSeries (r : A)

section SeriesAPI

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Coefficient of $X^n$ in `PaperLib.Bernoulli.higherOrderSeries A r`. -/
@[simp, grind =]
theorem coeff_higherOrderSeries (r n : ℕ) :
    PowerSeries.coeff n (higherOrderSeries A r) =
      algebraMap ℚ A (higherOrder r n / (n.factorial : ℚ)) := by
  have hr : (r : A) = algebraMap ℚ A (r : ℚ) := by simp
  rw [higherOrderSeries, hr, ← map_norlundSeries (algebraMap ℚ A), PowerSeries.coeff_map,
    coeff_norlundSeries, higherOrder, smul_eq_mul, inv_mul_eq_div]

/-- Definitional unfolding of `PaperLib.Bernoulli.higherOrderSeries`. -/
theorem higherOrderSeries_def (r : ℕ) :
    higherOrderSeries A r =
      PowerSeries.mk fun n ↦ algebraMap ℚ A (higherOrder r n / (n.factorial : ℚ)) := by
  ext n
  simp

/-- Constant term $[X^0]\mathcal{B}^{(r)}_A(X) = 1$ for every order $r \in \mathbb{N}$. -/
@[simp]
theorem constantCoeff_higherOrderSeries (r : ℕ) :
    PowerSeries.constantCoeff (higherOrderSeries A r) = 1 :=
  constantCoeff_norlundSeries (r : A)

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `higherOrderSeries`. -/
@[simp]
theorem map_higherOrderSeries {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B) (r : ℕ) :
    PowerSeries.map f (higherOrderSeries A r) = higherOrderSeries B r := by
  simp [higherOrderSeries]

end SeriesAPI

/-- Formal power representation $\mathcal{B}^{(r)}_A(X) = (\mathcal{B}_A(X))^r$ in
$A\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $A$. -/
theorem higherOrderSeries_eq_pow (A : Type*) [CommRing A] [Algebra ℚ A] (r : ℕ) :
    higherOrderSeries A r = bernoulliPowerSeries A ^ r :=
  norlundSeries_natCast (R := A) r

/-- Formal annihilation identity
$\mathcal{B}^{(r)}_A(X) (\exp_A(X) - 1)^r = X^r$ in $A\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra $A$. -/
theorem higherOrderSeries_mul_exp_sub_one_pow (A : Type*) [CommRing A] [Algebra ℚ A] (r : ℕ) :
    higherOrderSeries A r * (PowerSeries.exp A - 1) ^ r = PowerSeries.X ^ r := by
  rw [higherOrderSeries_eq_pow, ← mul_pow, bernoulliPowerSeries_mul_exp_sub_one]

/-- Multiplicative order-addition law
$\mathcal{B}^{(r + s)}_A(X) = \mathcal{B}^{(r)}_A(X) \mathcal{B}^{(s)}_A(X)$ in
$A\llbracket X \rrbracket$. -/
theorem higherOrderSeries_add (A : Type*) [CommRing A] [Algebra ℚ A] (r s : ℕ) :
    higherOrderSeries A (r + s) = higherOrderSeries A r * higherOrderSeries A s := by
  rw [higherOrderSeries_eq_pow, higherOrderSeries_eq_pow, higherOrderSeries_eq_pow, pow_add]

/-- Binomial order-addition convolution law
$B_n^{(r + s)} = \sum_{k = 0}^n \binom{n}{k} B_k^{(r)} B_{n - k}^{(s)}$ for all
$r, s, n \in \mathbb{N}$. -/
theorem higherOrder_add (r s n : ℕ) :
    higherOrder (r + s) n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * higherOrder r k * higherOrder s (n - k) := by
  simpa [higherOrder, Nat.cast_add] using norlund_add (r : ℚ) (s : ℚ) n

end FormalGeneratingSeries

/-! ### 6. Convergent complex and real exponential generating series -/

section AnalyticGeneratingSeries

private lemma aeval_zero_bernoulli_complex (n : ℕ) :
    Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli n) = (bernoulli n : ℂ) := by
  rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero,
    eq_ratCast]

private lemma summable_norm_bernoulli_complex {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    Summable (fun n : ℕ ↦ ‖(bernoulli n : ℂ) * z ^ n / (n.factorial : ℂ)‖) := by
  simpa only [aeval_zero_bernoulli_complex] using
    summable_norm_aeval_bernoulli_mul_pow_div_factorial 0 hz

private lemma hasSum_bernoulli_complex {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (bernoulli n : ℂ) * z ^ n / (n.factorial : ℂ))
      (bernoulliGenKernel 0 z) := by
  simpa only [aeval_zero_bernoulli_complex] using
    hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz

private lemma higherOrder_complex_term_succ (r n : ℕ) (z : ℂ) :
    (higherOrder (r + 1) n : ℂ) * z ^ n / (n.factorial : ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        ((higherOrder r k : ℂ) * z ^ k / (k.factorial : ℂ)) *
          ((bernoulli (n - k) : ℂ) * z ^ (n - k) / ((n - k).factorial : ℂ)) := by
  rw [higherOrder_succ, Rat.cast_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hpow : z ^ k * z ^ (n - k) = z ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkle]
  have hch : ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast
  rw [div_mul_div_comm, div_eq_div_iff hfn (mul_ne_zero hfk hfnk)]
  calc
    (n.choose k : ℂ) * (higherOrder r k : ℂ) * (bernoulli (n - k) : ℂ) * z ^ n *
        ((k.factorial : ℂ) * ((n - k).factorial : ℂ))
      = ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) *
          ((higherOrder r k : ℂ) * (bernoulli (n - k) : ℂ) * z ^ n) := by ring
    _ = (n.factorial : ℂ) * ((higherOrder r k : ℂ) * (bernoulli (n - k) : ℂ) *
          (z ^ k * z ^ (n - k))) := by rw [hch, hpow]
    _ = (higherOrder r k : ℂ) * z ^ k * ((bernoulli (n - k) : ℂ) * z ^ (n - k)) *
          (n.factorial : ℂ) := by ring

/-- Absolute summability of the complex exponential generating series
$\sum_{n = 0}^\infty B_n^{(r)} \frac{z^n}{n!}$ on the open disk $\|z\| < 2\pi$. -/
theorem summable_norm_higherOrder_complex (r : ℕ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    Summable (fun n : ℕ ↦ ‖(higherOrder r n : ℂ) * z ^ n / (n.factorial : ℂ)‖) := by
  induction r with
  | zero =>
    have h0 : (fun n : ℕ ↦ ‖(higherOrder 0 n : ℂ) * z ^ n / (n.factorial : ℂ)‖) =
        fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n
      cases n <;> simp
    rw [h0]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  | succ r ih =>
    simp_rw [higherOrder_complex_term_succ]
    exact summable_norm_sum_mul_range_of_summable_norm
      (f := fun k : ℕ ↦ (higherOrder r k : ℂ) * z ^ k / (k.factorial : ℂ))
      (g := fun l : ℕ ↦ (bernoulli l : ℂ) * z ^ l / (l.factorial : ℂ))
      ih (summable_norm_bernoulli_complex hz)

/-- Convergent complex exponential generating series of the higher-order Bernoulli numbers on the
open disk $\|z\| < 2\pi$: $\sum_{n = 0}^\infty B_n^{(r)} \frac{z^n}{n!} = g(0, z)^r$. -/
theorem hasSum_higherOrder_complex (r : ℕ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (higherOrder r n : ℂ) * z ^ n / (n.factorial : ℂ))
      ((bernoulliGenKernel 0 z) ^ r) := by
  induction r with
  | zero =>
    have h0 : (fun n : ℕ ↦ (higherOrder 0 n : ℂ) * z ^ n / (n.factorial : ℂ)) =
        fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
      ext n
      cases n <;> simp
    rw [h0, pow_zero]
    exact hasSum_ite_eq 0 (1 : ℂ)
  | succ r ih =>
    simp_rw [higherOrder_complex_term_succ]
    have hprod := hasSum_sum_range_mul_of_summable_norm
      (f := fun k : ℕ ↦ (higherOrder r k : ℂ) * z ^ k / (k.factorial : ℂ))
      (g := fun l : ℕ ↦ (bernoulli l : ℂ) * z ^ l / (l.factorial : ℂ))
      (summable_norm_higherOrder_complex r hz) (summable_norm_bernoulli_complex hz)
    rwa [ih.tsum_eq, (hasSum_bernoulli_complex hz).tsum_eq, ← pow_succ] at hprod

/-- `tsum` evaluation of the complex exponential generating series
$\sum_{n = 0}^\infty B_n^{(r)} \frac{z^n}{n!} = g(0, z)^r$ on $\|z\| < 2\pi$. -/
theorem tsum_higherOrder_complex (r : ℕ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    (∑' n : ℕ, (higherOrder r n : ℂ) * z ^ n / (n.factorial : ℂ)) =
      (bernoulliGenKernel 0 z) ^ r :=
  (hasSum_higherOrder_complex r hz).tsum_eq

/-- Convergent real exponential generating series of the higher-order Bernoulli numbers on
$(-2\pi, 2\pi)$: $\sum_{n = 0}^\infty B_n^{(r)} \frac{t^n}{n!}$ equals $1$ at $t = 0$ and
$\bigl(\frac{t}{e^t - 1}\bigr)^r$ for $t \ne 0$. -/
theorem hasSum_higherOrder_real (r : ℕ) {t : ℝ} (ht : |t| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (higherOrder r n : ℝ) * t ^ n / (n.factorial : ℝ))
      (if t = 0 then 1 else (t / (Real.exp t - 1)) ^ r) := by
  have hz : ‖(t : ℂ)‖ < 2 * Real.pi := by simpa [Complex.norm_real] using ht
  have hre := Complex.hasSum_re (hasSum_higherOrder_complex r hz)
  refine (hre.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : (higherOrder r n : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((higherOrder r n : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · by_cases ht0 : t = 0
    · subst ht0
      simp
    · simp only [ht0, ↓reduceIte]
      have hzc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      rw [bernoulliGenKernel_of_ne_zero 0 hzc, zero_mul, Complex.exp_zero, mul_one,
        ← Complex.ofReal_exp]
      have hval : ((t : ℂ) / ((Real.exp t : ℂ) - 1)) ^ r =
          (((t / (Real.exp t - 1)) ^ r : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hval, Complex.ofReal_re]

/-- `tsum` evaluation of the real exponential generating series of `PaperLib.Bernoulli.higherOrder`
on $|t| < 2\pi$. -/
theorem tsum_higherOrder_real (r : ℕ) {t : ℝ} (ht : |t| < 2 * Real.pi) :
    (∑' n : ℕ, (higherOrder r n : ℝ) * t ^ n / (n.factorial : ℝ)) =
      if t = 0 then 1 else (t / (Real.exp t - 1)) ^ r :=
  (hasSum_higherOrder_real r ht).tsum_eq

/-- For every nonzero real number $t$ with $|t| < 2\pi$,
$\sum_{n = 0}^\infty B_n^{(r)} \frac{t^n}{n!} = \bigl(\frac{t}{e^t - 1}\bigr)^r$. -/
theorem tsum_higherOrder_real_of_ne_zero (r : ℕ) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < 2 * Real.pi) :
    (∑' n : ℕ, (higherOrder r n : ℝ) * t ^ n / (n.factorial : ℝ)) =
      (t / (Real.exp t - 1)) ^ r := by
  simpa [ht0] using tsum_higherOrder_real r ht

end AnalyticGeneratingSeries

/-! ### 7. Nörlund's Stirling–Bernoulli convolution identity -/

section StirlingBernoulliConvolution

private lemma sum_range_add_choose_stirlingSecond_higherOrder (n j r : ℕ) :
    (∑ m ∈ Finset.range (n + r + 1),
      ((n + r).choose m : ℚ) * (m.stirlingSecond (j + r) : ℚ) * higherOrder r (n + r - m)) =
    ∑ k ∈ Finset.Icc j n,
      ((n + r).choose (k + r) : ℚ) * ((k + r).stirlingSecond (j + r) : ℚ) *
        higherOrder r (n - k) := by
  have hsub : Finset.Icc (j + r) (n + r) ⊆ Finset.range (n + r + 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun m _ ↦ m - r) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
      (fun k hk ↦ ⟨k + r, ?_, Nat.add_sub_cancel k r⟩) (fun m hm ↦ ?_)
    · rw [Finset.mem_Icc] at hm ⊢
      omega
    · rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · rw [Finset.mem_Icc] at hk ⊢
      omega
    · rw [Finset.mem_Icc] at hm
      have hmr : m - r + r = m := Nat.sub_add_cancel (by omega)
      have hsub_eq : n + r - m = n - (m - r) := by omega
      rw [hmr, hsub_eq]
  · intro m hm hnot
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc] at hnot
    have hlt : m < j + r := by omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]

private lemma choose_add_mul_factorial_eq_add_factorial (m r : ℕ) :
    (((m + r).choose r : ℚ) * (r.factorial : ℚ) * (m.factorial : ℚ)) =
      ((m + r).factorial : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r m)
  rw [Nat.add_sub_cancel_right] at h
  exact_mod_cast h

/-- Nörlund's Stirling--Bernoulli convolution identity:
$\sum_{k = j}^n \binom{n + r}{k + r} \genfrac{\{}{\}}{0pt}{}{k + r}{j + r} B_{n - k}^{(r)} =
\frac{\binom{n + r}{r}}{\binom{j + r}{r}} \genfrac{\{}{\}}{0pt}{}{n}{j}$ for all
$n, j, r \in \mathbb{N}$. -/
theorem sum_choose_stirlingSecond_higherOrder (n j r : ℕ) :
    ∑ k ∈ Finset.Icc j n,
      ((n + r).choose (k + r) : ℚ) * ((k + r).stirlingSecond (j + r) : ℚ) * higherOrder r (n - k) =
    (((n + r).choose r : ℚ) / ((j + r).choose r : ℚ)) * (n.stirlingSecond j : ℚ) := by
  have hps :
      (((j + r).factorial : ℚ) • PowerSeries.stirlingSecondPow ℚ (j + r)) * higherOrderSeries ℚ r =
        PowerSeries.X ^ r * ((j.factorial : ℚ) • PowerSeries.stirlingSecondPow ℚ j) := by
    rw [mul_comm, ← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, add_comm j r,
      pow_add, ← mul_assoc, higherOrderSeries_mul_exp_sub_one_pow,
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
  have hcoeff := congr_arg (PowerSeries.coeff (n + r)) hps
  rw [smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m l ↦ PowerSeries.coeff m (PowerSeries.stirlingSecondPow ℚ (j + r)) *
        PowerSeries.coeff l (higherOrderSeries ℚ r))] at hcoeff
  simp only [PowerSeries.coeff_stirlingSecondPow, coeff_higherOrderSeries,
    Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
  have hsum_div :
      (∑ m ∈ Finset.range (n + r + 1),
        ((m.stirlingSecond (j + r) : ℚ) / (m.factorial : ℚ)) *
          (higherOrder r (n + r - m) / ((n + r - m).factorial : ℚ))) =
      (∑ m ∈ Finset.range (n + r + 1),
        ((n + r).choose m : ℚ) * (m.stirlingSecond (j + r) : ℚ) * higherOrder r (n + r - m)) /
        ((n + r).factorial : ℚ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun m hm ↦
      div_factorial_mul_div_factorial_eq (Finset.mem_range_succ_iff.mp hm) _ _
  rw [hsum_div, sum_range_add_choose_stirlingSecond_higherOrder] at hcoeff
  have hfnr : ((n + r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n + r).factorial_ne_zero
  have hfjr : ((j + r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (j + r).factorial_ne_zero
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfr : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hch_jr : ((j + r).choose r : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left r j)).ne'
  set S : ℚ := ∑ k ∈ Finset.Icc j n,
    ((n + r).choose (k + r) : ℚ) * ((k + r).stirlingSecond (j + r) : ℚ) * higherOrder r (n - k)
  have hS : S = ((n + r).factorial : ℚ) / ((j + r).factorial : ℚ) *
      ((j.factorial : ℚ) * ((n.stirlingSecond j : ℚ) / (n.factorial : ℚ))) := by
    have hmul := congr_arg
      (fun q : ℚ ↦ ((n + r).factorial : ℚ) / ((j + r).factorial : ℚ) * q) hcoeff
    field_simp at hmul ⊢
    linarith
  rw [hS, ← choose_add_mul_factorial_eq_add_factorial n r,
    ← choose_add_mul_factorial_eq_add_factorial j r]
  field_simp

/-- Classical $r = 1$ Stirling--Bernoulli convolution identity:
$\sum_{k = j}^n \binom{n + 1}{k + 1} \genfrac{\{}{\}}{0pt}{}{k + 1}{j + 1} B_{n - k} =
\frac{n + 1}{j + 1} \genfrac{\{}{\}}{0pt}{}{n}{j}$. -/
theorem sum_choose_stirlingSecond_bernoulli (n j : ℕ) :
    ∑ k ∈ Finset.Icc j n,
      ((n + 1).choose (k + 1) : ℚ) * ((k + 1).stirlingSecond (j + 1) : ℚ) * bernoulli (n - k) =
    ((n + 1 : ℚ) / (j + 1 : ℚ)) * (n.stirlingSecond j : ℚ) := by
  simpa [higherOrder_one_left] using sum_choose_stirlingSecond_higherOrder n j 1

end StirlingBernoulliConvolution

example : higherOrder 2 2 = 5 / 6 := by
  rw [higherOrder_two_right]
  norm_num

example : generalized 2 2 ≠ generalized (-2) 2 := by
  have hpos : generalized 2 2 = 5 / 6 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← higherOrder_eq_generalized, higherOrder_two_right]
    norm_num
  have hneg : generalized (-2) 2 = 7 / 6 := by
    have h := choose_mul_generalized_neg_eq_stirlingSecond 2 2
    have hst : Nat.stirlingSecond 4 2 = 7 := by decide
    have hch : (4 : ℕ).choose 2 = 6 := by decide
    norm_num [hst, hch] at h
    linarith
  rw [hpos, hneg]
  norm_num

example :
    ∑ k ∈ Finset.Icc 1 2,
      ((2 + 2).choose (k + 2) : ℚ) * ((k + 2).stirlingSecond (1 + 2) : ℚ) * higherOrder 2 (2 - k) =
    (((2 + 2).choose 2 : ℚ) / ((1 + 2).choose 2 : ℚ)) * ((2 : ℕ).stirlingSecond 1 : ℚ) :=
  sum_choose_stirlingSecond_higherOrder 2 1 2

end PaperLib.Bernoulli
