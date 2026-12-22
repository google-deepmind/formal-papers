module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Farey Dissection, Shifted Jacobi Theta Poisson Summation, and Lorentzian Fourier Transform

Analytic infrastructure for Kloosterman's circle method on diagonal quaternary quadratic forms:
1. **Farey dissection** of order $Q \ge 1$ (`fareyLeftDenom`, `fareyRightDenom`, `fareyLeftArc`,
   `fareyRightArc`, `intervalIntegral_eq_sum_fareyArcs`): decomposes $\int_0^1 f(\alpha)\,d\alpha$
   of any continuous $1$-periodic function into Farey arcs centered at $a/q$ ($1 \le q \le Q$,
   $0 \le a < q$, $\gcd(a, q) = 1$) with endpoints expressed via modular inverses in
   $\mathbb{Z}/q\mathbb{Z}$.
2. **Outer Farey sliver Fourier expansion** (`fareySliverCoeff`, `fareySliverCap`,
   `integral_fareyRightSliver_eq_sum`, `integral_fareyLeftSliver_eq_sum`,
   `norm_fareySliverCoeff_le`, `sum_fareySliverCap_le`): separates the $a$-dependent outer slivers
   $(1/(q(q+Q)), \theta''_{a,q})$ and $(-\theta'_{a,q}, -1/(q(q+Q)))$ into additive characters
   $e(u \bar{a}/q)$ with $L^1$ norm $\le 2 + \log q$ via summation by parts.
3. **Shifted Jacobi theta Poisson summation** (`shiftedTheta_poisson`): deduces the exact Poisson
   summation identity for $\sum_{k \in \mathbb{Z}} \exp(-\pi w (q k + r)^2)$ ($\mathrm{Re}\,w >
   0$) from Mathlib's `jacobiTheta₂_functional_equation`.
4. **Lorentzian Fourier integral** (`integral_lorentzian_cexp`): evaluates
   $\int_{-\infty}^{\infty} e(-m\beta) / (Y^{-4} + 4\beta^2)\,d\beta =
   \frac{\pi}{2} Y^2 e^{-\pi |m| / Y^2}$ from TauCeti's Cauchy characteristic function.

## Main definitions

- `PaperLib.NumberTheory.RomanoffSumset.fareyLeftDenom`
- `PaperLib.NumberTheory.RomanoffSumset.fareyRightDenom`
- `PaperLib.NumberTheory.RomanoffSumset.fareyLeftArc`
- `PaperLib.NumberTheory.RomanoffSumset.fareyRightArc`
- `PaperLib.NumberTheory.RomanoffSumset.fareySliverCoeff`
- `PaperLib.NumberTheory.RomanoffSumset.fareySliverCap`

## Main results

- `PaperLib.NumberTheory.RomanoffSumset.intervalIntegral_eq_sum_fareyArcs`
- `PaperLib.NumberTheory.RomanoffSumset.integral_fareyRightSliver_eq_sum`
- `PaperLib.NumberTheory.RomanoffSumset.integral_fareyLeftSliver_eq_sum`
- `PaperLib.NumberTheory.RomanoffSumset.norm_fareySliverCoeff_le`
- `PaperLib.NumberTheory.RomanoffSumset.sum_fareySliverCap_le`
- `PaperLib.NumberTheory.RomanoffSumset.shiftedTheta_poisson`
- `PaperLib.NumberTheory.RomanoffSumset.integral_lorentzian_cexp`

## References

- H. D. Kloosterman, *On the representation of numbers in the form $ax^2 + by^2 + cz^2 + dt^2$*,
  Acta Math. **49** (1926), 407–464. DOI: `10.1007/BF02564120`.
- H. Iwaniec, *Topics in Classical Automorphic Forms*, Grad. Stud. Math. **17**, Amer. Math.
  Soc., Providence, RI, 1997, Chapter 11. ISBN: `978-0-8218-0777-4`.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.NumberTheory.RomanoffSumset

open Filter Finset MeasureTheory
open scoped Topology BigOperators

/-! ### 1. Farey Neighbor Denominators and Arc Radii -/

/-- Left Farey neighbor denominator $q' \in (Q - q, Q]$ satisfying $a q' \equiv 1 \pmod q$. -/
def fareyLeftDenom (Q q a : ℕ) : ℕ :=
  let r := ZMod.val ((a : ZMod q)⁻¹)
  (Q - q) + ((r + (q - 1 - (Q - q) % q)) % q) + 1

/-- Right Farey neighbor denominator $q'' \in (Q - q, Q]$ satisfying $a q'' \equiv -1 \pmod q$. -/
def fareyRightDenom (Q q a : ℕ) : ℕ :=
  let r := ZMod.val (-(a : ZMod q)⁻¹)
  (Q - q) + ((r + (q - 1 - (Q - q) % q)) % q) + 1

/-- Left Farey arc radius $\theta'_{a,q} = \frac{1}{q(q + q')}$. -/
noncomputable def fareyLeftArc (Q q a : ℕ) : ℝ :=
  1 / ((q : ℝ) * ((q : ℝ) + (fareyLeftDenom Q q a : ℝ)))

/-- Right Farey arc radius $\theta''_{a,q} = \frac{1}{q(q + q'')}$. -/
noncomputable def fareyRightArc (Q q a : ℕ) : ℝ :=
  1 / ((q : ℝ) * ((q : ℝ) + (fareyRightDenom Q q a : ℝ)))

private lemma shift_mod_bounds {Q q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (r : ℕ) :
    Q - q < (Q - q) + ((r + (q - 1 - (Q - q) % q)) % q) + 1 ∧
      (Q - q) + ((r + (q - 1 - (Q - q) % q)) % q) + 1 ≤ Q := by
  have hlt : (r + (q - 1 - (Q - q) % q)) % q < q := Nat.mod_lt _ (by omega)
  omega

private lemma shift_mod_congr {Q q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ((Q - q) + ((r + (q - 1 - (Q - q) % q)) % q) + 1) % q = r % q := by
  have hmod_lt : (Q - q) % q < q := Nat.mod_lt _ (by omega)
  have h1 : (Q - q) + ((r + (q - 1 - (Q - q) % q)) % q) + 1 ≡
      (Q - q) % q + (r + (q - 1 - (Q - q) % q)) + 1 [MOD q] := by
    have ha : (Q - q) ≡ (Q - q) % q [MOD q] := (Nat.mod_modEq (Q - q) q).symm
    have hb : (r + (q - 1 - (Q - q) % q)) % q ≡ r + (q - 1 - (Q - q) % q) [MOD q] :=
      Nat.mod_modEq _ q
    exact (ha.add hb).add rfl
  have h2 : (Q - q) % q + (r + (q - 1 - (Q - q) % q)) + 1 = r + q := by omega
  change ((Q - q) + ((r + (q - 1 - (Q - q) % q)) % q) + 1) % q = _
  rw [h1, h2, Nat.add_mod_right]

/-- Bounds $Q - q < q' \le Q$ for `fareyLeftDenom`. -/
theorem fareyLeftDenom_bounds {Q q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (a : ℕ) :
    Q - q < fareyLeftDenom Q q a ∧ fareyLeftDenom Q q a ≤ Q :=
  shift_mod_bounds hq hqQ _

/-- Bounds $Q - q < q'' \le Q$ for `fareyRightDenom`. -/
theorem fareyRightDenom_bounds {Q q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (a : ℕ) :
    Q - q < fareyRightDenom Q q a ∧ fareyRightDenom Q q a ≤ Q :=
  shift_mod_bounds hq hqQ _

/-- Congruence $a q' \equiv 1 \pmod q$ for `fareyLeftDenom`. -/
theorem fareyLeftDenom_zmod {Q q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    (a : ZMod q) * (fareyLeftDenom Q q a : ZMod q) = 1 := by
  have : NeZero q := ⟨by omega⟩
  have hcast : (fareyLeftDenom Q q a : ZMod q) = (a : ZMod q)⁻¹ := by
    rw [← ZMod.natCast_mod, fareyLeftDenom, shift_mod_congr hq, ZMod.natCast_mod,
      ZMod.natCast_zmod_val]
  rw [hcast]
  exact ZMod.mul_inv_of_unit (a : ZMod q) ((ZMod.isUnit_iff_coprime a q).mpr hcop)

/-- Congruence $a q'' \equiv -1 \pmod q$ for `fareyRightDenom`. -/
theorem fareyRightDenom_zmod {Q q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    (a : ZMod q) * (fareyRightDenom Q q a : ZMod q) = -1 := by
  have : NeZero q := ⟨by omega⟩
  have hcast : (fareyRightDenom Q q a : ZMod q) = -(a : ZMod q)⁻¹ := by
    rw [← ZMod.natCast_mod, fareyRightDenom, shift_mod_congr hq, ZMod.natCast_mod,
      ZMod.natCast_zmod_val]
  rw [hcast, mul_neg]
  exact congrArg Neg.neg
    (ZMod.mul_inv_of_unit (a : ZMod q) ((ZMod.isUnit_iff_coprime a q).mpr hcop))

/-- Uniqueness of an integer in $(Q - q, Q]$ in a given residue class modulo $q$. -/
private lemma eq_of_mem_Ioc_of_zmod_eq {Q q x y : ℕ}
    (hx1 : Q - q < x) (hx2 : x ≤ Q) (hy1 : Q - q < y) (hy2 : y ≤ Q)
    (hmod : (x : ZMod q) = (y : ZMod q)) : x = y := by
  have h1 : x % q = y % q := (ZMod.natCast_eq_natCast_iff x y q).mp hmod
  have hdiff : ∀ u v : ℕ, Q - q < u → u ≤ Q → Q - q < v → v ≤ Q →
      u % q = v % q → u ≤ v → u = v := by
    intro u v hu1 hu2 hv1 hv2 huv hle
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp huv
    have hlt : v - u < q := by omega
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  rcases le_total x y with hxy | hyx
  · exact hdiff x y hx1 hx2 hy1 hy2 h1 hxy
  · exact (hdiff y x hy1 hy2 hx1 hx2 h1.symm hyx).symm

private lemma fareyArc_bounds_aux {Q q d : ℕ} (hq : 1 ≤ q) (hd1 : Q - q < d) (hd2 : d ≤ Q) :
    1 / ((q : ℝ) * ((Q : ℝ) + (q : ℝ))) ≤ 1 / ((q : ℝ) * ((q : ℝ) + (d : ℝ))) ∧
      1 / ((q : ℝ) * ((q : ℝ) + (d : ℝ))) ≤ 1 / ((q : ℝ) * ((Q : ℝ) + 1)) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlo : (Q : ℝ) + 1 ≤ (q : ℝ) + (d : ℝ) := by exact_mod_cast (by omega : Q + 1 ≤ q + d)
  have hhi : (q : ℝ) + (d : ℝ) ≤ (Q : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : q + d ≤ Q + q)
  exact ⟨one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hhi hq_pos.le),
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlo hq_pos.le)⟩

/-- Exact bounds $\frac{1}{q(Q+q)} \le \theta'_{a,q} \le \frac{1}{q(Q+1)}$. -/
theorem fareyLeftArc_bounds {Q q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (a : ℕ) :
    1 / ((q : ℝ) * ((Q : ℝ) + (q : ℝ))) ≤ fareyLeftArc Q q a ∧
      fareyLeftArc Q q a ≤ 1 / ((q : ℝ) * ((Q : ℝ) + 1)) :=
  have ⟨h1, h2⟩ := fareyLeftDenom_bounds hq hqQ a
  fareyArc_bounds_aux hq h1 h2

/-- Exact bounds $\frac{1}{q(Q+q)} \le \theta''_{a,q} \le \frac{1}{q(Q+1)}$. -/
theorem fareyRightArc_bounds {Q q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (a : ℕ) :
    1 / ((q : ℝ) * ((Q : ℝ) + (q : ℝ))) ≤ fareyRightArc Q q a ∧
      fareyRightArc Q q a ≤ 1 / ((q : ℝ) * ((Q : ℝ) + 1)) :=
  have ⟨h1, h2⟩ := fareyRightDenom_bounds hq hqQ a
  fareyArc_bounds_aux hq h1 h2

/-- Positivity of `fareyLeftArc`. -/
@[simp] theorem fareyLeftArc_pos {Q q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (a : ℕ) :
    0 < fareyLeftArc Q q a :=
  lt_of_lt_of_le (by positivity) (fareyLeftArc_bounds hq hqQ a).1

/-- Positivity of `fareyRightArc`. -/
@[simp] theorem fareyRightArc_pos {Q q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (a : ℕ) :
    0 < fareyRightArc Q q a :=
  lt_of_lt_of_le (by positivity) (fareyRightArc_bounds hq hqQ a).1

/-! ### 2. Farey Sequence Induction and Integral Dissection -/

/-- A Farey pair `(a, q)` representing the reduced fraction `a / q ∈ [0, 1]`. -/
private structure FareyPair where
  a : ℕ
  q : ℕ
  hq : 1 ≤ q
  haq : a ≤ q
  hcop : Nat.Coprime a q
  deriving DecidableEq

private def fareyZero : FareyPair :=
  ⟨0, 1, le_rfl, Nat.zero_le 1, (Nat.coprime_zero_left 1).mpr rfl⟩

private def fareyOne : FareyPair := ⟨1, 1, le_rfl, le_rfl, Nat.coprime_one_left 1⟩

private def FareyPair.toRat (p : FareyPair) : ℚ := (p.a : ℚ) / (p.q : ℚ)

private lemma FareyPair.ext_toRat {p₁ p₂ : FareyPair} (h : p₁.toRat = p₂.toRat) : p₁ = p₂ := by
  have hq1 : (p₁.q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := p₁.hq; omega)
  have hq2 : (p₂.q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := p₂.hq; omega)
  have hmul : (p₁.a : ℚ) * (p₂.q : ℚ) = (p₂.a : ℚ) * (p₁.q : ℚ) := by
    unfold FareyPair.toRat at h
    exact (div_eq_div_iff hq1 hq2).mp h
  have hnat : p₁.a * p₂.q = p₂.a * p₁.q := by exact_mod_cast hmul
  have hd1 : p₁.q ∣ p₂.q := p₁.hcop.symm.dvd_of_dvd_mul_left ⟨p₂.a, by linarith⟩
  have hd2 : p₂.q ∣ p₁.q := p₂.hcop.symm.dvd_of_dvd_mul_left ⟨p₁.a, by linarith⟩
  have hqeq : p₁.q = p₂.q := Nat.dvd_antisymm hd1 hd2
  have haeq : p₁.a = p₂.a := by
    have : p₁.a * p₂.q = p₂.a * p₂.q := by rwa [hqeq] at hnat
    exact Nat.eq_of_mul_eq_mul_right (by have := p₂.hq; omega) this
  cases p₁; cases p₂; simp only at haeq hqeq; subst haeq; subst hqeq; rfl

private lemma coprime_mediant {a₁ q₁ a₂ q₂ : ℕ} (hdet : a₂ * q₁ = a₁ * q₂ + 1) :
    Nat.Coprime (a₁ + a₂) (q₁ + q₂) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd (a₁ + a₂) (q₁ + q₂) ∣ (a₁ + a₂) := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (a₁ + a₂) (q₁ + q₂) ∣ (q₁ + q₂) := Nat.gcd_dvd_right _ _
  have h1 : (a₁ + a₂) * q₁ = a₁ * (q₁ + q₂) + 1 := by linarith
  have hd3 : Nat.gcd (a₁ + a₂) (q₁ + q₂) ∣ (a₁ + a₂) * q₁ := dvd_mul_of_dvd_left hd1 q₁
  have hd4 : Nat.gcd (a₁ + a₂) (q₁ + q₂) ∣ a₁ * (q₁ + q₂) := dvd_mul_of_dvd_right hd2 a₁
  rw [h1] at hd3
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd4).mp hd3)

/-- Adjacency predicate on a Farey sequence of order `Q`. -/
private def IsFareyChain (Q : ℕ) : List FareyPair → Prop
  | [] => True
  | [_] => True
  | p₁ :: p₂ :: rest =>
      p₂.a * p₁.q = p₁.a * p₂.q + 1 ∧ Q < p₁.q + p₂.q ∧ IsFareyChain Q (p₂ :: rest)

/-- Insert mediants of denominator `Q + 1` into a Farey chain of order `Q`. -/
private def insertMediants (Q : ℕ) : List FareyPair → List FareyPair
  | [] => []
  | [p] => [p]
  | p₁ :: p₂ :: rest =>
      if h : p₁.q + p₂.q = Q + 1 ∧ p₂.a * p₁.q = p₁.a * p₂.q + 1 then
        let m : FareyPair :=
          ⟨p₁.a + p₂.a, p₁.q + p₂.q, by have := p₁.hq; omega,
            by have := p₁.haq; have := p₂.haq; omega, coprime_mediant h.2⟩
        p₁ :: m :: insertMediants Q (p₂ :: rest)
      else
        p₁ :: insertMediants Q (p₂ :: rest)

/-- The Farey sequence of order `Q` (for `Q ≥ 1`). -/
private def fareySeq : ℕ → List FareyPair
  | 0 => [fareyZero, fareyOne]
  | 1 => [fareyZero, fareyOne]
  | Q + 1 => insertMediants Q (fareySeq Q)

private lemma insertMediants_head? (Q : ℕ) (L : List FareyPair) :
    (insertMediants Q L).head? = L.head? := by
  cases L with
  | nil => rfl
  | cons p₁ tail =>
    cases tail with
    | nil => rfl
    | cons p₂ rest =>
      unfold insertMediants
      split_ifs <;> rfl

private lemma insertMediants_getLast? (Q : ℕ) (L : List FareyPair) :
    (insertMediants Q L).getLast? = L.getLast? := by
  induction L with
  | nil => rfl
  | cons p₁ tail ih =>
    cases tail with
    | nil => rfl
    | cons p₂ rest =>
      unfold insertMediants
      have hne : insertMediants Q (p₂ :: rest) ≠ [] := by
        cases rest <;> simp [insertMediants]
        split_ifs <;> simp
      split_ifs
      · simp [List.getLast?_cons, ih]
      · simp [List.getLast?_cons, ih]

private lemma insertMediants_chain {Q : ℕ} {L : List FareyPair} (hL : IsFareyChain Q L) :
    IsFareyChain (Q + 1) (insertMediants Q L) := by
  induction L with
  | nil => trivial
  | cons p₁ tail ih =>
    cases tail with
    | nil => trivial
    | cons p₂ rest =>
      obtain ⟨hdet, hsum, hrest⟩ := hL
      have ih' := ih hrest
      unfold insertMediants
      split_ifs with h
      · have hhead : (insertMediants Q (p₂ :: rest)).head? = some p₂ :=
          insertMediants_head? Q (p₂ :: rest)
        cases hEq : insertMediants Q (p₂ :: rest) with
        | nil => simp [hEq] at hhead
        | cons x xs =>
          simp only [hEq, List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          rw [hEq] at ih'
          refine ⟨?_, ?_, ?_, ?_, ih'⟩
          · dsimp only; linarith
          · dsimp only; have := p₁.hq; omega
          · dsimp only; linarith
          · dsimp only; have := x.hq; omega
      · have hne : p₁.q + p₂.q ≠ Q + 1 := fun heq => h ⟨heq, hdet⟩
        have hhead : (insertMediants Q (p₂ :: rest)).head? = some p₂ :=
          insertMediants_head? Q (p₂ :: rest)
        cases hEq : insertMediants Q (p₂ :: rest) with
        | nil => simp [hEq] at hhead
        | cons x xs =>
          simp only [hEq, List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          rw [hEq] at ih'
          exact ⟨hdet, by omega, ih'⟩

private lemma fareySeq_chain (Q : ℕ) (hQ : 1 ≤ Q) : IsFareyChain Q (fareySeq Q) := by
  induction Q with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [fareySeq, IsFareyChain, fareyZero, fareyOne]
    | succ m => exact insertMediants_chain (ih (by omega))

private lemma fareySeq_head? (Q : ℕ) : (fareySeq Q).head? = some fareyZero := by
  induction Q with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change (insertMediants (m + 1) (fareySeq (m + 1))).head? = some fareyZero
      rw [insertMediants_head?, ih]

private lemma fareySeq_getLast? (Q : ℕ) : (fareySeq Q).getLast? = some fareyOne := by
  induction Q with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change (insertMediants (m + 1) (fareySeq (m + 1))).getLast? = some fareyOne
      rw [insertMediants_getLast?, ih]

private lemma mem_insertMediants_of_mem {Q : ℕ} {L : List FareyPair} {p : FareyPair}
    (hp : p ∈ L) : p ∈ insertMediants Q L := by
  induction L with
  | nil => cases hp
  | cons p₁ tail ih =>
    cases tail with
    | nil => simpa [insertMediants] using hp
    | cons p₂ rest =>
      unfold insertMediants
      rcases List.mem_cons.mp hp with rfl | htail
      · split_ifs <;> simp
      · split_ifs <;> simp [ih htail]

private lemma insertMediants_denom_le {Q : ℕ} {L : List FareyPair}
    (hL : ∀ p ∈ L, p.q ≤ Q) : ∀ p ∈ insertMediants Q L, p.q ≤ Q + 1 := by
  induction L with
  | nil => intro p hp; cases hp
  | cons p₁ tail ih =>
    cases tail with
    | nil =>
      intro p hp
      simp only [insertMediants, List.mem_singleton] at hp
      exact le_trans (hL p (by simp [hp])) (Nat.le_succ Q)
    | cons p₂ rest =>
      intro p hp
      unfold insertMediants at hp
      have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      split_ifs at hp with h
      · rcases List.mem_cons.mp hp with rfl | hp2
        · exact le_trans (hL p (by simp)) (Nat.le_succ Q)
        · rcases List.mem_cons.mp hp2 with rfl | hp3
          · exact le_of_eq h.1
          · exact ih' p hp3
      · rcases List.mem_cons.mp hp with rfl | hp2
        · exact le_trans (hL p (by simp)) (Nat.le_succ Q)
        · exact ih' p hp2

private lemma fareySeq_denom_le (Q : ℕ) (hQ : 1 ≤ Q) :
    ∀ p ∈ fareySeq Q, p.q ≤ Q := by
  induction Q with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      intro p hp
      change p ∈ [fareyZero, fareyOne] at hp
      rcases List.mem_cons.mp hp with rfl | hp2
      · exact le_rfl
      · rcases List.mem_singleton.mp hp2 with rfl
        exact le_rfl
    | succ m =>
      exact insertMediants_denom_le (ih (by omega))

private lemma fareyPair_toRat_lt_of_det {p₁ p₂ : FareyPair}
    (hdet : p₂.a * p₁.q = p₁.a * p₂.q + 1) : p₁.toRat < p₂.toRat := by
  unfold FareyPair.toRat
  have hq1 : (0 : ℚ) < p₁.q := Nat.cast_pos.mpr (by have := p₁.hq; omega)
  have hq2 : (0 : ℚ) < p₂.q := Nat.cast_pos.mpr (by have := p₂.hq; omega)
  rw [div_lt_div_iff₀ hq1 hq2]
  have hqdet : (p₂.a : ℚ) * (p₁.q : ℚ) = (p₁.a : ℚ) * (p₂.q : ℚ) + 1 := by exact_mod_cast hdet
  linarith

private lemma exists_adjacent_bracket {Q : ℕ} {L : List FareyPair}
    (hchain : IsFareyChain Q L) {p : FareyPair}
    (hhead : ∀ x, L.head? = some x → x.toRat < p.toRat)
    (hlast : ∀ y, L.getLast? = some y → p.toRat < y.toRat)
    (hnotmem : ∀ x ∈ L, x.toRat ≠ p.toRat)
    (hne : L ≠ []) :
    ∃ p₁ p₂ : FareyPair,
      p₁.toRat < p.toRat ∧ p.toRat < p₂.toRat ∧
      p₂.a * p₁.q = p₁.a * p₂.q + 1 ∧ Q < p₁.q + p₂.q ∧
      (∀ m : FareyPair, m.a = p₁.a + p₂.a → m.q = p₁.q + p₂.q →
        p₁.q + p₂.q = Q + 1 → m ∈ insertMediants Q L) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons p₁ tail ih =>
    cases tail with
    | nil =>
      exfalso
      have h1 := hhead p₁ rfl
      have h2 := hlast p₁ rfl
      linarith
    | cons p₂ rest =>
      obtain ⟨hdet, hsum, hrest⟩ := hchain
      have hp1 : p₁.toRat < p.toRat := hhead p₁ rfl
      have hp2ne : p₂.toRat ≠ p.toRat := hnotmem p₂ (by simp)
      rcases lt_or_gt_of_ne hp2ne with hp2lt | hp2gt
      · obtain ⟨x₁, x₂, hx1, hx2, hxdet, hxsum, hxin⟩ :=
          ih hrest (fun x hx => by
            simp only [List.head?_cons, Option.some.injEq] at hx; subst hx; exact hp2lt)
            (fun y hy => hlast y (by simpa [List.getLast?_cons_cons] using hy))
            (fun x hx => hnotmem x (List.mem_cons_of_mem _ hx))
            (List.cons_ne_nil _ _)
        refine ⟨x₁, x₂, hx1, hx2, hxdet, hxsum, ?_⟩
        intro m hma hmq hsum'
        unfold insertMediants
        split_ifs <;> simp [hxin m hma hmq hsum']
      · refine ⟨p₁, p₂, hp1, hp2gt, hdet, hsum, ?_⟩
        intro m hma hmq hsum'
        unfold insertMediants
        split_ifs with hc
        · apply List.mem_cons_of_mem
          apply List.mem_cons.mpr
          left
          cases m; simp only at hma hmq; subst hma; subst hmq; rfl
        · exact absurd ⟨hsum', hdet⟩ hc

private lemma fareySeq_mem_iff (Q : ℕ) (hQ : 1 ≤ Q) (p : FareyPair) :
    p ∈ fareySeq Q ↔ p.q ≤ Q := by
  constructor
  · exact fareySeq_denom_le Q hQ p
  · intro hpq
    induction Q with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        have hq1 : p.q = 1 := by have := p.hq; omega
        have ha : p.a = 0 ∨ p.a = 1 := by have := p.haq; omega
        change p ∈ [fareyZero, fareyOne]
        rw [List.mem_cons, List.mem_singleton]
        rcases ha with ha0 | ha1
        · left; cases p; simp only at hq1 ha0; subst hq1; subst ha0; rfl
        · right; cases p; simp only at hq1 ha1; subst hq1; subst ha1; rfl
      | succ m =>
        change p ∈ insertMediants (m + 1) (fareySeq (m + 1))
        rcases lt_or_eq_of_le hpq with hlt | heq
        · exact mem_insertMediants_of_mem (ih (by omega) (by omega))
        · have hne : fareySeq (m + 1) ≠ [] := by
            intro h; have := fareySeq_head? (m + 1); simp [h] at this
          have hnotmem : ∀ x ∈ fareySeq (m + 1), x.toRat ≠ p.toRat := by
            intro x hx hrat
            have hxp : x = p := FareyPair.ext_toRat hrat
            have hxq := fareySeq_denom_le (m + 1) (by omega) x hx
            rw [hxp] at hxq; omega
          have h0lt : fareyZero.toRat < p.toRat := by
            have hle : fareyZero.toRat ≤ p.toRat := by
              simp only [FareyPair.toRat, fareyZero, Nat.cast_zero, Nat.cast_one, zero_div]
              positivity
            exact lt_of_le_of_ne hle
              (hnotmem fareyZero (List.mem_of_head? (fareySeq_head? (m + 1))))
          have hlt1 : p.toRat < fareyOne.toRat := by
            have hle : p.toRat ≤ fareyOne.toRat := by
              simp only [FareyPair.toRat, fareyOne, Nat.cast_one, div_one]
              have hqpos : (0 : ℚ) < p.q := Nat.cast_pos.mpr (by have := p.hq; omega)
              rw [div_le_one hqpos]
              exact_mod_cast p.haq
            exact lt_of_le_of_ne hle
              (hnotmem fareyOne (List.mem_of_getLast? (fareySeq_getLast? (m + 1)))).symm
          obtain ⟨p₁, p₂, h1, h2, hdet, hsum, hmem⟩ :=
            exists_adjacent_bracket (fareySeq_chain (m + 1) (by omega))
              (fun x hx => by
                rw [fareySeq_head?, Option.some.injEq] at hx; subst hx; exact h0lt)
              (fun y hy => by
                rw [fareySeq_getLast?, Option.some.injEq] at hy; subst hy; exact hlt1)
              hnotmem hne
          have hq1 : (0 : ℚ) < p₁.q := Nat.cast_pos.mpr (by have := p₁.hq; omega)
          have hq2 : (0 : ℚ) < p₂.q := Nat.cast_pos.mpr (by have := p₂.hq; omega)
          have hqp : (0 : ℚ) < p.q := Nat.cast_pos.mpr (by have := p.hq; omega)
          have hu_pos : p₁.a * p.q < p.a * p₁.q := by
            unfold FareyPair.toRat at h1
            exact_mod_cast (div_lt_div_iff₀ hq1 hqp).mp h1
          have hv_pos : p.a * p₂.q < p₂.a * p.q := by
            unfold FareyPair.toRat at h2
            exact_mod_cast (div_lt_div_iff₀ hqp hq2).mp h2
          set u : ℕ := p.a * p₁.q - p₁.a * p.q
          set v : ℕ := p₂.a * p.q - p.a * p₂.q
          have hu1 : 1 ≤ u := by omega
          have hv1 : 1 ≤ v := by omega
          have hq_id : v * p₁.q + u * p₂.q = p.q := by
            have hiu : (u : ℤ) = (p.a : ℤ) * p₁.q - p₁.a * p.q := by omega
            have hiv : (v : ℤ) = (p₂.a : ℤ) * p.q - p.a * p₂.q := by omega
            have hidet : (p₂.a : ℤ) * p₁.q - p₁.a * p₂.q = 1 := by omega
            have hlin : (v : ℤ) * p₁.q + u * p₂.q = p.q := by rw [hiu, hiv]; nlinarith
            omega
          have ha_id : v * p₁.a + u * p₂.a = p.a := by
            have hiu : (u : ℤ) = (p.a : ℤ) * p₁.q - p₁.a * p.q := by omega
            have hiv : (v : ℤ) = (p₂.a : ℤ) * p.q - p.a * p₂.q := by omega
            have hidet : (p₂.a : ℤ) * p₁.q - p₁.a * p₂.q = 1 := by omega
            have hlin : (v : ℤ) * p₁.a + u * p₂.a = p.a := by rw [hiu, hiv]; nlinarith
            omega
          have hu_eq : u = 1 := by
            have h1' : p₁.q + u * p₂.q ≤ v * p₁.q + u * p₂.q := by nlinarith [p₁.hq]
            have h2' : p₁.q + p₂.q ≥ m + 2 := by omega
            nlinarith [p₂.hq]
          have hv_eq : v = 1 := by
            have h1' : v * p₁.q + p₂.q ≤ v * p₁.q + u * p₂.q := by nlinarith [p₂.hq]
            have h2' : p₁.q + p₂.q ≥ m + 2 := by omega
            nlinarith [p₁.hq]
          have hmq : p.q = p₁.q + p₂.q := by rw [← hq_id, hu_eq, hv_eq]; ring
          have hma : p.a = p₁.a + p₂.a := by rw [← ha_id, hu_eq, hv_eq]; ring
          exact hmem p hma hmq (by omega)

private lemma isFareyChain_pairwise_lt {Q : ℕ} {L : List FareyPair} (hL : IsFareyChain Q L) :
    L.Pairwise (fun x y => x.toRat < y.toRat) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons p₁ tail ih =>
    cases tail with
    | nil => exact List.pairwise_singleton _ _
    | cons p₂ rest =>
      obtain ⟨hdet, _, hrest⟩ := hL
      have hpw := ih hrest
      have h12 : p₁.toRat < p₂.toRat := fareyPair_toRat_lt_of_det hdet
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h12
      · exact lt_trans h12 ((List.pairwise_cons.mp hpw).1 y hy')

private lemma fareySeq_nodup (Q : ℕ) (hQ : 1 ≤ Q) : (fareySeq Q).Nodup :=
  (isFareyChain_pairwise_lt (fareySeq_chain Q hQ)).imp
    (fun h => by intro heq; subst heq; exact lt_irrefl _ h)

private lemma fareySeq_length_ge_two (Q : ℕ) : 2 ≤ (fareySeq Q).length := by
  have h0 : fareyZero ∈ fareySeq Q := List.mem_of_head? (fareySeq_head? Q)
  have h1 : fareyOne ∈ fareySeq Q := List.mem_of_getLast? (fareySeq_getLast? Q)
  have hne : fareyZero ≠ fareyOne := by intro h; cases h
  cases hL : fareySeq Q with
  | nil => simp [hL] at h0
  | cons a t =>
    cases t with
    | nil =>
      simp only [hL, List.mem_singleton] at h0 h1
      exact absurd (h0.trans h1.symm) hne
    | cons b r => simp

private lemma isFareyChain_adj {Q : ℕ} {L : List FareyPair} (hL : IsFareyChain Q L)
    (i : ℕ) (hi : i + 1 < L.length) :
    L[i + 1].a * L[i].q = L[i].a * L[i + 1].q + 1 ∧ Q < L[i].q + L[i + 1].q := by
  induction L generalizing i with
  | nil => simp at hi
  | cons p₁ tail ih =>
    cases tail with
    | nil => simp at hi
    | cons p₂ rest =>
      obtain ⟨hdet, hsum, hrest⟩ := hL
      cases i with
      | zero => exact ⟨hdet, hsum⟩
      | succ k => exact ih hrest k (by simpa using hi)

/-- Mediant point `(p₁.a + p₂.a) / (p₁.q + p₂.q)` as a real number. -/
private noncomputable def fareyMediantReal (p₁ p₂ : FareyPair) : ℝ :=
  ((p₁.a : ℝ) + (p₂.a : ℝ)) / ((p₁.q : ℝ) + (p₂.q : ℝ))

private lemma fareyMediantReal_sub_left {p₁ p₂ : FareyPair}
    (hdet : p₂.a * p₁.q = p₁.a * p₂.q + 1) :
    fareyMediantReal p₁ p₂ =
      (p₁.a : ℝ) / (p₁.q : ℝ) + 1 / ((p₁.q : ℝ) * ((p₁.q : ℝ) + (p₂.q : ℝ))) := by
  unfold fareyMediantReal
  have hq1 : (p₁.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := p₁.hq; omega)
  have hq12 : (p₁.q : ℝ) + (p₂.q : ℝ) ≠ 0 := by have := p₁.hq; have := p₂.hq; positivity
  have hrdet : (p₂.a : ℝ) * (p₁.q : ℝ) = (p₁.a : ℝ) * (p₂.q : ℝ) + 1 := by exact_mod_cast hdet
  field_simp [hq1, hq12]
  linarith

private lemma fareyMediantReal_sub_right {p₁ p₂ : FareyPair}
    (hdet : p₂.a * p₁.q = p₁.a * p₂.q + 1) :
    fareyMediantReal p₁ p₂ =
      (p₂.a : ℝ) / (p₂.q : ℝ) - 1 / ((p₂.q : ℝ) * ((p₂.q : ℝ) + (p₁.q : ℝ))) := by
  unfold fareyMediantReal
  have hq2 : (p₂.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := p₂.hq; omega)
  have hq12 : (p₁.q : ℝ) + (p₂.q : ℝ) ≠ 0 := by have := p₁.hq; have := p₂.hq; positivity
  have hrdet : (p₂.a : ℝ) * (p₁.q : ℝ) = (p₁.a : ℝ) * (p₂.q : ℝ) + 1 := by exact_mod_cast hdet
  rw [add_comm (p₂.q : ℝ) (p₁.q : ℝ)]
  field_simp [hq2, hq12]
  linarith

private lemma adj_left_denom_eq {Q : ℕ} {p₁ p₂ : FareyPair}
    (hq1Q : p₁.q ≤ Q) (hq2Q : p₂.q ≤ Q)
    (hdet : p₂.a * p₁.q = p₁.a * p₂.q + 1) (hsum : Q < p₁.q + p₂.q) :
    p₁.q = fareyLeftDenom Q p₂.q p₂.a := by
  have hbounds := fareyLeftDenom_bounds p₂.hq hq2Q p₂.a
  have hmod1 : (p₂.a : ZMod p₂.q) * (p₁.q : ZMod p₂.q) = 1 := by
    have h1 : ((p₂.a * p₁.q : ℕ) : ZMod p₂.q) = ((p₁.a * p₂.q + 1 : ℕ) : ZMod p₂.q) := by
      rw [hdet]
    simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using h1
  have hmod2 := fareyLeftDenom_zmod (Q := Q) p₂.hq p₂.hcop
  have hunit : IsUnit (p₂.a : ZMod p₂.q) := (ZMod.isUnit_iff_coprime p₂.a p₂.q).mpr p₂.hcop
  have hmod : (p₁.q : ZMod p₂.q) = (fareyLeftDenom Q p₂.q p₂.a : ZMod p₂.q) :=
    hunit.mul_left_cancel (hmod1.trans hmod2.symm)
  exact eq_of_mem_Ioc_of_zmod_eq (by omega) hq1Q hbounds.1 hbounds.2 hmod

private lemma adj_right_denom_eq {Q : ℕ} {p₁ p₂ : FareyPair}
    (hq1Q : p₁.q ≤ Q) (hq2Q : p₂.q ≤ Q)
    (hdet : p₂.a * p₁.q = p₁.a * p₂.q + 1) (hsum : Q < p₁.q + p₂.q) :
    p₂.q = fareyRightDenom Q p₁.q p₁.a := by
  have hbounds := fareyRightDenom_bounds p₁.hq hq1Q p₁.a
  have hmod1 : (p₁.a : ZMod p₁.q) * (p₂.q : ZMod p₁.q) = -1 := by
    have h1 : ((p₂.a * p₁.q : ℕ) : ZMod p₁.q) = ((p₁.a * p₂.q + 1 : ℕ) : ZMod p₁.q) := by
      rw [hdet]
    have h2 : (0 : ZMod p₁.q) = (p₁.a : ZMod p₁.q) * (p₂.q : ZMod p₁.q) + 1 := by
      simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using h1
    exact eq_neg_of_add_eq_zero_left h2.symm
  have hmod2 := fareyRightDenom_zmod (Q := Q) p₁.hq p₁.hcop
  have hunit : IsUnit (p₁.a : ZMod p₁.q) := (ZMod.isUnit_iff_coprime p₁.a p₁.q).mpr p₁.hcop
  have hmod : (p₂.q : ZMod p₁.q) = (fareyRightDenom Q p₁.q p₁.a : ZMod p₁.q) :=
    hunit.mul_left_cancel (hmod1.trans hmod2.symm)
  exact eq_of_mem_Ioc_of_zmod_eq (by omega) hq2Q hbounds.1 hbounds.2 hmod

private lemma fareyLeftDenom_one_zero (Q : ℕ) (hQ : 1 ≤ Q) :
    fareyLeftDenom Q 1 0 = Q := by
  have := fareyLeftDenom_bounds (Q := Q) (q := 1) le_rfl hQ 0; omega

private lemma fareyLeftDenom_one_one (Q : ℕ) (hQ : 1 ≤ Q) :
    fareyLeftDenom Q 1 1 = Q := by
  have := fareyLeftDenom_bounds (Q := Q) (q := 1) le_rfl hQ 1; omega

/-- **Farey dissection of order `Q`**: for any continuous `1`-periodic function `f : ℝ → ℂ` and
any `Q ≥ 1`, the integral over `[0, 1]` equals the sum of integrals over the Farey arcs centered
at `a / q` (`1 ≤ q ≤ Q`, `0 ≤ a < q`, `gcd(a, q) = 1`) with radii `fareyLeftArc Q q a` and
`fareyRightArc Q q a`. -/
theorem intervalIntegral_eq_sum_fareyArcs {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f 1) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∫ α in (0 : ℝ)..1, f α =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
          ∫ β in (-fareyLeftArc Q q a)..(fareyRightArc Q q a),
            f ((a : ℝ) / (q : ℝ) + β) := by
  let L := fareySeq Q
  have hchain : IsFareyChain Q L := fareySeq_chain Q hQ
  have hlen : 2 ≤ L.length := fareySeq_length_ge_two Q
  set N := L.length - 1
  have hN : 1 ≤ N := by omega
  have hLlen : L.length = N + 1 := by omega
  have hL0 : L[0]'(by omega) = fareyZero := by
    have hh : L.head? = some fareyZero := fareySeq_head? Q
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
    exact Option.some.inj hh
  have hLN : L[N]'(by omega) = fareyOne := by
    have hl : L.getLast? = some fareyOne := fareySeq_getLast? Q
    rw [List.getLast?_eq_getElem?] at hl
    have hidx : L.length - 1 = N := rfl
    rw [hidx, List.getElem?_eq_getElem (by omega)] at hl
    exact Option.some.inj hl
  let x : ℕ → ℝ := fun k =>
    if hk0 : k = 0 then 0
    else if hkN : k ≤ N then fareyMediantReal (L[k - 1]'(by omega)) (L[k]'(by omega))
    else 1
  have hx0 : x 0 = 0 := by simp [x]
  have hxN1 : x (N + 1) = 1 := by simp [x]
  have hsplit : ∫ α in (0 : ℝ)..1, f α =
      ∑ k ∈ Finset.range (N + 1), ∫ α in (x k)..(x (k + 1)), f α := by
    rw [← hx0, ← hxN1]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => hf_cont.intervalIntegrable _ _)).symm
  have hrange : ∑ k ∈ Finset.range (N + 1), ∫ α in (x k)..(x (k + 1)), f α =
      (∫ α in (x 0)..(x 1), f α) + (∫ α in (x N)..(x (N + 1)), f α) +
        ∑ i ∈ Finset.Ico 1 N, ∫ α in (x i)..(x (i + 1)), f α := by
    rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hN]; ring
  have hx1_eq : x 1 = fareyRightArc Q 1 0 := by
    simp only [x, Nat.one_ne_zero, ↓reduceDIte, hN]
    have hadj := isFareyChain_adj hchain 0 (by omega)
    have hq0 : L[0].q ≤ Q := fareySeq_denom_le Q hQ _ (List.getElem_mem _)
    have hq1 : L[1].q ≤ Q := fareySeq_denom_le Q hQ _ (List.getElem_mem _)
    rw [fareyMediantReal_sub_left hadj.1, adj_right_denom_eq hq0 hq1 hadj.1 hadj.2]
    simp only [hL0, fareyZero, fareyRightArc, Nat.cast_zero, Nat.cast_one, zero_div, zero_add]
  have hxN_eq : x N = 1 - fareyLeftArc Q 1 0 := by
    have hNne : N ≠ 0 := by omega
    simp only [x, hNne, ↓reduceDIte, le_rfl]
    have hadj := isFareyChain_adj hchain (N - 1) (by omega)
    have hsub : N - 1 + 1 = N := by omega
    simp only [hsub] at hadj
    have hqNm1 : L[N - 1].q ≤ Q := fareySeq_denom_le Q hQ _ (List.getElem_mem _)
    have hqN : L[N].q ≤ Q := fareySeq_denom_le Q hQ _ (List.getElem_mem _)
    rw [fareyMediantReal_sub_right hadj.1, adj_left_denom_eq hqNm1 hqN hadj.1 hadj.2]
    simp only [hLN, fareyOne, fareyLeftArc, Nat.cast_one, div_one,
      fareyLeftDenom_one_one Q hQ, fareyLeftDenom_one_zero Q hQ]
  have hcombine0 :
      (∫ α in (x 0)..(x 1), f α) + (∫ α in (x N)..(x (N + 1)), f α) =
        ∫ β in (-fareyLeftArc Q 1 0)..(fareyRightArc Q 1 0),
          f ((0 : ℝ) / (1 : ℝ) + β) := by
    rw [hx0, hx1_eq, hxN_eq, hxN1]
    have hper_shift : ∫ α in (1 - fareyLeftArc Q 1 0)..1, f α =
        ∫ β in (-fareyLeftArc Q 1 0)..0, f β := by
      have h1 : ∫ β in (-fareyLeftArc Q 1 0)..0, f (β + 1) =
          ∫ α in (-fareyLeftArc Q 1 0 + 1)..(0 + 1), f α :=
        intervalIntegral.integral_comp_add_right f 1
      rw [show (fun β => f (β + 1)) = f from funext hf_per,
        show -fareyLeftArc Q 1 0 + 1 = 1 - fareyLeftArc Q 1 0 by ring,
        show (0 : ℝ) + 1 = 1 by ring] at h1
      exact h1.symm
    rw [hper_shift, add_comm]
    simpa [zero_div, zero_add] using intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-fareyLeftArc Q 1 0) 0)
      (hf_cont.intervalIntegrable (μ := volume) 0 (fareyRightArc Q 1 0))
  let arcInt : ℕ → ℂ := fun i =>
    if hi : i < N then
      let p := L[i]'(by omega)
      ∫ β in (-fareyLeftArc Q p.q p.a)..(fareyRightArc Q p.q p.a),
        f ((p.a : ℝ) / (p.q : ℝ) + β)
    else 0
  have hinterior : ∀ i ∈ Finset.Ico 1 N,
      ∫ α in (x i)..(x (i + 1)), f α = arcInt i := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hiN : i < N := hi.2
    have hiL : i < L.length := by omega
    simp only [arcInt, hiN, ↓reduceDIte]
    have hxi : x i = ((L[i]'hiL).a : ℝ) / ((L[i]'hiL).q : ℝ) -
        fareyLeftArc Q (L[i]'hiL).q (L[i]'hiL).a := by
      have hine : i ≠ 0 := by omega
      have hile : i ≤ N := by omega
      simp only [x, hine, hile, ↓reduceDIte]
      have hadj := isFareyChain_adj hchain (i - 1) (by omega)
      have hsub : i - 1 + 1 = i := by omega
      simp only [hsub] at hadj
      have hq1 : (L[i - 1]'(by omega)).q ≤ Q := fareySeq_denom_le Q hQ _ (List.getElem_mem _)
      have hq2 : (L[i]'hiL).q ≤ Q := fareySeq_denom_le Q hQ _ (List.getElem_mem _)
      rw [fareyMediantReal_sub_right hadj.1, adj_left_denom_eq hq1 hq2 hadj.1 hadj.2, fareyLeftArc]
    have hxi1 : x (i + 1) = ((L[i]'hiL).a : ℝ) / ((L[i]'hiL).q : ℝ) +
        fareyRightArc Q (L[i]'hiL).q (L[i]'hiL).a := by
      have hi1ne : i + 1 ≠ 0 := by omega
      have hi1le : i + 1 ≤ N := by omega
      simp only [x, hi1ne, hi1le, ↓reduceDIte, Nat.add_sub_cancel]
      have hadj := isFareyChain_adj hchain i (by omega)
      have hq1 : (L[i]'hiL).q ≤ Q := fareySeq_denom_le Q hQ _ (List.getElem_mem _)
      have hq2 : (L[i + 1]'(by omega)).q ≤ Q := fareySeq_denom_le Q hQ _ (List.getElem_mem _)
      rw [fareyMediantReal_sub_left hadj.1, adj_right_denom_eq hq1 hq2 hadj.1 hadj.2, fareyRightArc]
    rw [hxi, hxi1]
    have hcomp := intervalIntegral.integral_comp_add_left f
      (((L[i]'hiL).a : ℝ) / ((L[i]'hiL).q : ℝ))
      (a := -fareyLeftArc Q (L[i]'hiL).q (L[i]'hiL).a)
      (b := fareyRightArc Q (L[i]'hiL).q (L[i]'hiL).a)
    rw [← sub_eq_add_neg] at hcomp
    exact hcomp.symm
  have hsum_L : ∫ α in (0 : ℝ)..1, f α = ∑ i : Fin N, arcInt i.val := by
    rw [hsplit, hrange, hcombine0, Finset.sum_congr rfl hinterior]
    have hN0 : 0 < N := by omega
    have h0eq : ∫ β in (-fareyLeftArc Q 1 0)..(fareyRightArc Q 1 0),
        f ((0 : ℝ) / (1 : ℝ) + β) = arcInt 0 := by
      simp only [arcInt, hN0, ↓reduceDIte, hL0, fareyZero, Nat.cast_zero, Nat.cast_one]
    rw [h0eq, Fin.sum_univ_eq_sum_range, Finset.sum_range_eq_add_Ico arcInt hN]
  rw [hsum_L]
  rw [← Finset.sum_sigma (Finset.Icc 1 Q)
    (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))
    (fun p : Σ _ : ℕ, ℕ => ∫ β in (-fareyLeftArc Q p.1 p.2)..(fareyRightArc Q p.1 p.2),
      f ((p.2 : ℝ) / (p.1 : ℝ) + β))]
  refine Finset.sum_bij (fun (i : Fin N) _ =>
      ⟨(L[i.val]'(by omega)).q, (L[i.val]'(by omega)).a⟩) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    have hiL : i.val < L.length := by omega
    have hqle : (L[i.val]'hiL).q ≤ Q := fareySeq_denom_le Q hQ _ (List.getElem_mem _)
    have hne1 : L[i.val]'hiL ≠ fareyOne := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff (fareySeq_nodup Q hQ)).mp (heq.trans hLN.symm)
      omega
    have halt : (L[i.val]'hiL).a < (L[i.val]'hiL).q := by
      rcases lt_or_eq_of_le (L[i.val]'hiL).haq with h | h
      · exact h
      · exfalso
        have hcop := (L[i.val]'hiL).hcop
        rw [h, Nat.coprime_self] at hcop
        have ha1 : (L[i.val]'hiL).a = 1 := by omega
        apply hne1
        cases hp : L[i.val]'hiL with
        | mk a q hq haq hcop' =>
          simp only [hp] at hcop ha1
          subst hcop; subst ha1; rfl
    exact ⟨⟨(L[i.val]'hiL).hq, hqle⟩, halt, (L[i.val]'hiL).hcop⟩
  · intro i _ j _ hij
    have hqeq : (L[i.val]'(by omega)).q = (L[j.val]'(by omega)).q := congrArg Sigma.fst hij
    have haeq : (L[i.val]'(by omega)).a = (L[j.val]'(by omega)).a := by
      simpa using congrArg Sigma.snd hij
    have hpeq : L[i.val]'(by omega) = L[j.val]'(by omega) := by
      cases hpi : L[i.val]'(by omega); cases hpj : L[j.val]'(by omega)
      simp only [hpi, hpj] at hqeq haeq
      subst hqeq; subst haeq; rfl
    exact Fin.ext ((List.Nodup.getElem_inj_iff (fareySeq_nodup Q hQ)).mp hpeq)
  · intro ⟨q, a⟩ hqa
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hqa
    obtain ⟨⟨hq1, hqQ⟩, haq, hcop⟩ := hqa
    let p : FareyPair := ⟨a, q, hq1, le_of_lt haq, hcop⟩
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp ((fareySeq_mem_iff Q hQ p).mpr hqQ)
    change k < L.length at hk
    have hpk' : L[k]'hk = p := hpk
    have hklt : k < N := by
      rcases lt_or_eq_of_le (by omega : k ≤ N) with h | rfl
      · exact h
      · exfalso
        have hp1 : p = fareyOne := hpk'.symm.trans hLN
        have ha1 : a = 1 := congrArg FareyPair.a hp1
        have hq1' : q = 1 := congrArg FareyPair.q hp1
        omega
    refine ⟨⟨k, hklt⟩, Finset.mem_univ _, ?_⟩
    exact Sigma.ext (congrArg FareyPair.q hpk') (heq_of_eq (congrArg FareyPair.a hpk'))
  · intro i _
    simp only [arcInt, i.isLt, ↓reduceDIte]

/-! ### 3. Outer Farey Sliver Fourier Expansion -/

/-- Discrete Fourier coefficient of the outer Farey sliver step function:
`fareySliverCoeff Q q u s = (1 / q) * ∑_{r ∈ (Q - q, s]} e(u r / q)`. -/
noncomputable def fareySliverCoeff (Q q u s : ℕ) : ℂ :=
  (1 / (q : ℂ)) * ∑ r ∈ Finset.Ioc (Q - q) s,
    Complex.exp (2 * Real.pi * Complex.I * ((u * r : ℕ) : ℂ) / (q : ℂ))

/-- Explicit upper bound cap for `‖fareySliverCoeff Q q u s‖`, summing to `≤ 2 + log q`. -/
noncomputable def fareySliverCap (q u : ℕ) : ℝ :=
  if u = 0 then 1 else 1 / (2 * ((min u (q - u) : ℕ) : ℝ))

private lemma sum_addChar_zmod_orthog {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (1 / (q : ℂ)) *
        ∑ u ∈ Finset.range q,
          Complex.exp (2 * Real.pi * Complex.I * ((u * m : ℕ) : ℂ) / (q : ℂ)) =
      if (m : ZMod q) = 0 then 1 else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ))
  have hterm : ∀ u : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((u * m : ℕ) : ℂ) / (q : ℂ)) = ζ ^ u := by
    intro u; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  split_ifs with h0
  · obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff m q).mp h0
    have hζ1 : ζ = 1 := by
      simp only [ζ, Nat.cast_mul]
      have : 2 * Real.pi * Complex.I * ((q : ℂ) * (k : ℂ)) / (q : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hq0]
      rw [this, Complex.exp_nat_mul_two_pi_mul_I]
    simp [hζ1, hq0]
  · have hndiv : ¬ q ∣ m := fun hd => h0 ((ZMod.natCast_eq_zero_iff m q).mpr hd)
    have hζne : ζ ≠ 1 := by
      intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨k, hk⟩ := hζ1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmk : (m : ℂ) / (q : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        have : 2 * Real.pi * Complex.I * ((m : ℂ) / (q : ℂ)) =
            2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ) := by ring
        rw [this, hk]; ring
      have hmq : (m : ℂ) = (k : ℂ) * (q : ℂ) := by rw [← hmk]; field_simp [hq0]
      have hmi : (m : ℤ) = k * (q : ℤ) := by exact_mod_cast hmq
      have hk0 : 0 ≤ k := by nlinarith
      exact hndiv ⟨k.toNat, by have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0; nlinarith⟩
    have hζq : ζ ^ q = 1 := by
      rw [← Complex.exp_natCast_mul]
      have : (q : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hq0]
      rw [this, Complex.exp_nat_mul_two_pi_mul_I]
    rw [geom_sum_eq hζne, hζq, sub_self, zero_div, mul_zero]

private lemma intervalIntegral_farey_telescope {g : ℝ → ℂ} (hg : Continuous g)
    {Q q r : ℕ} (hr2 : r ≤ Q) :
    ∫ β in (1 / ((q : ℝ) * ((q : ℝ) + (Q : ℝ))))..(1 / ((q : ℝ) * ((q : ℝ) + (r : ℝ)))), g β =
      ∑ s ∈ Finset.Ico r Q,
        ∫ β in (1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ) + 1)))..
          (1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ)))), g β := by
  let fpt : ℕ → ℝ := fun k => 1 / ((q : ℝ) * ((q : ℝ) + ((Q - k : ℕ) : ℝ)))
  have hsub : ∀ k ≤ Q - r,
      ∫ β in (1 / ((q : ℝ) * ((q : ℝ) + (Q : ℝ))))..(fpt k), g β =
        ∑ j ∈ Finset.range k, ∫ β in (fpt j)..(fpt (j + 1)), g β := by
    intro k hk
    induction k with
    | zero => simp [fpt]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have hmain := hsub (Q - r) le_rfl
  have hfend : fpt (Q - r) = 1 / ((q : ℝ) * ((q : ℝ) + (r : ℝ))) := by
    simp only [fpt, Nat.sub_sub_self hr2]
  rw [hfend] at hmain
  rw [hmain]
  refine Finset.sum_bij (fun j _ => Q - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro s hs; rw [Finset.mem_Ico] at hs
    exact ⟨Q - 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have h1 : Q - j = (Q - 1 - j) + 1 := by omega
    have h2 : Q - (j + 1) = Q - 1 - j := by omega
    simp only [fpt, h1, h2, Nat.cast_add, Nat.cast_one]
    ring_nf

/-- **Right outer Farey sliver Fourier expansion**: expands the integral over the $a$-dependent
right outer sliver $(1/(q(q+Q)), \theta''_{a,q})$ into additive characters $e(u \bar{a}/q)$
with coefficients `fareySliverCoeff Q q u s`. -/
theorem integral_fareyRightSliver_eq_sum {g : ℝ → ℂ} (hg : Continuous g)
    {Q q a : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (hcop : Nat.Coprime a q) :
    ∫ β in (1 / ((q : ℝ) * ((q : ℝ) + (Q : ℝ))))..(fareyRightArc Q q a), g β =
      ∑ u ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I *
          ((u * ZMod.val (a : ZMod q)⁻¹ : ℕ) : ℂ) / (q : ℂ)) *
          ∑ s ∈ Finset.Ioc (Q - q) (Q - 1),
            fareySliverCoeff Q q u s *
              ∫ β in (1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ) + 1)))..
                (1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ)))), g β := by
  have : NeZero q := ⟨by omega⟩
  set J : ℕ → ℂ := fun s =>
    ∫ β in (1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ) + 1)))..
      (1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ)))), g β
  set ainv : ℕ := ZMod.val (a : ZMod q)⁻¹
  have hrhs :
      ∑ u ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * ((u * ainv : ℕ) : ℂ) / (q : ℂ)) *
          ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), fareySliverCoeff Q q u s * J s =
      ∑ r ∈ Finset.Ioc (Q - q) Q,
        ((1 / (q : ℂ)) * ∑ u ∈ Finset.range q,
          Complex.exp (2 * Real.pi * Complex.I * ((u * (ainv + r) : ℕ) : ℂ) / (q : ℂ))) *
          ∑ s ∈ Finset.Ico r Q, J s := by
    have h1 : ∀ u ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * ((u * ainv : ℕ) : ℂ) / (q : ℂ)) *
          ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), fareySliverCoeff Q q u s * J s =
        ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), ∑ r ∈ Finset.Ioc (Q - q) s,
          (1 / (q : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((u * (ainv + r) : ℕ) : ℂ) / (q : ℂ)) *
            J s := by
      intro u _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [fareySliverCoeff]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * ((u * ainv : ℕ) : ℂ) / (q : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((u * r : ℕ) : ℂ) / (q : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((u * (ainv + r) : ℕ) : ℂ) / (q : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; simp only [Nat.cast_mul, Nat.cast_add]; ring
      rw [← hexp]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    let F : ℕ → ℕ → ℂ := fun r s => ∑ u ∈ Finset.range q,
      (1 / (q : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((u * (ainv + r) : ℕ) : ℂ) / (q : ℂ)) * J s
    have hcomm1 : ∀ s ∈ Finset.Ioc (Q - q) (Q - 1),
        ∑ u ∈ Finset.range q, ∑ r ∈ Finset.Ioc (Q - q) s,
          (1 / (q : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((u * (ainv + r) : ℕ) : ℂ) / (q : ℂ)) * J s =
        ∑ r ∈ Finset.Ioc (Q - q) s, F r s := fun s _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hcomm1]
    have hL : ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), ∑ r ∈ Finset.Ioc (Q - q) s, F r s =
        ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), ∑ r ∈ Finset.Ioc (Q - q) Q,
          if r ≤ s then F r s else 0 := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rw [Finset.mem_Ioc] at hs
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_Ioc, Finset.mem_filter]; omega
    have hR : ∑ r ∈ Finset.Ioc (Q - q) Q, ∑ s ∈ Finset.Ico r Q, F r s =
        ∑ r ∈ Finset.Ioc (Q - q) Q, ∑ s ∈ Finset.Ioc (Q - q) (Q - 1),
          if r ≤ s then F r s else 0 := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [Finset.mem_Ioc] at hr
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext s; simp only [Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_filter]; omega
    rw [hL, Finset.sum_comm, ← hR]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp_rw [F, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hrhs]
  have horth : ∀ r ∈ Finset.Ioc (Q - q) Q,
      ((1 / (q : ℂ)) * ∑ u ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * ((u * (ainv + r) : ℕ) : ℂ) / (q : ℂ))) =
      if r = fareyRightDenom Q q a then 1 else 0 := by
    intro r hr
    rw [sum_addChar_zmod_orthog hq (ainv + r)]
    have hiff : ((ainv + r : ℕ) : ZMod q) = 0 ↔ r = fareyRightDenom Q q a := by
      rw [Finset.mem_Ioc] at hr
      have hb := fareyRightDenom_bounds hq hqQ a
      have ha_inv : (ainv : ZMod q) = (a : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
      have hr_mod : (fareyRightDenom Q q a : ZMod q) = -(a : ZMod q)⁻¹ := by
        have h1 := fareyRightDenom_zmod (Q := Q) hq hcop
        have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
        have h2 : (a : ZMod q) * (-(a : ZMod q)⁻¹) = -1 := by
          rw [mul_neg]; exact congrArg Neg.neg (ZMod.mul_inv_of_unit _ hunit)
        exact hunit.mul_left_cancel (h1.trans h2.symm)
      constructor
      · intro h0
        have hrz : (r : ZMod q) = -(a : ZMod q)⁻¹ := by
          push_cast at h0; rw [ha_inv] at h0
          exact eq_neg_of_add_eq_zero_right h0
        exact eq_of_mem_Ioc_of_zmod_eq hr.1 hr.2 hb.1 hb.2 (hrz.trans hr_mod.symm)
      · intro heq; subst heq; push_cast; rw [ha_inv, hr_mod, add_neg_cancel]
    simp only [hiff]
  have hsum_collapse :
      ∑ r ∈ Finset.Ioc (Q - q) Q,
        ((1 / (q : ℂ)) * ∑ u ∈ Finset.range q,
          Complex.exp (2 * Real.pi * Complex.I * ((u * (ainv + r) : ℕ) : ℂ) / (q : ℂ))) *
          ∑ s ∈ Finset.Ico r Q, J s =
      ∑ s ∈ Finset.Ico (fareyRightDenom Q q a) Q, J s := by
    have hcongr : ∀ r ∈ Finset.Ioc (Q - q) Q,
        ((1 / (q : ℂ)) * ∑ u ∈ Finset.range q,
          Complex.exp (2 * Real.pi * Complex.I * ((u * (ainv + r) : ℕ) : ℂ) / (q : ℂ))) *
          ∑ s ∈ Finset.Ico r Q, J s =
        if r = fareyRightDenom Q q a then ∑ s ∈ Finset.Ico r Q, J s else 0 := by
      intro r hr; rw [horth r hr]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    have hb := fareyRightDenom_bounds hq hqQ a
    simp [Finset.mem_Ioc.mpr hb]
  rw [hsum_collapse, fareyRightArc]
  exact intervalIntegral_farey_telescope hg (fareyRightDenom_bounds hq hqQ a).2

private lemma cexp_zmod_eq {q : ℕ} (hq : 1 ≤ q) {m n : ℕ}
    (h : (m : ZMod q) = (n : ZMod q)) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hred : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((k % q : ℕ) : ℂ) / (q : ℂ)) := by
    intro k
    have hk : (k : ℂ) = ((k % q : ℕ) : ℂ) + (q : ℂ) * ((k / q : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mod_add_div k q).symm
    rw [hk]
    have hsplit : 2 * Real.pi * Complex.I * (((k % q : ℕ) : ℂ) + (q : ℂ) * ((k / q : ℕ) : ℂ)) /
        (q : ℂ) = 2 * Real.pi * Complex.I * ((k % q : ℕ) : ℂ) / (q : ℂ) +
          ((k / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hq0]
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hred m, hred n, (ZMod.natCast_eq_natCast_iff m n q).mp h]

private lemma conj_cexp_nat_div {q : ℕ} (hq : 1 ≤ q) (u r : ℕ) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((u * r : ℕ) : ℂ) / (q : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((((q - u % q) % q) * r : ℕ) : ℂ) / (q : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_conj]
  have harg : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((u * r : ℕ) : ℂ) / (q : ℂ)) =
      -(2 * Real.pi * Complex.I * ((u * r : ℕ) : ℂ) / (q : ℂ)) := by
    simp [Complex.conj_I, map_ofNat]; ring
  rw [harg]
  have hmod_lt : u % q < q := Nat.mod_lt u (by omega)
  have h1 : Complex.exp (-(2 * Real.pi * Complex.I * ((u * r : ℕ) : ℂ) / (q : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((q - u % q) * r : ℕ) : ℂ) / (q : ℂ)) := by
    have hquot : (u : ℂ) = ((u % q : ℕ) : ℂ) + (q : ℂ) * ((u / q : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mod_add_div u q).symm
    have hsub : ((q - u % q : ℕ) : ℂ) = (q : ℂ) - ((u % q : ℕ) : ℂ) := by
      exact_mod_cast Nat.cast_sub (le_of_lt hmod_lt)
    have hdiff : 2 * Real.pi * Complex.I * (((q - u % q) * r : ℕ) : ℂ) / (q : ℂ) =
        -(2 * Real.pi * Complex.I * ((u * r : ℕ) : ℂ) / (q : ℂ)) +
          (((1 + u / q) * r : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [hsub, hquot]
      field_simp [hq0]; ring
    rw [hdiff, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [h1]
  refine cexp_zmod_eq hq ?_
  push_cast
  rw [ZMod.natCast_mod]

/-- **Left outer Farey sliver Fourier expansion**: expands the integral over the $a$-dependent
left outer sliver $(-\theta'_{a,q}, -1/(q(q+Q)))$ into additive characters $e(u \bar{a}/q)$
with coefficients `starRingEnd ℂ (fareySliverCoeff Q q u s)`. -/
theorem integral_fareyLeftSliver_eq_sum {g : ℝ → ℂ} (hg : Continuous g)
    {Q q a : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (hcop : Nat.Coprime a q) :
    ∫ β in (-fareyLeftArc Q q a)..(-(1 / ((q : ℝ) * ((q : ℝ) + (Q : ℝ))))), g β =
      ∑ u ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I *
          ((u * ZMod.val (a : ZMod q)⁻¹ : ℕ) : ℂ) / (q : ℂ)) *
          ∑ s ∈ Finset.Ioc (Q - q) (Q - 1),
            starRingEnd ℂ (fareySliverCoeff Q q u s) *
              ∫ β in (-(1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ)))))..
                (-(1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ) + 1)))), g β := by
  have : NeZero q := ⟨by omega⟩
  set a' : ℕ := (q - a % q) % q
  have ha'_zmod : (a' : ZMod q) = -(a : ZMod q) := by
    have hlt : a % q < q := Nat.mod_lt a (by omega)
    simp only [a', ZMod.natCast_mod, Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub]
  have ha'_cop : Nat.Coprime a' q := by
    rw [← ZMod.isUnit_iff_coprime, ha'_zmod]
    exact ((ZMod.isUnit_iff_coprime a q).mpr hcop).neg
  have ha'_inv : (a' : ZMod q)⁻¹ = -(a : ZMod q)⁻¹ := by
    have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
    have hunit' : IsUnit (a' : ZMod q) := (ZMod.isUnit_iff_coprime a' q).mpr ha'_cop
    have h1 : (a' : ZMod q) * (a' : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hunit'
    have h2 : (a' : ZMod q) * (-(a : ZMod q)⁻¹) = 1 := by
      rw [ha'_zmod, neg_mul_neg]; exact ZMod.mul_inv_of_unit _ hunit
    exact hunit'.mul_left_cancel (h1.trans h2.symm)
  have harc_eq : fareyRightArc Q q a' = fareyLeftArc Q q a := by
    simp only [fareyRightArc, fareyLeftArc, fareyRightDenom, fareyLeftDenom, ha'_inv, neg_neg]
  have hmain := integral_fareyRightSliver_eq_sum (g := fun β => g (-β))
    (hg.comp continuous_neg) hq hqQ ha'_cop
  rw [harc_eq] at hmain
  have hneg_int : ∀ c d : ℝ, ∫ β in c..d, g (-β) = ∫ β in (-d)..(-c), g β :=
    fun c d => intervalIntegral.integral_comp_neg g
  simp_rw [hneg_int] at hmain
  rw [hmain]
  refine Finset.sum_bij (fun u _ => (q - u) % q) ?_ ?_ ?_ ?_
  · intro u hu; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro u₁ hu₁ u₂ hu₂ h
    rw [Finset.mem_range] at hu₁ hu₂
    have h1 : ((q - u₁ : ℕ) : ZMod q) = ((q - u₂ : ℕ) : ZMod q) := by
      rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (q - u₂), h]
    rw [Nat.cast_sub (le_of_lt hu₁), Nat.cast_sub (le_of_lt hu₂), ZMod.natCast_self, zero_sub,
      zero_sub, neg_inj] at h1
    have hme : u₁ % q = u₂ % q := (ZMod.natCast_eq_natCast_iff u₁ u₂ q).mp h1
    rw [Nat.mod_eq_of_lt hu₁, Nat.mod_eq_of_lt hu₂] at hme
    exact hme
  · intro v hv
    rw [Finset.mem_range] at hv
    refine ⟨(q - v) % q, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    by_cases hv0 : v = 0
    · subst hv0; simp
    · rw [Nat.mod_eq_of_lt (by omega : q - v < q), show q - (q - v) = v by omega,
        Nat.mod_eq_of_lt hv]
  · intro u hu
    rw [Finset.mem_range] at hu
    congr 1
    · refine cexp_zmod_eq hq ?_
      have hv1 : (ZMod.val (a' : ZMod q)⁻¹ : ZMod q) = -(a : ZMod q)⁻¹ := by
        rw [ZMod.natCast_zmod_val, ha'_inv]
      have hv2 : (ZMod.val (a : ZMod q)⁻¹ : ZMod q) = (a : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
      push_cast
      rw [hv1, hv2, ZMod.natCast_mod, Nat.cast_sub (le_of_lt hu), ZMod.natCast_self, zero_sub]
      ring
    · refine Finset.sum_congr rfl (fun s _ => ?_)
      congr 1
      simp only [fareySliverCoeff, map_mul, map_div₀, map_one, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hconj := conj_cexp_nat_div hq ((q - u) % q) r
      have hinv_u : (q - ((q - u) % q) % q) % q = u := by
        by_cases hu0 : u = 0
        · subst hu0; simp
        · rw [Nat.mod_eq_of_lt (by omega : q - u < q), Nat.mod_eq_of_lt (by omega : q - u < q),
            show q - (q - u) = u by omega, Nat.mod_eq_of_lt hu]
      rw [hinv_u] at hconj
      exact hconj.symm

/-- Uniform bound `‖fareySliverCoeff Q q u s‖ ≤ fareySliverCap q u` for all `u < q` and
`s ≤ Q`. -/
theorem norm_fareySliverCoeff_le {Q q u s : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hu : u < q) (hs : s ≤ Q) :
    ‖fareySliverCoeff Q q u s‖ ≤ fareySliverCap q u := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  by_cases hu0 : u = 0
  · subst hu0
    simp only [fareySliverCoeff, fareySliverCap, ↓reduceIte, zero_mul, Nat.cast_zero,
      mul_zero, zero_div, Complex.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hcard : (Finset.Ioc (Q - q) s).card ≤ q := by rw [Nat.card_Ioc]; omega
    rw [one_div, inv_mul_le_iff₀ hqpos, mul_one]
    exact_mod_cast hcard
  · simp only [fareySliverCoeff, fareySliverCap, hu0, ↓reduceIte, norm_mul, norm_div, norm_one,
      Complex.norm_natCast]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) / (q : ℂ))
    have hζnorm : ‖ζ‖ = 1 := by
      simp only [ζ]
      have : 2 * Real.pi * Complex.I * (u : ℂ) / (q : ℂ) =
          (((2 * Real.pi * (u : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnorm_sub : ‖ζ - 1‖ = 2 * Real.sin (Real.pi * (u : ℝ) / (q : ℝ)) := by
      let θ : ℝ := Real.pi * (u : ℝ) / (q : ℝ)
      have hθ1 : 0 ≤ θ := by positivity
      have hθ2 : θ ≤ Real.pi := by
        have hlt : (u : ℝ) ≤ q := by exact_mod_cast le_of_lt hu
        exact (div_le_iff₀ hqpos).mpr (by nlinarith [Real.pi_pos])
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ1 hθ2
      have hfactor : ζ - 1 = Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        have h1 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I =
            2 * Real.pi * Complex.I * (u : ℂ) / (q : ℂ) := by simp only [θ]; push_cast; ring
        have h2 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
        rw [h1, h2, Complex.exp_zero]
      have hdiff : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
          (2 * Real.sin θ : ℝ) * Complex.I := by
        rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hfactor, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hsin_lb : 2 * ((min u (q - u) : ℕ) : ℝ) / (q : ℝ) ≤
        Real.sin (Real.pi * (u : ℝ) / (q : ℝ)) := by
      by_cases hle : 2 * u ≤ q
      · have hmin : min u (q - u) = u := min_eq_left (by omega)
        rw [hmin]
        have harg : Real.pi * (u : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
          have : 2 * (u : ℝ) ≤ q := by exact_mod_cast hle
          rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [Real.pi_pos]
        have hmul := Real.mul_le_sin (by positivity) harg
        calc 2 * (u : ℝ) / (q : ℝ) = (2 / Real.pi) * (Real.pi * (u : ℝ) / (q : ℝ)) := by
              field_simp [Real.pi_ne_zero]
          _ ≤ Real.sin (Real.pi * (u : ℝ) / (q : ℝ)) := hmul
      · have hmin : min u (q - u) = q - u := min_eq_right (by omega)
        rw [hmin]
        have hsub : Real.sin (Real.pi * (u : ℝ) / (q : ℝ)) =
            Real.sin (Real.pi * ((q - u : ℕ) : ℝ) / (q : ℝ)) := by
          rw [← Real.sin_pi_sub]
          congr 1; rw [Nat.cast_sub (le_of_lt hu)]; field_simp [hqpos.ne']
        rw [hsub]
        have harg : Real.pi * ((q - u : ℕ) : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
          have : 2 * ((q - u : ℕ) : ℝ) ≤ q := by exact_mod_cast (by omega : 2 * (q - u) ≤ q)
          rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [Real.pi_pos]
        have hmul := Real.mul_le_sin (by positivity) harg
        calc 2 * ((q - u : ℕ) : ℝ) / (q : ℝ) =
              (2 / Real.pi) * (Real.pi * ((q - u : ℕ) : ℝ) / (q : ℝ)) := by
              field_simp [Real.pi_ne_zero]
          _ ≤ Real.sin (Real.pi * ((q - u : ℕ) : ℝ) / (q : ℝ)) := hmul
    have hmin_pos : (0 : ℝ) < ((min u (q - u) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hnorm_lb : 4 * ((min u (q - u) : ℕ) : ℝ) / (q : ℝ) ≤ ‖ζ - 1‖ := by
      rw [hnorm_sub]
      calc 4 * ((min u (q - u) : ℕ) : ℝ) / (q : ℝ)
          = 2 * (2 * ((min u (q - u) : ℕ) : ℝ) / (q : ℝ)) := by ring
        _ ≤ 2 * Real.sin (Real.pi * (u : ℝ) / (q : ℝ)) := by linarith
    have hζne : ζ ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hnorm_lb
      have : 0 < 4 * ((min u (q - u) : ℕ) : ℝ) / (q : ℝ) := by positivity
      linarith
    have hsum_norm : ‖∑ r ∈ Finset.Ioc (Q - q) s,
        Complex.exp (2 * Real.pi * Complex.I * ((u * r : ℕ) : ℂ) / (q : ℂ))‖ ≤
        2 / ‖ζ - 1‖ := by
      rcases le_or_gt s (Q - q) with hle | hlt
      · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
        exact div_nonneg (by norm_num) (norm_nonneg _)
      · have hterm : ∀ r : ℕ,
            Complex.exp (2 * Real.pi * Complex.I * ((u * r : ℕ) : ℂ) / (q : ℂ)) = ζ ^ r := by
          intro r; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
        simp_rw [hterm]
        have hbij : ∑ r ∈ Finset.Ioc (Q - q) s, ζ ^ r =
            ζ ^ (Q - q + 1) * ∑ k ∈ Finset.range (s - (Q - q)), ζ ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun r _ => r - (Q - q + 1)) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_Ioc] at hr; rw [Finset.mem_range]; omega
          · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ioc] at hr₁ hr₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨Q - q + 1 + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; rw [Finset.mem_Ioc] at hr
            rw [← pow_add, show Q - q + 1 + (r - (Q - q + 1)) = r by omega]
        rw [hbij, geom_sum_eq hζne, norm_mul, norm_pow, hζnorm, one_pow, one_mul, norm_div]
        gcongr
        calc ‖ζ ^ (s - (Q - q)) - 1‖ ≤ ‖ζ ^ (s - (Q - q))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_pow, hζnorm, one_pow, norm_one]; norm_num
    have hnorm_pos : 0 < ‖ζ - 1‖ := lt_of_lt_of_le (by positivity) hnorm_lb
    calc 1 / (q : ℝ) * ‖∑ r ∈ Finset.Ioc (Q - q) s,
            Complex.exp (2 * Real.pi * Complex.I * ((u * r : ℕ) : ℂ) / (q : ℂ))‖
        ≤ 1 / (q : ℝ) * (2 / ‖ζ - 1‖) := by gcongr
      _ ≤ 1 / (q : ℝ) * (2 / (4 * ((min u (q - u) : ℕ) : ℝ) / (q : ℝ))) := by gcongr
      _ = 1 / (2 * ((min u (q - u) : ℕ) : ℝ)) := by field_simp [hqpos.ne', hmin_pos.ne']; ring

private lemma sum_inv_Icc_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have h1 : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
      have hih := ih (by omega)
      have hlog : 1 / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        rw [← Real.log_div hk2.ne' hk1.ne']
        have hstep : 1 - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = 1 / ((k + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [← hstep]
        have hle := Real.one_sub_inv_le_log_of_pos (div_pos hk2 hk1)
        rwa [inv_div] at hle
      linarith

/-- Total $L^1$ bound `∑_{u < q} fareySliverCap q u ≤ 2 + log q`. -/
theorem sum_fareySliverCap_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ u ∈ Finset.range q, fareySliverCap q u ≤ 2 + Real.log (q : ℝ) := by
  rw [Finset.sum_range_eq_add_Ico _ hq]
  have h0 : fareySliverCap q 0 = 1 := by simp [fareySliverCap]
  rw [h0]
  have htail : ∑ u ∈ Finset.Ico 1 q, fareySliverCap q u ≤
      ∑ k ∈ Finset.Icc 1 q, (1 / (k : ℝ)) := by
    have hsplit : ∑ u ∈ Finset.Ico 1 q, fareySliverCap q u ≤
        ∑ u ∈ Finset.Ico 1 q, ((1 / (2 * (u : ℝ))) + (1 / (2 * ((q - u : ℕ) : ℝ)))) := by
      refine Finset.sum_le_sum (fun u hu => ?_)
      rw [Finset.mem_Ico] at hu
      have hu0 : u ≠ 0 := by omega
      simp only [fareySliverCap, hu0, ↓reduceIte]
      have hpos1 : (0 : ℝ) < 2 * (u : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < 2 * ((q - u : ℕ) : ℝ) := by
        have : 0 < q - u := by omega
        positivity
      rcases le_total u (q - u) with hle | hle
      · rw [min_eq_left hle]; linarith [one_div_pos.mpr hpos2]
      · rw [min_eq_right hle]; linarith [one_div_pos.mpr hpos1]
    have hsymm : ∑ u ∈ Finset.Ico 1 q, (1 / (2 * ((q - u : ℕ) : ℝ))) =
        ∑ u ∈ Finset.Ico 1 q, (1 / (2 * (u : ℝ))) := by
      refine Finset.sum_bij (fun u _ => q - u) ?_ ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
      · intro u₁ hu₁ u₂ hu₂ h; rw [Finset.mem_Ico] at hu₁ hu₂; omega
      · intro v hv; rw [Finset.mem_Ico] at hv
        exact ⟨q - v, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u _; rfl
    calc ∑ u ∈ Finset.Ico 1 q, fareySliverCap q u
        ≤ ∑ u ∈ Finset.Ico 1 q, ((1 / (2 * (u : ℝ))) + (1 / (2 * ((q - u : ℕ) : ℝ)))) := hsplit
      _ = ∑ u ∈ Finset.Ico 1 q, (1 / (2 * (u : ℝ))) +
            ∑ u ∈ Finset.Ico 1 q, (1 / (2 * ((q - u : ℕ) : ℝ))) := Finset.sum_add_distrib
      _ = ∑ u ∈ Finset.Ico 1 q, (1 / (u : ℝ)) := by
            rw [hsymm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => ?_); ring
      _ ≤ ∑ k ∈ Finset.Icc 1 q, (1 / (k : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_Icc]; omega
  linarith [sum_inv_Icc_le_one_add_log q hq]

/-! ### 4. Shifted Jacobi Theta Poisson Summation -/

/-- **Shifted complex Gaussian Poisson summation**: for `w : ℂ` with `0 < w.re`, positive integer
`q ≥ 1`, and shift `r : ℤ`,
$$\sum_{k \in \mathbb{Z}} \exp(-\pi w (q k + r)^2) =
  \frac{1}{q w^{1/2}} \sum_{h \in \mathbb{Z}} \exp\!\left(\frac{2\pi i h r}{q} -
  \frac{\pi h^2}{q^2 w}\right).$$
Deduced directly from Mathlib's `jacobiTheta₂_functional_equation`. -/
theorem shiftedTheta_poisson {w : ℂ} (hw : 0 < w.re) {q : ℕ} (hq : 1 ≤ q) (r : ℤ) :
    (∑' k : ℤ, Complex.exp (-Real.pi * w * ((q : ℂ) * (k : ℂ) + (r : ℂ)) ^ 2)) =
      1 / ((q : ℂ) * w ^ (1 / 2 : ℂ)) *
        ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
          Real.pi * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  let τ : ℂ := Complex.I * (q : ℂ) ^ 2 * w
  let z : ℂ := Complex.I * (q : ℂ) * (r : ℂ) * w
  have hτ_ne : τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hq0)) hw0
  have hlhs :
      (∑' k : ℤ, Complex.exp (-Real.pi * w * ((q : ℂ) * (k : ℂ) + (r : ℂ)) ^ 2)) =
        Complex.exp (-Real.pi * w * (r : ℂ) ^ 2) * jacobiTheta₂ z τ := by
    rw [jacobiTheta₂, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    simp only [jacobiTheta₂_term, z, τ]
    rw [← Complex.exp_add]
    congr 1
    linear_combination -(2 * Real.pi * (k : ℂ) * (q : ℂ) * (r : ℂ) * w +
      Real.pi * (k : ℂ) ^ 2 * (q : ℂ) ^ 2 * w) * Complex.I_sq
  rw [hlhs, jacobiTheta₂_functional_equation z τ]
  have hnegIτ : -Complex.I * τ = (((q : ℝ) ^ 2 : ℝ) : ℂ) * w := by
    simp only [τ, Complex.ofReal_pow, Complex.ofReal_natCast]
    linear_combination -((q : ℂ) ^ 2 * w) * Complex.I_sq
  have hsqrt : (-Complex.I * τ) ^ (1 / 2 : ℂ) = (q : ℂ) * w ^ (1 / 2 : ℂ) := by
    rw [hnegIτ, Complex.mul_cpow]
    · congr 1
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hhalf, ← Complex.ofReal_cpow (sq_nonneg (q : ℝ))]
      norm_cast
      rw [← Real.sqrt_eq_rpow, Nat.cast_pow, Real.sqrt_sq hq_pos.le]
    · rw [Complex.arg_ofReal_of_nonneg (sq_nonneg (q : ℝ)), zero_add]
      exact ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩
  have hcancel : Complex.exp (-Real.pi * w * (r : ℂ) ^ 2) *
      Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add]
    suffices h0 : -Real.pi * w * (r : ℂ) ^ 2 + -Real.pi * Complex.I * z ^ 2 / τ = 0 by
      rw [h0, Complex.exp_zero]
    have hzτ : -Real.pi * Complex.I * z ^ 2 = Real.pi * w * (r : ℂ) ^ 2 * τ := by
      simp only [z, τ]
      linear_combination -(Real.pi * (q : ℂ) ^ 2 * (r : ℂ) ^ 2 * w ^ 2 * Complex.I) * Complex.I_sq
    rw [hzτ, mul_div_cancel_right₀ _ hτ_ne]
    ring
  have hzdiv : z / τ = (r : ℂ) / (q : ℂ) := by
    simp only [z, τ]; field_simp [Complex.I_ne_zero, hq0, hw0]
  have hinvτ : -1 / τ = Complex.I / ((q : ℂ) ^ 2 * w) := by
    simp only [τ]
    field_simp [Complex.I_ne_zero, hq0, hw0]
    linear_combination -Complex.I_sq
  have hrhs_theta : jacobiTheta₂ (z / τ) (-1 / τ) =
      ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
        Real.pi * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)) := by
    rw [jacobiTheta₂]
    refine tsum_congr (fun h => ?_)
    simp only [jacobiTheta₂_term, hzdiv, hinvτ]
    congr 1
    have hterm2 : (Real.pi : ℂ) * Complex.I * (h : ℂ) ^ 2 * (Complex.I / ((q : ℂ) ^ 2 * w)) =
        -((Real.pi : ℂ) * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)) := by
      rw [mul_div_assoc', show (Real.pi : ℂ) * Complex.I * (h : ℂ) ^ 2 * Complex.I =
        (Real.pi : ℂ) * (h : ℂ) ^ 2 * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
      ring
    rw [hterm2]
    ring
  rw [hsqrt, hrhs_theta]
  calc Complex.exp (-Real.pi * w * (r : ℂ) ^ 2) *
        (1 / ((q : ℂ) * w ^ (1 / 2 : ℂ)) * Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) *
          ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
            Real.pi * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)))
      = 1 / ((q : ℂ) * w ^ (1 / 2 : ℂ)) *
        (Complex.exp (-Real.pi * w * (r : ℂ) ^ 2) *
          Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ)) *
        ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
          Real.pi * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)) := by ring
    _ = 1 / ((q : ℂ) * w ^ (1 / 2 : ℂ)) *
        ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
          Real.pi * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)) := by rw [hcancel, mul_one]

/-! ### 5. Lorentzian Fourier Integral -/

/-- **Lorentzian Fourier integral**: for `0 < Y` and `m : ℝ`,
$$\int_{-\infty}^{\infty} \frac{\exp(-2\pi i m \beta)}{Y^{-4} + 4\beta^2}\,d\beta =
  \frac{\pi}{2} Y^2 \exp\!\left(-\frac{\pi |m|}{Y^2}\right).$$
Deduced directly from TauCeti's Cauchy characteristic function formula. -/
theorem integral_lorentzian_cexp {Y : ℝ} (hY : 0 < Y) (m : ℝ) :
    (∫ β : ℝ,
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) /
        (((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ))) =
      ((Real.pi / 2 * Y ^ 2 * Real.exp (-Real.pi * |m| / Y ^ 2) : ℝ) : ℂ) := by
  let γ : NNReal := ⟨1 / (2 * Y ^ 2), by positivity⟩
  have hγ_val : (γ : ℝ) = 1 / (2 * Y ^ 2) := rfl
  have hγ : γ ≠ 0 := by
    intro h
    have h0 : (γ : ℝ) = 0 := congrArg NNReal.toReal h
    rw [hγ_val] at h0
    exact (by positivity : (0 : ℝ) < 1 / (2 * Y ^ 2)).ne' h0
  have hfn : (fun β : ℝ =>
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) /
        (((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ))) =
      fun β : ℝ =>
        ((Real.pi / 2 * Y ^ 2 : ℝ) : ℂ) *
          (Complex.exp (((-2 * Real.pi * m : ℝ) : ℂ) * (β : ℂ) * Complex.I) *
            (ProbabilityTheory.cauchyPDFReal 0 γ β : ℂ)) := by
    ext β
    have hreal : 1 / (Y ^ (-4 : ℤ) + 4 * β ^ 2) =
        (Real.pi / 2 * Y ^ 2) * ProbabilityTheory.cauchyPDFReal 0 γ β := by
      simp only [ProbabilityTheory.cauchyPDFReal, sub_zero]
      rw [hγ_val, zpow_neg, zpow_ofNat, one_div]
      have hYne : Y ≠ 0 := hY.ne'
      have hden : (Y ^ 4)⁻¹ + 4 * β ^ 2 ≠ 0 := by positivity
      have hden2 : β ^ 2 + (1 / (2 * Y ^ 2)) ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hYne, hden, hden2]
      ring
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) =
        Complex.exp (((-2 * Real.pi * m : ℝ) : ℂ) * (β : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexp, div_eq_mul_inv, show (((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ))⁻¹ =
        ((1 / (Y ^ (-4 : ℤ) + 4 * β ^ 2) : ℝ) : ℂ) by rw [one_div, Complex.ofReal_inv],
      hreal]
    push_cast; ring
  rw [hfn, MeasureTheory.integral_const_mul,
    TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ (-2 * Real.pi * m)]
  have harg : -((γ : ℝ) * |-2 * Real.pi * m|) = -Real.pi * |m| / Y ^ 2 := by
    rw [hγ_val, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos]
    have hYne : Y ≠ 0 := hY.ne'
    field_simp [hYne]
  rw [harg, ← Complex.ofReal_mul]

end PaperLib.NumberTheory.RomanoffSumset
