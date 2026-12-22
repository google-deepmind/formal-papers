module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.NumberTheory.Padics.PadicVal.Rat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Congruence of Rationals and $p$-adic Pochhammer Arithmetic

Foundational rational congruence and Pochhammer-symbol infrastructure for Ramanujan-type
supercongruences:

1. **$M$-integral rationals and modular congruence (`Rat.IsModIntegral`, `Rat.QModEq`)**:
   characterizes rationals $x \in \mathbb{Q}$ whose reduced denominator is coprime to $M$ and
   congruences $x \equiv y \pmod{M}$ via $M$-integrality of $x - y$ with $M \mid \mathrm{num}(x-y)$,
   establishing ring-congruence closure, finite-sum/product congruence, exact projection to
   `ZMod M` (`Rat.zmodOf`), and the prime-power $p$-adic valuation characterization
   `Rat.qModEq_prime_pow_iff_padicValRat`.
2. **Rational rising and integer-order Pochhammer symbols (`NumberTheory.ratPochhammer`,
   `NumberTheory.ratIntPochhammer`)**:
   built on Mathlib's `ascPochhammer ℚ`, establishing $(1)_n = n!$, the central-binomial formula
   $(\frac{1}{2})_n = \frac{(2n)!}{4^n n!} = \frac{\binom{2n}{n} n!}{4^n}$, the quarter-shift
   duplication identity $(\frac{1}{4})_n (\frac{3}{4})_n = (\frac{1}{2})_{2n} / 2^{2n}$, the
   Gamma-ratio formula and counterexample for `(a)_n`, and the $p$-adic order of
   $(\frac{1}{2})_n / n!$ across $0 \le n < p$.

## Main declarations

* `Rat.IsModIntegral`, `Rat.QModEq`, `Rat.zmodOf`, `Rat.qModEq_iff_zmodOf_eq`,
  `Rat.qModEq_prime_pow_iff_padicValRat`
* `NumberTheory.ratPochhammer`, `NumberTheory.ratIntPochhammer`,
  `NumberTheory.ratPochhammer_half_eq_factorial_div`,
  `NumberTheory.ratPochhammer_quarter_mul_three_quarter`
* `NumberTheory.not_ascPochhammer_eval_eq_gamma_div_gamma_nat`,
  `NumberTheory.ascPochhammer_eval_eq_gamma_div_gamma`
* `NumberTheory.padicValRat_ratPochhammer_half_div_factorial_eq_zero`,
  `NumberTheory.padicValRat_ratPochhammer_half_div_factorial_eq_one`,
  `NumberTheory.modEq_pow_three_ratPochhammer_half_div_factorial`
-/

public section

namespace Rat

/-! ### $M$-Integral Rationals and Modular Congruence on $\mathbb{Q}$ -/

/-- A rational number $x \in \mathbb{Q}$ is $M$-integral (`IsModIntegral M x`) if its reduced
denominator `x.den` is coprime to $M$. -/
@[expose]
def IsModIntegral (M : ℕ) (x : ℚ) : Prop :=
  x.den.Coprime M

/-- Decidability of `Rat.IsModIntegral M x`. -/
instance instDecidableIsModIntegral (M : ℕ) (x : ℚ) : Decidable (IsModIntegral M x) :=
  inferInstanceAs (Decidable (x.den.Coprime M))

/-- Definitional unfolding of `Rat.IsModIntegral`. -/
theorem isModIntegral_def (M : ℕ) (x : ℚ) :
    IsModIntegral M x = x.den.Coprime M :=
  rfl

/-- Characterization of `Rat.IsModIntegral`. -/
@[simp, grind =]
theorem isModIntegral_iff {M : ℕ} {x : ℚ} :
    IsModIntegral M x ↔ x.den.Coprime M :=
  Iff.rfl

/-- Two rational numbers $x, y \in \mathbb{Q}$ are congruent modulo $M$ (`Rat.QModEq M x y`) if
$x - y$ has reduced denominator coprime to $M$ and numerator divisible by $M$. -/
@[expose]
def QModEq (M : ℕ) (x y : ℚ) : Prop :=
  (x - y).den.Coprime M ∧ (M : ℤ) ∣ (x - y).num

/-- Decidability of `Rat.QModEq M x y`. -/
instance instDecidableModEq (M : ℕ) (x y : ℚ) : Decidable (QModEq M x y) :=
  inferInstanceAs (Decidable ((x - y).den.Coprime M ∧ (M : ℤ) ∣ (x - y).num))

/-- Definitional unfolding of `Rat.QModEq`. -/
theorem qModEq_def (M : ℕ) (x y : ℚ) :
    QModEq M x y = ((x - y).den.Coprime M ∧ (M : ℤ) ∣ (x - y).num) :=
  rfl

/-- Characterization of `Rat.QModEq`. -/
@[simp, grind =]
theorem qModEq_iff {M : ℕ} {x y : ℚ} :
    QModEq M x y ↔ (x - y).den.Coprime M ∧ (M : ℤ) ∣ (x - y).num :=
  Iff.rfl

/-- Key denominator-clearing lemma: if $q = a / b$ in $\mathbb{Q}$ with $b \in \mathbb{N}$,
$b \ne 0$, and $\gcd(b, M) = 1$, then `q.den` divides $b$, `IsModIntegral M q` holds, and
$(M : \mathbb{Z}) \mid a$ implies $(M : \mathbb{Z}) \mid q.\mathrm{num}$. -/
theorem isModIntegral_and_dvd_num_of_eq_div {M b : ℕ} {a : ℤ} {q : ℚ}
    (hb0 : b ≠ 0) (hbC : b.Coprime M) (hq : q = (a : ℚ) / (b : ℚ)) :
    IsModIntegral M q ∧ ((M : ℤ) ∣ a → (M : ℤ) ∣ q.num) := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hCrossQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [num_div_den, hq]
    exact (div_eq_div_iff hdenQ hbQ).mp h1
  have hCrossZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hCrossQ
  have hAbs : q.num.natAbs * b = a.natAbs * q.den := by
    have hZ := congrArg Int.natAbs hCrossZ
    simpa [Int.natAbs_mul] using hZ
  have hDenDvd : q.den ∣ b := by
    refine q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, ?_⟩
    linarith [hAbs]
  have hInt : IsModIntegral M q := hbC.coprime_dvd_left hDenDvd
  refine ⟨hInt, fun hMa ↦ ?_⟩
  have hMaNat : M ∣ a.natAbs := Int.natCast_dvd.mp hMa
  have hDvdNat : M ∣ q.num.natAbs * b := hAbs ▸ dvd_mul_of_dvd_left hMaNat q.den
  exact Int.natCast_dvd.mpr (hbC.symm.dvd_of_dvd_mul_right hDvdNat)

/-- Integer casts are $M$-integral for every modulus $M$. -/
theorem isModIntegral_intCast (M : ℕ) (a : ℤ) : IsModIntegral M (a : ℚ) := by
  simp [IsModIntegral]

/-- Natural-number casts are $M$-integral for every modulus $M$. -/
theorem isModIntegral_natCast (M n : ℕ) : IsModIntegral M (n : ℚ) := by
  exact_mod_cast isModIntegral_intCast M n

/-- Zero is $M$-integral for every modulus $M$. -/
theorem isModIntegral_zero (M : ℕ) : IsModIntegral M 0 := by
  simp [IsModIntegral]

/-- One is $M$-integral for every modulus $M$. -/
theorem isModIntegral_one (M : ℕ) : IsModIntegral M 1 := by
  simp [IsModIntegral]

/-- Non-vacuity witness: on the nontrivial carrier $\mathbb{Q}$, there exist $3$-integral rationals
with denominator $> 1$, and there exist rationals that are not $3$-integral. -/
theorem exists_isModIntegral_and_not_isModIntegral :
    (∃ x : ℚ, IsModIntegral 3 x) ∧ (∃ y : ℚ, ¬ IsModIntegral 3 y) :=
  ⟨⟨1 / 2, by norm_num [IsModIntegral]⟩, ⟨1 / 3, by norm_num [IsModIntegral]⟩⟩

/-- Negation preserves $M$-integrality. -/
theorem IsModIntegral.neg {M : ℕ} {x : ℚ} (hx : IsModIntegral M x) : IsModIntegral M (-x) := by
  refine (isModIntegral_and_dvd_num_of_eq_div x.den_ne_zero hx (a := -x.num) ?_).1
  conv_lhs => rw [← num_div_den x]
  push_cast
  ring

/-- Addition preserves $M$-integrality. -/
theorem IsModIntegral.add {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    IsModIntegral M (x + y) := by
  refine (isModIntegral_and_dvd_num_of_eq_div (mul_ne_zero x.den_ne_zero y.den_ne_zero)
    (hx.mul_left hy) (a := x.num * y.den + y.num * x.den) ?_).1
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
  conv_lhs => rw [← num_div_den x, ← num_div_den y]
  push_cast
  field_simp [hx0, hy0]

/-- Subtraction preserves $M$-integrality. -/
theorem IsModIntegral.sub {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    IsModIntegral M (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Multiplication preserves $M$-integrality. -/
theorem IsModIntegral.mul {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    IsModIntegral M (x * y) := by
  refine (isModIntegral_and_dvd_num_of_eq_div (mul_ne_zero x.den_ne_zero y.den_ne_zero)
    (hx.mul_left hy) (a := x.num * y.num) ?_).1
  conv_lhs => rw [← num_div_den x, ← num_div_den y]
  push_cast
  ring

/-- Natural powers preserve $M$-integrality. -/
theorem IsModIntegral.pow {M : ℕ} {x : ℚ} (hx : IsModIntegral M x) (n : ℕ) :
    IsModIntegral M (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hx

/-- Inverse of a rational whose numerator is coprime to $M$ (and nonzero) is $M$-integral. -/
theorem isModIntegral_inv_of_coprime {M : ℕ} {x : ℚ} (hx0 : x ≠ 0)
    (hNum : x.num.natAbs.Coprime M) : IsModIntegral M x⁻¹ := by
  have hNum0 : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (num_ne_zero.mpr hx0)
  have hInvEq : x⁻¹ = ((Int.sign x.num * (x.den : ℤ) : ℤ) : ℚ) / (x.num.natAbs : ℚ) := by
    have hxQ : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (num_ne_zero.mpr hx0)
    have hSignMul : Int.sign x.num * (x.num.natAbs : ℤ) = x.num := Int.sign_mul_natAbs x.num
    have hSignSq : Int.sign x.num * Int.sign x.num = 1 := by
      rcases Int.sign_trichotomy x.num with h | h | h
      · rw [h]; rfl
      · exact (num_ne_zero.mpr hx0 (Int.sign_eq_zero_iff_zero.mp h)).elim
      · rw [h]; rfl
    conv_lhs => rw [← num_div_den x, inv_div]
    rw [div_eq_div_iff hxQ (Nat.cast_ne_zero.mpr hNum0)]
    have hZ : ((x.den : ℤ) * (x.num.natAbs : ℤ) : ℤ) = Int.sign x.num * (x.den : ℤ) * x.num := by
      calc (x.den : ℤ) * (x.num.natAbs : ℤ)
          = (Int.sign x.num * Int.sign x.num) * (x.den : ℤ) * (x.num.natAbs : ℤ) := by
              rw [hSignSq, one_mul]
        _ = Int.sign x.num * (x.den : ℤ) * (Int.sign x.num * (x.num.natAbs : ℤ)) := by ring
        _ = Int.sign x.num * (x.den : ℤ) * x.num := by rw [hSignMul]
    have hZQ := congrArg (Int.cast : ℤ → ℚ) hZ
    simpa [Int.cast_mul] using hZQ
  exact (isModIntegral_and_dvd_num_of_eq_div hNum0 hNum hInvEq).1

/-- Division by a natural number coprime to $M$ preserves $M$-integrality. -/
theorem IsModIntegral.div_natCast {M b : ℕ} {x : ℚ} (hx : IsModIntegral M x)
    (hb0 : b ≠ 0) (hbC : b.Coprime M) : IsModIntegral M (x / (b : ℚ)) :=
  hx.mul (isModIntegral_inv_of_coprime (Nat.cast_ne_zero.mpr hb0) (by simpa using hbC))

/-- Finite sums of $M$-integral rationals are $M$-integral. -/
theorem isModIntegral_sum {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) : IsModIntegral M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite products of $M$-integral rationals are $M$-integral. -/
theorem isModIntegral_prod {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) : IsModIntegral M (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Equivalence, Algebraic Operations, and `ZMod` / Valuation Bridges for `Rat.QModEq` -/

/-- `Rat.QModEq M` is reflexive on $\mathbb{Q}$. -/
@[refl]
theorem QModEq.refl (M : ℕ) (x : ℚ) : QModEq M x x := by
  simp [QModEq]

/-- Non-vacuity witness: on $\mathbb{Q}$, there exist distinct rationals congruent modulo $9$ and
pairs not congruent modulo $9$. -/
theorem exists_modEq_and_not_modEq :
    (∃ x y : ℚ, x ≠ y ∧ QModEq 9 x y) ∧ (∃ x y : ℚ, ¬ QModEq 9 x y) :=
  ⟨⟨1 / 2, 19 / 2, by norm_num, by norm_num [QModEq]⟩, ⟨1 / 2, 3 / 2, by norm_num [QModEq]⟩⟩

/-- `Rat.QModEq M` is symmetric. -/
@[symm]
theorem QModEq.symm {M : ℕ} {x y : ℚ} (h : QModEq M x y) : QModEq M y x := by
  obtain ⟨hDen, k, hk⟩ := h
  have hEq : y - x = ((-(x - y).num : ℤ) : ℚ) / ((x - y).den : ℚ) := by
    conv_lhs => rw [← neg_sub, ← num_div_den (x - y)]
    push_cast; ring
  have hPair := isModIntegral_and_dvd_num_of_eq_div (x - y).den_ne_zero hDen hEq
  exact ⟨hPair.1, hPair.2 ⟨-k, by rw [hk]; ring⟩⟩

/-- Addition of modular congruences on $\mathbb{Q}$. -/
theorem QModEq.add {M : ℕ} {x₁ y₁ x₂ y₂ : ℚ} (h₁ : QModEq M x₁ y₁) (h₂ : QModEq M x₂ y₂) :
    QModEq M (x₁ + x₂) (y₁ + y₂) := by
  set d₁ := x₁ - y₁
  set d₂ := x₂ - y₂
  have hEq : (x₁ + x₂) - (y₁ + y₂) =
      ((d₁.num * d₂.den + d₂.num * d₁.den : ℤ) : ℚ) / ((d₁.den * d₂.den : ℕ) : ℚ) := by
    have hSub : (x₁ + x₂) - (y₁ + y₂) = d₁ + d₂ := by dsimp only [d₁, d₂]; ring
    conv_lhs => rw [hSub, ← num_div_den d₁, ← num_div_den d₂]
    have hd₁ : (d₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d₁.den_ne_zero
    have hd₂ : (d₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d₂.den_ne_zero
    push_cast; field_simp [hd₁, hd₂]
  have hPair := isModIntegral_and_dvd_num_of_eq_div
    (mul_ne_zero d₁.den_ne_zero d₂.den_ne_zero) (h₁.1.mul_left h₂.1) hEq
  exact ⟨hPair.1, hPair.2 (dvd_add (dvd_mul_of_dvd_left h₁.2 _) (dvd_mul_of_dvd_left h₂.2 _))⟩

/-- `Rat.QModEq M` is transitive. -/
@[trans]
theorem QModEq.trans {M : ℕ} {x y z : ℚ} (h₁ : QModEq M x y) (h₂ : QModEq M y z) :
    QModEq M x z := by
  have hSum := h₁.add h₂
  rw [qModEq_iff, show x - z = (x + y) - (y + z) by ring]
  exact hSum

/-- Negation of a modular congruence on $\mathbb{Q}$. -/
theorem QModEq.neg {M : ℕ} {x y : ℚ} (h : QModEq M x y) : QModEq M (-x) (-y) := by
  rw [qModEq_iff, show -x - -y = y - x by ring]
  exact h.symm

/-- Subtraction of modular congruences on $\mathbb{Q}$. -/
theorem QModEq.sub {M : ℕ} {x₁ y₁ x₂ y₂ : ℚ} (h₁ : QModEq M x₁ y₁) (h₂ : QModEq M x₂ y₂) :
    QModEq M (x₁ - x₂) (y₁ - y₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Weakening the modulus along divisibility $d \mid M$. -/
theorem QModEq.of_dvd {d M : ℕ} (hd : d ∣ M) {x y : ℚ} (h : QModEq M x y) : QModEq d x y :=
  ⟨h.1.coprime_dvd_right hd, Int.natCast_dvd_natCast.mpr hd |>.trans h.2⟩

/-- Multiplying a modular congruence on the left by an $M$-integral rational. -/
theorem QModEq.mul_left {M : ℕ} {c x y : ℚ} (hc : IsModIntegral M c) (h : QModEq M x y) :
    QModEq M (c * x) (c * y) := by
  set d := x - y
  have hEq : c * x - c * y = ((c.num * d.num : ℤ) : ℚ) / ((c.den * d.den : ℕ) : ℚ) := by
    have hSub : c * x - c * y = c * d := by dsimp only [d]; ring
    conv_lhs => rw [hSub, ← num_div_den c, ← num_div_den d]
    push_cast; ring
  have hPair := isModIntegral_and_dvd_num_of_eq_div
    (mul_ne_zero c.den_ne_zero d.den_ne_zero) (hc.mul_left h.1) hEq
  exact ⟨hPair.1, hPair.2 (dvd_mul_of_dvd_right h.2 _)⟩

/-- Multiplying a modular congruence on the right by an $M$-integral rational. -/
theorem QModEq.mul_right {M : ℕ} {c x y : ℚ} (hc : IsModIntegral M c) (h : QModEq M x y) :
    QModEq M (x * c) (y * c) := by
  rw [mul_comm x c, mul_comm y c]
  exact h.mul_left hc

/-- If $x \equiv y \pmod{M}$ and $y$ is $M$-integral, then $x$ is $M$-integral. -/
theorem QModEq.isModIntegral_left {M : ℕ} {x y : ℚ} (h : QModEq M x y) (hy : IsModIntegral M y) :
    IsModIntegral M x := by
  simpa using IsModIntegral.add h.1 hy

/-- If $x \equiv y \pmod{M}$ and $x$ is $M$-integral, then $y$ is $M$-integral. -/
theorem QModEq.isModIntegral_right {M : ℕ} {x y : ℚ} (h : QModEq M x y) (hx : IsModIntegral M x) :
    IsModIntegral M y :=
  h.symm.isModIntegral_left hx

/-- Product of modular congruences between $M$-integral rationals. -/
theorem QModEq.mul {M : ℕ} {x₁ y₁ x₂ y₂ : ℚ} (hx₁ : IsModIntegral M x₁)
    (hy₂ : IsModIntegral M y₂) (h₁ : QModEq M x₁ y₁) (h₂ : QModEq M x₂ y₂) :
    QModEq M (x₁ * x₂) (y₁ * y₂) :=
  (h₂.mul_left hx₁).trans (h₁.mul_right hy₂)

/-- Natural powers preserve modular congruence on $M$-integral rationals. -/
theorem QModEq.pow {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (h : QModEq M x y) (n : ℕ) :
    QModEq M (x ^ n) (y ^ n) := by
  have hy : IsModIntegral M y := h.isModIntegral_right hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul (hx.pow n) hy h

/-- Finite sums preserve `Rat.QModEq M`. -/
theorem QModEq.sum {ι : Type*} {M : ℕ} (s : Finset ι) {f g : ι → ℚ}
    (h : ∀ i ∈ s, QModEq M (f i) (g i)) :
    QModEq M (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact QModEq.refl M 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite products of $M$-integral rationals preserve `Rat.QModEq M`. -/
theorem QModEq.prod {ι : Type*} {M : ℕ} (s : Finset ι) {f g : ι → ℚ}
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) (h : ∀ i ∈ s, QModEq M (f i) (g i)) :
    QModEq M (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact QModEq.refl M 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hMem := Finset.mem_insert_self a s
    have hSub : ∀ i ∈ s, i ∈ insert a s := fun i hi ↦ Finset.mem_insert_of_mem hi
    have hgInt : IsModIntegral M (∏ i ∈ s, g i) :=
      isModIntegral_prod s g fun i hi ↦ (h i (hSub i hi)).isModIntegral_right (hf i (hSub i hi))
    exact (h a hMem).mul (hf a hMem) hgInt
      (ih (fun i hi ↦ hf i (hSub i hi)) (fun i hi ↦ h i (hSub i hi)))

/-- On integer casts, `Rat.QModEq M` coincides with `Int.QModEq M`. -/
@[grind =]
theorem qModEq_intCast_iff {M : ℕ} {a b : ℤ} :
    QModEq M (a : ℚ) (b : ℚ) ↔ a ≡ b [ZMOD M] := by
  rw [qModEq_iff, ← Int.cast_sub, den_intCast, num_intCast, Int.modEq_iff_dvd]
  simp only [Nat.coprime_one_left_eq_true, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩⟩

/-- Multiplying both sides of `Rat.QModEq M x y` by `(p : ℚ)` lifts the modulus to `p * M`. -/
theorem QModEq.mul_natCast_modulus {p M : ℕ} {x y : ℚ} (h : QModEq M x y)
    (hpDen : (x - y).den.Coprime p) :
    QModEq (p * M) ((p : ℚ) * x) ((p : ℚ) * y) := by
  set d := x - y
  have hEq : (p : ℚ) * x - (p : ℚ) * y = (((p : ℤ) * d.num : ℤ) : ℚ) / (d.den : ℚ) := by
    have hSub : (p : ℚ) * x - (p : ℚ) * y = (p : ℚ) * d := by dsimp only [d]; ring
    conv_lhs => rw [hSub, ← num_div_den d]
    push_cast; ring
  have hPair := isModIntegral_and_dvd_num_of_eq_div d.den_ne_zero (hpDen.mul_right h.1) hEq
  refine ⟨hPair.1, hPair.2 ?_⟩
  rw [Nat.cast_mul]
  exact mul_dvd_mul_left (p : ℤ) h.2

/-- Totalized projection of a rational $x \in \mathbb{Q}$ to `ZMod M`, sending $a / b$ to
$(a \bmod M) \cdot (b \bmod M)^{-1}$. -/
@[expose]
def zmodOf (M : ℕ) (x : ℚ) : ZMod M :=
  (x.num : ZMod M) * (x.den : ZMod M)⁻¹

/-- Definitional unfolding of `Rat.zmodOf`. -/
theorem zmodOf_def (M : ℕ) (x : ℚ) :
    zmodOf M x = (x.num : ZMod M) * (x.den : ZMod M)⁻¹ :=
  rfl

/-- Two $M$-integral rationals are congruent modulo $M$ iff their `zmodOf M` residues agree. -/
theorem qModEq_iff_zmodOf_eq {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    QModEq M x y ↔ zmodOf M x = zmodOf M y := by
  have ux : IsUnit (x.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime x.den hx]; exact Units.isUnit _
  have uy : IsUnit (y.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime y.den hy]; exact Units.isUnit _
  set d := x - y
  have hd : d.den.Coprime M := hx.sub hy
  have ud : IsUnit (d.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime d.den hd]; exact Units.isUnit _
  have hCrossQ : (d.num : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
      ((x.num : ℚ) * (y.den : ℚ) - (y.num : ℚ) * (x.den : ℚ)) * (d.den : ℚ) := by
    have hdQ : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_ne_zero
    have hxQ : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
    have hyQ : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
    have hSub : (d.num : ℚ) / (d.den : ℚ) =
        (x.num : ℚ) / (x.den : ℚ) - (y.num : ℚ) / (y.den : ℚ) := by
      simp only [num_div_den, d]
    rw [div_sub_div _ _ hxQ hyQ, div_eq_div_iff hdQ (mul_ne_zero hxQ hyQ)] at hSub
    linarith
  have hCrossZ : d.num * (x.den : ℤ) * (y.den : ℤ) =
      (x.num * (y.den : ℤ) - y.num * (x.den : ℤ)) * (d.den : ℤ) := by exact_mod_cast hCrossQ
  have hCastEq : (d.num : ZMod M) * (x.den : ZMod M) * (y.den : ZMod M) =
      ((x.num : ZMod M) * (y.den : ZMod M) - (y.num : ZMod M) * (x.den : ZMod M)) *
        (d.den : ZMod M) := by
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ZMod M) hCrossZ
  rw [qModEq_iff, show x - y = d from rfl, and_iff_right hd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ ?_⟩
  · rw [h0, zero_mul, zero_mul] at hCastEq
    have hDiff0 : (x.num : ZMod M) * (y.den : ZMod M) -
        (y.num : ZMod M) * (x.den : ZMod M) = 0 := by
      have hMul := congrArg (· * (d.den : ZMod M)⁻¹) hCastEq.symm
      simpa [mul_assoc, ZMod.mul_inv_of_unit _ ud] using hMul
    have hStep := congrArg (fun z ↦ z * (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹)
      (sub_eq_zero.mp hDiff0)
    dsimp only [zmodOf] at hStep ⊢
    have hL : (x.num : ZMod M) * (y.den : ZMod M) * (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹ =
        (x.num : ZMod M) * (x.den : ZMod M)⁻¹ := by
      calc (x.num : ZMod M) * (y.den : ZMod M) * (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹
          = (x.num : ZMod M) * (x.den : ZMod M)⁻¹ *
              ((y.den : ZMod M) * (y.den : ZMod M)⁻¹) := by ring
        _ = (x.num : ZMod M) * (x.den : ZMod M)⁻¹ := by rw [ZMod.mul_inv_of_unit _ uy, mul_one]
    have hR : (y.num : ZMod M) * (x.den : ZMod M) * (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹ =
        (y.num : ZMod M) * (y.den : ZMod M)⁻¹ := by
      calc (y.num : ZMod M) * (x.den : ZMod M) * (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹
          = (y.num : ZMod M) * (y.den : ZMod M)⁻¹ *
              ((x.den : ZMod M) * (x.den : ZMod M)⁻¹) := by ring
        _ = (y.num : ZMod M) * (y.den : ZMod M)⁻¹ := by rw [ZMod.mul_inv_of_unit _ ux, mul_one]
    rw [hL, hR] at hStep
    exact hStep
  · dsimp only [zmodOf] at hEq
    have hMul := congrArg (fun z ↦ z * (x.den : ZMod M) * (y.den : ZMod M)) hEq
    have hL : (x.num : ZMod M) * (x.den : ZMod M)⁻¹ * (x.den : ZMod M) * (y.den : ZMod M) =
        (x.num : ZMod M) * (y.den : ZMod M) := by
      rw [mul_assoc (x.num : ZMod M), ZMod.inv_mul_of_unit _ ux, mul_one]
    have hR : (y.num : ZMod M) * (y.den : ZMod M)⁻¹ * (x.den : ZMod M) * (y.den : ZMod M) =
        (y.num : ZMod M) * (x.den : ZMod M) := by
      calc (y.num : ZMod M) * (y.den : ZMod M)⁻¹ * (x.den : ZMod M) * (y.den : ZMod M)
          = (y.num : ZMod M) * (x.den : ZMod M) *
              ((y.den : ZMod M)⁻¹ * (y.den : ZMod M)) := by ring
        _ = (y.num : ZMod M) * (x.den : ZMod M) := by rw [ZMod.inv_mul_of_unit _ uy, mul_one]
    rw [hL, hR] at hMul
    rw [sub_eq_zero.mpr hMul, zero_mul] at hCastEq
    have hStep := congrArg (fun z ↦ z * (y.den : ZMod M)⁻¹ * (x.den : ZMod M)⁻¹) hCastEq
    simpa [mul_assoc, ZMod.mul_inv_of_unit _ uy, ZMod.mul_inv_of_unit _ ux] using hStep

/-- For a prime $p$ and $m \ge 1$, `Rat.QModEq (p ^ m) x y` holds iff $x = y$ or
$m \le \mathrm{padicValRat}\ p\ (x - y)$. -/
theorem qModEq_prime_pow_iff_padicValRat {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) {x y : ℚ} :
    QModEq (p ^ m) x y ↔ x = y ∨ (m : ℤ) ≤ padicValRat p (x - y) := by
  set r := x - y
  have hEq0 : x = y ↔ r = 0 := sub_eq_zero.symm
  rw [hEq0, qModEq_iff, show x - y = r from rfl]
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  · simp only [hr0, false_or]
    have hNum0 : r.num ≠ 0 := num_ne_zero.mpr hr0
    refine ⟨fun ⟨hCop, hDvd⟩ ↦ ?_, fun hVal ↦ ?_⟩
    · have hNotDvdDen : ¬ p ∣ r.den := fun hpDen ↦
        hp.out.not_dvd_one (hCop.gcd_eq_one ▸ Nat.dvd_gcd hpDen (dvd_pow_self p (by omega)))
      have hDenVal : multiplicity p r.den = 0 :=
        Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hNotDvdDen))
      have hPowDvd : (p : ℤ) ^ m ∣ r.num := by simpa [Nat.cast_pow] using hDvd
      have hNumVal : m ≤ padicValInt p r.num :=
        ((padicValInt_dvd_iff m r.num).mp hPowDvd).resolve_left hNum0
      rw [padicValRat_def, hDenVal]
      omega
    · rw [padicValRat_def] at hVal
      have hDenVal0 : multiplicity p r.den = 0 := by
        rcases Rat.num_or_den_zero_padicVal r hp.out with hN0 | hD0
        · omega
        · exact hD0
      have hNotDvdDen : ¬ p ∣ r.den := fun hpDen ↦ by
        have hGe1 : 1 ≤ multiplicity p r.den :=
          (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one r.den_ne_zero).mp
            ((pow_one p).symm ▸ hpDen)
        omega
      have hCopPow : r.den.Coprime (p ^ m) :=
        (hp.out.coprime_iff_not_dvd.mpr hNotDvdDen).symm.pow_right m
      have hNumVal : m ≤ padicValInt p r.num := by omega
      have hPowDvd : (p : ℤ) ^ m ∣ r.num :=
        (padicValInt_dvd_iff m r.num).mpr (Or.inr hNumVal)
      exact ⟨hCopPow, by simpa [Nat.cast_pow] using hPowDvd⟩

end Rat

namespace NumberTheory

/-! ### Rational Rising Pochhammer Symbols, Duplication, and $p$-adic Valuation -/

/-- Rational rising Pochhammer symbol $(a)_n = a (a + 1) \cdots (a + n - 1)$, defined by evaluating
Mathlib's `ascPochhammer ℚ n` at $a$. -/
@[expose]
noncomputable def ratPochhammer (a : ℚ) (n : ℕ) : ℚ :=
  (ascPochhammer ℚ n).eval a

/-- Definitional unfolding of `NumberTheory.ratPochhammer`. -/
theorem ratPochhammer_def (a : ℚ) (n : ℕ) :
    ratPochhammer a n = (ascPochhammer ℚ n).eval a :=
  rfl

/-- Evaluation of `ratPochhammer` at $n = 0$ is $1$. -/
@[simp, grind =]
theorem ratPochhammer_zero (a : ℚ) : ratPochhammer a 0 = 1 := by
  simp [ratPochhammer]

/-- Step recurrence $(a)_{n + 1} = (a)_n (a + n)$ for `ratPochhammer`. -/
theorem ratPochhammer_succ (a : ℚ) (n : ℕ) :
    ratPochhammer a (n + 1) = ratPochhammer a n * (a + (n : ℚ)) := by
  rw [ratPochhammer, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, ← ratPochhammer]

/-- Shifted left step recurrence $(a)_{n + 1} = a (a + 1)_n$. -/
theorem ratPochhammer_succ_left (a : ℚ) (n : ℕ) :
    ratPochhammer a (n + 1) = a * ratPochhammer (a + 1) n := by
  rw [ratPochhammer, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    ← ratPochhammer]

/-- Product representation $(a)_n = \prod_{j \in \mathrm{range}\ n} (a + j)$. -/
theorem ratPochhammer_eq_prod_range (a : ℚ) (n : ℕ) :
    ratPochhammer a n = ∏ j ∈ Finset.range n, (a + (j : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ratPochhammer_succ, ih, Finset.prod_range_succ]

/-- Addition law $(a)_{m + n} = (a)_m (a + m)_n$ for `ratPochhammer`. -/
theorem ratPochhammer_add (a : ℚ) (m n : ℕ) :
    ratPochhammer a (m + n) = ratPochhammer a m * ratPochhammer (a + (m : ℚ)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, ratPochhammer_succ, ih, ratPochhammer_succ]
    push_cast; ring

/-- At $a = 1$, $(1)_n = n!$. -/
@[simp, grind =]
theorem ratPochhammer_one (n : ℕ) : ratPochhammer 1 n = (n.factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ratPochhammer_succ, ih, Nat.factorial_succ]
    push_cast; ring

/-- Integer-order Pochhammer symbol $(a)_m$ for $m \in \mathbb{Z}$, extending $(a)_n$ to negative
integers via $(a)_{-k} = ((a - k)_k)^{-1}$ so $(a)_{m + 1} = (a)_m (a + m)$ holds whenever no pole
occurs. -/
@[expose]
noncomputable def ratIntPochhammer (a : ℚ) : ℤ → ℚ
  | Int.ofNat n => ratPochhammer a n
  | Int.negSucc k => (ratPochhammer (a - ((k + 1 : ℕ) : ℚ)) (k + 1))⁻¹

/-- Definitional unfolding of `ratIntPochhammer` by integer sign cases. -/
theorem ratIntPochhammer_def (a : ℚ) (m : ℤ) :
    ratIntPochhammer a m =
      match m with
      | Int.ofNat n => ratPochhammer a n
      | Int.negSucc k => (ratPochhammer (a - ((k + 1 : ℕ) : ℚ)) (k + 1))⁻¹ := by
  cases m <;> rfl

/-- Definitional agreement of `ratIntPochhammer` with `ratPochhammer` on natural numbers. -/
@[simp, grind =]
theorem ratIntPochhammer_natCast (a : ℚ) (n : ℕ) :
    ratIntPochhammer a (n : ℤ) = ratPochhammer a n :=
  rfl

/-- Evaluation of `ratIntPochhammer` on negative integers $-k$ ($k \in \mathbb{N}$). -/
theorem ratIntPochhammer_neg_natCast (a : ℚ) (k : ℕ) :
    ratIntPochhammer a (-(k : ℤ)) = (ratPochhammer (a - (k : ℚ)) k)⁻¹ := by
  cases k with
  | zero => simp [ratIntPochhammer]
  | succ k => rfl

/-- Step recurrence $(a)_{m + 1} = (a)_m (a + m)$ for `ratIntPochhammer` whenever $a$ avoids
integer poles (`∀ z : ℤ, a + z ≠ 0`, e.g. $a = 1/2$). -/
theorem ratIntPochhammer_add_one {a : ℚ} (ha : ∀ z : ℤ, a + (z : ℚ) ≠ 0) (m : ℤ) :
    ratIntPochhammer a (m + 1) = ratIntPochhammer a m * (a + (m : ℚ)) := by
  cases m with
  | ofNat n =>
    change ratPochhammer a (n + 1) = ratPochhammer a n * (a + (n : ℚ))
    exact ratPochhammer_succ a n
  | negSucc k =>
    have hEq1 : (Int.negSucc k : ℤ) + 1 = -((k : ℤ)) := by omega
    have hEq0 : (Int.negSucc k : ℤ) = -(((k + 1 : ℕ) : ℤ)) := rfl
    rw [hEq1, hEq0, ratIntPochhammer_neg_natCast, ratIntPochhammer_neg_natCast]
    have hShift : a - ((k + 1 : ℕ) : ℚ) + 1 = a - (k : ℚ) := by push_cast; ring
    have hStep := ratPochhammer_succ_left (a - ((k + 1 : ℕ) : ℚ)) k
    rw [hShift] at hStep
    have hTermNe : a - ((k + 1 : ℕ) : ℚ) ≠ 0 := by
      simpa [sub_eq_add_neg] using ha (-((k + 1 : ℕ) : ℤ))
    have hPochNe : ratPochhammer (a - (k : ℚ)) k ≠ 0 := by
      rw [ratPochhammer_eq_prod_range]
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      have hEqZ : a - (k : ℚ) + (j : ℚ) = a + (((j : ℤ) - (k : ℤ) : ℤ) : ℚ) := by
        push_cast; ring
      rw [hEqZ]
      exact ha _
    have hCast : a + ((-(((k + 1 : ℕ) : ℤ)) : ℤ) : ℚ) = a - ((k + 1 : ℕ) : ℚ) := by
      push_cast; ring
    rw [hCast, hStep, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hTermNe, mul_one]

/-- No half-integer shift $\frac{1}{2} + z$ ($z \in \mathbb{Z}$) vanishes in $\mathbb{Q}$. -/
theorem half_add_intCast_ne_zero (z : ℤ) : (1 / 2 : ℚ) + (z : ℚ) ≠ 0 := by
  intro h
  have h2 : (1 : ℤ) + 2 * z = 0 := by
    have hQ : (1 : ℚ) + 2 * (z : ℚ) = 0 := by linarith
    exact_mod_cast hQ
  omega

/-- Closed form $(\frac{1}{2})_n = \frac{(2n)!}{4^n n!}$. -/
theorem ratPochhammer_half_eq_factorial_div (n : ℕ) :
    ratPochhammer (1 / 2) n = ((2 * n).factorial : ℚ) / (4 ^ n * (n.factorial : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ratPochhammer_succ, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ (2 * n), Nat.factorial_succ n]
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h40 : (4 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    field_simp [hn0, h40]
    ring

/-- Central-binomial ratio $(\frac{1}{2})_n / n! = \binom{2n}{n} / 4^n$. -/
theorem ratPochhammer_half_div_factorial_eq_choose (n : ℕ) :
    ratPochhammer (1 / 2) n / (n.factorial : ℚ) = ((2 * n).choose n : ℚ) / 4 ^ n := by
  rw [ratPochhammer_half_eq_factorial_div]
  have hCh : ((2 * n).choose n : ℚ) * (n.factorial : ℚ) * (n.factorial : ℚ) =
      ((2 * n).factorial : ℚ) := by
    have hNat := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n two_pos)
    rw [show 2 * n - n = n by omega] at hNat
    exact_mod_cast hNat
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h40 : (4 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [← hCh]
  field_simp [hn0, h40]

/-- Quarter-shift duplication identity:
$(\frac{1}{4})_n (\frac{3}{4})_n = (\frac{1}{2})_{2n} / 2^{2n}$. -/
theorem ratPochhammer_quarter_mul_three_quarter (n : ℕ) :
    ratPochhammer (1 / 4) n * ratPochhammer (3 / 4) n =
      ratPochhammer (1 / 2) (2 * n) / 2 ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ratPochhammer_succ (1 / 4) n, ratPochhammer_succ (3 / 4) n,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, ratPochhammer_succ (1 / 2) (2 * n + 1),
      ratPochhammer_succ (1 / 2) (2 * n)]
    have hRearr : ratPochhammer (1 / 4) n * (1 / 4 + (n : ℚ)) *
        (ratPochhammer (3 / 4) n * (3 / 4 + (n : ℚ))) =
        (ratPochhammer (1 / 4) n * ratPochhammer (3 / 4) n) *
          ((1 / 4 + (n : ℚ)) * (3 / 4 + (n : ℚ))) := by ring
    rw [hRearr, ih]
    have h20 : (2 : ℚ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    rw [pow_add]
    field_simp [h20]
    ring

/-! ### Gamma-Ratio Formula and Counterexample for `(a)_n` -/

/-- **Counterexample to Unrepaired Pochhammer Gamma-Ratio Typo**: at $a = 1/2$ and $n = 1$,
`(ascPochhammer ℝ 1).eval (1 / 2)` does **not** equal `Real.Gamma (1 / 2 + 1) / Real.Gamma 1`
(which equals $\sqrt{\pi} / 2 \ne 1 / 2$). -/
theorem not_ascPochhammer_eval_eq_gamma_div_gamma_nat :
    (ascPochhammer ℝ 1).eval (1 / 2 : ℝ) ≠
      Real.Gamma ((1 / 2 : ℝ) + (1 : ℕ)) / Real.Gamma (1 : ℕ) := by
  intro hEq
  have hEval : (ascPochhammer ℝ 1).eval (1 / 2 : ℝ) = 1 / 2 := by simp
  have hGam1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
  have hGamStep : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) :=
    Real.Gamma_add_one (by norm_num)
  rw [hEval, Nat.cast_one, hGamStep, hGam1, div_one] at hEq
  have hGamHalf : Real.Gamma (1 / 2 : ℝ) = 1 := by linarith
  have hRefl := Real.Gamma_mul_Gamma_one_sub (1 / 2 : ℝ)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one,
    hGamHalf, mul_one] at hRefl
  linarith [Real.two_le_pi]

/-- **Repaired Gamma-Ratio Identity for Pochhammer Symbols**: whenever $\Gamma(a) \ne 0$,
`(ascPochhammer ℝ n).eval a = Real.Gamma (a + n) / Real.Gamma a`. -/
theorem ascPochhammer_eval_eq_gamma_div_gamma {a : ℝ} {n : ℕ} (ha : Real.Gamma a ≠ 0) :
    (ascPochhammer ℝ n).eval a = Real.Gamma (a + (n : ℝ)) / Real.Gamma a := by
  have hNoPole : ∀ k : ℕ, a + (k : ℝ) ≠ 0 := fun k hk ↦
    ha (eq_neg_of_add_eq_zero_left hk ▸ Real.Gamma_neg_nat_eq_zero k)
  induction n with
  | zero => simp [div_self ha]
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih,
      Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (hNoPole n)]
    ring

/-! ### Exact $p$-adic Valuation of $(\frac{1}{2})_n$ and $(\frac{1}{2})_n / n!$ -/

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℕ) (hd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one] at hd
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma prime_not_dvd_factorial_of_lt {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero => simp [hp.not_dvd_one]
  | succ n ih =>
    rw [Nat.factorial_succ]
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · exact ih (by omega) h2

/-- Product of odd numbers $(2n)! / (2^n n!) = \prod_{j < n} (2j + 1)$ in $\mathbb{N}$. -/
theorem two_mul_factorial_eq_pow_two_mul_factorial_mul_oddProd (n : ℕ) :
    (2 * n).factorial = 2 ^ n * n.factorial * ∏ j ∈ Finset.range n, (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ (2 * n), ih, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    ring

/-- Odd-product representation $(\frac{1}{2})_n = 2^{-n} \prod_{j < n} (2j + 1)$ in $\mathbb{Q}$. -/
theorem ratPochhammer_half_eq_oddProd_div_two_pow (n : ℕ) :
    ratPochhammer (1 / 2) n = (∏ j ∈ Finset.range n, ((2 * j + 1 : ℕ) : ℚ)) / 2 ^ n := by
  rw [ratPochhammer_half_eq_factorial_div, two_mul_factorial_eq_pow_two_mul_factorial_mul_oddProd]
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h20 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h4Eq : (4 : ℚ) ^ n = (2 : ℚ) ^ n * (2 : ℚ) ^ n := by
    rw [← mul_pow]; norm_num
  rw [h4Eq]
  push_cast
  field_simp [hn0, h20]

/-- For every odd prime $p$ and every $n \in \mathbb{N}$, `ratPochhammer (1 / 2) n` has
`padicValRat p (ratPochhammer (1 / 2) n) = padicValNat p (∏ j ∈ range n, (2 * j + 1))`. -/
theorem padicValRat_ratPochhammer_half {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    padicValRat p (ratPochhammer (1 / 2) n) =
      (multiplicity p (∏ j ∈ Finset.range n, (2 * j + 1)) : ℤ) := by
  rw [ratPochhammer_half_eq_oddProd_div_two_pow]
  have hOddNe : (∏ j ∈ Finset.range n, (2 * j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.succ_ne_zero (2 * j)
  have h2NotDvd : ¬ p ∣ 2 ^ n := fun hd ↦
    hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp.out.dvd_of_dvd_pow hd) |>.resolve_left hp.out.ne_one)
  have h2Cast : ((2 : ℚ) ^ n) = ((2 ^ n : ℕ) : ℚ) := by push_cast; rfl
  rw [← Nat.cast_prod, h2Cast, padicValRat.div (Nat.cast_ne_zero.mpr hOddNe)
    (Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)), padicValRat.of_nat, padicValRat.of_nat]
  have hZeroVal : multiplicity p (2 ^ n) = 0 :=
    Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr h2NotDvd))
  rw [hZeroVal, Nat.cast_zero, sub_zero]

/-- For an odd prime $p$ and $2n < p$, `multiplicity p (∏ j < n, (2j + 1)) = 0`. -/
theorem multiplicity_oddProd_eq_zero_of_le_half {p n : ℕ} [hp : Fact p.Prime]
    (hn : 2 * n < p) :
    multiplicity p (∏ j ∈ Finset.range n, (2 * j + 1)) = 0 := by
  refine Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr fun hdvd ↦ ?_))
  obtain ⟨j, hj, hjdvd⟩ := prime_dvd_finset_prod hp.out (Finset.range n) _ hdvd
  have hjLt : j < n := Finset.mem_range.mp hj
  have hLe := Nat.le_of_dvd (by omega) hjdvd
  omega

/-- For an odd prime $p$ and $p < 2n + 1$ with $2n < 3p$, the odd product
$\prod_{j < n} (2j + 1)$ has $p$-adic multiplicity **exactly** $1$. -/
theorem multiplicity_oddProd_eq_one_of_range {p n : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (hLo : p < 2 * n + 1) (hHi : 2 * n < 3 * p) :
    multiplicity p (∏ j ∈ Finset.range n, (2 * j + 1)) = 1 := by
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  set j₀ : ℕ := (p - 1) / 2
  have hj₀Eq : 2 * j₀ + 1 = p := by omega
  have hj₀Mem : j₀ ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase (Finset.range n) (fun j ↦ 2 * j + 1) hj₀Mem, hj₀Eq]
  set remProd := ∏ j ∈ (Finset.range n).erase j₀, (2 * j + 1)
  have hEraseNotDvd : ¬ p ∣ remProd := by
    intro hdvd
    obtain ⟨j, hj, hjdvd⟩ := prime_dvd_finset_prod hp.out _ _ hdvd
    have hjNe : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hjLt : j < n := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    obtain ⟨k, hk⟩ := hjdvd
    have hkOdd : k % 2 = 1 := by
      by_contra hkEven
      have hk0 : k % 2 = 0 := by omega
      have : (2 * j + 1) % 2 = 0 := by rw [hk, Nat.mul_mod, hk0, mul_zero]; rfl
      omega
    have hkNot0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
    have hkNot1 : k ≠ 1 := by intro h1; rw [h1, mul_one] at hk; omega
    have hkGe3 : 3 ≤ k := by omega
    have hGe3p : 3 * p ≤ p * k := by
      calc 3 * p = p * 3 := Nat.mul_comm 3 p
        _ ≤ p * k := Nat.mul_le_mul_left p hkGe3
    omega
  have hEraseNe : remProd ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.succ_ne_zero (2 * j)
  have hCastMul : padicValRat p ((p * remProd : ℕ) : ℚ) = 1 := by
    rw [Nat.cast_mul, padicValRat.mul (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      (Nat.cast_ne_zero.mpr hEraseNe), padicValRat.self hp.out.one_lt, padicValRat.of_nat]
    have hZ : multiplicity p remProd = 0 :=
      Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hEraseNotDvd))
    rw [hZ, Nat.cast_zero, add_zero]
  rw [padicValRat.of_nat] at hCastMul
  exact_mod_cast hCastMul

/-- For an odd prime $p$ and $n \le (p - 1) / 2$, $(\frac{1}{2})_n / n!$ has $p$-adic valuation $0$
(both numerator and denominator are coprime to $p$). -/
theorem padicValRat_ratPochhammer_half_div_factorial_eq_zero {p n : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 < p) (hn : n ≤ (p - 1) / 2) :
    padicValRat p (ratPochhammer (1 / 2) n / (n.factorial : ℚ)) = 0 := by
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have h2nLt : 2 * n < p := by omega
  have hPochNe : ratPochhammer (1 / 2) n ≠ 0 := by
    rw [ratPochhammer_half_eq_oddProd_div_two_pow]
    exact div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * j)))
      (pow_ne_zero n (by norm_num))
  have hFacNe : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hFacNotDvd : ¬ p ∣ n.factorial := prime_not_dvd_factorial_of_lt hp.out (by omega)
  have hFacVal0 : multiplicity p n.factorial = 0 :=
    Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hFacNotDvd))
  rw [padicValRat.div hPochNe hFacNe, padicValRat_ratPochhammer_half (by omega) n,
    multiplicity_oddProd_eq_zero_of_le_half h2nLt, padicValRat.of_nat, hFacVal0, sub_self]

/-- For an odd prime $p$ and $(p + 1) / 2 \le n < p$, the $p$-adic valuation of
$(\frac{1}{2})_n / n!$ is **exactly** $1$. -/
theorem padicValRat_ratPochhammer_half_div_factorial_eq_one {p n : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 < p) (hLo : (p + 1) / 2 ≤ n) (hHi : n < p) :
    padicValRat p (ratPochhammer (1 / 2) n / (n.factorial : ℚ)) = 1 := by
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hPochNe : ratPochhammer (1 / 2) n ≠ 0 := by
    rw [ratPochhammer_half_eq_oddProd_div_two_pow]
    exact div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * j)))
      (pow_ne_zero n (by norm_num))
  have hFacNe : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hFacNotDvd : ¬ p ∣ n.factorial := prime_not_dvd_factorial_of_lt hp.out hHi
  have hFacVal0 : multiplicity p n.factorial = 0 :=
    Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hFacNotDvd))
  rw [padicValRat.div hPochNe hFacNe, padicValRat_ratPochhammer_half (by omega) n,
    multiplicity_oddProd_eq_one_of_range hp2 (by omega) (by omega), padicValRat.of_nat,
    hFacVal0, Nat.cast_one, Nat.cast_zero, sub_zero]

/-- Consequently, for $(p + 1) / 2 \le n < p$, $((\frac{1}{2})_n / n!)^3 \equiv 0 \pmod{p^3}$. -/
theorem modEq_pow_three_ratPochhammer_half_div_factorial {p n : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 < p) (hLo : (p + 1) / 2 ≤ n) (hHi : n < p) :
    Rat.QModEq (p ^ 3) ((ratPochhammer (1 / 2) n / (n.factorial : ℚ)) ^ 3) 0 := by
  rw [Rat.qModEq_prime_pow_iff_padicValRat (by omega), sub_zero]
  right
  set q := ratPochhammer (1 / 2) n / (n.factorial : ℚ)
  have hRatioNe : q ≠ 0 := by
    dsimp only [q]
    rw [ratPochhammer_half_eq_factorial_div]
    exact div_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (mul_ne_zero (pow_ne_zero n (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hVal1 : padicValRat p q = 1 :=
    padicValRat_ratPochhammer_half_div_factorial_eq_one hp2 hLo hHi
  rw [show q ^ 3 = q * (q * q) by ring, padicValRat.mul hRatioNe (mul_ne_zero hRatioNe hRatioNe),
    padicValRat.mul hRatioNe hRatioNe, hVal1]
  omega

end NumberTheory
