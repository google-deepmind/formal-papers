module

public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv
public import TauCeti.NumberTheory.LSeries.Convergence
public import TauCeti.NumberTheory.LSeries.Twist

import Mathlib.NumberTheory.LSeries.Linearity

import all TauCeti.NumberTheory.LSeries.Convergence

/-!
# Multiplicative Index Dilation and Index-Power Twisting of Dirichlet Series

This module develops multiplicative index dilation `LSeries.dilate q f` of Dirichlet coefficient
sequences and `ArithmeticFunction.dilate q f` of zero-normalized arithmetic functions, establishes
their algebraic linearity and Dirichlet convolution monomial laws, proves their analytic action on
Dirichlet terms, summability, infinite sums, ordered partial-sum convergence, convergence
abscissae, logarithmic derivatives, and Euler-factor modifications, and extends
`TauCeti.NumberTheory.LSeries.Twist` with convergence equivalences, abscissa translations,
additive composition, and convolution distributivity under index-power twisting
`n ↦ f n * n ^ (-z)`.

## Main declarations

- `LSeries.dilate`, `ArithmeticFunction.dilate`: multiplicative index dilation of a sequence
  `f : ℕ → R` or arithmetic function `f : ArithmeticFunction R` by a modulus `q : ℕ`, supported on
  positive multiples of `q`.
- `LSeries.dilate_dilate`, `LSeries.dilate_injective_of_map_zero`,
  `LSeries.dilate_one_arith_convolution`, `LSeries.convolution_dilate_one_arith`,
  `LSeries.dilate_convolution_dilate`, `ArithmeticFunction.dilate_mul_dilate`: composition,
  injectivity on zero-normalized sequences, and Dirichlet convolution monomial laws
  $f_{[q]} \ast g_{[r]} = (f \ast g)_{[q r]}$.
- `LSeries.term_dilate_mul`, `LSeriesSummable_dilate_iff`, `LSeriesHasSum_dilate_iff`,
  `LSeries_dilate`, `LSeries.sum_range_term_dilate`, `LSeries.tendsto_sum_term_dilate_iff`,
  `TauCeti.LSeriesConverges_dilate_iff`, `LSeries.abscissaOfAbsConv_dilate`,
  `TauCeti.LSeries.abscissaOfConv_dilate`, `LSeries.logMul_dilate`, `LSeries_sub_smul_dilate`:
  analytic multiplication of $L(f, s)$ by $q^{-s}$, invariance of $\sigma_a(f)$ and $\sigma_c(f)$
  for $q \ne 0$, logarithmic multiplication rule, and finite Euler-factor modification
  $L(f - c f_{[q]}, s) = (1 - c q^{-s}) L(f, s)$.
- `TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff`,
  `TauCeti.LSeries.LSeriesHasSum_mul_natCast_cpow_neg_iff`,
  `TauCeti.LSeries.LSeriesConverges_mul_natCast_cpow_neg_iff`,
  `TauCeti.LSeries.abscissaOfAbsConv_mul_natCast_cpow_neg`,
  `TauCeti.LSeries.abscissaOfConv_mul_natCast_cpow_neg`,
  `TauCeti.LSeries.mul_natCast_cpow_neg_mul_natCast_cpow_neg`,
  `TauCeti.LSeries.convolution_mul_natCast_cpow_neg`: convergence equivalences, abscissa
  translation by $-\mathrm{Re}(z)$, composition off zero, and Dirichlet convolution distributivity
  under index-power twisting.
- `LSeries.dilate_two_one_ne_one`, `LSeries.one_sub_two_smul_dilate_two_one_apply`,
  `LSeries.LSeries_neg_one_pow_add_one`: concrete non-tautology and alternating Dirichlet series
  witnesses.
-/

@[expose] public section

open scoped Topology

/-! ### Multiplicative Index Dilation on Sequences -/

namespace LSeries

section Zero

variable {R : Type*} [Zero R]

/-- Multiplicative index dilation of a sequence `f : ℕ → R` by a modulus `q : ℕ`, supported on
positive multiples of `q`: `dilate q f n` equals `f (n / q)` when `n ≠ 0` and `q ∣ n`, and `0`
otherwise. -/
def dilate (q : ℕ) (f : ℕ → R) (n : ℕ) : R :=
  if n ≠ 0 ∧ q ∣ n then f (n / q) else 0

/-- Definitional unfolding of `LSeries.dilate`. -/
theorem dilate_def (q : ℕ) (f : ℕ → R) (n : ℕ) :
    dilate q f n = if n ≠ 0 ∧ q ∣ n then f (n / q) else 0 :=
  rfl

/-- Index dilation always vanishes at index `0`. -/
@[simp, grind =]
theorem dilate_zero_right (q : ℕ) (f : ℕ → R) : dilate q f 0 = 0 := by
  simp [dilate_def]

/-- Index dilation by modulus `0` is identically `0`. -/
@[simp, grind =]
theorem dilate_zero_left (f : ℕ → R) : dilate 0 f = 0 := by
  ext n
  simp [dilate_def]

/-- Pointwise evaluation of `dilate 0 f` at `n` yields `0`. -/
theorem dilate_zero_left_apply (f : ℕ → R) (n : ℕ) : dilate 0 f n = 0 := by
  simp

/-- When `q` does not divide `n`, `dilate q f n` vanishes. -/
theorem dilate_of_not_dvd {q n : ℕ} (h : ¬ q ∣ n) (f : ℕ → R) : dilate q f n = 0 :=
  ite_eq_right fun hn ↦ h hn.2

/-- At a nonzero multiple `n` of `q`, `dilate q f n` evaluates `f` at `n / q`. -/
theorem dilate_of_dvd {q n : ℕ} (hn : n ≠ 0) (h : q ∣ n) (f : ℕ → R) :
    dilate q f n = f (n / q) :=
  ite_eq_left ⟨hn, h⟩

/-- Index dilation depends only on the values of `f` away from index `0`. -/
theorem dilate_congr {q : ℕ} {f g : ℕ → R} (h : ∀ {n}, n ≠ 0 → f n = g n) :
    dilate q f = dilate q g := by
  ext n
  rw [dilate_def, dilate_def]
  split_ifs with hn
  · obtain ⟨hn0, k, rfl⟩ := hn
    have hq0 : q ≠ 0 := left_ne_zero_of_mul hn0
    have hk0 : k ≠ 0 := right_ne_zero_of_mul hn0
    rw [Nat.mul_div_right k (Nat.pos_of_ne_zero hq0)]
    exact h hk0
  · rfl

/-- Dilation by `1` agrees with `f` at every nonzero index `n`. -/
theorem dilate_one_apply {n : ℕ} (hn : n ≠ 0) (f : ℕ → R) : dilate 1 f n = f n := by
  rw [dilate_of_dvd hn (one_dvd n), Nat.div_one]

/-- Dilation by `1` fixes any sequence `f` satisfying `f 0 = 0`. -/
theorem dilate_one_of_map_zero {f : ℕ → R} (hf : f 0 = 0) : dilate 1 f = f := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf]
  · exact dilate_one_apply hn f

/-- For `q ≠ 0` and `m ≠ 0`, `dilate q f (q * m)` recovers `f m`. -/
theorem dilate_mul_apply {q m : ℕ} (hq : q ≠ 0) (hm : m ≠ 0) (f : ℕ → R) :
    dilate q f (q * m) = f m := by
  rw [dilate_of_dvd (mul_ne_zero hq hm) (dvd_mul_right q m),
    Nat.mul_div_right m (Nat.pos_of_ne_zero hq)]

/-- For `q ≠ 0` and a zero-normalized sequence `f` (`f 0 = 0`), `dilate q f (q * m) = f m` for all
`m : ℕ`. -/
theorem dilate_mul_apply_of_map_zero {q : ℕ} (hq : q ≠ 0) {f : ℕ → R} (hf : f 0 = 0) (m : ℕ) :
    dilate q f (q * m) = f m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hf]
  · exact dilate_mul_apply hq hm f

/-- Iterated index dilation composes multiplicatively:
`dilate r (dilate q f) = dilate (q * r) f`. -/
@[simp, grind =]
theorem dilate_dilate (q r : ℕ) (f : ℕ → R) : dilate r (dilate q f) = dilate (q * r) f := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hrn : r ∣ n
  · obtain ⟨k, rfl⟩ := hrn
    have hr0 : r ≠ 0 := left_ne_zero_of_mul hn
    have hk0 : k ≠ 0 := right_ne_zero_of_mul hn
    rw [dilate_mul_apply hr0 hk0]
    by_cases hqk : q ∣ k
    · have hqr : q * r ∣ r * k := mul_comm q r ▸ mul_dvd_mul_left r hqk
      rw [dilate_of_dvd hk0 hqk, dilate_of_dvd hn hqr, mul_comm q r,
        ← Nat.div_div_eq_div_mul, Nat.mul_div_right k (Nat.pos_of_ne_zero hr0)]
    · have hqr : ¬ q * r ∣ r * k := fun h ↦
        hqk ((mul_dvd_mul_iff_left hr0).mp (mul_comm q r ▸ h))
      rw [dilate_of_not_dvd hqk, dilate_of_not_dvd hqr]
  · have hqr : ¬ q * r ∣ n := fun h ↦ hrn (dvd_of_mul_left_dvd h)
    rw [dilate_of_not_dvd hrn, dilate_of_not_dvd hqr]

/-- Index dilation by a nonzero modulus `q` is injective on zero-normalized sequences. -/
theorem dilate_injective_of_map_zero {q : ℕ} (hq : q ≠ 0) {f g : ℕ → R}
    (hf : f 0 = 0) (hg : g 0 = 0) (h : dilate q f = dilate q g) : f = g := by
  ext m
  rw [← dilate_mul_apply_of_map_zero hq hf m, ← dilate_mul_apply_of_map_zero hq hg m, h]

/-- Dilating the zero sequence yields the zero sequence. -/
@[simp, grind =]
theorem dilate_zero (q : ℕ) : dilate q (0 : ℕ → R) = 0 := by
  ext n
  simp [dilate_def]

end Zero

section Linearity

/-- Index dilation distributes over pointwise addition. -/
@[simp]
theorem dilate_add {R : Type*} [AddZeroClass R] (q : ℕ) (f g : ℕ → R) :
    dilate q (f + g) = dilate q f + dilate q g := by
  ext n
  simp only [dilate_def, Pi.add_apply]
  split_ifs <;> simp

/-- Index dilation commutes with finite sums of sequences. -/
theorem dilate_sum {ι R : Type*} [AddCommMonoid R] (q : ℕ) (s : Finset ι) (f : ι → ℕ → R) :
    dilate q (∑ i ∈ s, f i) = ∑ i ∈ s, dilate q (f i) := by
  ext n
  simp only [dilate_def, Finset.sum_apply]
  split_ifs <;> simp

/-- Index dilation commutes with pointwise negation. -/
@[simp]
theorem dilate_neg {R : Type*} [NegZeroClass R] (q : ℕ) (f : ℕ → R) :
    dilate q (-f) = -dilate q f := by
  ext n
  simp only [dilate_def, Pi.neg_apply]
  split_ifs <;> simp

/-- Index dilation distributes over pointwise subtraction. -/
@[simp]
theorem dilate_sub {R : Type*} [SubNegZeroMonoid R] (q : ℕ) (f g : ℕ → R) :
    dilate q (f - g) = dilate q f - dilate q g := by
  ext n
  simp only [dilate_def, Pi.sub_apply]
  split_ifs <;> simp

/-- Index dilation commutes with pointwise scalar multiplication. -/
@[simp]
theorem dilate_smul {S R : Type*} [Zero R] [SMulZeroClass S R] (q : ℕ) (c : S) (f : ℕ → R) :
    dilate q (c • f) = c • dilate q f := by
  ext n
  simp only [dilate_def, Pi.smul_apply]
  split_ifs <;> simp

end Linearity

section Convolution

open scoped LSeries.notation

variable {R : Type*} [Semiring R]

/-- Dilating the convolution identity `1 : ArithmeticFunction R` by `q` yields the indicator of
`q` when `q ≠ 0` and `0` when `q = 0`. -/
theorem dilate_one_arith_apply (q n : ℕ) :
    dilate q (⇑(1 : ArithmeticFunction R)) n = if q ≠ 0 ∧ n = q then 1 else 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rcases eq_or_ne n q with rfl | hnq
  · simp [dilate_def, hq, Nat.div_self (Nat.pos_of_ne_zero hq)]
  · simp only [hnq, and_false, ↓reduceIte, dilate_def, ArithmeticFunction.one_apply]
    split_ifs with h1 h2
    · exact absurd (by rw [← Nat.mul_div_cancel' h1.2, h2, mul_one]) hnq
    · rfl
    · rfl

/-- Left Dirichlet convolution with the `q`-dilated identity equals `q`-dilation. -/
@[simp]
theorem dilate_one_arith_convolution (q : ℕ) (f : ℕ → R) :
    dilate q (⇑(1 : ArithmeticFunction R)) ⍟ f = dilate q f := by
  rcases eq_or_ne q 0 with rfl | hq
  · ext n
    simp [convolution_def]
  ext n
  rw [congrFun (convolution_def _ _) n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hqn : q ∣ n
  · rw [dilate_of_dvd hn hqn, Finset.sum_eq_single (q, n / q)]
    · simp [dilate_one_arith_apply, hq]
    · intro p hp hne
      have hp_eq : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hp1 : p.1 ≠ q := by
        rintro rfl
        apply hne
        ext
        · rfl
        · exact Nat.eq_div_of_mul_eq_right hq hp_eq
      simp [dilate_one_arith_apply, hp1]
    · intro hmem
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hqn, hn⟩) hmem
  · rw [dilate_of_not_dvd hqn]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp1 : p.1 ≠ q := by
      rintro rfl
      exact hqn ⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩
    simp [dilate_one_arith_apply, hp1]

/-- Right Dirichlet convolution with the `q`-dilated identity equals `q`-dilation. -/
@[simp]
theorem convolution_dilate_one_arith (q : ℕ) (f : ℕ → R) :
    f ⍟ dilate q (⇑(1 : ArithmeticFunction R)) = dilate q f := by
  rcases eq_or_ne q 0 with rfl | hq
  · ext n
    simp [convolution_def]
  ext n
  rw [congrFun (convolution_def _ _) n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hqn : q ∣ n
  · rw [dilate_of_dvd hn hqn, Finset.sum_eq_single (n / q, q)]
    · simp [dilate_one_arith_apply, hq]
    · intro p hp hne
      have hp_eq : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hp2 : p.2 ≠ q := by
        rintro rfl
        apply hne
        ext
        · exact Nat.eq_div_of_mul_eq_left hq hp_eq
        · rfl
      simp [dilate_one_arith_apply, hp2]
    · intro hmem
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hqn, hn⟩) hmem
  · rw [dilate_of_not_dvd hqn]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp2 : p.2 ≠ q := by
      rintro rfl
      exact hqn ⟨p.1, by rw [mul_comm, (Nat.mem_divisorsAntidiagonal.mp hp).1]⟩
    simp [dilate_one_arith_apply, hp2]

/-- Convolving the `q`-dilated and `r`-dilated convolution identities yields the `(q * r)`-dilated
convolution identity. -/
theorem dilate_one_arith_convolution_dilate_one_arith (q r : ℕ) :
    dilate q (⇑(1 : ArithmeticFunction R)) ⍟ dilate r (⇑(1 : ArithmeticFunction R)) =
      dilate (q * r) (⇑(1 : ArithmeticFunction R)) := by
  rw [dilate_one_arith_convolution, dilate_dilate, mul_comm r q]

/-- **Dirichlet convolution monomial law for index dilation**: convolving `dilate q f` with
`dilate r g` yields `dilate (q * r) (f ⍟ g)`. -/
theorem dilate_convolution_dilate (q r : ℕ) (f g : ℕ → R) :
    dilate q f ⍟ dilate r g = dilate (q * r) (f ⍟ g) := by
  let δq : ArithmeticFunction R := ⟨dilate q (⇑(1 : ArithmeticFunction R)), dilate_zero_right q _⟩
  let δr : ArithmeticFunction R := ⟨dilate r (⇑(1 : ArithmeticFunction R)), dilate_zero_right r _⟩
  have hfq : dilate q f = ⇑(δq * toArithmeticFunction f) := by
    rw [← ArithmeticFunction.coe_mul, ArithmeticFunction.coe_mk, dilate_one_arith_convolution]
    exact dilate_congr fun hn ↦ by simp [toArithmeticFunction, hn]
  have hgr : dilate r g = ⇑(toArithmeticFunction g * δr) := by
    rw [← ArithmeticFunction.coe_mul, ArithmeticFunction.coe_mk, convolution_dilate_one_arith]
    exact dilate_congr fun hn ↦ by simp [toArithmeticFunction, hn]
  rw [hfq, hgr, ArithmeticFunction.coe_mul, mul_assoc, ← mul_assoc (toArithmeticFunction f),
    ← ArithmeticFunction.coe_mul δq, ArithmeticFunction.coe_mk, dilate_one_arith_convolution,
    ← ArithmeticFunction.coe_mul _ δr, ArithmeticFunction.coe_mk, convolution_dilate_one_arith,
    dilate_dilate, mul_comm r q]
  rfl

end Convolution

section Delta

open scoped LSeries.notation

/-- Dilating `LSeries.delta` by `q` yields the indicator of `q` when `q ≠ 0` and `0` when
`q = 0`. -/
theorem dilate_delta_apply (q n : ℕ) :
    dilate q delta n = if q ≠ 0 ∧ n = q then 1 else 0 :=
  dilate_one_arith_apply (R := ℂ) q n

/-- Left Dirichlet convolution with `dilate q delta` equals `dilate q`. -/
@[simp]
theorem dilate_delta_convolution (q : ℕ) (f : ℕ → ℂ) :
    dilate q delta ⍟ f = dilate q f :=
  dilate_one_arith_convolution (R := ℂ) q f

/-- Right Dirichlet convolution with `dilate q delta` equals `dilate q`. -/
@[simp]
theorem convolution_dilate_delta (q : ℕ) (f : ℕ → ℂ) :
    f ⍟ dilate q delta = dilate q f :=
  convolution_dilate_one_arith (R := ℂ) q f

/-- Convolving `dilate q delta` with `dilate r delta` yields `dilate (q * r) delta`. -/
theorem dilate_delta_convolution_dilate_delta (q r : ℕ) :
    dilate q delta ⍟ dilate r delta = dilate (q * r) delta :=
  dilate_one_arith_convolution_dilate_one_arith (R := ℂ) q r

end Delta

end LSeries

/-! ### Multiplicative Index Dilation on Arithmetic Functions -/

namespace ArithmeticFunction

section Zero

variable {R : Type*} [Zero R]

/-- Multiplicative index dilation of an `R`-valued arithmetic function by a modulus `q : ℕ`. -/
def dilate (q : ℕ) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  ⟨LSeries.dilate q f, LSeries.dilate_zero_right q f⟩

/-- Definitional unfolding of `ArithmeticFunction.dilate`. -/
theorem dilate_def (q : ℕ) (f : ArithmeticFunction R) :
    dilate q f = ⟨LSeries.dilate q f, LSeries.dilate_zero_right q f⟩ :=
  rfl

/-- Coercing `ArithmeticFunction.dilate q f` to `ℕ → R` yields `LSeries.dilate q f`. -/
@[simp]
theorem coe_dilate (q : ℕ) (f : ArithmeticFunction R) :
    ⇑(dilate q f) = LSeries.dilate q f :=
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.dilate q f` agrees with `LSeries.dilate q f`. -/
@[grind =]
theorem dilate_apply (q : ℕ) (f : ArithmeticFunction R) (n : ℕ) :
    dilate q f n = LSeries.dilate q f n :=
  rfl

/-- Dilating any arithmetic function by `0` gives `0`. -/
@[simp]
theorem dilate_zero_left (f : ArithmeticFunction R) : dilate 0 f = 0 := by
  ext n
  simp

/-- Dilating the zero arithmetic function gives `0`. -/
@[simp]
theorem dilate_zero (q : ℕ) : dilate q (0 : ArithmeticFunction R) = 0 := by
  ext n
  simp

/-- Dilating any arithmetic function by `1` fixes it. -/
@[simp]
theorem dilate_one (f : ArithmeticFunction R) : dilate 1 f = f := by
  ext n
  exact congrFun (LSeries.dilate_one_of_map_zero f.map_zero) n

/-- Iterated dilation of arithmetic functions composes multiplicatively. -/
@[simp]
theorem dilate_dilate (q r : ℕ) (f : ArithmeticFunction R) :
    dilate r (dilate q f) = dilate (q * r) f := by
  ext n
  simp

/-- Dilation by a nonzero modulus `q` is injective on `ArithmeticFunction R`. -/
theorem dilate_injective {q : ℕ} (hq : q ≠ 0) :
    Function.Injective (dilate q : ArithmeticFunction R → ArithmeticFunction R) :=
  fun f g h ↦ coe_inj.mp <|
    LSeries.dilate_injective_of_map_zero hq f.map_zero g.map_zero (congrArg DFunLike.coe h)

end Zero

section Algebraic

/-- Index dilation on `ArithmeticFunction R` preserves addition. -/
@[simp]
theorem dilate_add {R : Type*} [AddMonoid R] (q : ℕ) (f g : ArithmeticFunction R) :
    dilate q (f + g) = dilate q f + dilate q g := by
  ext n
  simp

/-- Index dilation on `ArithmeticFunction R` commutes with negation. -/
@[simp]
theorem dilate_neg {R : Type*} [NegZeroClass R] (q : ℕ) (f : ArithmeticFunction R) :
    dilate q (-f) = -dilate q f := by
  ext n
  simp

/-- Index dilation on `ArithmeticFunction R` preserves subtraction. -/
@[simp]
theorem dilate_sub {R : Type*} [SubNegZeroMonoid R] (q : ℕ) (f g : ArithmeticFunction R) :
    dilate q (f - g) = dilate q f - dilate q g := by
  ext n
  simp

/-- Index dilation on `ArithmeticFunction R` commutes with scalar multiplication. -/
@[simp]
theorem dilate_smul {S R : Type*} [Zero R] [SMulZeroClass S R]
    (q : ℕ) (c : S) (f : ArithmeticFunction R) :
    dilate q (c • f) = c • dilate q f := by
  ext n
  simp [LSeries.dilate_def, apply_ite (c • ·)]

/-- Dirichlet multiplication of `q`-dilated and `r`-dilated arithmetic functions yields the
`(q * r)`-dilation of their Dirichlet product. -/
theorem dilate_mul_dilate {R : Type*} [Semiring R] (q r : ℕ) (f g : ArithmeticFunction R) :
    dilate q f * dilate r g = dilate (q * r) (f * g) := by
  ext n
  simpa only [← coe_mul, coe_dilate] using
    congrFun (LSeries.dilate_convolution_dilate q r f g) n

end Algebraic

end ArithmeticFunction

/-! ### Analytic Action of Index Dilation on Dirichlet Series and Abscissae -/

private lemma natCast_cpow_mul_cpow_neg {q : ℕ} (hq : q ≠ 0) (s w : ℂ) :
    (q : ℂ) ^ s * ((q : ℂ) ^ (-s) * w) = w := by
  rw [← mul_assoc, ← Complex.cpow_add s (-s) (Nat.cast_ne_zero.mpr hq),
    add_neg_cancel, Complex.cpow_zero, one_mul]

namespace LSeries

/-- Evaluating the Dirichlet term of `dilate q f` (`q ≠ 0`) at `q * m` multiplies `term f s m` by
`q ^ (-s)`. -/
theorem term_dilate_mul {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) (s : ℂ) (m : ℕ) :
    LSeries.term (LSeries.dilate q f) s (q * m) = (q : ℂ) ^ (-s) * LSeries.term f s m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [term_of_ne_zero (mul_ne_zero hq hm), term_of_ne_zero hm, dilate_mul_apply hq hm,
    Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
  ring

/-- When `q` does not divide `n`, the Dirichlet term of `dilate q f` at `n` vanishes. -/
theorem term_dilate_of_not_dvd {q n : ℕ} (h : ¬ q ∣ n) (f : ℕ → ℂ) (s : ℂ) :
    LSeries.term (LSeries.dilate q f) s n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact term_zero _ s
  · rw [term_of_ne_zero hn, dilate_of_not_dvd h, zero_div]

end LSeries

/-- For `q ≠ 0`, `LSeriesHasSum (LSeries.dilate q f) s (q ^ (-s) * L)` holds if and only if
`LSeriesHasSum f s L`. -/
theorem LSeriesHasSum_dilate_iff {q : ℕ} (hq : q ≠ 0) {f : ℕ → ℂ} {s L : ℂ} :
    LSeriesHasSum (LSeries.dilate q f) s ((q : ℂ) ^ (-s) * L) ↔ LSeriesHasSum f s L := by
  have hinj : Function.Injective (fun m : ℕ ↦ q * m) := mul_right_injective₀ hq
  have hsupp : ∀ n ∉ Set.range (fun m : ℕ ↦ q * m),
      LSeries.term (LSeries.dilate q f) s n = 0 := by
    intro n hn
    refine LSeries.term_dilate_of_not_dvd (fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩) f s
  change HasSum (LSeries.term (LSeries.dilate q f) s) ((q : ℂ) ^ (-s) * L) ↔
    HasSum (LSeries.term f s) L
  rw [← hinj.hasSum_iff hsupp]
  have hcomp : (LSeries.term (LSeries.dilate q f) s ∘ fun m ↦ q * m) =
      fun m ↦ (q : ℂ) ^ (-s) * LSeries.term f s m :=
    funext (LSeries.term_dilate_mul hq f s)
  rw [hcomp]
  exact hasSum_mul_left_iff (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hq)))

/-- If `f` has Dirichlet series sum `L` at `s`, then `dilate q f` (`q ≠ 0`) has Dirichlet series
sum `q ^ (-s) * L` at `s`. -/
theorem LSeriesHasSum.dilate {q : ℕ} (hq : q ≠ 0) {f : ℕ → ℂ} {s L : ℂ}
    (h : LSeriesHasSum f s L) :
    LSeriesHasSum (LSeries.dilate q f) s ((q : ℂ) ^ (-s) * L) :=
  (LSeriesHasSum_dilate_iff hq).mpr h

/-- For `q ≠ 0`, `LSeriesSummable (LSeries.dilate q f) s` holds if and only if
`LSeriesSummable f s`. -/
@[simp]
theorem LSeriesSummable_dilate_iff {q : ℕ} (hq : q ≠ 0) {f : ℕ → ℂ} {s : ℂ} :
    LSeriesSummable (LSeries.dilate q f) s ↔ LSeriesSummable f s := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.LSeriesHasSum.dilate hq).LSeriesSummable⟩
  have hsum := h.LSeriesHasSum
  rw [← natCast_cpow_mul_cpow_neg hq (-s) (LSeries (LSeries.dilate q f) s), neg_neg] at hsum
  exact ((LSeriesHasSum_dilate_iff hq).mp hsum).LSeriesSummable

/-- If `LSeries f` is summable at `s`, then `LSeries (LSeries.dilate q f)` (`q ≠ 0`) is summable at
`s`. -/
theorem LSeriesSummable.dilate {q : ℕ} (hq : q ≠ 0) {f : ℕ → ℂ} {s : ℂ}
    (h : LSeriesSummable f s) :
    LSeriesSummable (LSeries.dilate q f) s :=
  (LSeriesSummable_dilate_iff hq).mpr h

/-- **Multiplication of an L-series by a Dirichlet monomial**: for `q ≠ 0` and all `s : ℂ`,
`LSeries (LSeries.dilate q f) s = q ^ (-s) * LSeries f s`. -/
theorem LSeries_dilate {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) (s : ℂ) :
    LSeries (LSeries.dilate q f) s = (q : ℂ) ^ (-s) * LSeries f s := by
  by_cases hf : LSeriesSummable f s
  · exact (hf.LSeriesHasSum.dilate hq).LSeries_eq
  · rw [LSeries.eq_zero_of_not_LSeriesSummable _ _ (mt (LSeriesSummable_dilate_iff hq).mp hf),
      LSeries.eq_zero_of_not_LSeriesSummable _ _ hf, mul_zero]

namespace LSeries

/-- Exact reindexing identity for the partial sums of `LSeries.term (LSeries.dilate q f) s` below
`N` when `q ≠ 0`. -/
theorem sum_range_term_dilate {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, LSeries.term (LSeries.dilate q f) s n =
      (q : ℂ) ^ (-s) * ∑ m ∈ Finset.range ((N + q - 1) / q), LSeries.term f s m := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  have hlt_iff (m : ℕ) : m < (N + q - 1) / q ↔ q * m < N := by
    rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hq_pos]
    have hmul : (m + 1) * q = q * m + q := by ring
    omega
  let S := (Finset.range ((N + q - 1) / q)).image (fun m ↦ q * m)
  have hsub : S ⊆ Finset.range N := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr ((hlt_iff m).mp (Finset.mem_range.mp hm))
  have hzero : ∀ n ∈ Finset.range N, n ∉ S → term (dilate q f) s n = 0 := by
    intro n hn hnS
    refine term_dilate_of_not_dvd (fun ⟨m, hm⟩ ↦ hnS ?_) f s
    subst hm
    exact Finset.mem_image.mpr
      ⟨m, Finset.mem_range.mpr ((hlt_iff m).mpr (Finset.mem_range.mp hn)), rfl⟩
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (mul_right_injective₀ hq).injOn,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ term_dilate_mul hq f s m

/-- Equivalence of ordered partial-sum convergence for `dilate q f` (`q ≠ 0`) to `q ^ (-s) * L` and
ordered partial-sum convergence for `f` to `L`. -/
theorem tendsto_sum_term_dilate_iff {q : ℕ} (hq : q ≠ 0) {f : ℕ → ℂ} {s L : ℂ} :
    Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, LSeries.term (LSeries.dilate q f) s n)
      Filter.atTop (nhds ((q : ℂ) ^ (-s) * L)) ↔
    Filter.Tendsto (fun M ↦ ∑ m ∈ Finset.range M, LSeries.term f s m)
      Filter.atTop (nhds L) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  simp_rw [sum_range_term_dilate hq f s]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul_atTop : Filter.Tendsto (fun M : ℕ ↦ q * M) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun B ↦
        ⟨B, fun M hM ↦ le_trans hM (Nat.le_mul_of_pos_left M hq_pos)⟩
    have hdiv_eq (M : ℕ) : (q * M + q - 1) / q = M := by
      have h1 : q * M + q - 1 = (q - 1) + q * M := by omega
      rw [h1, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hcomp := (h.comp hmul_atTop).const_mul ((q : ℂ) ^ s)
    simpa only [Function.comp_def, hdiv_eq, natCast_cpow_mul_cpow_neg hq s] using hcomp
  · have hdiv_atTop : Filter.Tendsto (fun N : ℕ ↦ (N + q - 1) / q) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨q * M, fun N hN ↦ by
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : M * q = q * M := mul_comm M q
        omega⟩
    exact (h.comp hdiv_atTop).const_mul ((q : ℂ) ^ (-s))

end LSeries

/-- For `q ≠ 0`, `TauCeti.LSeriesConverges (LSeries.dilate q f) s` holds if and only if
`TauCeti.LSeriesConverges f s`. -/
@[simp]
theorem TauCeti.LSeriesConverges_dilate_iff {q : ℕ} (hq : q ≠ 0) {f : ℕ → ℂ} {s : ℂ} :
    TauCeti.LSeriesConverges (LSeries.dilate q f) s ↔ TauCeti.LSeriesConverges f s := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hW⟩
    refine ⟨(q : ℂ) ^ s * W, (LSeries.tendsto_sum_term_dilate_iff hq).mp ?_⟩
    have hEq : (q : ℂ) ^ (-s) * ((q : ℂ) ^ s * W) = W := by
      simpa using natCast_cpow_mul_cpow_neg hq (-s) W
    rwa [hEq]
  · rintro ⟨L, hL⟩
    exact ⟨(q : ℂ) ^ (-s) * L, (LSeries.tendsto_sum_term_dilate_iff hq).mpr hL⟩

/-- If `LSeries f` converges ordinarily at `s`, then `LSeries (LSeries.dilate q f)` (`q ≠ 0`)
converges ordinarily at `s`. -/
theorem TauCeti.LSeriesConverges.dilate {q : ℕ} (hq : q ≠ 0) {f : ℕ → ℂ} {s : ℂ}
    (h : TauCeti.LSeriesConverges f s) :
    TauCeti.LSeriesConverges (LSeries.dilate q f) s :=
  (TauCeti.LSeriesConverges_dilate_iff hq).mpr h

/-- The abscissa of absolute convergence is invariant under index dilation by `q ≠ 0`. -/
@[simp]
theorem LSeries.abscissaOfAbsConv_dilate {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) :
    LSeries.abscissaOfAbsConv (LSeries.dilate q f) = LSeries.abscissaOfAbsConv f := by
  apply le_antisymm <;>
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy ↦ ?_
  · exact (LSeriesSummable_dilate_iff hq).mpr
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hy))
  · exact (LSeriesSummable_dilate_iff hq).mp
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hy))

/-- The abscissa of ordinary convergence is invariant under index dilation by `q ≠ 0`. -/
@[simp]
theorem TauCeti.LSeries.abscissaOfConv_dilate {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) :
    TauCeti.LSeries.abscissaOfConv (LSeries.dilate q f) = TauCeti.LSeries.abscissaOfConv f := by
  apply le_antisymm <;>
    refine TauCeti.LSeries.abscissaOfConv_le_of_forall_lt_LSeriesConverges fun y hy ↦ ?_
  · exact (TauCeti.LSeriesConverges_dilate_iff hq).mpr
      (TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (by simpa using hy))
  · exact (TauCeti.LSeriesConverges_dilate_iff hq).mp
      (TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (by simpa using hy))

namespace LSeries

/-- Pointwise Leibniz-type identity for `LSeries.logMul` applied to `LSeries.dilate q f`. -/
theorem logMul_dilate_apply (q : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    LSeries.logMul (LSeries.dilate q f) n =
      Complex.log q * LSeries.dilate q f n + LSeries.dilate q (LSeries.logMul f) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [logMul]
  by_cases hqn : q ∣ n
  · obtain ⟨m, rfl⟩ := hqn
    have hq0 : q ≠ 0 := left_ne_zero_of_mul hn
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
    have hlog : Complex.log ((q * m : ℕ) : ℂ) = Complex.log q + Complex.log m := by
      rw [← Complex.natCast_log, ← Complex.natCast_log, ← Complex.natCast_log,
        Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hq0) (Nat.cast_ne_zero.mpr hm0),
        Complex.ofReal_add]
    rw [logMul, dilate_mul_apply hq0 hm0, dilate_mul_apply hq0 hm0, logMul, hlog, add_mul]
  · simp [logMul, dilate_of_not_dvd hqn]

/-- Sequence identity for `LSeries.logMul` applied to `LSeries.dilate q f`. -/
theorem logMul_dilate (q : ℕ) (f : ℕ → ℂ) :
    LSeries.logMul (LSeries.dilate q f) =
      Complex.log q • LSeries.dilate q f + LSeries.dilate q (LSeries.logMul f) :=
  funext (logMul_dilate_apply q f)

end LSeries

/-- Modifying `f` by subtracting `c • LSeries.dilate q f` (`q ≠ 0`) preserves summability of its
L-series. -/
theorem LSeriesSummable.sub_smul_dilate {q : ℕ} (hq : q ≠ 0) {f : ℕ → ℂ} {s : ℂ} (c : ℂ)
    (hf : LSeriesSummable f s) :
    LSeriesSummable (f - c • LSeries.dilate q f) s :=
  hf.sub ((hf.dilate hq).smul c)

/-- **Euler-factor modification via index dilation**: for `q ≠ 0`, if `LSeries f` is summable at
`s`, then `LSeries (f - c • LSeries.dilate q f) s = (1 - c * q ^ (-s)) * LSeries f s`. -/
theorem LSeries_sub_smul_dilate {q : ℕ} (hq : q ≠ 0) {f : ℕ → ℂ} {s : ℂ} (c : ℂ)
    (hf : LSeriesSummable f s) :
    LSeries (f - c • LSeries.dilate q f) s = (1 - c * (q : ℂ) ^ (-s)) * LSeries f s := by
  rw [LSeries_sub hf ((hf.dilate hq).smul c), LSeries_smul, LSeries_dilate hq]
  ring

/-! ### Convergence and Abscissa Translation under Index-Power Twisting -/

namespace TauCeti.LSeries

/-- Twisting the coefficients of `f` by `n ^ (-z)` translates `TauCeti.LSeriesConverges` from `s`
to `s + z`. -/
@[simp]
theorem LSeriesConverges_mul_natCast_cpow_neg_iff (f : ℕ → ℂ) (z s : ℂ) :
    TauCeti.LSeriesConverges (fun n ↦ f n * (n : ℂ) ^ (-z)) s ↔
      TauCeti.LSeriesConverges f (s + z) :=
  exists_congr fun _ ↦ by simp_rw [term_mul_natCast_cpow_neg]

/-- Index-power twisting composes additively at every nonzero index `n`. -/
theorem mul_natCast_cpow_neg_mul_natCast_cpow_neg {n : ℕ} (hn : n ≠ 0) (f : ℕ → ℂ) (z w : ℂ) :
    f n * (n : ℂ) ^ (-z) * (n : ℂ) ^ (-w) = f n * (n : ℂ) ^ (-(z + w)) := by
  rw [mul_assoc, ← Complex.cpow_add (-z) (-w) (Nat.cast_ne_zero.mpr hn), neg_add]

private lemma abscissaOfAbsConv_mul_natCast_cpow_neg_le (f : ℕ → ℂ) (z : ℂ) :
    _root_.LSeries.abscissaOfAbsConv (fun n ↦ f n * (n : ℂ) ^ (-z)) ≤
      _root_.LSeries.abscissaOfAbsConv f - z.re := by
  refine _root_.LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy ↦ ?_
  rw [TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff]
  refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
  simpa [Complex.add_re, EReal.coe_add] using
    (EReal.sub_lt_iff (.inl (EReal.coe_ne_bot z.re)) (.inl (EReal.coe_ne_top z.re))).mp hy

/-- Twisting `f` by `n ^ (-z)` translates the abscissa of absolute convergence by `-z.re`. -/
@[simp]
theorem abscissaOfAbsConv_mul_natCast_cpow_neg (f : ℕ → ℂ) (z : ℂ) :
    _root_.LSeries.abscissaOfAbsConv (fun n ↦ f n * (n : ℂ) ^ (-z)) =
      _root_.LSeries.abscissaOfAbsConv f - z.re := by
  refine le_antisymm (abscissaOfAbsConv_mul_natCast_cpow_neg_le f z) (EReal.sub_le_of_le_add ?_)
  have hback := abscissaOfAbsConv_mul_natCast_cpow_neg_le (fun n ↦ f n * (n : ℂ) ^ (-z)) (-z)
  have hcongr : _root_.LSeries.abscissaOfAbsConv
      (fun n ↦ f n * (n : ℂ) ^ (-z) * (n : ℂ) ^ (- -z)) =
      _root_.LSeries.abscissaOfAbsConv f :=
    _root_.LSeries.abscissaOfAbsConv_congr fun {n} hn ↦ by
      rw [mul_natCast_cpow_neg_mul_natCast_cpow_neg hn, add_neg_cancel, neg_zero,
        Complex.cpow_zero, mul_one]
  rw [hcongr, Complex.neg_re, EReal.coe_neg, sub_eq_add_neg, neg_neg] at hback
  exact hback

private lemma abscissaOfConv_mul_natCast_cpow_neg_le (f : ℕ → ℂ) (z : ℂ) :
    TauCeti.LSeries.abscissaOfConv (fun n ↦ f n * (n : ℂ) ^ (-z)) ≤
      TauCeti.LSeries.abscissaOfConv f - z.re := by
  refine TauCeti.LSeries.abscissaOfConv_le_of_forall_lt_LSeriesConverges fun y hy ↦ ?_
  rw [LSeriesConverges_mul_natCast_cpow_neg_iff]
  refine TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re ?_
  simpa [Complex.add_re, EReal.coe_add] using
    (EReal.sub_lt_iff (.inl (EReal.coe_ne_bot z.re)) (.inl (EReal.coe_ne_top z.re))).mp hy

/-- Twisting `f` by `n ^ (-z)` translates the abscissa of ordinary convergence by `-z.re`. -/
@[simp]
theorem abscissaOfConv_mul_natCast_cpow_neg (f : ℕ → ℂ) (z : ℂ) :
    TauCeti.LSeries.abscissaOfConv (fun n ↦ f n * (n : ℂ) ^ (-z)) =
      TauCeti.LSeries.abscissaOfConv f - z.re := by
  refine le_antisymm (abscissaOfConv_mul_natCast_cpow_neg_le f z) (EReal.sub_le_of_le_add ?_)
  have hback := abscissaOfConv_mul_natCast_cpow_neg_le (fun n ↦ f n * (n : ℂ) ^ (-z)) (-z)
  have hcongr : TauCeti.LSeries.abscissaOfConv
      (fun n ↦ f n * (n : ℂ) ^ (-z) * (n : ℂ) ^ (- -z)) =
      TauCeti.LSeries.abscissaOfConv f :=
    TauCeti.LSeries.abscissaOfConv_congr fun {n} hn ↦ by
      rw [mul_natCast_cpow_neg_mul_natCast_cpow_neg hn, add_neg_cancel, neg_zero,
        Complex.cpow_zero, mul_one]
  rw [hcongr, Complex.neg_re, EReal.coe_neg, sub_eq_add_neg, neg_neg] at hback
  exact hback

open scoped LSeries.notation in
/-- Index-power twisting distributes over Dirichlet convolution. -/
theorem convolution_mul_natCast_cpow_neg (f g : ℕ → ℂ) (z : ℂ) :
    (fun n ↦ (f ⍟ g) n * (n : ℂ) ^ (-z)) =
      (fun n ↦ f n * (n : ℂ) ^ (-z)) ⍟ (fun n ↦ g n * (n : ℂ) ^ (-z)) := by
  ext n
  rw [_root_.LSeries.convolution_def, _root_.LSeries.convolution_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  ring

end TauCeti.LSeries

/-! ### Concrete Non-Tautology and Alternating Zeta Witnesses -/

namespace LSeries

/-- Index dilation by `2` does not fix the constant sequence `1 : ℕ → ℂ`. -/
theorem dilate_two_one_ne_one : LSeries.dilate 2 (1 : ℕ → ℂ) ≠ 1 := by
  intro h
  have h1 := congrFun h 1
  rw [dilate_of_not_dvd (by decide) (1 : ℕ → ℂ), Pi.one_apply] at h1
  exact zero_ne_one h1

/-- Subtracting twice the `2`-dilation of `1 : ℕ → ℂ` from `1` produces the alternating signs
`(-1) ^ (n + 1)` at every nonzero index `n`. -/
theorem one_sub_two_smul_dilate_two_one_apply {n : ℕ} (hn : n ≠ 0) :
    (1 - (2 : ℂ) • LSeries.dilate 2 (1 : ℕ → ℂ)) n = (-1 : ℂ) ^ (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : 2 ∣ k + k := ⟨k, by omega⟩
    have hodd : Odd (k + k + 1) := ⟨k, by ring⟩
    rw [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, dilate_of_dvd hn h2, Pi.one_apply,
      smul_eq_mul, mul_one, hodd.neg_one_pow]
    ring
  · have h2 : ¬ 2 ∣ 2 * k + 1 := by omega
    have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    rw [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, dilate_of_not_dvd h2, smul_zero, sub_zero,
      heven.neg_one_pow]

/-- On the open half-plane `1 < s.re`, the alternating Dirichlet series
`LSeries (fun n ↦ (-1) ^ (n + 1)) s` equals `(1 - 2 ^ (1 - s)) * LSeries 1 s`. -/
theorem LSeries_neg_one_pow_add_one {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (-1 : ℂ) ^ (n + 1)) s = (1 - (2 : ℂ) ^ (1 - s)) * LSeries 1 s := by
  have h1 : LSeriesSummable (1 : ℕ → ℂ) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ ↦ by simp) hs
  rw [← LSeries_congr (fun {n} hn ↦ one_sub_two_smul_dilate_two_one_apply hn) s,
    LSeries_sub_smul_dilate (by decide : (2 : ℕ) ≠ 0) (2 : ℂ) h1]
  have hpow : (2 : ℂ) * ((2 : ℕ) : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    rw [Nat.cast_ofNat, sub_eq_add_neg, Complex.cpow_add 1 (-s) two_ne_zero, Complex.cpow_one]
  rw [hpow]

end LSeries
