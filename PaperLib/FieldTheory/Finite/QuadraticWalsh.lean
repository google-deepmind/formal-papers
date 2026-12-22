module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Relative Trace, Walsh Transforms, and Quadratic Trace Walsh Squares

This module develops explicit polynomial relative traces over finite-characteristic semirings,
complex Walsh transforms and additive-character fiber counting over finite fields, and the
Helleseth–Kholosha (2006) formula for the squared Walsh modulus of quadratic trace forms over
even-degree finite-field extensions:

1. **Relative trace and quadratic conjugation** (`FiniteField.relTrace`, `FiniteField.quadConj`):
   explicit sum $\mathrm{Tr}_m^n(x) = \sum_{i = 0}^{n / m - 1} x^{p^{m i}}$, algebraic laws,
   transitivity, membership in `IntermediateField.frobeniusPow (ZMod p) K m`, and coincidence with
   `Algebra.trace (ZMod p) K` at `m = 1`.
2. **Walsh transforms and character fiber counting** (`FiniteField.walshTransform`,
   `FiniteField.card_fiber_eq_inv_card_mul_sum_stdAddChar`): complex Walsh transforms on finite
   fields over `ZMod p`, binary reality in characteristic $2$, and additive-character solution
   counting via `AddChar.FiniteField.stdAddChar`.
3. **Quadratic trace Walsh squares** (`FiniteField.quadTraceForm`, `FiniteField.quadLinearized`,
   `FiniteField.quadLinearizedLinearMap`, `FiniteField.normSq_walshTransform_quadTrace`): exact
   $p^{2 m + \ell}$ vs. $0$ formula for $|\mathcal{W}_f(v)|^2$ over fields of cardinality $p^{2 m}$.

## Main declarations

* `FiniteField.relTrace`, `FiniteField.relTrace_def`, `FiniteField.relTrace_self`,
  `FiniteField.relTrace_two_mul`, `FiniteField.relTrace_three_mul`, `FiniteField.relTrace_zero`,
  `FiniteField.relTrace_add`, `FiniteField.relTrace_neg`, `FiniteField.relTrace_sub`,
  `FiniteField.relTrace_pow_char_pow`, `FiniteField.relTrace_mul_of_pow_eq`,
  `FiniteField.relTrace_relTrace`, `FiniteField.mem_frobeniusPow_zmod_iff`,
  `FiniteField.relTrace_mem_frobeniusPow`, `FiniteField.relTrace_one_eq_algebraMap_trace`,
  `FiniteField.quadConj`, `FiniteField.quadConj_def`, `FiniteField.quadConj_apply`
* `FiniteField.walshTransform`, `FiniteField.walshTransform_def`,
  `FiniteField.stdAddChar_zmod_two_eq_ite`, `FiniteField.walshTransform_conj_charTwo`,
  `FiniteField.card_fiber_eq_inv_card_mul_sum_stdAddChar`
* `FiniteField.quadTraceForm`, `FiniteField.quadTraceForm_def`, `FiniteField.quadLinearized`,
  `FiniteField.quadLinearized_def`, `FiniteField.quadLinearizedLinearMap`,
  `FiniteField.quadLinearizedLinearMap_apply`,
  `FiniteField.normSq_walshTransform_quadTrace_general`,
  `FiniteField.normSq_walshTransform_quadTrace`

## References

* Kirpa Garg, Sartaj Ul Hasan, Pantelimon Stanica, *The differential properties of certain
  permutation polynomials over finite fields*, arXiv:2310.20205 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators
open Finset

namespace FiniteField

/-! ### 1. Explicit Relative Trace, Frobenius Subfields, and Quadratic Conjugation -/

section RelativeTrace

/-- Explicit polynomial relative trace $\mathrm{Tr}_m^n(x) = \sum_{i = 0}^{n / m - 1}
x^{p^{m i}}$ over a semiring, corresponding to the trace polynomial from $\mathbb{F}_{p^n}$
to $\mathbb{F}_{p^m}$ whenever $m \mid n$ and $m > 0$. -/
def relTrace {R : Type*} [Semiring R] (p m n : ℕ) (x : R) : R :=
  ∑ i ∈ Finset.range (n / m), x ^ (p ^ (m * i))

/-- Definitional equation for `FiniteField.relTrace`. -/
theorem relTrace_def {R : Type*} [Semiring R] (p m n : ℕ) (x : R) :
    relTrace p m n x = ∑ i ∈ Finset.range (n / m), x ^ (p ^ (m * i)) := by
  rfl

/-- Relative trace at equal degrees $n = m > 0$ reduces to the identity. -/
@[simp]
theorem relTrace_self {R : Type*} [Semiring R] (p : ℕ) {m : ℕ} (hm : 0 < m) (x : R) :
    relTrace p m m x = x := by
  simp [relTrace_def, Nat.div_self hm]

/-- Relative trace for degree ratio $2$ expands as $x + x^{p^m}$. -/
theorem relTrace_two_mul {R : Type*} [Semiring R] (p : ℕ) {m : ℕ} (hm : 0 < m) (x : R) :
    relTrace p m (2 * m) x = x + x ^ (p ^ m) := by
  have hdiv : 2 * m / m = 2 := by
    rw [mul_comm, Nat.mul_div_cancel_left 2 hm]
  rw [relTrace_def, hdiv, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Relative trace for degree ratio $3$ expands as $x + x^{p^m} + x^{p^{2 m}}$. -/
theorem relTrace_three_mul {R : Type*} [Semiring R] (p : ℕ) {m : ℕ} (hm : 0 < m) (x : R) :
    relTrace p m (3 * m) x = x + x ^ (p ^ m) + x ^ (p ^ (2 * m)) := by
  have hdiv : 3 * m / m = 3 := by
    rw [mul_comm, Nat.mul_div_cancel_left 3 hm]
  rw [relTrace_def, hdiv, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [mul_comm m 2]

/-- Relative trace vanishes at $0$ for any $p \neq 0$. -/
@[simp]
theorem relTrace_zero {R : Type*} [Semiring R] {p : ℕ} (hp : p ≠ 0) (m n : ℕ) :
    relTrace p m n (0 : R) = 0 := by
  rw [relTrace_def]
  refine Finset.sum_eq_zero fun i _ ↦ zero_pow (pow_ne_zero _ hp)

/-- Relative trace is additive over any commutative semiring of prime characteristic $p$. -/
theorem relTrace_add {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m n : ℕ) (x y : R) :
    relTrace p m n (x + y) = relTrace p m n x + relTrace p m n y := by
  let _ : ExpChar R p := ExpChar.prime (Fact.out : p.Prime)
  simp only [relTrace_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact add_pow_expChar_pow x y p (m * i)

/-- Relative trace preserves negation over a commutative ring of prime characteristic $p$. -/
theorem relTrace_neg {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m n : ℕ) (x : R) :
    relTrace p m n (-x) = -relTrace p m n x := by
  have h := relTrace_add p m n x (-x)
  rw [add_neg_cancel, relTrace_zero (Fact.out : p.Prime).ne_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Relative trace preserves subtraction over a commutative ring of prime characteristic $p$. -/
theorem relTrace_sub {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m n : ℕ) (x y : R) :
    relTrace p m n (x - y) = relTrace p m n x - relTrace p m n y := by
  rw [sub_eq_add_neg, relTrace_add, relTrace_neg, ← sub_eq_add_neg]

/-- Relative trace commutes with $p^k$-th power Frobenius endomorphisms in characteristic $p$. -/
theorem relTrace_pow_char_pow {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m n k : ℕ) (x : R) :
    (relTrace p m n x) ^ (p ^ k) = relTrace p m n (x ^ (p ^ k)) := by
  let _ : ExpChar R p := ExpChar.prime (Fact.out : p.Prime)
  rw [relTrace_def, relTrace_def, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← pow_mul, mul_comm (p ^ (m * i)) (p ^ k)]

/-- Relative trace is linear with respect to scalars fixed by $c \mapsto c^{p^m}$. -/
theorem relTrace_mul_of_pow_eq {R : Type*} [CommSemiring R] (p m n : ℕ) {c : R}
    (hc : c ^ (p ^ m) = c) (x : R) :
    relTrace p m n (c * x) = c * relTrace p m n x := by
  have hci : ∀ i : ℕ, c ^ (p ^ (m * i)) = c := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [mul_add, mul_one, pow_add, pow_mul, ih, hc]
  rw [relTrace_def, relTrace_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, hci i]

/-- Transitivity of `relTrace`: $\mathrm{Tr}_d^m(\mathrm{Tr}_m^n(x)) = \mathrm{Tr}_d^n(x)$ whenever
$d \mid m$, $m \mid n$, and $0 < d, m$. -/
theorem relTrace_relTrace {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {d m n : ℕ} (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) (hmn : m ∣ n) (x : R) :
    relTrace p d m (relTrace p m n x) = relTrace p d n x := by
  let _ : ExpChar R p := ExpChar.prime (Fact.out : p.Prime)
  rcases hdm with ⟨r, rfl⟩
  rcases hmn with ⟨s, rfl⟩
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hm
  have hdiv1 : d * r / d = r := Nat.mul_div_cancel_left r hd
  have hdiv2 : d * r * s / (d * r) = s := Nat.mul_div_cancel_left s hm
  have hdiv3 : d * r * s / d = r * s := by
    rw [mul_assoc]
    exact Nat.mul_div_cancel_left (r * s) hd
  rw [relTrace_def, relTrace_def, relTrace_def, hdiv1, hdiv2, hdiv3]
  simp_rw [sum_pow_char_pow]
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_nbij (fun q : ℕ × ℕ ↦ r * q.1 + q.2) ?_ ?_ ?_ ?_
  · intro ⟨j, i⟩ hji
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hji
    rw [Finset.mem_range]
    nlinarith
  · intro ⟨j₁, i₁⟩ h₁ ⟨j₂, i₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h₁ h₂
    have hj : j₁ = j₂ := by
      have hdiv_eq := congrArg (· / r) heq
      rwa [Nat.mul_add_div hr, Nat.mul_add_div hr, Nat.div_eq_of_lt h₁.2,
        Nat.div_eq_of_lt h₂.2, add_zero, add_zero] at hdiv_eq
    subst hj
    exact Prod.ext rfl (Nat.add_left_cancel heq)
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨(k / r, k % r), ?_, Nat.div_add_mod k r⟩
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨(Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hk), Nat.mod_lt k hr⟩
  · intro ⟨j, i⟩ _
    dsimp only
    rw [← pow_mul, ← pow_add, mul_add, mul_assoc]

/-- Membership characterization for the degree-$m$ Frobenius-power intermediate field
$\mathbb{F}_{p^m} \subseteq K$ over $\mathrm{ZMod}\,p$. -/
@[grind =]
theorem mem_frobeniusPow_zmod_iff {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] {m : ℕ} {x : K} :
    x ∈ IntermediateField.frobeniusPow (ZMod p) K m ↔ x ^ (p ^ m) = x := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]

/-- In a field $K$ of cardinality $p^n$ ($m \mid n$, $0 < m$), `relTrace p m n x` lies in the
intermediate subfield $\mathbb{F}_{p^m} = \mathrm{frobeniusPow}\,(\mathrm{ZMod}\,p)\,K\,m$. -/
theorem relTrace_mem_frobeniusPow {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] {m n : ℕ} (hm : 0 < m) (hmn : m ∣ n)
    (hcard : Nat.card K = p ^ n) (x : K) :
    relTrace p m n x ∈ IntermediateField.frobeniusPow (ZMod p) K m := by
  rw [mem_frobeniusPow_zmod_iff]
  rcases hmn with ⟨k, rfl⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [relTrace_def, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)]
  · have hdiv : m * k / m = k := Nat.mul_div_cancel_left k hm
    rw [relTrace_pow_char_pow, relTrace_def, relTrace_def, hdiv]
    have hx_card : x ^ (p ^ (m * k)) = x := by
      let _ := Fintype.ofFinite K
      rw [← hcard, Nat.card_eq_fintype_card]
      exact pow_card x
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)).symm
    rw [hk_eq, Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : (x ^ p ^ m) ^ p ^ (m * (k - 1)) = x := by
      have hexp : m + m * (k - 1) = m * ((k - 1) + 1) := by ring
      rw [← pow_mul, ← pow_add, hexp, ← hk_eq, hx_card]
    have hrest : ∑ i ∈ Finset.range (k - 1), (x ^ p ^ m) ^ p ^ (m * i) =
        ∑ i ∈ Finset.range (k - 1), x ^ p ^ (m * (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, ← pow_add, mul_add, mul_one, add_comm]
    rw [hlast, hrest, mul_zero, pow_zero, pow_one, add_comm]

/-- Agreement of `relTrace p 1 n` with `Algebra.trace (ZMod p) K` on any finite field $K$ of
characteristic $p$ and degree $n = [K : \mathrm{ZMod}\,p]$. -/
theorem relTrace_one_eq_algebraMap_trace {K : Type*} [Field K] [Finite K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] {n : ℕ} (hn : Module.finrank (ZMod p) K = n) (x : K) :
    relTrace p 1 n x = algebraMap (ZMod p) K (Algebra.trace (ZMod p) K x) := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [algebraMap_trace_eq_sum_pow, hn, Nat.card_zmod, relTrace_def, Nat.div_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_mul]

/-- Quadratic $p^m$-Frobenius conjugate $x \mapsto x^{p^m}$ over a monoid. -/
def quadConj {R : Type*} [Monoid R] (p m : ℕ) (x : R) : R :=
  x ^ (p ^ m)

/-- Definitional equation for `FiniteField.quadConj`. -/
theorem quadConj_def {R : Type*} [Monoid R] (p m : ℕ) (x : R) :
    quadConj p m x = x ^ (p ^ m) := by
  rfl

/-- Evaluation rule for `FiniteField.quadConj`. -/
@[simp, grind =]
theorem quadConj_apply {R : Type*} [Monoid R] (p m : ℕ) (x : R) :
    quadConj p m x = x ^ (p ^ m) := by
  rfl

end RelativeTrace

/-! ### 2. Walsh Transform and Additive-Character Solution Counting -/

section WalshAndCharCounting

/-- The complex Walsh transform $\mathcal{W}_f(v) = \sum_{x \in K} \omega^{f(x) - \mathrm{Tr}(v x)}$
of a function $f : K \to \mathrm{ZMod}\,p$ on a finite field $K$ over $\mathrm{ZMod}\,p$, where
$\omega = e^{2\pi i / p}$ (`ZMod.stdAddChar`). -/
noncomputable def walshTransform {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] (f : K → ZMod p) (v : K) : ℂ :=
  let _ := Fintype.ofFinite K
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ∑ x : K, ZMod.stdAddChar (f x - Algebra.trace (ZMod p) K (v * x))

/-- Definitional equation for `FiniteField.walshTransform`. -/
theorem walshTransform_def {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [NeZero p]
    [Algebra (ZMod p) K] (f : K → ZMod p) (v : K) :
    walshTransform f v = ∑ x : K, ZMod.stdAddChar (f x - Algebra.trace (ZMod p) K (v * x)) := by
  dsimp only [walshTransform]
  congr!

/-- In characteristic $2$, `ZMod.stdAddChar (x : ZMod 2)` equals `1` at `0` and `-1` at `1`. -/
theorem stdAddChar_zmod_two_eq_ite (x : ZMod 2) :
    ZMod.stdAddChar x = if x = 0 then (1 : ℂ) else -1 := by
  fin_cases x
  · change ZMod.stdAddChar (0 : ZMod 2) = if (0 : ZMod 2) = 0 then (1 : ℂ) else -1
    rw [AddChar.map_zero_eq_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · change ZMod.stdAddChar (1 : ZMod 2) = if (1 : ZMod 2) = 0 then (1 : ℂ) else -1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
    have hprim := ZMod.isPrimitive_stdAddChar 2
    have hne : (ZMod.stdAddChar : AddChar (ZMod 2) ℂ) ≠ 1 := by
      simpa only [AddChar.mulShift_one] using hprim one_ne_zero
    have hsum : ∑ y : ZMod 2, ZMod.stdAddChar y = 0 := AddChar.sum_eq_zero_of_ne_one hne
    have h2 : (∑ y : ZMod 2, ZMod.stdAddChar y) =
        ZMod.stdAddChar (0 : ZMod 2) + ZMod.stdAddChar (1 : ZMod 2) := by
      have heq : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [heq, Finset.sum_pair zero_ne_one]
    rw [h2, AddChar.map_zero_eq_one] at hsum
    exact eq_neg_of_add_eq_zero_right hsum

/-- Every value of `walshTransform` for $p = 2$ equals its own complex conjugate (is real in `ℂ`),
so `Complex.normSq (walshTransform f v) = (walshTransform f v) ^ 2` in `ℂ`. -/
theorem walshTransform_conj_charTwo {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (f : K → ZMod 2) (v : K) :
    star (walshTransform f v) = walshTransform f v := by
  let _ := Fintype.ofFinite K
  rw [walshTransform_def, RCLike.star_def, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpos : 0 < ringChar (ZMod 2) := by
    rw [ZMod.ringChar_zmod_n]
    exact zero_lt_two
  rw [AddChar.starComp_apply hpos, AddChar.inv_apply, CharTwo.neg_eq]

/-- Over a finite field $K$ and any finite index type $\iota$, the number of solutions
$x \in \iota \to K$ to $F(x) = b$ equals $\frac{1}{|K|} \sum_{x} \sum_{\beta \in K}
\chi_1(\beta(F(x) - b))$, where $\chi_1$ is the canonical additive character
`AddChar.FiniteField.stdAddChar K`. -/
theorem card_fiber_eq_inv_card_mul_sum_stdAddChar {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    [DecidableEq ι] (F : (ι → K) → K) (b : K) :
    (Nat.card {x : ι → K // F x = b} : ℂ) =
      (Fintype.card K : ℂ)⁻¹ *
        ∑ x : ι → K, ∑ β : K, AddChar.FiniteField.stdAddChar K (β * (F x - b)) := by
  classical
  have hK_pos : 0 < Fintype.card K := Fintype.card_pos
  have hK_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  have hprim := AddChar.FiniteField.isPrimitive_stdAddChar K
  have hinner : ∀ x : ι → K,
      ∑ β : K, AddChar.FiniteField.stdAddChar K (β * (F x - b)) =
        (if F x = b then (1 : ℂ) else 0) * (Fintype.card K : ℂ) := by
    intro x
    by_cases hxb : F x = b
    · simp [hxb]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxb), zero_mul]
      have hne : F x - b ≠ 0 := sub_ne_zero.mpr hxb
      have hshift : (AddChar.FiniteField.stdAddChar K).mulShift (F x - b) ≠ 1 := hprim hne
      have hsum := AddChar.sum_eq_zero_of_ne_one hshift
      simpa only [AddChar.mulShift_apply, mul_comm (F x - b)] using hsum
  simp_rw [hinner]
  rw [← Finset.sum_mul, Finset.sum_boole, mul_comm _ (Fintype.card K : ℂ), ← mul_assoc,
    inv_mul_cancel₀ hK_ne, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter fun x : ι → K ↦ F x = b)
      (fun x ↦ Finset.mem_filter_univ x)]

end WalshAndCharCounting

/-! ### 3. Quadratic Trace Walsh Squares (Helleseth–Kholosha) -/

section QuadraticWalsh

/-- The quadratic trace function
$f(x) = \mathrm{Tr}_{K / \mathbb{F}_p}\!\left(\sum_{i = 0}^m a_i x^{p^i + 1}\right)$ over an
extension $K / \mathrm{ZMod}\,p$. -/
noncomputable def quadTraceForm {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] (m : ℕ) (a : ℕ → K) (x : K) : ZMod p :=
  Algebra.trace (ZMod p) K (∑ i ∈ Finset.range (m + 1), a i * x ^ (p ^ i + 1))

/-- Definitional equation for `FiniteField.quadTraceForm`. -/
theorem quadTraceForm_def {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] (m : ℕ) (a : ℕ → K) (x : K) :
    quadTraceForm m a x =
      Algebra.trace (ZMod p) K (∑ i ∈ Finset.range (m + 1), a i * x ^ (p ^ i + 1)) := by
  rfl

/-- The associated $\mathbb{F}_p$-linearized operator
$L(x) = \sum_{i = 0}^m \left(a_i x^{p^i} + (a_i x)^{p^{2 m - i}}\right)$ over an extension $K$
of degree $2 m$ over $\mathrm{ZMod}\,p$. -/
def quadLinearized {K : Type*} [CommSemiring K] (p m : ℕ) (a : ℕ → K) (x : K) : K :=
  ∑ i ∈ Finset.range (m + 1), (a i * x ^ (p ^ i) + (a i * x) ^ (p ^ (2 * m - i)))

/-- Definitional equation for `FiniteField.quadLinearized`. -/
theorem quadLinearized_def {K : Type*} [CommSemiring K] (p m : ℕ) (a : ℕ → K) (x : K) :
    quadLinearized p m a x =
      ∑ i ∈ Finset.range (m + 1), (a i * x ^ (p ^ i) + (a i * x) ^ (p ^ (2 * m - i))) := by
  rfl

/-- Bundled $\mathrm{ZMod}\,p$-linear map for `quadLinearized p m a`, whose kernel
`LinearMap.ker (quadLinearizedLinearMap p m a)` is the $\mathbb{F}_p$-subspace $\mathrm{Ker}(L)$
controlling the squared Walsh modulus of `quadTraceForm`. -/
def quadLinearizedLinearMap {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (m : ℕ) (a : ℕ → K) : K →ₗ[ZMod p] K where
  toFun := quadLinearized p m a
  map_add' x y := by
    let _ : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
    simp only [quadLinearized_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (x + y) ^ (p ^ i) = x ^ (p ^ i) + y ^ (p ^ i) := add_pow_expChar_pow x y p i
    have h2 : (a i * (x + y)) ^ (p ^ (2 * m - i)) =
        (a i * x) ^ (p ^ (2 * m - i)) + (a i * y) ^ (p ^ (2 * m - i)) := by
      rw [mul_add]
      exact add_pow_expChar_pow (a i * x) (a i * y) p (2 * m - i)
    rw [h1, h2]
    ring
  map_smul' c x := by
    have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have hc : ∀ k : ℕ, (algebraMap (ZMod p) K c) ^ (p ^ k) = algebraMap (ZMod p) K c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_add, pow_one, pow_mul, ih, ← map_pow]
        congr 1
        have hcard : Fintype.card (ZMod p) = p := ZMod.card p
        have hpow := pow_card c
        rwa [hcard] at hpow
    simp only [RingHom.id_apply, Algebra.smul_def, quadLinearized_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm2 : (a i * (algebraMap (ZMod p) K c * x)) ^ (p ^ (2 * m - i)) =
        algebraMap (ZMod p) K c * (a i * x) ^ (p ^ (2 * m - i)) := by
      have hm : a i * (algebraMap (ZMod p) K c * x) = algebraMap (ZMod p) K c * (a i * x) := by
        ring
      rw [hm, mul_pow, hc (2 * m - i)]
    rw [mul_pow, hc i, hterm2]
    ring

/-- Evaluation rule for `FiniteField.quadLinearizedLinearMap`. -/
@[simp, grind =]
theorem quadLinearizedLinearMap_apply {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (m : ℕ) (a : ℕ → K) (x : K) :
    quadLinearizedLinearMap p m a x = quadLinearized p m a x := by
  rfl

private lemma trace_zmod_pow_char_pow {K : Type*} [Field K] [Finite K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] (u : K) (k : ℕ) :
    Algebra.trace (ZMod p) K (u ^ (p ^ k)) = Algebra.trace (ZMod p) K u := by
  let _ := Fintype.ofFinite K
  let _ : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply FaithfulSMul.algebraMap_injective (ZMod p) K
  have htr : ∀ w : K, algebraMap (ZMod p) K (Algebra.trace (ZMod p) K w) =
      ∑ i ∈ Finset.range (Module.finrank (ZMod p) K), w ^ p ^ i := by
    intro w
    rw [algebraMap_trace_eq_sum_pow, Nat.card_zmod]
  rw [htr, htr]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (∑ i ∈ Finset.range (Module.finrank (ZMod p) K),
          (u ^ p ^ (k + 1)) ^ p ^ i) =
        (∑ i ∈ Finset.range (Module.finrank (ZMod p) K), (u ^ p ^ k) ^ p ^ i) ^ p := by
      rw [sum_pow_char]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      rw [pow_add, pow_one]
      ring
    have hpow_tr : (Algebra.trace (ZMod p) K u) ^ p = Algebra.trace (ZMod p) K u := by
      have hcard : Fintype.card (ZMod p) = p := ZMod.card p
      have hpow := pow_card (Algebra.trace (ZMod p) K u)
      rwa [hcard] at hpow
    rw [hstep, ih, ← htr u, ← map_pow, hpow_tr]

private lemma trace_polar_quadTraceForm {K : Type*} [Field K] [Finite K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] {m : ℕ} (hcard : Nat.card K = p ^ (2 * m))
    (a : ℕ → K) (y z : K) :
    quadTraceForm (p := p) m a (y + z) - quadTraceForm (p := p) m a y -
        quadTraceForm (p := p) m a z =
      Algebra.trace (ZMod p) K (y * quadLinearized p m a z) := by
  let _ := Fintype.ofFinite K
  let _ : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hy_card : y ^ (p ^ (2 * m)) = y := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact pow_card y
  have hbilin : ∑ i ∈ Finset.range (m + 1),
      a i * ((y + z) ^ (p ^ i + 1) - y ^ (p ^ i + 1) - z ^ (p ^ i + 1)) =
      ∑ i ∈ Finset.range (m + 1), (a i * y * z ^ (p ^ i) + a i * z * y ^ (p ^ i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add, pow_one, add_pow_expChar_pow, pow_add, pow_one, pow_add, pow_one]
    ring
  rw [quadTraceForm_def, quadTraceForm_def, quadTraceForm_def, ← map_sub, ← map_sub,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hdiff : (∑ i ∈ Finset.range (m + 1),
        (a i * (y + z) ^ (p ^ i + 1) - a i * y ^ (p ^ i + 1) - a i * z ^ (p ^ i + 1))) =
      ∑ i ∈ Finset.range (m + 1), (a i * y * z ^ (p ^ i) + a i * z * y ^ (p ^ i)) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ by ring) hbilin
  rw [hdiff, quadLinearized_def, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  have hi2m : i ≤ 2 * m := by omega
  have h1 : a i * y * z ^ (p ^ i) = y * (a i * z ^ (p ^ i)) := by ring
  have h2 : Algebra.trace (ZMod p) K (a i * z * y ^ (p ^ i)) =
      Algebra.trace (ZMod p) K (y * (a i * z) ^ (p ^ (2 * m - i))) := by
    rw [← trace_zmod_pow_char_pow p (a i * z * y ^ (p ^ i)) (2 * m - i), mul_pow, ← pow_mul,
      ← pow_add, Nat.add_sub_of_le hi2m, hy_card, mul_comm]
  rw [map_add, mul_add, map_add, h1, h2]

private lemma stdAddChar_trace_eq_finiteFieldStdAddChar {K : Type*} [Field K] [Finite K] (p : ℕ)
    [Fact p.Prime] [NeZero p] [CharP K p] [Algebra (ZMod p) K] (u : K) :
    ZMod.stdAddChar (Algebra.trace (ZMod p) K u) = AddChar.FiniteField.stdAddChar K u := by
  have hp_char : ringChar K = p := CharP.eq K (ringChar.charP K) (inferInstance : CharP K p)
  let _ : CharP K (ringChar K) := ringChar.charP K
  let _ : Fact (ringChar K).Prime := ⟨hp_char ▸ (Fact.out : p.Prime)⟩
  let _ : NeZero (ringChar K) := ⟨(Fact.out : (ringChar K).Prime).ne_zero⟩
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  rw [AddChar.FiniteField.stdAddChar_apply]
  have hcast : ∀ (q : ℕ) [NeZero q] (instA : Algebra (ZMod q) K), q = p →
      ZMod.stdAddChar (@Algebra.trace (ZMod q) K _ _ instA u) =
        ZMod.stdAddChar (Algebra.trace (ZMod p) K u) := by
    intro q _ instA hqp
    subst hqp
    have hA : instA = (inferInstance : Algebra (ZMod q) K) := Subsingleton.elim _ _
    subst hA
    rfl
  exact (hcast (ringChar K) _ hp_char).symm

private lemma sum_stdAddChar_addSubgroup_hom {G : Type*} [AddCommGroup G] [Fintype G]
    (p : ℕ) [NeZero p] (g : G →+ ZMod p) [Decidable (∀ x : G, g x = 0)] :
    (∑ x : G, ZMod.stdAddChar (g x)) =
      if ∀ x : G, g x = 0 then (Fintype.card G : ℂ) else 0 := by
  let ψ : AddChar G ℂ := ZMod.stdAddChar.compAddMonoidHom g
  have hsum : (∑ x : G, ZMod.stdAddChar (g x)) = ∑ x : G, ψ x := rfl
  rw [hsum]
  by_cases h0 : ∀ x : G, g x = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
    refine AddChar.sum_eq_card_of_eq_one ?_
    rw [AddChar.eq_one_iff]
    intro x
    change ZMod.stdAddChar (g x) = 1
    rw [h0 x, AddChar.map_zero_eq_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    refine AddChar.sum_eq_zero_of_ne_one ?_
    rw [AddChar.ne_one_iff]
    push Not at h0
    rcases h0 with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change ZMod.stdAddChar (g x) ≠ 1
    intro h1
    exact hx (((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p (g x)).mp h1)

private noncomputable def quadTraceKerAddHom {K : Type*} [Field K] [Finite K] (p : ℕ)
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] {m : ℕ} (hcard : Nat.card K = p ^ (2 * m))
    (a : ℕ → K) (v : K) :
    LinearMap.ker (quadLinearizedLinearMap p m a) →+ ZMod p where
  toFun z := quadTraceForm (p := p) m a z.val + Algebra.trace (ZMod p) K (-v * z.val)
  map_zero' := by
    simp [quadTraceForm_def, zero_pow (Nat.succ_ne_zero _)]
  map_add' z₁ z₂ := by
    have hpol := trace_polar_quadTraceForm p hcard a z₁.val z₂.val
    have hLz₂ : quadLinearized p m a z₂.val = 0 := LinearMap.mem_ker.mp z₂.property
    rw [hLz₂, mul_zero, map_zero] at hpol
    have hadd_f : quadTraceForm (p := p) m a (z₁.val + z₂.val) =
        quadTraceForm (p := p) m a z₁.val + quadTraceForm (p := p) m a z₂.val := by
      linear_combination hpol
    rw [Submodule.coe_add, hadd_f, mul_add, map_add]
    ring

/-- Complex-valued norm-square identity for the Walsh transform of `quadTraceForm` over a finite
field $K$ of prime characteristic $p$ and cardinality $p^{2 m}$:
`Complex.normSq (walshTransform (quadTraceForm m a) v)` equals $p^{2 m + \ell}$ if
$f(z) + \mathrm{Tr}(-v z) = 0$ on $\mathrm{Ker}(L)$, and $0$ otherwise, where
$\ell = \dim_{\mathbb{F}_p} \mathrm{Ker}(L)$. -/
theorem normSq_walshTransform_quadTrace_general {K : Type*} [Field K] [Finite K] {p : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] {m : ℕ} (hcard : Nat.card K = p ^ (2 * m))
    (a : ℕ → K) (v : K)
    [Decidable (∀ x ∈ LinearMap.ker (quadLinearizedLinearMap p m a),
      quadTraceForm (p := p) m a x + Algebra.trace (ZMod p) K (-v * x) = 0)] :
    (Complex.normSq (walshTransform (quadTraceForm (p := p) m a) v) : ℂ) =
      if ∀ x ∈ LinearMap.ker (quadLinearizedLinearMap p m a),
          quadTraceForm (p := p) m a x + Algebra.trace (ZMod p) K (-v * x) = 0 then
        (p : ℂ) ^ (2 * m + Module.finrank (ZMod p) (LinearMap.ker (quadLinearizedLinearMap p m a)))
      else 0 := by
  let _ := Fintype.ofFinite K
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hnormSq : (Complex.normSq (walshTransform (quadTraceForm (p := p) m a) v) : ℂ) =
      walshTransform (quadTraceForm (p := p) m a) v *
        star (walshTransform (quadTraceForm (p := p) m a) v) := by
    rw [RCLike.star_def, Complex.mul_conj]
  rw [hnormSq, walshTransform_def, RCLike.star_def, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hstar : ∀ t : ZMod p, (starRingEnd ℂ) (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
    intro t
    have hpos : 0 < ringChar (ZMod p) := by
      rw [ZMod.ringChar_zmod_n]
      exact (Fact.out : p.Prime).pos
    rw [AddChar.starComp_apply hpos, AddChar.inv_apply]
  simp_rw [hstar, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  have hinner_reindex : ∀ y : K,
      (∑ x : K, ZMod.stdAddChar
          (quadTraceForm (p := p) m a x - Algebra.trace (ZMod p) K (v * x) +
            -(quadTraceForm (p := p) m a y - Algebra.trace (ZMod p) K (v * y)))) =
      ∑ z : K, (ZMod.stdAddChar
          (quadTraceForm (p := p) m a z + Algebra.trace (ZMod p) K (-v * z)) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) K (y * quadLinearized p m a z))) := by
    intro y
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z ↦ ?_).symm
    have hpol := trace_polar_quadTraceForm p hcard a y z
    have hexp : quadTraceForm (p := p) m a (y + z) - Algebra.trace (ZMod p) K (v * (y + z)) +
        -(quadTraceForm (p := p) m a y - Algebra.trace (ZMod p) K (v * y)) =
        (quadTraceForm (p := p) m a z + Algebra.trace (ZMod p) K (-v * z)) +
          Algebra.trace (ZMod p) K (y * quadLinearized p m a z) := by
      have hv : Algebra.trace (ZMod p) K (v * (y + z)) =
          Algebra.trace (ZMod p) K (v * y) + Algebra.trace (ZMod p) K (v * z) := by
        rw [mul_add, map_add]
      have hnv : Algebra.trace (ZMod p) K (-v * z) = -Algebra.trace (ZMod p) K (v * z) := by
        rw [neg_mul, map_neg]
      rw [← hpol, hv, hnv]
      ring
    have hev : (Equiv.addLeft y) z = y + z := rfl
    rw [hev, hexp, ← AddChar.map_add_eq_mul]
  simp_rw [hinner_reindex]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  classical
  let W := LinearMap.ker (quadLinearizedLinearMap p m a)
  have hy_sum : ∀ z : K,
      (∑ y : K, ZMod.stdAddChar (Algebra.trace (ZMod p) K (y * quadLinearized p m a z))) =
        if z ∈ W then (Fintype.card K : ℂ) else 0 := by
    intro z
    simp_rw [stdAddChar_trace_eq_finiteFieldStdAddChar p]
    by_cases hz : z ∈ W
    · have hLz : quadLinearized p m a z = 0 := LinearMap.mem_ker.mp hz
      simp [hz, hLz]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
      have hLz : quadLinearized p m a z ≠ 0 := fun h0 ↦ hz (LinearMap.mem_ker.mpr h0)
      have hshift : (AddChar.FiniteField.stdAddChar K).mulShift (quadLinearized p m a z) ≠ 1 :=
        AddChar.FiniteField.isPrimitive_stdAddChar K hLz
      have hsum := AddChar.sum_eq_zero_of_ne_one hshift
      simpa only [AddChar.mulShift_apply, mul_comm (quadLinearized p m a z)] using hsum
  simp_rw [hy_sum, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hfilter_eq : (∑ z ∈ Finset.univ.filter (· ∈ W),
        ZMod.stdAddChar (quadTraceForm (p := p) m a z + Algebra.trace (ZMod p) K (-v * z)) *
          (Fintype.card K : ℂ)) =
      (Fintype.card K : ℂ) *
        ∑ z : W, ZMod.stdAddChar (quadTraceKerAddHom p hcard a v z) := by
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    exact Finset.sum_subtype (Finset.univ.filter (· ∈ W))
      (fun x ↦ Finset.mem_filter_univ x)
      (fun z ↦ ZMod.stdAddChar (quadTraceForm (p := p) m a z + Algebra.trace (ZMod p) K (-v * z)))
  rw [hfilter_eq, sum_stdAddChar_addSubgroup_hom p (quadTraceKerAddHom p hcard a v)]
  have hcard_K : (Fintype.card K : ℂ) = (p : ℂ) ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card, hcard, Nat.cast_pow]
  have hcard_W : (Fintype.card W : ℂ) = (p : ℂ) ^ (Module.finrank (ZMod p) W) := by
    have hnat : Nat.card W = Nat.card (ZMod p) ^ Module.finrank (ZMod p) W :=
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := W)
    rw [← Nat.card_eq_fintype_card, hnat, Nat.card_zmod, Nat.cast_pow]
  have hcond_W : (∀ z : W, quadTraceKerAddHom p hcard a v z = 0) ↔
      (∀ x ∈ W, quadTraceForm (p := p) m a x + Algebra.trace (ZMod p) K (-v * x) = 0) :=
    Subtype.forall
  by_cases hker : ∀ x ∈ W,
      quadTraceForm (p := p) m a x + Algebra.trace (ZMod p) K (-v * x) = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond_W.mpr hker) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hker h), hcard_K, hcard_W, ← pow_add]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond_W.mp h) hker),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hker), mul_zero]

/-- Real-valued squared-modulus identity (Helleseth–Kholosha, 2006) for the Walsh transform of
`quadTraceForm` over a finite field $K$ of prime characteristic $p$ and even extension degree
$n = 2 m$: `Complex.normSq (walshTransform (quadTraceForm m a) v)` equals $p^{2 m + \ell}$ if
$f(x) + \mathrm{Tr}(-v x) = 0$ for all $x \in \mathrm{Ker}(L)$, and $0$ otherwise, where
$\ell = \dim_{\mathbb{F}_p} \mathrm{Ker}(L)$. -/
theorem normSq_walshTransform_quadTrace {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] {m : ℕ} (hcard : Nat.card K = p ^ (2 * m)) (a : ℕ → K)
    (v : K)
    [Decidable (∀ x ∈ LinearMap.ker (quadLinearizedLinearMap p m a),
      quadTraceForm (p := p) m a x + Algebra.trace (ZMod p) K (-v * x) = 0)] :
    Complex.normSq (walshTransform (quadTraceForm (p := p) m a) v) =
      if ∀ x ∈ LinearMap.ker (quadLinearizedLinearMap p m a),
          quadTraceForm (p := p) m a x + Algebra.trace (ZMod p) K (-v * x) = 0 then
        (p : ℝ) ^ (2 * m + Module.finrank (ZMod p) (LinearMap.ker (quadLinearizedLinearMap p m a)))
      else 0 := by
  have hC := normSq_walshTransform_quadTrace_general hcard a v
  have hRHS : (if ∀ x ∈ LinearMap.ker (quadLinearizedLinearMap p m a),
        quadTraceForm (p := p) m a x + Algebra.trace (ZMod p) K (-v * x) = 0 then
      (p : ℂ) ^ (2 * m + Module.finrank (ZMod p) (LinearMap.ker (quadLinearizedLinearMap p m a)))
    else 0) =
      ((if ∀ x ∈ LinearMap.ker (quadLinearizedLinearMap p m a),
          quadTraceForm (p := p) m a x + Algebra.trace (ZMod p) K (-v * x) = 0 then
        (p : ℝ) ^ (2 * m + Module.finrank (ZMod p) (LinearMap.ker (quadLinearizedLinearMap p m a)))
      else 0 : ℝ) : ℂ) := by
    split_ifs <;> simp
  rw [hRHS] at hC
  exact Complex.ofReal_injective hC

end QuadraticWalsh

end FiniteField
