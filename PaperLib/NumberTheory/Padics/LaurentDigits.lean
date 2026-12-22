module

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import TauCeti.NumberTheory.Padics.PadicInt.Basic

import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Canonical Laurent Base-$p$ Digits on $\mathbb{Q}_p$

This module extends the canonical base-$p$ digit theory on $\mathbb{Z}_p$
(`PaperLib.NumberTheory.Padics.DigitPeriodicity`) to canonical Laurent base-$p$ digit
expansions $\sum_{n = v_p(x)}^{+\infty} d_n(x)\,p^n$ on the entire $p$-adic field $\mathbb{Q}_p$,
with digits $d_n(x) \in \{0, \dots, p - 1\}$ vanishing for $n < v_p(x)$ and $d_{v_p(x)}(x) \neq 0$
whenever $x \neq 0$. It establishes unconditional convergence and uniqueness of canonical Laurent
series, shift equivariance under multiplication and division by powers of $p$, Bachman's
rationality criterion characterizing $\mathbb{Q} \hookrightarrow \mathbb{Q}_p$ by eventual
periodicity of Laurent digits, and concrete non-integral rational and irrational witnesses in
$\mathbb{Q}_p \setminus \mathbb{Z}_p$.

## Main declarations

- `Padic.unitPart_def`, `Padic.coe_unitPart_mul_zpow`, `Padic.isUnit_unitPart`,
  `Padic.unitPart_mul_zpow`: properties of the canonical $p$-adic unit part
  `Padic.unitPart` ($u(x) = x p^{-v_p(x)} \in \mathbb{Z}_p$, from `TauCeti`) and its shift
  invariance under powers of $p$.
- `Padic.digit`, `Padic.digit_lt`, `Padic.digit_eq_zero_of_lt_valuation`,
  `Padic.digit_valuation_ne_zero`, `Padic.digit_mul_zpow`, `Padic.digit_mul_zpow_sub`,
  `Padic.digit_div_pow`, `Padic.digit_coe_natCast`, `Padic.digit_coe_of_neg`: canonical Laurent
  base-$p$ digits $d_n(x)$ on $\mathbb{Q}_p$, shift identities, and compatibility with
  `PadicInt.digit`.
- `Padic.summable_natCast_mul_zpow`, `Padic.hasSum_digit_mul_zpow`, `Padic.tsum_digit_mul_zpow`,
  `Padic.hasSum_digit_mul_zpow_from`, `Padic.digit_tsum_natCast_mul_zpow`,
  `Padic.digit_eq_of_hasSum_from`, `Padic.ext_digit`, `Padic.ext_digit_iff`: convergence and
  uniqueness of canonical Laurent base-$p$ digit series on $\mathbb{Q}_p$.
- `Padic.HasPurelyPeriodicDigits`, `Padic.HasEventuallyPeriodicDigits`,
  `Padic.hasEventuallyPeriodicDigits_coe_iff`, `Padic.hasEventuallyPeriodicDigits_mul_zpow_iff`,
  `Padic.mem_range_ratCast_iff_hasEventuallyPeriodicDigits`,
  `Padic.mem_range_ratCast_iff_pure_or_eventually_periodic`: periodicity predicates on
  $\mathbb{Q}_p$ and Bachman's rationality criterion.
- `Padic.digit_inv_p`, `Padic.hasEventuallyPeriodicDigits_inv_p`,
  `Padic.not_hasEventuallyPeriodicDigits_lacunaryTriangular_div_p`,
  `Padic.lacunaryTriangular_div_p_notMem_range_ratCast`: non-integral rational ($p^{-1}$) and
  irrational ($p^{-1} \sum_{k=0}^{\infty} p^{k(k+1)/2}$) witnesses in
  $\mathbb{Q}_p \setminus \mathbb{Z}_p$.

## References

* R. Belhadef, H-A. Esbelin, *Periodicity of p-adic Expansion of Rational Number*,
  arXiv:2310.14869 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Padic

section LaurentDigits

variable {p : ℕ} [hp : Fact p.Prime]

private lemma p_ne_zero : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr hp.out.ne_zero

private lemma int_add_natCast_injective (j : ℤ) :
    Function.Injective (fun k : ℕ ↦ j + (k : ℤ)) := fun k₁ k₂ h ↦ by
  dsimp only at h
  omega

private lemma lt_of_notMem_range_int_add_natCast {j n : ℤ}
    (hn : n ∉ Set.range (fun k : ℕ ↦ j + (k : ℤ))) : n < j := by
  by_contra hge
  push Not at hge
  exact hn ⟨(n - j).toNat, by dsimp only; omega⟩

/-- Definitional unfolding of `Padic.unitPart`: equal to $0$ when $x = 0$ and to
$x p^{-v_p(x)} \in \mathbb{Z}_p$ when $x \neq 0$. -/
theorem unitPart_def (x : ℚ_[p]) :
    (x.unitPart : ℚ_[p]) = @ite ℚ_[p] (x = 0) (Classical.propDecidable _) 0
      (x * (p : ℚ_[p]) ^ (-x.valuation)) := by
  classical
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Padic.coe_unitPart, ite_eq_right hx]

/-- Every $x \in \mathbb{Q}_p$ factors canonically as $x = u(x)\,p^{v_p(x)}$. -/
theorem coe_unitPart_mul_zpow (x : ℚ_[p]) :
    (x.unitPart : ℚ_[p]) * (p : ℚ_[p]) ^ x.valuation = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Padic.coe_unitPart, mul_assoc, ← zpow_add₀ (p_ne_zero (p := p)),
      neg_add_cancel, zpow_zero, mul_one]

/-- The unit part of every nonzero $x \in \mathbb{Q}_p$ is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_unitPart {x : ℚ_[p]} (hx : x ≠ 0) : IsUnit x.unitPart := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_def, Padic.coe_unitPart]
  exact norm_mul_zpow_neg_valuation hx

/-- Multiplying $x \in \mathbb{Q}_p$ by any integer power $p^k$ leaves its unit part unchanged. -/
theorem unitPart_mul_zpow (x : ℚ_[p]) (k : ℤ) :
    (x * (p : ℚ_[p]) ^ k).unitPart = x.unitPart := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hval : (x * (p : ℚ_[p]) ^ k).valuation = x.valuation + k := by
      rw [mul_comm, Padic.valuation_p_zpow_mul k hx, add_comm]
    apply PadicInt.ext
    rw [Padic.coe_unitPart, Padic.coe_unitPart, hval, mul_assoc,
      ← zpow_add₀ (p_ne_zero (p := p))]
    congr 2
    omega

/-- The $n$-th canonical Laurent base-$p$ digit $d_n(x) \in \{0, \dots, p - 1\}$ of
$x \in \mathbb{Q}_p$ for $n \in \mathbb{Z}$, vanishing when $x = 0$ or $n < v_p(x)$ and agreeing
with $d_{n - v_p(x)}(u(x))$ for $n \ge v_p(x)$ when $x \neq 0$. -/
noncomputable def digit (x : ℚ_[p]) (n : ℤ) : ℕ :=
  @ite ℕ (x = 0) (Classical.propDecidable _) 0
    (if n < x.valuation then 0 else x.unitPart.digit (n - x.valuation).toNat)

/-- Definitional unfolding of `Padic.digit`. -/
theorem digit_def (x : ℚ_[p]) (n : ℤ) :
    x.digit n = @ite ℕ (x = 0) (Classical.propDecidable _) 0
      (if n < x.valuation then 0 else x.unitPart.digit (n - x.valuation).toNat) := by
  rfl

/-- Every canonical Laurent base-$p$ digit of $0 \in \mathbb{Q}_p$ equals $0$. -/
@[simp, grind =]
theorem digit_zero (n : ℤ) : (0 : ℚ_[p]).digit n = 0 := by
  classical rw [digit_def]; simp

/-- Every canonical Laurent base-$p$ digit $d_n(x)$ is strictly less than $p$. -/
theorem digit_lt (x : ℚ_[p]) (n : ℤ) : x.digit n < p := by
  classical
  rw [digit_def]
  split_ifs
  · exact hp.out.pos
  · exact hp.out.pos
  · exact x.unitPart.digit_lt _

/-- For $x \neq 0$, every canonical Laurent base-$p$ digit below $v_p(x)$ vanishes. -/
theorem digit_eq_zero_of_lt_valuation {x : ℚ_[p]} (hx : x ≠ 0) {n : ℤ} (hn : n < x.valuation) :
    x.digit n = 0 := by
  classical
  rw [digit_def, ite_eq_right hx, ite_eq_left hn]

private lemma digit_of_ne_zero_of_le {x : ℚ_[p]} (hx : x ≠ 0) {n : ℤ} (hn : x.valuation ≤ n) :
    x.digit n = x.unitPart.digit (n - x.valuation).toNat := by
  classical
  rw [digit_def, ite_eq_right hx, ite_eq_right (not_lt.mpr hn)]

/-- For every nonzero $x \in \mathbb{Q}_p$, the leading Laurent digit $d_{v_p(x)}(x)$ is nonzero. -/
theorem digit_valuation_ne_zero {x : ℚ_[p]} (hx : x ≠ 0) : x.digit x.valuation ≠ 0 := by
  rw [digit_of_ne_zero_of_le hx le_rfl, sub_self, Int.toNat_zero]
  intro h0
  have hdvd : (p : ℤ_[p]) ∣ x.unitPart := by
    refine ⟨x.unitPart.digitShift, ?_⟩
    have heq := PadicInt.eq_digit_zero_add_mul_digitShift x.unitPart
    rw [h0, Nat.cast_zero, zero_add] at heq
    exact heq
  exact (PadicInt.not_isUnit_iff_dvd.mpr hdvd) (isUnit_unitPart hx)

/-- Multiplying $x \in \mathbb{Q}_p$ by $p^k$ shifts every canonical Laurent digit index by $k$:
$d_{n + k}(x p^k) = d_n(x)$. -/
theorem digit_mul_zpow (x : ℚ_[p]) (k n : ℤ) :
    (x * (p : ℚ_[p]) ^ k).digit (n + k) = x.digit n := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxk : x * (p : ℚ_[p]) ^ k ≠ 0 := mul_ne_zero hx (zpow_ne_zero k (p_ne_zero (p := p)))
    have hval : (x * (p : ℚ_[p]) ^ k).valuation = x.valuation + k := by
      rw [mul_comm, Padic.valuation_p_zpow_mul k hx, add_comm]
    by_cases hn : n < x.valuation
    · rw [digit_eq_zero_of_lt_valuation hx hn,
        digit_eq_zero_of_lt_valuation hxk (by rw [hval]; omega)]
    · push Not at hn
      rw [digit_of_ne_zero_of_le hxk (by rw [hval]; omega),
        digit_of_ne_zero_of_le hx hn, unitPart_mul_zpow, hval]
      congr 2
      omega

/-- Multiplying $x \in \mathbb{Q}_p$ by $p^k$ gives $d_n(x p^k) = d_{n - k}(x)$. -/
theorem digit_mul_zpow_sub (x : ℚ_[p]) (k n : ℤ) :
    (x * (p : ℚ_[p]) ^ k).digit n = x.digit (n - k) := by
  have h := digit_mul_zpow x k (n - k)
  rwa [sub_add_cancel] at h

/-- Dividing $x \in \mathbb{Q}_p$ by $p^j$ ($j \in \mathbb{N}$) shifts canonical Laurent digits
down by $j$: $d_{n - j}(x / p^j) = d_n(x)$. -/
theorem digit_div_pow (x : ℚ_[p]) (j : ℕ) (n : ℤ) :
    (x / (p : ℚ_[p]) ^ j).digit (n - j) = x.digit n := by
  have hdiv : x / (p : ℚ_[p]) ^ j = x * (p : ℚ_[p]) ^ (-(j : ℤ)) := by
    rw [div_eq_mul_inv, zpow_neg, zpow_natCast]
  rw [hdiv, sub_eq_add_neg, digit_mul_zpow]

private lemma digit_padicInt_mul_pow (z : ℤ_[p]) (m n : ℕ) :
    (z * (p : ℤ_[p]) ^ m).digit n = if n < m then 0 else z.digit (n - m) := by
  let a : ℕ → ℕ := fun k ↦ if k < m then 0 else z.digit (k - m)
  have ha : ∀ k, a k < p := fun k ↦ by
    dsimp [a]
    split_ifs
    · exact hp.out.pos
    · exact z.digit_lt _
  have hsum : HasSum (fun k : ℕ ↦ (a k : ℤ_[p]) * (p : ℤ_[p]) ^ k) (z * (p : ℤ_[p]) ^ m) := by
    have hz : HasSum (fun k : ℕ ↦ ((z.digit k : ℤ_[p]) * (p : ℤ_[p]) ^ k) * (p : ℤ_[p]) ^ m)
        (z * (p : ℤ_[p]) ^ m) :=
      (PadicInt.hasSum_digit_mul_pow z).mul_right ((p : ℤ_[p]) ^ m)
    have hcomp : HasSum ((fun k : ℕ ↦ (a k : ℤ_[p]) * (p : ℤ_[p]) ^ k) ∘ (fun k : ℕ ↦ k + m))
        (z * (p : ℤ_[p]) ^ m) := by
      refine hz.congr_fun fun k ↦ ?_
      have hlt : ¬ k + m < m := by omega
      simp [a, hlt, pow_add, mul_assoc]
    refine (Function.Injective.hasSum_iff (add_left_injective m) ?_).mp hcomp
    intro k hk
    have hlt : k < m := by
      by_contra hge
      push Not at hge
      exact hk ⟨k - m, by dsimp only; omega⟩
    simp [a, hlt]
  rw [← hsum.tsum_eq, PadicInt.digit_tsum_natCast_mul_pow ha n]

/-- For every $z \in \mathbb{Z}_p$ and every $n \in \mathbb{N}$, the Laurent digit $d_n(z)$ in
$\mathbb{Q}_p$ coincides with `PadicInt.digit z n`. -/
@[simp, grind =]
theorem digit_coe_natCast (z : ℤ_[p]) (n : ℕ) :
    (z : ℚ_[p]).digit (n : ℤ) = z.digit n := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hzc : (z : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hz
    have hval : (z : ℚ_[p]).valuation = (z.valuation : ℤ) := PadicInt.valuation_coe z
    have hfac : z = (z : ℚ_[p]).unitPart * (p : ℤ_[p]) ^ z.valuation := by
      apply PadicInt.ext
      push_cast
      rw [← zpow_natCast, ← hval, coe_unitPart_mul_zpow]
    conv_rhs => rw [hfac, digit_padicInt_mul_pow]
    by_cases hlt : n < z.valuation
    · rw [ite_eq_left hlt, digit_eq_zero_of_lt_valuation hzc (by rw [hval]; omega)]
    · rw [ite_eq_right hlt, digit_of_ne_zero_of_le hzc (by rw [hval]; omega), hval]
      congr 1
      omega

/-- Every negative-indexed canonical Laurent digit of a $p$-adic integer $z \in \mathbb{Z}_p$
equals $0$. -/
theorem digit_coe_of_neg (z : ℤ_[p]) {n : ℤ} (hn : n < 0) :
    (z : ℚ_[p]).digit n = 0 := by
  by_cases hz : z = 0
  · subst hz; simp
  · refine digit_eq_zero_of_lt_valuation (PadicInt.coe_ne_zero.mpr hz) ?_
    exact lt_of_lt_of_le hn (PadicInt.valuation_coe_nonneg (x := z))

/-- Any Laurent series $\sum_{n \in \mathbb{Z}} a_n p^n$ with $a_n \in \mathbb{N}$ vanishing for
all $n < j$ is unconditionally summable in $\mathbb{Q}_p$. -/
theorem summable_natCast_mul_zpow {a : ℤ → ℕ} {j : ℤ} (hj : ∀ n < j, a n = 0) :
    Summable (fun n : ℤ ↦ (a n : ℚ_[p]) * (p : ℚ_[p]) ^ n) := by
  have hzp : Summable (fun k : ℕ ↦ (a (j + k) : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by
    simpa only [mul_comm] using PadicInt.summable_pow_mul (fun k : ℕ ↦ (a (j + k) : ℤ_[p]))
  have hqp0 : Summable (fun k : ℕ ↦ (a (j + k) : ℚ_[p]) * (p : ℚ_[p]) ^ k) := by
    simpa [Function.comp_def] using
      hzp.map PadicInt.Coe.ringHom PadicInt.isOpenEmbedding_coe.continuous
  have hqp : Summable (fun k : ℕ ↦ (a (j + k) : ℚ_[p]) * (p : ℚ_[p]) ^ (j + k)) := by
    have hmul := hqp0.mul_right ((p : ℚ_[p]) ^ j)
    refine hmul.congr fun k ↦ ?_
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (p_ne_zero (p := p)), add_comm (k : ℤ) j]
  refine ((int_add_natCast_injective j).summable_iff ?_).mp hqp
  intro n hn
  rw [hj n (lt_of_notMem_range_int_add_natCast hn), Nat.cast_zero, zero_mul]

/-- Every $x \in \mathbb{Q}_p$ is the unconditional sum over $\mathbb{Z}$ of its canonical Laurent
base-$p$ digit series $\sum_{n \in \mathbb{Z}} d_n(x)\,p^n$. -/
theorem hasSum_digit_mul_zpow (x : ℚ_[p]) :
    HasSum (fun n : ℤ ↦ (x.digit n : ℚ_[p]) * (p : ℚ_[p]) ^ n) x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hu : HasSum (fun k : ℕ ↦ (x.unitPart.digit k : ℚ_[p]) * (p : ℚ_[p]) ^ k)
        (x.unitPart : ℚ_[p]) := by
      simpa [Function.comp_def] using
        (PadicInt.hasSum_digit_mul_pow x.unitPart).map PadicInt.Coe.ringHom
          PadicInt.isOpenEmbedding_coe.continuous
    have hshift : HasSum
        (fun k : ℕ ↦ (x.digit (x.valuation + k) : ℚ_[p]) * (p : ℚ_[p]) ^ (x.valuation + k)) x := by
      have hmul := hu.mul_right ((p : ℚ_[p]) ^ x.valuation)
      rw [coe_unitPart_mul_zpow] at hmul
      refine hmul.congr_fun fun k ↦ ?_
      rw [digit_of_ne_zero_of_le hx (by omega), add_sub_cancel_left, Int.toNat_natCast,
        mul_assoc, ← zpow_natCast, ← zpow_add₀ (p_ne_zero (p := p)), add_comm (k : ℤ) x.valuation]
    refine ((int_add_natCast_injective x.valuation).hasSum_iff ?_).mp hshift
    intro n hn
    rw [digit_eq_zero_of_lt_valuation hx (lt_of_notMem_range_int_add_natCast hn), Nat.cast_zero,
      zero_mul]

/-- Topological sum evaluation $\sum_{n \in \mathbb{Z}} d_n(x)\,p^n = x$ in $\mathbb{Q}_p$. -/
theorem tsum_digit_mul_zpow (x : ℚ_[p]) :
    (∑' n : ℤ, (x.digit n : ℚ_[p]) * (p : ℚ_[p]) ^ n) = x :=
  (hasSum_digit_mul_zpow x).tsum_eq

/-- For any lower cutoff $j \in \mathbb{Z}$ below which all Laurent digits of $x \in \mathbb{Q}_p$
vanish, $x$ is the sum of the $\mathbb{N}$-indexed Laurent series starting at $j$. -/
theorem hasSum_digit_mul_zpow_from (x : ℚ_[p]) (j : ℤ) (hj : ∀ n < j, x.digit n = 0) :
    HasSum (fun k : ℕ ↦ (x.digit (j + k) : ℚ_[p]) * (p : ℚ_[p]) ^ (j + k)) x := by
  refine ((int_add_natCast_injective j).hasSum_iff ?_).mpr (hasSum_digit_mul_zpow x)
  intro n hn
  rw [hj n (lt_of_notMem_range_int_add_natCast hn), Nat.cast_zero, zero_mul]

/-- Uniqueness of canonical Laurent base-$p$ digits: if $a : \mathbb{Z} \to \mathbb{N}$ satisfies
$a_n < p$ for all $n$ and $a_n = 0$ for $n < j$, then the $m$-th canonical Laurent digit of
$\sum_{n \in \mathbb{Z}} a_n p^n \in \mathbb{Q}_p$ equals $a_m$. -/
theorem digit_tsum_natCast_mul_zpow {a : ℤ → ℕ} (ha : ∀ n, a n < p) {j : ℤ}
    (hj : ∀ n < j, a n = 0) (m : ℤ) :
    (∑' n : ℤ, (a n : ℚ_[p]) * (p : ℚ_[p]) ^ n).digit m = a m := by
  let z : ℤ_[p] := ∑' k : ℕ, (a (j + k) : ℤ_[p]) * (p : ℤ_[p]) ^ k
  have hz_summ : Summable (fun k : ℕ ↦ (a (j + k) : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by
    simpa only [mul_comm] using PadicInt.summable_pow_mul (fun k : ℕ ↦ (a (j + k) : ℤ_[p]))
  have hz_qp : HasSum (fun k : ℕ ↦ (a (j + k) : ℚ_[p]) * (p : ℚ_[p]) ^ (j + k))
      ((z : ℚ_[p]) * (p : ℚ_[p]) ^ j) := by
    have hmap := hz_summ.hasSum.map PadicInt.Coe.ringHom PadicInt.isOpenEmbedding_coe.continuous
    have hmul := hmap.mul_right ((p : ℚ_[p]) ^ j)
    refine hmul.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, PadicInt.Coe.ringHom_apply, PadicInt.coe_mul,
      PadicInt.coe_natCast, PadicInt.coe_pow]
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (p_ne_zero (p := p)), add_comm (k : ℤ) j]
  have hfull : HasSum (fun n : ℤ ↦ (a n : ℚ_[p]) * (p : ℚ_[p]) ^ n)
      ((z : ℚ_[p]) * (p : ℚ_[p]) ^ j) := by
    refine ((int_add_natCast_injective j).hasSum_iff ?_).mp hz_qp
    intro n hn
    rw [hj n (lt_of_notMem_range_int_add_natCast hn), Nat.cast_zero, zero_mul]
  rw [hfull.tsum_eq, digit_mul_zpow_sub]
  by_cases hmj : m < j
  · rw [digit_coe_of_neg z (by omega), hj m hmj]
  · push Not at hmj
    have hm_eq : m - j = ((m - j).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [hm_eq, digit_coe_natCast]
    have hd : z.digit (m - j).toNat = a (j + (m - j).toNat) :=
      PadicInt.digit_tsum_natCast_mul_pow (fun k ↦ ha (j + k)) (m - j).toNat
    rw [hd]
    congr 1
    omega

/-- Uniqueness of $\mathbb{N}$-indexed Laurent expansions starting at $j \in \mathbb{Z}$: if
$\alpha_k < p$ and $\sum_{k=0}^{\infty} \alpha_k p^{j+k} = x$ in $\mathbb{Q}_p$, then
$d_n(x) = 0$ for all $n < j$ and $d_{j + k}(x) = \alpha_k$ for all $k \in \mathbb{N}$. -/
theorem digit_eq_of_hasSum_from {x : ℚ_[p]} {j : ℤ} {α : ℕ → ℕ} (hα : ∀ k, α k < p)
    (hx : HasSum (fun k : ℕ ↦ (α k : ℚ_[p]) * (p : ℚ_[p]) ^ (j + k)) x) :
    (∀ n < j, x.digit n = 0) ∧ (∀ k : ℕ, x.digit (j + k) = α k) := by
  let a : ℤ → ℕ := fun n ↦ if n < j then 0 else α (n - j).toNat
  have ha : ∀ n, a n < p := fun n ↦ by
    dsimp [a]
    split_ifs
    · exact hp.out.pos
    · exact hα _
  have hj : ∀ n < j, a n = 0 := fun n hn ↦ by simp [a, hn]
  have hfull : HasSum (fun n : ℤ ↦ (a n : ℚ_[p]) * (p : ℚ_[p]) ^ n) x := by
    refine ((int_add_natCast_injective j).hasSum_iff ?_).mp ?_
    · intro n hn
      rw [hj n (lt_of_notMem_range_int_add_natCast hn), Nat.cast_zero, zero_mul]
    · refine hx.congr_fun fun k ↦ ?_
      have hnot : ¬ j + (k : ℤ) < j := by omega
      simp [a, hnot]
  rw [← hfull.tsum_eq]
  refine ⟨fun n hn ↦ ?_, fun k ↦ ?_⟩
  · rw [digit_tsum_natCast_mul_zpow ha hj n, hj n hn]
  · rw [digit_tsum_natCast_mul_zpow ha hj (j + k)]
    have hnot : ¬ j + (k : ℤ) < j := by omega
    simp [a, hnot]

/-- Two $p$-adic numbers are equal when all of their canonical Laurent base-$p$ digits agree. -/
theorem ext_digit {x y : ℚ_[p]} (h : ∀ n : ℤ, x.digit n = y.digit n) : x = y := by
  rw [← tsum_digit_mul_zpow x, ← tsum_digit_mul_zpow y]
  simp_rw [h]

/-- Two $p$-adic numbers are equal if and only if all of their canonical Laurent base-$p$ digits
agree. -/
theorem ext_digit_iff {x y : ℚ_[p]} : (∀ n : ℤ, x.digit n = y.digit n) ↔ x = y :=
  ⟨ext_digit, fun h _ ↦ h ▸ rfl⟩

/-- A $p$-adic number $x \in \mathbb{Q}_p$ has purely periodic canonical Laurent base-$p$ digits if
there exists $T \ge 1$ such that $d_{v_p(x) + n + T}(x) = d_{v_p(x) + n}(x)$ for all
$n \in \mathbb{N}$. -/
def HasPurelyPeriodicDigits (x : ℚ_[p]) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ ∀ n : ℕ, x.digit (x.valuation + n + T) = x.digit (x.valuation + n)

/-- Unfolding characterization of `Padic.HasPurelyPeriodicDigits`. -/
@[simp, grind =]
theorem hasPurelyPeriodicDigits_iff {x : ℚ_[p]} :
    x.HasPurelyPeriodicDigits ↔
      ∃ T : ℕ, 1 ≤ T ∧ ∀ n : ℕ, x.digit (x.valuation + n + T) = x.digit (x.valuation + n) := by
  rfl

/-- A $p$-adic number $x \in \mathbb{Q}_p$ has eventually periodic canonical Laurent base-$p$ digits
if there exist $N \in \mathbb{Z}$ and $T \ge 1$ such that $d_{n + T}(x) = d_n(x)$ for all
$n \ge N$. -/
def HasEventuallyPeriodicDigits (x : ℚ_[p]) : Prop :=
  ∃ N : ℤ, ∃ T : ℕ, 1 ≤ T ∧ ∀ n ≥ N, x.digit (n + T) = x.digit n

/-- Unfolding characterization of `Padic.HasEventuallyPeriodicDigits`. -/
@[simp, grind =]
theorem hasEventuallyPeriodicDigits_iff {x : ℚ_[p]} :
    x.HasEventuallyPeriodicDigits ↔
      ∃ N : ℤ, ∃ T : ℕ, 1 ≤ T ∧ ∀ n ≥ N, x.digit (n + T) = x.digit n := by
  rfl

/-- Every $p$-adic number with purely periodic canonical Laurent base-$p$ digits has eventually
periodic canonical Laurent base-$p$ digits. -/
theorem HasPurelyPeriodicDigits.hasEventuallyPeriodicDigits {x : ℚ_[p]}
    (hx : x.HasPurelyPeriodicDigits) : x.HasEventuallyPeriodicDigits := by
  obtain ⟨T, hT, hper⟩ := hx
  refine ⟨x.valuation, T, hT, fun n hn ↦ ?_⟩
  have h1 : x.valuation + ((n - x.valuation).toNat : ℤ) = n := by omega
  have h2 := hper (n - x.valuation).toNat
  rwa [h1] at h2

/-- Eventual periodicity of Laurent digits in $\mathbb{Q}_p$ for $z \in \mathbb{Z}_p$ is equivalent
to `PadicInt.HasEventuallyPeriodicDigits z`. -/
theorem hasEventuallyPeriodicDigits_coe_iff (z : ℤ_[p]) :
    (z : ℚ_[p]).HasEventuallyPeriodicDigits ↔ z.HasEventuallyPeriodicDigits := by
  rw [hasEventuallyPeriodicDigits_iff, PadicInt.hasEventuallyPeriodicDigits_iff]
  refine ⟨fun ⟨N, T, hT, hper⟩ ↦ ⟨N.toNat, T, hT, fun n hn ↦ ?_⟩,
    fun ⟨N, T, hT, hper⟩ ↦ ⟨(N : ℤ), T, hT, fun n hn ↦ ?_⟩⟩
  · have h := hper (n : ℤ) (by omega)
    rwa [← Nat.cast_add, digit_coe_natCast, digit_coe_natCast] at h
  · have hn_eq : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [hn_eq, ← Nat.cast_add, digit_coe_natCast, digit_coe_natCast]
    exact hper n.toNat (by omega)

/-- Eventual periodicity of canonical Laurent base-$p$ digits is invariant under multiplication by
any integer power $p^k$. -/
theorem hasEventuallyPeriodicDigits_mul_zpow_iff (x : ℚ_[p]) (k : ℤ) :
    (x * (p : ℚ_[p]) ^ k).HasEventuallyPeriodicDigits ↔ x.HasEventuallyPeriodicDigits := by
  rw [hasEventuallyPeriodicDigits_iff, hasEventuallyPeriodicDigits_iff]
  refine ⟨fun ⟨N, T, hT, hper⟩ ↦ ⟨N - k, T, hT, fun n hn ↦ ?_⟩,
    fun ⟨N, T, hT, hper⟩ ↦ ⟨N + k, T, hT, fun n hn ↦ ?_⟩⟩
  · have h := hper (n + k) (by omega)
    rw [show n + k + (T : ℤ) = (n + T) + k by omega, digit_mul_zpow, digit_mul_zpow] at h
    exact h
  · rw [digit_mul_zpow_sub, digit_mul_zpow_sub, show n + (T : ℤ) - k = (n - k) + T by omega]
    exact hper (n - k) (by omega)

/-- **Bachman's rationality criterion on $\mathbb{Q}_p$**: a $p$-adic number $x \in \mathbb{Q}_p$
lies in the image of the canonical embedding $\mathbb{Q} \hookrightarrow \mathbb{Q}_p$ if and only
if its canonical Laurent base-$p$ digit sequence $(d_n(x))_{n \in \mathbb{Z}}$ is eventually
periodic. -/
theorem mem_range_ratCast_iff_hasEventuallyPeriodicDigits (x : ℚ_[p]) :
    x ∈ Set.range (Rat.cast : ℚ → ℚ_[p]) ↔ x.HasEventuallyPeriodicDigits := by
  have hrat_iff : x ∈ Set.range (Rat.cast : ℚ → ℚ_[p]) ↔
      (x.unitPart : ℚ_[p]) ∈ Set.range (Rat.cast : ℚ → ℚ_[p]) := by
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨q * (p : ℚ) ^ (-x.valuation), ?_⟩,
      fun ⟨q, hq⟩ ↦ ⟨q * (p : ℚ) ^ x.valuation, ?_⟩⟩
    · push_cast
      rw [hq]
      calc x * (p : ℚ_[p]) ^ (-x.valuation)
          = ((x.unitPart : ℚ_[p]) * (p : ℚ_[p]) ^ x.valuation) *
              (p : ℚ_[p]) ^ (-x.valuation) := by rw [coe_unitPart_mul_zpow]
        _ = (x.unitPart : ℚ_[p]) *
              ((p : ℚ_[p]) ^ x.valuation * (p : ℚ_[p]) ^ (-x.valuation)) := mul_assoc _ _ _
        _ = (x.unitPart : ℚ_[p]) := by
            rw [← zpow_add₀ (p_ne_zero (p := p)), add_neg_cancel, zpow_zero, mul_one]
    · push_cast
      rw [hq, coe_unitPart_mul_zpow]
  rw [hrat_iff, PadicInt.coe_mem_range_ratCast_iff_hasEventuallyPeriodicDigits,
    ← hasEventuallyPeriodicDigits_coe_iff,
    ← hasEventuallyPeriodicDigits_mul_zpow_iff (x.unitPart : ℚ_[p]) x.valuation,
    coe_unitPart_mul_zpow]

/-- A $p$-adic number $x \in \mathbb{Q}_p$ is rational if and only if its canonical Laurent
base-$p$ digits are either purely periodic or eventually periodic. -/
theorem mem_range_ratCast_iff_pure_or_eventually_periodic (x : ℚ_[p]) :
    x ∈ Set.range (Rat.cast : ℚ → ℚ_[p]) ↔
      x.HasPurelyPeriodicDigits ∨ x.HasEventuallyPeriodicDigits := by
  rw [mem_range_ratCast_iff_hasEventuallyPeriodicDigits]
  exact ⟨Or.inr, fun h ↦ h.elim HasPurelyPeriodicDigits.hasEventuallyPeriodicDigits id⟩

/-- The canonical Laurent base-$p$ digits of $p^{-1} \in \mathbb{Q}_p \setminus \mathbb{Z}_p$
equal $1$ at index $n = -1$ and $0$ at all other $n \in \mathbb{Z}$. -/
theorem digit_inv_p (n : ℤ) : ((p : ℚ_[p])⁻¹).digit n = if n = -1 then 1 else 0 := by
  have hinv : (p : ℚ_[p])⁻¹ = ((1 : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (-1 : ℤ) := by
    simp
  rw [hinv, digit_mul_zpow_sub]
  by_cases h : n = -1
  · subst h
    have h0 : (-1 : ℤ) - (-1 : ℤ) = ((0 : ℕ) : ℤ) := by omega
    rw [ite_eq_left rfl, h0, digit_coe_natCast, PadicInt.digit_zero]
    simpa [Nat.mod_eq_of_lt hp.out.one_lt] using PadicInt.appr_natCast (p := p) 1 1
  · rw [ite_eq_right h]
    by_cases hlt : n < -1
    · exact digit_coe_of_neg (1 : ℤ_[p]) (by omega)
    · set m : ℕ := (n - (-1 : ℤ)).toNat
      have hm_cast : n - (-1 : ℤ) = (m : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hm : 1 ≤ m := by omega
      have h1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.out.one_lt
      have h2 : 1 < p ^ (m + 1) :=
        h1.trans (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m))
      have ha1 : (1 : ℤ_[p]).appr m = 1 := by
        simpa [Nat.mod_eq_of_lt h1] using PadicInt.appr_natCast (p := p) 1 m
      have ha2 : (1 : ℤ_[p]).appr (m + 1) = 1 := by
        simpa [Nat.mod_eq_of_lt h2] using PadicInt.appr_natCast (p := p) 1 (m + 1)
      rw [hm_cast, digit_coe_natCast, PadicInt.digit_def, ha1, ha2, tsub_self, Nat.zero_div]

/-- The non-integral rational $p$-adic number $p^{-1} \in \mathbb{Q}_p \setminus \mathbb{Z}_p$ has
eventually periodic canonical Laurent base-$p$ digits. -/
theorem hasEventuallyPeriodicDigits_inv_p :
    ((p : ℚ_[p])⁻¹).HasEventuallyPeriodicDigits := by
  rw [hasEventuallyPeriodicDigits_iff]
  refine ⟨0, 1, le_rfl, fun n hn ↦ ?_⟩
  rw [digit_inv_p, digit_inv_p, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For every prime $p$, the non-integral lacunary element
$p^{-1} \sum_{k=0}^{\infty} p^{k(k+1)/2} \in \mathbb{Q}_p \setminus \mathbb{Z}_p$ does not have
eventually periodic canonical Laurent base-$p$ digits. -/
theorem not_hasEventuallyPeriodicDigits_lacunaryTriangular_div_p :
    ¬ (((PadicInt.lacunaryTriangular p : ℤ_[p]) : ℚ_[p]) /
        (p : ℚ_[p])).HasEventuallyPeriodicDigits := by
  have hdiv : ((PadicInt.lacunaryTriangular p : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) =
      ((PadicInt.lacunaryTriangular p : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (-1 : ℤ) := by
    rw [div_eq_mul_inv, zpow_neg_one]
  rw [hdiv, hasEventuallyPeriodicDigits_mul_zpow_iff, hasEventuallyPeriodicDigits_coe_iff]
  exact PadicInt.not_hasEventuallyPeriodicDigits_lacunaryTriangular

/-- For every prime $p$, the non-integral lacunary element
$p^{-1} \sum_{k=0}^{\infty} p^{k(k+1)/2} \in \mathbb{Q}_p \setminus \mathbb{Z}_p$ is irrational
in $\mathbb{Q}_p$. -/
theorem lacunaryTriangular_div_p_notMem_range_ratCast :
    (((PadicInt.lacunaryTriangular p : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p])) ∉
      Set.range (Rat.cast : ℚ → ℚ_[p]) := by
  rw [mem_range_ratCast_iff_hasEventuallyPeriodicDigits]
  exact not_hasEventuallyPeriodicDigits_lacunaryTriangular_div_p

end LaurentDigits

end Padic
