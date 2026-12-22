module

public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog

import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier

/-!
# Multiple Clausen and Glaisher Functions

Real and imaginary parts of complex multiple polylogarithms on the unit circle, alternating by the
parity of the weight $w = \sum s_i$: the multiple Clausen functions (`Real.multipleClausen`) and
multiple Glaisher functions (`Real.multipleGlaisher`), their symmetries and $2\pi$-periodicity,
depth-$1$ trigonometric series expansions, the one-dimensional Glaisher evaluation in terms of
Bernoulli polynomials, and the one-dimensional odd Clausen evaluation at $\pi / 3$.

## Main declarations

- `Real.multipleClausen`, `Real.multipleGlaisher`
- `Real.multipleClausen_def`, `Real.multipleGlaisher_def`
- `Real.multipleClausen_of_even`, `Real.multipleClausen_of_odd`,
  `Real.multipleGlaisher_of_even`, `Real.multipleGlaisher_of_odd`
- `Real.multipleClausen_zero`, `Real.multipleGlaisher_zero`,
  `Real.multipleClausen_neg`, `Real.multipleGlaisher_neg`,
  `Real.multipleClausen_add_two_pi`, `Real.multipleGlaisher_add_two_pi`
- `Real.multiplePolylog_exp_I_mul_eq_clausen_glaisher`
- `Real.multipleClausen_singleton`, `Real.multipleGlaisher_singleton`
- `Real.multipleGlaisher_singleton_two_pi_mul`
- `Real.multipleClausen_odd_pi_div_three`, `Real.multipleClausen_odd_pi_div_three_eq_multipleZeta`
-/

@[expose] public section

namespace Real

open Complex MultipleZeta

section MultipleClausenGlaisher

/-- Multiple Clausen function $\mathrm{Cl}_{s_1, \dots, s_k}(\theta)$, defined as
$\mathrm{Im}\,\mathrm{Li}_s(e^{i\theta})$ when the weight $\sum s_i$ is even and
$\mathrm{Re}\,\mathrm{Li}_s(e^{i\theta})$ when the weight is odd. -/
noncomputable def multipleClausen (s : List ℕ) (θ : ℝ) : ℝ :=
  if Even s.sum then (multiplePolylog s (Complex.exp (Complex.I * θ))).im
  else (multiplePolylog s (Complex.exp (Complex.I * θ))).re

/-- Multiple Glaisher function $\mathrm{Gl}_{s_1, \dots, s_k}(\theta)$, defined as
$\mathrm{Re}\,\mathrm{Li}_s(e^{i\theta})$ when the weight $\sum s_i$ is even and
$\mathrm{Im}\,\mathrm{Li}_s(e^{i\theta})$ when the weight is odd. -/
noncomputable def multipleGlaisher (s : List ℕ) (θ : ℝ) : ℝ :=
  if Even s.sum then (multiplePolylog s (Complex.exp (Complex.I * θ))).re
  else (multiplePolylog s (Complex.exp (Complex.I * θ))).im

/-- Explicit piecewise definition of `Real.multipleClausen`. -/
theorem multipleClausen_def (s : List ℕ) (θ : ℝ) :
    multipleClausen s θ =
      if Even s.sum then (multiplePolylog s (Complex.exp (Complex.I * θ))).im
      else (multiplePolylog s (Complex.exp (Complex.I * θ))).re := rfl

/-- Explicit piecewise definition of `Real.multipleGlaisher`. -/
theorem multipleGlaisher_def (s : List ℕ) (θ : ℝ) :
    multipleGlaisher s θ =
      if Even s.sum then (multiplePolylog s (Complex.exp (Complex.I * θ))).re
      else (multiplePolylog s (Complex.exp (Complex.I * θ))).im := rfl

/-- For even weight, $\mathrm{Cl}_s(\theta) = \mathrm{Im}\,\mathrm{Li}_s(e^{i\theta})$. -/
@[simp, grind =] theorem multipleClausen_of_even {s : List ℕ} (hs : Even s.sum) (θ : ℝ) :
    multipleClausen s θ = (multiplePolylog s (Complex.exp (Complex.I * θ))).im :=
  ite_eq_left hs

/-- For odd weight, $\mathrm{Cl}_s(\theta) = \mathrm{Re}\,\mathrm{Li}_s(e^{i\theta})$. -/
@[simp, grind =] theorem multipleClausen_of_odd {s : List ℕ} (hs : Odd s.sum) (θ : ℝ) :
    multipleClausen s θ = (multiplePolylog s (Complex.exp (Complex.I * θ))).re :=
  ite_eq_right (Nat.not_even_iff_odd.mpr hs)

/-- For even weight, $\mathrm{Gl}_s(\theta) = \mathrm{Re}\,\mathrm{Li}_s(e^{i\theta})$. -/
@[simp, grind =] theorem multipleGlaisher_of_even {s : List ℕ} (hs : Even s.sum) (θ : ℝ) :
    multipleGlaisher s θ = (multiplePolylog s (Complex.exp (Complex.I * θ))).re :=
  ite_eq_left hs

/-- For odd weight, $\mathrm{Gl}_s(\theta) = \mathrm{Im}\,\mathrm{Li}_s(e^{i\theta})$. -/
@[simp, grind =] theorem multipleGlaisher_of_odd {s : List ℕ} (hs : Odd s.sum) (θ : ℝ) :
    multipleGlaisher s θ = (multiplePolylog s (Complex.exp (Complex.I * θ))).im :=
  ite_eq_right (Nat.not_even_iff_odd.mpr hs)

/-- At $\theta = 0$, $\mathrm{Cl}_s(0) = 0$ for even weight and $\zeta(s)$ for odd weight. -/
@[simp, grind =] theorem multipleClausen_zero (s : List ℕ) :
    multipleClausen s 0 = if Even s.sum then 0 else multipleZeta s := by
  rw [multipleClausen_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, multiplePolylog_one,
    Complex.ofReal_im, Complex.ofReal_re]

/-- At $\theta = 0$, $\mathrm{Gl}_s(0) = \zeta(s)$ for even weight and $0$ for odd weight. -/
@[simp, grind =] theorem multipleGlaisher_zero (s : List ℕ) :
    multipleGlaisher s 0 = if Even s.sum then multipleZeta s else 0 := by
  rw [multipleGlaisher_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, multiplePolylog_one,
    Complex.ofReal_re, Complex.ofReal_im]

private lemma exp_I_mul_neg_eq_conj (θ : ℝ) :
    Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) = starRingEnd ℂ (Complex.exp (Complex.I * θ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring_nf

/-- Reflection symmetry: $\mathrm{Cl}_s(-\theta) = -(-1)^{\sum s_i} \mathrm{Cl}_s(\theta)$. -/
theorem multipleClausen_neg (s : List ℕ) (θ : ℝ) :
    multipleClausen s (-θ) = -(-1 : ℝ) ^ s.sum * multipleClausen s θ := by
  rw [multipleClausen_def, multipleClausen_def, exp_I_mul_neg_eq_conj, multiplePolylog_conj,
    Complex.conj_im, Complex.conj_re]
  rcases Nat.even_or_odd s.sum with he | ho
  · rw [ite_eq_left he, ite_eq_left he, he.neg_one_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ite_eq_right (Nat.not_even_iff_odd.mpr ho),
      ho.neg_one_pow]; ring

/-- Reflection symmetry: $\mathrm{Gl}_s(-\theta) = (-1)^{\sum s_i} \mathrm{Gl}_s(\theta)$. -/
theorem multipleGlaisher_neg (s : List ℕ) (θ : ℝ) :
    multipleGlaisher s (-θ) = (-1 : ℝ) ^ s.sum * multipleGlaisher s θ := by
  rw [multipleGlaisher_def, multipleGlaisher_def, exp_I_mul_neg_eq_conj, multiplePolylog_conj,
    Complex.conj_im, Complex.conj_re]
  rcases Nat.even_or_odd s.sum with he | ho
  · rw [ite_eq_left he, ite_eq_left he, he.neg_one_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ite_eq_right (Nat.not_even_iff_odd.mpr ho),
      ho.neg_one_pow]; ring

private lemma exp_I_mul_add_two_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + 2 * π : ℝ) : ℂ)) = Complex.exp (Complex.I * θ) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add,
    show Complex.I * ((2 * π : ℝ) : ℂ) = 2 * (π : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

/-- $2\pi$-periodicity of `Real.multipleClausen`. -/
@[simp] theorem multipleClausen_add_two_pi (s : List ℕ) (θ : ℝ) :
    multipleClausen s (θ + 2 * π) = multipleClausen s θ := by
  rw [multipleClausen_def, multipleClausen_def, exp_I_mul_add_two_pi]

/-- $2\pi$-periodicity of `Real.multipleGlaisher`. -/
@[simp] theorem multipleGlaisher_add_two_pi (s : List ℕ) (θ : ℝ) :
    multipleGlaisher s (θ + 2 * π) = multipleGlaisher s θ := by
  rw [multipleGlaisher_def, multipleGlaisher_def, exp_I_mul_add_two_pi]

/-- Decomposition of $\mathrm{Li}_s(e^{i\theta})$ into multiple Clausen and Glaisher parts. -/
theorem multiplePolylog_exp_I_mul_eq_clausen_glaisher (s : List ℕ) (θ : ℝ) :
    multiplePolylog s (Complex.exp (Complex.I * θ)) =
      if Even s.sum then (multipleGlaisher s θ : ℂ) + Complex.I * (multipleClausen s θ : ℂ)
      else (multipleClausen s θ : ℂ) + Complex.I * (multipleGlaisher s θ : ℂ) := by
  rcases Nat.even_or_odd s.sum with he | ho
  · rw [ite_eq_left he, multipleGlaisher_of_even he, multipleClausen_of_even he]
    exact Complex.ext (by simp) (by simp)
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), multipleClausen_of_odd ho,
      multipleGlaisher_of_odd ho]
    exact Complex.ext (by simp) (by simp)

private lemma summable_exp_I_mul_div_pow {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    Summable (fun k : ℕ ↦ Complex.exp (Complex.I * θ) ^ (k + 1) / ((k + 1 : ℂ) ^ n)) := by
  have h := summable_multipleHarmonicUnit_mul_pow_div_pow
    (k := n) (z := Complex.exp (Complex.I * θ))
    (Or.inl ⟨hn, by rw [Complex.norm_exp_I_mul_ofReal]⟩) 0
  exact h.congr fun k ↦ by simp

private lemma exp_I_mul_pow_re_im (θ : ℝ) (m : ℕ) :
    (Complex.exp (Complex.I * θ) ^ m).re = Real.cos (m * θ) ∧
      (Complex.exp (Complex.I * θ) ^ m).im = Real.sin (m * θ) := by
  rw [← Complex.exp_natCast_mul,
    show (m : ℂ) * (Complex.I * (θ : ℂ)) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- Depth-$1$ trigonometric series for `Real.multipleClausen` at weight $n \ge 2$:
$\mathrm{Cl}_n(\theta) = \sum_{k=0}^\infty \sin((k + 1)\theta) / (k + 1)^n$ for even $n$, and
$\sum_{k=0}^\infty \cos((k + 1)\theta) / (k + 1)^n$ for odd $n$. -/
theorem multipleClausen_singleton {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    multipleClausen [n] θ =
      if Even n then ∑' k : ℕ, Real.sin ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ n)
      else ∑' k : ℕ, Real.cos ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ n) := by
  have hsum := summable_exp_I_mul_div_pow hn θ
  rw [multipleClausen_def, List.sum_singleton, multiplePolylog_singleton]
  split_ifs with he
  · rw [Complex.im_tsum hsum]
    refine tsum_congr fun k ↦ ?_
    rw [show ((k + 1 : ℂ) ^ n) = (((k + 1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_im, (exp_I_mul_pow_re_im θ (k + 1)).2]; push_cast; rfl
  · rw [Complex.re_tsum hsum]
    refine tsum_congr fun k ↦ ?_
    rw [show ((k + 1 : ℂ) ^ n) = (((k + 1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, (exp_I_mul_pow_re_im θ (k + 1)).1]; push_cast; rfl

/-- Depth-$1$ trigonometric series for `Real.multipleGlaisher` at weight $n \ge 2$:
$\mathrm{Gl}_n(\theta) = \sum_{k=0}^\infty \cos((k + 1)\theta) / (k + 1)^n$ for even $n$, and
$\sum_{k=0}^\infty \sin((k + 1)\theta) / (k + 1)^n$ for odd $n$. -/
theorem multipleGlaisher_singleton {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    multipleGlaisher [n] θ =
      if Even n then ∑' k : ℕ, Real.cos ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ n)
      else ∑' k : ℕ, Real.sin ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ n) := by
  have hsum := summable_exp_I_mul_div_pow hn θ
  rw [multipleGlaisher_def, List.sum_singleton, multiplePolylog_singleton]
  split_ifs with he
  · rw [Complex.re_tsum hsum]
    refine tsum_congr fun k ↦ ?_
    rw [show ((k + 1 : ℂ) ^ n) = (((k + 1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, (exp_I_mul_pow_re_im θ (k + 1)).1]; push_cast; rfl
  · rw [Complex.im_tsum hsum]
    refine tsum_congr fun k ↦ ?_
    rw [show ((k + 1 : ℂ) ^ n) = (((k + 1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_im, (exp_I_mul_pow_re_im θ (k + 1)).2]; push_cast; rfl

end MultipleClausenGlaisher

section OneDimensionalEvaluations

private def nonzeroIntEquivSumNat : {m : ℤ // m ≠ 0} ≃ ℕ ⊕ ℕ where
  toFun m := if 0 < m.val then Sum.inl (m.val.toNat - 1) else Sum.inr ((-m.val).toNat - 1)
  invFun
    | Sum.inl k => ⟨(k + 1 : ℕ), by omega⟩
    | Sum.inr k => ⟨-((k + 1 : ℕ) : ℤ), by omega⟩
  left_inv m := by
    dsimp only; split_ifs with h
    · refine Subtype.ext ?_
      change ((m.val.toNat - 1 + 1 : ℕ) : ℤ) = m.val
      omega
    · have hlt : m.val < 0 := lt_of_le_of_ne (not_lt.mp h) m.property
      refine Subtype.ext ?_
      change -((((-m.val).toNat - 1 + 1 : ℕ)) : ℤ) = m.val
      omega
  right_inv
    | Sum.inl k => by simp
    | Sum.inr k => by simp

private lemma bilateral_exp_div_pow_eq {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (∑' m : {m : ℤ // m ≠ 0},
        Complex.exp (2 * (π : ℂ) * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ)) / ((m : ℤ) : ℂ) ^ n) =
      multiplePolylog [n] (Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ))) +
        (-1 : ℂ) ^ n * starRingEnd ℂ
          (multiplePolylog [n] (Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)))) := by
  let term : {m : ℤ // m ≠ 0} → ℂ := fun m ↦
    Complex.exp (2 * (π : ℂ) * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ)) / ((m : ℤ) : ℂ) ^ n
  let g : ℕ ⊕ ℕ → ℂ := fun c ↦ term (nonzeroIntEquivSumNat.symm c)
  have hsymm_inl : ∀ k : ℕ, (nonzeroIntEquivSumNat.symm (.inl k) : ℤ) = (k + 1 : ℕ) :=
    fun _ ↦ rfl
  have hsymm_inr : ∀ k : ℕ, (nonzeroIntEquivSumNat.symm (.inr k) : ℤ) = -((k + 1 : ℕ) : ℤ) :=
    fun _ ↦ rfl
  have hg_inl : g ∘ Sum.inl = fun k : ℕ ↦
      Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) ^ (k + 1) / ((k + 1 : ℂ) ^ n) := by
    ext k; dsimp only [g, term, Function.comp_apply]
    rw [hsymm_inl k, ← Complex.exp_natCast_mul]
    congr 1; · congr 1; push_cast; ring
    · push_cast; rfl
  have hg_inr : g ∘ Sum.inr = fun k : ℕ ↦
      (-1 : ℂ) ^ n *
        starRingEnd ℂ
          (Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) ^ (k + 1) / ((k + 1 : ℂ) ^ n)) := by
    ext k; dsimp only [g, term, Function.comp_apply]
    rw [hsymm_inr k, map_div₀, map_pow, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_natCast_mul, map_pow, map_add, map_natCast, map_one,
      Int.cast_neg, Int.cast_natCast]
    have hpow_neg : (-((k + 1 : ℕ) : ℂ)) ^ n = (-1 : ℂ) ^ n * ((k + 1 : ℂ) ^ n) := by
      rw [neg_eq_neg_one_mul, mul_pow]; push_cast; rfl
    have hexp_eq : Complex.exp (2 * (π : ℂ) * Complex.I * (-((k + 1 : ℕ) : ℂ)) * (x : ℂ)) =
        Complex.exp ((k + 1 : ℕ) * (-Complex.I * ((2 * π * x : ℝ) : ℂ))) := by
      congr 1; push_cast; ring
    have hn1_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hk1_ne : ((k + 1 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by exact_mod_cast Nat.succ_ne_zero k)
    have hsq1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [hpow_neg, hexp_eq]
    set E := Complex.exp ((k + 1 : ℕ) * (-Complex.I * ((2 * π * x : ℝ) : ℂ)))
    field_simp [hn1_ne, hk1_ne]
    linear_combination E * hsq1.symm
  have hsum_inl : Summable (g ∘ Sum.inl) := by
    rw [hg_inl]; exact summable_exp_I_mul_div_pow hn (2 * π * x)
  have hsum_inr : Summable (g ∘ Sum.inr) := by
    rw [hg_inr]
    have hconj : Summable (fun k : ℕ ↦ starRingEnd ℂ
        (Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) ^ (k + 1) / ((k + 1 : ℂ) ^ n))) := by
      refine Summable.of_norm ?_
      simpa only [RingHomIsometric.norm_map] using
        (summable_exp_I_mul_div_pow hn (2 * π * x)).norm
    exact hconj.mul_left ((-1 : ℂ) ^ n)
  change ∑' m, term m = _
  rw [← nonzeroIntEquivSumNat.symm.tsum_eq]
  change ∑' c, g c = _
  rw [hsum_inl.tsum_sum hsum_inr,
    show (∑' k : ℕ, g (.inl k)) = ∑' k : ℕ, (g ∘ Sum.inl) k from rfl,
    show (∑' k : ℕ, g (.inr k)) = ∑' k : ℕ, (g ∘ Sum.inr) k from rfl,
    hg_inl, hg_inr, tsum_mul_left, ← Complex.conj_tsum, ← multiplePolylog_singleton]

private lemma bernoulliFun_fract_eq_aeval {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliFun n (Int.fract x) = (Polynomial.bernoulli n).aeval x := by
  have haeval : ∀ y : ℝ, bernoulliFun n y = (Polynomial.bernoulli n).aeval y := fun y ↦ by
    rw [bernoulliFun, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [← haeval x]
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [Int.fract_one, bernoulliFun_eval_one, ite_eq_right (by omega : n ≠ 1), add_zero]
  · rw [Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]

/-- One-dimensional Glaisher evaluation in terms of Bernoulli polynomials: for $n \ge 2$ and
$x \in [0, 1]$,
$\mathrm{Gl}_n(2 \pi x) = \frac{2^{n - 1} (-1)^{1 + \lfloor n / 2 \rfloor}}{n!} B_n(x) \pi^n$. -/
theorem multipleGlaisher_singleton_two_pi_mul {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    multipleGlaisher [n] (2 * π * x) =
      2 ^ (n - 1) * (-1 : ℝ) ^ (1 + n / 2) / (n.factorial : ℝ) *
        (Polynomial.bernoulli n).aeval x * π ^ n := by
  have hsum := (Bernoulli.hasSum_exp_div_intCast_pow hn x).tsum_eq
  rw [bilateral_exp_div_pow_eq hn x, bernoulliFun_fract_eq_aeval hn hx] at hsum
  set z : ℂ := multiplePolylog [n] (Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)))
  have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsum_re := congrArg Complex.re hsum
    have hneg1 : (-1 : ℂ) ^ (m + m) = 1 := by
      simpa only [two_mul] using (even_two_mul m).neg_one_pow
    have hLHS : (z + (-1 : ℂ) ^ (m + m) * starRingEnd ℂ z).re = 2 * z.re := by
      rw [hneg1, one_mul, Complex.add_re, Complex.conj_re, two_mul]
    have hIpow : (Complex.I : ℂ) ^ (m + m) = ((-1 : ℝ) ^ m : ℂ) := by
      rw [← two_mul, pow_mul, Complex.I_sq]; push_cast; rfl
    have hRHS : (-(2 * (π : ℂ) * Complex.I) ^ (m + m) / ((m + m).factorial : ℂ) *
        ((Polynomial.bernoulli (m + m)).aeval x : ℂ)).re =
        -(2 ^ (m + m) * π ^ (m + m) * (-1 : ℝ) ^ m / ((m + m).factorial : ℝ) *
          (Polynomial.bernoulli (m + m)).aeval x) := by
      have hrew : -(2 * (π : ℂ) * Complex.I) ^ (m + m) / ((m + m).factorial : ℂ) *
          ((Polynomial.bernoulli (m + m)).aeval x : ℂ) =
          ((-(2 ^ (m + m) * π ^ (m + m) * (-1 : ℝ) ^ m / ((m + m).factorial : ℝ) *
            (Polynomial.bernoulli (m + m)).aeval x) : ℝ) : ℂ) := by
        rw [mul_pow, mul_pow, hIpow]; push_cast; ring
      rw [hrew, Complex.ofReal_re]
    rw [hLHS, hRHS] at hsum_re
    have hev : Even [m + m].sum := by simp
    rw [multipleGlaisher_of_even hev]
    change z.re = _
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv, pow_add (-1 : ℝ) 1 m, pow_one]
    rw [hpow2] at hsum_re
    linear_combination (1 / 2 : ℝ) * hsum_re
  · have hsum_im := congrArg Complex.im hsum
    have hLHS : (z + (-1 : ℂ) ^ (2 * m + 1) * starRingEnd ℂ z).im = 2 * z.im := by
      rw [(odd_two_mul_add_one m).neg_one_pow, neg_one_mul, Complex.add_im, Complex.neg_im,
        Complex.conj_im]; ring
    have hIpow : (Complex.I : ℂ) ^ (2 * m + 1) = ((-1 : ℝ) ^ m : ℂ) * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; rfl
    have hRHS : (-(2 * (π : ℂ) * Complex.I) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ) *
        ((Polynomial.bernoulli (2 * m + 1)).aeval x : ℂ)).im =
        -(2 ^ (2 * m + 1) * π ^ (2 * m + 1) * (-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ) *
          (Polynomial.bernoulli (2 * m + 1)).aeval x) := by
      have hrew : -(2 * (π : ℂ) * Complex.I) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ) *
          ((Polynomial.bernoulli (2 * m + 1)).aeval x : ℂ) =
          ((-(2 ^ (2 * m + 1) * π ^ (2 * m + 1) * (-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ) *
            (Polynomial.bernoulli (2 * m + 1)).aeval x) : ℝ) : ℂ) * Complex.I := by
        rw [mul_pow, mul_pow, hIpow]; push_cast; ring
      rw [hrew, Complex.mul_I_im, Complex.ofReal_re]
    rw [hLHS, hRHS] at hsum_im
    have hod : Odd [2 * m + 1].sum := by simp
    rw [multipleGlaisher_of_odd hod]
    change z.im = _
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv, pow_add (-1 : ℝ) 1 m, pow_one]
    rw [hpow2] at hsum_im
    linear_combination (1 / 2 : ℝ) * hsum_im

private lemma cos_nat_mul_pi_div_three (k : ℕ) :
    Real.cos ((k : ℝ) * (π / 3)) =
      if k % 6 = 0 then 1
      else if k % 6 = 1 ∨ k % 6 = 5 then 1 / 2
      else if k % 6 = 2 ∨ k % 6 = 4 then -(1 / 2)
      else -1 := by
  have hmod : (k : ℝ) * (π / 3) = ((k % 6 : ℕ) : ℝ) * (π / 3) + ((k / 6 : ℕ) : ℝ) * (2 * π) := by
    have hk : k = 6 * (k / 6) + k % 6 := (Nat.div_add_mod k 6).symm
    have hkR : (k : ℝ) = 6 * ((k / 6 : ℕ) : ℝ) + ((k % 6 : ℕ) : ℝ) := by exact_mod_cast hk
    rw [hkR]; ring
  rw [hmod, show ((k / 6 : ℕ) : ℝ) * (2 * π) = (((k / 6 : ℕ) : ℤ) : ℝ) * (2 * π) by push_cast; rfl,
    Real.cos_add_int_mul_two_pi]
  have hlt : k % 6 < 6 := Nat.mod_lt k (by decide)
  interval_cases h : k % 6
  · simp
  · simp [Real.cos_pi_div_three]
  · simp [show (2 : ℝ) * (π / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  · simp [show (3 : ℝ) * (π / 3) = π by ring]
  · simp [show (4 : ℝ) * (π / 3) = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  · simp [show (5 : ℝ) * (π / 3) = 2 * π - π / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]

private lemma cos_pi_div_three_indicator (m : ℕ) :
    Real.cos ((m : ℝ) * (π / 3)) =
      (1 / 2 : ℝ) * (1 - (if 2 ∣ m then (2 : ℝ) else 0) - (if 3 ∣ m then (3 : ℝ) else 0) +
        (if 6 ∣ m then (6 : ℝ) else 0)) := by
  rw [cos_nat_mul_pi_div_three]
  have h2 : 2 ∣ m ↔ m % 6 = 0 ∨ m % 6 = 2 ∨ m % 6 = 4 := by omega
  have h3 : 3 ∣ m ↔ m % 6 = 0 ∨ m % 6 = 3 := by omega
  have h6 : 6 ∣ m ↔ m % 6 = 0 := by omega
  have hlt : m % 6 < 6 := Nat.mod_lt m (by decide)
  interval_cases h : m % 6 <;> simp [h2, h3, h6] <;> norm_num

private lemma summable_one_div_add_one_pow {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℝ) ^ s)) := by
  have h := ((Real.summable_one_div_nat_pow (p := s)).mpr (by omega : 1 < s)).comp_injective
    (add_left_injective 1)
  exact h.congr fun m ↦ by simp

private lemma tsum_div_pow_dvd (s : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑' k : ℕ, if d ∣ (k + 1) then (1 : ℝ) / ((k + 1 : ℝ) ^ s) else 0) =
      (1 / (d : ℝ) ^ s) * multipleZeta [s] := by
  let f : ℕ → ℕ := fun j ↦ d * (j + 1) - 1
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    dsimp only [f] at h
    have h1 : 1 ≤ d * (j₁ + 1) := Nat.mul_pos hd (Nat.succ_pos j₁)
    have h2 : 1 ≤ d * (j₂ + 1) := Nat.mul_pos hd (Nat.succ_pos j₂)
    have hmul : d * (j₁ + 1) = d * (j₂ + 1) := by omega
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hd hmul)
  have hf_range : Set.range f = {k : ℕ | d ∣ (k + 1)} := by
    ext k; simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨j, rfl⟩
      have h1 : 1 ≤ d * (j + 1) := Nat.mul_pos hd (Nat.succ_pos j)
      rw [Nat.sub_add_cancel h1]; exact dvd_mul_right d (j + 1)
    · rintro ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra h0; push Not at h0; rw [Nat.lt_one_iff.mp h0, mul_zero] at hq; omega
      refine ⟨q - 1, ?_⟩
      rw [Nat.sub_add_cancel hq_pos, ← hq, Nat.add_sub_cancel]
  let g : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ s)
  have hind : (fun k : ℕ ↦ if d ∣ (k + 1) then g k else 0) = (Set.range f).indicator g := by
    ext k; rw [hf_range, Set.indicator_apply]; rfl
  change (∑' k : ℕ, if d ∣ (k + 1) then g k else 0) = _
  rw [hind, ← tsum_subtype (Set.range f) g, ← (Equiv.ofInjective f hf_inj).tsum_eq,
    multipleZeta_singleton, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hj : ((Equiv.ofInjective f hf_inj j : Set.range f) : ℕ) = d * (j + 1) - 1 := rfl
  dsimp only [g]
  rw [hj]
  have h1 : 1 ≤ d * (j + 1) := Nat.mul_pos hd (Nat.succ_pos j)
  have hcast : ((d * (j + 1) - 1 : ℕ) : ℝ) + 1 = ((d * (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel h1
  rw [hcast, Nat.cast_mul, mul_pow, Nat.cast_add, Nat.cast_one, one_div_mul_one_div]

/-- Odd one-dimensional Clausen evaluation at $\pi / 3$ in terms of `MultipleZeta.multipleZeta`:
for $n \ge 1$,
$\mathrm{Cl}_{2n + 1}(\pi / 3) = \frac{1}{2} (1 - 2^{-2n})(1 - 3^{-2n}) \zeta(2n + 1)$. -/
theorem multipleClausen_odd_pi_div_three_eq_multipleZeta {n : ℕ} (hn : 1 ≤ n) :
    multipleClausen [2 * n + 1] (π / 3) =
      (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(2 * n : ℤ))) * (1 - (3 : ℝ) ^ (-(2 * n : ℤ))) *
        multipleZeta [2 * n + 1] := by
  have hs : 2 ≤ 2 * n + 1 := by omega
  rw [multipleClausen_singleton hs (π / 3),
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one n))]
  have hsum_base : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * n + 1))) :=
    summable_one_div_add_one_pow hs
  have hsum_dvd : ∀ d : ℕ,
      Summable (fun k : ℕ ↦ if d ∣ (k + 1) then (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * n + 1)) else 0) :=
    fun d ↦ Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> [exact le_rfl; positivity]) hsum_base
  have hrewrite : (fun k : ℕ ↦ Real.cos ((k + 1 : ℝ) * (π / 3)) / ((k + 1 : ℝ) ^ (2 * n + 1))) =
      fun k : ℕ ↦ (1 / 2 : ℝ) *
        ((((1 : ℝ) / ((k + 1 : ℝ) ^ (2 * n + 1)) -
            (2 : ℝ) * (if 2 ∣ (k + 1) then (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * n + 1)) else 0)) -
          (3 : ℝ) * (if 3 ∣ (k + 1) then (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * n + 1)) else 0)) +
          (6 : ℝ) * (if 6 ∣ (k + 1) then (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * n + 1)) else 0)) := by
    ext k
    have hcos := cos_pi_div_three_indicator (k + 1)
    rw [Nat.cast_add, Nat.cast_one] at hcos
    rw [hcos]
    split_ifs <;> ring
  rw [hrewrite, tsum_mul_left,
    (((hsum_base.sub ((hsum_dvd 2).mul_left 2)).sub ((hsum_dvd 3).mul_left 3)).tsum_add
      ((hsum_dvd 6).mul_left 6)),
    ((hsum_base.sub ((hsum_dvd 2).mul_left 2)).tsum_sub ((hsum_dvd 3).mul_left 3)),
    hsum_base.tsum_sub ((hsum_dvd 2).mul_left 2),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    ← multipleZeta_singleton (2 * n + 1),
    tsum_div_pow_dvd (2 * n + 1) (by decide : 0 < 2),
    tsum_div_pow_dvd (2 * n + 1) (by decide : 0 < 3),
    tsum_div_pow_dvd (2 * n + 1) (by decide : 0 < 6)]
  have h2z : (2 : ℝ) ^ (-(2 * n : ℤ)) = 1 / (2 : ℝ) ^ (2 * n) := by
    rw [show (-(2 * n : ℤ)) = -(((2 * n : ℕ) : ℤ)) by push_cast; rfl, zpow_neg, zpow_natCast,
      one_div]
  have h3z : (3 : ℝ) ^ (-(2 * n : ℤ)) = 1 / (3 : ℝ) ^ (2 * n) := by
    rw [show (-(2 * n : ℤ)) = -(((2 * n : ℕ) : ℤ)) by push_cast; rfl, zpow_neg, zpow_natCast,
      one_div]
  rw [h2z, h3z]
  have h6 : ((6 : ℕ) : ℝ) ^ (2 * n + 1) = (2 : ℝ) ^ (2 * n + 1) * (3 : ℝ) ^ (2 * n + 1) := by
    rw [show ((6 : ℕ) : ℝ) = (2 : ℝ) * 3 by norm_num, mul_pow]
  rw [h6]
  norm_num only [Nat.cast_ofNat]
  rw [pow_succ (2 : ℝ) (2 * n), pow_succ (3 : ℝ) (2 * n)]
  have h2ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have h3ne : (3 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  field_simp [h2ne, h3ne]; ring

/-- Odd one-dimensional Clausen evaluation at $\pi / 3$ in terms of `riemannZeta`:
for $n \ge 1$,
$\mathrm{Cl}_{2n+1}(\pi / 3) = \frac{1}{2} (1 - 2^{-2n})(1 - 3^{-2n}) \mathrm{Re}\,\zeta(2n+1)$. -/
theorem multipleClausen_odd_pi_div_three {n : ℕ} (hn : 1 ≤ n) :
    multipleClausen [2 * n + 1] (π / 3) =
      (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(2 * n : ℤ))) * (1 - (3 : ℝ) ^ (-(2 * n : ℤ))) *
        (riemannZeta (2 * n + 1 : ℕ)).re := by
  rw [multipleClausen_odd_pi_div_three_eq_multipleZeta hn,
    ← Complex.ofReal_re (multipleZeta [2 * n + 1]),
    multipleZeta_singleton_eq_riemannZeta (by omega : 2 ≤ 2 * n + 1)]

end OneDimensionalEvaluations

end Real
