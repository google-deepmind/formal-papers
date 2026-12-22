module

public import PaperLib.NumberTheory.LSeries.LerchZeta

import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.NumberTheory.LSeries.HurwitzZeta.Values

/-!
# Special Value of the Hurwitz Zeta Function at Zero

This module proves the classical formula $\zeta(0, a) = \frac{1}{2} - a$ for $a \in (0, 1]$
(`HurwitzZeta.hurwitzZeta_zero_eq`) together with the conditionally convergent boundary evaluation
of the sine zeta function at $s = 1$, closing the $k = 0$ case left open by absolute-convergence
Fourier methods.

The proof proceeds in four elementary steps:
1. **Exponential–Lerch bridge**: For every $a \in \mathbb{R}$ and every $s \in \mathbb{C}$ with
   $\mathrm{Re}(s) > 0$, `expZeta (a : UnitAddCircle) s = cexp (2 * π * I * a) * lerchZeta a 1 s`.
   For $a \in \mathbb{Z}$ both sides equal `riemannZeta s`; for $a \notin \mathbb{Z}$ they agree
   on $\{\mathrm{Re}(s) > 1\}$ via their Dirichlet series and extend to the connected open
   half-plane $\{\mathrm{Re}(s) > 0\}$ by the identity theorem for holomorphic functions.
2. **Ordered Abel convergence on $\mathrm{Re}(s) > 0$**: For $a \notin \mathbb{Z}$, finite Abel
   summation by parts together with the uniform geometric partial-sum bound `norm_lerchExpSum_le`
   gives ordered convergence of $\sum_{n=0}^{N-1} e^{2\pi i n a} / (n + \beta)^s$ to
   `lerchZeta a β s` and of $\sum_{m=1}^{M} e^{2\pi i m a} / m^s$ to `expZeta a s` throughout
   $\mathrm{Re}(s) > 0$, in particular at $s = 1$.
3. **Sine zeta at $s = 1$**: Combining the ordered limits at $a$ and $1 - a$ through `sinZeta_eq`
   identifies the partial sums $\sum_{m=1}^{M} \sin(2\pi m a) / m$ with
   $-\pi \cdot \mathrm{lerchFourierSymmSum}\,M\,a$, whose pointwise limit yields
   `sinZeta (a : UnitAddCircle) 1 = π * (1 / 2 - a)` for $a \in (0, 1)$ (and $0$ for
   $a \in \mathbb{Z}$).
4. **Hurwitz zeta at $s = 0$**: Applying the odd functional equation `hurwitzZetaOdd_one_sub` at
   $s = 1$ gives `hurwitzZetaOdd a 0 = sinZeta a 1 / π`, and combining with
   `hurwitzZetaEven_apply_zero` yields `hurwitzZeta (a : UnitAddCircle) 0 = 1 / 2 - a` on
   $(0, 1]$, together with reflection identities, explicit rational evaluations at
   $a = 1/2, 1/4, 3/4$, and endpoint sharpness at $a = 0$ where
   `hurwitzZeta (0 : UnitAddCircle) 0 = -1 / 2 ≠ 1 / 2`.

## Main declarations

- `HurwitzZeta.expZeta_eq_exp_mul_lerchZeta`: analytic bridge
  `expZeta (a : UnitAddCircle) s = cexp (2 * π * I * a) * lerchZeta a 1 s` for all
  $a \in \mathbb{R}$ and $\mathrm{Re}(s) > 0$.
- `HurwitzZeta.expZeta_half_one`, `HurwitzZeta.expZeta_half_zero_ne_exp_mul_lerchZeta`:
  concrete evaluation `expZeta (1 / 2) 1 = -log 2` and sharpness of $\mathrm{Re}(s) > 0$ at $s = 0$.
- `HurwitzZeta.tendsto_sum_range_lerchZeta_of_re_pos`,
  `HurwitzZeta.tendsto_sum_Icc_expZeta_of_re_pos`, `HurwitzZeta.tendsto_sum_Icc_expZeta_one`,
  `HurwitzZeta.tendsto_sum_Icc_expZeta_one_of_mem_Ioo`: ordered partial-sum convergence of
  `lerchZeta` and `expZeta` on $\mathrm{Re}(s) > 0$ and at $s = 1$ for non-integer parameters.
- `HurwitzZeta.sinZeta_zero_left`, `HurwitzZeta.tendsto_sum_Icc_sinZeta_one`,
  `HurwitzZeta.sinZeta_one_eq`, `HurwitzZeta.cosZeta_half_one`: exact evaluation of `sinZeta a 1`
  (and ordered sine-series limit) for all $a \in \mathbb{R}$, plus `cosZeta (1 / 2) 1 = -log 2`.
- `HurwitzZeta.hurwitzZetaOdd_zero_left`, `HurwitzZeta.hurwitzZetaOdd_apply_zero`,
  `HurwitzZeta.hurwitzZetaOdd_zero_of_mem_Ioo`, `HurwitzZeta.hurwitzZetaOdd_zero_eq`:
  exact evaluation of the odd Hurwitz zeta function at $s = 0$.
- `HurwitzZeta.hurwitzZeta_zero_eq`, `HurwitzZeta.hurwitzZeta_zero_of_mem_Ioo`,
  `HurwitzZeta.hurwitzZeta_zero_of_mem_Ico`, `HurwitzZeta.hurwitzZeta_zero_eq_fract`:
  exact evaluation $\zeta(0, a) = \frac{1}{2} - a$ for $a \in (0, 1]$ and piecewise formulas on
  $[0, 1)$ and $\mathbb{R}$.
- `HurwitzZeta.hurwitzZeta_zero_sub_one_sub`, `HurwitzZeta.hurwitzZeta_zero_add_one_sub`,
  `HurwitzZeta.hurwitzZeta_zero_one_half`, `HurwitzZeta.hurwitzZeta_zero_one_fourth`,
  `HurwitzZeta.hurwitzZeta_zero_three_fourths`, `HurwitzZeta.hurwitzZeta_zero_apply_zero`,
  `HurwitzZeta.hurwitzZeta_zero_apply_zero_ne_one_half`: reflection identities, concrete rational
  values, and endpoint sharpness at $a = 0$.

## References

* Anik Chakraborty, *Pin Equivariance and Local Dirac Boundary Problems on the Flat Mobius
  Band*, arXiv:2610.03745 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Set Filter
open scoped Topology

namespace HurwitzZeta

/-! ### Private arithmetic, circle, and topology helpers -/

private lemma not_int_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : ∀ k : ℤ, a ≠ k := by
  intro k hk
  have h0 : (0 : ℤ) < k := by exact_mod_cast hk ▸ ha.1
  have h1 : k < 1 := by exact_mod_cast hk ▸ ha.2
  omega

private lemma unitAddCircle_ne_zero_of_not_int {a : ℝ} (ha : ∀ k : ℤ, a ≠ k) :
    (a : UnitAddCircle) ≠ 0 := by
  intro h
  rcases (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h with ⟨k, hk⟩
  rw [zsmul_one] at hk
  exact ha k hk.symm

private lemma coe_intCast_unitAddCircle (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩

private lemma coe_one_sub_unitAddCircle (a : ℝ) :
    ((1 - a : ℝ) : UnitAddCircle) = -(a : UnitAddCircle) := by
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [QuotientAddGroup.mk_sub, h1, zero_sub]

private lemma coe_fract_unitAddCircle (a : ℝ) :
    ((Int.fract a : ℝ) : UnitAddCircle) = (a : UnitAddCircle) := by
  conv_rhs => rw [← Int.fract_add_floor a]
  rw [QuotientAddGroup.mk_add, coe_intCast_unitAddCircle, add_zero]

private lemma convex_re_pos : Convex ℝ {s : ℂ | 0 < s.re} := by
  intro x hx y hy u v hu hv huv
  change 0 < (u • x + v • y).re
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · have hv1 : v = 1 := by linarith
    rw [hv1, zero_mul, zero_add, one_mul]
    exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos hu' hx) (mul_nonneg hv (le_of_lt hy))

private lemma sum_Icc_one_eq_sum_range_succ (M : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 M, f m = ∑ n ∈ Finset.range M, f (n + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), Finset.sum_range_succ, ih]

private lemma tendsto_ofReal_add_cpow_neg_zero {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + β : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun n : ℕ ↦ ‖(((n : ℝ) + β : ℝ) : ℂ) ^ (-s)‖) =
      fun n : ℕ ↦ ((n : ℝ) + β) ^ (-s.re) := by
    ext n
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  rw [hnorm]
  exact (tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ### 1. Exponential–Lerch zeta bridge on `Re(s) > 0` -/

private lemma expZeta_eq_exp_mul_lerchZeta_of_one_lt_re (a : ℝ) {s : ℂ} (hs : 1 < s.re) :
    expZeta (a : UnitAddCircle) s =
      Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchZeta a 1 s := by
  have h0 : Complex.exp (2 * (π : ℂ) * I * (a : ℂ) * (0 : ℕ)) / ((0 : ℕ) : ℂ) ^ s = 0 := by
    rw [Nat.cast_zero, zero_cpow (ne_zero_of_one_lt_re hs), div_zero]
  have hexp : HasSum
      (fun n : ℕ ↦ Complex.exp (2 * (π : ℂ) * I * (a : ℂ) * ((n + 1 : ℕ) : ℂ)) /
        ((n + 1 : ℕ) : ℂ) ^ s)
      (expZeta (a : UnitAddCircle) s) := by
    have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      Complex.exp (2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ)) / (n : ℂ) ^ s) 1).mpr
      (hasSum_expZeta_of_one_lt_re a hs)
    simpa only [Finset.sum_range_one, h0, sub_zero] using hshift
  have hlerch : HasSum
      (fun n : ℕ ↦ Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
        (Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (a : ℂ)) / (((n : ℝ) + 1 : ℝ) : ℂ) ^ s))
      (Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchZeta a 1 s) :=
    (hasSum_lerchZeta_of_one_lt_re a zero_lt_one hs).mul_left _
  have hcongr : (fun n : ℕ ↦ Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
        (Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (a : ℂ)) / (((n : ℝ) + 1 : ℝ) : ℂ) ^ s)) =
      fun n : ℕ ↦ Complex.exp (2 * (π : ℂ) * I * (a : ℂ) * ((n + 1 : ℕ) : ℂ)) /
        ((n + 1 : ℕ) : ℂ) ^ s := by
    ext n
    rw [mul_div_assoc', ← Complex.exp_add]
    congr 2
    · push_cast; ring
    · push_cast; rfl
  rw [hcongr] at hlerch
  exact hexp.unique hlerch

/-- **Analytic bridge between `expZeta` and `lerchZeta` on the open right half-plane**:
for every $a \in \mathbb{R}$ and every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$,
`expZeta (a : UnitAddCircle) s = cexp (2 * π * I * a) * lerchZeta a 1 s`. -/
theorem expZeta_eq_exp_mul_lerchZeta (a : ℝ) {s : ℂ} (hs : 0 < s.re) :
    expZeta (a : UnitAddCircle) s =
      Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchZeta a 1 s := by
  by_cases ha : ∃ k : ℤ, a = k
  · rcases ha with ⟨k, rfl⟩
    have hexp1 : Complex.exp (2 * (π : ℂ) * I * ((k : ℝ) : ℂ)) = 1 := by
      rw [show 2 * (π : ℂ) * I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [coe_intCast_unitAddCircle, expZeta_zero, hexp1, one_mul,
      lerchZeta_int_eq_hurwitzZeta k ⟨zero_lt_one, le_rfl⟩ s,
      show ((1 : ℝ) : UnitAddCircle) = 0 by simp,
      hurwitzZeta_zero]
  · have hnot : ∀ k : ℤ, a ≠ k := fun k hk ↦ ha ⟨k, hk⟩
    have ha0 : (a : UnitAddCircle) ≠ 0 := unitAddCircle_ne_zero_of_not_int hnot
    let U : Set ℂ := {z : ℂ | 0 < z.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ expZeta (a : UnitAddCircle) z) U :=
      (differentiable_expZeta_of_ne_zero ha0).differentiableOn.analyticOnNhd hU_open
    have hg : AnalyticOnNhd ℂ
        (fun z : ℂ ↦ Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchZeta a 1 z) U :=
      ((differentiableOn_const _).mul
        (differentiableOn_lerchZeta_of_not_int hnot zero_lt_one)).analyticOnNhd hU_open
    have h2 : (2 : ℂ) ∈ U := by simp [U]
    have hev : (fun z : ℂ ↦ expZeta (a : UnitAddCircle) z) =ᶠ[𝓝 (2 : ℂ)]
        (fun z : ℂ ↦ Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchZeta a 1 z) := by
      have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := hopen1.mem_nhds (by simp)
      exact Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{z : ℂ | 1 < z.re}, hmem, fun z hz ↦ expZeta_eq_exp_mul_lerchZeta_of_one_lt_re a hz⟩
    exact hf.eqOn_of_preconnected_of_eventuallyEq hg convex_re_pos.isPreconnected h2 hev hs

/-- Explicit evaluation at the midpoint: `expZeta (1 / 2) 1 = -log 2`, corresponding to the
alternating harmonic series $\sum_{m=1}^{\infty} (-1)^m / m = -\log 2$. -/
theorem expZeta_half_one :
    expZeta ((1 / 2 : ℝ) : UnitAddCircle) 1 = -(Real.log 2 : ℂ) := by
  rw [expZeta_eq_exp_mul_lerchZeta (1 / 2 : ℝ) (by simp : 0 < (1 : ℂ).re),
    lerchZeta_half_one_one,
    show 2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = (π : ℂ) * I by push_cast; ring,
    Complex.exp_pi_mul_I, neg_one_mul]

/-- The sine zeta function vanishes identically at $0 \in \mathbb{R} / \mathbb{Z}$. -/
@[simp] theorem sinZeta_zero_left (s : ℂ) : sinZeta (0 : UnitAddCircle) s = 0 := by
  have h := sinZeta_neg (0 : UnitAddCircle) s
  rw [neg_zero] at h
  exact eq_neg_iff_add_eq_zero.mp h |> fun h2 ↦
    mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination h2)

/-- Sharpness of the half-plane condition $\mathrm{Re}(s) > 0$ in
`expZeta_eq_exp_mul_lerchZeta`: at $a = 1 / 2$ and $s = 0$, the left-hand side equals $-1 / 2$
whereas the right-hand side vanishes because `lerchZeta` is guarded to $0$ on
$\mathrm{Re}(s) \le 0$. -/
theorem expZeta_half_zero_ne_exp_mul_lerchZeta :
    expZeta ((1 / 2 : ℝ) : UnitAddCircle) 0 ≠
      Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) * lerchZeta (1 / 2) 1 0 := by
  have hnot : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k := not_int_of_mem_Ioo ⟨by norm_num, by norm_num⟩
  have hneg : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← coe_one_sub_unitAddCircle]
    norm_num
  have hsin : sinZeta ((1 / 2 : ℝ) : UnitAddCircle) 0 = 0 := by
    have h := sinZeta_neg ((1 / 2 : ℝ) : UnitAddCircle) 0
    rw [hneg] at h
    exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination h)
  rw [expZeta, cosZeta_apply_zero, hsin, mul_zero, add_zero,
    lerchZeta_of_not_int_of_re_nonpos hnot 1 (by simp : (0 : ℂ).re ≤ 0), mul_zero]
  norm_num

/-! ### 2. Ordered Abel convergence on `Re(s) > 0` and at `s = 1` -/

/-- For every non-integer $a \in \mathbb{R}$, every $\beta > 0$, and every $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 0$, the ordered partial sums of the Lerch Dirichlet series converge to
`lerchZeta a β s`. -/
theorem tendsto_sum_range_lerchZeta_of_re_pos {a : ℝ} (ha : ∀ k : ℤ, a ≠ k)
    {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (a : ℂ)) / (((n : ℝ) + β : ℝ) : ℂ) ^ s)
      atTop (𝓝 (lerchZeta a β s)) := by
  set ζ : ℂ := Complex.exp (2 * (π : ℂ) * I * (a : ℂ))
  have habel : ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (a : ℂ)) / (((n : ℝ) + β : ℝ) : ℂ) ^ s) =
      (∑ n ∈ Finset.range N, lerchExpSum a (n + 1) *
        ((((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s))) +
      lerchExpSum a N * (((N : ℝ) + β : ℝ) : ℂ) ^ (-s) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hpow : Complex.exp (2 * (π : ℂ) * I * (N : ℂ) * (a : ℂ)) = ζ ^ N := by
        dsimp only [ζ]
        rw [← Complex.exp_natCast_mul]
        congr 1
        ring
      have hS : lerchExpSum a (N + 1) = lerchExpSum a N + ζ ^ N := by
        rw [lerchExpSum_def, lerchExpSum_def, Finset.sum_range_succ]
      rw [hpow, div_eq_mul_inv, ← cpow_neg,
        show (((N + 1 : ℕ) : ℝ) + β) = (N : ℝ) + 1 + β by push_cast; ring, hS]
      ring
  have hbdy : Tendsto (fun N : ℕ ↦ lerchExpSum a N * (((N : ℝ) + β : ℝ) : ℂ) ^ (-s))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun N : ℕ ↦
        (2 / ‖1 - ζ‖) * ‖(((N : ℝ) + β : ℝ) : ℂ) ^ (-s)‖) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_ofReal_add_cpow_neg_zero hβ hs)).const_mul (2 / ‖1 - ζ‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hzero
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_lerchExpSum_le ha N) (norm_nonneg _)
  simp_rw [habel]
  rw [lerchZeta_of_not_int_of_re_pos ha hβ hs, ← add_zero (∑' n : ℕ, _)]
  exact (summable_lerchAbelTerm ha hβ hs).hasSum.tendsto_sum_nat.add hbdy

/-- For every non-integer $a \in \mathbb{R}$ and every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$,
the ordered partial sums $\sum_{m=1}^{M} e^{2\pi i m a} / m^s$ converge to
`expZeta (a : UnitAddCircle) s`. -/
theorem tendsto_sum_Icc_expZeta_of_re_pos {a : ℝ} (ha : ∀ k : ℤ, a ≠ k)
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M,
        Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (a : ℂ)) / (m : ℂ) ^ s)
      atTop (𝓝 (expZeta (a : UnitAddCircle) s)) := by
  have hmul := (tendsto_sum_range_lerchZeta_of_re_pos ha zero_lt_one hs).const_mul
    (Complex.exp (2 * (π : ℂ) * I * (a : ℂ)))
  rw [← expZeta_eq_exp_mul_lerchZeta a hs] at hmul
  refine hmul.congr fun M ↦ ?_
  rw [Finset.mul_sum, sum_Icc_one_eq_sum_range_succ]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_div_assoc', ← Complex.exp_add]
  congr 2
  · push_cast; ring
  · push_cast; rfl

/-- Ordered Abel convergence of `expZeta` at $s = 1$: for every non-integer $a \in \mathbb{R}$,
$\sum_{m=1}^{M} e^{2\pi i m a} / m \to \mathrm{expZeta}(a, 1)$ as $M \to \infty$. -/
theorem tendsto_sum_Icc_expZeta_one {a : ℝ} (ha : ∀ k : ℤ, a ≠ k) :
    Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M,
        Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (a : ℂ)) / (m : ℂ))
      atTop (𝓝 (expZeta (a : UnitAddCircle) 1)) := by
  simpa only [cpow_one] using tendsto_sum_Icc_expZeta_of_re_pos ha (by simp : 0 < (1 : ℂ).re)

/-- Specialization of `tendsto_sum_Icc_expZeta_one` to $a \in (0, 1)$. -/
theorem tendsto_sum_Icc_expZeta_one_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M,
        Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (a : ℂ)) / (m : ℂ))
      atTop (𝓝 (expZeta (a : UnitAddCircle) 1)) :=
  tendsto_sum_Icc_expZeta_one (not_int_of_mem_Ioo ha)

/-! ### 3. Exact evaluation of `sinZeta` at `s = 1` -/

private lemma neg_pi_mul_lerchFourierSymmSum (M : ℕ) (a : ℝ) :
    -(π : ℂ) * Bernoulli.lerchFourierSymmSum M a =
      ∑ m ∈ Finset.Icc 1 M, (Real.sin (2 * π * (m : ℝ) * a) : ℂ) / (m : ℂ) := by
  rw [Bernoulli.lerchFourierSymmSum_eq_sin_sum]
  push_cast
  rw [mul_neg, neg_mul, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Exact formula for `sinZeta (a : UnitAddCircle) 1` valid for all $a \in \mathbb{R}$: it equals
$0$ when $a \in \mathbb{Z}$ ($\{a\} = 0$) and $\pi (1 / 2 - \{a\})$ otherwise. -/
theorem sinZeta_one_eq (a : ℝ) :
    sinZeta (a : UnitAddCircle) 1 =
      if Int.fract a = 0 then (0 : ℂ) else (π : ℂ) * (1 / 2 - ((Int.fract a : ℝ) : ℂ)) := by
  rw [← coe_fract_unitAddCircle a]
  split_ifs with hfr
  · rw [hfr, QuotientAddGroup.mk_zero, sinZeta_zero_left]
  · exact sinZeta_one_of_mem_Ioo
      ⟨lt_of_le_of_ne (Int.fract_nonneg a) (Ne.symm hfr), Int.fract_lt_one a⟩

/-- Ordered convergence of the Fourier sine series $\sum_{m=1}^{M} \sin(2\pi m a) / m$ to
`sinZeta (a : UnitAddCircle) 1` for every $a \in \mathbb{R}$. -/
theorem tendsto_sum_Icc_sinZeta_one (a : ℝ) :
    Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, (Real.sin (2 * π * (m : ℝ) * a) : ℂ) / (m : ℂ))
      atTop (𝓝 (sinZeta (a : UnitAddCircle) 1)) := by
  by_cases hfr : Int.fract a = 0
  · have haZ : a = (⌊a⌋ : ℝ) := by linarith [Int.fract_add_floor a]
    have hsum0 : ∀ M : ℕ,
        ∑ m ∈ Finset.Icc 1 M, (Real.sin (2 * π * (m : ℝ) * a) : ℂ) / (m : ℂ) = 0 := fun M ↦ by
      rw [← neg_pi_mul_lerchFourierSymmSum, haZ, Bernoulli.lerchFourierSymmSum_intCast, mul_zero]
    simp_rw [hsum0, sinZeta_one_eq, ite_eq_left hfr]
    exact tendsto_const_nhds
  · have hfour := (Bernoulli.tendsto_lerchFourierSymmSum_of_fract_ne_zero hfr).const_mul (-(π : ℂ))
    rw [bernoulliFun_one] at hfour
    have htarget : -(π : ℂ) * (((Int.fract a - 1 / 2 : ℝ) : ℂ)) =
        sinZeta (a : UnitAddCircle) 1 := by
      rw [sinZeta_one_eq, ite_eq_right hfr]
      push_cast
      ring
    rw [htarget] at hfour
    exact hfour.congr fun M ↦ neg_pi_mul_lerchFourierSymmSum M a

/-- Explicit evaluation of the cosine zeta function at the midpoint:
`cosZeta (1 / 2) 1 = -log 2`. -/
theorem cosZeta_half_one :
    cosZeta ((1 / 2 : ℝ) : UnitAddCircle) 1 = -(Real.log 2 : ℂ) := by
  have hsin : sinZeta ((1 / 2 : ℝ) : UnitAddCircle) 1 = 0 := by
    rw [sinZeta_one_of_mem_Ioo ⟨by norm_num, by norm_num⟩]
    push_cast
    ring
  have hexp := expZeta_half_one
  rw [expZeta, hsin, mul_zero, add_zero] at hexp
  exact hexp

/-! ### 4. Special values of `hurwitzZetaOdd` and `hurwitzZeta` at `s = 0` -/

/-- The odd Hurwitz zeta function vanishes identically at $0 \in \mathbb{R} / \mathbb{Z}$. -/
@[simp] theorem hurwitzZetaOdd_zero_left (s : ℂ) : hurwitzZetaOdd (0 : UnitAddCircle) s = 0 := by
  have h := hurwitzZetaOdd_neg (0 : UnitAddCircle) s
  rw [neg_zero] at h
  exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination h)

/-- Functional-equation relation at $s = 0$ for the odd Hurwitz zeta function:
`hurwitzZetaOdd a 0 = sinZeta a 1 / π` for every $a \in \mathbb{R} / \mathbb{Z}$. -/
theorem hurwitzZetaOdd_apply_zero (a : UnitAddCircle) :
    hurwitzZetaOdd a 0 = sinZeta a 1 / (π : ℂ) := by
  have h1 : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congr_arg Complex.re hn
    simp only [one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfe := hurwitzZetaOdd_one_sub a h1
  rw [sub_self, cpow_neg_one, Complex.Gamma_one, mul_one, mul_one, Complex.sin_pi_div_two,
    mul_one] at hfe
  rw [hfe]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- For every $a \in (0, 1)$, `hurwitzZetaOdd (a : UnitAddCircle) 0 = 1 / 2 - a`. -/
theorem hurwitzZetaOdd_zero_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    hurwitzZetaOdd (a : UnitAddCircle) 0 = 1 / 2 - (a : ℂ) :=
  hurwitzZetaOdd_apply_zero_of_mem_Ioo ha

/-- Exact formula for `hurwitzZetaOdd (a : UnitAddCircle) 0` valid for all $a \in \mathbb{R}$:
it equals $0$ when $\{a\} = 0$ and $1 / 2 - \{a\}$ otherwise. -/
theorem hurwitzZetaOdd_zero_eq (a : ℝ) :
    hurwitzZetaOdd (a : UnitAddCircle) 0 =
      if Int.fract a = 0 then (0 : ℂ) else 1 / 2 - ((Int.fract a : ℝ) : ℂ) := by
  rw [hurwitzZetaOdd_apply_zero, sinZeta_one_eq]
  split_ifs
  · simp
  · exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- **Special value of the Hurwitz zeta function at $s = 0$**: for every $a \in (0, 1]$,
$\zeta(0, a) = \frac{1}{2} - a$. -/
theorem hurwitzZeta_zero_eq {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    hurwitzZeta (a : UnitAddCircle) 0 = 1 / 2 - (a : ℂ) :=
  hurwitzZeta_apply_zero_of_mem_Ioc ha

/-- Open-interval specialization: for every $a \in (0, 1)$,
`hurwitzZeta (a : UnitAddCircle) 0 = 1 / 2 - a`. -/
theorem hurwitzZeta_zero_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    hurwitzZeta (a : UnitAddCircle) 0 = 1 / 2 - (a : ℂ) :=
  hurwitzZeta_apply_zero_of_mem_Ioc ⟨ha.1, ha.2.le⟩

/-- Left-closed interval formula on $[0, 1)$: `hurwitzZeta (a : UnitAddCircle) 0` equals $-1 / 2$
at $a = 0$ and $1 / 2 - a$ for $a \in (0, 1)$. -/
theorem hurwitzZeta_zero_of_mem_Ico {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    hurwitzZeta (a : UnitAddCircle) 0 = if a = 0 then (-1 / 2 : ℂ) else 1 / 2 - (a : ℂ) := by
  split_ifs with h0
  · subst h0
    rw [QuotientAddGroup.mk_zero, hurwitzZeta_zero, riemannZeta_zero]
  · exact hurwitzZeta_zero_of_mem_Ioo ⟨lt_of_le_of_ne ha.1 (Ne.symm h0), ha.2⟩

/-- Global formula for `hurwitzZeta (a : UnitAddCircle) 0` valid for all $a \in \mathbb{R}$:
it equals $-1 / 2$ when $\{a\} = 0$ ($a \in \mathbb{Z}$) and $1 / 2 - \{a\}$ otherwise. -/
theorem hurwitzZeta_zero_eq_fract (a : ℝ) :
    hurwitzZeta (a : UnitAddCircle) 0 =
      if Int.fract a = 0 then (-1 / 2 : ℂ) else 1 / 2 - ((Int.fract a : ℝ) : ℂ) := by
  rw [← coe_fract_unitAddCircle a]
  exact hurwitzZeta_zero_of_mem_Ico ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩

/-- Antisymmetric reflection identity at $s = 0$: for every $a \in (0, 1)$,
$\zeta(0, a) - \zeta(0, 1 - a) = 1 - 2 a$. -/
theorem hurwitzZeta_zero_sub_one_sub {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    hurwitzZeta (a : UnitAddCircle) 0 - hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) 0 =
      1 - 2 * (a : ℂ) := by
  have ha1 : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  rw [hurwitzZeta_zero_of_mem_Ioo ha, hurwitzZeta_zero_of_mem_Ioo ha1]
  push_cast
  ring

/-- Symmetric reflection cancellation at $s = 0$: for every $a \in (0, 1)$,
$\zeta(0, a) + \zeta(0, 1 - a) = 0$. -/
theorem hurwitzZeta_zero_add_one_sub {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    hurwitzZeta (a : UnitAddCircle) 0 + hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) 0 = 0 := by
  have ha1 : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  rw [hurwitzZeta_zero_of_mem_Ioo ha, hurwitzZeta_zero_of_mem_Ioo ha1]
  push_cast
  ring

/-- Concrete evaluation at $a = 1 / 2$: $\zeta(0, 1 / 2) = 0$. -/
theorem hurwitzZeta_zero_one_half :
    hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) 0 = 0 := by
  rw [hurwitzZeta_apply_zero_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

/-- Concrete evaluation at $a = 1 / 4$: $\zeta(0, 1 / 4) = 1 / 4$. -/
theorem hurwitzZeta_zero_one_fourth :
    hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) 0 = 1 / 4 := by
  rw [hurwitzZeta_apply_zero_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

/-- Concrete evaluation at $a = 3 / 4$: $\zeta(0, 3 / 4) = -1 / 4$. -/
theorem hurwitzZeta_zero_three_fourths :
    hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) 0 = -1 / 4 := by
  rw [hurwitzZeta_apply_zero_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

/-- Value at $a = 0 \in \mathbb{R} / \mathbb{Z}$: $\zeta(0, 0) = \zeta(0) = -1 / 2$. -/
theorem hurwitzZeta_zero_apply_zero :
    hurwitzZeta (0 : UnitAddCircle) 0 = -1 / 2 := by
  rw [hurwitzZeta_zero, riemannZeta_zero]

/-- Endpoint sharpness of `hurwitzZeta_zero_eq`: at $a = 0$, $\zeta(0, 0) = -1 / 2 \neq 1 / 2$,
so the half-open domain $(0, 1]$ cannot be enlarged to $[0, 1]$. -/
theorem hurwitzZeta_zero_apply_zero_ne_one_half :
    hurwitzZeta (0 : UnitAddCircle) 0 ≠ 1 / 2 := by
  rw [hurwitzZeta_zero_apply_zero]
  norm_num

end HurwitzZeta
