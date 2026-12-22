module

public import PaperLib.Analysis.QCalculus.Basic

/-!
# Jackson $q$-Bessel Functions and the Real-Order $q$-Bracket

Reusable Layer 3 theory of real-order $q$-brackets and Jackson's three $q$-Bessel functions over
$\mathbb{R}$, built on `PaperLib.Analysis.QCalculus.Basic`, `TauCeti.qPochhammer`, and
`TauCeti.qPochhammerInf`:

1. **Real-order $q$-bracket**: `qBracket` extending `QAnalogue.qInt` to arbitrary real orders
   $\nu \in \mathbb{R}$, with algebraic identities (`qBracket_zero`, `qBracket_one`,
   `qBracket_natCast`, `qBracket_neg`, `qBracket_add`, `qBracket_pos`) and bridges to the real
   power rules `qDeriv_rpow_eq_qBracket` and `qDerivInv_rpow_eq_qBracket`.
2. **Real-power $q$-Pochhammer nonvanishing**: positivity and nonvanishing of
   $(q^{\nu+1}; q)_n$ and $(q^{\nu+1}; q)_\infty$ for $0 < q < 1$ when $\nu > -1$ or more
   generally $\nu \notin \{-1, -2, \dots\}$.
3. **Jackson's three $q$-Bessel functions**: `jacksonQBessel1`, `jacksonQBessel2`,
   `jacksonQBessel3`, and the normalized second Jackson $q$-Bessel function
   `jacksonQBessel2Norm`, together with their basic hypergeometric representations
   (`jacksonQBessel1_eq_phi21`, `jacksonQBessel2_eq_phi01`, `jacksonQBessel3_eq_phi11`) and
   convergence (summability) of all four defining series.
4. **Three-term shift recurrence, Type II $q$-difference equation, integrating factor, and
   nonvanishing**: the canonical three-term $q$-shift recurrence for `jacksonQBessel2Norm`, its
   second-order Type II $q$-difference equation (`jacksonQBessel2Norm_qDiff_eq` and
   `isQDiffSolutionII_jacksonQBessel2Norm`), the associated Type II integrating factor
   `isQIntegratingFactorII_jacksonQBessel2NormWeight`, the first-order derivative relation
   `mul_qDeriv_jacksonQBessel2Norm_eq`, and the nonvanishing theorem
   `jacksonQBessel2Norm_ne_zero`.

## Main declarations

* `QCalculus.qBracket`, `QCalculus.qBracket_def`, `QCalculus.qBracket_zero`,
  `QCalculus.qBracket_one`, `QCalculus.qBracket_natCast`, `QCalculus.qBracket_neg`,
  `QCalculus.qBracket_add`, `QCalculus.qBracket_pos`, `QCalculus.qDeriv_rpow_eq_qBracket`,
  `QCalculus.qDerivInv_rpow_eq_qBracket`.
* `QCalculus.qPochhammer_rpow_pos`, `QCalculus.qPochhammer_rpow_ne_zero`,
  `QCalculus.qPochhammer_rpow_ne_zero_of_ne_neg_nat`,
  `QCalculus.qPochhammerInf_rpow_ne_zero_of_ne_neg_nat`.
* `QCalculus.jacksonQBessel1`, `QCalculus.jacksonQBessel2`, `QCalculus.jacksonQBessel3`,
  `QCalculus.jacksonQBessel2Norm`, `QCalculus.jacksonQBessel1_def`,
  `QCalculus.jacksonQBessel2_def`, `QCalculus.jacksonQBessel3_def`,
  `QCalculus.jacksonQBessel2Norm_def`, `QCalculus.jacksonQBessel2Norm_eq_tsum`,
  `QCalculus.jacksonQBessel1_eq_phi21`, `QCalculus.jacksonQBessel2_eq_phi01`,
  `QCalculus.jacksonQBessel3_eq_phi11`.
* `QCalculus.summable_jacksonQBessel1_term`, `QCalculus.summable_jacksonQBessel2_term`,
  `QCalculus.summable_jacksonQBessel3_term`, `QCalculus.summable_jacksonQBessel2Norm_term`.
* `QCalculus.jacksonQBessel2Norm_three_term_shift`, `QCalculus.jacksonQBessel2Norm_qDiff_eq`,
  `QCalculus.isQDiffSolutionII_jacksonQBessel2Norm`,
  `QCalculus.isQIntegratingFactorII_jacksonQBessel2NormWeight`,
  `QCalculus.mul_qDeriv_jacksonQBessel2Norm_eq`, `QCalculus.jacksonQBessel2Norm_ne_zero`.

## References

* G. E. Heragy, Z. S. I. Mansour, K. M. Oraby, *Indefinite $q$-integrals from a method using
  $q$-Ricatti equations*, arXiv:2203.01739 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

/-! ### Real-order $q$-bracket -/

section QBracket

/-- The real-order $q$-bracket $[\nu]_q = (1 - q^\nu) / (1 - q)$ on $\mathbb{R}$. -/
noncomputable def qBracket (q ν : ℝ) : ℝ := (1 - q ^ ν) / (1 - q)

theorem qBracket_def (q ν : ℝ) : qBracket q ν = (1 - q ^ ν) / (1 - q) := rfl

@[simp, grind =] theorem qBracket_zero (q : ℝ) : qBracket q 0 = 0 := by
  simp [qBracket_def]

/-- Evaluation $[1]_q = 1$ for $q \ne 1$. -/
theorem qBracket_one {q : ℝ} (hq : q ≠ 1) : qBracket q 1 = 1 := by
  rw [qBracket_def, Real.rpow_one, div_self (sub_ne_zero.mpr hq.symm)]

/-- Compatibility with `QAnalogue.qInt`: $[n]_q$ agrees with `QAnalogue.qInt q n` for $q \ne 1$. -/
theorem qBracket_natCast {q : ℝ} (hq : q ≠ 1) (n : ℕ) :
    qBracket q (n : ℝ) = QAnalogue.qInt q n := by
  rw [qBracket_def, Real.rpow_natCast, qInt_eq_one_sub_pow_div hq n]

/-- Negation law $[-\nu]_q = -q^{-\nu} [\nu]_q$ for $0 < q$. -/
theorem qBracket_neg {q : ℝ} (hq : 0 < q) (ν : ℝ) :
    qBracket q (-ν) = -q ^ (-ν) * qBracket q ν := by
  rw [qBracket_def, qBracket_def, neg_mul, ← mul_div_assoc, mul_sub, mul_one,
    ← Real.rpow_add hq, neg_add_cancel, Real.rpow_zero]; ring

/-- Addition law $[\mu + \nu]_q = [\mu]_q + q^\mu [\nu]_q$ for $0 < q$. -/
theorem qBracket_add {q : ℝ} (hq : 0 < q) (μ ν : ℝ) :
    qBracket q (μ + ν) = qBracket q μ + q ^ μ * qBracket q ν := by
  rw [qBracket_def, qBracket_def, qBracket_def, Real.rpow_add hq, ← mul_div_assoc, ← add_div]
  congr 1; ring

/-- Strict positivity $0 < [\nu]_q$ for $0 < q < 1$ and $0 < \nu$. -/
theorem qBracket_pos {q ν : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hν : 0 < ν) :
    0 < qBracket q ν :=
  div_pos (sub_pos.mpr (Real.rpow_lt_one hq₀.le hq₁ hν)) (sub_pos.mpr hq₁)

/-- Real power rule $D_q(t \mapsto t^\alpha)(x) = [\alpha]_q x^{\alpha - 1}$ for $0 \le q$,
$q \ne 1$, and $0 < x$. -/
theorem qDeriv_rpow_eq_qBracket {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≠ 1) (α : ℝ)
    {x : ℝ} (hx : 0 < x) :
    qDeriv q (fun t ↦ t ^ α) x = qBracket q α * x ^ (α - 1) :=
  qDeriv_rpow hq hq₁ α hx

/-- Dual real power rule $D_{q^{-1}}(t \mapsto t^\alpha)(x) = q^{1 - \alpha} [\alpha]_q
x^{\alpha - 1}$ for $0 < q$, $q \ne 1$, and $0 < x$. -/
theorem qDerivInv_rpow_eq_qBracket {q : ℝ} (hq : 0 < q) (hq₁ : q ≠ 1) (α : ℝ)
    {x : ℝ} (hx : 0 < x) :
    qDerivInv q (fun t ↦ t ^ α) x = q ^ (1 - α) * qBracket q α * x ^ (α - 1) := by
  rw [qDerivInv_rpow hq.le hq₁ α hx, qBracket_def]
  congr 1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have hq0 : q ≠ 0 := hq.ne'
  rw [Real.inv_rpow hq.le, ← Real.rpow_neg hq.le, Real.rpow_sub hq, Real.rpow_one,
    div_eq_mul_inv q (q ^ α), ← Real.rpow_neg hq.le,
    show 1 - q⁻¹ = -(1 - q) / q by field_simp [hq0]; ring]
  have hmul : q ^ (-α) * q ^ α = 1 := by rw [← Real.rpow_add hq, neg_add_cancel, Real.rpow_zero]
  field_simp [hq0, h1q]
  linear_combination hmul

end QBracket

/-! ### Real-power $q$-Pochhammer positivity and nonvanishing -/

section QPochhammerRpow

private theorem rpow_mul_pow_ne_one {q ν : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (k : ℕ) : q ^ (ν + 1) * q ^ k ≠ 1 := by
  intro hk
  rw [← Real.rpow_natCast q k, ← Real.rpow_add hq₀] at hk
  have hlog : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq₀ hq₁.ne
  have hzero : ν + 1 + (k : ℝ) = 0 := by
    have h1 := congrArg Real.log hk
    rw [Real.log_rpow hq₀, Real.log_one] at h1
    exact (mul_eq_zero.mp h1).resolve_right hlog
  exact hν k hzero

/-- Strict positivity $0 < (q^{\nu + 1}; q)_n$ for $0 < q < 1$ and $-1 < \nu$. -/
theorem qPochhammer_rpow_pos {q ν : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hν : -1 < ν) (n : ℕ) :
    0 < TauCeti.qPochhammer (q ^ (ν + 1)) q n :=
  TauCeti.qPochhammer_pos (Real.rpow_lt_one hq₀.le hq₁ (by linarith)) hq₀.le hq₁.le n

/-- Nonvanishing $(q^{\nu + 1}; q)_n \ne 0$ for $0 < q < 1$ and $-1 < \nu$. -/
theorem qPochhammer_rpow_ne_zero {q ν : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hν : -1 < ν) (n : ℕ) :
    TauCeti.qPochhammer (q ^ (ν + 1)) q n ≠ 0 :=
  (qPochhammer_rpow_pos hq₀ hq₁ hν n).ne'

/-- Nonvanishing $(q^{\nu + 1}; q)_n \ne 0$ for $0 < q < 1$ whenever
$\nu \notin \{-1, -2, \dots\}$. -/
theorem qPochhammer_rpow_ne_zero_of_ne_neg_nat {q ν : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (q ^ (ν + 1)) q n ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ rpow_mul_pow_ne_one hq₀ hq₁ hν k

/-- Nonvanishing $(q^{\nu + 1}; q)_\infty \ne 0$ for $0 < q < 1$ whenever
$\nu \notin \{-1, -2, \dots\}$. -/
theorem qPochhammerInf_rpow_ne_zero_of_ne_neg_nat {q ν : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) :
    TauCeti.qPochhammerInf (q ^ (ν + 1)) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero (by rw [Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁)
    (rpow_mul_pow_ne_one hq₀ hq₁ hν)

end QPochhammerRpow

/-! ### Jackson's three $q$-Bessel functions and convergence -/

section JacksonQBessel

/-- Jackson's first $q$-Bessel function
$$J_\nu^{(1)}(z; q) = \frac{(q^{\nu + 1}; q)_\infty}{(q; q)_\infty}
  \sum_{n = 0}^\infty \frac{(-1)^n}{(q; q)_n (q^{\nu + 1}; q)_n}
  \left(\frac{z}{2}\right)^{2n + \nu}.$$ -/
noncomputable def jacksonQBessel1 (ν q z : ℝ) : ℝ :=
  (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
    ∑' n : ℕ, (-1 : ℝ) ^ n /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (ν + 1)) q n) *
      (z / 2) ^ ((2 * n : ℝ) + ν)

/-- Jackson's second $q$-Bessel function
$$J_\nu^{(2)}(z; q) = \frac{(q^{\nu + 1}; q)_\infty}{(q; q)_\infty}
  \sum_{n = 0}^\infty \frac{(-1)^n q^{n(n + \nu)}}{(q; q)_n (q^{\nu + 1}; q)_n}
  \left(\frac{z}{2}\right)^{2n + \nu}.$$ -/
noncomputable def jacksonQBessel2 (ν q z : ℝ) : ℝ :=
  (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
    ∑' n : ℕ, (-1 : ℝ) ^ n * q ^ ((n : ℝ) * ((n : ℝ) + ν)) /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (ν + 1)) q n) *
      (z / 2) ^ ((2 * n : ℝ) + ν)

/-- Jackson's third $q$-Bessel function (Hahn--Exton $q$-Bessel function)
$$J_\nu^{(3)}(z; q) = \frac{(q^{\nu + 1}; q)_\infty}{(q; q)_\infty}
  \sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n}{2} + n}}{(q; q)_n (q^{\nu + 1}; q)_n}
  z^{2n + \nu}.$$ -/
noncomputable def jacksonQBessel3 (ν q z : ℝ) : ℝ :=
  (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
    ∑' n : ℕ, (-1 : ℝ) ^ n * q ^ (n.choose 2 + n) /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (ν + 1)) q n) *
      z ^ ((2 * n : ℝ) + ν)

/-- The normalized second Jackson $q$-Bessel function
$J_\nu^{(2)}(x \mid q^2) = J_\nu^{(2)}(2 x (1 - q); q^2)$. -/
noncomputable def jacksonQBessel2Norm (ν q x : ℝ) : ℝ :=
  jacksonQBessel2 ν (q ^ 2) (2 * x * (1 - q))

theorem jacksonQBessel1_def (ν q z : ℝ) :
    jacksonQBessel1 ν q z =
      (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
        ∑' n : ℕ, (-1 : ℝ) ^ n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (ν + 1)) q n) *
          (z / 2) ^ ((2 * n : ℝ) + ν) := rfl

theorem jacksonQBessel2_def (ν q z : ℝ) :
    jacksonQBessel2 ν q z =
      (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
        ∑' n : ℕ, (-1 : ℝ) ^ n * q ^ ((n : ℝ) * ((n : ℝ) + ν)) /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (ν + 1)) q n) *
          (z / 2) ^ ((2 * n : ℝ) + ν) := rfl

theorem jacksonQBessel3_def (ν q z : ℝ) :
    jacksonQBessel3 ν q z =
      (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
        ∑' n : ℕ, (-1 : ℝ) ^ n * q ^ (n.choose 2 + n) /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (ν + 1)) q n) *
          z ^ ((2 * n : ℝ) + ν) := rfl

theorem jacksonQBessel2Norm_def (ν q x : ℝ) :
    jacksonQBessel2Norm ν q x = jacksonQBessel2 ν (q ^ 2) (2 * x * (1 - q)) := rfl

/-- Simplified series expansion of `jacksonQBessel2Norm ν q x` for $0 < q$. -/
theorem jacksonQBessel2Norm_eq_tsum (ν : ℝ) {q : ℝ} (hq₀ : 0 < q) (x : ℝ) :
    jacksonQBessel2Norm ν q x =
      (TauCeti.qPochhammerInf (q ^ (2 * (ν + 1))) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
      ∑' n : ℕ, (-1 : ℝ) ^ n * q ^ (2 * (n : ℝ) * ((n : ℝ) + ν)) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) n) *
        (x * (1 - q)) ^ ((2 * n : ℝ) + ν) := by
  have hq2_rpow : ∀ α : ℝ, (q ^ 2) ^ α = q ^ (2 * α) := fun α ↦ by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq₀.le]; norm_num
  rw [jacksonQBessel2Norm_def, jacksonQBessel2_def, hq2_rpow (ν + 1)]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [hq2_rpow ((n : ℝ) * ((n : ℝ) + ν)),
    show 2 * ((n : ℝ) * ((n : ℝ) + ν)) = 2 * (n : ℝ) * ((n : ℝ) + ν) by ring,
    show 2 * x * (1 - q) / 2 = x * (1 - q) by ring]

private theorem rpow_two_mul_add {w : ℝ} (hw : 0 < w) (ν : ℝ) (n : ℕ) :
    w ^ ((2 * n : ℝ) + ν) = w ^ ν * (w ^ 2) ^ n := by
  rw [Real.rpow_add hw, mul_comm (w ^ (2 * (n : ℝ))),
    show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]

/-- Basic hypergeometric representation of Jackson's first $q$-Bessel function:
$$J_\nu^{(1)}(z; q) = \frac{(q^{\nu + 1}; q)_\infty}{(q; q)_\infty}
  \left(\frac{z}{2}\right)^\nu
  {}_2\phi_1\!\left(\begin{matrix} 0, 0 \\ q^{\nu + 1} \end{matrix}; q, -\frac{z^2}{4}\right)$$
for $0 < z$. -/
theorem jacksonQBessel1_eq_phi21 (ν q : ℝ) {z : ℝ} (hz : 0 < z) :
    jacksonQBessel1 ν q z =
      (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
        (z / 2) ^ ν * phi21 0 0 (q ^ (ν + 1)) q (-(z ^ 2 / 4)) := by
  rw [jacksonQBessel1_def, phi21_eq_tsum, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_zero_left, rpow_two_mul_add (half_pos hz),
    show (z / 2) ^ 2 = z ^ 2 / 4 by ring,
    show -(z ^ 2 / 4) = (-1 : ℝ) * (z ^ 2 / 4) by ring, mul_pow]
  ring

/-- Basic hypergeometric representation of Jackson's second $q$-Bessel function:
$$J_\nu^{(2)}(z; q) = \frac{(q^{\nu + 1}; q)_\infty}{(q; q)_\infty}
  \left(\frac{z}{2}\right)^\nu
  {}_0\phi_1\!\left(\begin{matrix} - \\ q^{\nu + 1} \end{matrix}; q,
    -\frac{q^{\nu + 1} z^2}{4}\right)$$
for $0 < q$ and $0 < z$. -/
theorem jacksonQBessel2_eq_phi01 (ν : ℝ) {q z : ℝ} (hq : 0 < q) (hz : 0 < z) :
    jacksonQBessel2 ν q z =
      (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
        (z / 2) ^ ν * phi01 (q ^ (ν + 1)) q (-(q ^ (ν + 1) * z ^ 2 / 4)) := by
  rw [jacksonQBessel2_def, phi01_eq_tsum, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hqpow : q ^ (n * (n - 1)) * (q ^ (ν + 1)) ^ n = q ^ ((n : ℝ) * ((n : ℝ) + ν)) := by
    rw [← Real.rpow_natCast q (n * (n - 1)), ← Real.rpow_natCast (q ^ (ν + 1)) n,
      ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
    congr 1
    cases n with
    | zero => simp
    | succ m => push_cast; ring
  rw [rpow_two_mul_add (half_pos hz), show (z / 2) ^ 2 = z ^ 2 / 4 by ring,
    show -(q ^ (ν + 1) * z ^ 2 / 4) = (-1 : ℝ) * q ^ (ν + 1) * (z ^ 2 / 4) by ring,
    mul_pow, mul_pow, ← hqpow]
  ring

/-- Basic hypergeometric representation of Jackson's third $q$-Bessel function:
$$J_\nu^{(3)}(z; q) = \frac{(q^{\nu + 1}; q)_\infty}{(q; q)_\infty}
  z^\nu \, {}_1\phi_1\!\left(\begin{matrix} 0 \\ q^{\nu + 1} \end{matrix}; q, q z^2\right)$$
for $0 < z$. -/
theorem jacksonQBessel3_eq_phi11 (ν q : ℝ) {z : ℝ} (hz : 0 < z) :
    jacksonQBessel3 ν q z =
      (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
        z ^ ν * phi11 0 (q ^ (ν + 1)) q (q * z ^ 2) := by
  rw [jacksonQBessel3_def, phi11_eq_tsum, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_zero_left, rpow_two_mul_add hz, pow_add, mul_pow]
  ring

private theorem abs_rpow_le_abs_rpow_of_ne_zero {w : ℝ} (hw : w ≠ 0) (y : ℝ) :
    |w ^ y| ≤ |w| ^ y := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · rw [Real.rpow_def_of_neg hneg, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.rpow_def_of_pos (abs_pos.mpr hw), Real.log_abs]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  · rw [abs_of_pos hpos, abs_of_pos (Real.rpow_pos_of_pos hpos y)]

private theorem abs_rpow_two_mul_add_le {w : ℝ} (hw : w ≠ 0) (ν : ℝ) (n : ℕ) :
    |w ^ ((2 * n : ℝ) + ν)| ≤ |w| ^ ν * (|w| ^ 2) ^ n := by
  have hwpos : 0 < |w| := abs_pos.mpr hw
  calc |w ^ ((2 * n : ℝ) + ν)|
      ≤ |w| ^ ((2 * n : ℝ) + ν) := abs_rpow_le_abs_rpow_of_ne_zero hw _
    _ = |w| ^ (2 * (n : ℝ)) * |w| ^ ν := Real.rpow_add hwpos _ _
    _ = |w| ^ ν * (|w| ^ 2) ^ n := by
        rw [mul_comm, Real.rpow_mul hwpos.le, Real.rpow_natCast,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem summable_qBessel_aux {ν q w : ℝ} {c : ℕ → ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0)
    (hc : w ≠ 0 → Summable fun n : ℕ ↦ ‖c n * w ^ ((2 * n : ℝ) + ν)‖) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * c n /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (ν + 1)) q n) *
      w ^ ((2 * n : ℝ) + ν) := by
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁
  set a : ℝ := q ^ (ν + 1)
  set L : ℝ := TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf a q
  have hL : L ≠ 0 := mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqn hqn)
    (TauCeti.qPochhammerInf_ne_zero hqn (rpow_mul_pow_ne_one hq₀ hq₁ hν))
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ‖TauCeti.qPochhammer q q n * TauCeti.qPochhammer a q n‖)
      Filter.atTop (nhds ‖L‖) :=
    ((TauCeti.tendsto_qPochhammer hqn q).mul (TauCeti.tendsto_qPochhammer hqn a)).norm
  have hlow : ∀ᶠ n : ℕ in Filter.atTop,
      ‖L‖ / 2 ≤ ‖TauCeti.qPochhammer q q n * TauCeti.qPochhammer a q n‖ :=
    htend.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hL)))
  have hL2 : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr hL)
  have hf : Summable fun n : ℕ ↦ ‖c n * w ^ ((2 * n : ℝ) + ν)‖ := by
    by_cases hw0 : w = 0
    · subst hw0
      refine summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (-ν) + 1)) fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      have hexp : (2 * n : ℝ) + ν ≠ 0 := by
        have hceil : -ν ≤ (Nat.ceil (-ν) : ℝ) := Nat.le_ceil (-ν)
        have hle : (Nat.ceil (-ν) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      simp [Real.zero_rpow hexp]
    · exact hc hw0
  refine Summable.of_norm_bounded_eventually
    (g := fun n ↦ (‖L‖ / 2)⁻¹ * ‖c n * w ^ ((2 * n : ℝ) + ν)‖) (hf.mul_left _) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlow] with n hn
  rw [div_mul_eq_mul_div, mul_assoc, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, div_eq_mul_inv, mul_comm (‖L‖ / 2)⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hL2 hn) (norm_nonneg _)

/-- Summability of the defining series of `jacksonQBessel1 ν q z` for $0 < q < 1$,
$\nu \notin \{-1, -2, \dots\}$, and $|z| < 2$. -/
theorem summable_jacksonQBessel1_term {ν q z : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (hz : |z| < 2) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ n /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (ν + 1)) q n) *
      (z / 2) ^ ((2 * n : ℝ) + ν) := by
  simpa only [mul_one] using summable_qBessel_aux (c := fun _ ↦ (1 : ℝ)) (w := z / 2) hq₀ hq₁ hν
    fun hw0 ↦ by
      have hwlt : |z / 2| ^ 2 < 1 := by
        have h1 : |z / 2| < 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        exact pow_lt_one₀ (abs_nonneg _) h1 two_ne_zero
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (sq_nonneg _) hwlt).mul_left (|z / 2| ^ ν))
      rw [one_mul, Real.norm_eq_abs]
      exact abs_rpow_two_mul_add_le hw0 ν n

/-- Summability of the defining series of `jacksonQBessel2 ν q z` for $0 < q < 1$,
$\nu \notin \{-1, -2, \dots\}$, and arbitrary $z \in \mathbb{R}$. -/
theorem summable_jacksonQBessel2_term {ν q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (z : ℝ) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * q ^ ((n : ℝ) * ((n : ℝ) + ν)) /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (ν + 1)) q n) *
      (z / 2) ^ ((2 * n : ℝ) + ν) := by
  refine summable_qBessel_aux (c := fun n ↦ q ^ ((n : ℝ) * ((n : ℝ) + ν))) (w := z / 2) hq₀ hq₁
    hν fun hw0 ↦ ?_
  have htend : Filter.Tendsto (fun n : ℕ ↦ q ^ ((n : ℝ) + ν) * |z / 2| ^ 2)
      Filter.atTop (nhds 0) := by
    have hqpow : Filter.Tendsto (fun n : ℕ ↦ q ^ n * (q ^ ν * |z / 2| ^ 2))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).mul_const (q ^ ν * |z / 2| ^ 2)
      rwa [zero_mul] at h
    refine hqpow.congr fun n ↦ ?_
    rw [← Real.rpow_natCast q n, ← mul_assoc, ← Real.rpow_add hq₀]
  have hev : ∀ᶠ n : ℕ in Filter.atTop, q ^ ((n : ℝ) + ν) * |z / 2| ^ 2 ≤ 1 / 2 :=
    htend.eventually (ge_mem_nhds (by norm_num))
  refine Summable.of_norm_bounded_eventually (g := fun n ↦ |z / 2| ^ ν * (1 / 2 : ℝ) ^ n)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with n hn
  rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq₀ _)]
  have hqfactor : q ^ ((n : ℝ) * ((n : ℝ) + ν)) = (q ^ ((n : ℝ) + ν)) ^ n := by
    rw [mul_comm, Real.rpow_mul hq₀.le, Real.rpow_natCast]
  calc q ^ ((n : ℝ) * ((n : ℝ) + ν)) * |(z / 2) ^ ((2 * n : ℝ) + ν)|
      ≤ q ^ ((n : ℝ) * ((n : ℝ) + ν)) * (|z / 2| ^ ν * (|z / 2| ^ 2) ^ n) :=
        mul_le_mul_of_nonneg_left (abs_rpow_two_mul_add_le hw0 ν n)
          (Real.rpow_pos_of_pos hq₀ _).le
    _ = |z / 2| ^ ν * (q ^ ((n : ℝ) + ν) * |z / 2| ^ 2) ^ n := by
        rw [hqfactor, mul_pow]; ring
    _ ≤ |z / 2| ^ ν * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (Real.rpow_pos_of_pos hq₀ _).le (sq_nonneg _)) hn n)
          (Real.rpow_pos_of_pos (abs_pos.mpr hw0) _).le

/-- Summability of the defining series of `jacksonQBessel3 ν q z` for $0 < q < 1$,
$\nu \notin \{-1, -2, \dots\}$, and arbitrary $z \in \mathbb{R}$. -/
theorem summable_jacksonQBessel3_term {ν q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (z : ℝ) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * q ^ (n.choose 2 + n) /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (ν + 1)) q n) *
      z ^ ((2 * n : ℝ) + ν) := by
  refine summable_qBessel_aux (c := fun n ↦ q ^ (n.choose 2 + n)) (w := z) hq₀ hq₁ hν fun hz0 ↦ ?_
  have hhalf : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun a ha ↦ by omega⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ q ^ (n / 2) * |z| ^ 2) Filter.atTop (nhds 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).comp hhalf).mul_const (|z| ^ 2)
    rwa [zero_mul] at h
  have hev : ∀ᶠ n : ℕ in Filter.atTop, q ^ (n / 2) * |z| ^ 2 ≤ 1 / 2 :=
    htend.eventually (ge_mem_nhds (by norm_num))
  refine Summable.of_norm_bounded_eventually (g := fun n ↦ |z| ^ ν * (1 / 2 : ℝ) ^ n)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with n hn
  rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hq₀ _)]
  have hchoose : n / 2 * n ≤ n.choose 2 + n := by
    have h2 : 2 * (n.choose 2 + n) = n * (n + 1) := by
      rw [Nat.choose_two_right, mul_add,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      cases n with
      | zero => rfl
      | succ m => simp only [Nat.add_sub_cancel]; ring
    have hle : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hmul : 2 * (n / 2 * n) ≤ n * (n + 1) := by nlinarith
    omega
  have hqle : q ^ (n.choose 2 + n) ≤ (q ^ (n / 2)) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hq₀.le hq₁.le hchoose
  calc q ^ (n.choose 2 + n) * |z ^ ((2 * n : ℝ) + ν)|
      ≤ (q ^ (n / 2)) ^ n * (|z| ^ ν * (|z| ^ 2) ^ n) :=
        mul_le_mul hqle (abs_rpow_two_mul_add_le hz0 ν n) (abs_nonneg _)
          (pow_nonneg (pow_nonneg hq₀.le _) _)
    _ = |z| ^ ν * (q ^ (n / 2) * |z| ^ 2) ^ n := by rw [mul_pow]; ring
    _ ≤ |z| ^ ν * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq₀.le _) (sq_nonneg _)) hn n)
          (Real.rpow_pos_of_pos (abs_pos.mpr hz0) _).le

/-- Summability of the defining series of `jacksonQBessel2Norm ν q x` for $0 < q < 1$,
$\nu \notin \{-1, -2, \dots\}$, and arbitrary $x \in \mathbb{R}$. -/
theorem summable_jacksonQBessel2Norm_term {ν q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * q ^ (2 * (n : ℝ) * ((n : ℝ) + ν)) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) n) *
      (x * (1 - q)) ^ ((2 * n : ℝ) + ν) := by
  have hq2₀ : 0 < q ^ 2 := sq_pos_of_pos hq₀
  have hq2₁ : q ^ 2 < 1 := by nlinarith
  have hq2_rpow : ∀ α : ℝ, (q ^ 2) ^ α = q ^ (2 * α) := fun α ↦ by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq₀.le]; norm_num
  refine (summable_jacksonQBessel2_term hq2₀ hq2₁ hν (2 * x * (1 - q))).congr fun n ↦ ?_
  rw [hq2_rpow (ν + 1), hq2_rpow ((n : ℝ) * ((n : ℝ) + ν)),
    show 2 * ((n : ℝ) * ((n : ℝ) + ν)) = 2 * (n : ℝ) * ((n : ℝ) + ν) by ring,
    show 2 * x * (1 - q) / 2 = x * (1 - q) by ring]

end JacksonQBessel

/-! ### Three-term $q$-shift recurrence, $q$-difference equation, and nonvanishing -/

section JacksonQBessel2NormDiffEq

/-- Three-term $q$-shift recurrence for the normalized second Jackson $q$-Bessel function:
for $0 < q < 1$, $\nu \notin \{-1, -2, \dots\}$, and $0 < x$,
$$(1 + x^2 (1 - q)^2) J_\nu^{(2)}(q x \mid q^2) + J_\nu^{(2)}(x / q \mid q^2)
  = (q^\nu + q^{-\nu}) J_\nu^{(2)}(x \mid q^2).$$ -/
theorem jacksonQBessel2Norm_three_term_shift {ν q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (hx : 0 < x) :
    (1 + x ^ 2 * (1 - q) ^ 2) * jacksonQBessel2Norm ν q (q * x) +
      jacksonQBessel2Norm ν q (x / q) =
      (q ^ ν + q ^ (-ν)) * jacksonQBessel2Norm ν q x := by
  have hq2₀ : 0 < q ^ 2 := sq_pos_of_pos hq₀
  have hq2₁ : q ^ 2 < 1 := by nlinarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hq2_rpow : ∀ α : ℝ, (q ^ 2) ^ α = q ^ (2 * α) := fun α ↦ by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq₀.le]; norm_num
  set C : ℝ := TauCeti.qPochhammerInf (q ^ (2 * (ν + 1))) (q ^ 2) /
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
  set t : ℝ → ℕ → ℝ := fun y n ↦
    (-1 : ℝ) ^ n * q ^ (2 * (n : ℝ) * ((n : ℝ) + ν)) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) n) *
      (y * (1 - q)) ^ ((2 * n : ℝ) + ν)
  have ht_sum : ∀ y : ℝ, Summable (t y) := summable_jacksonQBessel2Norm_term hq₀ hq₁ hν
  have hqx_term : ∀ n : ℕ, t (q * x) n = q ^ ((2 * n : ℝ) + ν) * t x n := fun n ↦ by
    dsimp only [t]
    rw [mul_assoc q x (1 - q), Real.mul_rpow hq₀.le (mul_pos hx h1q).le]; ring
  have hxq_term : ∀ n : ℕ, t (x / q) n = q ^ (-((2 * n : ℝ) + ν)) * t x n := fun n ↦ by
    dsimp only [t]
    rw [show x / q * (1 - q) = q⁻¹ * (x * (1 - q)) by ring,
      Real.mul_rpow (inv_pos.mpr hq₀).le (mul_pos hx h1q).le,
      Real.inv_rpow hq₀.le, ← Real.rpow_neg hq₀.le]; ring
  have hS1 : Summable fun n : ℕ ↦
      (q ^ ((2 * n : ℝ) + ν) + q ^ (-((2 * n : ℝ) + ν)) - (q ^ ν + q ^ (-ν))) * t x n := by
    have h := ((ht_sum (q * x)).add (ht_sum (x / q))).sub ((ht_sum x).mul_left (q ^ ν + q ^ (-ν)))
    refine h.congr fun n ↦ ?_
    rw [hqx_term n, hxq_term n]; ring
  have hS2 : Summable fun n : ℕ ↦ x ^ 2 * (1 - q) ^ 2 * t (q * x) n :=
    (ht_sum (q * x)).mul_left _
  have hzero : (∑' n : ℕ,
      (q ^ ((2 * n : ℝ) + ν) + q ^ (-((2 * n : ℝ) + ν)) - (q ^ ν + q ^ (-ν))) * t x n) +
      ∑' n : ℕ, x ^ 2 * (1 - q) ^ 2 * t (q * x) n = 0 := by
    rw [hS1.tsum_eq_zero_add]
    have ht0 : (q ^ ((2 * (0 : ℕ) : ℝ) + ν) + q ^ (-((2 * (0 : ℕ) : ℝ) + ν)) -
        (q ^ ν + q ^ (-ν))) * t x 0 = 0 := by simp
    rw [ht0, zero_add, ← ((summable_nat_add_iff 1).mpr hS1).tsum_add hS2]
    refine (tsum_congr fun m ↦ ?_).trans tsum_zero
    have hpoch1 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * (1 - q ^ (2 * (m + 1))) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ', ← pow_mul]
    have hpoch2 : TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) (m + 1) =
        TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) m *
          (1 - q ^ (2 * (m : ℝ) + 2 + 2 * ν)) := by
      rw [TauCeti.qPochhammer_succ, ← Real.rpow_natCast (q ^ 2) m, hq2_rpow (m : ℝ),
        ← Real.rpow_add hq₀, show 2 * (ν + 1) + 2 * (m : ℝ) = 2 * (m : ℝ) + 2 + 2 * ν by ring]
    have hne1 : 1 - q ^ (2 * (m + 1)) ≠ 0 := by
      have hlt : q ^ (2 * (m + 1)) < 1 := pow_lt_one₀ hq₀.le hq₁ (by omega)
      linarith
    have hne2 : 1 - q ^ (2 * (m : ℝ) + 2 + 2 * ν) ≠ 0 := by
      have hne := rpow_mul_pow_ne_one hq2₀ hq2₁ hν m
      rw [hq2_rpow (ν + 1), ← Real.rpow_natCast (q ^ 2) m, hq2_rpow (m : ℝ),
        ← Real.rpow_add hq₀] at hne
      rw [show 2 * (m : ℝ) + 2 + 2 * ν = 2 * (ν + 1) + 2 * (m : ℝ) by ring]
      exact sub_ne_zero.mpr hne.symm
    have hfac : q ^ ((2 * ((m + 1 : ℕ) : ℝ)) + ν) + q ^ (-((2 * ((m + 1 : ℕ) : ℝ)) + ν)) -
        (q ^ ν + q ^ (-ν)) =
        q ^ (-((2 * (m : ℝ) + 2) + ν)) * (1 - q ^ (2 * (m + 1))) *
          (1 - q ^ (2 * (m : ℝ) + 2 + 2 * ν)) := by
      push_cast
      have hp0 : q ^ (-(2 * ((m : ℝ) + 1) + ν)) = q ^ (-(2 * (m : ℝ) + 2 + ν)) := by
        congr 1; ring
      have hp1 : q ^ (-(2 * (m : ℝ) + 2 + ν)) * q ^ (2 * (m + 1)) = q ^ (-ν) := by
        rw [← Real.rpow_natCast q (2 * (m + 1)), ← Real.rpow_add hq₀]
        congr 1; push_cast; ring
      have hp2 : q ^ (-(2 * (m : ℝ) + 2 + ν)) * q ^ (2 * (m : ℝ) + 2 + 2 * ν) = q ^ ν := by
        rw [← Real.rpow_add hq₀]; congr 1; ring
      have hp3 : q ^ (-(2 * (m : ℝ) + 2 + ν)) * q ^ (2 * (m + 1)) *
          q ^ (2 * (m : ℝ) + 2 + 2 * ν) = q ^ (2 * ((m : ℝ) + 1) + ν) := by
        rw [hp1, ← Real.rpow_add hq₀]; congr 1; ring
      linear_combination hp0 + hp1 + hp2 - hp3
    have hpow_x : (x * (1 - q)) ^ ((2 * ((m + 1 : ℕ) : ℝ)) + ν) =
        x ^ 2 * (1 - q) ^ 2 * (x * (1 - q)) ^ ((2 * (m : ℝ)) + ν) := by
      have hpos : 0 < x * (1 - q) := mul_pos hx h1q
      rw [show (2 * ((m + 1 : ℕ) : ℝ)) + ν = ((2 : ℕ) : ℝ) + (2 * (m : ℝ) + ν) by push_cast; ring,
        Real.rpow_add hpos, Real.rpow_natCast, mul_pow]
    have hpow_q : q ^ (-((2 * (m : ℝ) + 2) + ν)) *
        q ^ (2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + ν)) =
        q ^ ((2 * (m : ℝ)) + ν) * q ^ (2 * (m : ℝ) * ((m : ℝ) + ν)) := by
      rw [← Real.rpow_add hq₀, ← Real.rpow_add hq₀]
      congr 1; push_cast; ring
    rw [hqx_term m, hfac]
    dsimp only [t]
    rw [hpoch1, hpoch2, hpow_x, pow_succ]
    set A : ℝ := 1 - q ^ (2 * (m + 1))
    set B : ℝ := 1 - q ^ (2 * (m : ℝ) + 2 + 2 * ν)
    set P : ℝ := TauCeti.qPochhammer (q ^ 2) (q ^ 2) m *
      TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) m
    have hden : TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * A *
        (TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) m * B) = P * (A * B) := by ring
    rw [hden, ← div_div]
    have hAB : A * B ≠ 0 := mul_ne_zero hne1 hne2
    set Q1 : ℝ := q ^ (-((2 * (m : ℝ) + 2) + ν))
    set Q2 : ℝ := q ^ (2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + ν))
    set Xm : ℝ := x ^ 2 * (1 - q) ^ 2 * (x * (1 - q)) ^ (2 * (m : ℝ) + ν)
    have hcancel : Q1 * A * B * ((-1 : ℝ) ^ m * -1 * Q2 / P / (A * B) * Xm) =
        -(((-1 : ℝ) ^ m * (Q1 * Q2) / P) * Xm) := by
      have hmid : (A * B) * ((-1 : ℝ) ^ m * -1 * Q2 / P / (A * B)) = (-1 : ℝ) ^ m * -1 * Q2 / P :=
        mul_div_cancel₀ _ hAB
      linear_combination Q1 * Xm * hmid
    rw [hcancel, hpow_q]
    ring
  rw [jacksonQBessel2Norm_eq_tsum ν hq₀ (q * x), jacksonQBessel2Norm_eq_tsum ν hq₀ (x / q),
    jacksonQBessel2Norm_eq_tsum ν hq₀ x]
  change (1 + x ^ 2 * (1 - q) ^ 2) * (C * ∑' n, t (q * x) n) + C * ∑' n, t (x / q) n =
    (q ^ ν + q ^ (-ν)) * (C * ∑' n, t x n)
  have hcomb : (∑' n, t (q * x) n) + (∑' n, t (x / q) n) - (q ^ ν + q ^ (-ν)) * ∑' n, t x n +
      x ^ 2 * (1 - q) ^ 2 * ∑' n, t (q * x) n = 0 := by
    rw [← (ht_sum (q * x)).tsum_add (ht_sum (x / q)), ← tsum_mul_left,
      ← ((ht_sum (q * x)).add (ht_sum (x / q))).tsum_sub ((ht_sum x).mul_left _),
      ← tsum_mul_left]
    convert hzero using 2
    refine tsum_congr fun n ↦ ?_
    rw [hqx_term n, hxq_term n]; ring
  linear_combination C * hcomb

/-- Second-order Type II $q$-difference equation for the normalized second Jackson $q$-Bessel
function: for $0 < q < 1$, $\nu \notin \{-1, -2, \dots\}$, and $0 < x$,
$$q^{-1} D_{q^{-1}} D_q y(x) + \frac{1 - q x^2 (1 - q)}{x} D_q y(x) +
  \frac{q x^2 - q^{1 - \nu} [\nu]_q^2}{x^2} y(x) = 0,$$
where $y(x) = J_\nu^{(2)}(x \mid q^2)$. -/
theorem jacksonQBessel2Norm_qDiff_eq {ν q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (hx : 0 < x) :
    q⁻¹ * qDerivInv q (qDeriv q (jacksonQBessel2Norm ν q)) x +
      ((1 - q * x ^ 2 * (1 - q)) / x) * qDeriv q (jacksonQBessel2Norm ν q) x +
      ((q * x ^ 2 - q ^ (1 - ν) * (qBracket q ν) ^ 2) / x ^ 2) *
        jacksonQBessel2Norm ν q x = 0 := by
  have hq0 : q ≠ 0 := hq₀.ne'
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.ne.symm
  have hx0 : x ≠ 0 := hx.ne'
  have hxq0 : x / q ≠ 0 := div_ne_zero hx0 hq0
  have hshift := jacksonQBessel2Norm_three_term_shift hq₀ hq₁ hν hx
  have hbr : q ^ (1 - ν) * (qBracket q ν) ^ 2 * (1 - q) ^ 2 =
      q * (q ^ ν + q ^ (-ν) - 2) := by
    rw [qBracket_def, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 h1q),
      Real.rpow_sub hq₀, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hq₀.le]
    have hmul : q ^ (-ν) * q ^ ν = 1 := by rw [← Real.rpow_add hq₀, neg_add_cancel, Real.rpow_zero]
    have hmul2 : q ^ (-ν) * (q ^ ν) ^ 2 = q ^ ν := by
      rw [sq, ← mul_assoc, hmul, one_mul]
    linear_combination q * hmul2 - 2 * q * hmul
  rw [qDerivInv_of_ne_zero hx0, qDeriv_of_ne_zero hx0,
    show q⁻¹ * x = x / q by ring, qDeriv_of_ne_zero hxq0, mul_div_cancel₀ x hq0,
    show 1 - q⁻¹ = -(1 - q) / q by field_simp [hq0]; ring]
  field_simp [hq0, h1q, hx0]
  linear_combination q * hshift - jacksonQBessel2Norm ν q x * hbr

/-- `IsQDiffSolutionII` predicate witness for `jacksonQBessel2Norm ν q` on $(0, \infty)$. -/
theorem isQDiffSolutionII_jacksonQBessel2Norm {ν q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) :
    IsQDiffSolutionII q
      (fun x ↦ (1 - q * x ^ 2 * (1 - q)) / x)
      (fun x ↦ (q * x ^ 2 - q ^ (1 - ν) * (qBracket q ν) ^ 2) / x ^ 2)
      (jacksonQBessel2Norm ν q) (Set.Ioi 0) :=
  fun _ hx ↦ jacksonQBessel2Norm_qDiff_eq hq₀ hq₁ hν hx

/-- The canonical weight $F(x) = x / (-x^2 (1 - q)^2; q^2)_\infty$ is a Type II $q$-integrating
factor for $p(x) = (1 - q x^2 (1 - q)) / x$ on $\{x \in \mathbb{R} \mid x \ne 0\}$ whenever
$0 < q < 1$. -/
theorem isQIntegratingFactorII_jacksonQBessel2NormWeight {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsQIntegratingFactorII q
      (fun x ↦ (1 - q * x ^ 2 * (1 - q)) / x)
      (fun x ↦ x / TauCeti.qPochhammerInf (-(x ^ 2 * (1 - q) ^ 2)) (q ^ 2))
      {x : ℝ | x ≠ 0} := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.ne.symm
  have hq2n : ‖q ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hq₀)]; nlinarith
  have h1x2 : 1 + x ^ 2 * (1 - q) ^ 2 ≠ 0 := by positivity
  have hstep := TauCeti.qPochhammerInf_eq_mul_shift hq2n (-(x ^ 2 * (1 - q) ^ 2))
  rw [show 1 - -(x ^ 2 * (1 - q) ^ 2) = 1 + x ^ 2 * (1 - q) ^ 2 by ring,
    show -(x ^ 2 * (1 - q) ^ 2) * q ^ 2 = -((q * x) ^ 2 * (1 - q) ^ 2) by ring] at hstep
  set P : ℝ := TauCeti.qPochhammerInf (-((q * x) ^ 2 * (1 - q) ^ 2)) (q ^ 2)
  have hne : P ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq2n fun k ↦ ?_
    have hnn : 0 ≤ (q * x) ^ 2 * (1 - q) ^ 2 * (q ^ 2) ^ k := by positivity
    linarith
  dsimp only
  rw [qDeriv_of_ne_zero hx0, hstep]
  change (x / ((1 + x ^ 2 * (1 - q) ^ 2) * P) - q * x / P) / ((1 - q) * x) =
    (1 - q * x ^ 2 * (1 - q)) / x * (x / ((1 + x ^ 2 * (1 - q) ^ 2) * P))
  field_simp [hx0, h1q, h1x2, hne]
  ring

/-- First-order relation between $D_q$ and $D_{q^{-1}}$ applied to `jacksonQBessel2Norm ν q`:
for $0 < q < 1$, $\nu \notin \{-1, -2, \dots\}$, and $0 < x$,
$$q (1 + x^2 (1 - q)^2) D_q y(x) = D_{q^{-1}} y(x) +
  (1 - q) x \frac{q x^2 - q^{1 - \nu} [\nu]_q^2}{x^2} y(x).$$ -/
theorem mul_qDeriv_jacksonQBessel2Norm_eq {ν q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (hx : 0 < x) :
    q * (1 + x ^ 2 * (1 - q) ^ 2) * qDeriv q (jacksonQBessel2Norm ν q) x =
      qDerivInv q (jacksonQBessel2Norm ν q) x +
        (1 - q) * x * ((q * x ^ 2 - q ^ (1 - ν) * (qBracket q ν) ^ 2) / x ^ 2) *
          jacksonQBessel2Norm ν q x := by
  have hsub := sub_qDeriv_qDerivInv_eq q (jacksonQBessel2Norm ν q) hx.ne' hq₀.ne'
  rw [qDeriv_qDerivInv_comm q (jacksonQBessel2Norm ν q) hx.ne' hq₀.ne'] at hsub
  have hdiff := jacksonQBessel2Norm_qDiff_eq hq₀ hq₁ hν hx
  have hx0 : x ≠ 0 := hx.ne'
  have hq0 : q ≠ 0 := hq₀.ne'
  linear_combination (norm := (field_simp [hx0, hq0]; ring)) -((1 - q) * x) * hdiff + hsub

/-- Nonvanishing of `jacksonQBessel2Norm ν q x` for $0 < q \le 1 / 2$, $0 \le \nu$, and
$0 < x \le 1$ (providing a nontriviality witness for `isQDiffSolutionII_jacksonQBessel2Norm`). -/
theorem jacksonQBessel2Norm_ne_zero {ν q x : ℝ} (hq₀ : 0 < q) (hq₂ : q ≤ 1 / 2)
    (hν : 0 ≤ ν) (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    jacksonQBessel2Norm ν q x ≠ 0 := by
  have hq₁ : q < 1 := by linarith
  have hq2₀ : 0 < q ^ 2 := sq_pos_of_pos hq₀
  have hq2_le : q ^ 2 ≤ 1 / 4 := by nlinarith
  have hq2₁ : q ^ 2 < 1 := by linarith
  have hq2n : ‖q ^ 2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq2₀]; exact hq2₁
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hq2ν_le : q ^ (2 * (ν + 1)) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁.le (show (2 : ℝ) ≤ 2 * (ν + 1) by linarith)
    rw [Real.rpow_two] at h1; linarith
  have hp_num : TauCeti.qPochhammerInf (q ^ (2 * (ν + 1))) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2n
      (by rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hq₀ _)]; linarith)
  have hp_den : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2n hq2n
  rw [jacksonQBessel2Norm_eq_tsum ν hq₀ x]
  refine mul_ne_zero (div_ne_zero hp_num hp_den) ?_
  set c : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * q ^ (2 * (n : ℝ) * ((n : ℝ) + ν)) /
    (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) n) *
    (x * (1 - q)) ^ (2 * n)
  have hfactor : (fun n : ℕ ↦ (-1 : ℝ) ^ n * q ^ (2 * (n : ℝ) * ((n : ℝ) + ν)) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) n) *
      (x * (1 - q)) ^ ((2 * n : ℝ) + ν)) = fun n ↦ (x * (1 - q)) ^ ν * c n := by
    ext n; dsimp only [c]
    rw [Real.rpow_add (mul_pos hx₀ h1q),
      show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
  rw [hfactor, tsum_mul_left]
  refine mul_ne_zero (Real.rpow_pos_of_pos (mul_pos hx₀ h1q) ν).ne' (ne_of_gt ?_)
  have hc_sum : Summable c := by
    have hts := summable_jacksonQBessel2Norm_term (ν := ν) hq₀ hq₁
      (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) x
    rw [hfactor] at hts
    exact (hts.mul_left ((x * (1 - q)) ^ ν)⁻¹).congr fun n ↦
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (mul_pos hx₀ h1q) ν).ne' _
  have hpoch_low : ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 / 4 → ∀ n : ℕ,
      (3 / 4 : ℝ) ^ n ≤ TauCeti.qPochhammer a (q ^ 2) n := fun ha0 ha1 n ↦ by
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, TauCeti.qPochhammer_succ]
      have hqm : (q ^ 2) ^ m ≤ 1 := pow_le_one₀ hq2₀.le hq2₁.le
      exact mul_le_mul ihm (by nlinarith) (by norm_num) (le_trans (by positivity) ihm)
  have hc_bound : ∀ k : ℕ, |c (k + 1)| ≤ (4 / 9 : ℝ) ^ (k + 1) := fun k ↦ by
    dsimp only [c]
    have hp1 := hpoch_low hq2₀.le hq2_le (k + 1)
    have hp2 := hpoch_low (Real.rpow_pos_of_pos hq₀ _).le hq2ν_le (k + 1)
    have hden_ge : (9 / 16 : ℝ) ^ (k + 1) ≤ TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k + 1) *
        TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) (k + 1) := by
      calc (9 / 16 : ℝ) ^ (k + 1) = (3 / 4 : ℝ) ^ (k + 1) * (3 / 4 : ℝ) ^ (k + 1) := by
            rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul hp1 hp2 (by positivity) (le_trans (by positivity) hp1)
    have hden_pos : 0 < TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k + 1) *
        TauCeti.qPochhammer (q ^ (2 * (ν + 1))) (q ^ 2) (k + 1) :=
      lt_of_lt_of_le (by positivity) hden_ge
    have hq_exp : q ^ (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + ν)) ≤
        (1 / 4 : ℝ) ^ (k + 1) := by
      have hge : (2 * (k + 1) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + ν) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        push_cast; nlinarith
      calc q ^ (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + ν))
          ≤ q ^ (2 * (k + 1) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁.le hge
        _ = (q ^ 2) ^ (k + 1) := by
            rw [show (2 * (k + 1) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast, pow_mul]
        _ ≤ (1 / 4 : ℝ) ^ (k + 1) := pow_le_pow_left₀ hq2₀.le hq2_le (k + 1)
    have hx_pow : (x * (1 - q)) ^ (2 * (k + 1)) ≤ 1 :=
      pow_le_one₀ (mul_pos hx₀ h1q).le (by nlinarith)
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hq₀ _), abs_of_pos hden_pos,
      abs_of_pos (pow_pos (mul_pos hx₀ h1q) _), div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    calc q ^ (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + ν)) * (x * (1 - q)) ^ (2 * (k + 1))
        ≤ (1 / 4 : ℝ) ^ (k + 1) * 1 :=
          mul_le_mul hq_exp hx_pow (pow_nonneg (mul_pos hx₀ h1q).le _) (by positivity)
      _ = (4 / 9 : ℝ) ^ (k + 1) * (9 / 16 : ℝ) ^ (k + 1) := by rw [mul_one, ← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hden_ge (by positivity)
  rw [hc_sum.tsum_eq_zero_add, show c 0 = 1 by simp [c]]
  have hgeom : Summable fun k : ℕ ↦ (4 / 9 : ℝ) ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hle : -(∑' k : ℕ, (4 / 9 : ℝ) ^ (k + 1)) ≤ ∑' k : ℕ, c (k + 1) := by
    rw [← tsum_neg]
    exact hgeom.neg.tsum_le_tsum (fun k ↦ neg_le_of_abs_le (hc_bound k))
      ((summable_nat_add_iff 1).mpr hc_sum)
  have hsum_val : (∑' k : ℕ, (4 / 9 : ℝ) ^ (k + 1)) = 4 / 5 := by
    simp only [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  linarith

end JacksonQBessel2NormDiffEq

end QCalculus
