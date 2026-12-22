module

public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGamma

/-!
# Real $q$-Gamma API, Left-Sided $q$-Fractional Integrals, and Caputo $q$-Derivatives

Foundational Layer 3 development of the real $q$-Gamma function, the asymmetric $q$-power difference
kernel, the Riemann--Liouville left-sided $q$-fractional integral $I_q^\nu$, and the Caputo
$q$-fractional derivative ${}^C D_q^\alpha$ for $0 < q < 1$:

1. **Real $q$-Gamma API**: `QCalculus.qGammaReal`, real-valued agreement with `QCalculus.qGamma`,
   functional equation, integer factorial specialization, strict positivity, nonvanishing, and
   continuity on $(0, \infty)$.
2. **Asymmetric $q$-power difference and $q$-fractional integral**: `QCalculus.qSubPow` and
   `QCalculus.qFracInt`, scaling invariance, exact infinite-series representation
   `qFracInt_eq_tsum`, summability under $q$-orbit bounds, linearity, power and constant formulas,
   uniform norm bounds, and continuity on $[0, T]$.
3. **Semigroup and Caputo composition laws**: the finite $q$-binomial convolution identity
   `qBinomial_convolution`, the semigroup law `qFracInt_qFracInt`, Jackson $q$-differentiation of
   `qFracInt` (`qDeriv_qFracInt`), and left/right Caputo inversion and composition formulas
   (`caputoQDeriv_qFracInt`, `caputoQDeriv_qFracInt_of_lt`, `qFracInt_caputoQDeriv`,
   `qFracInt_caputoQDeriv_eq_caputoQDeriv`).
4. **Non-vacuity and sharpness witnesses**: concrete evaluations at $q = 1/2$ and separation
   witnesses.

## Main declarations

* `QCalculus.qGammaReal`, `QCalculus.qGammaReal_def`, `QCalculus.qGamma_ofReal`,
  `QCalculus.qGammaReal_one`, `QCalculus.qGammaReal_add_one`,
  `QCalculus.qGammaReal_natCast_add_one`, `QCalculus.qGammaReal_pos`,
  `QCalculus.qGammaReal_ne_zero`, `QCalculus.continuousOn_qGammaReal`.
* `QCalculus.qSubPow`, `QCalculus.qSubPow_def`, `QCalculus.qSubPow_nonpos`,
  `QCalculus.qSubPow_pos`, `QCalculus.qSubPow_mul_left`.
* `QCalculus.qFracInt`, `QCalculus.qFracInt_def`, `QCalculus.qFracInt_zero_order`,
  `QCalculus.qFracInt_zero`, `QCalculus.qFracInt_of_nonpos`, `QCalculus.qFracInt_of_pos`,
  `QCalculus.summable_qFracInt_series`, `QCalculus.qFracInt_eq_tsum`, `QCalculus.qFracInt_add`,
  `QCalculus.qFracInt_sub`, `QCalculus.qFracInt_const_mul`, `QCalculus.qFracInt_neg`,
  `QCalculus.qFracInt_congr`, `QCalculus.qFracInt_const`, `QCalculus.qFracInt_pow`,
  `QCalculus.qFracInt_rpow`, `QCalculus.abs_qFracInt_le`, `QCalculus.continuousOn_qFracInt`.
* `QCalculus.qBinomial_convolution`, `QCalculus.qFracInt_qFracInt`,
  `QCalculus.caputoQDeriv`, `QCalculus.caputoQDeriv_def`, `QCalculus.caputoQDeriv_of_lt_one`,
  `QCalculus.caputoQDeriv_add`, `QCalculus.caputoQDeriv_const_mul`,
  `QCalculus.caputoQDeriv_const`, `QCalculus.qDeriv_qFracInt`, `QCalculus.caputoQDeriv_qFracInt`,
  `QCalculus.caputoQDeriv_qFracInt_of_lt`, `QCalculus.qFracInt_caputoQDeriv`,
  `QCalculus.qFracInt_caputoQDeriv_eq_caputoQDeriv`.
* `QCalculus.qGammaReal_one_half_one`, `QCalculus.qFracInt_one_half_one_const_one`,
  `QCalculus.qFracInt_one_half_one_id_ne_one`, `QCalculus.caputoQDeriv_one_half_half_const_one`,
  `QCalculus.caputoQDeriv_qFracInt_one_half_witness`.
-/

@[expose] public section

namespace QCalculus

open Filter Finset
open scoped Topology

/-! ### Real $q$-Gamma API -/

section RealQGamma

/-- The real-valued $q$-Gamma function $\Gamma_q(x) = \mathrm{Re}(\Gamma_q((x : \mathbb{C})))$
for $q, x \in \mathbb{R}$. -/
noncomputable def qGammaReal (q x : ℝ) : ℝ := (qGamma q (x : ℂ)).re

/-- Defining formula for `QCalculus.qGammaReal`. -/
theorem qGammaReal_def (q x : ℝ) : qGammaReal q x = (qGamma q (x : ℂ)).re := rfl

private lemma norm_real_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖q‖ < 1 := by
  rw [Real.norm_of_nonneg hq0.le]; exact hq1

private lemma qPochhammerInf_ofReal_eq {q : ℝ} (hq : ‖q‖ < 1) (a : ℝ) :
    Complex.ofReal (TauCeti.qPochhammerInf a q) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real] using hq
  have h1 := (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq a)
  have h2 : Tendsto (Complex.ofReal ∘ TauCeti.qPochhammer a q) atTop
      (𝓝 (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
    (TauCeti.tendsto_qPochhammer hqC (a : ℂ)).congr fun m ↦ by
      change TauCeti.qPochhammer (a : ℂ) (q : ℂ) m =
        Complex.ofRealHom (TauCeti.qPochhammer a q m)
      exact (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm
  exact tendsto_nhds_unique h1 h2

private lemma qPochhammerInf_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) : 0 < TauCeti.qPochhammerInf a q := by
  have hq : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have hne : TauCeti.qPochhammerInf a q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
    linarith [(mul_le_of_le_one_right ha0 (pow_le_one₀ (n := k) hq0.le hq1.le)).trans_lt ha1]
  have hnn : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hq a)
      (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha1 hq0.le hq1.le m).le)
  exact lt_of_le_of_ne hnn hne.symm

/-- Agreement `(qGammaReal q x : ℂ) = qGamma q x` for $0 < q < 1$ and $x \in \mathbb{R}$. -/
theorem qGamma_ofReal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) :
    (qGammaReal q x : ℂ) = qGamma q (x : ℂ) := by
  have hq : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have h1q : 0 ≤ 1 - q := (sub_pos.mpr hq1).le
  have h1qx : ((1 - q : ℝ) : ℂ) ^ ((1 : ℂ) - (x : ℂ)) =
      (((1 - q) ^ (1 - x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow h1q]
  have hqx : (q : ℂ) ^ (x : ℂ) = ((q ^ x : ℝ) : ℂ) := (Complex.ofReal_cpow hq0.le x).symm
  have hstar : star (qGamma q (x : ℂ)) = qGamma q (x : ℂ) := by
    rw [qGamma_def, h1qx, hqx, star_div₀, star_mul,
      TauCeti.star_qPochhammerInf hq, TauCeti.star_qPochhammerInf hq]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  rw [qGammaReal_def]
  exact Complex.conj_eq_iff_re.mp (by simpa only [Complex.star_def] using hstar)

/-- Unit evaluation `qGammaReal q 1 = 1` for $0 < q < 1$. -/
@[simp, grind =]
theorem qGammaReal_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : qGammaReal q 1 = 1 := by
  rw [qGammaReal_def, Complex.ofReal_one, qGamma_one hq0 hq1, Complex.one_re]

private lemma qGammaReal_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) :
    qGammaReal q x =
      (1 - q) ^ (1 - x) * TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ x) q := by
  have hq : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have h1qx : ((1 - q : ℝ) : ℂ) ^ ((1 : ℂ) - (x : ℂ)) =
      (((1 - q) ^ (1 - x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow (sub_pos.mpr hq1).le]
  have hqx : (q : ℂ) ^ (x : ℂ) = ((q ^ x : ℝ) : ℂ) := (Complex.ofReal_cpow hq0.le x).symm
  apply Complex.ofReal_injective
  rw [qGamma_ofReal hq0 hq1 x, qGamma_def, h1qx, hqx,
    ← qPochhammerInf_ofReal_eq hq q, ← qPochhammerInf_ofReal_eq hq (q ^ x)]
  simp only [Complex.ofReal_div, Complex.ofReal_mul]

/-- Functional equation $\Gamma_q(x + 1) = \frac{1 - q^x}{1 - q}\,\Gamma_q(x)$ for $0 < q < 1$
and $0 < x$. -/
theorem qGammaReal_add_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) :
    qGammaReal q (x + 1) = ((1 - q ^ x) / (1 - q)) * qGammaReal q x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_sub, Complex.ofReal_one, qGamma_ofReal hq0 hq1 (x + 1),
    qGamma_ofReal hq0 hq1 x, Complex.ofReal_cpow hq0.le x]
  simpa only [Complex.ofReal_add, Complex.ofReal_one] using
    qGamma_add_one hq0 hq1 (by simpa only [Complex.ofReal_re] using hx)

/-- Agreement with `QCalculus.qGammaNat` at positive integers:
$\Gamma_q(n + 1) = [n]_q!$ for $0 < q < 1$ and $n \in \mathbb{N}$. -/
theorem qGammaReal_natCast_add_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qGammaReal q (n + 1 : ℕ) = qGammaNat q (n + 1) := by
  apply Complex.ofReal_injective
  rw [qGamma_ofReal hq0 hq1 (n + 1 : ℕ), Complex.ofReal_natCast,
    qGamma_natCast_add_one hq0 hq1 n]
  simp only [qGammaNat_succ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_succ, Complex.ofReal_mul, ih]
    congr 1
    rw [qInt_eq_one_sub_pow_div hq1.ne,
      qInt_eq_one_sub_pow_div (Complex.ofReal_ne_one.mpr hq1.ne)]
    push_cast; rfl

/-- Strict positivity $0 < \Gamma_q(x)$ for $0 < q < 1$ and $0 < x$. -/
theorem qGammaReal_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) :
    0 < qGammaReal q x := by
  rw [qGammaReal_eq hq0 hq1 x]
  have h1q : 0 < (1 - q) ^ (1 - x) := Real.rpow_pos_of_pos (sub_pos.mpr hq1) (1 - x)
  have hpq : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_pos hq0 hq1 hq0.le hq1
  have hpx : 0 < TauCeti.qPochhammerInf (q ^ x) q :=
    qPochhammerInf_pos hq0 hq1 (Real.rpow_nonneg hq0.le x) (Real.rpow_lt_one hq0.le hq1 hx)
  positivity

/-- Nonvanishing $\Gamma_q(x) \ne 0$ for $0 < q < 1$ and $0 < x$. -/
theorem qGammaReal_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) :
    qGammaReal q x ≠ 0 :=
  (qGammaReal_pos hq0 hq1 hx).ne'

/-- Continuity of $x \mapsto \Gamma_q(x)$ on $(0, \infty)$ for $0 < q < 1$. -/
theorem continuousOn_qGammaReal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousOn (qGammaReal q) (Set.Ioi 0) := by
  have hsub : Set.MapsTo Complex.ofReal (Set.Ioi 0) {z : ℂ | 0 < z.re} := fun x hx ↦
    show 0 < (x : ℂ).re by simpa only [Complex.ofReal_re] using Set.mem_Ioi.mp hx
  exact (Complex.continuous_re.continuousOn.comp
    ((continuousOn_qGamma hq0 hq1).comp Complex.continuous_ofReal.continuousOn hsub)
    (Set.mapsTo_univ _ _)).congr fun _ _ ↦ rfl

end RealQGamma

/-! ### Asymmetric $q$-power difference and left-sided $q$-fractional integral -/

section QSubPowAndQFracInt

/-- The asymmetric $q$-power difference $(x - y)_q^{(\nu)} = x^\nu \frac{(y/x; q)_\infty}
{(q^\nu y/x; q)_\infty}$ for $x > 0$ (and $0$ for $x \le 0$). -/
noncomputable def qSubPow (q x y ν : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else x ^ ν * (TauCeti.qPochhammerInf (y / x) q / TauCeti.qPochhammerInf (q ^ ν * (y / x)) q)

/-- Defining formula for `QCalculus.qSubPow`. -/
theorem qSubPow_def (q x y ν : ℝ) :
    qSubPow q x y ν =
      if x ≤ 0 then 0
      else x ^ ν *
        (TauCeti.qPochhammerInf (y / x) q / TauCeti.qPochhammerInf (q ^ ν * (y / x)) q) :=
  rfl

/-- Vanishing of `QCalculus.qSubPow` for nonpositive first argument $x \le 0$. -/
theorem qSubPow_nonpos {q x y ν : ℝ} (hx : x ≤ 0) : qSubPow q x y ν = 0 := by
  simp [qSubPow_def, hx]

/-- Strict positivity $0 < (x - y)_q^{(\nu)}$ for $0 < q < 1$, $0 < x$, $0 \le y < x$, and
$q^\nu (y / x) < 1$. -/
theorem qSubPow_pos {q x y ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x)
    (hy0 : 0 ≤ y) (hyx : y < x) (hqν : q ^ ν * (y / x) < 1) :
    0 < qSubPow q x y ν := by
  simp only [qSubPow_def, hx.not_ge, ↓reduceIte]
  have hyx_nn : 0 ≤ y / x := div_nonneg hy0 hx.le
  exact mul_pos (Real.rpow_pos_of_pos hx ν)
    (div_pos (qPochhammerInf_pos hq0 hq1 hyx_nn ((div_lt_one hx).mpr hyx))
      (qPochhammerInf_pos hq0 hq1 (mul_nonneg (Real.rpow_nonneg hq0.le ν) hyx_nn) hqν))

/-- Positive homogeneity $(c x - c y)_q^{(\nu)} = c^\nu (x - y)_q^{(\nu)}$ for $0 < c$. -/
theorem qSubPow_mul_left {q x y ν c : ℝ} (hc : 0 < c) :
    qSubPow q (c * x) (c * y) ν = c ^ ν * qSubPow q x y ν := by
  by_cases hx : x ≤ 0
  · simp [qSubPow_def, hx, mul_nonpos_of_nonneg_of_nonpos hc.le hx]
  · have hxpos : 0 < x := lt_of_not_ge hx
    simp [qSubPow_def, hx, (mul_pos hc hxpos).not_ge, mul_div_mul_left y x hc.ne',
      Real.mul_rpow hc.le hxpos.le, mul_assoc]

/-- Left-sided Riemann--Liouville $q$-fractional integral of order $\nu$ based at $0$:
$I_q^\nu f(t) = \frac{1}{\Gamma_q(\nu)} \int_0^t (t - q s)_q^{(\nu - 1)} f(s)\,d_q s$ for
$\nu \ne 0$, $t > 0$ (with $I_q^0 f(t) = f(t)$ and $I_q^\nu f(t) = 0$ for $t \le 0$,
$\nu \ne 0$). -/
noncomputable def qFracInt (q ν : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if ν = 0 then f t
  else if t ≤ 0 then 0
  else (qGammaReal q ν)⁻¹ * jacksonIntegral q (fun s ↦ qSubPow q t (q * s) (ν - 1) * f s) t

/-- Defining formula for `QCalculus.qFracInt`. -/
theorem qFracInt_def (q ν : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    qFracInt q ν f t =
      if ν = 0 then f t
      else if t ≤ 0 then 0
      else (qGammaReal q ν)⁻¹ *
        jacksonIntegral q (fun s ↦ qSubPow q t (q * s) (ν - 1) * f s) t :=
  rfl

/-- At order $\nu = 0$, `QCalculus.qFracInt q 0 f t = f t`. -/
@[simp, grind =]
theorem qFracInt_zero_order (q : ℝ) (f : ℝ → ℝ) (t : ℝ) : qFracInt q 0 f t = f t := by
  simp [qFracInt_def]

/-- At $t = 0$, `QCalculus.qFracInt q ν f 0 = 0` for $\nu \ne 0$. -/
theorem qFracInt_zero {q ν : ℝ} (hν : ν ≠ 0) (f : ℝ → ℝ) : qFracInt q ν f 0 = 0 := by
  simp [qFracInt_def, hν]

/-- For $t \le 0$ and $\nu \ne 0$, `QCalculus.qFracInt q ν f t = 0`. -/
theorem qFracInt_of_nonpos {q ν : ℝ} (hν : ν ≠ 0) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ≤ 0) :
    qFracInt q ν f t = 0 := by
  simp [qFracInt_def, hν, ht]

/-- Evaluation formula for `QCalculus.qFracInt` when $\nu \ne 0$ and $0 < t$. -/
theorem qFracInt_of_pos {q ν : ℝ} (hν : ν ≠ 0) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    qFracInt q ν f t =
      (qGammaReal q ν)⁻¹ *
        jacksonIntegral q (fun s ↦ qSubPow q t (q * s) (ν - 1) * f s) t := by
  simp [qFracInt_def, hν, ht.not_ge]

/-- Summability of the $q$-fractional integral series under a uniform $q$-orbit bound
$\lvert f(t q^n) \rvert \le M$ for $0 < q < 1$. -/
theorem summable_qFracInt_series {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ν : ℝ)
    {f : ℝ → ℝ} {t M : ℝ} (hf : ∀ n : ℕ, |f (t * q ^ n)| ≤ M) :
    Summable fun n : ℕ ↦
      (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) * q ^ n * f (t * q ^ n) := by
  have hq : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have hbase := (summable_norm_qBinomial_term (q ^ ν) hq hq).mul_left (max M 0)
  refine (hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
  calc
    ‖(TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) * q ^ n‖ * |f (t * q ^ n)|
        ≤ ‖(TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) * q ^ n‖ *
            max M 0 :=
          mul_le_mul_of_nonneg_left ((hf n).trans (le_max_left _ _)) (norm_nonneg _)
    _ = max M 0 * ‖(TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) * q ^ n‖ :=
          mul_comm _ _

/-- Exact infinite-series representation of `QCalculus.qFracInt`: for $0 < q < 1$, $0 < \nu$,
and $0 < t$,
$I_q^\nu f(t) = (1 - q)^\nu t^\nu \sum_{n=0}^\infty \frac{(q^\nu; q)_n}{(q; q)_n} q^n f(t q^n)$. -/
theorem qFracInt_eq_tsum {q ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : 0 < ν)
    (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    qFracInt q ν f t =
      (1 - q) ^ ν * t ^ ν *
        ∑' n : ℕ, (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) *
          q ^ n * f (t * q ^ n) := by
  have hq : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hpq_ne : TauCeti.qPochhammerInf q q ≠ 0 := (qPochhammerInf_pos hq0 hq1 hq0.le hq1).ne'
  have hpν_ne : TauCeti.qPochhammerInf (q ^ ν) q ≠ 0 :=
    (qPochhammerInf_pos hq0 hq1 (Real.rpow_nonneg hq0.le ν)
      (Real.rpow_lt_one hq0.le hq1 hν)).ne'
  rw [qFracInt_of_pos hν.ne' f ht, jacksonIntegral_def, qGammaReal_eq hq0 hq1 ν]
  have h1q_inv : ((1 - q) ^ (1 - ν))⁻¹ * (1 - q) = (1 - q) ^ ν := by
    rw [← Real.rpow_neg h1q.le, ← Real.rpow_add_one h1q.ne']; congr 1; ring
  have ht_split : t = t ^ ν * t ^ (1 - ν) := by
    rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
  have hpre :
      ((1 - q) ^ (1 - ν) * TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ ν) q)⁻¹ *
          ((1 - q) * t) =
        ((1 - q) ^ ν * t ^ ν) *
          ((TauCeti.qPochhammerInf (q ^ ν) q / TauCeti.qPochhammerInf q q) * t ^ (1 - ν)) := by
    calc
      _ = (((1 - q) ^ (1 - ν))⁻¹ * (1 - q)) * t *
            (TauCeti.qPochhammerInf (q ^ ν) q / TauCeti.qPochhammerInf q q) := by
            field_simp [hpq_ne, hpν_ne]
      _ = (1 - q) ^ ν * (t ^ ν * t ^ (1 - ν)) *
            (TauCeti.qPochhammerInf (q ^ ν) q / TauCeti.qPochhammerInf q q) := by
            rw [h1q_inv]; congr 2
      _ = _ := by ring
  rw [← mul_assoc, hpre, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [qSubPow_def, ht.not_ge, ↓reduceIte]
  have harg1 : q * (t * q ^ n) / t = q ^ (n + 1) := by rw [pow_succ']; field_simp [ht.ne']
  have harg2 : q ^ (ν - 1) * q ^ (n + 1) = q ^ ν * q ^ n := by
    rw [pow_succ', ← mul_assoc, ← Real.rpow_add_one hq0.ne' (ν - 1), sub_add_cancel]
  rw [harg1, harg2]
  have hshift1 : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
    rw [pow_succ']; exact TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n
  have hshift2 : TauCeti.qPochhammerInf (q ^ ν) q =
      TauCeti.qPochhammer (q ^ ν) q n * TauCeti.qPochhammerInf (q ^ ν * q ^ n) q :=
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ ν) n
  have hqqn_ne : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hpqn1_ne : TauCeti.qPochhammerInf (q ^ (n + 1)) q ≠ 0 := by
    rw [pow_succ']
    exact (qPochhammerInf_pos hq0 hq1 (mul_nonneg hq0.le (pow_nonneg hq0.le n))
      ((mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)).trans_lt hq1)).ne'
  have hpνn_ne : TauCeti.qPochhammerInf (q ^ ν * q ^ n) q ≠ 0 :=
    (qPochhammerInf_pos hq0 hq1 (mul_nonneg (Real.rpow_nonneg hq0.le ν) (pow_nonneg hq0.le n))
      ((mul_le_of_le_one_right (Real.rpow_nonneg hq0.le ν)
        (pow_le_one₀ hq0.le hq1.le)).trans_lt (Real.rpow_lt_one hq0.le hq1 hν))).ne'
  have htpow : t ^ (1 - ν) * t ^ (ν - 1) = 1 := by
    rw [← Real.rpow_add ht, show (1 - ν) + (ν - 1) = 0 by ring, Real.rpow_zero]
  calc
    TauCeti.qPochhammerInf (q ^ ν) q / TauCeti.qPochhammerInf q q * t ^ (1 - ν) *
        (q ^ n * (t ^ (ν - 1) * (TauCeti.qPochhammerInf (q ^ (n + 1)) q /
          TauCeti.qPochhammerInf (q ^ ν * q ^ n) q) * f (t * q ^ n)))
        = (TauCeti.qPochhammerInf (q ^ ν) q / TauCeti.qPochhammerInf q q) *
            (TauCeti.qPochhammerInf (q ^ (n + 1)) q /
              TauCeti.qPochhammerInf (q ^ ν * q ^ n) q) *
            (t ^ (1 - ν) * t ^ (ν - 1)) * q ^ n * f (t * q ^ n) := by ring
    _ = _ := by rw [htpow, mul_one, hshift1, hshift2]; field_simp [hqqn_ne, hpqn1_ne, hpνn_ne]

private lemma qFracInt_eq_tsum_of_nonneg {q ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : 0 < ν)
    (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    qFracInt q ν f t =
      (1 - q) ^ ν * t ^ ν *
        ∑' n : ℕ, (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) *
          q ^ n * f (t * q ^ n) := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [qFracInt_zero hν.ne' f, Real.zero_rpow hν.ne', mul_zero, zero_mul]
  · exact qFracInt_eq_tsum hq0 hq1 hν f htpos

/-- Additivity of `QCalculus.qFracInt` for $0 < q < 1$, $\nu \ge 0$, and $q$-orbit-bounded
functions. -/
theorem qFracInt_add {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ν : ℝ} (hν : 0 ≤ ν)
    {f g : ℝ → ℝ} {t : ℝ}
    (hf : ∃ M, ∀ n : ℕ, |f (t * q ^ n)| ≤ M)
    (hg : ∃ M, ∀ n : ℕ, |g (t * q ^ n)| ≤ M) :
    qFracInt q ν (fun s ↦ f s + g s) t = qFracInt q ν f t + qFracInt q ν g t := by
  rcases hν.eq_or_lt with rfl | hνpos
  · simp only [qFracInt_zero_order]
  · by_cases ht : t ≤ 0
    · simp only [qFracInt_of_nonpos hνpos.ne' _ ht, add_zero]
    · obtain ⟨M₁, hM₁⟩ := hf; obtain ⟨M₂, hM₂⟩ := hg
      have htpos : 0 < t := lt_of_not_ge ht
      rw [qFracInt_eq_tsum hq0 hq1 hνpos _ htpos, qFracInt_eq_tsum hq0 hq1 hνpos f htpos,
        qFracInt_eq_tsum hq0 hq1 hνpos g htpos, ← mul_add,
        ← (summable_qFracInt_series hq0 hq1 ν hM₁).tsum_add
          (summable_qFracInt_series hq0 hq1 ν hM₂)]
      congr 1; exact tsum_congr fun n ↦ by ring

/-- Left scalar homogeneity of `QCalculus.qFracInt`. -/
theorem qFracInt_const_mul (q ν c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    qFracInt q ν (fun s ↦ c * f s) t = c * qFracInt q ν f t := by
  by_cases hν : ν = 0
  · subst hν; simp
  · by_cases ht : t ≤ 0
    · simp only [qFracInt_of_nonpos hν _ ht, mul_zero]
    · have htpos : 0 < t := lt_of_not_ge ht
      rw [qFracInt_of_pos hν _ htpos, qFracInt_of_pos hν f htpos, jacksonIntegral_def,
        jacksonIntegral_def]
      have hts :
          (∑' n : ℕ, q ^ n * (qSubPow q t (q * (t * q ^ n)) (ν - 1) * (c * f (t * q ^ n)))) =
            c * ∑' n : ℕ, q ^ n * (qSubPow q t (q * (t * q ^ n)) (ν - 1) * f (t * q ^ n)) := by
        rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
      rw [hts]; ring

/-- Negation rule for `QCalculus.qFracInt`. -/
theorem qFracInt_neg (q ν : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    qFracInt q ν (fun s ↦ -f s) t = -qFracInt q ν f t := by
  simpa only [neg_one_mul] using qFracInt_const_mul q ν (-1) f t

/-- Subtractivity of `QCalculus.qFracInt` for $0 < q < 1$, $\nu \ge 0$, and $q$-orbit-bounded
functions. -/
theorem qFracInt_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ν : ℝ} (hν : 0 ≤ ν)
    {f g : ℝ → ℝ} {t : ℝ}
    (hf : ∃ M, ∀ n : ℕ, |f (t * q ^ n)| ≤ M)
    (hg : ∃ M, ∀ n : ℕ, |g (t * q ^ n)| ≤ M) :
    qFracInt q ν (fun s ↦ f s - g s) t = qFracInt q ν f t - qFracInt q ν g t := by
  rw [show (fun s ↦ f s - g s) = fun s ↦ f s + (-g s) from rfl,
    qFracInt_add hq0 hq1 hν hf (by simpa only [abs_neg] using hg), qFracInt_neg, sub_eq_add_neg]

/-- Congruence on $[0, t]$ for `QCalculus.qFracInt` when $0 \le q \le 1$ and $0 \le t$. -/
theorem qFracInt_congr {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ν : ℝ) {f g : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hfg : ∀ s ∈ Set.Icc 0 t, f s = g s) :
    qFracInt q ν f t = qFracInt q ν g t := by
  by_cases hν : ν = 0
  · subst hν; simp only [qFracInt_zero_order]; exact hfg t ⟨ht, le_rfl⟩
  · rcases ht.eq_or_lt with rfl | htpos
    · simp only [qFracInt_zero hν]
    · rw [qFracInt_of_pos hν f htpos, qFracInt_of_pos hν g htpos, jacksonIntegral_def,
        jacksonIntegral_def]
      congr 2
      exact tsum_congr fun n ↦ by
        rw [hfg (t * q ^ n) ⟨mul_nonneg ht (pow_nonneg hq0 n),
          mul_le_of_le_one_right ht (pow_le_one₀ hq0 hq1)⟩]

private lemma qFracInt_congr_Ioc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ν : ℝ} (hν : ν ≠ 0)
    {f g : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hfg : ∀ s ∈ Set.Ioc 0 t, f s = g s) :
    qFracInt q ν f t = qFracInt q ν g t := by
  rw [qFracInt_of_pos hν f ht, qFracInt_of_pos hν g ht, jacksonIntegral_def, jacksonIntegral_def]
  congr 2
  exact tsum_congr fun n ↦ by
    rw [hfg (t * q ^ n) ⟨mul_pos ht (pow_pos hq0 n),
      mul_le_of_le_one_right ht.le (pow_le_one₀ hq0.le hq1.le)⟩]

/-- Real-power formula $I_q^\nu (s \mapsto s^r)(t) = \frac{\Gamma_q(r + 1)}{\Gamma_q(r + \nu + 1)}
t^{r + \nu}$ for $0 < q < 1$, $0 < \nu$, $0 \le r$, and $0 \le t$. -/
theorem qFracInt_rpow {q ν r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : 0 < ν) (hr : 0 ≤ r)
    {t : ℝ} (ht : 0 ≤ t) :
    qFracInt q ν (fun s ↦ s ^ r) t =
      (qGammaReal q (r + 1) / qGammaReal q (r + ν + 1)) * t ^ (r + ν) := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [qFracInt_zero hν.ne', Real.zero_rpow (by linarith), mul_zero]
  · have hq : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
    have hqr1_lt : q ^ (r + 1) < 1 := Real.rpow_lt_one hq0.le hq1 (by linarith)
    have hqr1_norm : ‖q ^ (r + 1)‖ < 1 :=
      norm_real_lt_one (Real.rpow_pos_of_pos hq0 _) hqr1_lt
    have hsum :
        (∑' n : ℕ, (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) *
          q ^ n * (t * q ^ n) ^ r) =
          t ^ r * (TauCeti.qPochhammerInf (q ^ (r + ν + 1)) q /
            TauCeti.qPochhammerInf (q ^ (r + 1)) q) := by
      have hterm : ∀ n : ℕ,
          (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) *
              q ^ n * (t * q ^ n) ^ r =
            t ^ r * ((TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) *
              (q ^ (r + 1)) ^ n) := fun n ↦ by
        have hqn : q ^ n * (t * q ^ n) ^ r = t ^ r * (q ^ (r + 1)) ^ n := by
          calc
            q ^ n * (t * q ^ n) ^ r = t ^ r * (q ^ n * (q ^ (n : ℝ)) ^ r) := by
              rw [Real.mul_rpow htpos.le (pow_nonneg hq0.le n), Real.rpow_natCast]; ring
            _ = t ^ r * (q ^ n * (q ^ r) ^ n) := by
              rw [← Real.rpow_mul hq0.le, mul_comm (n : ℝ) r, Real.rpow_mul hq0.le,
                Real.rpow_natCast]
            _ = t ^ r * (q ^ (r + 1)) ^ n := by
              rw [← mul_pow, mul_comm q (q ^ r), Real.rpow_add_one hq0.ne' r]
        rw [mul_assoc, hqn]; ring
      simp_rw [hterm, tsum_mul_left]
      congr 1
      rw [tsum_qBinomial (q ^ ν) hq hqr1_norm, mul_comm (q ^ ν),
        ← Real.rpow_add hq0, show r + 1 + ν = r + ν + 1 by ring]
    rw [qFracInt_eq_tsum hq0 hq1 hν _ htpos, hsum]
    have hGr1 := qGammaReal_eq hq0 hq1 (r + 1)
    have hGrν1 := qGammaReal_eq hq0 hq1 (r + ν + 1)
    have hpq_ne : TauCeti.qPochhammerInf q q ≠ 0 := (qPochhammerInf_pos hq0 hq1 hq0.le hq1).ne'
    have hpr1_ne : TauCeti.qPochhammerInf (q ^ (r + 1)) q ≠ 0 :=
      (qPochhammerInf_pos hq0 hq1 (Real.rpow_nonneg hq0.le _) hqr1_lt).ne'
    have hprν1_ne : TauCeti.qPochhammerInf (q ^ (r + ν + 1)) q ≠ 0 :=
      (qPochhammerInf_pos hq0 hq1 (Real.rpow_nonneg hq0.le _)
        (Real.rpow_lt_one hq0.le hq1 (by linarith))).ne'
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have h1q_pow :
        (1 - q) ^ (1 - (r + 1)) = (1 - q) ^ ν * (1 - q) ^ (1 - (r + ν + 1)) := by
      rw [← Real.rpow_add h1q]; congr 1; ring
    have ht_pow : t ^ ν * t ^ r = t ^ (r + ν) := by rw [← Real.rpow_add htpos, add_comm]
    rw [show (1 - q) ^ ν * t ^ ν * (t ^ r * (TauCeti.qPochhammerInf (q ^ (r + ν + 1)) q /
        TauCeti.qPochhammerInf (q ^ (r + 1)) q)) =
      (1 - q) ^ ν * (TauCeti.qPochhammerInf (q ^ (r + ν + 1)) q /
        TauCeti.qPochhammerInf (q ^ (r + 1)) q) * (t ^ ν * t ^ r) by ring, ht_pow]
    congr 1
    rw [eq_div_iff (qGammaReal_ne_zero hq0 hq1 (by linarith)), hGr1, hGrν1, h1q_pow]
    have h1q_rν1 : (1 - q) ^ (1 - (r + ν + 1)) ≠ 0 := (Real.rpow_pos_of_pos h1q _).ne'
    field_simp [hpq_ne, hpr1_ne, hprν1_ne, h1q_rν1]

/-- Constant formula $I_q^\nu (s \mapsto c)(t) = \frac{c\,t^\nu}{\Gamma_q(\nu + 1)}$ for
$0 < q < 1$, $0 < \nu$, and $0 \le t$. -/
theorem qFracInt_const {q ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : 0 < ν) (c : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    qFracInt q ν (fun _ ↦ c) t = c * t ^ ν / qGammaReal q (ν + 1) := by
  have h1 := qFracInt_rpow hq0 hq1 hν le_rfl ht
  simp only [Real.rpow_zero, zero_add, qGammaReal_one hq0 hq1, one_div] at h1
  have hmul := congrArg (c * ·) h1
  rw [← qFracInt_const_mul, mul_one] at hmul
  rw [hmul, div_eq_mul_inv]; ring

/-- Natural-power formula $I_q^\nu (s \mapsto s^m)(t) = \frac{\Gamma_q(m + 1)}
{\Gamma_q(m + \nu + 1)} t^{m + \nu}$ for $0 < q < 1$, $0 < \nu$, $m \in \mathbb{N}$, and
$0 \le t$. -/
theorem qFracInt_pow {q ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : 0 < ν) (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    qFracInt q ν (fun s ↦ s ^ m) t =
      (qGammaReal q (m + 1) / qGammaReal q (m + ν + 1)) * t ^ ((m : ℝ) + ν) := by
  simpa only [Real.rpow_natCast] using qFracInt_rpow hq0 hq1 hν (Nat.cast_nonneg m) ht

private lemma qFracInt_coeff_nonneg {q ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : 0 < ν)
    (n : ℕ) :
    0 ≤ (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) * q ^ n :=
  mul_nonneg (div_nonneg
    (TauCeti.qPochhammer_pos (Real.rpow_lt_one hq0.le hq1 hν) hq0.le hq1.le n).le
    (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le n).le) (pow_nonneg hq0.le n)

/-- Uniform pointwise bound $\lvert I_q^\nu f(t) \rvert \le \frac{t^\nu}{\Gamma_q(\nu + 1)} M$
for $0 < q < 1$, $0 < \nu$, $0 \le t$, and $\lvert f(t q^n) \rvert \le M$ for all
$n \in \mathbb{N}$. -/
theorem abs_qFracInt_le {q ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : 0 < ν)
    {f : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hf : ∀ n : ℕ, |f (t * q ^ n)| ≤ M) :
    |qFracInt q ν f t| ≤ (1 / qGammaReal q (ν + 1)) * t ^ ν * M := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [qFracInt_zero hν.ne', abs_zero, Real.zero_rpow hν.ne', mul_zero, zero_mul]
  · have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hsf := summable_qFracInt_series hq0 hq1 ν hf
    have hsM := summable_qFracInt_series hq0 hq1 ν (f := fun _ ↦ M) (t := t) (M := M)
      (fun _ ↦ (abs_of_nonneg hM).le)
    have hle_sum :
        |∑' n : ℕ, (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) *
            q ^ n * f (t * q ^ n)| ≤
          ∑' n : ℕ, (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) *
            q ^ n * M := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hsf.norm).trans ?_
      refine hsf.abs.tsum_le_tsum (fun n ↦ ?_) hsM
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (qFracInt_coeff_nonneg hq0 hq1 hν n)]
      exact mul_le_mul_of_nonneg_left (hf n) (qFracInt_coeff_nonneg hq0 hq1 hν n)
    rw [qFracInt_eq_tsum hq0 hq1 hν f htpos, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1q.le ν) (Real.rpow_nonneg htpos.le ν))]
    calc
      _ ≤ (1 - q) ^ ν * t ^ ν *
              ∑' n : ℕ, (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) *
                q ^ n * M :=
            mul_le_mul_of_nonneg_left hle_sum
              (mul_nonneg (Real.rpow_nonneg h1q.le ν) (Real.rpow_nonneg htpos.le ν))
      _ = qFracInt q ν (fun _ ↦ M) t :=
            (qFracInt_eq_tsum hq0 hq1 hν (fun _ ↦ M) htpos).symm
      _ = (1 / qGammaReal q (ν + 1)) * t ^ ν * M := by
            rw [qFracInt_const hq0 hq1 hν M htpos.le]; ring

/-- Continuity of $t \mapsto I_q^\nu f(t)$ on $[0, T]$ whenever $0 < q < 1$, $0 < \nu$, $0 < T$,
and $f$ is continuous on $[0, T]$. -/
theorem continuousOn_qFracInt {q ν T : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : 0 < ν) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T)) :
    ContinuousOn (qFracInt q ν f) (Set.Icc 0 T) := by
  obtain ⟨t₀, _, ht₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hT.le⟩ hf.abs
  let M : ℝ := |f t₀|
  have hsM : Summable fun n : ℕ ↦
      (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) * q ^ n * M :=
    summable_qFracInt_series hq0 hq1 ν (f := fun _ ↦ M) (t := 0) (M := M)
      (fun _ ↦ (abs_of_nonneg (abs_nonneg _)).le)
  have hmap : ∀ n : ℕ, Set.MapsTo (fun t : ℝ ↦ t * q ^ n) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun n t ht ↦ ⟨mul_nonneg ht.1 (pow_nonneg hq0.le n),
      (mul_le_of_le_one_right ht.1 (pow_le_one₀ hq0.le hq1.le)).trans ht.2⟩
  have hcont_tsum :
      ContinuousOn
        (fun t : ℝ ↦ ∑' n : ℕ,
          (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) *
            q ^ n * f (t * q ^ n))
        (Set.Icc 0 T) := by
    refine continuousOn_tsum (u := fun n ↦
        (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) * q ^ n * M)
      (fun n ↦ continuousOn_const.mul
        (hf.comp (continuous_id.mul continuous_const).continuousOn (hmap n)))
      hsM (fun n t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (qFracInt_coeff_nonneg hq0 hq1 hν n)]
    exact mul_le_mul_of_nonneg_left (ht₀ (hmap n ht)) (qFracInt_coeff_nonneg hq0 hq1 hν n)
  have hcont_rpow : ContinuousOn (fun t : ℝ ↦ (1 - q) ^ ν * t ^ ν) (Set.Icc 0 T) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hν.le)).continuousOn
  exact (hcont_rpow.mul hcont_tsum).congr fun t ht ↦
    qFracInt_eq_tsum_of_nonneg hq0 hq1 hν f ht.1

end QSubPowAndQFracInt

/-! ### $q$-Binomial convolution, semigroup law, and Caputo $q$-derivatives -/

section CompositionAndCaputo

private lemma eq_of_tsum_pow_eq {A B : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsA : Summable fun k : ℕ ↦ |A k| * (r / 2) ^ k)
    (hsB : Summable fun k : ℕ ↦ |B k| * (r / 2) ^ k)
    (heq : ∀ z : ℝ, |z| < r → ∑' k : ℕ, A k * z ^ k = ∑' k : ℕ, B k * z ^ k) :
    ∀ k : ℕ, A k = B k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hr2_pos : 0 < r / 2 := half_pos hr
    have hr2_ne : (r / 2) ^ (k + 1) ≠ 0 := pow_ne_zero _ hr2_pos.ne'
    have hshift : ∀ {C : ℕ → ℝ}, Summable (fun j ↦ |C j| * (r / 2) ^ j) →
        Summable fun m : ℕ ↦ |C (m + (k + 1))| * (r / 2) ^ m := fun {C} hsC ↦
      ((summable_nat_add_iff (k + 1)).mpr hsC |>.div_const ((r / 2) ^ (k + 1))).congr fun m ↦ by
        rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hr2_ne]
    let CA : ℝ := ∑' m : ℕ, |A (m + (k + 1))| * (r / 2) ^ m
    let CB : ℝ := ∑' m : ℕ, |B (m + (k + 1))| * (r / 2) ^ m
    have hCA_nn : 0 ≤ CA := tsum_nonneg fun m ↦ by positivity
    have hCB_nn : 0 ≤ CB := tsum_nonneg fun m ↦ by positivity
    have hε : ∀ ε : ℝ, 0 < ε → |A k - B k| < ε := fun ε hε ↦ by
      let z : ℝ := min (r / 2) (ε / (2 * (CA + CB + 1)))
      have hz_pos : 0 < z := lt_min hr2_pos (by positivity)
      have hz_le : z ≤ r / 2 := min_le_left _ _
      have hz_lt : |z| < r := by rw [abs_of_pos hz_pos]; linarith
      have hsumm_z : ∀ {C : ℕ → ℝ}, Summable (fun j ↦ |C j| * (r / 2) ^ j) →
          Summable fun j : ℕ ↦ C j * z ^ j := fun {C} hsC ↦
        (hsC.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_pos.le hz_le j) (abs_nonneg _))
          |>.of_norm
      have hsplit : ∀ {C : ℕ → ℝ}, Summable (fun j ↦ C j * z ^ j) →
          ∑' j : ℕ, C j * z ^ j =
            (∑ m ∈ range k, C m * z ^ m) +
              z ^ k * (C k + z * ∑' m : ℕ, C (m + (k + 1)) * z ^ m) := fun {C} hsC ↦ by
        rw [← hsC.sum_add_tsum_nat_add k]
        congr 1
        rw [((summable_nat_add_iff k).mpr hsC).tsum_eq_zero_add, zero_add, mul_add,
          mul_comm (C k) (z ^ k), ← mul_assoc, mul_comm (z ^ k) z]
        congr 2
        rw [← tsum_mul_left]
        exact tsum_congr fun m ↦ by
          rw [show m + 1 + k = m + (k + 1) by omega, pow_add, pow_succ]; ring
      have htail : ∀ {C : ℕ → ℝ}, Summable (fun m ↦ |C (m + (k + 1))| * (r / 2) ^ m) →
          |∑' m : ℕ, C (m + (k + 1)) * z ^ m| ≤
            ∑' m : ℕ, |C (m + (k + 1))| * (r / 2) ^ m := fun {C} hsC ↦ by
        have hst : Summable fun m : ℕ ↦ ‖C (m + (k + 1)) * z ^ m‖ :=
          hsC.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_pos.le hz_le m) (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hst).trans ?_
        exact (hst.congr fun _ ↦ Real.norm_eq_abs _).tsum_le_tsum (fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_pos.le hz_le m) (abs_nonneg _)) hsC
      have hhead : ∑ m ∈ range k, A m * z ^ m = ∑ m ∈ range k, B m * z ^ m :=
        sum_congr rfl fun m hm ↦ by rw [ih m (mem_range.mp hm)]
      have heqz := heq z hz_lt
      rw [hsplit (hsumm_z hsA), hsplit (hsumm_z hsB), hhead, add_left_cancel_iff] at heqz
      have hrem := mul_left_cancel₀ (pow_ne_zero k hz_pos.ne') heqz
      have hdiff : A k - B k =
          z * ((∑' m : ℕ, B (m + (k + 1)) * z ^ m) -
            (∑' m : ℕ, A (m + (k + 1)) * z ^ m)) := by linarith
      rw [hdiff, abs_mul, abs_of_pos hz_pos]
      have hsum_abs :
          |(∑' m : ℕ, B (m + (k + 1)) * z ^ m) -
              (∑' m : ℕ, A (m + (k + 1)) * z ^ m)| ≤ CA + CB :=
        (abs_sub _ _).trans (by linarith [htail (hshift hsB), htail (hshift hsA)])
      calc
        z * _ ≤ z * (CA + CB) := mul_le_mul_of_nonneg_left hsum_abs hz_pos.le
        _ ≤ (ε / (2 * (CA + CB + 1))) * (CA + CB) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ < (ε / (2 * (CA + CB + 1))) * (2 * (CA + CB + 1)) := by gcongr; linarith
        _ = ε := div_mul_cancel₀ ε (by positivity)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε' ↦ by linarith [hε ε hε']) (abs_nonneg _)))

/-- Finite $q$-binomial convolution identity for $a, b \in \mathbb{R}$ and $\lvert q \rvert < 1$:
$\sum_{m=0}^k \frac{(a; q)_m}{(q; q)_m} b^m \frac{(b; q)_{k - m}}{(q; q)_{k - m}} =
\frac{(a b; q)_k}{(q; q)_k}$. -/
theorem qBinomial_convolution {q : ℝ} (hq : |q| < 1) (a b : ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1),
      (TauCeti.qPochhammer a q m / TauCeti.qPochhammer q q m) * b ^ m *
        (TauCeti.qPochhammer b q (k - m) / TauCeti.qPochhammer q q (k - m)) =
      TauCeti.qPochhammer (a * b) q k / TauCeti.qPochhammer q q k := by
  have hq_norm : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs] using hq
  let u : ℕ → ℝ := fun m ↦ (TauCeti.qPochhammer a q m / TauCeti.qPochhammer q q m) * b ^ m
  let v : ℕ → ℝ := fun n ↦ TauCeti.qPochhammer b q n / TauCeti.qPochhammer q q n
  let r : ℝ := min (1 / 2) (1 / (2 * (|b| + 1)))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hbr_lt : ∀ z : ℝ, |z| < r → ‖b * z‖ < 1 := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |b| * |z| ≤ |b| * (1 / (2 * (|b| + 1))) :=
        mul_le_mul_of_nonneg_left (hz.le.trans (min_le_right _ _)) (abs_nonneg b)
      _ < (|b| + 1) * (1 / (2 * (|b| + 1))) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [show |b| + 1 ≠ 0 by positivity]
      _ < 1 := by norm_num
  have hzr_lt : ∀ z : ℝ, |z| < r → ‖z‖ < 1 := fun z hz ↦ by
    rw [Real.norm_eq_abs]; linarith [min_le_left (1 / 2) (1 / (2 * (|b| + 1)))]
  have hsu : ∀ {z : ℝ}, |z| < r → Summable fun m : ℕ ↦ ‖u m * z ^ m‖ := fun {z} hz ↦
    (summable_norm_qBinomial_term a hq_norm (hbr_lt z hz)).congr fun m ↦ by
      dsimp only [u]; rw [mul_pow, mul_assoc]
  have hsv : ∀ {z : ℝ}, |z| < r → Summable fun n : ℕ ↦ ‖v n * z ^ n‖ := fun {z} hz ↦
    summable_norm_qBinomial_term b hq_norm (hzr_lt z hz)
  have hcp_term : ∀ (z : ℝ) (n : ℕ),
      ∑ m ∈ range (n + 1), (u m * z ^ m) * (v (n - m) * z ^ (n - m)) =
        (∑ m ∈ range (n + 1), u m * v (n - m)) * z ^ n := fun z n ↦ by
    rw [sum_mul]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    calc
      (u m * z ^ m) * (v (n - m) * z ^ (n - m)) = u m * v (n - m) * (z ^ m * z ^ (n - m)) := by
        ring
      _ = u m * v (n - m) * z ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
  have heq : ∀ z : ℝ, |z| < r →
      (∑' k : ℕ, (∑ m ∈ range (k + 1), u m * v (k - m)) * z ^ k) =
        ∑' k : ℕ, (TauCeti.qPochhammer (a * b) q k / TauCeti.qPochhammer q q k) * z ^ k := by
    intro z hz
    have hbz := hbr_lt z hz
    have hzz := hzr_lt z hz
    have hm : (∑' m : ℕ, u m * z ^ m) =
        TauCeti.qPochhammerInf (a * (b * z)) q / TauCeti.qPochhammerInf (b * z) q := by
      rw [← tsum_qBinomial a hq_norm hbz]
      exact tsum_congr fun m ↦ by dsimp only [u]; rw [mul_pow, mul_assoc]
    have hcp := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hsu hz) (hsv hz)
    simp_rw [hcp_term z] at hcp
    rw [← hcp, hm, tsum_qBinomial b hq_norm hzz, tsum_qBinomial (a * b) hq_norm hzz,
      div_mul_div_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hbz), mul_assoc]
  have hr2_lt : |r / 2| < r := by rw [abs_of_pos (half_pos hr_pos)]; linarith
  have hsA : Summable fun k : ℕ ↦ |∑ m ∈ range (k + 1), u m * v (k - m)| * (r / 2) ^ k := by
    refine (summable_norm_sum_mul_range_of_summable_norm (hsu hr2_lt) (hsv hr2_lt)).congr
      fun n ↦ ?_
    rw [hcp_term (r / 2) n, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (half_pos hr_pos) n)]
  have hsB : Summable fun k : ℕ ↦
      |TauCeti.qPochhammer (a * b) q k / TauCeti.qPochhammer q q k| * (r / 2) ^ k := by
    refine (summable_norm_qBinomial_term (a * b) hq_norm (hzr_lt (r / 2) hr2_lt)).congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (half_pos hr_pos) k)]
  exact eq_of_tsum_pow_eq hr_pos hsA hsB heq k

private lemma qFracInt_series_comp {q μ ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hμ : 0 < μ) (hν1 : 0 < ν + 1) {f g : ℝ → ℝ} {t M : ℝ} (ht : 0 < t)
    (hf : ∀ s ∈ Set.Ioc 0 t, |f s| ≤ M)
    (hg : ∀ s ∈ Set.Ioc 0 t,
      g s = (1 - q) ^ ν * s ^ ν *
        ∑' n : ℕ, (TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n) *
          q ^ n * f (s * q ^ n)) :
    qFracInt q μ g t =
      (1 - q) ^ (μ + ν) * t ^ (μ + ν) *
        ∑' k : ℕ, (TauCeti.qPochhammer (q ^ (μ + ν)) q k / TauCeti.qPochhammer q q k) *
          q ^ k * f (t * q ^ k) := by
  have hq : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have hqν1_norm : ‖q ^ (ν + 1)‖ < 1 :=
    norm_real_lt_one (Real.rpow_pos_of_pos hq0 _) (Real.rpow_lt_one hq0.le hq1 hν1)
  let u : ℕ → ℝ := fun m ↦
    TauCeti.qPochhammer (q ^ μ) q m / TauCeti.qPochhammer q q m * (q ^ (ν + 1)) ^ m
  let v : ℕ → ℝ := fun n ↦
    TauCeti.qPochhammer (q ^ ν) q n / TauCeti.qPochhammer q q n * q ^ n
  let F : ℕ × ℕ → ℝ := fun p ↦ u p.1 * v p.2 * f (t * q ^ (p.1 + p.2))
  have hs_u : Summable fun m : ℕ ↦ ‖u m‖ :=
    summable_norm_qBinomial_term (q ^ μ) hq hqν1_norm
  have hs_v : Summable fun n : ℕ ↦ ‖v n‖ := summable_norm_qBinomial_term (q ^ ν) hq hq
  have hs_prod : Summable fun p : ℕ × ℕ ↦ max M 0 * (‖u p.1‖ * ‖v p.2‖) :=
    (summable_mul_of_summable_norm hs_u.norm hs_v.norm).mul_left (max M 0)
  have hsF : Summable F := by
    refine hs_prod.of_norm_bounded fun p ↦ ?_
    have hmem : t * q ^ (p.1 + p.2) ∈ Set.Ioc 0 t :=
      ⟨mul_pos ht (pow_pos hq0 _), mul_le_of_le_one_right ht.le (pow_le_one₀ hq0.le hq1.le)⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      |u p.1| * |v p.2| * |f (t * q ^ (p.1 + p.2))|
          ≤ ‖u p.1‖ * ‖v p.2‖ * max M 0 :=
            mul_le_mul_of_nonneg_left ((hf _ hmem).trans (le_max_left _ _)) (by positivity)
      _ = max M 0 * (‖u p.1‖ * ‖v p.2‖) := by ring
  have htsum_row :
      (∑' m : ℕ, (TauCeti.qPochhammer (q ^ μ) q m / TauCeti.qPochhammer q q m) *
          q ^ m * g (t * q ^ m)) =
        (1 - q) ^ ν * t ^ ν * ∑' m : ℕ, ∑' n : ℕ, F (m, n) := by
    have hrow : ∀ m : ℕ,
        (TauCeti.qPochhammer (q ^ μ) q m / TauCeti.qPochhammer q q m) * q ^ m * g (t * q ^ m) =
          (1 - q) ^ ν * t ^ ν * ∑' n : ℕ, F (m, n) := fun m ↦ by
      have hmem : t * q ^ m ∈ Set.Ioc 0 t :=
        ⟨mul_pos ht (pow_pos hq0 m), mul_le_of_le_one_right ht.le (pow_le_one₀ hq0.le hq1.le)⟩
      have hqpow : (t * q ^ m) ^ ν = t ^ ν * (q ^ ν) ^ m := by
        rw [Real.mul_rpow ht.le (pow_nonneg hq0.le m), ← Real.rpow_natCast q m,
          ← Real.rpow_mul hq0.le, mul_comm (m : ℝ) ν, Real.rpow_mul hq0.le, Real.rpow_natCast]
      rw [hg _ hmem, hqpow,
        ← tsum_mul_left (a := (1 - q) ^ ν * (t ^ ν * (q ^ ν) ^ m)),
        ← tsum_mul_left
          (a := TauCeti.qPochhammer (q ^ μ) q m / TauCeti.qPochhammer q q m * q ^ m)]
      symm
      rw [← tsum_mul_left (a := (1 - q) ^ ν * t ^ ν)]
      refine tsum_congr fun n ↦ ?_
      have hpow : (q ^ ν) ^ m * q ^ m = (q ^ (ν + 1)) ^ m := by
        rw [← mul_pow, Real.rpow_add_one hq0.ne' ν]
      dsimp only [F, u, v]
      rw [mul_assoc t (q ^ m) (q ^ n), ← pow_add, ← hpow]; ring
    simp_rw [hrow, tsum_mul_left]
  have hAntidiag : (∑' m : ℕ, ∑' n : ℕ, F (m, n)) =
      ∑' k : ℕ, ∑ m ∈ range (k + 1), F (m, k - m) := by
    rw [(hsF.tsum_prod' fun m ↦ hsF.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2).symm,
      ← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
    change ∑' p, (F ∘ HasAntidiagonal.sigmaAntidiagonalEquivProd) p = _
    rw [(HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hsF).tsum_sigma'
      (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype]
    simp only [Function.comp_apply, Finset.univ_eq_attach]
    change ∑ b ∈ (antidiagonal k).attach, F b.val = _
    rw [Finset.sum_attach (antidiagonal k) F,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun m n ↦ F (m, n))]
  have hConv : ∀ k : ℕ,
      (∑ m ∈ range (k + 1), F (m, k - m)) =
        (TauCeti.qPochhammer (q ^ (μ + ν)) q k / TauCeti.qPochhammer q q k) *
          q ^ k * f (t * q ^ k) := fun k ↦ by
    have hterm : ∀ m ∈ range (k + 1),
        F (m, k - m) =
          ((TauCeti.qPochhammer (q ^ μ) q m / TauCeti.qPochhammer q q m) * (q ^ ν) ^ m *
            (TauCeti.qPochhammer (q ^ ν) q (k - m) / TauCeti.qPochhammer q q (k - m))) *
            (q ^ k * f (t * q ^ k)) := fun m hm ↦ by
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hpow : (q ^ (ν + 1)) ^ m * q ^ (k - m) = (q ^ ν) ^ m * q ^ k := by
        rw [Real.rpow_add_one hq0.ne' ν, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hmk]
      dsimp only [F, u, v]
      rw [Nat.add_sub_of_le hmk]
      linear_combination
        ((TauCeti.qPochhammer (q ^ μ) q m / TauCeti.qPochhammer q q m) *
          (TauCeti.qPochhammer (q ^ ν) q (k - m) / TauCeti.qPochhammer q q (k - m)) *
          f (t * q ^ k)) * hpow
    rw [sum_congr rfl hterm, ← sum_mul,
      qBinomial_convolution (by rwa [← Real.norm_eq_abs]) (q ^ μ) (q ^ ν) k,
      ← Real.rpow_add hq0, mul_assoc]
  rw [qFracInt_eq_tsum hq0 hq1 hμ g ht, htsum_row, hAntidiag]
  simp_rw [hConv]
  rw [← mul_assoc ((1 - q) ^ μ * t ^ μ),
    show (1 - q) ^ μ * t ^ μ * ((1 - q) ^ ν * t ^ ν) = (1 - q) ^ (μ + ν) * t ^ (μ + ν) by
      rw [mul_mul_mul_comm, ← Real.rpow_add (sub_pos.mpr hq1), ← Real.rpow_add ht]]

private lemma qFracInt_qFracInt_of_Ioc {q μ ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hμ : 0 < μ) (hν : 0 < ν) {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∃ M, ∀ s ∈ Set.Ioc 0 t, |f s| ≤ M) :
    qFracInt q μ (qFracInt q ν f) t = qFracInt q (μ + ν) f t := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [qFracInt_zero hμ.ne', qFracInt_zero (by linarith)]
  · obtain ⟨M, hM⟩ := hf
    rw [qFracInt_series_comp hq0 hq1 hμ (by linarith : 0 < ν + 1) htpos hM
      (fun s hs ↦ qFracInt_eq_tsum hq0 hq1 hν f hs.1)]
    exact (qFracInt_eq_tsum hq0 hq1 (add_pos hμ hν) f htpos).symm

/-- Semigroup law $I_q^\mu (I_q^\nu f)(t) = I_q^{\mu + \nu} f(t)$ for $0 < q < 1$, $\mu, \nu > 0$,
$t \ge 0$, and bounded $f$ on $[0, t]$. -/
theorem qFracInt_qFracInt {q μ ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hμ : 0 < μ) (hν : 0 < ν)
    {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ∃ M, ∀ s ∈ Set.Icc 0 t, |f s| ≤ M) :
    qFracInt q μ (qFracInt q ν f) t = qFracInt q (μ + ν) f t :=
  let ⟨M, hM⟩ := hf
  qFracInt_qFracInt_of_Ioc hq0 hq1 hμ hν ht ⟨M, fun s hs ↦ hM s ⟨hs.1.le, hs.2⟩⟩

/-- Left-sided Caputo $q$-fractional derivative of order $\alpha$:
${}^C D_q^\alpha f(t) = I_q^{\lceil \alpha \rceil - \alpha} (D_q^{\lceil \alpha \rceil} f)(t)$. -/
noncomputable def caputoQDeriv (q α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  qFracInt q ((Nat.ceil α : ℝ) - α) (Nat.iterate (qDeriv q) (Nat.ceil α) f) t

/-- Defining formula for `QCalculus.caputoQDeriv`. -/
theorem caputoQDeriv_def (q α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoQDeriv q α f t =
      qFracInt q ((Nat.ceil α : ℝ) - α) (Nat.iterate (qDeriv q) (Nat.ceil α) f) t :=
  rfl

/-- First-order simplification ${}^C D_q^\alpha f(t) = I_q^{1 - \alpha}(D_q f)(t)$ for
$0 < \alpha < 1$. -/
theorem caputoQDeriv_of_lt_one (q : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : ℝ → ℝ) (t : ℝ) :
    caputoQDeriv q α f t = qFracInt q (1 - α) (qDeriv q f) t := by
  have hceil : Nat.ceil α = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num : (1 : ℕ) ≠ 0)]; norm_num; exact ⟨hα0, hα1.le⟩
  rw [caputoQDeriv_def, hceil, Nat.cast_one, Function.iterate_one]

private lemma iterate_qDeriv_add {q : ℝ} (hq0 : q ≠ 0) (m : ℕ) (f g : ℝ → ℝ) {x : ℝ}
    (hx : x ≠ 0) :
    Nat.iterate (qDeriv q) m (fun s ↦ f s + g s) x =
      Nat.iterate (qDeriv q) m f x + Nat.iterate (qDeriv q) m g x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', qDeriv_of_ne_zero hx, qDeriv_of_ne_zero hx,
      qDeriv_of_ne_zero hx, ih hx, ih (mul_ne_zero hq0 hx)]
    ring

private lemma iterate_qDeriv_const_mul {q : ℝ} (hq0 : q ≠ 0) (m : ℕ) (c : ℝ)
    (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    Nat.iterate (qDeriv q) m (fun s ↦ c * f s) x =
      c * Nat.iterate (qDeriv q) m f x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      qDeriv_of_ne_zero hx, qDeriv_of_ne_zero hx, ih hx, ih (mul_ne_zero hq0 hx)]
    ring

private lemma iterate_qDeriv_const (q : ℝ) {m : ℕ} (hm : 0 < m) (c : ℝ) :
    Nat.iterate (qDeriv q) m (fun _ ↦ c) = fun _ ↦ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction k with
  | zero => ext x; simp only [Function.iterate_one, qDeriv_const]
  | succ k ih => rw [Function.iterate_succ_apply', ih (Nat.succ_pos k)]; ext x; simp

/-- Additivity of `QCalculus.caputoQDeriv` for $0 < q < 1$, $0 < t$, and $q$-orbit-bounded
iterated $q$-derivatives. -/
theorem caputoQDeriv_add {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℝ) {f g : ℝ → ℝ}
    {t : ℝ} (ht : 0 < t)
    (hf : ∃ M, ∀ n : ℕ, |Nat.iterate (qDeriv q) (Nat.ceil α) f (t * q ^ n)| ≤ M)
    (hg : ∃ M, ∀ n : ℕ, |Nat.iterate (qDeriv q) (Nat.ceil α) g (t * q ^ n)| ≤ M) :
    caputoQDeriv q α (fun s ↦ f s + g s) t =
      caputoQDeriv q α f t + caputoQDeriv q α g t := by
  rw [caputoQDeriv_def, caputoQDeriv_def, caputoQDeriv_def]
  have hν : 0 ≤ (Nat.ceil α : ℝ) - α := sub_nonneg.mpr (Nat.le_ceil α)
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0, qFracInt_zero_order, qFracInt_zero_order, qFracInt_zero_order]
    exact iterate_qDeriv_add hq0.ne' (Nat.ceil α) f g ht.ne'
  · rw [qFracInt_congr_Ioc hq0 hq1 hpos.ne' ht (fun s hs ↦
      iterate_qDeriv_add hq0.ne' (Nat.ceil α) f g hs.1.ne')]
    exact qFracInt_add hq0 hq1 hν hf hg

/-- Left scalar homogeneity of `QCalculus.caputoQDeriv` for $q \ne 0$ and $0 < t$. -/
theorem caputoQDeriv_const_mul {q : ℝ} (hq0 : q ≠ 0) (α c : ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t) :
    caputoQDeriv q α (fun s ↦ c * f s) t = c * caputoQDeriv q α f t := by
  rw [caputoQDeriv_def, caputoQDeriv_def, ← qFracInt_const_mul]
  by_cases hν : (Nat.ceil α : ℝ) - α = 0
  · rw [hν, qFracInt_zero_order, qFracInt_zero_order]
    exact iterate_qDeriv_const_mul hq0 (Nat.ceil α) c f ht.ne'
  · rw [qFracInt_of_pos hν _ ht, qFracInt_of_pos hν _ ht, jacksonIntegral_def,
      jacksonIntegral_def]
    congr 2
    exact tsum_congr fun n ↦ by
      rw [iterate_qDeriv_const_mul hq0 (Nat.ceil α) c f (mul_ne_zero ht.ne' (pow_ne_zero n hq0))]

/-- Vanishing of `QCalculus.caputoQDeriv` on constant functions for $\alpha > 0$. -/
theorem caputoQDeriv_const (q : ℝ) {α : ℝ} (hα : 0 < α) (c t : ℝ) :
    caputoQDeriv q α (fun _ ↦ c) t = 0 := by
  rw [caputoQDeriv_def, iterate_qDeriv_const q (Nat.ceil_pos.mpr hα) c]
  simpa only [zero_mul] using qFracInt_const_mul q ((Nat.ceil α : ℝ) - α) 0 (fun _ ↦ 0) t

/-- Jackson $q$-derivative of the $q$-fractional integral: for $0 < q < 1$, $\alpha > 0$, $t > 0$,
and bounded $f$ on $[0, t]$,
$D_q(I_q^\alpha f)(t) = (1 - q)^{\alpha - 1} t^{\alpha - 1}
\sum_{n=0}^\infty \frac{(q^{\alpha - 1}; q)_n}{(q; q)_n} q^n f(t q^n)$. -/
theorem qDeriv_qFracInt {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < α)
    {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hf : ∃ M, ∀ s ∈ Set.Icc 0 t, |f s| ≤ M) :
    qDeriv q (qFracInt q α f) t =
      (1 - q) ^ (α - 1) * t ^ (α - 1) *
        ∑' n : ℕ, (TauCeti.qPochhammer (q ^ (α - 1)) q n / TauCeti.qPochhammer q q n) *
          q ^ n * f (t * q ^ n) := by
  obtain ⟨M, hM⟩ := hf
  have hq : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hf_orbit1 : ∀ n : ℕ, |f (t * q ^ n)| ≤ M := fun n ↦
    hM _ ⟨mul_nonneg ht.le (pow_nonneg hq0.le n),
      mul_le_of_le_one_right ht.le (pow_le_one₀ hq0.le hq1.le)⟩
  have hs1 := summable_qFracInt_series hq0 hq1 α hf_orbit1
  have hs2 := summable_qFracInt_series hq0 hq1 α (f := fun s ↦ f (q * s)) (t := t) (M := M)
    (fun n ↦ by
      rw [show q * (t * q ^ n) = t * q ^ (n + 1) by rw [pow_succ']; ring]; exact hf_orbit1 _)
  have hs3 := summable_qFracInt_series hq0 hq1 (α - 1) hf_orbit1
  rw [qDeriv_of_ne_zero ht.ne', qFracInt_eq_tsum hq0 hq1 hα f ht,
    qFracInt_eq_tsum hq0 hq1 hα f (mul_pos hq0 ht)]
  let S₁ : ℝ := ∑' n : ℕ,
    (TauCeti.qPochhammer (q ^ α) q n / TauCeti.qPochhammer q q n) * q ^ n * f (t * q ^ n)
  let S₂ : ℝ := ∑' n : ℕ,
    (TauCeti.qPochhammer (q ^ α) q n / TauCeti.qPochhammer q q n) * q ^ n * f (t * q ^ (n + 1))
  have hS2_eq :
      (∑' n : ℕ, (TauCeti.qPochhammer (q ^ α) q n / TauCeti.qPochhammer q q n) *
          q ^ n * f (q * t * q ^ n)) = S₂ :=
    tsum_congr fun n ↦ by rw [show q * t * q ^ n = t * q ^ (n + 1) by rw [pow_succ']; ring]
  have hs2' : Summable fun n : ℕ ↦
      q ^ α * ((TauCeti.qPochhammer (q ^ α) q n / TauCeti.qPochhammer q q n) *
        q ^ n * f (t * q ^ (n + 1))) :=
    (hs2.congr fun n ↦ by
      rw [show q * (t * q ^ n) = t * q ^ (n + 1) by rw [pow_succ']; ring]).mul_left (q ^ α)
  have hdiff_sum : S₁ - q ^ α * S₂ =
      ∑' n : ℕ, (TauCeti.qPochhammer (q ^ (α - 1)) q n / TauCeti.qPochhammer q q n) *
        q ^ n * f (t * q ^ n) := by
    dsimp only [S₁, S₂]
    rw [hs1.tsum_eq_zero_add, hs3.tsum_eq_zero_add, ← tsum_mul_left, add_sub_assoc]
    simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one, one_mul]
    congr 1
    rw [← ((summable_nat_add_iff 1).mpr hs1).tsum_sub hs2']
    refine tsum_congr fun n ↦ ?_
    have h1qn : 1 - q ^ (n + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))).ne'
    have hqqn : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq n
    have hleft : TauCeti.qPochhammer (q ^ (α - 1)) q (n + 1) =
        (1 - q ^ (α - 1)) * TauCeti.qPochhammer (q ^ α) q n := by
      rw [TauCeti.qPochhammer_succ', Real.rpow_sub_one hq0.ne', div_mul_cancel₀ _ hq0.ne']
    have hq_succ : TauCeti.qPochhammer q q (n + 1) =
        TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have hq_alg :
        q ^ (n + 1) * (1 - q ^ α * q ^ n) - q ^ α * q ^ n * (1 - q ^ (n + 1)) =
          (1 - q ^ (α - 1)) * q ^ (n + 1) := by
      rw [pow_succ' q n, Real.rpow_sub_one hq0.ne']; field_simp [hq0.ne']; ring
    rw [hleft, TauCeti.qPochhammer_succ, hq_succ]
    calc
      (TauCeti.qPochhammer (q ^ α) q n * (1 - q ^ α * q ^ n) /
            (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)))) *
          q ^ (n + 1) * f (t * q ^ (n + 1)) -
          q ^ α * ((TauCeti.qPochhammer (q ^ α) q n / TauCeti.qPochhammer q q n) *
            q ^ n * f (t * q ^ (n + 1)))
          = (TauCeti.qPochhammer (q ^ α) q n / (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)))) *
              (q ^ (n + 1) * (1 - q ^ α * q ^ n) - q ^ α * q ^ n * (1 - q ^ (n + 1))) *
              f (t * q ^ (n + 1)) := by field_simp [hqqn, h1qn]
      _ = _ := by rw [hq_alg]; field_simp [hqqn, h1qn]
  change ((1 - q) ^ α * t ^ α * S₁ - (1 - q) ^ α * (q * t) ^ α * _) / ((1 - q) * t) = _
  rw [Real.mul_rpow hq0.le ht.le, hS2_eq]
  calc
    ((1 - q) ^ α * t ^ α * S₁ - (1 - q) ^ α * (q ^ α * t ^ α) * S₂) / ((1 - q) * t)
        = ((1 - q) ^ α / (1 - q)) * (t ^ α / t) * (S₁ - q ^ α * S₂) := by
            field_simp [h1q.ne', ht.ne']
    _ = _ := by
          rw [Real.rpow_sub h1q, Real.rpow_one, Real.rpow_sub ht, Real.rpow_one, hdiff_sum]

/-- Left-inverse property ${}^C D_q^\alpha (I_q^\alpha f)(t) = f(t)$ for $0 < q < 1$,
$0 < \alpha < 1$, $t > 0$, and bounded $f$ on $[0, t]$. -/
theorem caputoQDeriv_qFracInt {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∃ M, ∀ s ∈ Set.Icc 0 t, |f s| ≤ M) :
    caputoQDeriv q α (qFracInt q α f) t = f t := by
  obtain ⟨M, hM⟩ := hf
  have hsub := qFracInt_series_comp hq0 hq1 (sub_pos.mpr hα1) (by linarith : 0 < (α - 1) + 1) ht
    (fun s hs ↦ hM s ⟨hs.1.le, hs.2⟩)
    (fun s hs ↦ qDeriv_qFracInt hq0 hq1 hα0 hs.1
      ⟨M, fun u hu ↦ hM u ⟨hu.1, hu.2.trans hs.2⟩⟩)
  rw [caputoQDeriv_of_lt_one q hα0 hα1, hsub]
  simp only [sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp

/-- Intermediate Caputo--Riemann--Liouville composition law
${}^C D_q^\beta (I_q^\alpha f)(t) = I_q^{\alpha - \beta} f(t)$ for $0 < q < 1$,
$0 < \beta < \alpha < 1$, $t > 0$, and bounded $f$ on $[0, t]$. -/
theorem caputoQDeriv_qFracInt_of_lt {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1) {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∃ M, ∀ s ∈ Set.Icc 0 t, |f s| ≤ M) :
    caputoQDeriv q β (qFracInt q α f) t = qFracInt q (α - β) f t := by
  obtain ⟨M, hM⟩ := hf
  have hα0 : 0 < α := hβ0.trans hβα
  have hsub := qFracInt_series_comp hq0 hq1 (sub_pos.mpr (hβα.trans hα1))
    (by linarith : 0 < (α - 1) + 1) ht
    (fun s hs ↦ hM s ⟨hs.1.le, hs.2⟩)
    (fun s hs ↦ qDeriv_qFracInt hq0 hq1 hα0 hs.1
      ⟨M, fun u hu ↦ hM u ⟨hu.1, hu.2.trans hs.2⟩⟩)
  rw [caputoQDeriv_of_lt_one q hβ0 (hβα.trans hα1), hsub,
    show (1 - β) + (α - 1) = α - β by ring]
  exact (qFracInt_eq_tsum hq0 hq1 (sub_pos.mpr hβα) f ht).symm

/-- Caputo Fundamental Theorem of $q$-Calculus:
$I_q^\alpha ({}^C D_q^\alpha f)(t) = f(t) - f(0)$ for $0 < q < 1$, $0 < \alpha < 1$, $t \ge 0$,
`ContinuousAt f 0`, and bounded $D_q f$ on $(0, t]$. -/
theorem qFracInt_caputoQDeriv {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf0 : ContinuousAt f 0) (hf : ∃ M, ∀ s ∈ Set.Ioc 0 t, |qDeriv q f s| ≤ M) :
    qFracInt q α (caputoQDeriv q α f) t = f t - f 0 := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [qFracInt_zero hα0.ne', sub_self]
  · obtain ⟨M, hM⟩ := hf
    have heq : caputoQDeriv q α f = qFracInt q (1 - α) (qDeriv q f) :=
      funext fun s ↦ caputoQDeriv_of_lt_one q hα0 hα1 f s
    have hcomp : qFracInt q α (caputoQDeriv q α f) t = qFracInt q 1 (qDeriv q f) t := by
      rw [heq, qFracInt_qFracInt_of_Ioc hq0 hq1 hα0 (sub_pos.mpr hα1) htpos.le ⟨M, hM⟩,
        add_sub_cancel]
    have hj : qFracInt q 1 (qDeriv q f) t = jacksonIntegral q (qDeriv q f) t := by
      rw [qFracInt_eq_tsum hq0 hq1 one_pos (qDeriv q f) htpos, Real.rpow_one, Real.rpow_one,
        jacksonIntegral_def]
      congr 1
      exact tsum_congr fun n ↦ by
        rw [Real.rpow_one, div_self
          (qPochhammer_self_ne_zero_of_norm_lt_one (norm_real_lt_one hq0 hq1) n), one_mul]
    have hs : Summable fun n : ℕ ↦ q ^ n * qDeriv q f (t * q ^ n) := by
      have hgeom := (summable_geometric_of_lt_one hq0.le hq1).mul_left (max M 0)
      refine (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
      have hmem : t * q ^ n ∈ Set.Ioc 0 t :=
        ⟨mul_pos htpos (pow_pos hq0 n),
          mul_le_of_le_one_right htpos.le (pow_le_one₀ hq0.le hq1.le)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hq0 n), mul_comm (q ^ n)]
      exact mul_le_mul_of_nonneg_right ((hM _ hmem).trans (le_max_left _ _)) (pow_nonneg hq0.le n)
    rw [hcomp, hj]
    exact jacksonIntegral_qDeriv_of_continuousAt_zero (norm_real_lt_one hq0 hq1) hf0 hs

/-- Fractional integration of Caputo $q$-derivatives:
$I_q^{\alpha - \beta}({}^C D_q^\alpha f)(t) = {}^C D_q^\beta f(t)$ for $0 < q < 1$,
$0 < \beta < \alpha < 1$, $t \ge 0$, and bounded $D_q f$ on $(0, t]$. -/
theorem qFracInt_caputoQDeriv_eq_caputoQDeriv {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1) {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∃ M, ∀ s ∈ Set.Ioc 0 t, |qDeriv q f s| ≤ M) :
    qFracInt q (α - β) (caputoQDeriv q α f) t = caputoQDeriv q β f t := by
  have heq : caputoQDeriv q α f = qFracInt q (1 - α) (qDeriv q f) :=
    funext fun s ↦ caputoQDeriv_of_lt_one q (hβ0.trans hβα) hα1 f s
  rw [heq, qFracInt_qFracInt_of_Ioc hq0 hq1 (sub_pos.mpr hβα) (sub_pos.mpr hα1) ht hf,
    show (α - β) + (1 - α) = 1 - β by ring,
    ← caputoQDeriv_of_lt_one q hβ0 (hβα.trans hα1) f t]

end CompositionAndCaputo

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete evaluation witness $\Gamma_{1/2}(1) = 1$ for `QCalculus.qGammaReal`. -/
theorem qGammaReal_one_half_one : qGammaReal (1 / 2) 1 = 1 :=
  qGammaReal_one (by norm_num) (by norm_num)

/-- Concrete evaluation witness $I_{1/2}^1 (s \mapsto 1)(1) = 1$. -/
theorem qFracInt_one_half_one_const_one : qFracInt (1 / 2) 1 (fun _ ↦ 1) 1 = 1 := by
  rw [qFracInt_const (by norm_num) (by norm_num) one_pos 1 zero_le_one,
    Real.one_rpow, one_mul, show (1 + 1 : ℝ) = ((1 + 1 : ℕ) : ℝ) by norm_num,
    qGammaReal_natCast_add_one (by norm_num) (by norm_num) 1]
  norm_num [qGammaNat_succ]

/-- Concrete separation witness $I_{1/2}^1 (s \mapsto s)(1) \ne 1$ (in fact it equals $2 / 3$). -/
theorem qFracInt_one_half_one_id_ne_one : qFracInt (1 / 2) 1 (fun s ↦ s) 1 ≠ 1 := by
  have h := qFracInt_pow (q := (1 / 2 : ℝ)) (ν := 1) (by norm_num) (by norm_num) one_pos 1
    zero_le_one
  simp only [pow_one, Real.one_rpow, mul_one] at h
  have hg2 : qGammaReal (1 / 2) ((1 : ℕ) + 1) = 1 := by
    rw [show ((1 : ℕ) : ℝ) + 1 = ((1 + 1 : ℕ) : ℝ) by norm_num,
      qGammaReal_natCast_add_one (by norm_num) (by norm_num) 1]
    norm_num [qGammaNat_succ]
  have hg3 : qGammaReal (1 / 2) ((1 : ℕ) + 1 + 1) = 3 / 2 := by
    rw [show ((1 : ℕ) : ℝ) + 1 + 1 = ((2 + 1 : ℕ) : ℝ) by norm_num,
      qGammaReal_natCast_add_one (by norm_num) (by norm_num) 2]
    norm_num [qGammaNat_succ, QAnalogue.qFactorial_succ, QAnalogue.qInt_succ']
  rw [h, hg2, hg3]
  norm_num

/-- Concrete vanishing witness ${}^C D_{1/2}^{1/2}(s \mapsto 1)(1) = 0$. -/
theorem caputoQDeriv_one_half_half_const_one : caputoQDeriv (1 / 2) (1 / 2) (fun _ ↦ 1) 1 = 0 :=
  caputoQDeriv_const (1 / 2) (by norm_num) 1 1

/-- Concrete non-vacuity inversion witness
${}^C D_{1/2}^{1/2} (I_{1/2}^{1/2} (s \mapsto 1))(1) = 1$. -/
theorem caputoQDeriv_qFracInt_one_half_witness :
    caputoQDeriv (1 / 2) (1 / 2) (qFracInt (1 / 2) (1 / 2) (fun _ ↦ 1)) 1 = 1 :=
  caputoQDeriv_qFracInt (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    ⟨1, fun _ _ ↦ by norm_num⟩

end Witnesses

end QCalculus
