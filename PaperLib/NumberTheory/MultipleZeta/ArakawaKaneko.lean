module

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

/-!
# Polylogarithms and the Arakawa--Kaneko Zeta Function

This module formalizes the real power-series polylogarithm, its exact agreement on the open unit
interval with the principal complex integer-weight polylogarithm `TauCeti.Polylog.polylog`, its
iterated integral recurrence under $z = 1 - e^{-t}$, the Arakawa--Kaneko zeta function and its
two-variable Hurwitz extension, and the positive-integer evaluation expressing $\zeta_k(m)$ as a
multiple zeta star value, following:
* the real polylogarithm $\mathrm{Li}_k(z) = \sum_{n=1}^\infty \frac{z^n}{n^k}$, its closed forms
  at orders $0$ and $1$, its complex bridge $(\mathrm{Li}_k(z) : \mathbb{C}) =
  \mathrm{Li}_k^{\mathbb{C}}(z)$ to `TauCeti.Polylog.polylog` for $|z| < 1$, and the integrable
  iterated integral recurrence $\int_0^t \frac{\mathrm{Li}_k(1 - e^{-u})}{e^u - 1}\,du =
  \mathrm{Li}_{k+1}(1 - e^{-t})$ for $t \ge 0$;
* the Arakawa--Kaneko zeta function $\zeta_k(s)$ and its Hurwitz extension $\zeta_k(s, w)$;
* termwise Mellin integrals $I(n, r) = \int_0^\infty \frac{t^r}{r!}(1 - e^{-t})^n e^{-t}\,dt$,
  their integration-by-parts recurrence, and their identification $I(n, r) = S(n, r)$ with
  `MultipleZeta.boundedAntitoneSum`;
* Bochner integrability of the Mellin integrand on $(0, \infty)$ and the positive-integer
  evaluation $\zeta_k(m) = \zeta^\ast(k + 1, \{1\}^{m-1})$ for $k, m \ge 1$, together with
  $\zeta_k(1) = \zeta(k + 1)$ and $\zeta_k(2) \ne \zeta(k + 1, 1)$.

## Main declarations

- `MultipleZeta.polylog`: the real power-series polylogarithm
  $\mathrm{Li}_k(z) = \sum_{n=1}^\infty \frac{z^n}{n^k}$
- `MultipleZeta.ofReal_polylog_eq_tauCeti_polylog`, `MultipleZeta.polylog_eq_re_tauCeti_polylog`:
  agreement of `MultipleZeta.polylog` with `TauCeti.Polylog.polylog` for $|z| < 1$
- `MultipleZeta.integrableOn_Ioc_polylog_div_exp_sub_one`,
  `MultipleZeta.setIntegral_Ioc_polylog_div_exp_sub_one`,
  `MultipleZeta.intervalIntegral_polylog_div_exp_sub_one`: Bochner integrability and iterated
  integral recurrence $\int_0^t \frac{\mathrm{Li}_k(1 - e^{-u})}{e^u - 1}\,du =
  \mathrm{Li}_{k+1}(1 - e^{-t})$
- `MultipleZeta.arakawaKanekoZeta`, `MultipleZeta.arakawaKanekoHurwitzZeta`: the Arakawa--Kaneko
  zeta function $\zeta_k(s)$ and its two-variable Hurwitz extension $\zeta_k(s, w)$
- `MultipleZeta.arakawaKanekoIntegrand`, `MultipleZeta.arakawaKanekoIntegral`,
  `MultipleZeta.arakawaKanekoIntegral_eq_boundedAntitoneSum`: termwise Mellin integrals $I(n, r)$
  and their equality with `MultipleZeta.boundedAntitoneSum`
- `MultipleZeta.integrableOn_arakawaKanekoZeta_nat`, `MultipleZeta.arakawaKanekoZeta_nat`,
  `MultipleZeta.arakawaKanekoZeta_one`, `MultipleZeta.arakawaKanekoZeta_two_ne_multipleZeta_pair`:
  Mellin integrability and positive-integer evaluation $\zeta_k(m) = \zeta^\ast(k + 1, \{1\}^{m-1})$

## References

* Taekyun Kim, Dae San Kim, *A note on new type degenerate Bernoulli numbers*, arXiv:2002.04520
  (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace MultipleZeta

/-! ### Real Polylogarithms, Complex Bridge, and Iterated Integral Recurrence -/

section Polylog

open MeasureTheory Set
open scoped ENNReal NNReal Nat

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ}
    (hF_int : ∀ n, Integrable (F n) μ)
    (hF_sum : Summable fun n ↦ ∫ a, ‖F n a‖ ∂μ) :
    Integrable (fun a ↦ ∑' n, F n a) μ := by
  have hmeas : AEStronglyMeasurable (fun a ↦ ∑' n, F n a) μ :=
    aestronglyMeasurable_iff_aemeasurable.mpr <|
      AEMeasurable.tsum fun n ↦ (hF_int n).1.aemeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : (∫⁻ a, ‖∑' n, F n a‖ₑ ∂μ) ≤ ∑' n, ∫⁻ a, ‖F n a‖ₑ ∂μ := by
    calc
      (∫⁻ a, ‖∑' n, F n a‖ₑ ∂μ) ≤ ∫⁻ a, ∑' n, ‖F n a‖ₑ ∂μ :=
        lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' n, ∫⁻ a, ‖F n a‖ₑ ∂μ :=
        lintegral_tsum fun n ↦ (hF_int n).1.eNorm
  refine lt_of_le_of_lt hle ?_
  have heq : ∀ n : ℕ, ∫⁻ a, ‖F n a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F n a‖ ∂μ) :=
    fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
  simp_rw [heq,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
  exact ENNReal.ofReal_lt_top

/-- The real polylogarithm function $\mathrm{Li}_k(z) = \sum_{n=1}^\infty \frac{z^n}{n^k}$,
re-indexed over $n \in \mathbb{N}$ via $n \mapsto n + 1$. -/
noncomputable def polylog (k : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ k)

/-- Explicit series definition of `MultipleZeta.polylog` at $(k, z)$. -/
theorem polylog_def (k : ℕ) (z : ℝ) :
    polylog k z = ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ k) :=
  rfl

/-- At $z = 0$, the polylogarithm $\mathrm{Li}_k(0)$ vanishes for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem polylog_zero_right (k : ℕ) : polylog k 0 = 0 := by
  rw [polylog_def]
  simp only [pow_succ, mul_zero, zero_div, tsum_zero]

/-- For $z \in \mathbb{R}$ with $|z| < 1$, the series $\sum_{n=0}^\infty \frac{z^{n+1}}{(n+1)^k}$
defining $\mathrm{Li}_k(z)$ is summable. -/
theorem summable_polylog {z : ℝ} (k : ℕ) (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ k)) := by
  have hgeom : Summable (fun n : ℕ ↦ |z| ^ (n + 1)) :=
    (summable_geometric_of_lt_one (abs_nonneg z) hz).comp_injective (add_left_injective 1)
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) ^ k := by positivity
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ k := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hn_pos]
  exact div_le_self (pow_nonneg (abs_nonneg z) _) hn1

/-- For $z \in \mathbb{R}$ with $|z| < 1$, the series $\sum_{n=0}^\infty \frac{z^{n+1}}{(n+1)^k}$
has sum $\mathrm{Li}_k(z)$ (`MultipleZeta.polylog`). -/
theorem hasSum_polylog {z : ℝ} (k : ℕ) (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ k)) (polylog k z) :=
  (summable_polylog k hz).hasSum

/-- For $z \ge 0$ and any $k \in \mathbb{N}$, the polylogarithm $\mathrm{Li}_k(z)$ is
nonnegative. -/
theorem polylog_nonneg {z : ℝ} (k : ℕ) (hz₀ : 0 ≤ z) : 0 ≤ polylog k z := by
  rw [polylog_def]
  exact tsum_nonneg fun _ ↦ by positivity

/-- For $z \in \mathbb{R}$ with $|z| < 1$, $\mathrm{Li}_0(z) = \frac{z}{1 - z}$. -/
theorem polylog_zero_left {z : ℝ} (hz : |z| < 1) : polylog 0 z = z / (1 - z) := by
  rw [polylog_def]
  simp_rw [pow_zero, div_one, pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs] using hz),
    div_eq_mul_inv]

/-- For $z \in \mathbb{R}$ with $|z| < 1$, $\mathrm{Li}_1(z) = -\log(1 - z)$. -/
theorem polylog_one_eq_neg_log {z : ℝ} (hz : |z| < 1) : polylog 1 z = -Real.log (1 - z) := by
  rw [polylog_def]
  simp_rw [pow_one]
  exact (Real.hasSum_pow_div_log_of_abs_lt_one hz).tsum_eq

private lemma integrableOn_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-(b * u))) (Ioi 0) := by
  have hgamma : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ k) (Ioi 0) := by
    have hg := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using hg
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(b * u)) * (b * u) ^ k) (Ioi 0) := by
    have hc := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb).mpr
    rw [mul_zero] at hc
    exact hc hgamma
  refine IntegrableOn.congr_fun (hcomp.const_mul ((b ^ k)⁻¹)) (fun u _ ↦ ?_) measurableSet_Ioi
  have hb_ne : b ^ k ≠ 0 := pow_ne_zero k hb.ne'
  rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹) (Real.exp (-(b * u))),
    mul_assoc, inv_mul_cancel_left₀ hb_ne, mul_comm]

private lemma integral_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(b * u))) = (k ! : ℝ) / b ^ (k + 1) := by
  have hb_ne : b ^ k ≠ 0 := pow_ne_zero k hb.ne'
  have hcongr : EqOn (fun u : ℝ ↦ u ^ k * Real.exp (-(b * u)))
      (fun u : ℝ ↦ (b ^ k)⁻¹ * (Real.exp (-(b * u)) * (b * u) ^ k)) (Ioi 0) := by
    intro u _
    dsimp only
    rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹) (Real.exp (-(b * u))),
      mul_assoc, inv_mul_cancel_left₀ hb_ne, mul_comm]
  have hgamma : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k) = (k ! : ℝ) := by
    have hg := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
    rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at hg
    simp_rw [Real.rpow_natCast] at hg
    exact hg.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb,
    mul_zero, smul_eq_mul, hgamma, pow_succ, div_eq_mul_inv, mul_inv]
  ring

private lemma image_exp_neg_Ioi : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
  ext t
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.exp_pos (-u), Real.exp_lt_one_iff.mpr (by linarith)⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1), ?_⟩
    rw [neg_neg, Real.exp_log ht0]

private lemma integral_Ioo_neg_log_pow_mul_neg_log_div {z : ℝ} (k : ℕ) (hz : |z| < 1) :
    (k ! : ℝ)⁻¹ * (∫ t : ℝ in Ioo 0 1, (-Real.log t) ^ k * (-Real.log (1 - t * z)) / t) =
      polylog (k + 2) z := by
  have himg := image_exp_neg_Ioi
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) (Ioi 0) u :=
    fun u _ ↦ (((hasDerivAt_neg u).exp).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) :=
    fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv hinj]
  let G : ℕ → ℝ → ℝ := fun n u ↦
    (z ^ (n + 1) / (n + 1 : ℝ)) * (u ^ k * Real.exp (-((n + 1 : ℝ) * u)))
  have hcongr : EqOn
      (fun u : ℝ ↦ |-Real.exp (-u)| •
        ((-Real.log (Real.exp (-u))) ^ k * (-Real.log (1 - Real.exp (-u) * z)) / Real.exp (-u)))
      (fun u : ℝ ↦ ∑' n : ℕ, G n u) (Ioi 0) := by
    intro u hu
    have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hu])
    have habs : |Real.exp (-u) * z| < 1 := by
      rw [abs_mul, abs_of_pos hexp_pos]
      calc
        Real.exp (-u) * |z| ≤ 1 * |z| :=
          mul_le_mul_of_nonneg_right hexp_lt.le (abs_nonneg z)
        _ < 1 := by linarith
    dsimp only [smul_eq_mul, G]
    rw [abs_neg, abs_of_pos hexp_pos, Real.log_exp, neg_neg,
      mul_div_cancel₀ _ hexp_pos.ne',
      ← (Real.hasSum_pow_div_log_of_abs_lt_one habs).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hexp_pow : Real.exp (-u) ^ (n + 1) = Real.exp (-((n + 1 : ℝ) * u)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, hexp_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hG_int : ∀ n : ℕ, IntegrableOn (G n) (Ioi 0) := fun n ↦
    (integrableOn_Ioi_pow_mul_exp_neg_mul k (by positivity : (0 : ℝ) < n + 1)).const_mul _
  have hG_norm : ∀ n : ℕ, (∫ u in Ioi (0 : ℝ), ‖G n u‖) =
      (k ! : ℝ) * (|z| ^ (n + 1) / ((n + 1 : ℝ) ^ (k + 2))) := by
    intro n
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hnorm_eq : EqOn (fun u ↦ ‖G n u‖)
        (fun u ↦ (|z| ^ (n + 1) / (n + 1 : ℝ)) * (u ^ k * Real.exp (-((n + 1 : ℝ) * u))))
        (Ioi 0) := by
      intro u hu
      have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hn_pos,
        abs_of_nonneg (mul_nonneg (pow_nonneg hu0 k) (Real.exp_pos _).le)]
    rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq, MeasureTheory.integral_const_mul,
      integral_Ioi_pow_mul_exp_neg_mul k hn_pos]
    have hpow : (n + 1 : ℝ) ^ (k + 2) = (n + 1 : ℝ) * (n + 1 : ℝ) ^ (k + 1) := pow_succ' _ _
    rw [hpow, div_mul_div_comm, mul_comm (|z| ^ (n + 1)) (k ! : ℝ), mul_div_assoc]
  have hG_sum : Summable fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖G n u‖ := by
    simp_rw [hG_norm]
    exact (summable_polylog (k + 2) (by rwa [abs_abs])).mul_left (k ! : ℝ)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum, ← tsum_mul_left,
    polylog_def]
  refine tsum_congr fun n ↦ ?_
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  dsimp only [G]
  rw [MeasureTheory.integral_const_mul, integral_Ioi_pow_mul_exp_neg_mul k hn_pos]
  have hpow : (n + 1 : ℝ) ^ (k + 2) = (n + 1 : ℝ) * (n + 1 : ℝ) ^ (k + 1) := pow_succ' _ _
  rw [hpow]
  field_simp [hfac_ne, hn_pos.ne']

/-- For $z \in \mathbb{R}$ with $|z| < 1$ and every $k \in \mathbb{N}$, the real power-series
polylogarithm `MultipleZeta.polylog` agrees upon coercion to $\mathbb{C}$ with the principal
complex integer-weight polylogarithm `TauCeti.Polylog.polylog`. -/
theorem ofReal_polylog_eq_tauCeti_polylog {z : ℝ} (k : ℕ) (hz : |z| < 1) :
    (polylog k z : ℂ) = TauCeti.Polylog.polylog k (z : ℂ) := by
  rcases k with _ | _ | k
  · rw [polylog_zero_left hz, Nat.cast_zero, TauCeti.Polylog.polylog_zero_weight]
    push_cast
    rfl
  · have h1z : 0 ≤ 1 - z := by linarith [(abs_lt.mp hz).2]
    rw [polylog_one_eq_neg_log hz, Nat.cast_one, TauCeti.Polylog.polylog_one,
      Complex.ofReal_neg, Complex.ofReal_log h1z]
    push_cast
    rfl
  · rw [TauCeti.Polylog.polylog_nat_add_two, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn
        (fun t : ℝ ↦
          ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * (z : ℂ))) / (t : ℂ))
        (fun t : ℝ ↦ Complex.ofReal ((-Real.log t) ^ k * (-Real.log (1 - t * z)) / t))
        (Ioo 0 1) := by
      intro t ht
      dsimp only
      have htz : |t * z| < 1 := by
        rw [abs_mul, abs_of_pos ht.1]
        calc
          t * |z| ≤ 1 * |z| := mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg z)
          _ < 1 := by linarith
      have h1tz : 0 ≤ 1 - t * z := by linarith [(abs_lt.mp htz).2]
      have hsub : (1 - (t : ℂ) * (z : ℂ)) = ((1 - t * z : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hsub, ← Complex.ofReal_log h1tz]
      push_cast
      rfl
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_complex_ofReal,
      ← integral_Ioo_neg_log_pow_mul_neg_log_div k hz]
    push_cast
    rfl

/-- For $z \in \mathbb{R}$ with $|z| < 1$ and every $k \in \mathbb{N}$, `MultipleZeta.polylog`
equals the real part of `TauCeti.Polylog.polylog` at $(z : \mathbb{C})$. -/
theorem polylog_eq_re_tauCeti_polylog {z : ℝ} (k : ℕ) (hz : |z| < 1) :
    polylog k z = (TauCeti.Polylog.polylog k (z : ℂ)).re := by
  rw [← ofReal_polylog_eq_tauCeti_polylog k hz, Complex.ofReal_re]

/-- For $t \ge 0$, the quantity $1 - e^{-t}$ satisfies $|1 - e^{-t}| < 1$. -/
theorem abs_one_sub_exp_neg_lt_one {t : ℝ} (ht : 0 ≤ t) : |1 - Real.exp (-t)| < 1 := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]
  linarith

/-- For $t \ge 0$, $\mathrm{Li}_1(1 - e^{-t}) = t$. -/
theorem polylog_one_one_sub_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    polylog 1 (1 - Real.exp (-t)) = t := by
  rw [polylog_one_eq_neg_log (abs_one_sub_exp_neg_lt_one ht), sub_sub_cancel, Real.log_exp, neg_neg]

/-- For $t > 0$ and $k \in \mathbb{N}$, dividing $\mathrm{Li}_k(1 - e^{-t})$ by $e^t - 1$
expands as the series $\sum_{n=0}^\infty \frac{(1 - e^{-t})^n e^{-t}}{(n + 1)^k}$. -/
theorem polylog_one_sub_exp_neg_div_exp_sub_one_eq_tsum {t : ℝ} (k : ℕ) (ht : 0 < t) :
    polylog k (1 - Real.exp (-t)) / (Real.exp t - 1) =
      ∑' n : ℕ, (1 - Real.exp (-t)) ^ n * Real.exp (-t) / ((n + 1 : ℝ) ^ k) := by
  have hsub : 1 - Real.exp (-t) = (Real.exp t - 1) * Real.exp (-t) := by
    rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have hexp_ne : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
  rw [polylog_def, div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  have hpow : (1 - Real.exp (-t)) ^ (n + 1) =
      (1 - Real.exp (-t)) ^ n * ((Real.exp t - 1) * Real.exp (-t)) := by
    rw [pow_succ, ← hsub]
  rw [hpow]
  calc
    (1 - Real.exp (-t)) ^ n * ((Real.exp t - 1) * Real.exp (-t)) / ((n + 1 : ℝ) ^ k) *
        (Real.exp t - 1)⁻¹ =
      (1 - Real.exp (-t)) ^ n * Real.exp (-t) / ((n + 1 : ℝ) ^ k) *
        ((Real.exp t - 1) * (Real.exp t - 1)⁻¹) := by ring
    _ = (1 - Real.exp (-t)) ^ n * Real.exp (-t) / ((n + 1 : ℝ) ^ k) := by
      rw [mul_inv_cancel₀ hexp_ne, mul_one]

private lemma hasDerivAt_one_sub_exp_neg_pow_div (k n : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ (n + 1) / ((n + 1 : ℝ) ^ (k + 1)))
      ((1 - Real.exp (-u)) ^ n * Real.exp (-u) / ((n + 1 : ℝ) ^ k)) u := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-u)) u :=
    (((hasDerivAt_neg u).exp).const_sub 1).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (1 - Real.exp (-u)) ^ (n + 1 - 1) * Real.exp (-u)) u :=
    hd1.pow (n + 1)
  refine (hd2.div_const ((n + 1 : ℝ) ^ (k + 1))).congr_deriv ?_
  have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ' (n + 1 : ℝ) k]
  rw [← div_div, mul_assoc, mul_div_cancel_left₀ _ hn_ne]

private lemma setIntegral_Ioc_one_sub_exp_neg_pow {t : ℝ} (k n : ℕ) (ht : 0 ≤ t) :
    (∫ u in Ioc 0 t, (1 - Real.exp (-u)) ^ n * Real.exp (-u) / ((n + 1 : ℝ) ^ k)) =
      (1 - Real.exp (-t)) ^ (n + 1) / ((n + 1 : ℝ) ^ (k + 1)) := by
  rw [← intervalIntegral.integral_of_le ht]
  have hcont : Continuous (fun u : ℝ ↦
      (1 - Real.exp (-u)) ^ n * Real.exp (-u) / ((n + 1 : ℝ) ^ k)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_one_sub_exp_neg_pow_div k n u) (hcont.intervalIntegrable 0 t)]
  simp only [neg_zero, Real.exp_zero, sub_self, pow_succ (0 : ℝ) n, mul_zero, zero_div, sub_zero]

/-- For $t \ge 0$ and $k \in \mathbb{N}$, the function
$u \mapsto \frac{\mathrm{Li}_k(1 - e^{-u})}{e^u - 1}$ is Bochner integrable on $(0, t]$. -/
theorem integrableOn_Ioc_polylog_div_exp_sub_one {t : ℝ} (k : ℕ) (ht : 0 ≤ t) :
    IntegrableOn (fun u ↦ polylog k (1 - Real.exp (-u)) / (Real.exp u - 1)) (Ioc 0 t) := by
  let F : ℕ → ℝ → ℝ := fun n u ↦ (1 - Real.exp (-u)) ^ n * Real.exp (-u) / ((n + 1 : ℝ) ^ k)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioc 0 t) := fun n ↦
    Continuous.integrableOn_Ioc (by fun_prop)
  have hF_nonneg : ∀ n : ℕ, ∀ u ∈ Ioc 0 t, 0 ≤ F n u := by
    intro n u hu
    have h1 : 0 ≤ 1 - Real.exp (-u) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
    positivity
  have hF_norm : ∀ n : ℕ, (∫ u in Ioc 0 t, ‖F n u‖) =
      (1 - Real.exp (-t)) ^ (n + 1) / ((n + 1 : ℝ) ^ (k + 1)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc
        (fun u hu ↦ Real.norm_of_nonneg (hF_nonneg n u hu)),
      setIntegral_Ioc_one_sub_exp_neg_pow k n ht]
  have hF_sum : Summable fun n : ℕ ↦ ∫ u in Ioc 0 t, ‖F n u‖ := by
    simp_rw [hF_norm]
    exact summable_polylog (k + 1) (abs_one_sub_exp_neg_lt_one ht)
  have htsum : IntegrableOn (fun u ↦ ∑' n : ℕ, F n u) (Ioc 0 t) :=
    integrable_tsum_of_summable_integral_norm hF_int hF_sum
  exact htsum.congr_fun
    (fun u hu ↦ (polylog_one_sub_exp_neg_div_exp_sub_one_eq_tsum k hu.1).symm)
    measurableSet_Ioc

/-- For $t \ge 0$ and $k \in \mathbb{N}$, the integral of
$u \mapsto \frac{\mathrm{Li}_k(1 - e^{-u})}{e^u - 1}$ over $(0, t]$ equals
$\mathrm{Li}_{k+1}(1 - e^{-t})$. -/
theorem setIntegral_Ioc_polylog_div_exp_sub_one {t : ℝ} (k : ℕ) (ht : 0 ≤ t) :
    (∫ u in Ioc 0 t, polylog k (1 - Real.exp (-u)) / (Real.exp u - 1)) =
      polylog (k + 1) (1 - Real.exp (-t)) := by
  let F : ℕ → ℝ → ℝ := fun n u ↦ (1 - Real.exp (-u)) ^ n * Real.exp (-u) / ((n + 1 : ℝ) ^ k)
  have hcongr : EqOn (fun u ↦ polylog k (1 - Real.exp (-u)) / (Real.exp u - 1))
      (fun u ↦ ∑' n : ℕ, F n u) (Ioc 0 t) :=
    fun _ hu ↦ polylog_one_sub_exp_neg_div_exp_sub_one_eq_tsum k hu.1
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioc 0 t) := fun n ↦
    Continuous.integrableOn_Ioc (by fun_prop)
  have hF_nonneg : ∀ n : ℕ, ∀ u ∈ Ioc 0 t, 0 ≤ F n u := by
    intro n u hu
    have h1 : 0 ≤ 1 - Real.exp (-u) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
    positivity
  have hF_norm : ∀ n : ℕ, (∫ u in Ioc 0 t, ‖F n u‖) =
      (1 - Real.exp (-t)) ^ (n + 1) / ((n + 1 : ℝ) ^ (k + 1)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc
        (fun u hu ↦ Real.norm_of_nonneg (hF_nonneg n u hu)),
      setIntegral_Ioc_one_sub_exp_neg_pow k n ht]
  have hF_sum : Summable fun n : ℕ ↦ ∫ u in Ioc 0 t, ‖F n u‖ := by
    simp_rw [hF_norm]
    exact summable_polylog (k + 1) (abs_one_sub_exp_neg_lt_one ht)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, polylog_def]
  exact tsum_congr fun n ↦ setIntegral_Ioc_one_sub_exp_neg_pow k n ht

/-- For $t \ge 0$ and $k \in \mathbb{N}$, the interval integral
$\int_0^t \frac{\mathrm{Li}_k(1 - e^{-u})}{e^u - 1}\,du$ equals
$\mathrm{Li}_{k+1}(1 - e^{-t})$. -/
theorem intervalIntegral_polylog_div_exp_sub_one {t : ℝ} (k : ℕ) (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, polylog k (1 - Real.exp (-u)) / (Real.exp u - 1)) =
      polylog (k + 1) (1 - Real.exp (-t)) := by
  rw [intervalIntegral.integral_of_le ht, setIntegral_Ioc_polylog_div_exp_sub_one k ht]

end Polylog

/-! ### Arakawa--Kaneko Zeta Function and Evaluation at Positive Integers -/

section ArakawaKaneko

open Filter Finset MeasureTheory Real Set
open scoped Topology Nat

/-- The Arakawa--Kaneko zeta function
$\zeta_k(s) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{t^{s-1}}{e^t - 1}
\mathrm{Li}_k(1 - e^{-t})\,dt.$ -/
noncomputable def arakawaKanekoZeta (k : ℕ) (s : ℝ) : ℝ :=
  (1 / Real.Gamma s) *
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t - 1) * polylog k (1 - Real.exp (-t))

/-- Explicit Mellin-integral definition of `MultipleZeta.arakawaKanekoZeta`. -/
theorem arakawaKanekoZeta_def (k : ℕ) (s : ℝ) :
    arakawaKanekoZeta k s =
      (1 / Real.Gamma s) *
        ∫ t in Ioi (0 : ℝ),
          t ^ (s - 1) / (Real.exp t - 1) * polylog k (1 - Real.exp (-t)) :=
  rfl

/-- The two-variable (Hurwitz-type) Arakawa--Kaneko zeta function
$\zeta_k(s, w) = \frac{1}{\Gamma(s)} \int_0^\infty t^{s-1} e^{-wt}
\frac{\mathrm{Li}_k(1 - e^{-t})}{e^t - 1}\,dt.$ -/
noncomputable def arakawaKanekoHurwitzZeta (k : ℕ) (s w : ℝ) : ℝ :=
  (1 / Real.Gamma s) *
    ∫ t in Ioi (0 : ℝ),
      t ^ (s - 1) * Real.exp (-w * t) * (polylog k (1 - Real.exp (-t)) / (Real.exp t - 1))

/-- Explicit Mellin-integral definition of `MultipleZeta.arakawaKanekoHurwitzZeta`. -/
theorem arakawaKanekoHurwitzZeta_def (k : ℕ) (s w : ℝ) :
    arakawaKanekoHurwitzZeta k s w =
      (1 / Real.Gamma s) *
        ∫ t in Ioi (0 : ℝ),
          t ^ (s - 1) * Real.exp (-w * t) *
            (polylog k (1 - Real.exp (-t)) / (Real.exp t - 1)) :=
  rfl

/-- At $w = 0$, the two-variable Arakawa--Kaneko zeta function $\zeta_k(s, 0)$ reduces to
$\zeta_k(s)$. -/
@[simp, grind =]
theorem arakawaKanekoHurwitzZeta_zero (k : ℕ) (s : ℝ) :
    arakawaKanekoHurwitzZeta k s 0 = arakawaKanekoZeta k s := by
  rw [arakawaKanekoHurwitzZeta_def, arakawaKanekoZeta_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, mul_div_assoc', div_mul_eq_mul_div]

/-- The $n$-th term $\frac{t^r}{r!} (1 - e^{-t})^n e^{-t}$ of the series expansion of the
Arakawa--Kaneko integrand at $s = r + 1$. -/
noncomputable def arakawaKanekoIntegrand (n r : ℕ) (t : ℝ) : ℝ :=
  t ^ r / (r ! : ℝ) * (1 - Real.exp (-t)) ^ n * Real.exp (-t)

/-- Explicit formula for `MultipleZeta.arakawaKanekoIntegrand` at $(n, r, t)$. -/
theorem arakawaKanekoIntegrand_def (n r : ℕ) (t : ℝ) :
    arakawaKanekoIntegrand n r t =
      t ^ r / (r ! : ℝ) * (1 - Real.exp (-t)) ^ n * Real.exp (-t) :=
  rfl

/-- At $r = 0$, `MultipleZeta.arakawaKanekoIntegrand` simplifies to $(1 - e^{-t})^n e^{-t}$. -/
@[simp, grind =]
theorem arakawaKanekoIntegrand_zero_right (n : ℕ) (t : ℝ) :
    arakawaKanekoIntegrand n 0 t = (1 - Real.exp (-t)) ^ n * Real.exp (-t) := by
  rw [arakawaKanekoIntegrand_def]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]

/-- The integral $\int_0^\infty \frac{t^r}{r!} (1 - e^{-t})^n e^{-t}\,dt$ of
`MultipleZeta.arakawaKanekoIntegrand` at $(n, r)$ over $(0, \infty)$. -/
noncomputable def arakawaKanekoIntegral (n r : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), arakawaKanekoIntegrand n r t

/-- Explicit integral definition of `MultipleZeta.arakawaKanekoIntegral` at $(n, r)$. -/
theorem arakawaKanekoIntegral_def (n r : ℕ) :
    arakawaKanekoIntegral n r = ∫ t in Ioi (0 : ℝ), arakawaKanekoIntegrand n r t :=
  rfl

/-- For $t \ge 0$ and $n, r \in \mathbb{N}$, `MultipleZeta.arakawaKanekoIntegrand` at $(n, r, t)$
is nonnegative. -/
theorem arakawaKanekoIntegrand_nonneg (n r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ arakawaKanekoIntegrand n r t := by
  rw [arakawaKanekoIntegrand_def]
  have h1 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  positivity

/-- For every $n, r \in \mathbb{N}$, `MultipleZeta.arakawaKanekoIntegrand` at $(n, r)$ is
Bochner integrable on $(0, \infty)$. -/
theorem integrableOn_arakawaKanekoIntegrand (n r : ℕ) :
    IntegrableOn (arakawaKanekoIntegrand n r) (Ioi (0 : ℝ)) := by
  have hgamma := (Real.GammaIntegral_convergent (s := (r : ℝ) + 1) (by positivity)).const_mul
    (1 / (r ! : ℝ))
  have hcont : Continuous (arakawaKanekoIntegrand n r) := by
    rw [funext (arakawaKanekoIntegrand_def n r)]
    fun_prop
  refine hgamma.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_of_nonneg (arakawaKanekoIntegrand_nonneg n r ht0), add_sub_cancel_right,
    Real.rpow_natCast, arakawaKanekoIntegrand_def]
  have h1 : (1 - Real.exp (-t)) ^ n ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (sub_le_self 1 (Real.exp_pos (-t)).le)
  calc
    t ^ r / (r ! : ℝ) * (1 - Real.exp (-t)) ^ n * Real.exp (-t) ≤
        t ^ r / (r ! : ℝ) * 1 * Real.exp (-t) := by gcongr
    _ = 1 / (r ! : ℝ) * (Real.exp (-t) * t ^ r) := by ring

/-- For every $n, r \in \mathbb{N}$, `MultipleZeta.arakawaKanekoIntegral` at $(n, r)$ is
nonnegative. -/
theorem arakawaKanekoIntegral_nonneg (n r : ℕ) : 0 ≤ arakawaKanekoIntegral n r :=
  setIntegral_nonneg measurableSet_Ioi
    fun _ ht ↦ arakawaKanekoIntegrand_nonneg n r (le_of_lt ht)

/-- At $r = 0$, the integral $\int_0^\infty (1 - e^{-t})^n e^{-t}\,dt$ equals $\frac{1}{n + 1}$. -/
@[simp, grind =]
theorem arakawaKanekoIntegral_zero (n : ℕ) :
    arakawaKanekoIntegral n 0 = 1 / (n + 1 : ℝ) := by
  rw [arakawaKanekoIntegral_def]
  have hcongr : arakawaKanekoIntegrand n 0 =
      fun t : ℝ ↦ (1 - Real.exp (-t)) ^ n * Real.exp (-t) / ((n + 1 : ℝ) ^ 0) := by
    ext t
    simp only [arakawaKanekoIntegrand_zero_right, pow_zero, div_one]
  rw [hcongr]
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ (n + 1) / ((n + 1 : ℝ) ^ 1))
        ((1 - Real.exp (-t)) ^ n * Real.exp (-t) / ((n + 1 : ℝ) ^ 0)) t :=
    fun t _ ↦ hasDerivAt_one_sub_exp_neg_pow_div 0 n t
  have htend : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ (n + 1) / ((n + 1 : ℝ) ^ 1))
      atTop (𝓝 ((1 - 0) ^ (n + 1) / ((n + 1 : ℝ) ^ 1))) := by
    refine Tendsto.div_const (Tendsto.pow ?_ (n + 1)) _
    exact tendsto_const_nhds.sub (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (hcongr ▸ integrableOn_arakawaKanekoIntegrand n 0) htend]
  simp only [sub_zero, one_pow, pow_one, neg_zero, Real.exp_zero, sub_self, pow_succ (0 : ℝ) n,
    mul_zero, zero_div]

private lemma one_sub_one_sub_exp_neg_pow (n : ℕ) (t : ℝ) :
    1 - (1 - Real.exp (-t)) ^ (n + 1) =
      ∑ j ∈ range (n + 1), (1 - Real.exp (-t)) ^ j * Real.exp (-t) := by
  have h := geom_sum_mul_neg (1 - Real.exp (-t)) (n + 1)
  rw [sub_sub_cancel, Finset.sum_mul] at h
  exact h.symm

private lemma hasDerivAt_arakawaKanekoPrimitive (n r : ℕ) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        -(x ^ (r + 1) / ((r + 1)! : ℝ)) * ((1 - (1 - Real.exp (-x)) ^ (n + 1)) / (n + 1 : ℝ)))
      (-(1 / (n + 1 : ℝ)) * (∑ j ∈ range (n + 1), arakawaKanekoIntegrand j r t) +
        arakawaKanekoIntegrand n (r + 1) t) t := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ -(x ^ (r + 1) / ((r + 1)! : ℝ)))
      (-(t ^ r / (r ! : ℝ))) t := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (r + 1)) (((r + 1 : ℕ) : ℝ) * t ^ r) t := by
      simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (r + 1) t
    refine (hpow.div_const ((r + 1)! : ℝ)).neg.congr_deriv ?_
    have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      ← div_div, mul_div_cancel_left₀ _ hr1]
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - (1 - Real.exp (-x)) ^ (n + 1)) / (n + 1 : ℝ))
      (-((1 - Real.exp (-t)) ^ n * Real.exp (-t))) t := by
    have hsub := (hasDerivAt_one_sub_exp_neg_pow_div 0 n t).const_sub (1 / (n + 1 : ℝ))
    convert hsub using 1
    · ext x
      simp only [Nat.zero_add, pow_one, sub_div]
    · simp only [pow_zero, div_one]
  refine (hd1.mul hd2).congr_deriv ?_
  simp only [one_sub_one_sub_exp_neg_pow n t, arakawaKanekoIntegrand_def]
  rw [div_eq_inv_mul (∑ j ∈ range (n + 1), _), ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

/-- Integration-by-parts recurrence for `MultipleZeta.arakawaKanekoIntegral`:
$I(n, r + 1) = \frac{1}{n + 1} \sum_{j=0}^n I(j, r)$. -/
theorem arakawaKanekoIntegral_succ (n r : ℕ) :
    arakawaKanekoIntegral n (r + 1) =
      (1 / (n + 1 : ℝ)) * ∑ j ∈ range (n + 1), arakawaKanekoIntegral j r := by
  let F : ℝ → ℝ := fun t ↦
    -(t ^ (r + 1) / ((r + 1)! : ℝ)) * ((1 - (1 - Real.exp (-t)) ^ (n + 1)) / (n + 1 : ℝ))
  let F' : ℝ → ℝ := fun t ↦
    -(1 / (n + 1 : ℝ)) * (∑ j ∈ range (n + 1), arakawaKanekoIntegrand j r t) +
      arakawaKanekoIntegrand n (r + 1) t
  have hF_eq : F = fun t ↦
      -(1 / (n + 1 : ℝ)) * ∑ j ∈ range (n + 1), arakawaKanekoIntegrand j (r + 1) t := by
    ext t
    simp only [F, one_sub_one_sub_exp_neg_pow n t, arakawaKanekoIntegrand_def]
    rw [div_eq_inv_mul (∑ j ∈ range (n + 1), _), ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) := by
    rw [hF_eq]
    exact (integrable_finsetSum _
      fun j _ ↦ integrableOn_arakawaKanekoIntegrand j (r + 1)).const_mul _
  have hF'_int : IntegrableOn F' (Ioi (0 : ℝ)) :=
    ((integrable_finsetSum _ fun j _ ↦ integrableOn_arakawaKanekoIntegrand j r).const_mul _).add
      (integrableOn_arakawaKanekoIntegrand n (r + 1))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (F' t) t :=
    fun t _ ↦ hasDerivAt_arakawaKanekoPrimitive n r t
  have htend : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t ht ↦ hderiv t ht.le) hF'_int hF_int
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int htend
  have hF0 : F 0 = 0 := by
    simp only [F, pow_succ (0 : ℝ) r, mul_zero, zero_div, neg_zero, zero_mul]
  rw [hF0, sub_zero] at hint
  have hint_add : ∫ t in Ioi (0 : ℝ), F' t =
      -(1 / (n + 1 : ℝ)) * (∑ j ∈ range (n + 1), arakawaKanekoIntegral j r) +
        arakawaKanekoIntegral n (r + 1) := by
    simp only [F']
    rw [MeasureTheory.integral_add
      ((integrable_finsetSum _ fun j _ ↦ integrableOn_arakawaKanekoIntegrand j r).const_mul _)
      (integrableOn_arakawaKanekoIntegrand n (r + 1)),
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun j _ ↦ integrableOn_arakawaKanekoIntegrand j r]
    rfl
  linarith

/-- For every $n, r \in \mathbb{N}$, the integral `MultipleZeta.arakawaKanekoIntegral` at $(n, r)$
equals the finite nested harmonic sum `MultipleZeta.boundedAntitoneSum` at $(n, r)$. -/
theorem arakawaKanekoIntegral_eq_boundedAntitoneSum (n r : ℕ) :
    arakawaKanekoIntegral n r = boundedAntitoneSum n r := by
  induction r generalizing n with
  | zero => rw [arakawaKanekoIntegral_zero, boundedAntitoneSum_zero]
  | succ r ih =>
    rw [arakawaKanekoIntegral_succ, boundedAntitoneSum_succ]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ ih j

/-- For every $r, n \in \mathbb{N}$, `MultipleZeta.arakawaKanekoIntegral` at $(n, r)$ is bounded
above by $\frac{2^r}{\sqrt{n + 1}}$. -/
theorem arakawaKanekoIntegral_le (r n : ℕ) :
    arakawaKanekoIntegral n r ≤ 2 ^ r / Real.sqrt (n + 1 : ℝ) := by
  rw [arakawaKanekoIntegral_eq_boundedAntitoneSum]
  exact boundedAntitoneSum_le r n

/-- For $k \ge 1$ and $r \in \mathbb{N}$, the series
$\sum_{n=0}^\infty \frac{I(n, r)}{(n + 1)^k}$ is summable, where $I(n, r)$ is
`MultipleZeta.arakawaKanekoIntegral` at $(n, r)$. -/
theorem summable_arakawaKanekoIntegral_div_pow {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Summable (fun n : ℕ ↦ arakawaKanekoIntegral n r / ((n + 1 : ℝ) ^ k)) := by
  simp_rw [arakawaKanekoIntegral_eq_boundedAntitoneSum]
  exact summable_boundedAntitoneSum_div_pow hk r

private lemma eqOn_arakawaKanekoMellin_tsum (k r : ℕ) :
    EqOn
      (fun t : ℝ ↦
        (1 / (r ! : ℝ)) * (t ^ (r : ℝ) / (Real.exp t - 1) * polylog k (1 - Real.exp (-t))))
      (fun t : ℝ ↦ ∑' n : ℕ, arakawaKanekoIntegrand n r t / ((n + 1 : ℝ) ^ k))
      (Ioi (0 : ℝ)) := by
  intro t ht
  dsimp only
  simp_rw [arakawaKanekoIntegrand_def]
  have hrew : t ^ r / (Real.exp t - 1) * polylog k (1 - Real.exp (-t)) =
      t ^ r * (polylog k (1 - Real.exp (-t)) / (Real.exp t - 1)) := by ring
  rw [Real.rpow_natCast, hrew, polylog_one_sub_exp_neg_div_exp_sub_one_eq_tsum k ht,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun _ ↦ ?_
  ring

/-- For positive integers $k \ge 1$ and $m \ge 1$, the Mellin integrand
$t \mapsto \frac{t^{m-1}}{e^t - 1}\,\mathrm{Li}_k(1 - e^{-t})$ of `MultipleZeta.arakawaKanekoZeta`
is Bochner integrable on $(0, \infty)$. -/
theorem integrableOn_arakawaKanekoZeta_nat {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    IntegrableOn
      (fun t ↦ t ^ ((m : ℝ) - 1) / (Real.exp t - 1) * polylog k (1 - Real.exp (-t)))
      (Ioi (0 : ℝ)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hm_cast : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by
    push_cast
    ring
  simp_rw [hm_cast]
  let F : ℕ → ℝ → ℝ := fun n t ↦ arakawaKanekoIntegrand n r t / ((n + 1 : ℝ) ^ k)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) :=
    fun n ↦ (integrableOn_arakawaKanekoIntegrand n r).div_const _
  have hF_norm : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), ‖F n t‖) =
      arakawaKanekoIntegral n r / ((n + 1 : ℝ) ^ k) := by
    intro n
    have hnorm : EqOn (fun t ↦ ‖F n t‖) (F n) (Ioi (0 : ℝ)) :=
      fun t ht ↦ Real.norm_of_nonneg
        (div_nonneg (arakawaKanekoIntegrand_nonneg n r (le_of_lt ht)) (by positivity))
    rw [setIntegral_congr_fun measurableSet_Ioi hnorm, MeasureTheory.integral_div,
      arakawaKanekoIntegral_def]
  have hF_sum : Summable fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hF_norm]
    exact summable_arakawaKanekoIntegral_div_pow hk r
  have htsum : IntegrableOn (fun t ↦ ∑' n : ℕ, F n t) (Ioi (0 : ℝ)) :=
    integrable_tsum_of_summable_integral_norm hF_int hF_sum
  have hscaled : IntegrableOn (fun t ↦ (r ! : ℝ) * ∑' n : ℕ, F n t) (Ioi (0 : ℝ)) :=
    htsum.const_mul (r ! : ℝ)
  refine IntegrableOn.congr_fun hscaled (fun t ht ↦ ?_) measurableSet_Ioi
  have hfac_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hpt := (eqOn_arakawaKanekoMellin_tsum k r ht).symm
  dsimp only [F] at hpt ⊢
  rw [hpt, ← mul_assoc, mul_one_div_cancel hfac_ne, one_mul]

/-- For positive integers $k \ge 1$ and $m \ge 1$, the Arakawa--Kaneko zeta function at $s = m$
evaluates to the multiple zeta star value $\zeta_k(m) = \zeta^\ast(k + 1, \{1\}^{m-1})$. -/
theorem arakawaKanekoZeta_nat {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    arakawaKanekoZeta k m = multipleZetaStar ((k + 1) :: List.replicate (m - 1) 1) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  rw [Nat.add_sub_cancel, multipleZetaStar_cons_replicate_eq k r, arakawaKanekoZeta_def]
  have hm_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by
    push_cast
    rfl
  rw [hm_cast, Real.Gamma_nat_eq_factorial r, add_sub_cancel_right]
  let F : ℕ → ℝ → ℝ := fun n t ↦ arakawaKanekoIntegrand n r t / ((n + 1 : ℝ) ^ k)
  rw [← MeasureTheory.integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioi (eqOn_arakawaKanekoMellin_tsum k r)]
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) :=
    fun n ↦ (integrableOn_arakawaKanekoIntegrand n r).div_const _
  have hF_norm : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), ‖F n t‖) =
      arakawaKanekoIntegral n r / ((n + 1 : ℝ) ^ k) := by
    intro n
    have hnorm : EqOn (fun t ↦ ‖F n t‖) (F n) (Ioi (0 : ℝ)) :=
      fun t ht ↦ Real.norm_of_nonneg
        (div_nonneg (arakawaKanekoIntegrand_nonneg n r (le_of_lt ht)) (by positivity))
    rw [setIntegral_congr_fun measurableSet_Ioi hnorm, MeasureTheory.integral_div,
      arakawaKanekoIntegral_def]
  have hF_sum : Summable fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hF_norm]
    exact summable_arakawaKanekoIntegral_div_pow hk r
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun n ↦ ?_
  rw [MeasureTheory.integral_div, ← arakawaKanekoIntegral_def,
    arakawaKanekoIntegral_eq_boundedAntitoneSum]

/-- At $m = 1$, for every integer $k \ge 1$, the Arakawa--Kaneko zeta value $\zeta_k(1)$ equals
$\zeta(k + 1)$. -/
theorem arakawaKanekoZeta_one {k : ℕ} (hk : 1 ≤ k) :
    arakawaKanekoZeta k 1 = multipleZeta [k + 1] := by
  simpa only [Nat.cast_one, tsub_self, List.replicate_zero,
    multipleZetaStar_singleton_eq_multipleZeta_singleton] using
    arakawaKanekoZeta_nat hk le_rfl

/-- For every integer $k \ge 1$, the Arakawa--Kaneko zeta value $\zeta_k(2) = \zeta^\ast(k + 1, 1)$
is distinct from $\zeta(k + 1, 1)$, witnessing that the identity
$\zeta_k(m) = \zeta^\ast(k + 1, \{1\}^{m-1})$ at $m = 2$ fails if $\zeta^\ast$ is defined with a
strict inequality $n_1 > n_2$. -/
theorem arakawaKanekoZeta_two_ne_multipleZeta_pair {k : ℕ} (hk : 1 ≤ k) :
    arakawaKanekoZeta k 2 ≠ multipleZeta [k + 1, 1] := by
  have h : arakawaKanekoZeta k 2 = multipleZetaStar [k + 1, 1] := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, List.replicate_one] using
      arakawaKanekoZeta_nat hk (by omega : 1 ≤ 2)
  rw [h]
  exact multipleZetaStar_pair_ne_multipleZeta_pair (by omega) le_rfl

end ArakawaKaneko

end MultipleZeta
