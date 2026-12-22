module

public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.LaplaceTransform.LandauPringsheim
import PaperLib.NumberTheory.LSeries.Classical
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Real-Axis Negativity of Zeta, Landau Positivity, and Liouville Partial Sums

This module establishes the real-axis sign properties of $\zeta(\sigma)$ on $(0, 1)$, canonical
real-ray formulations of Landau's singularity theorem for Laplace transforms and Dirichlet partial
sums, and the unconditional refutation of eventual nonnegativity for the Liouville partial sums
$\sum_{1 \le n \le N} \lambda(n) / \sqrt{n}$:

1. **Real-axis negativity on $(0, 1)$**: via $\eta(\sigma) = (1 - 2^{1-\sigma})\zeta(\sigma)$
   and $\mathrm{Re}\,\eta(\sigma) > 0$, every $\sigma \in (0, 1)$ satisfies
   $\mathrm{Im}\,\zeta(\sigma) = 0$, $\mathrm{Re}\,\zeta(\sigma) < 0$, and $\zeta(\sigma) \neq 0$,
   specializing to $\zeta(1/2) < 0$.
2. **Landau positivity and oscillation theorems**:
   - `integrableOn_exp_neg_mul_of_analyticAt_Ioi`: if $w \ge 0$ a.e. on $[t_0, \infty)$ has Laplace
     transform agreeing with $F$ for $\lambda > \max(\omega_0, \sigma_0)$ and $F$ is complex
     analytic at every real $\sigma > \sigma_0$, then the Laplace integral converges and equals
     $F(\sigma)$ with $\mathrm{Im}\,F(\sigma) = 0$ and $\mathrm{Re}\,F(\sigma) \ge 0$ for all
     $\sigma > \sigma_0$.
   - `not_eventually_nonneg_sum_of_analyticAt_Ioi` and
     `not_eventually_nonneg_sum_of_tendsto_atBot`: if $a : \mathbb{N} \to \mathbb{R}$ has
     polynomially bounded partial sums $\bigl|\sum_{n=1}^N a_n\bigr| \le B N^{\omega_0}$ and
     $\sum_{n=1}^N a_n n^{-\lambda} \to F(\lambda)$ for $\lambda > \max(\omega_0, \sigma_0)$ where
     $F$ is complex analytic at every real $\sigma > \sigma_0$ ($\sigma_0 \ge 0$) with
     $\mathrm{Re}\,F(\sigma)$ unbounded below on $(\sigma_0, \infty)$, then $\sum_{n=1}^N a_n$
     cannot be eventually nonnegative.
3. **Analyticity and Liouville refutation**: away from $\sigma = 1/2$,
   $z \mapsto \zeta(1 + 2z)/\zeta(1/2 + z)$ is analytic at every $\sigma > 0$ ($\sigma \neq 1/2$),
   while the `dirichletEta`-regularized quotient
   $z \mapsto \zeta(1 + 2z)(1 - 2^{1/2 - z})/\eta(1/2 + z)$ extends analytically across
   $\sigma = 1/2$ to all $\sigma > 0$. Combining this continuation with the residue limit
   $2t\,\zeta(1 + 2t)/\zeta(1/2 + t) \to \zeta(1/2)^{-1} < 0$ as $t \to 0^+$ yields
   `not_eventually_nonneg_sum_liouville_div_sqrt` and
   `not_eventually_nonneg_sum_liouville_div_sqrt_real`.

## Main declarations

- `riemannZeta_ofReal_neg`, `riemannZeta_ne_zero_of_Ioo`, `riemannZeta_half_im`,
  `riemannZeta_half_re_neg`, `riemannZeta_half_ne_zero`: real-axis negativity of $\zeta$ on
  $(0, 1)$ and specialization at $1 / 2$.
- `integrableOn_exp_neg_mul_of_analyticAt_Ioi`: Landau singularity theorem for nonnegative Laplace
  integrals with `AnalyticAt` along $(\sigma_0, \infty)$.
- `not_eventually_nonneg_sum_of_analyticAt_Ioi`,
  `not_eventually_nonneg_sum_of_tendsto_atBot`: Landau oscillation theorems for Dirichlet partial
  sums.
- `analyticAt_liouvilleRatio_ofReal`, `not_analyticAt_liouvilleRatio_half`,
  `analyticAt_liouvilleRatioEta_ofReal`, `tendsto_two_mul_riemannZeta_div_nhdsGT_zero`:
  analyticity and small-$t$ residue limit of the Liouville Dirichlet quotient.
- `not_eventually_nonneg_sum_liouville_div_sqrt`,
  `not_eventually_nonneg_sum_liouville_div_sqrt_real`: unconditional refutation of eventual
  nonnegativity for $\sum_{1 \le n \le N} \lambda(n)/\sqrt{n}$.

## References

* Rodrigo Angelo, Max Wenqiang Xu, *Oscillations of random multiplicative functions under
  initial bias*, arXiv:2411.14447 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.DirichletEta

section RealAxisNegativity

open Complex

/-- For every real $\sigma \in (0, 1)$, the Riemann zeta value $\zeta(\sigma)$ is real and
strictly negative ($\mathrm{Im}\,\zeta(\sigma) = 0$ and $\mathrm{Re}\,\zeta(\sigma) < 0$). -/
theorem riemannZeta_ofReal_neg {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) :
    (riemannZeta (σ : ℂ)).im = 0 ∧ (riemannZeta (σ : ℂ)).re < 0 := by
  have hσ₁ : (σ : ℂ) ≠ 1 := by exact_mod_cast h₁.ne
  have h2 : (2 : ℂ) ^ (1 - (σ : ℂ)) = ((2 : ℝ) ^ (1 - σ) : ℝ) := by
    rw [ofReal_cpow zero_le_two, ofReal_ofNat, ofReal_sub, ofReal_one]
  set c : ℝ := 1 - (2 : ℝ) ^ (1 - σ)
  have hc : c < 0 := sub_neg.mpr (Real.one_lt_rpow one_lt_two (sub_pos.mpr h₁))
  have hη : dirichletEta (σ : ℂ) = (c : ℂ) * riemannZeta (σ : ℂ) := by
    rw [dirichletEta_eq_of_ne_one hσ₁, h2]; push_cast [c]; rfl
  have him : c * (riemannZeta (σ : ℂ)).im = 0 := by
    have h := congrArg Complex.im hη
    rw [dirichletEta_ofReal_im, im_ofReal_mul] at h; exact h.symm
  have hre : c * (riemannZeta (σ : ℂ)).re = (dirichletEta (σ : ℂ)).re := by
    have h := congrArg Complex.re hη
    rw [re_ofReal_mul] at h; exact h.symm
  refine ⟨(mul_eq_zero.mp him).resolve_left hc.ne, ?_⟩
  have hpos : 0 < c * (riemannZeta (σ : ℂ)).re := hre.symm ▸ dirichletEta_ofReal_re_pos h₀
  nlinarith

/-- For every real $\sigma \in (0, 1)$, the Riemann zeta function does not vanish at $\sigma$. -/
theorem riemannZeta_ne_zero_of_Ioo {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 :=
  fun h0 ↦ by have hneg := (riemannZeta_ofReal_neg h₀ h₁).2; simp [h0] at hneg

/-- The imaginary part of $\zeta(1 / 2)$ is zero. -/
theorem riemannZeta_half_im : (riemannZeta (1 / 2 : ℂ)).im = 0 := by
  simpa using (riemannZeta_ofReal_neg (σ := 1 / 2) (by norm_num) (by norm_num)).1

/-- The real part of $\zeta(1 / 2)$ is strictly negative. -/
theorem riemannZeta_half_re_neg : (riemannZeta (1 / 2 : ℂ)).re < 0 := by
  simpa using (riemannZeta_ofReal_neg (σ := 1 / 2) (by norm_num) (by norm_num)).2

/-- The Riemann zeta function does not vanish at $1 / 2$. -/
theorem riemannZeta_half_ne_zero : riemannZeta (1 / 2 : ℂ) ≠ 0 := by
  simpa using riemannZeta_ne_zero_of_Ioo (σ := 1 / 2) (by norm_num) (by norm_num)

private lemma re_inv_riemannZeta_half_neg : ((riemannZeta (1 / 2 : ℂ))⁻¹).re < 0 := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  exact div_neg_of_neg_of_pos riemannZeta_half_re_neg
    (sq_pos_of_pos (norm_pos_iff.mpr riemannZeta_half_ne_zero))

end RealAxisNegativity

section LandauPositivity

open Complex Filter MeasureTheory Finset
open scoped Topology

/-- **Landau's singularity theorem for nonnegative Laplace integrals**: if $w \ge 0$ a.e. on
$[t_0, \infty)$ has Laplace transform $\int_{t_0}^\infty e^{-\lambda v} w(v)\,dv$ converging for
$\lambda > \max(\omega_0, \sigma_0)$ and agreeing there with a function $F : \mathbb{C} \to
\mathbb{C}$ that is complex analytic at every real point $\sigma > \sigma_0$, then for every
$\sigma > \sigma_0$ the integral converges absolutely, equals $F(\sigma)$, and satisfies
$\mathrm{Im}\,F(\sigma) = 0$ and $\mathrm{Re}\,F(\sigma) \ge 0$. -/
theorem integrableOn_exp_neg_mul_of_analyticAt_Ioi {t₀ σ₀ ω₀ : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ici t₀)))
    (hw_nonneg : ∀ᵐ v ∂(volume.restrict (Set.Ici t₀)), 0 ≤ w v)
    {F : ℂ → ℂ} (hF : ∀ σ : ℝ, σ₀ < σ → AnalyticAt ℂ F σ)
    (hconv : ∀ lam : ℝ, max ω₀ σ₀ < lam →
      IntegrableOn (fun v : ℝ ↦ Real.exp (-lam * v) * w v) (Set.Ici t₀))
    (heq : ∀ lam : ℝ, max ω₀ σ₀ < lam →
      ((∫ v in Set.Ici t₀, Real.exp (-lam * v) * w v : ℝ) : ℂ) = F lam)
    {σ : ℝ} (hσ : σ₀ < σ) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-σ * v) * w v) (Set.Ici t₀) ∧
      ((∫ v in Set.Ici t₀, Real.exp (-σ * v) * w v : ℝ) : ℂ) = F σ ∧
      (F σ).im = 0 ∧ 0 ≤ (F σ).re := by
  obtain ⟨hint, heq_σ⟩ := LaplaceTransform.integrableOn_exp_neg_mul_of_analyticOnNhd_Ioi
    hw_meas hw_nonneg (isOpen_analyticAt ℂ F) (fun r hr ↦ hF r hr)
    (fun _ hz ↦ hz) hconv heq hσ
  refine ⟨hint, heq_σ, ?_, ?_⟩
  · have h := congrArg Complex.im heq_σ
    simpa [ofReal_im] using h.symm
  · have h := congrArg Complex.re heq_σ
    rw [ofReal_re] at h
    rw [← h]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hw_nonneg] with v hv
    exact mul_nonneg (Real.exp_pos _).le hv

private lemma natFloor_exp_eq_of_mem_Ico {n : ℕ} {v : ℝ}
    (hv : v ∈ Set.Ico (Real.log (n + 1 : ℝ)) (Real.log (n + 2 : ℝ))) :
    ⌊Real.exp v⌋₊ = n + 1 := by
  refine (Nat.floor_eq_iff (Real.exp_pos v).le).mpr ⟨?_, ?_⟩
  · have h1 : (n : ℝ) + 1 ≤ Real.exp v := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < n + 1)]
      exact Real.exp_le_exp.mpr hv.1
    simpa [Nat.cast_add, Nat.cast_one] using h1
  · have h2 : Real.exp v < (n : ℝ) + 2 := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < n + 2)]
      exact Real.exp_lt_exp.mpr hv.2
    push_cast; linarith

private lemma iUnion_Ico_log_eq_Ici :
    (⋃ n : ℕ, Set.Ico (Real.log (n + 1 : ℝ)) (Real.log (n + 2 : ℝ))) =
      Set.Ici (0 : ℝ) := by
  ext v; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
  constructor
  · rintro ⟨n, hn1, _⟩
    exact (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)).trans hn1
  · intro hv
    have hfl : 1 ≤ ⌊Real.exp v⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp hv)
    refine ⟨⌊Real.exp v⌋₊ - 1, ?_, ?_⟩
    · rw [show ((⌊Real.exp v⌋₊ - 1 : ℕ) : ℝ) + 1 = (⌊Real.exp v⌋₊ : ℝ) by
        rw [Nat.cast_sub hfl, Nat.cast_one]; ring]
      exact (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero (by omega))).mpr
        (Nat.floor_le (Real.exp_pos v).le)
    · rw [show ((⌊Real.exp v⌋₊ - 1 : ℕ) : ℝ) + 2 = (⌊Real.exp v⌋₊ : ℝ) + 1 by
        rw [Nat.cast_sub hfl, Nat.cast_one]; ring]
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (Nat.lt_floor_add_one (Real.exp v))

private lemma pairwiseDisjoint_Ico_log :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      Set.Ico (Real.log (n + 1 : ℝ)) (Real.log (n + 2 : ℝ))) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_left.mpr fun v hvi hvj ↦ ?_
  have hle : Real.log (i + 2 : ℝ) ≤ Real.log (j + 1 : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : i + 2 ≤ j + 1))
  linarith [hvi.2, hvj.1]

private lemma sum_by_parts_dirichlet (a : ℕ → ℝ) (z : ℂ) (N : ℕ) :
    ∑ n ∈ range N, (∑ k ∈ Icc 1 (n + 1), (a k : ℂ)) *
        ((n + 1 : ℂ) ^ (-z) - (n + 2 : ℂ) ^ (-z)) =
      (∑ k ∈ Icc 1 N, (a k : ℂ) * (k : ℂ) ^ (-z)) -
        (∑ k ∈ Icc 1 N, (a k : ℂ)) * (N + 1 : ℂ) ^ (-z) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have hS1 : (∑ k ∈ Icc 1 (N + 1), (a k : ℂ)) =
        (∑ k ∈ Icc 1 N, (a k : ℂ)) + (a (N + 1) : ℂ) := by
      rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hS2 : (∑ k ∈ Icc 1 (N + 1), (a k : ℂ) * (k : ℂ) ^ (-z)) =
        (∑ k ∈ Icc 1 N, (a k : ℂ) * (k : ℂ) ^ (-z)) +
          (a (N + 1) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-z) := by
      rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    rw [hS1, hS2, show ((N : ℂ) + 2) = ((N + 1 : ℕ) + 1 : ℂ) by push_cast; ring,
      ← show ((N : ℂ) + 1) = ((N + 1 : ℕ) : ℂ) by push_cast; rfl]
    ring

private lemma cexp_neg_ofReal_mul (s v : ℝ) :
    cexp (-(s : ℂ) * v) = (Real.exp (-s * v) : ℂ) := by
  rw [← ofReal_neg, ← ofReal_mul, ofReal_exp]

private lemma integrableOn_step_exp_neg_mul {a : ℕ → ℝ} {C B ω₀ lam : ℝ}
    (hω₀ : 0 ≤ ω₀) (hlam : ω₀ < lam)
    (hbound : ∀ N : ℕ, |∑ n ∈ Icc 1 N, a n| ≤ B * (N : ℝ) ^ ω₀) :
    IntegrableOn
      (fun v : ℝ ↦ Real.exp (-lam * v) * ((∑ n ∈ Icc 1 ⌊Real.exp v⌋₊, a n) + C))
      (Set.Ici 0) := by
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Icc 1 N, a n
  have hB0 : 0 ≤ B := by
    have h := hbound 1
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  have hS_meas : Measurable (fun v : ℝ ↦ S ⌊Real.exp v⌋₊) :=
    (Measurable.of_discrete (f := S)).comp
      ((Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp Real.continuous_exp.measurable)
  rw [integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)]
  refine MeasureTheory.Integrable.mono'
    ((integrableOn_exp_mul_Ioi (by linarith : ω₀ - lam < 0) 0).const_mul (B + |C|))
    ((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).mul (hS_meas.add_const C)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  have hexp_ge1 : 1 ≤ Real.exp v := Real.one_le_exp hv.le
  have hpow_ge1 : 1 ≤ Real.exp (ω₀ * v) := Real.one_le_exp (mul_nonneg hω₀ hv.le)
  have hfl_le : (⌊Real.exp v⌋₊ : ℝ) ^ ω₀ ≤ Real.exp (ω₀ * v) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos v).le) hω₀
    rwa [← Real.exp_mul, mul_comm v ω₀] at h1
  have hS_bd : |S ⌊Real.exp v⌋₊ + C| ≤ (B + |C|) * Real.exp (ω₀ * v) := by
    have h1 : |S ⌊Real.exp v⌋₊| ≤ B * Real.exp (ω₀ * v) :=
      (hbound ⌊Real.exp v⌋₊).trans (mul_le_mul_of_nonneg_left hfl_le hB0)
    have h2 := (abs_add_le (S ⌊Real.exp v⌋₊) C).trans (add_le_add h1 le_rfl)
    nlinarith [abs_nonneg C, hpow_ge1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-lam * v) * |S ⌊Real.exp v⌋₊ + C|
        ≤ Real.exp (-lam * v) * ((B + |C|) * Real.exp (ω₀ * v)) :=
      mul_le_mul_of_nonneg_left hS_bd (Real.exp_pos _).le
    _ = (B + |C|) * Real.exp ((ω₀ - lam) * v) := by
      rw [mul_left_comm, ← Real.exp_add]; ring_nf

private lemma laplace_step_eq_of_tendsto {a : ℕ → ℝ} {C B ω₀ lam : ℝ} {L : ℂ}
    (hω₀ : 0 ≤ ω₀) (hlam_pos : 0 < lam) (hlam : ω₀ < lam)
    (hbound : ∀ N : ℕ, |∑ n ∈ Icc 1 N, a n| ≤ B * (N : ℝ) ^ ω₀)
    (hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, (a n : ℂ) * (n : ℂ) ^ (-(lam : ℂ)))
      atTop (𝓝 L)) :
    ((∫ v in Set.Ici (0 : ℝ),
        Real.exp (-lam * v) * ((∑ n ∈ Icc 1 ⌊Real.exp v⌋₊, a n) + C) : ℝ) : ℂ) =
      (lam : ℂ)⁻¹ * (L + C) := by
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Icc 1 N, a n
  have hB0 : 0 ≤ B := by
    have h := hbound 1
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  have hz0 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam_pos.ne'
  have hint_real := integrableOn_step_exp_neg_mul (C := C) hω₀ hlam hbound
  have hof :
      ((∫ v in Set.Ici (0 : ℝ), Real.exp (-lam * v) * (S ⌊Real.exp v⌋₊ + C) : ℝ) : ℂ) =
        ∫ v in Set.Ioi (0 : ℝ), ((S ⌊Real.exp v⌋₊ + C : ℝ) : ℂ) * cexp (-(lam : ℂ) * v) := by
    rw [integral_Ici_eq_integral_Ioi]
    refine (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun v ↦ Real.exp (-lam * v) * (S ⌊Real.exp v⌋₊ + C))).symm.trans ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [cexp_neg_ofReal_mul, ← ofReal_mul, mul_comm]; rfl
  rw [hof]
  have hint_C : IntegrableOn (fun v : ℝ ↦ (C : ℂ) * cexp (-(lam : ℂ) * v)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -(lam : ℂ)) (by simpa using hlam_pos) 0).const_mul
      (C : ℂ)
  have hint_w :
      IntegrableOn (fun v : ℝ ↦ ((S ⌊Real.exp v⌋₊ + C : ℝ) : ℂ) * cexp (-(lam : ℂ) * v))
        (Set.Ioi 0) := by
    refine ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp hint_real).ofReal.congr_fun
      (fun v _ ↦ ?_) measurableSet_Ioi
    dsimp only [Function.comp_def, S]
    rw [cexp_neg_ofReal_mul, ← ofReal_mul, mul_comm]; rfl
  have hint_S : IntegrableOn (fun v : ℝ ↦ (S ⌊Real.exp v⌋₊ : ℂ) * cexp (-(lam : ℂ) * v))
      (Set.Ioi 0) :=
    (hint_w.sub hint_C).congr_fun (fun v _ ↦ by dsimp only [Pi.sub_apply]; push_cast; ring)
      measurableSet_Ioi
  have hsplit : ∫ v in Set.Ioi (0 : ℝ),
        ((S ⌊Real.exp v⌋₊ + C : ℝ) : ℂ) * cexp (-(lam : ℂ) * v) =
      (∫ v in Set.Ioi (0 : ℝ), (S ⌊Real.exp v⌋₊ : ℂ) * cexp (-(lam : ℂ) * v)) +
        ∫ v in Set.Ioi (0 : ℝ), (C : ℂ) * cexp (-(lam : ℂ) * v) := by
    rw [← integral_add hint_S hint_C]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by push_cast; ring
  have hC_val : ∫ v in Set.Ioi (0 : ℝ), (C : ℂ) * cexp (-(lam : ℂ) * v) = (lam : ℂ)⁻¹ * C := by
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simpa using hlam_pos) 0]
    simp [div_eq_mul_inv, mul_comm]
  have hS_hasSum : HasSum (fun n : ℕ ↦
        ∫ v in Set.Ico (Real.log (n + 1 : ℝ)) (Real.log (n + 2 : ℝ)),
          (S ⌊Real.exp v⌋₊ : ℂ) * cexp (-(lam : ℂ) * v))
      (∫ v in Set.Ioi (0 : ℝ), (S ⌊Real.exp v⌋₊ : ℂ) * cexp (-(lam : ℂ) * v)) := by
    rw [← integral_Ici_eq_integral_Ioi, ← iUnion_Ico_log_eq_Ici]
    exact hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_log
      (by rwa [iUnion_Ico_log_eq_Ici, integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)])
  have hlog : ∀ m : ℕ, m ≠ 0 →
      cexp (-(lam : ℂ) * (Real.log (m : ℝ) : ℂ)) = (m : ℂ) ^ (-(lam : ℂ)) :=
    fun m hm ↦ by
      rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm)]
      congr 1; rw [← ofReal_natCast m, ← ofReal_log (by positivity), mul_comm]
  have hterm_eq : ∀ n : ℕ,
      ∫ v in Set.Ico (Real.log (n + 1 : ℝ)) (Real.log (n + 2 : ℝ)),
          (S ⌊Real.exp v⌋₊ : ℂ) * cexp (-(lam : ℂ) * v) =
        (lam : ℂ)⁻¹ * ((S (n + 1) : ℂ) *
          ((n + 1 : ℂ) ^ (-(lam : ℂ)) - (n + 2 : ℂ) ^ (-(lam : ℂ)))) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ico
        (g := fun v : ℝ ↦ (S (n + 1) : ℂ) * cexp (-(lam : ℂ) * v)) (fun v hv ↦ by
          dsimp only; rw [natFloor_exp_eq_of_mem_Ico hv]),
      integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (Real.log_le_log (by positivity) (by linarith)),
      intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (c := -(lam : ℂ)) (neg_ne_zero.mpr hz0)]
    have h1 := hlog (n + 1) (Nat.succ_ne_zero n)
    have h2 := hlog (n + 2) (by omega)
    push_cast at h1 h2; rw [h1, h2]; field_simp [hz0]; ring
  have hS_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N,
        (lam : ℂ)⁻¹ * ((S (n + 1) : ℂ) *
          ((n + 1 : ℂ) ^ (-(lam : ℂ)) - (n + 2 : ℂ) ^ (-(lam : ℂ))))) atTop
      (𝓝 (∫ v in Set.Ioi (0 : ℝ), (S ⌊Real.exp v⌋₊ : ℂ) * cexp (-(lam : ℂ) * v))) :=
    hS_hasSum.tendsto_sum_nat.congr fun N ↦ sum_congr rfl fun n _ ↦ hterm_eq n
  have hrem_tend :
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Icc 1 N, (a k : ℂ)) * (N + 1 : ℂ) ^ (-(lam : ℂ)))
        atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun N : ℕ ↦ B * ((N : ℝ) + 1) ^ (ω₀ - lam)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < lam - ω₀)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        (fun N ↦ by dsimp only [Function.comp_def]; rw [neg_sub]) |>.const_mul B
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h0
    have hnorm_pow : ‖(N + 1 : ℂ) ^ (-(lam : ℂ))‖ = ((N : ℝ) + 1) ^ (-lam) := by
      rw [← ofReal_natCast N, ← ofReal_one, ← ofReal_add,
        norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp
    have hsum_cast : (∑ k ∈ Icc 1 N, (a k : ℂ)) = (S N : ℂ) := by
      simp [S, Complex.ofReal_sum]
    rw [norm_mul, hsum_cast, Complex.norm_real, Real.norm_eq_abs, hnorm_pow]
    have hpow_le : (N : ℝ) ^ ω₀ ≤ ((N : ℝ) + 1) ^ ω₀ :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (le_add_of_nonneg_right zero_le_one) hω₀
    calc
      |S N| * ((N : ℝ) + 1) ^ (-lam)
          ≤ (B * ((N : ℝ) + 1) ^ ω₀) * ((N : ℝ) + 1) ^ (-lam) :=
        mul_le_mul_of_nonneg_right ((hbound N).trans (mul_le_mul_of_nonneg_left hpow_le hB0))
          (Real.rpow_nonneg (by positivity) _)
      _ = B * ((N : ℝ) + 1) ^ (ω₀ - lam) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity), sub_eq_add_neg]
  have hS_tend2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N,
        (lam : ℂ)⁻¹ * ((S (n + 1) : ℂ) *
          ((n + 1 : ℂ) ^ (-(lam : ℂ)) - (n + 2 : ℂ) ^ (-(lam : ℂ)))))
      atTop (𝓝 ((lam : ℂ)⁻¹ * L)) := by
    have h := (tendsto_const_nhds (x := (lam : ℂ)⁻¹)).mul (hlim.sub hrem_tend)
    rw [sub_zero] at h
    refine h.congr fun N ↦ ?_
    rw [← mul_sum]
    congr 1
    simpa [S, Complex.ofReal_sum] using (sum_by_parts_dirichlet a (lam : ℂ) N).symm
  rw [hsplit, tendsto_nhds_unique hS_tend hS_tend2, hC_val]; ring

/-- **Landau's oscillation theorem for Dirichlet partial sums**: let $a : \mathbb{N} \to
\mathbb{R}$ have polynomially bounded partial sums $\bigl|\sum_{n=1}^N a_n\bigr| \le B N^{\omega_0}$
($\omega_0 \ge 0$), and suppose $F : \mathbb{C} \to \mathbb{C}$ is complex analytic at every real
$\sigma > \sigma_0$ ($\sigma_0 \ge 0$) and satisfies $\sum_{n=1}^N a_n n^{-\lambda} \to
F(\lambda)$ as $N \to \infty$ for all real $\lambda > \max(\omega_0, \sigma_0)$. If
$\mathrm{Re}\,F(\sigma)$ is unbounded below on $(\sigma_0, \infty)$, then the partial sums
$\sum_{n=1}^N a_n$ cannot be eventually nonnegative. -/
theorem not_eventually_nonneg_sum_of_analyticAt_Ioi
    {a : ℕ → ℝ} {σ₀ ω₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hω₀ : 0 ≤ ω₀)
    (hbound : ∃ B : ℝ, ∀ N : ℕ, |∑ n ∈ Icc 1 N, a n| ≤ B * (N : ℝ) ^ ω₀)
    {F : ℂ → ℂ} (hF : ∀ σ : ℝ, σ₀ < σ → AnalyticAt ℂ F σ)
    (hlim : ∀ lam : ℝ, max ω₀ σ₀ < lam →
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, (a n : ℂ) * (n : ℂ) ^ (-(lam : ℂ)))
        atTop (𝓝 (F lam)))
    (hunbdd : ∀ C : ℝ, ∃ σ : ℝ, σ₀ < σ ∧ (F σ).re + C < 0) :
    ¬ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 ≤ ∑ n ∈ Icc 1 N, a n := by
  rintro ⟨N₀, hN₀⟩
  obtain ⟨B, hB⟩ := hbound
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Icc 1 N, a n
  set C : ℝ := 1 + ∑ n ∈ range N₀, |S n|
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ n ∈ range N₀, |S n| := sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hS_nonneg : ∀ N : ℕ, 0 ≤ S N + C := fun N ↦ by
    by_cases hN : N₀ ≤ N
    · exact add_nonneg (hN₀ N hN) hC_pos.le
    · have hle := single_le_sum (f := fun n ↦ |S n|) (fun _ _ ↦ abs_nonneg _)
        (mem_range.mpr (not_le.mp hN))
      linarith [neg_abs_le (S N)]
  set w : ℝ → ℝ := fun v ↦ S ⌊Real.exp v⌋₊ + C
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ici 0)) :=
    ((Measurable.of_discrete (f := S)).comp
      ((Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
        Real.continuous_exp.measurable) |>.add_const C).aestronglyMeasurable
  have hw_nonneg : ∀ᵐ v ∂(volume.restrict (Set.Ici (0 : ℝ))), 0 ≤ w v :=
    ae_of_all _ fun _ ↦ hS_nonneg _
  set G : ℂ → ℂ := fun z ↦ z⁻¹ * (F z + C)
  have hG : ∀ σ : ℝ, σ₀ < σ → AnalyticAt ℂ G σ := fun σ hσ ↦
    (analyticAt_id.inv (ofReal_ne_zero.mpr (lt_of_le_of_lt hσ₀ hσ).ne')).mul
      ((hF σ hσ).add analyticAt_const)
  have hconv : ∀ lam : ℝ, max ω₀ σ₀ < lam →
      IntegrableOn (fun v : ℝ ↦ Real.exp (-lam * v) * w v) (Set.Ici 0) :=
    fun lam hlam ↦ integrableOn_step_exp_neg_mul hω₀ (lt_of_le_of_lt (le_max_left _ _) hlam) hB
  have heq : ∀ lam : ℝ, max ω₀ σ₀ < lam →
      ((∫ v in Set.Ici 0, Real.exp (-lam * v) * w v : ℝ) : ℂ) = G lam := fun lam hlam ↦
    laplace_step_eq_of_tendsto hω₀ (lt_of_le_of_lt hσ₀ (lt_of_le_of_lt (le_max_right _ _) hlam))
      (lt_of_le_of_lt (le_max_left _ _) hlam) hB (hlim lam hlam)
  obtain ⟨σ, hσ, hneg⟩ := hunbdd C
  have hGσ_nonneg := (integrableOn_exp_neg_mul_of_analyticAt_Ioi hw_meas hw_nonneg hG hconv heq
    hσ).2.2.2
  have hGσ_re : (G σ).re = σ⁻¹ * ((F σ).re + C) := by
    simp only [G, show ((σ : ℂ)⁻¹) = ((σ⁻¹ : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, add_re,
      ofReal_re]
  rw [hGσ_re] at hGσ_nonneg
  have hFσ_nonneg := nonneg_of_mul_nonneg_right hGσ_nonneg (inv_pos.mpr (lt_of_le_of_lt hσ₀ hσ))
  linarith

/-- Specialization of `not_eventually_nonneg_sum_of_analyticAt_Ioi` when
$\mathrm{Re}\,F(\sigma) \to -\infty$ as $\sigma \to \sigma_0^+$. -/
theorem not_eventually_nonneg_sum_of_tendsto_atBot
    {a : ℕ → ℝ} {σ₀ ω₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hω₀ : 0 ≤ ω₀)
    (hbound : ∃ B : ℝ, ∀ N : ℕ, |∑ n ∈ Icc 1 N, a n| ≤ B * (N : ℝ) ^ ω₀)
    {F : ℂ → ℂ} (hF : ∀ σ : ℝ, σ₀ < σ → AnalyticAt ℂ F σ)
    (hlim : ∀ lam : ℝ, max ω₀ σ₀ < lam →
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, (a n : ℂ) * (n : ℂ) ^ (-(lam : ℂ)))
        atTop (𝓝 (F lam)))
    (htend : Tendsto (fun σ : ℝ ↦ (F σ).re) (𝓝[>] σ₀) atBot) :
    ¬ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 ≤ ∑ n ∈ Icc 1 N, a n := by
  refine not_eventually_nonneg_sum_of_analyticAt_Ioi hσ₀ hω₀ hbound hF hlim fun C ↦ ?_
  exact ((htend.eventually (eventually_lt_atBot (-C))).and self_mem_nhdsWithin).exists.imp
    fun _ ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩

end LandauPositivity

section LiouvilleDirichletSums

open Complex Filter Finset
open scoped Topology

private lemma one_add_two_mul_ne_one_of_re_pos {z : ℂ} (hz : 0 < z.re) : 1 + 2 * z ≠ 1 := by
  intro h
  have hre : 1 + 2 * z.re = 1 := by simpa using congrArg Complex.re h
  linarith

private lemma analyticAt_riemannZeta_one_add_two_mul {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (fun w : ℂ ↦ riemannZeta (1 + 2 * w)) z :=
  AnalyticAt.comp (g := riemannZeta) (f := fun w : ℂ ↦ 1 + 2 * w)
    (analyticOn_riemannZeta (1 + 2 * z) (one_add_two_mul_ne_one_of_re_pos hz)) (by fun_prop)

private lemma analyticAt_one_sub_two_cpow_half_sub (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ 1 - (2 : ℂ) ^ (1 / 2 - w)) z := by
  refine analyticAt_const.sub ?_
  have hexp : (fun w : ℂ ↦ (2 : ℂ) ^ (1 / 2 - w)) =
      fun w : ℂ ↦ Complex.exp (Complex.log 2 * (1 / 2 - w)) := by
    ext w; rw [cpow_def_of_ne_zero two_ne_zero]
  rw [hexp]; fun_prop

/-- Away from the removable singularity at $\sigma = 1 / 2$, the ratio
$z \mapsto \zeta(1 + 2z)/\zeta(1/2 + z)$ is complex analytic at every real $\sigma > 0$. -/
theorem analyticAt_liouvilleRatio_ofReal {σ : ℝ} (hσ : 0 < σ) (hσ_ne : σ ≠ 1 / 2) :
    AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (1 + 2 * z) / riemannZeta (1 / 2 + z)) σ := by
  have hnum := analyticAt_riemannZeta_one_add_two_mul (z := (σ : ℂ)) (by simpa using hσ)
  have hhalf_ne : (1 / 2 : ℂ) + (σ : ℂ) ≠ 1 := fun h ↦ by
    have hre : 1 / 2 + σ = 1 := by simpa using congrArg Complex.re h
    exact hσ_ne (by linarith)
  have hden := AnalyticAt.comp (g := riemannZeta) (f := fun z : ℂ ↦ 1 / 2 + z)
    (analyticOn_riemannZeta (1 / 2 + (σ : ℂ)) hhalf_ne) (by fun_prop)
  have hden_ne : riemannZeta (1 / 2 + (σ : ℂ)) ≠ 0 := by
    rw [show (1 / 2 : ℂ) + (σ : ℂ) = ((1 / 2 + σ : ℝ) : ℂ) by push_cast; rfl]
    rcases lt_or_gt_of_ne hσ_ne with hlt | hgt
    · exact riemannZeta_ne_zero_of_Ioo (by linarith) (by linarith)
    · exact riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  exact hnum.div hden hden_ne

/-- At $\sigma = 1 / 2$, the unregularized quotient
$z \mapsto \zeta(1 + 2z)/\zeta(1/2 + z)$ is not complex analytic because Mathlib's totalized
value $\zeta(1) \neq 0$ differs from the punctured limit $0$. -/
theorem not_analyticAt_liouvilleRatio_half :
    ¬ AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (1 + 2 * z) / riemannZeta (1 / 2 + z))
      (1 / 2 : ℝ) := by
  intro hA
  have hcont : Tendsto (fun z : ℂ ↦ riemannZeta (1 + 2 * z) / riemannZeta (1 / 2 + z))
      (𝓝[≠] (1 / 2 : ℂ))
      (𝓝 (riemannZeta (1 + 2 * (1 / 2 : ℂ)) / riemannZeta (1 / 2 + (1 / 2 : ℂ)))) :=
    (by simpa using hA.continuousAt : ContinuousAt
      (fun z : ℂ ↦ riemannZeta (1 + 2 * z) / riemannZeta (1 / 2 + z))
      (1 / 2 : ℂ)).tendsto.mono_left nhdsWithin_le_nhds
  have hinv :
      Tendsto (fun z : ℂ ↦ (riemannZeta (1 / 2 + z))⁻¹) (𝓝[≠] (1 / 2 : ℂ)) (𝓝 0) := by
    have hshift :
        Tendsto (fun z : ℂ ↦ (1 / 2 : ℂ) + z) (𝓝[≠] (1 / 2 : ℂ)) (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have h0 := ((by fun_prop : Continuous (fun z : ℂ ↦ (1 / 2 : ℂ) + z)).tendsto
          (1 / 2 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ({(1 / 2 : ℂ)}ᶜ : Set ℂ)))
        rwa [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num] at h0,
        by filter_upwards [self_mem_nhdsWithin] with z hz heq
           exact hz (Set.mem_singleton_iff.mpr
             (by linear_combination Set.mem_singleton_iff.mp heq))⟩
    have hsub : Tendsto (fun z : ℂ ↦ z - 1 / 2) (𝓝[≠] (1 / 2 : ℂ)) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous (fun z : ℂ ↦ z - (1 / 2 : ℂ))).tendsto
        (1 / 2 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ({(1 / 2 : ℂ)}ᶜ : Set ℂ)))
    have hdiv := hsub.div (riemannZeta_residue_one.comp hshift) one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1 / 2)
    have hsub_ne : (1 / 2 : ℂ) + z - 1 ≠ 0 := fun h0 ↦ hz (by linear_combination h0)
    dsimp only [Function.comp_def, Pi.div_apply]
    by_cases hζ : riemannZeta (1 / 2 + z) = 0
    · rw [hζ, inv_zero, mul_zero, div_zero]
    · have hz2 : z * 2 - 1 ≠ 0 := fun h0 ↦ hz (by linear_combination h0 / 2)
      rw [show (1 / 2 : ℂ) + z - 1 = z - 1 / 2 by ring]; field_simp [hsub_ne, hz2, hζ]
  have hnum : Tendsto (fun z : ℂ ↦ riemannZeta (1 + 2 * z))
      (𝓝[≠] (1 / 2 : ℂ)) (𝓝 (riemannZeta 2)) := by
    have h0 := (analyticAt_riemannZeta_one_add_two_mul
      (z := (1 / 2 : ℂ)) (by norm_num)).differentiableAt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({(1 / 2 : ℂ)}ᶜ : Set ℂ)))
    rwa [show (1 : ℂ) + 2 * (1 / 2 : ℂ) = 2 by norm_num] at h0
  have hlim : Tendsto (fun z : ℂ ↦ riemannZeta (1 + 2 * z) / riemannZeta (1 / 2 + z))
      (𝓝[≠] (1 / 2 : ℂ)) (𝓝 0) := by
    simpa [div_eq_mul_inv] using hnum.mul hinv
  have h0 : riemannZeta (1 + 2 * (1 / 2 : ℂ)) / riemannZeta (1 / 2 + (1 / 2 : ℂ)) = 0 :=
    tendsto_nhds_unique hcont hlim
  rw [show (1 : ℂ) + 2 * (1 / 2 : ℂ) = 2 by norm_num,
    show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by norm_num, div_eq_zero_iff] at h0
  rcases h0 with h2 | h1
  · exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) h2
  · exact riemannZeta_one_ne_zero h1

/-- Using $\eta(1/2 + z) = (1 - 2^{1/2 - z})\zeta(1/2 + z)$, the regularized ratio
$z \mapsto \zeta(1 + 2z)(1 - 2^{1/2 - z}) / \eta(1/2 + z)$ extends analytically across
$\sigma = 1 / 2$ to every positive real $\sigma > 0$. -/
theorem analyticAt_liouvilleRatioEta_ofReal {σ : ℝ} (hσ : 0 < σ) :
    AnalyticAt ℂ
      (fun z : ℂ ↦ riemannZeta (1 + 2 * z) * (1 - (2 : ℂ) ^ (1 / 2 - z)) /
        dirichletEta (1 / 2 + z)) σ := by
  have hnum := analyticAt_riemannZeta_one_add_two_mul (z := (σ : ℂ)) (by simpa using hσ)
  have hden := (analyticAt_dirichletEta (1 / 2 + (σ : ℂ))).comp (by fun_prop)
  have hden_ne : dirichletEta (1 / 2 + (σ : ℂ)) ≠ 0 := by
    rw [show (1 / 2 : ℂ) + (σ : ℂ) = ((1 / 2 + σ : ℝ) : ℂ) by push_cast; rfl]
    intro h0
    have hpos := dirichletEta_ofReal_re_pos (by linarith : (0 : ℝ) < 1 / 2 + σ)
    rw [h0, zero_re] at hpos; exact lt_irrefl 0 hpos
  exact (hnum.mul (analyticAt_one_sub_two_cpow_half_sub (σ : ℂ))).div hden hden_ne

/-- Small-$t$ residue limit of the Liouville Dirichlet quotient:
$2 t\,\zeta(1 + 2t) / \zeta(1/2 + t) \to \zeta(1/2)^{-1}$ as $t \to 0^+$. -/
theorem tendsto_two_mul_riemannZeta_div_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦
        2 * (t : ℂ) * (riemannZeta (1 + 2 * t) / riemannZeta (1 / 2 + t)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (riemannZeta (1 / 2 : ℂ))⁻¹) := by
  have h1 :
      Tendsto (fun t : ℝ ↦ 1 + 2 * (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ (1 : ℂ) + 2 * (t : ℂ)) := by fun_prop
      simpa using (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht heq
      have hre : 1 + 2 * t = 1 := by simpa using congrArg Complex.re heq
      have ht0 : (0 : ℝ) < t := ht
      linarith
  have hhalf : Tendsto (fun t : ℝ ↦ (riemannZeta (1 / 2 + (t : ℂ)))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (riemannZeta (1 / 2 : ℂ))⁻¹) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ (riemannZeta (1 / 2 + z))⁻¹) 0 := by
      refine ContinuousAt.inv₀ ?_ (by simpa using riemannZeta_half_ne_zero)
      exact ((differentiableAt_riemannZeta (by norm_num : (1 / 2 : ℂ) + 0 ≠ 1)).comp 0
        (differentiableAt_id.const_add (1 / 2 : ℂ))).continuousAt
    have hcomp : ContinuousAt (fun t : ℝ ↦ (riemannZeta (1 / 2 + (t : ℂ)))⁻¹) (0 : ℝ) :=
      ContinuousAt.comp (g := fun z : ℂ ↦ (riemannZeta (1 / 2 + z))⁻¹)
        (f := Complex.ofReal) (x := (0 : ℝ)) (by simpa using hcont) continuous_ofReal.continuousAt
    simpa using hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hprod := (riemannZeta_residue_one.comp h1).mul hhalf
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  dsimp only [Function.comp_def]
  ring

private lemma liouvilleRatioEta_eq_of_one_sub_ne_zero {z : ℂ}
    (hz : 1 - (2 : ℂ) ^ (1 / 2 - z) ≠ 0) :
    riemannZeta (1 + 2 * z) * (1 - (2 : ℂ) ^ (1 / 2 - z)) / dirichletEta (1 / 2 + z) =
      riemannZeta (1 + 2 * z) / riemannZeta (1 / 2 + z) := by
  have hne : (1 / 2 : ℂ) + z ≠ 1 := fun h ↦ hz (by
    rw [show (1 / 2 : ℂ) - z = 0 by linear_combination -h, cpow_zero, sub_self])
  rw [dirichletEta_eq_of_ne_one hne, show (1 : ℂ) - (1 / 2 + z) = 1 / 2 - z by ring,
    mul_comm (1 - (2 : ℂ) ^ (1 / 2 - z)) (riemannZeta (1 / 2 + z))]
  exact mul_div_mul_right (riemannZeta (1 + 2 * z)) (riemannZeta (1 / 2 + z)) hz

private lemma one_sub_two_cpow_half_sub_ne_zero {z : ℂ} (hz : z.re ≠ 1 / 2) :
    1 - (2 : ℂ) ^ (1 / 2 - z) ≠ 0 := by
  rw [show (1 / 2 : ℂ) - z = 1 - (1 / 2 + z) by ring]
  refine one_sub_two_cpow_ne_zero_of_re_ne_one fun h ↦ hz ?_
  have hre : 1 / 2 + z.re = 1 := by simpa using h
  linarith

private lemma abs_sum_liouville_div_sqrt_le (N : ℕ) :
    |∑ n ∈ Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / Real.sqrt n| ≤
      1 * (N : ℝ) ^ (1 : ℝ) := by
  rw [one_mul, Real.rpow_one]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ n ∈ Icc 1 N, |(ArithmeticFunction.liouville n : ℝ) / Real.sqrt n|
        ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun n hn ↦ by
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hsq : 1 ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
      have hli : |(ArithmeticFunction.liouville n : ℝ)| = 1 := by
        rw [ArithmeticFunction.liouville_apply (by omega)]; norm_cast; simp [abs_pow]
      rw [abs_div, hli, abs_of_pos (lt_of_lt_of_le zero_lt_one hsq)]
      exact div_le_one_of_le₀ hsq (by positivity)
    _ = N := by simp [Nat.card_Icc]

/-- Unconditional refutation of eventual nonnegativity for Liouville partial sums: there is no
$N_0 \in \mathbb{N}$ such that $\sum_{1 \le n \le N} \lambda(n) / \sqrt{n} \ge 0$ for all
$N \ge N_0$. -/
theorem not_eventually_nonneg_sum_liouville_div_sqrt :
    ¬ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      0 ≤ ∑ n ∈ Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / Real.sqrt n := by
  let a : ℕ → ℝ := fun n ↦ (ArithmeticFunction.liouville n : ℝ) / Real.sqrt n
  let F : ℂ → ℂ := fun z ↦
    riemannZeta (1 + 2 * z) * (1 - (2 : ℂ) ^ (1 / 2 - z)) / dirichletEta (1 / 2 + z)
  have hlim : ∀ lam : ℝ, max (1 : ℝ) 0 < lam →
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, (a n : ℂ) * (n : ℂ) ^ (-(lam : ℂ)))
        atTop (𝓝 (F lam)) := by
    intro lam hlam
    have hlam1 : 1 < lam := by simpa using hlam
    have hre_half : 1 < ((1 / 2 : ℂ) + lam).re := by
      simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, ofReal_re]; linarith
    have hL_sum := ArithmeticFunction.LSeriesSummable_liouville_iff.mpr hre_half
    have hLval : LSeries (fun n ↦ (ArithmeticFunction.liouville n : ℂ)) (1 / 2 + lam) = F lam := by
      rw [ArithmeticFunction.LSeries_liouville hre_half,
        show 2 * ((1 / 2 : ℂ) + lam) = 1 + 2 * (lam : ℂ) by ring]
      exact (liouvilleRatioEta_eq_of_one_sub_ne_zero
        (one_sub_two_cpow_half_sub_ne_zero (by simp; linarith))).symm
    rw [← hLval]
    refine ((tendsto_add_atTop_iff_nat 1).mpr hL_sum.hasSum.tendsto_sum_nat).congr fun N ↦ ?_
    rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
      sum_insert (by simp), LSeries.term_zero, zero_add]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    rw [LSeries.term_of_ne_zero (by omega), cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)),
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_natCast k, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, cpow_neg]
    simp only [a, ofReal_div, ofReal_intCast]
    ring
  have htend : Tendsto (fun σ : ℝ ↦ (F σ).re) (𝓝[>] (0 : ℝ)) atBot := by
    have hprod_re : Tendsto (fun σ : ℝ ↦ (2 * (σ : ℂ) * F σ).re)
        (𝓝[>] (0 : ℝ)) (𝓝 ((riemannZeta (1 / 2 : ℂ))⁻¹).re) := by
      refine ((Complex.continuous_re.continuousAt.tendsto).comp
        tendsto_two_mul_riemannZeta_div_nhdsGT_zero).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ hσ
      dsimp only [Function.comp_def]
      congr 1
      simp only [F]
      rw [liouvilleRatioEta_eq_of_one_sub_ne_zero
        (one_sub_two_cpow_half_sub_ne_zero (by simpa using hσ.2.ne))]
    have hinv : Tendsto (fun σ : ℝ ↦ (2 * σ)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using ((by fun_prop : Continuous (fun σ : ℝ ↦ 2 * σ)).tendsto
          (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))),
        by filter_upwards [self_mem_nhdsWithin] with σ hσ using mul_pos two_pos hσ⟩)
    refine (hinv.atTop_mul_neg re_inv_riemannZeta_half_neg hprod_re).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [show (2 * (σ : ℂ) * F σ) = ((2 * σ : ℝ) : ℂ) * F σ by push_cast; rfl, re_ofReal_mul]
    field_simp [hσ.ne']
  exact not_eventually_nonneg_sum_of_tendsto_atBot (le_refl 0) zero_le_one
    ⟨1, abs_sum_liouville_div_sqrt_le⟩ (fun σ hσ ↦ analyticAt_liouvilleRatioEta_ofReal hσ)
    hlim htend

/-- Real-argument form of `not_eventually_nonneg_sum_liouville_div_sqrt`: there is no
$X_0 \in \mathbb{R}$ such that $\sum_{1 \le n \le \lfloor x \rfloor} \lambda(n)/\sqrt{n} \ge 0$
for all real $x \ge X_0$. -/
theorem not_eventually_nonneg_sum_liouville_div_sqrt_real :
    ¬ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      0 ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.liouville n : ℝ) / Real.sqrt n := by
  rintro ⟨X₀, hX₀⟩
  apply not_eventually_nonneg_sum_liouville_div_sqrt
  refine ⟨Nat.ceil (max X₀ 0), fun N hN ↦ ?_⟩
  have hle : X₀ ≤ (N : ℝ) :=
    (le_max_left X₀ 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast hN))
  simpa using hX₀ N hle

end LiouvilleDirichletSums

end PaperLib.DirichletEta
