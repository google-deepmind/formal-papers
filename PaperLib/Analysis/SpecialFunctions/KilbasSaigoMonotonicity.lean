module

public import PaperLib.Analysis.SpecialFunctions.KilbasSaigoBounds
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Limits
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Complete Monotonicity and Parameter-Shift Bounds for Kilbas–Saigo Functions

Develops the Beta-integral parameter-shift identity $l \mapsto l + m$, complete monotonicity of
$t \mapsto E_{\alpha, m, l}(-t)$ on $[0, \infty)$ for $0 < \alpha < 1$, $m > 0$, and
$l \ge m - 1/\alpha$, positivity, unit upper bounds, and the rational upper bound on
$(-\infty, 0]$ (Boudabsa–Simon 2021, Theorem 1 and Proposition 2).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Real.kilbasSaigo_add_self_eq_integral_beta`, `Real.kilbasSaigo_add_self_neg_eq_integral_beta`:
  Beta-integral parameter-shift representation relating $E_{\alpha, m, l + m}$ to
  $E_{\alpha, m, l}$.
- `Real.isContinuousCompletelyMonotoneOnIoi_kilbasSaigo_neg`: continuous complete monotonicity of
  $t \mapsto E_{\alpha, m, l}(-t)$ on $[0, \infty)$ for $0 < \alpha < 1$, $m > 0$,
  $l \ge m - 1/\alpha$.
- `Real.kilbasSaigo_neg_nonneg`, `Real.kilbasSaigo_neg_le_one_of_sub_inv_le`,
  `Real.kilbasSaigo_neg_pos_of_sub_inv_le`:
  positivity and unit upper bound on $(-\infty, 0]$ for $l \ge m - 1/\alpha$.
- `Real.kilbasSaigo_neg_le`: rational upper bound for $l > m - 1/\alpha$.

## References

* Ravshan Ashurov, Yusuf Fayziev, Muattar Khudoykulova, *Forward and Inverse Problems for
  Subdiffusion Equation with Time-Dependent Coefficients*, arXiv:2304.00998 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Real

open PaperLib.Real

/-! ### Beta-Integral Parameter-Shift Identity -/

private lemma beta_eq_gamma_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    Real.betaIntegral_eq_gamma_div ha hb]

private lemma kilbasSaigoCoeff_add_self_eq {α m l : ℝ} (hα : 0 < α) (hl : 0 < α * l + 1)
    (k : ℕ) :
    kilbasSaigoCoeff α m (l + m) k =
      (Real.Gamma (α * (l + 1) + 1) / Real.Gamma (α * l + 1)) *
        (Real.Gamma (α * ((k : ℝ) * m + l) + 1) /
          Real.Gamma (α * ((k : ℝ) * m + l + 1) + 1)) *
        kilbasSaigoCoeff α m l k := by
  have h1 := kilbasSaigoCoeff_sub_self_succ (α := α) (m := m) (l := l + m) k
  have h2 := kilbasSaigoCoeff_succ α m l k
  simp only [add_sub_cancel_right] at h1
  have hG1 : Real.Gamma (α * l + 1) ≠ 0 := (Real.Gamma_pos_of_pos hl).ne'
  have hG2 : Real.Gamma (α * (l + 1) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have heq1 : 1 + α * l = α * l + 1 := by ring
  have heq2 : 1 + α * (l + 1) = α * (l + 1) + 1 := by ring
  rw [h2] at h1
  rw [heq1, heq2] at h1
  have h3 : (Real.Gamma (α * l + 1) / Real.Gamma (α * (l + 1) + 1)) *
      kilbasSaigoCoeff α m (l + m) k =
      kilbasSaigoCoeff α m l k *
        (Real.Gamma (α * ((k : ℝ) * m + l) + 1) /
          Real.Gamma (α * ((k : ℝ) * m + l + 1) + 1)) := h1.symm
  have hG1' : Real.Gamma (l * α + 1) ≠ 0 := by
    rwa [show l * α + 1 = α * l + 1 by ring]
  calc kilbasSaigoCoeff α m (l + m) k
      = (Real.Gamma (α * (l + 1) + 1) / Real.Gamma (α * l + 1)) *
          ((Real.Gamma (α * l + 1) / Real.Gamma (α * (l + 1) + 1)) *
            kilbasSaigoCoeff α m (l + m) k) := by
          field_simp [hG1', hG2]
    _ = _ := by rw [h3]; ring

/-- Beta-integral parameter-shift identity: for $\alpha > 0$, $m > 0$, $\alpha l + 1 > 0$, and
$x \in \mathbb{R}$,
$E_{\alpha, m, l + m}(x) =
\frac{1}{\mathrm{B}(\alpha l + 1, \alpha)} \int_0^1 u^{\alpha l} (1 - u)^{\alpha - 1}
E_{\alpha, m, l}(x u^{\alpha m})\,du$. -/
theorem kilbasSaigo_add_self_eq_integral_beta {α m l : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hl : 0 < α * l + 1) (x : ℝ) :
    kilbasSaigo α m (l + m) x =
      (ProbabilityTheory.beta (α * l + 1) α)⁻¹ *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          u ^ (α * l) * (1 - u) ^ (α - 1) * kilbasSaigo α m l (x * u ^ (α * m)) := by
  have hαm : 0 < α * m := mul_pos hα hm
  have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (α * l) * (1 - u) ^ (α - 1)) (Set.Ioo (0 : ℝ) 1) := by
    have h1 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := α * l + 1) (b := α)).mpr
      ⟨hl, hα⟩
    simpa [add_sub_cancel_right] using h1
  let f : ℕ → ℝ → ℝ := fun k u ↦
    u ^ (α * l) * (1 - u) ^ (α - 1) * (kilbasSaigoCoeff α m l k * (x * u ^ (α * m)) ^ k)
  let g : ℕ → ℝ → ℝ := fun k u ↦
    (‖kilbasSaigoCoeff α m l k‖ * |x| ^ k) * (u ^ (α * l) * (1 - u) ^ (α - 1))
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro k
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hp1 : ContinuousOn (fun u : ℝ ↦ u ^ (α * l)) (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_id.rpow_const fun u hu ↦ Or.inl hu.1.ne'
    have hp2 : ContinuousOn (fun u : ℝ ↦ (1 - u) ^ (α - 1)) (Set.Ioo (0 : ℝ) 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦ Or.inl (sub_pos.mpr hu.2).ne'
    have hp3 : ContinuousOn (fun u : ℝ ↦ u ^ (α * m)) (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_id.rpow_const fun u hu ↦ Or.inl hu.1.ne'
    exact (hp1.mul hp2).mul (continuousOn_const.mul ((continuousOn_const.mul hp3).pow k))
  have hfg : ∀ k : ℕ, ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖f k u‖ ≤ g k u := by
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hup : u ^ (α * m) ≤ 1 := Real.rpow_le_one hu0.le hu1.le hαm.le
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hu0 _),
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu1) _),
      abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
    have hpow_le : (|x| * u ^ (α * m)) ^ k ≤ |x| ^ k := by
      calc (|x| * u ^ (α * m)) ^ k ≤ (|x| * 1) ^ k := by gcongr
        _ = |x| ^ k := by ring
    calc u ^ (α * l) * (1 - u) ^ (α - 1) *
          (|kilbasSaigoCoeff α m l k| * (|x| * u ^ (α * m)) ^ k)
        ≤ u ^ (α * l) * (1 - u) ^ (α - 1) * (|kilbasSaigoCoeff α m l k| * |x| ^ k) := by
          gcongr
      _ = (‖kilbasSaigoCoeff α m l k‖ * |x| ^ k) * (u ^ (α * l) * (1 - u) ^ (α - 1)) := by
          rw [Real.norm_eq_abs]; ring
  have hg_summ : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), Summable fun k : ℕ ↦ g k u :=
    Eventually.of_forall fun _ ↦
      (summable_norm_kilbasSaigo_pow (l := l) hα hm (abs_nonneg x)).mul_right _
  have hg_int : Integrable (fun u : ℝ ↦ ∑' k : ℕ, g k u) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have heq : (fun u : ℝ ↦ ∑' k : ℕ, g k u) =
        fun u : ℝ ↦ (∑' k : ℕ, ‖kilbasSaigoCoeff α m l k‖ * |x| ^ k) *
          (u ^ (α * l) * (1 - u) ^ (α - 1)) := by
      ext u; exact tsum_mul_right
    rw [heq]
    exact hbase.const_mul _
  have hsum_f : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      HasSum (fun k : ℕ ↦ f k u)
        (u ^ (α * l) * (1 - u) ^ (α - 1) * kilbasSaigo α m l (x * u ^ (α * m))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
    exact (hasSum_kilbasSaigo hα hm l (x * u ^ (α * m))).mul_left _
  have hdom := hasSum_integral_of_dominated_convergence g hf_meas hfg hg_summ hg_int hsum_f
  have hterm : ∀ k : ℕ,
      (ProbabilityTheory.beta (α * l + 1) α)⁻¹ * ∫ u in Set.Ioo (0 : ℝ) 1, f k u =
        kilbasSaigoCoeff α m (l + m) k * x ^ k := by
    intro k
    have hka : 0 < α * ((k : ℝ) * m + l) + 1 := by
      have : 0 ≤ α * ((k : ℝ) * m) := by positivity
      linarith
    have hint_k : (∫ u in Set.Ioo (0 : ℝ) 1, f k u) =
        (kilbasSaigoCoeff α m l k * x ^ k) *
          ∫ u in Set.Ioo (0 : ℝ) 1,
            u ^ ((α * ((k : ℝ) * m + l) + 1) - 1) * (1 - u) ^ (α - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp only [f]
      have hexp : α * l + α * m * (k : ℝ) = (α * ((k : ℝ) * m + l) + 1) - 1 := by ring
      calc u ^ (α * l) * (1 - u) ^ (α - 1) *
              (kilbasSaigoCoeff α m l k * (x * u ^ (α * m)) ^ k)
          = (kilbasSaigoCoeff α m l k * x ^ k) *
              ((u ^ (α * l) * (u ^ (α * m)) ^ k) * (1 - u) ^ (α - 1)) := by
              rw [mul_pow]; ring
        _ = (kilbasSaigoCoeff α m l k * x ^ k) *
              (u ^ ((α * ((k : ℝ) * m + l) + 1) - 1) * (1 - u) ^ (α - 1)) := by
              rw [← Real.rpow_natCast (u ^ (α * m)) k, ← Real.rpow_mul hu.1.le,
                ← Real.rpow_add hu.1, hexp]
    rw [hint_k, Real.betaIntegral_eq_gamma_div hka hα, beta_eq_gamma_div_of_pos hl hα]
    have hsum1 : (α * ((k : ℝ) * m + l) + 1) + α = α * ((k : ℝ) * m + l + 1) + 1 := by ring
    have hsum2 : (α * l + 1) + α = α * (l + 1) + 1 := by ring
    rw [hsum1, hsum2, kilbasSaigoCoeff_add_self_eq hα hl k]
    have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGl : Real.Gamma (α * l + 1) ≠ 0 := (Real.Gamma_pos_of_pos hl).ne'
    have hGl1 : Real.Gamma (α * (l + 1) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGk1 : Real.Gamma (α * ((k : ℝ) * m + l + 1) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hGα, hGl, hGl1, hGk1]
  rw [← hdom.tsum_eq, ← tsum_mul_left, kilbasSaigo_eq_tsum]
  exact tsum_congr fun k ↦ (hterm k).symm

/-- Beta-integral parameter-shift identity at negative argument $-t$: for $\alpha > 0$, $m > 0$,
$\alpha l + 1 > 0$, and $t \in \mathbb{R}$,
$E_{\alpha, m, l + m}(-t) =
\frac{1}{\mathrm{B}(\alpha l + 1, \alpha)} \int_0^1 u^{\alpha l} (1 - u)^{\alpha - 1}
E_{\alpha, m, l}(-t u^{\alpha m})\,du$. -/
theorem kilbasSaigo_add_self_neg_eq_integral_beta {α m l : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hl : 0 < α * l + 1) (t : ℝ) :
    kilbasSaigo α m (l + m) (-t) =
      (ProbabilityTheory.beta (α * l + 1) α)⁻¹ *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          u ^ (α * l) * (1 - u) ^ (α - 1) * kilbasSaigo α m l (-(t * u ^ (α * m))) := by
  rw [kilbasSaigo_add_self_eq_integral_beta hα hm hl (-t)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  ring_nf

/-! ### Moment-Product Representation and Complete Monotonicity -/

private noncomputable def expNegRem (n : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * (Real.exp (-y) - ∑ k ∈ Finset.range n, (-y) ^ k / (k.factorial : ℝ))

private lemma expNegRem_succ_zero (n : ℕ) : expNegRem (n + 1) 0 = 0 := by
  dsimp only [expNegRem]
  rw [neg_zero, Real.exp_zero, Finset.sum_range_succ']
  simp

private lemma hasDerivAt_expNegRem_succ (n : ℕ) (y : ℝ) :
    HasDerivAt (expNegRem (n + 1)) (expNegRem n y) y := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-y)) y := by
    simpa using (hasDerivAt_id' y).neg.exp
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (-x) ^ k / (k.factorial : ℝ))
      (-∑ k ∈ Finset.range n, (-y) ^ k / (k.factorial : ℝ)) y := by
    have h0 : HasDerivAt
        (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (-x) ^ k / (k.factorial : ℝ))
        (∑ k ∈ Finset.range (n + 1),
          ((k : ℝ) * (-y) ^ (k - 1) * (-1)) / (k.factorial : ℝ)) y :=
      HasDerivAt.fun_sum fun k _ ↦
        ((hasDerivAt_id' y).neg.pow k).div_const (k.factorial : ℝ)
    refine h0.congr_deriv ?_
    rw [Finset.sum_range_succ', ← Finset.sum_neg_distrib]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk1]
  have hdiff := (hexp.sub hsum).const_mul ((-1 : ℝ) ^ (n + 1))
  refine hdiff.congr_deriv ?_
  dsimp only [expNegRem]
  rw [pow_succ]
  ring

private lemma expNegRem_nonneg_and_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ expNegRem n y ∧ expNegRem n y ≤ y ^ n / (n.factorial : ℝ) := by
  induction n generalizing y with
  | zero =>
    dsimp only [expNegRem]
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  | succ n ih =>
    have hcont : Continuous (expNegRem (n + 1)) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_expNegRem_succ n x).continuousAt
    have hderiv_eq : deriv (expNegRem (n + 1)) = expNegRem n := by
      ext x; exact (hasDerivAt_expNegRem_succ n x).deriv
    have hmono1 : MonotoneOn (expNegRem (n + 1)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
        (fun x _ ↦ (hasDerivAt_expNegRem_succ n x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [hderiv_eq]
      exact (ih (interior_Ici (a := (0 : ℝ)) ▸ hx).le).1
    have h1 : 0 ≤ expNegRem (n + 1) y := by
      simpa [expNegRem_succ_zero n] using hmono1 (Set.mem_Ici.mpr le_rfl) hy hy
    let g : ℝ → ℝ := fun x ↦ x ^ (n + 1) / ((n + 1).factorial : ℝ) - expNegRem (n + 1) x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (x ^ n / (n.factorial : ℝ) - expNegRem n x) x := by
      intro x
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1) / ((n + 1).factorial : ℝ))
          (x ^ n / (n.factorial : ℝ)) x := by
        refine (((hasDerivAt_id' x).pow (n + 1)).div_const _).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hn1]
      exact hp.sub (hasDerivAt_expNegRem_succ n x)
    have hmono2 : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(hg_deriv x).deriv]
      have hle := (ih (interior_Ici (a := (0 : ℝ)) ▸ hx).le).2
      linarith
    have hg0 : g 0 = 0 := by simp [g, expNegRem_succ_zero]
    have h2 : 0 ≤ g y := by simpa [hg0] using hmono2 (Set.mem_Ici.mpr le_rfl) hy hy
    exact ⟨h1, sub_nonneg.mp h2⟩

private lemma abs_exp_neg_sub_sum_le (M : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |Real.exp (-y) - ∑ k ∈ Finset.range (2 * M + 1), (-y) ^ k / (k.factorial : ℝ)| ≤
      y ^ (2 * M + 1) / ((2 * M + 1).factorial : ℝ) := by
  have h := expNegRem_nonneg_and_le (2 * M + 1) hy
  have habs : |expNegRem (2 * M + 1) y| =
      |Real.exp (-y) - ∑ k ∈ Finset.range (2 * M + 1), (-y) ^ k / (k.factorial : ℝ)| := by
    dsimp only [expNegRem]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonneg h.1]
  exact h.2

private lemma laplaceTransform_tendsto_of_moments
    {μ : ℕ → Measure ℝ≥0} [∀ N, IsProbabilityMeasure (μ N)]
    {m : ℕ → ℝ} (hm_nn : ∀ k : ℕ, 0 ≤ m k)
    (hint : ∀ N k : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) (μ N))
    (hmom : ∀ k : ℕ, Tendsto (fun N ↦ ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N)) atTop (𝓝 (m k)))
    (hsumm : ∀ t : ℝ, 0 ≤ t → Summable (fun k : ℕ ↦ (m k / (k.factorial : ℝ)) * t ^ k))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N ↦ TauCeti.laplaceTransform (μ N) t) atTop
      (𝓝 (∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum_neg : Summable (fun k : ℕ ↦ (m k / (k.factorial : ℝ)) * (-t) ^ k) := by
    refine Summable.of_norm ?_
    refine (hsumm t ht).congr fun k ↦ ?_
    rw [norm_mul, norm_div, norm_pow, Real.norm_of_nonneg (hm_nn k),
      Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, abs_neg, abs_of_nonneg ht]
  have hidx : Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun M hM ↦ by omega⟩
  have htail1 : Tendsto (fun M : ℕ ↦
      ∑ k ∈ Finset.range (2 * M + 1), (m k / (k.factorial : ℝ)) * (-t) ^ k) atTop
      (𝓝 (∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k)) :=
    hsum_neg.hasSum.tendsto_sum_nat.comp hidx
  have htail2 : Tendsto (fun M : ℕ ↦
      (m (2 * M + 1) / ((2 * M + 1).factorial : ℝ)) * t ^ (2 * M + 1)) atTop (𝓝 0) :=
    (hsumm t ht).tendsto_atTop_zero.comp hidx
  rw [Metric.tendsto_atTop] at htail1 htail2
  obtain ⟨M₁, hM₁⟩ := htail1 (ε / 4) (by linarith)
  obtain ⟨M₂, hM₂⟩ := htail2 (ε / 4) (by linarith)
  let M : ℕ := max M₁ M₂
  have hM1_lt : dist (∑ k ∈ Finset.range (2 * M + 1), (m k / (k.factorial : ℝ)) * (-t) ^ k)
      (∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k) < ε / 4 := hM₁ M (le_max_left _ _)
  have hM2_lt : (m (2 * M + 1) / ((2 * M + 1).factorial : ℝ)) * t ^ (2 * M + 1) < ε / 4 := by
    have h0 := hM₂ M (le_max_right _ _)
    have hnn : 0 ≤ (m (2 * M + 1) / ((2 * M + 1).factorial : ℝ)) * t ^ (2 * M + 1) :=
      mul_nonneg (div_nonneg (hm_nn _) (Nat.cast_nonneg _)) (pow_nonneg ht _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
    exact h0
  let R : ℕ := 2 * M + 1
  have hpoly_n : ∀ n : ℕ, Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range n, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N))
      atTop (𝓝 (∑ k ∈ Finset.range n, (m k / (k.factorial : ℝ)) * (-t) ^ k)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      have hk := (hmom n).const_mul ((-t) ^ n / (n.factorial : ℝ))
      have hk' : Tendsto (fun N : ℕ ↦
          ((-t) ^ n / (n.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ n ∂(μ N))
          atTop (𝓝 ((m n / (n.factorial : ℝ)) * (-t) ^ n)) := by
        rw [show (m n / (n.factorial : ℝ)) * (-t) ^ n =
          ((-t) ^ n / (n.factorial : ℝ)) * m n by ring]
        exact hk
      exact ih.add hk'
  have hpoly := hpoly_n R
  have hrem_lim : Tendsto (fun N : ℕ ↦
      (t ^ R / (R.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ R ∂(μ N))
      atTop (𝓝 ((m R / (R.factorial : ℝ)) * t ^ R)) := by
    rw [show (m R / (R.factorial : ℝ)) * t ^ R = (t ^ R / (R.factorial : ℝ)) * m R by ring]
    exact (hmom R).const_mul (t ^ R / (R.factorial : ℝ))
  rw [Metric.tendsto_atTop] at hpoly hrem_lim
  obtain ⟨N₁, hN₁⟩ := hpoly (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hrem_lim (ε / 4) (by linarith)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hN1_lt := hN₁ N ((le_max_left _ _).trans hN)
  have hN2_lt := hN₂ N ((le_max_right _ _).trans hN)
  rw [Real.dist_eq] at hN1_lt hN2_lt hM1_lt ⊢
  have hrem_bound : (t ^ R / (R.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ R ∂(μ N) < ε / 2 := by
    have hdiff : |(t ^ R / (R.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ R ∂(μ N) -
        (m R / (R.factorial : ℝ)) * t ^ R| < ε / 4 := hN2_lt
    linarith [abs_sub_lt_iff.mp hdiff]
  have hint_exp : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(t * (x : ℝ)))) (μ N) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hx_nn : 0 ≤ t * (x : ℝ) := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hint_sum_n : ∀ n : ℕ, Integrable
      (fun x : ℝ≥0 ↦ ∑ k ∈ Finset.range n, ((-t) ^ k / (k.factorial : ℝ)) * (x : ℝ) ^ k) (μ N) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((hint N n).const_mul _)
  have hint_sum := hint_sum_n R
  have hsum_eq_n : ∀ n : ℕ, (∫ x : ℝ≥0,
      ∑ k ∈ Finset.range n, ((-t) ^ k / (k.factorial : ℝ)) * (x : ℝ) ^ k ∂(μ N)) =
      ∑ k ∈ Finset.range n, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [integral_add (hint_sum_n n) ((hint N n).const_mul _), ih, integral_const_mul]
  have hsum_eq := hsum_eq_n R
  have hdom_int : Integrable (fun x : ℝ≥0 ↦ (t ^ R / (R.factorial : ℝ)) * (x : ℝ) ^ R) (μ N) :=
    (hint N R).const_mul _
  have hlap_approx : |TauCeti.laplaceTransform (μ N) t -
      ∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N)| ≤
      (t ^ R / (R.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ R ∂(μ N) := by
    rw [TauCeti.laplaceTransform_apply, ← hsum_eq, ← integral_sub hint_exp hint_sum,
      ← Real.norm_eq_abs, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hint_exp.sub hint_sum).norm hdom_int ?_)
    intro x
    dsimp only
    rw [Real.norm_eq_abs]
    have hpt := abs_exp_neg_sub_sum_le M (mul_nonneg ht x.coe_nonneg)
    have hpoly_eq : (∑ k ∈ Finset.range R, (-(t * (x : ℝ))) ^ k / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * (x : ℝ) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show -(t * (x : ℝ)) = (-t) * (x : ℝ) by ring, mul_pow]
      ring
    rw [hpoly_eq, mul_pow] at hpt
    dsimp only [R]
    calc |Real.exp (-(t * (x : ℝ))) -
            ∑ k ∈ Finset.range (2 * M + 1), ((-t) ^ k / (k.factorial : ℝ)) * (x : ℝ) ^ k|
        ≤ (t ^ (2 * M + 1) * (x : ℝ) ^ (2 * M + 1)) / ((2 * M + 1).factorial : ℝ) := hpt
      _ = (t ^ (2 * M + 1) / ((2 * M + 1).factorial : ℝ)) * (x : ℝ) ^ (2 * M + 1) := by ring
  calc |TauCeti.laplaceTransform (μ N) t - ∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k|
      ≤ |TauCeti.laplaceTransform (μ N) t -
          ∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N)| +
        (|∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N) -
          ∑ k ∈ Finset.range R, (m k / (k.factorial : ℝ)) * (-t) ^ k| +
        |∑ k ∈ Finset.range R, (m k / (k.factorial : ℝ)) * (-t) ^ k -
          ∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k|) := by
        linarith [abs_sub_le (TauCeti.laplaceTransform (μ N) t)
          (∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N))
          (∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k),
          abs_sub_le
          (∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N))
          (∑ k ∈ Finset.range R, (m k / (k.factorial : ℝ)) * (-t) ^ k)
          (∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k)]
    _ < ε / 2 + (ε / 4 + ε / 4) := by linarith
    _ = ε := by ring

private noncomputable def betaDensityNNReal (a b : ℝ) (u : ℝ) : ℝ≥0 :=
  Real.toNNReal ((ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1))

private noncomputable def nnrealBetaMeasure (a b : ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun u : ℝ ↦
    (betaDensityNNReal a b u : ℝ≥0∞)).map Real.toNNReal

private lemma integrableOn_betaDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1))
      (Set.Ioo (0 : ℝ) 1) := by
  have h1 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := a) (b := b)).mpr ⟨ha, hb⟩
  exact (h1.const_mul (ProbabilityTheory.beta a b)⁻¹).congr
    (Eventually.of_forall fun _ ↦ by ring)

private lemma integral_betaDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Set.Ioo (0 : ℝ) 1,
      (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1)) = 1 := by
  have h1 : (∫ u in Set.Ioo (0 : ℝ) 1,
      (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1)) =
      (ProbabilityTheory.beta a b)⁻¹ *
        ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    ring
  rw [h1, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
    inv_mul_cancel₀ (ProbabilityTheory.beta_pos ha hb).ne']

private lemma isProbabilityMeasure_nnrealBetaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (nnrealBetaMeasure a b) := by
  let ρ : Measure ℝ := (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun u : ℝ ↦
    (betaDensityNNReal a b u : ℝ≥0∞)
  have hρ_prob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun u : ℝ ↦ (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (ProbabilityTheory.beta_pos ha hb).le)
        (Real.rpow_nonneg hu.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
    have heq : (∫⁻ u in Set.Ioo (0 : ℝ) 1, (betaDensityNNReal a b u : ℝ≥0∞)) =
        ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hw_nn : 0 ≤ (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1) :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (ProbabilityTheory.beta_pos ha hb).le)
          (Real.rpow_nonneg hu.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
      dsimp only [betaDensityNNReal]
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hw_nn]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_betaDensity ha hb) hnonneg,
      integral_betaDensity ha hb, ENNReal.ofReal_one]
  exact ⟨by
    dsimp only [nnrealBetaMeasure]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma integrable_rpow_nnrealBetaMeasure {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ r) (nnrealBetaMeasure a b) := by
  have := isProbabilityMeasure_nnrealBetaMeasure ha hb
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  dsimp only [nnrealBetaMeasure]
  rw [ae_map_iff measurable_real_toNNReal.aemeasurable
    (measurableSet_le (by fun_prop) measurable_const),
    ae_withDensity_iff (by unfold betaDensityNNReal; measurability)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    Real.coe_toNNReal u hu.1.le]
  exact Real.rpow_le_one hu.1.le hu.2.le hr

private lemma integral_rpow_nnrealBetaMeasure {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    (∫ x : ℝ≥0, (x : ℝ) ^ r ∂(nnrealBetaMeasure a b)) =
      ProbabilityTheory.beta (a + r) b / ProbabilityTheory.beta a b := by
  dsimp only [nnrealBetaMeasure]
  rw [integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_smul (by unfold betaDensityNNReal; measurability)]
  have hcongr : (∫ u in Set.Ioo (0 : ℝ) 1,
      betaDensityNNReal a b u • ((Real.toNNReal u : ℝ) ^ r)) =
      (ProbabilityTheory.beta a b)⁻¹ *
        ∫ u in Set.Ioo (0 : ℝ) 1, u ^ ((a + r) - 1) * (1 - u) ^ (b - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hw_nn : 0 ≤ (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (ProbabilityTheory.beta_pos ha hb).le)
        (Real.rpow_nonneg hu.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
    rw [NNReal.smul_def, smul_eq_mul, betaDensityNNReal, Real.coe_toNNReal _ hw_nn,
      Real.coe_toNNReal u hu.1.le, mul_right_comm _ ((1 - u) ^ (b - 1)),
      mul_assoc ((ProbabilityTheory.beta a b)⁻¹), ← Real.rpow_add hu.1]
    have hexp : (a - 1) + r = (a + r) - 1 := by ring
    rw [hexp]
    ring
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) hb, div_eq_inv_mul]

private noncomputable def nnrealMulMeasure (μ ν : Measure ℝ≥0) : Measure ℝ≥0 :=
  (μ.prod ν).map fun p : ℝ≥0 × ℝ≥0 ↦ p.1 * p.2

private lemma isProbabilityMeasure_nnrealMulMeasure (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (nnrealMulMeasure μ ν) :=
  ⟨by
    dsimp only [nnrealMulMeasure]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma integrable_pow_nnrealMulMeasure {μ ν : Measure ℝ≥0} {k : ℕ}
    (hμ : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) μ)
    (hν : Integrable (fun y : ℝ≥0 ↦ (y : ℝ) ^ k) ν) :
    Integrable (fun z : ℝ≥0 ↦ (z : ℝ) ^ k) (nnrealMulMeasure μ ν) := by
  dsimp only [nnrealMulMeasure]
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) ^ k * (p.2 : ℝ) ^ k) (μ.prod ν) :=
    hμ.mul_prod hν
  refine hprod.congr (Eventually.of_forall fun p ↦ ?_)
  simp [mul_pow]

private lemma integral_pow_nnrealMulMeasure {μ ν : Measure ℝ≥0}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {k : ℕ} :
    (∫ z : ℝ≥0, (z : ℝ) ^ k ∂(nnrealMulMeasure μ ν)) =
      (∫ x : ℝ≥0, (x : ℝ) ^ k ∂μ) * (∫ y : ℝ≥0, (y : ℝ) ^ k ∂ν) := by
  dsimp only [nnrealMulMeasure]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun p : ℝ≥0 × ℝ≥0 ↦ ((p.1 * p.2 : ℝ≥0) : ℝ) ^ k) =
      fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) ^ k * (p.2 : ℝ) ^ k := by
    ext p; simp [mul_pow]
  rw [heq]
  exact integral_prod_mul (f := fun x : ℝ≥0 ↦ (x : ℝ) ^ k) (g := fun y : ℝ≥0 ↦ (y : ℝ) ^ k)

private noncomputable def nnrealScaleMeasure (c : ℝ≥0) (μ : Measure ℝ≥0) : Measure ℝ≥0 :=
  μ.map fun x : ℝ≥0 ↦ c * x

private lemma isProbabilityMeasure_nnrealScaleMeasure (c : ℝ≥0) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (nnrealScaleMeasure c μ) :=
  ⟨by
    dsimp only [nnrealScaleMeasure]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma integrable_pow_nnrealScaleMeasure (c : ℝ≥0) {μ : Measure ℝ≥0} {k : ℕ}
    (hμ : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) μ) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) (nnrealScaleMeasure c μ) := by
  dsimp only [nnrealScaleMeasure]
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (hμ.const_mul ((c : ℝ) ^ k)).congr (Eventually.of_forall fun x ↦ ?_)
  simp [mul_pow]

private lemma integral_pow_nnrealScaleMeasure (c : ℝ≥0) (μ : Measure ℝ≥0) (k : ℕ) :
    (∫ x : ℝ≥0, (x : ℝ) ^ k ∂(nnrealScaleMeasure c μ)) =
      (c : ℝ) ^ k * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂μ := by
  dsimp only [nnrealScaleMeasure]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun x : ℝ≥0 ↦ ((c * x : ℝ≥0) : ℝ) ^ k) =
      fun x : ℝ≥0 ↦ (c : ℝ) ^ k * (x : ℝ) ^ k := by
    ext x; simp [mul_pow]
  rw [heq, integral_const_mul]

private noncomputable def ksSeq (α m δ : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * Real.Gamma (α * (j : ℝ) * m + α * δ) /
    Real.Gamma (α * (j : ℝ) * m + α * δ + α)

private lemma ksSeq_pos {α m δ : ℝ} (hα : 0 < α) (hm : 0 < m) (hδ : 0 ≤ δ)
    {j : ℕ} (hj : 1 ≤ j) : 0 < ksSeq α m δ j := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < α * (j : ℝ) * m + α * δ := by positivity
  have h2 : 0 < α * (j : ℝ) * m + α * δ + α := by linarith
  exact div_pos (mul_pos hj_pos (Real.Gamma_pos_of_pos h1)) (Real.Gamma_pos_of_pos h2)

private lemma prod_ksSeq_eq_factorial_mul_coeff {α m δ : ℝ} (hα : 0 < α) (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, ksSeq α m δ j) =
      (k.factorial : ℝ) * kilbasSaigoCoeff α m (m - 1 / α + δ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih,
      Nat.factorial_succ, Nat.cast_mul, kilbasSaigoCoeff_succ]
    dsimp only [ksSeq]
    have h1 : α * ((k : ℝ) * m + (m - 1 / α + δ)) + 1 =
        α * ((k + 1 : ℕ) : ℝ) * m + α * δ := by
      push_cast; field_simp [hα.ne']; ring
    have h2 : α * ((k : ℝ) * m + (m - 1 / α + δ) + 1) + 1 =
        α * ((k + 1 : ℕ) : ℝ) * m + α * δ + α := by
      push_cast; field_simp [hα.ne']; ring
    rw [h1, h2]
    ring

private noncomputable def ksFactorMeasure (α m δ : ℝ) (j : ℕ) : Measure ℝ≥0 :=
  let θ : ℝ := δ / m
  let p : ℝ := (j : ℝ) / ((j : ℝ) + θ)
  let c : ℝ≥0 := Real.toNNReal (ksSeq α m δ (j + 1) / ksSeq α m δ j)
  let vMeas : Measure ℝ≥0 :=
    ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • nnrealBetaMeasure (j : ℝ) 1
  let bPowMeas : Measure ℝ≥0 :=
    (nnrealBetaMeasure (α * (j : ℝ) * m + α * δ + α) (1 - α)).map
      fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m))
  nnrealScaleMeasure c (nnrealMulMeasure vMeas bPowMeas)

private lemma isProbabilityMeasure_ksVMeas {m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) {j : ℕ}
    (hj : 1 ≤ j) :
    IsProbabilityMeasure
      (ENNReal.ofReal ((j : ℝ) / ((j : ℝ) + δ / m)) • Measure.dirac (1 : ℝ≥0) +
        ENNReal.ofReal (1 - (j : ℝ) / ((j : ℝ) + δ / m)) • nnrealBetaMeasure (j : ℝ) 1) := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ : 0 ≤ δ / m := div_nonneg hδ hm.le
  have hp0 : 0 ≤ (j : ℝ) / ((j : ℝ) + δ / m) := by positivity
  have hp1 : (j : ℝ) / ((j : ℝ) + δ / m) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have := isProbabilityMeasure_nnrealBetaMeasure hj_pos zero_lt_one
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_ksBPowMeas {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (j : ℕ) :
    IsProbabilityMeasure
      ((nnrealBetaMeasure (α * (j : ℝ) * m + α * δ + α) (1 - α)).map
        fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m))) := by
  have ha : 0 < α * (j : ℝ) * m + α * δ + α := by positivity
  have := isProbabilityMeasure_nnrealBetaMeasure ha (sub_pos.mpr hα1)
  exact ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma isProbabilityMeasure_ksFactorMeasure {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) :
    IsProbabilityMeasure (ksFactorMeasure α m δ j) := by
  have := isProbabilityMeasure_ksVMeas hm hδ hj
  have := isProbabilityMeasure_ksBPowMeas hα0 hα1 hm hδ j
  have := isProbabilityMeasure_nnrealMulMeasure
    (ENNReal.ofReal ((j : ℝ) / ((j : ℝ) + δ / m)) • Measure.dirac (1 : ℝ≥0) +
      ENNReal.ofReal (1 - (j : ℝ) / ((j : ℝ) + δ / m)) • nnrealBetaMeasure (j : ℝ) 1)
    ((nnrealBetaMeasure (α * (j : ℝ) * m + α * δ + α) (1 - α)).map
      fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m)))
  exact isProbabilityMeasure_nnrealScaleMeasure _ _

private lemma integrable_pow_ksFactorMeasure {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) (ksFactorMeasure α m δ j) := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have := isProbabilityMeasure_ksVMeas hm hδ hj
  have := isProbabilityMeasure_ksBPowMeas hα0 hα1 hm hδ j
  have hv_int : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k)
      (ENNReal.ofReal ((j : ℝ) / ((j : ℝ) + δ / m)) • Measure.dirac (1 : ℝ≥0) +
        ENNReal.ofReal (1 - (j : ℝ) / ((j : ℝ) + δ / m)) • nnrealBetaMeasure (j : ℝ) 1) := by
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_rpow_nnrealBetaMeasure hj_pos zero_lt_one (Nat.cast_nonneg k) |>.congr
        (Eventually.of_forall fun _ ↦ Real.rpow_natCast _ k)).smul_measure ENNReal.ofReal_ne_top
  have ha : 0 < α * (j : ℝ) * m + α * δ + α := by positivity
  have hb_int : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k)
      ((nnrealBetaMeasure (α * (j : ℝ) * m + α * δ + α) (1 - α)).map
        fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m))) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    have h0 := integrable_rpow_nnrealBetaMeasure ha (sub_pos.mpr hα1)
      (mul_nonneg (mul_nonneg hα0.le hm.le) (Nat.cast_nonneg k))
    refine h0.congr (Eventually.of_forall fun b ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg b.coe_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul b.coe_nonneg]
  exact integrable_pow_nnrealScaleMeasure _ (integrable_pow_nnrealMulMeasure hv_int hb_int)

private lemma integral_pow_ksFactorMeasure {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (∫ x : ℝ≥0, (x : ℝ) ^ k ∂(ksFactorMeasure α m δ j)) =
      (ksSeq α m δ j / ksSeq α m δ (j + k)) *
        (ksSeq α m δ (j + 1) / ksSeq α m δ j) ^ k := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ : 0 ≤ δ / m := div_nonneg hδ hm.le
  have hp0 : 0 ≤ (j : ℝ) / ((j : ℝ) + δ / m) := by positivity
  have hp1 : (j : ℝ) / ((j : ℝ) + δ / m) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have := isProbabilityMeasure_ksVMeas hm hδ hj
  have ha : 0 < α * (j : ℝ) * m + α * δ + α := by positivity
  have := isProbabilityMeasure_ksBPowMeas hα0 hα1 hm hδ j
  have hv_val : (∫ x : ℝ≥0, (x : ℝ) ^ k ∂
      (ENNReal.ofReal ((j : ℝ) / ((j : ℝ) + δ / m)) • Measure.dirac (1 : ℝ≥0) +
        ENNReal.ofReal (1 - (j : ℝ) / ((j : ℝ) + δ / m)) • nnrealBetaMeasure (j : ℝ) 1)) =
      ((j : ℝ) / ((j : ℝ) + (k : ℝ))) *
        (((j : ℝ) + δ / m + (k : ℝ)) / ((j : ℝ) + δ / m)) := by
    rw [integral_add_measure
      ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_rpow_nnrealBetaMeasure hj_pos zero_lt_one (Nat.cast_nonneg k) |>.congr
        (Eventually.of_forall fun _ ↦ Real.rpow_natCast _ k)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
    have hbeta_u : (∫ x : ℝ≥0, (x : ℝ) ^ k ∂(nnrealBetaMeasure (j : ℝ) 1)) =
        (j : ℝ) / ((j : ℝ) + (k : ℝ)) := by
      have h0 := integral_rpow_nnrealBetaMeasure hj_pos zero_lt_one (Nat.cast_nonneg k)
      simp only [Real.rpow_natCast] at h0
      rw [h0, ProbabilityTheory.beta_one_right (by linarith),
        ProbabilityTheory.beta_one_right hj_pos.le]
      field_simp [hj_pos.ne', (show (j : ℝ) + (k : ℝ) ≠ 0 by linarith)]
    rw [hbeta_u]
    simp only [integral_dirac, NNReal.coe_one, one_pow, smul_eq_mul, mul_one]
    have hne1 : (j : ℝ) + δ / m ≠ 0 := by linarith
    have hne2 : (j : ℝ) + (k : ℝ) ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  have hb_val : (∫ x : ℝ≥0, (x : ℝ) ^ k ∂
      ((nnrealBetaMeasure (α * (j : ℝ) * m + α * δ + α) (1 - α)).map
        fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m)))) =
      (Real.Gamma (α * (j : ℝ) * m + α * δ + 1) /
        Real.Gamma (α * (j : ℝ) * m + α * δ + α)) *
      (Real.Gamma (α * ((j : ℝ) + (k : ℝ)) * m + α * δ + α) /
        Real.Gamma (α * ((j : ℝ) + (k : ℝ)) * m + α * δ + 1)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    have heq : (fun b : ℝ≥0 ↦ ((Real.toNNReal ((b : ℝ) ^ (α * m)) : ℝ) ^ k)) =
        fun b : ℝ≥0 ↦ (b : ℝ) ^ (α * m * (k : ℝ)) := by
      ext b
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg b.coe_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul b.coe_nonneg]
    rw [heq, integral_rpow_nnrealBetaMeasure ha (sub_pos.mpr hα1)
      (mul_nonneg (mul_nonneg hα0.le hm.le) (Nat.cast_nonneg k)),
      beta_eq_gamma_div_of_pos (by positivity) (sub_pos.mpr hα1),
      beta_eq_gamma_div_of_pos ha (sub_pos.mpr hα1)]
    have hsum1 : (α * (j : ℝ) * m + α * δ + α + α * m * (k : ℝ)) + (1 - α) =
        α * ((j : ℝ) + (k : ℝ)) * m + α * δ + 1 := by ring
    have hsum2 : (α * (j : ℝ) * m + α * δ + α) + (1 - α) =
        α * (j : ℝ) * m + α * δ + 1 := by ring
    have hsum3 : α * (j : ℝ) * m + α * δ + α + α * m * (k : ℝ) =
        α * ((j : ℝ) + (k : ℝ)) * m + α * δ + α := by ring
    rw [hsum1, hsum2, hsum3]
    have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    have hG2 : Real.Gamma (α * (j : ℝ) * m + α * δ + α) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hG3 : Real.Gamma (α * ((j : ℝ) + (k : ℝ)) * m + α * δ + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hG1, hG2, hG3]
  dsimp only [ksFactorMeasure]
  rw [integral_pow_nnrealScaleMeasure, integral_pow_nnrealMulMeasure,
    hv_val, hb_val,
    Real.coe_toNNReal _ (div_nonneg (ksSeq_pos hα0 hm hδ (by omega)).le
      (ksSeq_pos hα0 hm hδ hj).le), mul_comm (ksSeq α m δ j / ksSeq α m δ (j + k))]
  congr 1
  dsimp only [ksSeq]
  push_cast
  have h1 : α * (j : ℝ) * m + α * δ + 1 =
      (α * m * ((j : ℝ) + δ / m)) + 1 := by field_simp [hm.ne']
  have h2 : α * ((j : ℝ) + (k : ℝ)) * m + α * δ + 1 =
      (α * m * ((j : ℝ) + δ / m + (k : ℝ))) + 1 := by
    field_simp [hm.ne']
    congr 1
    ring
  rw [h1, h2,
    Real.Gamma_add_one (show α * m * ((j : ℝ) + δ / m) ≠ 0 by positivity),
    Real.Gamma_add_one (show α * m * ((j : ℝ) + δ / m + (k : ℝ)) ≠ 0 by positivity)]
  have hne1 : (j : ℝ) + δ / m ≠ 0 := by linarith
  have hne2 : (j : ℝ) + (k : ℝ) ≠ 0 := by linarith
  have hG1 : Real.Gamma (α * (j : ℝ) * m + α * δ + α) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hG2 : Real.Gamma (α * ((j : ℝ) + (k : ℝ)) * m + α * δ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hm.ne', hα0.ne', hne1, hne2, hG1, hG2]
  congr 1
  ring

private noncomputable def ksProdMeasure (α m δ : ℝ) : ℕ → Measure ℝ≥0
  | 0 => Measure.dirac (Real.toNNReal (ksSeq α m δ 1))
  | N + 1 => nnrealMulMeasure (ksProdMeasure α m δ N) (ksFactorMeasure α m δ (N + 1))

private lemma isProbabilityMeasure_ksProdMeasure {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (N : ℕ) :
    IsProbabilityMeasure (ksProdMeasure α m δ N) := by
  induction N with
  | zero => dsimp only [ksProdMeasure]; infer_instance
  | succ N ih =>
    have := ih
    have := isProbabilityMeasure_ksFactorMeasure hα0 hα1 hm hδ (by omega : 1 ≤ N + 1)
    exact isProbabilityMeasure_nnrealMulMeasure _ _

private lemma integrable_pow_ksProdMeasure {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (N k : ℕ) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) (ksProdMeasure α m δ N) := by
  induction N with
  | zero => dsimp only [ksProdMeasure]; exact integrable_dirac (by norm_num)
  | succ N ih =>
    have := isProbabilityMeasure_ksProdMeasure hα0 hα1 hm hδ N
    have := isProbabilityMeasure_ksFactorMeasure hα0 hα1 hm hδ (by omega : 1 ≤ N + 1)
    exact integrable_pow_nnrealMulMeasure ih
      (integrable_pow_ksFactorMeasure hα0 hα1 hm hδ (by omega : 1 ≤ N + 1) k)

private lemma integral_pow_ksProdMeasure {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (N k : ℕ) :
    (∫ x : ℝ≥0, (x : ℝ) ^ k ∂(ksProdMeasure α m δ N)) =
      (∏ j ∈ Finset.Icc 1 k, ksSeq α m δ j) *
        (ksSeq α m δ (N + 1) ^ k / ∏ j ∈ Finset.Icc (N + 1) (N + k), ksSeq α m δ j) := by
  induction N with
  | zero =>
    dsimp only [ksProdMeasure]
    simp only [integral_dirac, Real.coe_toNNReal _ (ksSeq_pos hα0 hm hδ le_rfl).le, zero_add]
    have hprod_ne : (∏ j ∈ Finset.Icc 1 k, ksSeq α m δ j) ≠ 0 :=
      (Finset.prod_pos fun j hj ↦
        ksSeq_pos hα0 hm hδ (Finset.mem_Icc.mp hj).1).ne'
    field_simp [hprod_ne]
  | succ N ih =>
    have := isProbabilityMeasure_ksProdMeasure hα0 hα1 hm hδ N
    have := isProbabilityMeasure_ksFactorMeasure hα0 hα1 hm hδ (by omega : 1 ≤ N + 1)
    dsimp only [ksProdMeasure]
    rw [integral_pow_nnrealMulMeasure, ih,
      integral_pow_ksFactorMeasure hα0 hα1 hm hδ (by omega : 1 ≤ N + 1) k]
    have hne_N1 : ksSeq α m δ (N + 1) ≠ 0 :=
      (ksSeq_pos hα0 hm hδ (by omega : 1 ≤ N + 1)).ne'
    have hne_Nk : ksSeq α m δ (N + 1 + k) ≠ 0 :=
      (ksSeq_pos hα0 hm hδ (by omega : 1 ≤ N + 1 + k)).ne'
    have hprod_shift :
        (∏ j ∈ Finset.Icc (N + 1) (N + k), ksSeq α m δ j) * ksSeq α m δ (N + 1 + k) =
        ksSeq α m δ (N + 1) * ∏ j ∈ Finset.Icc (N + 2) (N + 1 + k), ksSeq α m δ j := by
      rcases eq_or_ne k 0 with rfl | _
      · simp
      · have hsplit1 : Finset.Icc (N + 1) (N + 1 + k) =
            insert (N + 1 + k) (Finset.Icc (N + 1) (N + k)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsplit2 : Finset.Icc (N + 1) (N + 1 + k) =
            insert (N + 1) (Finset.Icc (N + 2) (N + 1 + k)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : N + 1 + k ∉ Finset.Icc (N + 1) (N + k) := by
          simp only [Finset.mem_Icc]; omega
        have hnot2 : N + 1 ∉ Finset.Icc (N + 2) (N + 1 + k) := by
          simp only [Finset.mem_Icc]; omega
        have hp1 := Finset.prod_insert (f := ksSeq α m δ) hnot1
        have hp2 := Finset.prod_insert (f := ksSeq α m δ) hnot2
        rw [← hsplit1] at hp1
        rw [← hsplit2] at hp2
        linarith [mul_comm (ksSeq α m δ (N + 1 + k))
          (∏ j ∈ Finset.Icc (N + 1) (N + k), ksSeq α m δ j)]
    have hprod_ne1 : (∏ j ∈ Finset.Icc (N + 1) (N + k), ksSeq α m δ j) ≠ 0 :=
      (Finset.prod_pos fun j hj ↦
        ksSeq_pos hα0 hm hδ (by have := (Finset.mem_Icc.mp hj).1; omega)).ne'
    have hprod_ne2 : (∏ j ∈ Finset.Icc (N + 2) (N + 1 + k), ksSeq α m δ j) ≠ 0 :=
      (Finset.prod_pos fun j hj ↦
        ksSeq_pos hα0 hm hδ (by have := (Finset.mem_Icc.mp hj).1; omega)).ne'
    have hadd_eq : N + 1 + 1 = N + 2 := by omega
    rw [hadd_eq]
    calc (∏ j ∈ Finset.Icc 1 k, ksSeq α m δ j) *
            (ksSeq α m δ (N + 1) ^ k / ∏ j ∈ Finset.Icc (N + 1) (N + k), ksSeq α m δ j) *
          ((ksSeq α m δ (N + 1) / ksSeq α m δ (N + 1 + k)) *
            (ksSeq α m δ (N + 2) / ksSeq α m δ (N + 1)) ^ k)
        = (∏ j ∈ Finset.Icc 1 k, ksSeq α m δ j) *
            (ksSeq α m δ (N + 2) ^ k * ksSeq α m δ (N + 1) /
              ((∏ j ∈ Finset.Icc (N + 1) (N + k), ksSeq α m δ j) * ksSeq α m δ (N + 1 + k))) := by
            field_simp [hne_N1, hne_Nk, hprod_ne1]
            rw [mul_right_comm _ (ksSeq α m δ (N + 1) ^ k), mul_assoc, div_pow,
              div_mul_cancel₀ _ (pow_ne_zero k hne_N1)]
      _ = (∏ j ∈ Finset.Icc 1 k, ksSeq α m δ j) *
            (ksSeq α m δ (N + 2) ^ k / ∏ j ∈ Finset.Icc (N + 2) (N + 1 + k), ksSeq α m δ j) := by
            rw [hprod_shift]
            field_simp [hne_N1, hprod_ne2]

private lemma gautschi_rpow_bounds {x α : ℝ} (hx : 1 < x) (hα0 : 0 < α) (hα1 : α < 1) :
    x ^ (-α) ≤ Real.Gamma x / Real.Gamma (x + α) ∧
      Real.Gamma x / Real.Gamma (x + α) ≤ (x + α - 1) ^ (-α) := by
  have hconv := Real.convexOn_log_Gamma
  have hupper : Real.Gamma x / Real.Gamma (x + α) ≤ (x + α - 1) ^ (-α) := by
    have h1 : 0 < x + α - 1 := by linarith
    have h2 : 0 < x + α := by linarith
    have hab : α + (1 - α) = 1 := by ring
    have hcomb : α * (x + α - 1) + (1 - α) * (x + α) = x := by ring
    have hineq := hconv.2 (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr h2) hα0.le (by linarith) hab
    simp only [Function.comp_apply, smul_eq_mul, hcomb] at hineq
    have hG1 : Real.Gamma (x + α) = (x + α - 1) * Real.Gamma (x + α - 1) := by
      conv_lhs => rw [show x + α = (x + α - 1) + 1 by ring]
      exact Real.Gamma_add_one h1.ne'
    have hlogG : Real.log (Real.Gamma (x + α)) =
        Real.log (x + α - 1) + Real.log (Real.Gamma (x + α - 1)) := by
      rw [hG1, Real.log_mul h1.ne' (Real.Gamma_pos_of_pos h1).ne']
    have hlog : Real.log (Real.Gamma x) ≤
        Real.log (Real.Gamma (x + α)) + (-α) * Real.log (x + α - 1) := by
      rw [hlogG] at hineq ⊢
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)), Real.exp_add,
      Real.exp_log (Real.Gamma_pos_of_pos h2), mul_comm (-α), ← Real.rpow_def_of_pos h1] at hexp
    exact (div_le_iff₀ (Real.Gamma_pos_of_pos h2)).mpr
      (by linarith [mul_comm (Real.Gamma (x + α)) ((x + α - 1) ^ (-α))])
  have hlower : x ^ (-α) ≤ Real.Gamma x / Real.Gamma (x + α) := by
    have h1 : 0 < x := by linarith
    have h2 : 0 < x + 1 := by linarith
    have hab : (1 - α) + α = 1 := by ring
    have hcomb : (1 - α) * x + α * (x + 1) = x + α := by ring
    have hineq := hconv.2 (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr h2) (by linarith) hα0.le hab
    simp only [Function.comp_apply, smul_eq_mul, hcomb] at hineq
    have hG1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one h1.ne'
    have hlog : Real.log (Real.Gamma (x + α)) ≤
        Real.log (Real.Gamma x) + α * Real.log x := by
      rw [hG1, Real.log_mul h1.ne' (Real.Gamma_pos_of_pos h1).ne'] at hineq
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)), Real.exp_add,
      Real.exp_log (Real.Gamma_pos_of_pos h1), mul_comm α, ← Real.rpow_def_of_pos h1] at hexp
    rw [Real.rpow_neg h1.le, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos h1 α) (Real.Gamma_pos_of_pos (by linarith))]
    have hdiv2 : Real.Gamma (x + α) * x ^ (-α) ≤ Real.Gamma x := by
      calc Real.Gamma (x + α) * x ^ (-α)
          ≤ (Real.Gamma x * x ^ α) * x ^ (-α) := by gcongr
        _ = Real.Gamma x * (x ^ α * x ^ (-α)) := by ring
        _ = Real.Gamma x := by rw [← Real.rpow_add h1, add_neg_cancel, Real.rpow_zero, mul_one]
    calc 1 * Real.Gamma (x + α) = Real.Gamma (x + α) := one_mul _
      _ = Real.Gamma (x + α) * (x ^ (-α) * x ^ α) := by
          rw [← Real.rpow_add h1, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = (Real.Gamma (x + α) * x ^ (-α)) * x ^ α := by ring
      _ ≤ Real.Gamma x * x ^ α := by gcongr
  exact ⟨hlower, hupper⟩

private lemma tendsto_ksSeq_succ_div {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) :
    Tendsto (fun n : ℕ ↦ ksSeq α m δ (n + 1) / ksSeq α m δ n) atTop (𝓝 1) := by
  let x : ℕ → ℝ := fun n ↦ α * (n : ℝ) * m + α * δ
  have hx_tendsto : Tendsto x atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact ((h1.const_mul_atTop hα0).atTop_mul_const hm).atTop_add tendsto_const_nhds
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx_tendsto.eventually_gt_atTop 2)
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn0]
  have hlow_lim : Tendsto (fun n : ℕ ↦ (x (n + 1) / (x n + α - 1)) ^ (-α)) atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ ↦ x (n + 1) / (x n + α - 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦
          (α * m + (α * m + α * δ) / (n : ℝ)) /
            (α * m + (α * δ + α - 1) / (n : ℝ))) atTop
          (𝓝 ((α * m + 0) / (α * m + 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
          (by positivity)
      rw [add_zero, div_self (by positivity)] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [x]; push_cast; field_simp [hn0]; ring
    simpa using hratio.rpow_const (p := -α) (Or.inl one_ne_zero)
  have hup_lim : Tendsto (fun n : ℕ ↦ ((x (n + 1) + α - 1) / x n) ^ (-α)) atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ ↦ (x (n + 1) + α - 1) / x n) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦
          (α * m + (α * m + α * δ + α - 1) / (n : ℝ)) /
            (α * m + (α * δ) / (n : ℝ))) atTop
          (𝓝 ((α * m + 0) / (α * m + 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
          (by positivity)
      rw [add_zero, div_self (by positivity)] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [x]; push_cast; field_simp [hn0]; ring
    simpa using hratio.rpow_const (p := -α) (Or.inl one_ne_zero)
  have h2 : Tendsto (fun n : ℕ ↦
      (Real.Gamma (x (n + 1)) / Real.Gamma (x (n + 1) + α)) /
        (Real.Gamma (x n) / Real.Gamma (x n + α))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop N₀] with n hn
      have hxn : 2 < x n := hN₀ n hn
      have hxn1 : 2 < x (n + 1) := hN₀ (n + 1) (by omega)
      have hb1 := gautschi_rpow_bounds (by linarith : 1 < x (n + 1)) hα0 hα1
      have hb2 := gautschi_rpow_bounds (by linarith : 1 < x n) hα0 hα1
      have hG2_pos : 0 < Real.Gamma (x n) / Real.Gamma (x n + α) :=
        div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
      rw [Real.div_rpow (by linarith) (by linarith),
        div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) hG2_pos]
      exact mul_le_mul hb1.1 hb2.2
        (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le)
        (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le)
    · filter_upwards [eventually_ge_atTop N₀] with n hn
      have hxn : 2 < x n := hN₀ n hn
      have hxn1 : 2 < x (n + 1) := hN₀ (n + 1) (by omega)
      have hb1 := gautschi_rpow_bounds (by linarith : 1 < x (n + 1)) hα0 hα1
      have hb2 := gautschi_rpow_bounds (by linarith : 1 < x n) hα0 hα1
      have hG2_pos : 0 < Real.Gamma (x n) / Real.Gamma (x n + α) :=
        div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
      rw [Real.div_rpow (by linarith) (by linarith),
        div_le_div_iff₀ hG2_pos (Real.rpow_pos_of_pos (by linarith) _)]
      exact mul_le_mul hb1.2 hb2.1
        (Real.rpow_nonneg (by linarith : 0 ≤ x n) _)
        (Real.rpow_nonneg (by linarith : 0 ≤ x (n + 1) + α - 1) _)
  have h12 := h1.mul h2
  rw [mul_one] at h12
  refine h12.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne2 : Real.Gamma (x n) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hne3 : Real.Gamma (x (n + 1) + α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  dsimp only [ksSeq, x]
  field_simp [hne1, hne2, hne3]

private lemma tendsto_ksSeq_shift_ratio {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (r : ℕ) :
    Tendsto (fun N : ℕ ↦ ksSeq α m δ (N + 1) / ksSeq α m δ (N + 1 + r)) atTop (𝓝 1) := by
  induction r with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    simp [(ksSeq_pos hα0 hm hδ (by omega : 1 ≤ N + 1)).ne']
  | succ r ih =>
    have hstep : Tendsto (fun N : ℕ ↦ ksSeq α m δ (N + 1 + r) / ksSeq α m δ (N + 1 + r + 1))
        atTop (𝓝 1) := by
      have h0 := (tendsto_ksSeq_succ_div hα0 hα1 hm hδ).comp (tendsto_add_atTop_nat (1 + r))
      have hinv := h0.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' (Eventually.of_forall fun N ↦ ?_)
      simp only [Function.comp_apply, inv_div]
      congr 1 <;> congr 1 <;> omega
    simpa only [mul_one] using (ih.mul hstep).congr' (by
      filter_upwards [eventually_ge_atTop 1] with N _
      have hne : ksSeq α m δ (N + 1 + r) ≠ 0 :=
        (ksSeq_pos hα0 hm hδ (by omega : 1 ≤ N + 1 + r)).ne'
      have heq : N + 1 + (r + 1) = N + 1 + r + 1 := by omega
      rw [heq, div_mul_div_cancel₀ hne])

private lemma tendsto_ksSeq_prod_ratio {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦
      ksSeq α m δ (N + 1) ^ k / ∏ j ∈ Finset.Icc (N + 1) (N + k), ksSeq α m δ j)
      atTop (𝓝 1) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
    simp
  | succ k ih =>
    have hstep := tendsto_ksSeq_shift_ratio hα0 hα1 hm hδ k
    have hcongr : ∀ N : ℕ,
        (ksSeq α m δ (N + 1) ^ k / ∏ j ∈ Finset.Icc (N + 1) (N + k), ksSeq α m δ j) *
          (ksSeq α m δ (N + 1) / ksSeq α m δ (N + 1 + k)) =
        ksSeq α m δ (N + 1) ^ (k + 1) /
          ∏ j ∈ Finset.Icc (N + 1) (N + (k + 1)), ksSeq α m δ j := by
      intro N
      have hk1 : N + (k + 1) = N + 1 + k := by omega
      have hsplit : Finset.Icc (N + 1 : ℕ) (N + 1 + k) =
          insert (N + 1 + k) (Finset.Icc (N + 1 : ℕ) (N + k)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 + k ∉ Finset.Icc (N + 1) (N + k) := by
        simp only [Finset.mem_Icc]; omega
      rw [hk1, hsplit, Finset.prod_insert (a := N + 1 + k) hnot, pow_succ]
      ring
    simpa only [mul_one] using (ih.mul hstep).congr' (Eventually.of_forall hcongr)

private lemma tendsto_integral_pow_ksProdMeasure {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(ksProdMeasure α m δ N)) atTop
      (𝓝 ((k.factorial : ℝ) * kilbasSaigoCoeff α m (m - 1 / α + δ) k)) := by
  have htot := (tendsto_ksSeq_prod_ratio hα0 hα1 hm hδ k).const_mul
    (∏ j ∈ Finset.Icc 1 k, ksSeq α m δ j)
  rw [mul_one, prod_ksSeq_eq_factorial_mul_coeff hα0 k] at htot
  refine htot.congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [integral_pow_ksProdMeasure hα0 hα1 hm hδ N k, prod_ksSeq_eq_factorial_mul_coeff hα0 k]

/-- **Complete monotonicity of the Kilbas–Saigo function on $(-\infty, 0]$** (Boudabsa–Simon 2021,
Theorem 1): for $0 < \alpha < 1$, $m > 0$, and $l \ge m - 1/\alpha$, the function
$t \mapsto E_{\alpha, m, l}(-t)$ is continuously completely monotone on $[0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_kilbasSaigo_neg {α m l : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) (hl : m - 1 / α ≤ l) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ kilbasSaigo α m l (-t)) := by
  let δ : ℝ := l - (m - 1 / α)
  have hδ : 0 ≤ δ := sub_nonneg.mpr hl
  have hl_eq : m - 1 / α + δ = l := by dsimp only [δ]; ring
  have hl_pos : 0 < α * l + 1 := by
    have : 0 < α * m := mul_pos hα0 hm
    have : α * (m - 1 / α) + 1 = α * m := by field_simp [hα0.ne']; ring
    nlinarith
  have := isProbabilityMeasure_ksProdMeasure hα0 hα1 hm hδ
  have hcm_N : ∀ N : ℕ, TauCeti.IsCompletelyMonotoneOnIoi
      (TauCeti.laplaceTransform (ksProdMeasure α m δ N)) :=
    fun N ↦ (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform
      (ksProdMeasure α m δ N)).isCompletelyMonotoneOnIoi
  have hlim : ∀ t : ℝ, 0 < t →
      Tendsto (fun N : ℕ ↦ TauCeti.laplaceTransform (ksProdMeasure α m δ N) t) atTop
        (𝓝 (kilbasSaigo α m l (-t))) := by
    intro t ht
    have h0 := laplaceTransform_tendsto_of_moments
      (μ := ksProdMeasure α m δ)
      (m := fun k : ℕ ↦ (k.factorial : ℝ) * kilbasSaigoCoeff α m l k)
      (fun k ↦ mul_nonneg (Nat.cast_nonneg _)
        (kilbasSaigoCoeff_pos hα0 hm.le hl_pos k).le)
      (integrable_pow_ksProdMeasure hα0 hα1 hm hδ)
      (fun k ↦ hl_eq ▸ tendsto_integral_pow_ksProdMeasure hα0 hα1 hm hδ k)
      (fun u hu ↦ by
        refine (summable_norm_kilbasSaigo_pow (l := l) hα0 hm hu).congr fun k ↦ ?_
        have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hc_pos := kilbasSaigoCoeff_pos hα0 hm.le hl_pos k
        rw [Real.norm_of_nonneg hc_pos.le]
        field_simp [hk_ne])
      ht.le
    rw [kilbasSaigo_eq_tsum]
    convert h0 using 2
    exact tsum_congr fun (k : ℕ) ↦ by
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk_ne]
  have hcont0 : ContinuousWithinAt (fun t : ℝ ↦ kilbasSaigo α m l (-t)) (Set.Ici 0) 0 :=
    ((contDiff_kilbasSaigo hα0 hm l).continuous.comp continuous_neg).continuousAt.continuousWithinAt
  exact TauCeti.isContinuousCompletelyMonotoneOnIoi_of_tendsto
    (Eventually.of_forall hcm_N) hlim hcont0

/-! ### Positivity, Unit Upper Bound, and Two-Sided Rational Bounds -/

/-- Nonnegativity of $E_{\alpha, m, l}(-t)$ for $0 < \alpha < 1$, $m > 0$, $l \ge m - 1/\alpha$,
and $t \ge 0$. -/
theorem kilbasSaigo_neg_nonneg {α m l t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (hl : m - 1 / α ≤ l) (ht : 0 ≤ t) :
    0 ≤ kilbasSaigo α m l (-t) :=
  (isContinuousCompletelyMonotoneOnIoi_kilbasSaigo_neg hα0 hα1 hm hl).nonneg ht

/-- Unit upper bound $E_{\alpha, m, l}(-t) \le 1$ for $0 < \alpha < 1$, $m > 0$,
$l \ge m - 1/\alpha$, and $t \ge 0$. -/
theorem kilbasSaigo_neg_le_one_of_sub_inv_le {α m l t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hl : m - 1 / α ≤ l) (ht : 0 ≤ t) :
    kilbasSaigo α m l (-t) ≤ 1 := by
  have hle := (isContinuousCompletelyMonotoneOnIoi_kilbasSaigo_neg hα0 hα1 hm hl).le_apply_zero ht
  simpa using hle

/-- Strict positivity $0 < E_{\alpha, m, l}(-t)$ for $0 < \alpha < 1$, $m > 0$,
$l \ge m - 1/\alpha$, and $t \ge 0$. -/
theorem kilbasSaigo_neg_pos_of_sub_inv_le {α m l t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hl : m - 1 / α ≤ l) (ht : 0 ≤ t) :
    0 < kilbasSaigo α m l (-t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have hcm := isContinuousCompletelyMonotoneOnIoi_kilbasSaigo_neg hα0 hα1 hm hl
    have hrep := TauCeti.representsLaplace_bernsteinMeasure hcm
    have huniv :
        (TauCeti.bernsteinMeasure fun s : ℝ ↦ kilbasSaigo α m l (-s)).real Set.univ = 1 := by
      have h0 := hrep.apply_zero
      simp at h0
      exact h0.symm
    rw [hrep.eq_laplaceTransform ht_pos.le, TauCeti.laplaceTransform_apply]
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
      (hrep.representsLaplaceOnIoi.integrable ht_pos)]
    have hsupp : Function.support
        (fun x : ℝ≥0 ↦ Real.exp (-(t * (x : ℝ)))) = Set.univ := by
      ext x; simp [(Real.exp_pos _).ne']
    rw [hsupp]
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hreal0 :
        (TauCeti.bernsteinMeasure fun s : ℝ ↦ kilbasSaigo α m l (-s)).real Set.univ = 0 := by
      simp [Measure.real, hzero]
    linarith

private lemma kilbasSaigo_neg_le_add_self_neg {α m l t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hl : m - 1 / α ≤ l) (ht : 0 ≤ t) :
    kilbasSaigo α m l (-t) ≤ kilbasSaigo α m (l + m) (-t) := by
  have hαl : 0 < α * l + 1 := by
    have : 0 < α * m := mul_pos hα0 hm
    have : α * (m - 1 / α) + 1 = α * m := by field_simp [hα0.ne']; ring
    nlinarith
  have hαm : 0 < α * m := mul_pos hα0 hm
  have hanti := (isContinuousCompletelyMonotoneOnIoi_kilbasSaigo_neg hα0 hα1 hm hl).antitoneOn
  rw [kilbasSaigo_add_self_neg_eq_integral_beta hα0 hm hαl t]
  have hbeta_pos : 0 < ProbabilityTheory.beta (α * l + 1) α :=
    ProbabilityTheory.beta_pos hαl hα0
  have hint_const : kilbasSaigo α m l (-t) =
      (ProbabilityTheory.beta (α * l + 1) α)⁻¹ *
        ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (α * l) * (1 - u) ^ (α - 1) * kilbasSaigo α m l (-t) := by
    rw [integral_mul_const, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hbeta_eq : (∫ u in (0 : ℝ)..1, u ^ (α * l) * (1 - u) ^ (α - 1)) =
        ProbabilityTheory.beta (α * l + 1) α := by
      simpa [add_sub_cancel_right] using
        TauCeti.integral_rpow_mul_one_sub_rpow (a := α * l + 1) (b := α) hαl hα0
    rw [hbeta_eq, inv_mul_cancel_left₀ hbeta_pos.ne']
  rw [hint_const]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hbeta_pos.le)
  have hint1 : IntegrableOn
      (fun u : ℝ ↦ u ^ (α * l) * (1 - u) ^ (α - 1) * kilbasSaigo α m l (-t))
      (Set.Ioo (0 : ℝ) 1) := by
    have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (α * l) * (1 - u) ^ (α - 1))
        (Set.Ioo (0 : ℝ) 1) := by
      simpa [add_sub_cancel_right] using
        (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := α * l + 1) (b := α)).mpr ⟨hαl, hα0⟩
    exact hbase.mul_const (kilbasSaigo α m l (-t))
  have hint2 : IntegrableOn
      (fun u : ℝ ↦ u ^ (α * l) * (1 - u) ^ (α - 1) * kilbasSaigo α m l (-(t * u ^ (α * m))))
      (Set.Ioo (0 : ℝ) 1) := by
    have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (α * l) * (1 - u) ^ (α - 1))
        (Set.Ioo (0 : ℝ) 1) := by
      simpa [add_sub_cancel_right] using
        (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := α * l + 1) (b := α)).mpr ⟨hαl, hα0⟩
    refine hbase.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hp1 : ContinuousOn (fun u : ℝ ↦ u ^ (α * l)) (Set.Ioo (0 : ℝ) 1) :=
        continuousOn_id.rpow_const fun u hu ↦ Or.inl hu.1.ne'
      have hp2 : ContinuousOn (fun u : ℝ ↦ (1 - u) ^ (α - 1)) (Set.Ioo (0 : ℝ) 1) :=
        (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦ Or.inl (sub_pos.mpr hu.2).ne'
      have hp3 : ContinuousOn (fun u : ℝ ↦ u ^ (α * m)) (Set.Ioo (0 : ℝ) 1) :=
        continuousOn_id.rpow_const fun u hu ↦ Or.inl hu.1.ne'
      have hks : ContinuousOn (fun u : ℝ ↦ kilbasSaigo α m l (-(t * u ^ (α * m))))
          (Set.Ioo (0 : ℝ) 1) :=
        (contDiff_kilbasSaigo hα0 hm l).continuous.comp_continuousOn
          (continuousOn_const.mul hp3).neg
      exact (hp1.mul hp2).mul hks
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have harg_nn : 0 ≤ t * u ^ (α * m) :=
        mul_nonneg ht (Real.rpow_nonneg hu.1.le (α * m))
      have hle1 : kilbasSaigo α m l (-(t * u ^ (α * m))) ≤ 1 :=
        kilbasSaigo_neg_le_one_of_sub_inv_le hα0 hα1 hm hl harg_nn
      have hnn0 : 0 ≤ kilbasSaigo α m l (-(t * u ^ (α * m))) :=
        kilbasSaigo_neg_nonneg hα0 hα1 hm hl harg_nn
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)) hnn0)]
      exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hu.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)) hle1
  refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun u hu ↦ ?_
  have hup : u ^ (α * m) ≤ 1 := Real.rpow_le_one hu.1.le hu.2.le hαm.le
  have hle_t : t * u ^ (α * m) ≤ t := mul_le_of_le_one_right ht hup
  have hval := hanti (Set.mem_Ici.mpr (mul_nonneg ht (Real.rpow_nonneg hu.1.le _)))
    (Set.mem_Ici.mpr ht) hle_t
  exact mul_le_mul_of_nonneg_left hval (mul_nonneg (Real.rpow_nonneg hu.1.le _)
    (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))

private lemma gamma_div_gamma_add_antitone {α x₁ x₂ : ℝ} (hα : 0 < α) (hx₁ : 0 < x₁)
    (hx : x₁ ≤ x₂) :
    Real.Gamma x₂ / Real.Gamma (x₂ + α) ≤ Real.Gamma x₁ / Real.Gamma (x₁ + α) := by
  rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hconv := Real.convexOn_log_Gamma
    have hsum : 0 < x₂ - x₁ + α := by linarith
    let θ : ℝ := α / (x₂ - x₁ + α)
    have hθ0 : 0 ≤ θ := div_nonneg hα.le hsum.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hsum).mpr (by linarith))
    have hθ_sum : θ + (1 - θ) = 1 := by ring
    have hc1 : θ * (x₂ + α) + (1 - θ) * x₁ = x₁ + α := by
      dsimp only [θ]; field_simp [hsum.ne']; ring
    have hc2 : (1 - θ) * (x₂ + α) + θ * x₁ = x₂ := by
      dsimp only [θ]; field_simp [hsum.ne']; ring
    have hi1 := hconv.2 (Set.mem_Ioi.mpr (by linarith : 0 < x₂ + α))
      (Set.mem_Ioi.mpr hx₁) hθ0 hθ1 hθ_sum
    have hi2 := hconv.2 (Set.mem_Ioi.mpr (by linarith : 0 < x₂ + α))
      (Set.mem_Ioi.mpr hx₁) hθ1 hθ0 (by ring)
    simp only [Function.comp_apply, smul_eq_mul, hc1, hc2] at hi1 hi2
    have hlog : Real.log (Real.Gamma x₂) + Real.log (Real.Gamma (x₁ + α)) ≤
        Real.log (Real.Gamma x₁) + Real.log (Real.Gamma (x₂ + α)) := by linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_add, Real.exp_add,
      Real.exp_log (Real.Gamma_pos_of_pos (by linarith : 0 < x₂)),
      Real.exp_log (Real.Gamma_pos_of_pos (by linarith : 0 < x₁ + α)),
      Real.exp_log (Real.Gamma_pos_of_pos hx₁),
      Real.exp_log (Real.Gamma_pos_of_pos (by linarith : 0 < x₂ + α))] at hexp
    exact (div_le_div_iff₀ (Real.Gamma_pos_of_pos (by linarith : 0 < x₂ + α))
      (Real.Gamma_pos_of_pos (by linarith : 0 < x₁ + α))).mpr hexp

/-- Rational upper bound for $E_{\alpha, m, l}(-t)$ (Boudabsa–Simon 2021, Proposition 2):
for $0 < \alpha < 1$, $m > 0$, $l > m - 1/\alpha$, and $t \ge 0$,
$$E_{\alpha, m, l}(-t) \le
\frac{1}{1 + \frac{\Gamma(1 + \alpha l)}{\Gamma(1 + \alpha(1 + l))} t}.$$ -/
theorem kilbasSaigo_neg_le {α m l t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (hl : m - 1 / α < l) (ht : 0 ≤ t) :
    kilbasSaigo α m l (-t) ≤
      1 / (1 + (Real.Gamma (1 + α * l) / Real.Gamma (1 + α * (1 + l))) * t) := by
  have hαl : 0 < α * l + 1 := by
    have : α * (m - 1 / α) + 1 = α * m := by field_simp [hα0.ne']; ring
    have : 0 < α * m := mul_pos hα0 hm
    nlinarith
  have hC_pos : 0 < Real.Gamma (1 + α * l) / Real.Gamma (1 + α * (1 + l)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hden_pos : 0 < 1 + (Real.Gamma (1 + α * l) / Real.Gamma (1 + α * (1 + l))) * t :=
    by positivity
  have hshift := kilbasSaigo_sub_self_neg (α := α) (m := m) (l := l + m) hα0 hm t
  simp only [add_sub_cancel_right, show l + 1 = 1 + l by ring] at hshift
  have hmono := kilbasSaigo_neg_le_add_self_neg hα0 hα1 hm hl.le ht
  have hprod_le : (Real.Gamma (1 + α * l) / Real.Gamma (1 + α * (1 + l))) * t *
      kilbasSaigo α m l (-t) ≤
      (Real.Gamma (1 + α * l) / Real.Gamma (1 + α * (1 + l))) * t *
        kilbasSaigo α m (l + m) (-t) := by gcongr
  rw [le_div_iff₀ hden_pos]
  nlinarith [show (1 - (Real.Gamma (1 + α * l) / Real.Gamma (1 + α * (1 + l))) * t *
      kilbasSaigo α m l (-t)) *
      (1 + (Real.Gamma (1 + α * l) / Real.Gamma (1 + α * (1 + l))) * t) =
      1 + (Real.Gamma (1 + α * l) / Real.Gamma (1 + α * (1 + l))) * t *
        (1 - kilbasSaigo α m l (-t) *
          (1 + (Real.Gamma (1 + α * l) / Real.Gamma (1 + α * (1 + l))) * t)) by ring]

end Real
