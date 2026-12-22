module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.DampedTrigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Uniqueness and Elementary Transforms for the Real Unilateral Laplace Transform

Establishes integrability of monomial-weighted exponential kernels on $(0, \infty)$, closed-form
real Laplace transforms for sine and cosine, and Lerch's uniqueness theorem for the unilateral
real Laplace transform sampled along arithmetic progressions $s_0 + c k$ ($k \in \mathbb{N}$).

## Main declarations

- `LaplaceTransform.integrableOn_pow_mul_exp_neg`: integrability of $u \mapsto u^n e^{-s u}$ on
  $(0, \infty)$ for $s > 0$ and $n \in \mathbb{N}$.
- `LaplaceTransform.realLaplaceTransform_sin`, `LaplaceTransform.realLaplaceTransform_cos`:
  closed-form real Laplace transforms of $t \mapsto \sin(\omega t)$ and $t \mapsto \cos(\omega t)$.
- `LaplaceTransform.realLaplaceTransform_eq_zero_of_bdd`: uniqueness for bounded continuous
  functions vanishing on an arithmetic progression $s_0 + c k$ ($s_0 > 0$, $c > 0$).
- `LaplaceTransform.realLaplaceTransform_eq_zero_of_exp_le`,
  `LaplaceTransform.realLaplaceTransform_eq_of_exp_le`: uniqueness for continuous functions of
  exponential growth $|f(u)| \le M e^{a u}$ sampled along $s_0 + c k$ ($s_0 > a$, $c > 0$).

## References

* Alex V. Plyukhin, *Nonergodic Brownian oscillator: High-frequency response*, arXiv:2304.07371
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace LaplaceTransform

open Filter MeasureTheory Set Topology
open scoped Polynomial

/-- Integrability of `u ↦ u ^ n * Real.exp (-s * u)` on `(0, ∞)` for `s > 0` and `n : ℕ`. -/
theorem integrableOn_pow_mul_exp_neg {s : ℝ} (hs : 0 < s) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-s * u)) (Ioi 0) := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hdom : IntegrableOn
      (fun u : ℝ ↦ ((n.factorial : ℝ) / (s / 2) ^ n) * Real.exp (-(s / 2) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs2) 0).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hun : 0 ≤ u ^ n := pow_nonneg (le_of_lt hu) n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hun (Real.exp_pos _).le)]
  have hexp := Real.pow_div_factorial_le_exp (s / 2 * u) (mul_nonneg hs2.le (le_of_lt hu)) n
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hs2n : (0 : ℝ) < (s / 2) ^ n := pow_pos hs2 n
  have hpow : u ^ n ≤ (n.factorial : ℝ) / (s / 2) ^ n * Real.exp (s / 2 * u) := by
    rw [div_le_iff₀ hfac] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ hs2n]
    calc
      u ^ n * (s / 2) ^ n = (s / 2 * u) ^ n := by ring
      _ ≤ Real.exp (s / 2 * u) * n.factorial := hexp
      _ = (n.factorial : ℝ) * Real.exp (s / 2 * u) := by ring
  calc
    u ^ n * Real.exp (-s * u)
      ≤ ((n.factorial : ℝ) / (s / 2) ^ n * Real.exp (s / 2 * u)) * Real.exp (-s * u) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = ((n.factorial : ℝ) / (s / 2) ^ n) * Real.exp (-(s / 2) * u) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

/-- Closed-form real Laplace transform of `t ↦ Real.sin (ω * t)` for `s > 0`. -/
theorem realLaplaceTransform_sin {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    realLaplaceTransform (fun t : ℝ ↦ Real.sin (ω * t)) s = ω / (s ^ 2 + ω ^ 2) := by
  rw [realLaplaceTransform_def]
  exact Real.integral_Ioi_exp_neg_mul_sin hs ω

/-- Closed-form real Laplace transform of `t ↦ Real.cos (ω * t)` for `s > 0`. -/
theorem realLaplaceTransform_cos {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    realLaplaceTransform (fun t : ℝ ↦ Real.cos (ω * t)) s = s / (s ^ 2 + ω ^ 2) := by
  rw [realLaplaceTransform_def]
  exact Real.integral_Ioi_exp_neg_mul_cos hs ω

private lemma eqOn_Icc_zero_one_of_moments_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1))
    (hmom : ∀ k : ℕ, ∫ y in Icc (0 : ℝ) 1, y ^ k * g y = 0) :
    EqOn g 0 (Icc 0 1) := by
  have hpoly : ∀ p : ℝ[X], ∫ y in Icc (0 : ℝ) 1, p.eval y * g y = 0 := by
    intro p
    refine Polynomial.induction_on' p (fun q r hq hr ↦ ?_) (fun n a ↦ ?_)
    · have hq_int : IntegrableOn (fun y : ℝ ↦ q.eval y * g y) (Icc 0 1) :=
        (q.continuous.continuousOn.mul hg_cont).integrableOn_Icc
      have hr_int : IntegrableOn (fun y : ℝ ↦ r.eval y * g y) (Icc 0 1) :=
        (r.continuous.continuousOn.mul hg_cont).integrableOn_Icc
      simp_rw [Polynomial.eval_add, add_mul]
      rw [integral_add hq_int hr_int, hq, hr, add_zero]
    · have hrew : (fun y : ℝ ↦ (Polynomial.monomial n a).eval y * g y) =
          fun y : ℝ ↦ a * (y ^ n * g y) := by
        ext y
        simp [Polynomial.eval_monomial, mul_assoc]
      rw [hrew, integral_const_mul, hmom n, mul_zero]
  have hg2_int : IntegrableOn (fun y : ℝ ↦ g y * g y) (Icc 0 1) :=
    (hg_cont.mul hg_cont).integrableOn_Icc
  have hnonneg : 0 ≤ ∫ y in Icc (0 : ℝ) 1, g y * g y :=
    setIntegral_nonneg measurableSet_Icc fun y _ ↦ mul_self_nonneg (g y)
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hg_cont
  set K : ℝ := |C| + 1
  have hK_pos : 0 < K := by positivity
  have hK_bound : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ K := fun y hy ↦
    (hC y hy).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  have hle_eps : ∀ ε : ℝ, 0 < ε → ∫ y in Icc (0 : ℝ) 1, g y * g y ≤ ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg_cont (ε / K)
      (div_pos hε hK_pos)
    have hp_int : IntegrableOn (fun y : ℝ ↦ p.eval y * g y) (Icc 0 1) :=
      (p.continuous.continuousOn.mul hg_cont).integrableOn_Icc
    have hsub : ∫ y in Icc (0 : ℝ) 1, g y * g y =
        ∫ y in Icc (0 : ℝ) 1, (g y - p.eval y) * g y := by
      have hrew : (fun y : ℝ ↦ (g y - p.eval y) * g y) =
          fun y : ℝ ↦ g y * g y - p.eval y * g y := by
        ext y
        ring
      rw [hrew, integral_sub hg2_int hp_int, hpoly p, sub_zero]
    have hnorm : ‖∫ y in Icc (0 : ℝ) 1, (g y - p.eval y) * g y‖ ≤
        ε * volume.real (Icc (0 : ℝ) 1) := by
      refine norm_setIntegral_le_of_norm_le_const (by simp) fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
      calc
        |p.eval y - g y| * |g y| ≤ (ε / K) * K :=
          mul_le_mul (hp y hy).le (hK_bound y hy) (abs_nonneg _) (by positivity)
        _ = ε := div_mul_cancel₀ ε hK_pos.ne'
    rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero, mul_one] at hnorm
    exact hsub ▸ (le_abs_self _).trans hnorm
  have hint_zero : ∫ y in Icc (0 : ℝ) 1, g y * g y = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle_eps ε hε) hnonneg
  have hae : (fun y : ℝ ↦ g y * g y) =ᵐ[volume.restrict (Icc 0 1)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun y ↦ mul_self_nonneg (g y)) hg2_int).mp hint_zero
  have heqOn := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae
    (hg_cont.mul hg_cont) continuousOn_const
  intro y hy
  exact mul_self_eq_zero.mp (heqOn hy)

private lemma image_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    (fun u : ℝ ↦ Real.exp (-c * u)) '' Ioi 0 = Ioo 0 1 := by
  ext y
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    nlinarith
  · rintro ⟨hy0, hy1⟩
    refine ⟨-Real.log y / c, div_pos (neg_pos.mpr (Real.log_neg hy0 hy1)) hc, ?_⟩
    have hc0 : c ≠ 0 := hc.ne'
    rw [show -c * (-Real.log y / c) = Real.log y by field_simp [hc0], Real.exp_log hy0]

private lemma continuousOn_dampedLogProfile {h : ℝ → ℝ} (hh_cont : Continuous h)
    {M c s₁ : ℝ} (hM : ∀ u : ℝ, 0 ≤ u → |h u| ≤ M) (hc : 0 < c) (hs₁ : c < s₁) :
    ContinuousOn
      (fun y : ℝ ↦ if y ≤ 0 then (0 : ℝ) else y ^ (s₁ / c - 1) * h (-Real.log y / c))
      (Icc 0 1) := by
  set α : ℝ := s₁ / c - 1
  have hα : 0 < α := sub_pos.mpr ((one_lt_div hc).mpr hs₁)
  have hM0 : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0 le_rfl)
  intro y₀ hy₀
  rcases eq_or_ne y₀ 0 with rfl | hyne
  · have hzero :
        (if (0 : ℝ) ≤ 0 then (0 : ℝ) else (0 : ℝ) ^ α * h (-Real.log 0 / c)) = 0 := by simp
    rw [ContinuousWithinAt, hzero]
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ M * y ^ α) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rcases le_or_gt y 0 with hy0 | hy0
      · have hyval : (if y ≤ 0 then (0 : ℝ) else y ^ α * h (-Real.log y / c)) = 0 := by
          simp [hy0]
        rw [hyval, norm_zero]
        exact mul_nonneg hM0 (Real.rpow_nonneg hy.1 α)
      · rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hy0 (not_lt.mpr hle)),
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy0.le α)]
        have hu0 : 0 ≤ -Real.log y / c :=
          div_nonneg (neg_nonneg.mpr (Real.log_nonpos hy0.le hy.2)) hc.le
        calc
          y ^ α * |h (-Real.log y / c)| ≤ y ^ α * M :=
            mul_le_mul_of_nonneg_left (hM _ hu0) (Real.rpow_nonneg hy0.le α)
          _ = M * y ^ α := mul_comm _ _
    · have hcont : Continuous (fun y : ℝ ↦ M * y ^ α) :=
        continuous_const.mul (Real.continuous_rpow_const hα.le)
      have hval : M * (0 : ℝ) ^ α = 0 := by rw [Real.zero_rpow hα.ne', mul_zero]
      exact (hval ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  · have hy₀_pos : 0 < y₀ := lt_of_le_of_ne hy₀.1 (Ne.symm hyne)
    let f₁ : ℝ → ℝ := fun y ↦ y ^ α * h (-Real.log y / c)
    have hf₁_cont : ContinuousAt f₁ y₀ :=
      (Real.continuous_rpow_const hα.le).continuousAt.mul
        (hh_cont.continuousAt.comp ((Real.continuousAt_log hy₀_pos.ne').neg.div_const c))
    have hfg :
        (fun y : ℝ ↦ if y ≤ 0 then (0 : ℝ) else y ^ α * h (-Real.log y / c)) =ᶠ[𝓝 y₀] f₁ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy₀_pos) fun y hy ↦
        ite_eq_right_iff.mpr fun hle ↦ absurd hy (not_lt.mpr hle)
    exact (hf₁_cont.congr hfg.symm).continuousWithinAt

/-- Uniqueness of the unilateral real Laplace transform for bounded continuous functions vanishing
on an arithmetic progression `s₀ + c * k` (`s₀ > 0`, `c > 0`). -/
theorem realLaplaceTransform_eq_zero_of_bdd {h : ℝ → ℝ} (hh_cont : Continuous h)
    {M : ℝ} (hM : ∀ u : ℝ, 0 ≤ u → |h u| ≤ M) {s₀ c : ℝ} (hs₀ : 0 < s₀) (hc : 0 < c)
    (hlap : ∀ k : ℕ, realLaplaceTransform h (s₀ + c * (k : ℝ)) = 0) :
    ∀ u : ℝ, 0 ≤ u → h u = 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 - s₀ / c)
  set s₁ : ℝ := s₀ + c * (m : ℝ)
  set α : ℝ := s₁ / c - 1
  have hs₁ : c < s₁ := by
    have h1 : 1 < s₀ / c + (m : ℝ) := by linarith
    have h2 : 1 * c < (s₀ / c + (m : ℝ)) * c := mul_lt_mul_of_pos_right h1 hc
    have hc0 : c ≠ 0 := hc.ne'
    have h3 : (s₀ / c + (m : ℝ)) * c = s₁ := by
      dsimp [s₁]
      field_simp [hc0]
    linarith
  have hα : 0 < α := sub_pos.mpr ((one_lt_div hc).mpr hs₁)
  let g0 : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else y ^ α * h (-Real.log y / c)
  have hg0_cont : ContinuousOn g0 (Icc 0 1) :=
    continuousOn_dampedLogProfile hh_cont hM hc hs₁
  have hmom : ∀ k : ℕ, ∫ y in Icc (0 : ℝ) 1, y ^ k * g0 y = 0 := by
    intro k
    rw [integral_Icc_eq_integral_Ioo, ← image_exp_neg_mul_Ioi hc]
    have hderiv : ∀ u ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-c * x)) (-c * Real.exp (-c * u)) (Ioi 0) u := by
      intro u _
      have hd := ((hasDerivAt_id u).const_mul (-c)).exp
      simpa [mul_comm] using hd.hasDerivWithinAt
    have hinj : InjOn (fun x : ℝ ↦ Real.exp (-c * x)) (Ioi 0) := by
      intro u₁ _ u₂ _ hu
      have h1 : -c * u₁ = -c * u₂ := Real.exp_injective hu
      exact mul_left_cancel₀ (neg_ne_zero.mpr hc.ne') h1
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ |-c * Real.exp (-c * u)| •
          ((Real.exp (-c * u)) ^ k * g0 (Real.exp (-c * u))))
        (fun u : ℝ ↦ c * (Real.exp (-(s₀ + c * ((k + m : ℕ) : ℝ)) * u) * h u))
        (Ioi 0) := by
      intro u _
      have hexp_pos : 0 < Real.exp (-c * u) := Real.exp_pos (-c * u)
      have habs : |-c * Real.exp (-c * u)| = c * Real.exp (-c * u) := by
        rw [abs_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hexp_pos)]
        ring
      have hg0_val : g0 (Real.exp (-c * u)) = (Real.exp (-c * u)) ^ α * h u := by
        dsimp [g0]
        rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hexp_pos (not_lt.mpr hle)), Real.log_exp]
        have hc0 : c ≠ 0 := hc.ne'
        rw [show -(-c * u) / c = u by field_simp [hc0]]
      dsimp only
      rw [smul_eq_mul, habs, hg0_val]
      have hpowk : (Real.exp (-c * u)) ^ k = Real.exp ((k : ℝ) * (-c * u)) :=
        (Real.exp_natCast_mul k (-c * u)).symm
      have hpowa : (Real.exp (-c * u)) ^ α = Real.exp ((-c * u) * α) :=
        (Real.exp_mul (-c * u) α).symm
      rw [hpowk, hpowa]
      have hexp_eq : Real.exp (-c * u) *
          (Real.exp ((k : ℝ) * (-c * u)) * Real.exp ((-c * u) * α)) =
          Real.exp (-(s₀ + c * ((k + m : ℕ) : ℝ)) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [α, s₁]
        have hc0 : c ≠ 0 := hc.ne'
        push_cast
        field_simp [hc0]
        ring
      calc
        c * Real.exp (-c * u) *
            (Real.exp ((k : ℝ) * (-c * u)) * (Real.exp ((-c * u) * α) * h u))
          = c * ((Real.exp (-c * u) *
              (Real.exp ((k : ℝ) * (-c * u)) * Real.exp ((-c * u) * α))) * h u) := by ring
        _ = c * (Real.exp (-(s₀ + c * ((k + m : ℕ) : ℝ)) * u) * h u) := by rw [hexp_eq]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      ← realLaplaceTransform_def, hlap (k + m), mul_zero]
  have hg0_zero : EqOn g0 0 (Icc 0 1) := eqOn_Icc_zero_one_of_moments_zero hg0_cont hmom
  intro u hu
  set y : ℝ := Real.exp (-c * u)
  have hy_pos : 0 < y := Real.exp_pos (-c * u)
  have hy_le : y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hy_zero : g0 y = 0 := hg0_zero ⟨hy_pos.le, hy_le⟩
  have hg0_eval : g0 y = y ^ α * h u := by
    dsimp [g0, y]
    rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hy_pos (not_lt.mpr hle)), Real.log_exp]
    have hc0 : c ≠ 0 := hc.ne'
    rw [show -(-c * u) / c = u by field_simp [hc0]]
  rw [hg0_eval] at hy_zero
  exact (mul_eq_zero.mp hy_zero).resolve_left (Real.rpow_pos_of_pos hy_pos α).ne'

private lemma integrableOn_exp_neg_mul_of_exp_le {f : ℝ → ℝ} (hf_cont : Continuous f)
    {M a s : ℝ} (hM : ∀ u : ℝ, 0 ≤ u → |f u| ≤ M * Real.exp (a * u)) (has : a < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * f u) (Ioi 0) := by
  have hsa : -(s - a) < 0 := by linarith
  have hdom : IntegrableOn (fun u : ℝ ↦ M * Real.exp (-(s - a) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi hsa 0).const_mul M
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-s * u) * |f u| ≤ Real.exp (-s * u) * (M * Real.exp (a * u)) :=
      mul_le_mul_of_nonneg_left (hM u (le_of_lt hu)) (Real.exp_pos _).le
    _ = M * (Real.exp (-s * u) * Real.exp (a * u)) := by ring
    _ = M * Real.exp (-(s - a) * u) := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- Uniqueness of the unilateral real Laplace transform for continuous functions of exponential
growth `|f u| ≤ M * Real.exp (a * u)` vanishing on `s₀ + c * k` (`a < s₀`, `c > 0`). -/
theorem realLaplaceTransform_eq_zero_of_exp_le {f : ℝ → ℝ} (hf_cont : Continuous f)
    {M a : ℝ} (hM : ∀ u : ℝ, 0 ≤ u → |f u| ≤ M * Real.exp (a * u)) {s₀ c : ℝ}
    (hs₀ : a < s₀) (hc : 0 < c)
    (hlap : ∀ k : ℕ, realLaplaceTransform f (s₀ + c * (k : ℝ)) = 0) :
    ∀ u : ℝ, 0 ≤ u → f u = 0 := by
  let h : ℝ → ℝ := fun u ↦ Real.exp (-a * u) * f u
  have hh_cont : Continuous h := by fun_prop
  have hh_bdd : ∀ u : ℝ, 0 ≤ u → |h u| ≤ M := by
    intro u hu
    dsimp [h]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-a * u) * |f u| ≤ Real.exp (-a * u) * (M * Real.exp (a * u)) :=
        mul_le_mul_of_nonneg_left (hM u hu) (Real.exp_pos _).le
      _ = M * (Real.exp (-a * u) * Real.exp (a * u)) := by ring
      _ = M := by
        rw [← Real.exp_add, show -a * u + a * u = 0 by ring, Real.exp_zero, mul_one]
  have hlap_h : ∀ k : ℕ, realLaplaceTransform h ((s₀ - a) + c * (k : ℝ)) = 0 := by
    intro k
    rw [realLaplaceTransform_def]
    have hrew : (fun u : ℝ ↦ Real.exp (-((s₀ - a) + c * (k : ℝ)) * u) * h u) =
        fun u : ℝ ↦ Real.exp (-(s₀ + c * (k : ℝ)) * u) * f u := by
      ext u
      dsimp [h]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hrew, ← realLaplaceTransform_def, hlap k]
  have hh_zero : ∀ u : ℝ, 0 ≤ u → h u = 0 :=
    realLaplaceTransform_eq_zero_of_bdd hh_cont hh_bdd (sub_pos.mpr hs₀) hc hlap_h
  intro u hu
  exact (mul_eq_zero.mp (hh_zero u hu)).resolve_left (Real.exp_ne_zero _)

/-- Uniqueness of the unilateral real Laplace transform: two continuous functions of exponential
growth `|f u|, |g u| ≤ M * Real.exp (a * u)` whose real Laplace transforms agree on an arithmetic
progression `s₀ + c * k` (`a < s₀`, `c > 0`) coincide on `[0, ∞)`. -/
theorem realLaplaceTransform_eq_of_exp_le {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hg_cont : Continuous g) {M a : ℝ}
    (hfM : ∀ u : ℝ, 0 ≤ u → |f u| ≤ M * Real.exp (a * u))
    (hgM : ∀ u : ℝ, 0 ≤ u → |g u| ≤ M * Real.exp (a * u)) {s₀ c : ℝ}
    (hs₀ : a < s₀) (hc : 0 < c)
    (hlap : ∀ k : ℕ, realLaplaceTransform f (s₀ + c * (k : ℝ)) =
      realLaplaceTransform g (s₀ + c * (k : ℝ))) :
    ∀ u : ℝ, 0 ≤ u → f u = g u := by
  have hd_cont : Continuous (fun u : ℝ ↦ f u - g u) := hf_cont.sub hg_cont
  have hdM : ∀ u : ℝ, 0 ≤ u → |f u - g u| ≤ (2 * M) * Real.exp (a * u) := by
    intro u hu
    calc
      |f u - g u| ≤ |f u| + |g u| := abs_sub (f u) (g u)
      _ ≤ M * Real.exp (a * u) + M * Real.exp (a * u) := add_le_add (hfM u hu) (hgM u hu)
      _ = (2 * M) * Real.exp (a * u) := by ring
  have hlap_d : ∀ k : ℕ, realLaplaceTransform (fun u : ℝ ↦ f u - g u) (s₀ + c * (k : ℝ)) = 0 := by
    intro k
    set s : ℝ := s₀ + c * (k : ℝ)
    have has : a < s := by
      have hck : 0 ≤ c * (k : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg k)
      linarith
    have hf_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * f u) (Ioi 0) :=
      integrableOn_exp_neg_mul_of_exp_le hf_cont hfM has
    have hg_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * g u) (Ioi 0) :=
      integrableOn_exp_neg_mul_of_exp_le hg_cont hgM has
    rw [realLaplaceTransform_def]
    have hrew : (fun u : ℝ ↦ Real.exp (-s * u) * (f u - g u)) =
        fun u : ℝ ↦ Real.exp (-s * u) * f u - Real.exp (-s * u) * g u := by
      ext u
      ring
    rw [hrew, integral_sub hf_int hg_int, ← realLaplaceTransform_def, ← realLaplaceTransform_def,
      hlap k, sub_self]
  intro u hu
  exact sub_eq_zero.mp (realLaplaceTransform_eq_zero_of_exp_le hd_cont hdM hs₀ hc hlap_d u hu)

end LaplaceTransform

end
