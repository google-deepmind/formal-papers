module

public import PaperLib.Analysis.SemilinearEllipticSplitting.MassMinimization

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-!
# Euler--Lagrange Equation and Modulus Symmetry for Mass-Sphere Minimizers

Every minimizer of $E_\infty$ on the $L^2$-mass sphere $S_\rho(\mathbb{R}^N)$ satisfies the
autonomous focusing NLS Euler--Lagrange equation $-\Delta u + \lambda u = |u|^{p-2} u$ weakly with
strictly positive Lagrange multiplier $\lambda > 0$. Moreover, the pointwise absolute value $|u|$
belongs to $H^1(\mathbb{R}^N)$, preserves $S_\rho(\mathbb{R}^N)$, does not increase $E_\infty$,
and for any minimizer $u$ solves the same equation with the same frequency $\lambda > 0$.

## Main declarations

* `TauCeti.exists_pos_freq_isAutonomousLimitSol_of_minimizer`: Euler--Lagrange equation with
  $\lambda > 0$ for every mass-sphere minimizer.
* `TauCeti.absW1p0`: pointwise absolute value $|u| \in H^1(\mathbb{R}^N)$.
* `TauCeti.value_absW1p0_ae`, `TauCeti.norm_value_absW1p0`, `TauCeti.norm_gradient_absW1p0_le`,
  `TauCeti.autonomousEnergy_absW1p0_le`: $L^2$, Dirichlet, and energy properties of `absW1p0`.
* `TauCeti.absW1p0_minimizer_and_sol`: minimizer and Euler--Lagrange preservation under `absW1p0`.
-/

public section
noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Euler--Lagrange equation via mass-sphere variations -/

section EulerLagrange

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |x| ^ (p - 2) * x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-x) ^ (p - 1) * (-1)) x := by
      have h1 := (Real.hasDerivAt_rpow_const (p := p) (x := -x) (Or.inl hpos.ne')).comp x
        (hasDerivAt_id x).neg
      simpa only [Function.comp_def, id_eq] using h1
    have heq : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 x] (fun t : ℝ ↦ (-t) ^ p) :=
      (isOpen_Iio.eventually_mem hx).mono fun t ht ↦ by dsimp only; rw [abs_of_neg ht]
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_neg hx]
    have hpow : (-x) ^ (p - 2) * (-x) = (-x) ^ (p - 1) := by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [← hpow]
    ring
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have habs : Tendsto (abs : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa only [abs_zero] using continuous_abs.tendsto (0 : ℝ)
        have hc := (Real.continuousAt_rpow_const (0 : ℝ) (p - 1)
          (Or.inr (by linarith))).tendsto.comp habs
        simpa only [Function.comp_def, Real.zero_rpow (by linarith : p - 1 ≠ 0)] using hc
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    simp only [zero_add, abs_zero, Real.zero_rpow (zero_lt_two.trans hp).ne', sub_zero,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
    rw [← div_eq_inv_mul, div_le_iff₀ ht_pos,
      show |t| ^ (p - 1) * |t| = |t| ^ p by
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ht_pos, Real.rpow_one]]
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x := by
      simpa using Real.hasDerivAt_rpow_const (p := p) (x := x) (Or.inl hx.ne')
    have heq : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 x] (fun t : ℝ ↦ t ^ p) :=
      (isOpen_Ioi.eventually_mem hx).mono fun t ht ↦ by dsimp only; rw [abs_of_pos ht]
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_pos hx, mul_assoc, show x ^ (p - 2) * x = x ^ (p - 1) by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]]

private lemma abs_rpow_deriv_bound {p a b t : ℝ} (hp : 2 < p) (ht : |t| ≤ 1) :
    ‖p * |a + t * b| ^ (p - 2) * (a + t * b) * b‖ ≤
      p * (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hab : |a + t * b| ≤ 2 * max |a| |b| := by
    have h1 : |a + t * b| ≤ |a| + |t * b| := abs_add_le _ _
    have h2 : |t * b| ≤ |b| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht
    linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have hnorm : ‖p * |a + t * b| ^ (p - 2) * (a + t * b) * b‖ =
      p * |a + t * b| ^ (p - 1) * |b| := by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hp0,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hz : |a + t * b| = 0
    · rw [hz, Real.zero_rpow (by linarith : p - 1 ≠ 0)]; ring
    · have hpos : 0 < |a + t * b| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
      have hpow : |a + t * b| ^ (p - 2) * |a + t * b| = |a + t * b| ^ (p - 1) := by
        conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      calc p * |a + t * b| ^ (p - 2) * |a + t * b| * |b|
          = p * (|a + t * b| ^ (p - 2) * |a + t * b|) * |b| := by ring
        _ = p * |a + t * b| ^ (p - 1) * |b| := by rw [hpow]
  rw [hnorm]
  have hm_nn : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg _)
  have hm_pow : (max |a| |b|) ^ p ≤ |a| ^ p + |b| ^ p := by
    rcases le_total |a| |b| with hfg | hgf
    · rw [max_eq_right hfg]; linarith [Real.rpow_nonneg (abs_nonneg a) p]
    · rw [max_eq_left hgf]; linarith [Real.rpow_nonneg (abs_nonneg b) p]
  calc p * |a + t * b| ^ (p - 1) * |b|
      ≤ p * (2 * max |a| |b|) ^ (p - 1) * max |a| |b| := by
        gcongr
        · linarith
        · exact le_max_right _ _
    _ = p * (2 : ℝ) ^ (p - 1) * (max |a| |b|) ^ p := by
        rw [Real.mul_rpow zero_le_two hm_nn]
        by_cases hm0 : max |a| |b| = 0
        · rw [hm0, Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow hp0.ne']; ring
        · have hmp : 0 < max |a| |b| := lt_of_le_of_ne hm_nn (Ne.symm hm0)
          have h1 : (max |a| |b|) ^ (p - 1) * max |a| |b| = (max |a| |b|) ^ p := by
            conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hmp, Real.rpow_one]
          calc p * ((2 : ℝ) ^ (p - 1) * (max |a| |b|) ^ (p - 1)) * max |a| |b|
              = p * (2 : ℝ) ^ (p - 1) * ((max |a| |b|) ^ (p - 1) * max |a| |b|) := by ring
            _ = p * (2 : ℝ) ^ (p - 1) * (max |a| |b|) ^ p := by rw [h1]
    _ ≤ p * (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by gcongr

private lemma hasDerivAt_integral_abs_rpow_linear {N : ℕ} {p : ℝ} (hp : 2 < p)
    {f g : ℝ^[N] → ℝ} (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hf_int : Integrable (fun x : ℝ^[N] ↦ |f x| ^ p) volume)
    (hg_int : Integrable (fun x : ℝ^[N] ↦ |g x| ^ p) volume) :
    Integrable (fun x : ℝ^[N] ↦ |f x| ^ (p - 2) * f x * g x) volume ∧
    HasDerivAt (fun t : ℝ ↦ ∫ x : ℝ^[N], |f x + t * g x| ^ p)
      (p * ∫ x : ℝ^[N], |f x| ^ (p - 2) * f x * g x) 0 := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (fun x : ℝ^[N] ↦ |f x + t * g x| ^ p) volume :=
    fun t ↦ (((hf_m.add (hg_m.const_mul t)).norm).aemeasurable.pow_const p).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ^[N] ↦ p * |f x| ^ (p - 2) * f x * g x) volume :=
    (((((hf_m.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable).const_mul p).mul hf_m).mul
      hg_m)
  have hbound : ∀ x : ℝ^[N], ∀ t ∈ closedBall (0 : ℝ) 1,
      ‖p * |f x + t * g x| ^ (p - 2) * (f x + t * g x) * g x‖ ≤
        p * (2 : ℝ) ^ (p - 1) * (|f x| ^ p + |g x| ^ p) := fun x t ht ↦
    abs_rpow_deriv_bound hp (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht)
  have hdiff : ∀ x : ℝ^[N], ∀ t ∈ closedBall (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ |f x + s * g x| ^ p)
        (p * |f x + t * g x| ^ (p - 2) * (f x + t * g x) * g x) t := fun x t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ f x + s * g x) (g x) t := by
      simpa using ((hasDerivAt_id t).mul_const (g x)).const_add (f x)
    exact (hasDerivAt_abs_rpow hp (f x + t * g x)).comp t hlin
  obtain ⟨hint_p, hderiv_p⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall hF_meas)
    (by simpa only [zero_mul, add_zero] using hf_int)
    (by simpa only [zero_mul, add_zero] using hF'_meas)
    (Eventually.of_forall hbound)
    ((hf_int.add hg_int).const_mul _)
    (Eventually.of_forall hdiff)
  refine ⟨(hint_p.const_mul (1 / p)).congr (Eventually.of_forall fun x ↦ by
    simp only [zero_mul, add_zero]; field_simp [hp0.ne']), ?_⟩
  refine hderiv_p.congr_deriv ?_
  simp only [zero_mul, add_zero]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

private lemma norm_smul_add_smul_sq_hilbert {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x y : F) (s t : ℝ) :
    ‖s • (x + t • y)‖ ^ 2 = s ^ 2 * (‖x‖ ^ 2 + 2 * t * ⟪x, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma ae_eq_volume_of_restrict_top {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g) : f =ᵐ[volume] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma aestronglyMeasurable_volume_of_restrict_top {N : ℕ} {α : Type*} [TopologicalSpace α]
    {f : ℝ^[N] → α} (h : AEStronglyMeasurable f (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) :
    AEStronglyMeasurable f volume := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma setIntegral_top_eq {N : ℕ} (f : ℝ^[N] → ℝ) :
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), f x) = ∫ x : ℝ^[N], f x := by
  rw [Opens.coe_top, setIntegral_univ]

private lemma autonomousEnergy_top_eq {N : ℕ} (p : ℝ) (u : H₀¹(⊤Ω[N])) :
    autonomousEnergy ⊤Ω[N] p u =
      (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 -
        (1 / p) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  rw [autonomousEnergy_def]
  exact congrArg (fun I : ℝ ↦ (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 - (1 / p) * I)
    (setIntegral_top_eq _)

private lemma isAutonomousLimitSol_top_of_eq {N : ℕ} {p lam : ℝ} {u : H₀¹(⊤Ω[N])}
    (h : ∀ v : H₀¹(⊤Ω[N]),
      Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x) volume ∧
      ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ +
        lam * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ =
        ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x) :
    IsAutonomousLimitSol p lam u :=
  isAutonomousLimitSol_iff.mpr <| isWeakSchrodingerSol_iff.mpr fun v ↦
    ⟨by simp only [Pi.zero_apply, zero_mul]; exact integrable_zero ℝ^[N] ℝ _,
      (h v).1.integrableOn,
      by
        have h0 : (∫ x in (⊤Ω[N] : Set ℝ^[N]),
            (0 : ℝ^[N] → ℝ) x * W1p.value (u : H¹(⊤Ω[N])) x *
              W1p.value (v : H¹(⊤Ω[N])) x) = 0 := by
          simp only [Pi.zero_apply, zero_mul, integral_zero]
        have h1 := setIntegral_top_eq (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x)
        have h2 := (h v).2
        linarith⟩

private lemma exists_w1p0_lincomb {N : ℕ} (s t : ℝ) (u v : H₀¹(⊤Ω[N])) :
    ∃ w : H₀¹(⊤Ω[N]),
      W1p.value (w : H¹(⊤Ω[N])) =
        s • (W1p.value (u : H¹(⊤Ω[N])) + t • W1p.value (v : H¹(⊤Ω[N]))) ∧
      W1p.gradient (w : H¹(⊤Ω[N])) =
        s • (W1p.gradient (u : H¹(⊤Ω[N])) + t • W1p.gradient (v : H¹(⊤Ω[N]))) := by
  refine ⟨⟨s • ((u : H¹(⊤Ω[N])) + t • (v : H¹(⊤Ω[N]))),
    Submodule.smul_mem _ s (Submodule.add_mem _ u.property
        (Submodule.smul_mem _ t v.property))⟩, ?_, ?_⟩
  · change W1p.value (s • ((u : H¹(⊤Ω[N])) + t • (v : H¹(⊤Ω[N])))) = _
    rw [map_smul, map_add, map_smul]
  · change W1p.gradient (s • ((u : H¹(⊤Ω[N])) + t • (v : H¹(⊤Ω[N])))) = _
    rw [map_smul, map_add, map_smul]

private lemma value_ae_of_eq_lincomb {N : ℕ} {s t : ℝ} {w u v : H₀¹(⊤Ω[N])}
    (hval : W1p.value (w : H¹(⊤Ω[N])) =
      s • (W1p.value (u : H¹(⊤Ω[N])) + t • W1p.value (v : H¹(⊤Ω[N])))) :
    (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ s * (W1p.value (u : H¹(⊤Ω[N])) x + t * W1p.value (v : H¹(⊤Ω[N])) x) := by
  rw [hval]
  have hs := ae_eq_volume_of_restrict_top
    (Lp.coeFn_smul s (W1p.value (u : H¹(⊤Ω[N])) + t • W1p.value (v : H¹(⊤Ω[N]))))
  have ha := ae_eq_volume_of_restrict_top
    (Lp.coeFn_add (W1p.value (u : H¹(⊤Ω[N]))) (t • W1p.value (v : H¹(⊤Ω[N]))))
  have ht := ae_eq_volume_of_restrict_top
    (Lp.coeFn_smul t (W1p.value (v : H¹(⊤Ω[N]))))
  filter_upwards [hs, ha, ht] with x hsx hax htx
  rw [hsx, Pi.smul_apply, smul_eq_mul, hax, Pi.add_apply, htx, Pi.smul_apply, smul_eq_mul]

private lemma autonomousEnergy_of_eq_lincomb {N : ℕ} {p s t : ℝ} (hs : 0 < s) {w u v : H₀¹(⊤Ω[N])}
    (hval : W1p.value (w : H¹(⊤Ω[N])) =
      s • (W1p.value (u : H¹(⊤Ω[N])) + t • W1p.value (v : H¹(⊤Ω[N]))))
    (hgrad : W1p.gradient (w : H¹(⊤Ω[N])) =
      s • (W1p.gradient (u : H¹(⊤Ω[N])) + t • W1p.gradient (v : H¹(⊤Ω[N])))) :
    autonomousEnergy ⊤Ω[N] p w =
      (1 / 2 : ℝ) * s ^ 2 *
        (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
          2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ +
          t ^ 2 * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2) -
      (1 / p) * s ^ p *
        ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x + t * W1p.value (v : H¹(⊤Ω[N])) x| ^ p := by
  have hg : ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 =
      s ^ 2 * (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
        2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ +
        t ^ 2 * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2) := by
    rw [hgrad]
    exact norm_smul_add_smul_sq_hilbert _ _ s t
  have hi : (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) =
      s ^ p * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x + t * W1p.value (v : H¹(⊤Ω[N])) x| ^ p := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((value_ae_of_eq_lincomb hval).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx, abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg _)]
  calc autonomousEnergy ⊤Ω[N] p w
      = (1 / 2 : ℝ) * ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 -
          (1 / p) * ∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p :=
        autonomousEnergy_top_eq p w
    _ = (1 / 2 : ℝ) * (s ^ 2 * (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
          2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ +
          t ^ 2 * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2)) -
          (1 / p) * (s ^ p * ∫ x : ℝ^[N],
            |W1p.value (u : H¹(⊤Ω[N])) x + t * W1p.value (v : H¹(⊤Ω[N])) x| ^ p) :=
        congrArg₂ (fun a b : ℝ ↦ (1 / 2 : ℝ) * a - (1 / p) * b) hg hi
    _ = _ := by ring

private lemma mem_massSphere_of_eq_lincomb {N : ℕ} {ρ t : ℝ} (hρ : 0 < ρ) {w u v : H₀¹(⊤Ω[N])}
    (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (ht : 0 < ρ ^ 2 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ +
      t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2)
    (hval : W1p.value (w : H¹(⊤Ω[N])) =
      (ρ / √(ρ ^ 2 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ +
        t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2)) •
        (W1p.value (u : H¹(⊤Ω[N])) + t • W1p.value (v : H¹(⊤Ω[N])))) :
    w ∈ massSphere ⊤Ω[N] ρ := by
  rw [mem_massSphere_iff]
  have hsq : ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 = ρ ^ 2 := by
    rw [hval, norm_smul_add_smul_sq_hilbert, mem_massSphere_iff.mp hu_sph, div_pow,
      Real.sq_sqrt ht.le, div_mul_cancel₀ _ ht.ne']
  nlinarith [norm_nonneg (W1p.value (w : H¹(⊤Ω[N])))]

private lemma lagrange_scalar_of_ineq {p ρ G₀ G₁ G₂ V₁ V₂ I₀ I₁ : ℝ}
    (hp : 0 < p) (hρ : 0 < ρ) {I_fn : ℝ → ℝ}
    (hI0 : I_fn 0 = I₀) (hdI : HasDerivAt I_fn (p * I₁) 0)
    (hle : ∀ t : ℝ, 0 < ρ ^ 2 + 2 * t * V₁ + t ^ 2 * V₂ →
      (1 / 2 : ℝ) * G₀ - (1 / p) * I₀ ≤
        (1 / 2 : ℝ) * (ρ / √(ρ ^ 2 + 2 * t * V₁ + t ^ 2 * V₂)) ^ 2 *
          (G₀ + 2 * t * G₁ + t ^ 2 * G₂) -
        (1 / p) * (ρ / √(ρ ^ 2 + 2 * t * V₁ + t ^ 2 * V₂)) ^ p * I_fn t) :
    G₁ + ((I₀ - G₀) / ρ ^ 2) * V₁ = I₁ := by
  let n : ℝ → ℝ := fun t ↦ ρ ^ 2 + 2 * t * V₁ + t ^ 2 * V₂
  let g : ℝ → ℝ := fun t ↦ G₀ + 2 * t * G₁ + t ^ 2 * G₂
  let s : ℝ → ℝ := fun t ↦ ρ / √(n t)
  have hn0 : n 0 = ρ ^ 2 := by dsimp [n]; ring
  have hg0 : g 0 = G₀ := by dsimp [g]; ring
  have hs0 : s 0 = 1 := by dsimp [s]; rw [hn0, Real.sqrt_sq hρ.le, div_self hρ.ne']
  have hmin : IsLocalMin (fun t : ℝ ↦ (1 / 2 : ℝ) * s t ^ 2 * g t -
      (1 / p) * s t ^ p * I_fn t) 0 := by
    have hcont_n : Continuous n := by dsimp [n]; fun_prop
    have hn_pos_0 : 0 < n 0 := by rw [hn0]; positivity
    refine (hcont_n.continuousAt.eventually (isOpen_Ioi.mem_nhds hn_pos_0)).mono fun t ht ↦ ?_
    dsimp only
    rw [hs0, one_pow, Real.one_rpow, hg0, hI0, mul_one, mul_one]
    exact hle t ht
  have hdn : HasDerivAt n (2 * V₁) 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) (ρ ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const V₁)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const V₂)
    exact h1.congr_deriv (by ring)
  have hdg : HasDerivAt g (2 * G₁) 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) G₀).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const G₁)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const G₂)
    exact h1.congr_deriv (by ring)
  have hds : HasDerivAt s (-V₁ / ρ ^ 2) 0 := by
    have hsqrt : HasDerivAt (fun t ↦ √(n t)) (V₁ / ρ) 0 := by
      refine (hdn.sqrt (by rw [hn0]; positivity)).congr_deriv ?_
      rw [hn0, Real.sqrt_sq hρ.le]; field_simp [hρ.ne']
    have hdiv := (hasDerivAt_const (0 : ℝ) ρ).div hsqrt
      (by rw [hn0, Real.sqrt_sq hρ.le]; exact hρ.ne')
    refine hdiv.congr_deriv ?_
    rw [hn0, Real.sqrt_sq hρ.le]; field_simp [hρ.ne']; ring
  have hds2 : HasDerivAt (fun t ↦ s t ^ 2) (2 * (-V₁ / ρ ^ 2)) 0 := by
    have h1 := (hasDerivAt_pow 2 (s 0)).comp 0 hds
    refine h1.congr_deriv ?_
    rw [hs0]; ring
  have hdsp : HasDerivAt (fun t ↦ s t ^ p) (p * (-V₁ / ρ ^ 2)) 0 := by
    have h1 := (Real.hasDerivAt_rpow_const (p := p) (x := s 0)
      (Or.inl (by rw [hs0]; norm_num))).comp 0 hds
    refine h1.congr_deriv ?_
    rw [hs0, Real.one_rpow, mul_one]
  have hdF : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * s t ^ 2 * g t - (1 / p) * s t ^ p * I_fn t)
      (G₁ + ((I₀ - G₀) / ρ ^ 2) * V₁ - I₁) 0 := by
    have ht1 := (hds2.const_mul (1 / 2 : ℝ)).mul hdg
    have ht2 := (hdsp.const_mul (1 / p)).mul hdI
    refine (ht1.sub ht2).congr_deriv ?_
    rw [hs0, one_pow, Real.one_rpow, hg0, hI0]
    field_simp [hp.ne', hρ.ne']
    ring
  have h0 := hmin.hasDerivAt_eq_zero hdF
  linarith

private lemma autonomousEnergy_le_variation_at {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) {u : H₀¹(⊤Ω[N])}
    (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_min : autonomousEnergy ⊤Ω[N] p u =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))
    (v : H₀¹(⊤Ω[N])) {t : ℝ}
    (ht : 0 < ρ ^ 2 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ +
      t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2) :
    (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 -
        (1 / p) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p ≤
      (1 / 2 : ℝ) * (ρ / √(ρ ^ 2 +
        2 * t * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ +
        t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2)) ^ 2 *
        (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
          2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ +
          t ^ 2 * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2) -
      (1 / p) * (ρ / √(ρ ^ 2 +
        2 * t * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ +
        t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2)) ^ p *
        ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x + t * W1p.value (v : H¹(⊤Ω[N])) x| ^ p := by
  let s : ℝ := ρ / √(ρ ^ 2 +
      2 * t * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ +
      t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2)
  have hs_pos : 0 < s := div_pos hρ (Real.sqrt_pos.mpr ht)
  obtain ⟨w, hval, hgrad⟩ := exists_w1p0_lincomb s t u v
  have hle : autonomousEnergy ⊤Ω[N] p u ≤ autonomousEnergy ⊤Ω[N] p w := by
    rw [hu_min]
    exact csInf_le (bddBelow_autonomousEnergy_massSphere hp hρ)
      ⟨w, mem_massSphere_of_eq_lincomb hρ hu_sph ht hval, rfl⟩
  rw [autonomousEnergy_top_eq, autonomousEnergy_of_eq_lincomb hs_pos hval hgrad] at hle
  exact hle

/-- **Euler--Lagrange equation with positive frequency** for every mass-sphere minimizer: if
$u \in S_\rho(\mathbb{R}^N)$ minimizes $E_\infty$ on $S_\rho(\mathbb{R}^N)$, then there exists
$\lambda > 0$ such that $-\Delta u + \lambda u = |u|^{p-2} u$ weakly on $\mathbb{R}^N$. -/
theorem exists_pos_freq_isAutonomousLimitSol_of_minimizer {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) {u : H₀¹(⊤Ω[N])}
    (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_min : autonomousEnergy ⊤Ω[N] p u =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ)) :
    ∃ lam : ℝ, 0 < lam ∧ IsAutonomousLimitSol p lam u := by
  have hp2 : 2 < p := (isMassSubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := zero_lt_two.trans hp2
  let lam : ℝ := ((∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) -
    ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2) / ρ ^ 2
  have hlam_pos : 0 < lam := by
    have hneg : autonomousEnergy ⊤Ω[N] p u < 0 := by
      rw [hu_min]; exact sInf_autonomousEnergy_massSphere_neg hp hρ
    rw [autonomousEnergy_top_eq] at hneg
    have hpot_gt : (p / 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 <
        ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
      have h1 : (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 <
          (1 / p) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hp0
      have hc : p * ((1 / p) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) =
          ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by field_simp [hp0.ne']
      linarith
    have hnum_pos : 0 < (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) -
        ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
      nlinarith [sq_nonneg ‖W1p.gradient (u : H¹(⊤Ω[N]))‖]
    exact div_pos hnum_pos (pow_pos hρ 2)
  refine ⟨lam, hlam_pos, isAutonomousLimitSol_top_of_eq fun v ↦ ?_⟩
  have hfm : AEStronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) volume :=
    aestronglyMeasurable_volume_of_restrict_top
      (Lp.aestronglyMeasurable (W1p.value (u : H¹(⊤Ω[N]))))
  have hgm : AEStronglyMeasurable (W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) volume :=
    aestronglyMeasurable_volume_of_restrict_top
      (Lp.aestronglyMeasurable (W1p.value (v : H¹(⊤Ω[N]))))
  obtain ⟨hint_uv, hderiv_I⟩ := hasDerivAt_integral_abs_rpow_linear hp2 hfm hgm
    (integrable_abs_rpow_value_of_isMassSubcritical hp u)
    (integrable_abs_rpow_value_of_isMassSubcritical hp v)
  refine ⟨hint_uv, ?_⟩
  exact lagrange_scalar_of_ineq hp0 hρ
    (show (∫ x : ℝ^[N],
        |W1p.value (u : H¹(⊤Ω[N])) x + (0 : ℝ) * W1p.value (v : H¹(⊤Ω[N])) x| ^ p) =
      ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p by simp only [zero_mul, add_zero])
    hderiv_I (fun t ht ↦ autonomousEnergy_le_variation_at hp hρ hu_sph hu_min v ht)

end EulerLagrange

/-! ### Modulus symmetry `absW1p0` -/

section ModulusSymmetry

/-- Pointwise absolute value $|u| = u^+ + (-u)^+ \in H^1(\mathbb{R}^N)$. -/
def absW1p0 {N : ℕ} (u : H₀¹(⊤Ω[N])) : H₀¹(⊤Ω[N]) :=
  ⟨W1p.posPart ENNReal.ofNat_ne_top (u : H¹(⊤Ω[N])) +
      W1p.posPart ENNReal.ofNat_ne_top (-(u : H¹(⊤Ω[N]))),
    Submodule.add_mem _
      (W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top u.property)
      (W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top (Submodule.neg_mem _ u.property))⟩

/-- Almost-everywhere value formula for `absW1p0 u`: $|u|(x) = |u(x)|$. -/
theorem value_absW1p0_ae {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    (W1p.value (absW1p0 u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| := by
  simpa only [absW1p0, Opens.coe_top, Measure.restrict_univ] using
    W1p.value_posPart_add_posPart_neg_ae ENNReal.ofNat_ne_top (u : H¹(⊤Ω[N]))

/-- Preservation of the $L^2$ norm under `absW1p0`. -/
theorem norm_value_absW1p0 {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    ‖W1p.value (absW1p0 u : H¹(⊤Ω[N]))‖ = ‖W1p.value (u : H¹(⊤Ω[N]))‖ := by
  have hsq : ‖W1p.value (absW1p0 u : H¹(⊤Ω[N]))‖ ^ 2 = ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      W1p.inner_value_eq_setIntegral, W1p.inner_value_eq_setIntegral]
    simp only [Opens.coe_top, setIntegral_univ]
    refine integral_congr_ae ((value_absW1p0_ae u).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx, ← sq, sq_abs, sq]
  nlinarith [norm_nonneg (W1p.value (absW1p0 u : H¹(⊤Ω[N]))),
    norm_nonneg (W1p.value (u : H¹(⊤Ω[N])))]

private lemma norm_indicator_pos_neg_sq_le {α E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ : α → ℝ} {g₁ g₂ : α → E} {x : α} (hf : f₂ x = -f₁ x) (hg : g₂ x = -g₁ x) :
    ‖{y | 0 < f₁ y}.indicator g₁ x + {y | 0 < f₂ y}.indicator g₂ x‖ ^ 2 ≤ ‖g₁ x‖ ^ 2 := by
  rcases lt_trichotomy (f₁ x) 0 with ha | ha | ha
  · have h1 : x ∉ {y | 0 < f₁ y} := not_lt.mpr ha.le
    have h2 : x ∈ {y | 0 < f₂ y} := by simp [hf, ha]
    rw [indicator_of_notMem h1, indicator_of_mem h2, zero_add, hg, norm_neg]
  · have h1 : x ∉ {y | 0 < f₁ y} := by simp [ha]
    have h2 : x ∉ {y | 0 < f₂ y} := by simp [hf, ha]
    rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  · have h1 : x ∈ {y | 0 < f₁ y} := ha
    have h2 : x ∉ {y | 0 < f₂ y} := by simp [hf, not_lt.mpr (neg_nonpos.mpr ha.le)]
    rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]

private lemma norm_gradient_absW1p0_ae_sq_le {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    ∀ᵐ x : ℝ^[N], ‖W1p.gradient (absW1p0 u : H¹(⊤Ω[N])) x‖ ^ 2 ≤
      ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ ^ 2 := by
  have hg_add : W1p.gradient (absW1p0 u : H¹(⊤Ω[N])) =
      W1p.gradient (W1p.posPart ENNReal.ofNat_ne_top (u : H¹(⊤Ω[N]))) +
      W1p.gradient (W1p.posPart ENNReal.ofNat_ne_top (-(u : H¹(⊤Ω[N])))) :=
    map_add W1p.gradient _ _
  have ha := Lp.coeFn_add
    (W1p.gradient (W1p.posPart ENNReal.ofNat_ne_top (u : H¹(⊤Ω[N]))))
    (W1p.gradient (W1p.posPart ENNReal.ofNat_ne_top (-(u : H¹(⊤Ω[N])))))
  have hp1 := W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (u : H¹(⊤Ω[N]))
  have hp2 := W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (-(u : H¹(⊤Ω[N])))
  have hvn := Lp.coeFn_neg (W1p.value (u : H¹(⊤Ω[N])))
  have hgn := Lp.coeFn_neg (W1p.gradient (u : H¹(⊤Ω[N])))
  simp only [Opens.coe_top, Measure.restrict_univ] at ha hp1 hp2 hvn hgn
  rw [map_neg, map_neg] at hp2
  rw [hg_add]
  filter_upwards [ha, hp1, hp2, hvn, hgn] with x hax h1x h2x hvnx hgnx
  rw [hax, Pi.add_apply, h1x, h2x]
  exact norm_indicator_pos_neg_sq_le hvnx hgnx

/-- Non-increase of the Dirichlet energy under `absW1p0`: $\|\nabla |u|\|_{L^2} \le
\|\nabla u\|_{L^2}$. -/
theorem norm_gradient_absW1p0_le {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    ‖W1p.gradient (absW1p0 u : H¹(⊤Ω[N]))‖ ≤ ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ := by
  have hsq : ‖W1p.gradient (absW1p0 u : H¹(⊤Ω[N]))‖ ^ 2 ≤ ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      W1p.inner_gradient_eq_setIntegral, W1p.inner_gradient_eq_setIntegral]
    simp only [Opens.coe_top, setIntegral_univ, real_inner_self_eq_norm_sq]
    have hint1 : Integrable (fun x : ℝ^[N] ↦
        ‖W1p.gradient (absW1p0 u : H¹(⊤Ω[N])) x‖ ^ 2) volume := by
      have hm : MemLp (W1p.gradient (absW1p0 u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.memLp (W1p.gradient (absW1p0 u : H¹(⊤Ω[N])))
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hint2 : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ ^ 2) volume := by
      have hm : MemLp (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.memLp (W1p.gradient (u : H¹(⊤Ω[N])))
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    exact integral_mono_ae hint1 hint2 (norm_gradient_absW1p0_ae_sq_le u)
  nlinarith [norm_nonneg (W1p.gradient (absW1p0 u : H¹(⊤Ω[N]))),
    norm_nonneg (W1p.gradient (u : H¹(⊤Ω[N])))]

/-- Non-increase of the autonomous energy under `absW1p0`. -/
theorem autonomousEnergy_absW1p0_le {N : ℕ} (p : ℝ) (u : H₀¹(⊤Ω[N])) :
    autonomousEnergy ⊤Ω[N] p (absW1p0 u) ≤ autonomousEnergy ⊤Ω[N] p u := by
  rw [autonomousEnergy_def, autonomousEnergy_def]
  simp only [Opens.coe_top, setIntegral_univ]
  have hpot : (∫ x : ℝ^[N], |W1p.value (absW1p0 u : H¹(⊤Ω[N])) x| ^ p) =
      ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p :=
    integral_congr_ae ((value_absW1p0_ae u).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, abs_abs])
  rw [hpot]
  have hg := norm_gradient_absW1p0_le u
  nlinarith [norm_nonneg (W1p.gradient (absW1p0 u : H¹(⊤Ω[N]))),
    norm_nonneg (W1p.gradient (u : H¹(⊤Ω[N])))]

/-- If $u$ minimizes $E_\infty$ on $S_\rho(\mathbb{R}^N)$ and solves $-\Delta u + \lambda u =
|u|^{p-2} u$, then $|u| = \mathrm{absW1p0}\, u$ is also a minimizer on $S_\rho(\mathbb{R}^N)$
solving the same equation with the same frequency $\lambda > 0$. -/
theorem absW1p0_minimizer_and_sol {N : ℕ} {p ρ lam : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) {u : H₀¹(⊤Ω[N])}
    (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_min : autonomousEnergy ⊤Ω[N] p u =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))
    (hsol : IsAutonomousLimitSol p lam u) :
    absW1p0 u ∈ massSphere ⊤Ω[N] ρ ∧
      autonomousEnergy ⊤Ω[N] p (absW1p0 u) =
        sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
      IsAutonomousLimitSol p lam (absW1p0 u) := by
  have hp2 : 2 < p := (isMassSubcritical_iff.mp hp).2.1
  have habs_sph : absW1p0 u ∈ massSphere ⊤Ω[N] ρ := by
    rw [mem_massSphere_iff, norm_value_absW1p0, mem_massSphere_iff.mp hu_sph]
  have habs_min : autonomousEnergy ⊤Ω[N] p (absW1p0 u) =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) :=
    le_antisymm ((autonomousEnergy_absW1p0_le p u).trans_eq hu_min)
      (csInf_le (bddBelow_autonomousEnergy_massSphere hp hρ) ⟨absW1p0 u, habs_sph, rfl⟩)
  obtain ⟨lam', _, hsol'⟩ :=
    exists_pos_freq_isAutonomousLimitSol_of_minimizer hp hρ habs_sph habs_min
  have hpot : (∫ x : ℝ^[N], |W1p.value (absW1p0 u : H¹(⊤Ω[N])) x| ^ p) =
      ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p :=
    integral_congr_ae ((value_absW1p0_ae u).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, abs_abs])
  have hgrad_sq : ‖W1p.gradient (absW1p0 u : H¹(⊤Ω[N]))‖ ^ 2 =
      ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
    have heq : autonomousEnergy ⊤Ω[N] p (absW1p0 u) = autonomousEnergy ⊤Ω[N] p u :=
      habs_min.trans hu_min.symm
    rw [autonomousEnergy_def, autonomousEnergy_def] at heq
    simp only [Opens.coe_top, setIntegral_univ] at heq
    rw [hpot] at heq
    linarith
  have hneh := ((isAutonomousLimitSol_iff.mp hsol).nehari_eq hp2).2.2
  have hneh' := ((isAutonomousLimitSol_iff.mp hsol').nehari_eq hp2).2.2
  simp only [Opens.coe_top, setIntegral_univ, Pi.zero_apply, zero_mul, integral_zero,
    add_zero] at hneh hneh'
  rw [mem_massSphere_iff.mp hu_sph] at hneh
  rw [mem_massSphere_iff.mp habs_sph, hgrad_sq, hpot] at hneh'
  have hlam_eq : lam' = lam := mul_right_cancel₀ (pow_pos hρ 2).ne' (by linarith)
  rw [hlam_eq] at hsol'
  exact ⟨habs_sph, habs_min, hsol'⟩

end ModulusSymmetry

end TauCeti
