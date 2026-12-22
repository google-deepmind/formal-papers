module

public import PaperLib.Probability.Diffusion.AffineResolvent.Fundamental
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Boundary and Infinity Asymptotics for Affine Resolvent Fundamental Solutions

This module establishes the asymptotic behavior of the fundamental pair
`ProbabilityTheory.affineEigenUp` ($\psi_\uparrow$) and `ProbabilityTheory.affineEigenDown`
($\psi_\downarrow$) at $u \to 0+$ and $v \to \infty$ for all drift signs $c \in \mathbb{R}$:

1. **Large-capital behavior** (`tendsto_affineEigenDown_atTop`,
   `tendsto_affineEigenDown_atTop_zero`): $\psi_\downarrow(v) / v^{\rho_-} \to C_\downarrow > 0$
   and $\psi_\downarrow(v) \to 0$ as $v \to \infty$ for every $c \in \mathbb{R}$.
2. **Negative drift $c < 0$ at zero** (`isBigO_affineEigenUp_zero_of_neg`,
   `tendsto_affineEigenDown_zero_of_neg`): $\psi_\uparrow(u) / (C_\uparrow u^\beta e^{-\kappa/u})
   = 1 + O(u)$ with $\psi_\uparrow(0+) = 0$, while
   $\psi_\downarrow(0+) = \kappa^{\rho_-}\Gamma(-\rho_-) \in (0, \infty)$.
3. **Non-negative drift $c \ge 0$ at zero** (`affineEigenUp_eq_posDrift_integral`,
   `tendsto_affineEigenUp_zero_of_pos`, `tendsto_affineEigenDown_zero_of_pos`,
   `tendsto_affineEigenDown_zero_of_nonneg`): for $c > 0$,
   $\psi_\uparrow(0+) = \kappa^{\rho_-}\Gamma(-\rho_-) \in (0, \infty)$ and
   $\psi_\downarrow(u) \sim C_\uparrow u^\beta e^{\kappa/u} \to +\infty$ as $u \to 0+$, and
   $\psi_\downarrow(0+) = +\infty$ for all $c \ge 0$.

## Main declarations

* `ProbabilityTheory.tendsto_affineEigenDown_atTop`,
  `ProbabilityTheory.tendsto_affineEigenDown_atTop_zero`.
* `ProbabilityTheory.isBigO_affineEigenUp_zero_of_neg`,
  `ProbabilityTheory.tendsto_affineEigenDown_zero_of_neg`.
* `ProbabilityTheory.affineEigenUp_eq_posDrift_integral`,
  `ProbabilityTheory.tendsto_affineEigenUp_zero_of_pos`,
  `ProbabilityTheory.tendsto_affineEigenDown_zero_of_pos`,
  `ProbabilityTheory.tendsto_affineEigenDown_zero_of_nonneg`.

## References

* Platon Promyslov, *Smoothness of the survival probability in models with a random environment:
  the annuity and mixed cases*, arXiv:2608.06565 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Integral change-of-variables and exponential-decay helpers -/

section AsymptoticHelpers

private lemma affineParams_pos {a c σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hc : c ≠ 0) :
    0 < -affineCharRootNeg a σ lam ∧ 0 < affineCharRootPos a σ lam ∧ 0 < affineDriftScale c σ :=
  ⟨neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam), affineCharRootPos_pos a hσ hlam,
    div_pos (mul_pos two_pos (abs_pos.mpr hc)) (sq_pos_of_pos hσ)⟩

private lemma integral_Ioo_upper_comp_mul {a b : ℝ} (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ r in Ioo (0 : ℝ) a, g r = b * ∫ y in Ioo (0 : ℝ) (a / b), g (b * y) := by
  have heq := Measure.integral_comp_mul_left (fun s : ℝ ↦ (Ioo (0 : ℝ) a).indicator g s) b
  rw [abs_of_pos (inv_pos.mpr hb), smul_eq_mul] at heq
  have heq' : ∫ y : ℝ, (Ioo (0 : ℝ) a).indicator g y =
      b * ∫ x : ℝ, (Ioo (0 : ℝ) a).indicator g (b * x) := by
    rw [heq, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  have hpre : (fun y : ℝ ↦ b * y) ⁻¹' Ioo (0 : ℝ) a = Ioo (0 : ℝ) (a / b) := by
    ext y; simp only [mem_preimage, mem_Ioo, mul_pos_iff_of_pos_left hb, lt_div_iff₀' hb]
  rw [← integral_indicator measurableSet_Ioo, heq', ← integral_indicator measurableSet_Ioo]
  congr 2; ext y
  change (Ioo (0 : ℝ) a).indicator g (b * y) = (Ioo (0 : ℝ) (a / b)).indicator (fun y ↦ g (b * y)) y
  rw [← hpre]; rfl

private lemma integral_Ioo_one_sub (g : ℝ → ℝ) :
    ∫ s in Ioo (0 : ℝ) 1, g s = ∫ r in Ioo (0 : ℝ) 1, g (1 - r) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left g 1, sub_self, sub_zero]

private lemma tendsto_rpow_mul_exp_neg_div_zero {β κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun u : ℝ ↦ u ^ β * Real.exp (-κ / u)) (𝓝[>] 0) (𝓝 0) := by
  have hlim_inv : Tendsto (fun u : ℝ ↦ κ / u) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hκ tendsto_inv_nhdsGT_zero
  have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-β) 1 zero_lt_one).comp hlim_inv
  have hmul := hbase.const_mul (κ ^ β)
  rw [mul_zero] at hmul
  refine hmul.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
  dsimp only [Function.comp_def]
  rw [neg_one_mul, ← neg_div, rpow_neg (div_pos hκ hu).le, div_rpow hκ.le hu.le, inv_div,
    ← mul_assoc, mul_div_cancel₀ _ (rpow_pos_of_pos hκ _).ne']

private lemma rpow_neg_mul_div_rpow_pred {u κ p : ℝ} (hu : 0 < u) (hκ : 0 < κ) :
    u ^ (-p) * (u / κ * (u / κ) ^ (p - 1)) = κ ^ (-p) := by
  have h1 : u / κ * (u / κ) ^ (p - 1) = (u / κ) ^ p := by
    nth_rw 1 [← rpow_one (u / κ)]
    rw [← rpow_add (div_pos hu hκ)]; ring_nf
  rw [h1, div_rpow hu.le hκ.le, div_eq_mul_inv, ← mul_assoc, ← rpow_add hu,
    neg_add_cancel, rpow_zero, one_mul, (rpow_neg hκ.le p).symm]

private lemma aestronglyMeasurable_indicator_Ioo_on_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Ioo 0 a)) :
    AEStronglyMeasurable ((Ioo (0 : ℝ) a).indicator f) (volume.restrict (Ioi 0)) := by
  rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Ioo (0 : ℝ) a ∩ Ioi 0 = Ioo 0 a := inter_eq_left.mpr fun _ h ↦ h.1
  rw [hinter]
  exact hcont.aestronglyMeasurable measurableSet_Ioo

end AsymptoticHelpers

/-! ### 2. Infinity and zero asymptotics for all drift signs -/

section BoundaryAndInfinityAsymptotics

/-- Large-$v$ asymptotic $\psi_\downarrow(v) / v^{\rho_-} \to C_\downarrow > 0$ as $v \to \infty$
for every sign of $c \in \mathbb{R}$. -/
theorem tendsto_affineEigenDown_atTop (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    Tendsto (fun v ↦ affineEigenDown a c σ lam v / v ^ affineCharRootNeg a σ lam) atTop
      (𝓝 (affineDownConst a c σ lam)) := by
  have hp : 0 < -affineCharRootNeg a σ lam := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
  have hq : 0 < affineCharRootPos a σ lam := affineCharRootPos_pos a hσ hlam
  by_cases hc0 : c = 0
  · subst hc0
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun v hv ↦ ?_)
    dsimp only
    rw [affineEigenDown_zero_drift, div_self (rpow_pos_of_pos hv _).ne', affineDownConst_def,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · let ε : ℝ := if c < 0 then -1 else 1
    have hcont : ContinuousAt (kummerBetaMom 0 ε (-affineCharRootNeg a σ lam)
        (affineCharRootPos a σ lam)) 0 :=
      (hasDerivAt_kummerBetaMom 0 ε hp (by linarith) 0).continuousAt
    have htend : Tendsto (fun v : ℝ ↦ kummerBetaMom 0 ε (-affineCharRootNeg a σ lam)
        (affineCharRootPos a σ lam) (affineDriftScale c σ / v)) atTop
        (𝓝 (kummerBetaMom 0 ε (-affineCharRootNeg a σ lam) (affineCharRootPos a σ lam) 0)) :=
      hcont.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id)
    have hval : kummerBetaMom 0 ε (-affineCharRootNeg a σ lam) (affineCharRootPos a σ lam) 0 =
        affineDownConst a c σ lam := by
      simp [kummerBetaMom_def, affineDownConst_def, hc0]
    rw [hval] at htend
    refine htend.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun v hv ↦ ?_)
    have hv_ne : v ^ affineCharRootNeg a σ lam ≠ 0 := (rpow_pos_of_pos hv _).ne'
    by_cases hc_neg : c < 0
    · simp [affineEigenDown_def, hc_neg, ε, mul_div_cancel_left₀ _ hv_ne]
    · simp [affineEigenDown_def, hc_neg, hc0, ε, mul_div_cancel_left₀ _ hv_ne]

/-- Vanishing at infinity $\psi_\downarrow(v) \to 0$ as $v \to \infty$ for every sign of $c$. -/
theorem tendsto_affineEigenDown_atTop_zero (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    Tendsto (affineEigenDown a c σ lam) atTop (𝓝 0) := by
  have h1 := tendsto_affineEigenDown_atTop a c σ lam hσ hlam
  have h2 : Tendsto (fun v : ℝ ↦ v ^ affineCharRootNeg a σ lam) atTop (𝓝 0) := by
    simpa only [neg_neg] using
      tendsto_rpow_neg_atTop (neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam))
  have hmul := h1.mul h2
  rw [mul_zero] at hmul
  exact hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun v hv ↦
    div_mul_cancel₀ _ (rpow_pos_of_pos hv _).ne')

private lemma affineSumExp (a σ lam : ℝ) (hσ : 0 < σ) :
    1 + affineCharRootPos a σ lam - (-affineCharRootNeg a σ lam) = affineBoundaryExp a σ := by
  have hs := affineCharRootNeg_add_affineCharRootPos a hσ.ne' lam
  rw [affineCharRootStar_def] at hs
  rw [affineBoundaryExp_def]; linarith

/-- For $c < 0$, $\psi_\uparrow(u) / (C_\uparrow u^\beta e^{-\kappa/u}) = 1 + O(u)$ as $u \to 0+$,
and in particular $\psi_\uparrow(u) \to 0$ as $u \to 0+$. -/
theorem isBigO_affineEigenUp_zero_of_neg (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : c < 0) :
    (fun u ↦ affineEigenUp a c σ lam u /
      (affineUpConst a c σ lam * u ^ affineBoundaryExp a σ *
        Real.exp (-affineDriftScale c σ / u)) - 1) =O[𝓝[>] 0] id ∧
    Tendsto (affineEigenUp a c σ lam) (𝓝[>] 0) (𝓝 0) := by
  let p := -affineCharRootNeg a σ lam
  let q := affineCharRootPos a σ lam
  let κ := affineDriftScale c σ
  obtain ⟨hp0, hq0, hκ0⟩ := affineParams_pos (a := a) hσ hlam hc.ne
  change 0 < p at hp0
  change 0 < q at hq0
  change 0 < κ at hκ0
  have hsum_exp : 1 + q - p = affineBoundaryExp a σ := affineSumExp a σ lam hσ
  have hrepr : ∀ u ∈ Ioi (0 : ℝ), affineEigenUp a c σ lam u =
      κ ^ (-q - 1) * u ^ affineBoundaryExp a σ * Real.exp (-κ / u) *
        ∫ y in Ioi (0 : ℝ), Real.exp (-y) * (1 + u * y / κ) ^ (p - 1) * y ^ q := by
    intro u hu
    have hu0 : 0 < u := hu
    have hscale : (u / κ) * ∫ y in Ioi (0 : ℝ),
        Real.exp (-(κ / u) * (1 + (u / κ) * y)) * (1 + (u / κ) * y) ^ (p - 1) *
          ((u / κ) * y) ^ q =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(κ / u) * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q := by
      have hi := (integral_comp_mul_left_Ioi'
        (fun t : ℝ ↦ Real.exp (-(κ / u) * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q) 0
        (div_pos hu0 hκ0)).symm
      rw [mul_zero, smul_eq_mul] at hi
      exact hi.symm
    have heq_y : ∫ y in Ioi (0 : ℝ),
        Real.exp (-(κ / u) * (1 + (u / κ) * y)) * (1 + (u / κ) * y) ^ (p - 1) *
          ((u / κ) * y) ^ q =
        (Real.exp (-κ / u) * (u / κ) ^ q) *
          ∫ y in Ioi (0 : ℝ), Real.exp (-y) * (1 + u * y / κ) ^ (p - 1) * y ^ q := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 < y := hy
      have hku : -(κ / u) * (1 + (u / κ) * y) = -κ / u + -y := by
        field_simp [hu0.ne', hκ0.ne']; ring
      rw [hku, Real.exp_add, mul_rpow (div_pos hu0 hκ0).le hy0.le, div_mul_eq_mul_div]
      ring
    have heq_up : affineEigenUp a c σ lam u = u ^ (-p) * kummerGammaNegMom 0 p q (κ / u) := by
      simp [affineEigenUp_def, hc, p, q, κ]
    rw [heq_up, kummerGammaNegMom_def]
    have hsimp : (∫ t in Ioi (0 : ℝ),
        (1 + t) ^ (0 : ℕ) * Real.exp (-(κ / u) * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(κ / u) * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [pow_zero, one_mul]
    rw [hsimp, ← hscale, heq_y]
    have huk : u ^ (-p) * ((u / κ) * (Real.exp (-κ / u) * (u / κ) ^ q)) =
        κ ^ (-q - 1) * u ^ affineBoundaryExp a σ * Real.exp (-κ / u) := by
      have h1 : (u / κ) * (u / κ) ^ q = (u / κ) ^ (1 + q) := by
        nth_rw 1 [← rpow_one (u / κ)]
        rw [← rpow_add (div_pos hu0 hκ0)]
      have h2 : u ^ (-p) * ((u / κ) * (u / κ) ^ q) = κ ^ (-q - 1) * u ^ affineBoundaryExp a σ := by
        rw [h1, div_rpow hu0.le hκ0.le, show (-q - 1 : ℝ) = -(1 + q) by ring, rpow_neg hκ0.le,
          div_eq_mul_inv, mul_left_comm, ← mul_assoc, ← rpow_add hu0,
          show 1 + q + -p = affineBoundaryExp a σ by rw [← hsum_exp]; ring]
        ring
      linear_combination Real.exp (-κ / u) * h2
    calc u ^ (-p) * (u / κ * (Real.exp (-κ / u) * (u / κ) ^ q *
            ∫ y in Ioi (0 : ℝ), Real.exp (-y) * (1 + u * y / κ) ^ (p - 1) * y ^ q))
        = (u ^ (-p) * ((u / κ) * (Real.exp (-κ / u) * (u / κ) ^ q))) *
            ∫ y in Ioi (0 : ℝ), Real.exp (-y) * (1 + u * y / κ) ^ (p - 1) * y ^ q := by ring
      _ = κ ^ (-q - 1) * u ^ affineBoundaryExp a σ * Real.exp (-κ / u) *
            ∫ y in Ioi (0 : ℝ), Real.exp (-y) * (1 + u * y / κ) ^ (p - 1) * y ^ q := by
            rw [huk]
  have hGam : Real.Gamma (q + 1) = ∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ q := by
    rw [Real.Gamma_eq_integral (by linarith)]; simp
  have hGam_pos : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h_mvt : ∀ (r : ℝ), 0 ≤ r →
      |(1 + r) ^ (p - 1) - 1| ≤ |p - 1| * (1 + r) ^ max (p - 2) 0 * r := fun r hr ↦ by
    rcases hr.eq_or_lt with rfl | hr0
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (p - 1)) (Icc 0 r) :=
        ((continuous_const.add continuous_id).continuousOn).rpow_const
          fun (t : ℝ) (ht : t ∈ Icc 0 r) ↦ Or.inl (by
            dsimp only [Pi.add_apply, id_eq]; linarith [ht.1])
      have hdiff : ∀ t ∈ Ioo 0 r,
          HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (p - 1)) ((p - 1) * (1 + t) ^ (p - 2)) t := by
        intro t ht
        have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have hp' : HasDerivAt (fun u : ℝ ↦ u ^ (p - 1)) ((p - 1) * (1 + t) ^ (p - 2)) (1 + t) := by
          simpa [show p - 1 - 1 = p - 2 by ring] using
            hasDerivAt_rpow_const (p := p - 1) (Or.inl h1t.ne')
        exact (HasDerivAt.comp t hp' ha).congr_deriv (by ring)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (1 + t) ^ (p - 1))
        (fun t ↦ (p - 1) * (1 + t) ^ (p - 2)) hr0 hcont hdiff
      simp only [add_zero, Real.one_rpow, sub_zero] at hslope
      have hsub : (1 + r) ^ (p - 1) - 1 = (p - 1) * (1 + ξ) ^ (p - 2) * r := by
        have := (eq_div_iff hr0.ne').mp hslope
        linarith
      rw [hsub, abs_mul, abs_mul, abs_of_pos hr0,
        abs_of_nonneg (rpow_nonneg (by linarith [hξ.1]) _)]
      have hmono : (1 + ξ) ^ (p - 2) ≤ (1 + r) ^ max (p - 2) 0 :=
        (rpow_le_rpow_of_exponent_le (by linarith [hξ.1]) (le_max_left _ _)).trans
          (rpow_le_rpow (by linarith [hξ.1]) (by linarith [hξ.2]) (le_max_right _ _))
      gcongr
  have hint_dom : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-y) * y ^ (q + 1) * (1 + y) ^ max (p - 2) 0) (Ioi 0) :=
    (integrableOn_Ioi_rpow_one_add_exp (α := q + 1) (β := max (p - 2) 0)
      (by linarith) one_pos).congr_fun
      (fun _ _ ↦ by dsimp only; rw [neg_one_mul]; ring) measurableSet_Ioi
  let C₀ : ℝ := |p - 1| / κ *
    ∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ (q + 1) * (1 + y) ^ max (p - 2) 0
  have hbound : ∀ u ∈ Ioo (0 : ℝ) κ,
      |affineEigenUp a c σ lam u /
          (affineUpConst a c σ lam * u ^ affineBoundaryExp a σ * Real.exp (-κ / u)) - 1| ≤
        (C₀ / Real.Gamma (q + 1)) * u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hpre : affineUpConst a c σ lam * u ^ affineBoundaryExp a σ * Real.exp (-κ / u) =
        (κ ^ (-q - 1) * u ^ affineBoundaryExp a σ * Real.exp (-κ / u)) * Real.Gamma (q + 1) := by
      rw [affineUpConst_def]; change κ ^ (-q - 1) * Real.Gamma (q + 1) * _ * _ = _
      ring
    have hpre_ne : κ ^ (-q - 1) * u ^ affineBoundaryExp a σ * Real.exp (-κ / u) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (rpow_pos_of_pos hκ0 _).ne' (rpow_pos_of_pos hu0 _).ne')
        (exp_pos _).ne'
    rw [hrepr u hu0, hpre, mul_div_mul_left _ _ hpre_ne]
    have hi1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * (1 + u * y / κ) ^ (p - 1) * y ^ q)
        (Ioi 0) := by
      have hdom : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ q * (1 + y) ^ max (p - 1) 0)
          (Ioi 0) :=
        (integrableOn_Ioi_rpow_one_add_exp (α := q) (β := max (p - 1) 0)
          (by linarith) one_pos).congr_fun
          (fun _ _ ↦ by dsimp only; rw [neg_one_mul]; ring) measurableSet_Ioi
      refine hdom.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_)
      · refine (((continuous_neg.rexp.continuousOn.mul ?_).mul
            (continuousOn_id.rpow_const fun (y' : ℝ) (hy' : y' ∈ Ioi (0 : ℝ)) ↦
              Or.inl hy'.ne')).aestronglyMeasurable measurableSet_Ioi)
        exact ((continuous_const.add
            ((continuous_const.mul continuous_id).div_const κ)).continuousOn).rpow_const
          fun (y' : ℝ) (hy' : y' ∈ Ioi (0 : ℝ)) ↦ Or.inl (by
            dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
            have : 0 < y' := hy'
            positivity)
      · have hy0 : 0 < y := hy
        have h1u : (1 + u * y / κ) ^ (p - 1) ≤ (1 + y) ^ max (p - 1) 0 :=
          (rpow_le_rpow_of_exponent_le (by
            have : 0 ≤ u * y / κ := by positivity
            linarith) (le_max_left _ _)).trans
            (rpow_le_rpow (by positivity) (by
              have huk1 : u / κ ≤ 1 := div_le_one_of_le₀ hu.2.le hκ0.le
              have := mul_le_of_le_one_left hy0.le huk1
              rw [show u * y / κ = (u / κ) * y by ring]; linarith) (le_max_right _ _))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le
          (rpow_nonneg (by positivity) _)) (rpow_nonneg hy0.le _))]
        calc Real.exp (-y) * (1 + u * y / κ) ^ (p - 1) * y ^ q
            ≤ Real.exp (-y) * (1 + y) ^ max (p - 1) 0 * y ^ q := by gcongr
          _ = Real.exp (-y) * y ^ q * (1 + y) ^ max (p - 1) 0 := by ring
    have hi2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ q) (Ioi 0) :=
      (integrableOn_Ioi_rpow_mul_exp (m := q) (by linarith) one_pos).congr_fun
        (fun _ _ ↦ by dsimp only; rw [neg_one_mul, mul_comm]) measurableSet_Ioi
    have hdiff_eq : (∫ y in Ioi (0 : ℝ), Real.exp (-y) * (1 + u * y / κ) ^ (p - 1) * y ^ q) /
          Real.Gamma (q + 1) - 1 =
        (∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ q * ((1 + u * y / κ) ^ (p - 1) - 1)) /
          Real.Gamma (q + 1) := by
      have heq_sub : ∫ y in Ioi (0 : ℝ),
          Real.exp (-y) * y ^ q * ((1 + u * y / κ) ^ (p - 1) - 1) =
          (∫ y in Ioi (0 : ℝ), Real.exp (-y) * (1 + u * y / κ) ^ (p - 1) * y ^ q) -
            Real.Gamma (q + 1) := by
        rw [hGam, ← integral_sub hi1 hi2]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
      rw [heq_sub, sub_div, div_self hGam_pos.ne']
    rw [hdiff_eq, abs_div, abs_of_pos hGam_pos]
    have hnorm : |∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ q * ((1 + u * y / κ) ^ (p - 1) - 1)| ≤
        C₀ * u := by
      have hi_diff : IntegrableOn
          (fun y : ℝ ↦ Real.exp (-y) * y ^ q * ((1 + u * y / κ) ^ (p - 1) - 1)) (Ioi 0) :=
        (hi1.sub hi2).congr_fun (fun y _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
      have htri : |∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ q * ((1 + u * y / κ) ^ (p - 1) - 1)| ≤
          ∫ y in Ioi (0 : ℝ), ‖Real.exp (-y) * y ^ q * ((1 + u * y / κ) ^ (p - 1) - 1)‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun y ↦ Real.exp (-y) * y ^ q * ((1 + u * y / κ) ^ (p - 1) - 1))
      calc |∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ q * ((1 + u * y / κ) ^ (p - 1) - 1)|
          ≤ ∫ y in Ioi (0 : ℝ), ‖Real.exp (-y) * y ^ q * ((1 + u * y / κ) ^ (p - 1) - 1)‖ := htri
        _ ≤ ∫ y in Ioi (0 : ℝ),
              (|p - 1| / κ * u) * (Real.exp (-y) * y ^ (q + 1) * (1 + y) ^ max (p - 2) 0) := by
            refine setIntegral_mono_on hi_diff.norm (hint_dom.const_mul _) measurableSet_Ioi
              fun y hy ↦ ?_
            have hy0 : 0 < y := hy
            have hmvt := h_mvt (u * y / κ) (div_nonneg (mul_nonneg hu0.le hy0.le) hκ0.le)
            have h1uy : (1 + u * y / κ) ^ max (p - 2) 0 ≤ (1 + y) ^ max (p - 2) 0 := by
              refine rpow_le_rpow (by positivity) ?_ (le_max_right _ _)
              have huy : u * y / κ ≤ y := by rw [div_le_iff₀ hκ0]; nlinarith [hu.2]
              linarith
            have hyq1 : y ^ q * y = y ^ (q + 1) := by rw [rpow_add hy0, rpow_one]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _),
              abs_of_pos (rpow_pos_of_pos hy0 _)]
            calc Real.exp (-y) * y ^ q * |(1 + u * y / κ) ^ (p - 1) - 1|
                ≤ Real.exp (-y) * y ^ q * (|p - 1| * (1 + u * y / κ) ^ max (p - 2) 0 *
                    (u * y / κ)) := by gcongr
              _ ≤ Real.exp (-y) * y ^ q * (|p - 1| * (1 + y) ^ max (p - 2) 0 *
                    (u * y / κ)) := by gcongr
              _ = (|p - 1| / κ * u) *
                    (Real.exp (-y) * y ^ (q + 1) * (1 + y) ^ max (p - 2) 0) := by
                    linear_combination (Real.exp (-y) * |p - 1| * (1 + y) ^ max (p - 2) 0 *
                      (u / κ)) * hyq1
        _ = C₀ * u := by rw [integral_const_mul]; dsimp [C₀]; ring
    rw [div_le_iff₀ hGam_pos]
    nlinarith [div_mul_cancel₀ C₀ hGam_pos.ne']
  have hisO : (fun u ↦ affineEigenUp a c σ lam u /
      (affineUpConst a c σ lam * u ^ affineBoundaryExp a σ *
        Real.exp (-affineDriftScale c σ / u)) - 1) =O[𝓝[>] 0] id := by
    refine IsBigO.of_bound (C₀ / Real.Gamma (q + 1)) ?_
    filter_upwards [Ioo_mem_nhdsGT hκ0] with u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hu.1]
    exact hbound u hu
  refine ⟨hisO, ?_⟩
  have hlim_ratio : Tendsto (fun u ↦ affineEigenUp a c σ lam u /
      (affineUpConst a c σ lam * u ^ affineBoundaryExp a σ *
        Real.exp (-affineDriftScale c σ / u))) (𝓝[>] 0) (𝓝 1) := by
    have h0 := hisO.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa using h0.add_const 1
  have hlim_scale : Tendsto (fun u ↦ affineUpConst a c σ lam * u ^ affineBoundaryExp a σ *
      Real.exp (-affineDriftScale c σ / u)) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_assoc, mul_zero] using (tendsto_rpow_mul_exp_neg_div_zero hκ0).const_mul
      (affineUpConst a c σ lam)
  have hmul := hlim_ratio.mul hlim_scale
  rw [one_mul] at hmul
  refine hmul.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
  have hc_pos := (affineConsts_pos a c σ lam hσ hlam).1 hc.ne
  have hden : affineUpConst a c σ lam * u ^ affineBoundaryExp a σ *
      Real.exp (-affineDriftScale c σ / u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc_pos.ne' (rpow_pos_of_pos hu _).ne') (exp_pos _).ne'
  exact div_mul_cancel₀ _ hden

/-- For $c < 0$, $\psi_\downarrow(0+) = \kappa^{\rho_-}\Gamma(-\rho_-) \in (0, \infty)$. -/
theorem tendsto_affineEigenDown_zero_of_neg (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : c < 0) :
    Tendsto (affineEigenDown a c σ lam) (𝓝[>] 0)
      (𝓝 (affineZeroLimitConst a c σ lam)) := by
  let p := -affineCharRootNeg a σ lam
  let q := affineCharRootPos a σ lam
  let κ := affineDriftScale c σ
  have hp0 : 0 < p := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
  have hq0 : 0 < q := affineCharRootPos_pos a hσ hlam
  have hκ0 : 0 < κ := div_pos (mul_pos two_pos (abs_pos.mpr hc.ne)) (sq_pos_of_pos hσ)
  let F : ℝ → ℝ → ℝ := fun u t ↦
    (Ioo (0 : ℝ) (κ / u)).indicator (fun t ↦ Real.exp (-t) * t ^ (p - 1) * (1 - u * t / κ) ^ q) t
  have hrepr : ∀ u ∈ Ioo (0 : ℝ) κ,
      affineEigenDown a c σ lam u = κ ^ (-p) * ∫ t in Ioi (0 : ℝ), F u t := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have huk : 0 < u / κ := div_pos hu0 hκ0
    have hsc := integral_Ioo_upper_comp_mul (a := (1 : ℝ)) huk
      (fun s : ℝ ↦ Real.exp (-(κ / u) * s) * s ^ (p - 1) * (1 - s) ^ q)
    rw [one_div, inv_div] at hsc
    have hind : ∫ t in Ioo (0 : ℝ) (κ / u),
          Real.exp (-(κ / u) * ((u / κ) * t)) * ((u / κ) * t) ^ (p - 1) * (1 - (u / κ) * t) ^ q =
        (u / κ) ^ (p - 1) * ∫ t in Ioi (0 : ℝ), F u t := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      by_cases ht0 : 0 < t
      · have ht_ioi : t ∈ Ioi (0 : ℝ) := ht0
        rw [indicator_of_mem ht_ioi]
        dsimp [F]
        by_cases htu : t < κ / u
        · have hmem : t ∈ Ioo (0 : ℝ) (κ / u) := ⟨ht0, htu⟩
          rw [indicator_of_mem hmem, indicator_of_mem hmem,
            mul_rpow huk.le ht0.le,
            show -(κ / u) * ((u / κ) * t) = -t by field_simp [hu0.ne', hκ0.ne'],
            show (u / κ) * t = u * t / κ by ring]
          ring
        · have hnot : t ∉ Ioo (0 : ℝ) (κ / u) := fun h ↦ htu h.2
          rw [indicator_of_notMem hnot, indicator_of_notMem hnot, mul_zero]
      · have hnot : t ∉ Ioo (0 : ℝ) (κ / u) := fun h ↦ ht0 h.1
        have hnot' : t ∉ Ioi (0 : ℝ) := ht0
        rw [indicator_of_notMem hnot, indicator_of_notMem hnot', mul_zero]
    rw [affineEigenDown_def, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    change u ^ (-p) * kummerBetaMom 0 (-1) p q (κ / u) = _
    have hbeta : kummerBetaMom 0 (-1) p q (κ / u) =
        ∫ s in Ioo (0 : ℝ) 1, Real.exp (-(κ / u) * s) * s ^ (p - 1) * (1 - s) ^ q := by
      rw [kummerBetaMom_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [pow_zero, one_mul, neg_one_mul]
    rw [hbeta, hsc, hind]
    calc u ^ (-p) * (u / κ * ((u / κ) ^ (p - 1) * ∫ t in Ioi (0 : ℝ), F u t))
        = (u ^ (-p) * (u / κ * (u / κ) ^ (p - 1))) * ∫ t in Ioi (0 : ℝ), F u t := by ring
      _ = κ ^ (-p) * ∫ t in Ioi (0 : ℝ), F u t := by
            rw [rpow_neg_mul_div_rpow_pred hu0 hκ0]
  have hbound_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (p - 1)) (Ioi 0) :=
    (integrableOn_Ioi_rpow_mul_exp (m := p - 1) (by linarith) one_pos).congr_fun
      (fun _ _ ↦ by dsimp only; rw [neg_one_mul, mul_comm]) measurableSet_Ioi
  have hmeas : ∀ᶠ u in 𝓝[>] 0, AEStronglyMeasurable (F u) (volume.restrict (Ioi 0)) := by
    filter_upwards [Ioo_mem_nhdsGT hκ0] with u hu
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (p - 1) * (1 - u * t / κ) ^ q)
        (Ioo 0 (κ / u)) :=
      (((continuous_neg.rexp).continuousOn.mul
        (continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Ioo 0 (κ / u)) ↦ Or.inl ht.1.ne')).mul
        (((continuous_const.sub ((continuous_const.mul continuous_id).div_const κ)).continuousOn
          ).rpow_const fun (t : ℝ) (ht : t ∈ Ioo 0 (κ / u)) ↦ Or.inl (by
            have hut : u * t / κ < 1 := (div_lt_one hκ0).mpr (by
              have := (lt_div_iff₀' hu.1).mp ht.2; linarith)
            dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; linarith)))
    exact aestronglyMeasurable_indicator_Ioo_on_Ioi hcont
  have h_bound : ∀ᶠ u in 𝓝[>] 0, ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ‖F u t‖ ≤ Real.exp (-t) * t ^ (p - 1) := by
    filter_upwards [Ioo_mem_nhdsGT hκ0] with u hu
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    dsimp [F]
    by_cases htu : t < κ / u
    · have h1u_pos : 0 < 1 - u * t / κ := by
        have := (lt_div_iff₀' hu.1).mp htu
        rw [sub_pos, div_lt_one hκ0]; linarith
      have h1u_le : (1 - u * t / κ) ^ q ≤ 1 :=
        rpow_le_one h1u_pos.le (sub_le_self _ (div_nonneg (mul_nonneg hu.1.le ht0.le) hκ0.le))
          hq0.le
      have hmem : t ∈ Ioo (0 : ℝ) (κ / u) := ⟨ht0, htu⟩
      rw [indicator_of_mem hmem]
      change |Real.exp (-t) * t ^ (p - 1) * (1 - u * t / κ) ^ q| ≤ Real.exp (-t) * t ^ (p - 1)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg ht0.le _))
        (rpow_nonneg h1u_pos.le _))]
      exact mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (rpow_nonneg ht0.le _)) h1u_le
    · have hnot : t ∉ Ioo (0 : ℝ) (κ / u) := fun h ↦ htu h.2
      rw [indicator_of_notMem hnot]
      change |0| ≤ Real.exp (-t) * t ^ (p - 1)
      rw [abs_zero]
      exact mul_nonneg (exp_pos _).le (rpow_nonneg ht0.le _)
  have h_lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      Tendsto (fun u ↦ F u t) (𝓝[>] 0) (𝓝 (Real.exp (-t) * t ^ (p - 1))) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hlt_ev : ∀ᶠ u in 𝓝[>] 0, t < κ / u :=
      (Filter.Tendsto.const_mul_atTop hκ0 tendsto_inv_nhdsGT_zero).eventually
        (eventually_gt_atTop t)
    have hsub_lim : Tendsto (fun u ↦ Real.exp (-t) * t ^ (p - 1) * (1 - u * t / κ) ^ q)
        (𝓝[>] 0) (𝓝 (Real.exp (-t) * t ^ (p - 1))) := by
      have hc : ContinuousAt (fun u : ℝ ↦ Real.exp (-t) * t ^ (p - 1) * (1 - u * t / κ) ^ q) 0 :=
        continuousAt_const.mul
          (((continuousAt_const.sub
            ((continuousAt_id.mul continuousAt_const).div_const κ)).rpow_const
            (Or.inl (by norm_num))))
      simpa using hc.continuousWithinAt.tendsto
    refine hsub_lim.congr' (hlt_ev.mono fun u htu ↦ ?_)
    have hmem : t ∈ Ioo (0 : ℝ) (κ / u) := ⟨ht0, htu⟩
    dsimp [F]; rw [indicator_of_mem hmem]
  have hint_lim := tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ Real.exp (-t) * t ^ (p - 1)) hmeas h_bound hbound_int h_lim
  have hGam : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (p - 1) = Real.Gamma p := by
    rw [Real.Gamma_eq_integral hp0]
  rw [hGam] at hint_lim
  have hscaled := hint_lim.const_mul (κ ^ (-p))
  have hval : κ ^ (-p) * Real.Gamma p = affineZeroLimitConst a c σ lam := by
    rw [affineZeroLimitConst_def]; dsimp [p, κ]; rw [neg_neg]
  rw [hval] at hscaled
  exact hscaled.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hκ0) fun u hu ↦ (hrepr u hu).symm)

/-- Integral representation of `affineEigenUp` for positive drift $c > 0$:
$\psi_\uparrow(u) = \kappa^{\rho_-} \int_0^\infty e^{-s} s^{-\rho_- - 1}
(1 + u s / \kappa)^{\rho_+}\,\mathrm{d}s$. -/
theorem affineEigenUp_eq_posDrift_integral {a c σ lam u : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : 0 < c) (hu : 0 < u) :
    affineEigenUp a c σ lam u = affineDriftScale c σ ^ affineCharRootNeg a σ lam *
      ∫ s in Ioi (0 : ℝ),
        Real.exp (-s) * s ^ (-affineCharRootNeg a σ lam - 1) *
          (1 + u * s / affineDriftScale c σ) ^ affineCharRootPos a σ lam := by
  let p := -affineCharRootNeg a σ lam
  let q := affineCharRootPos a σ lam
  let κ := affineDriftScale c σ
  obtain ⟨hp0, hq0, hκ0⟩ := affineParams_pos (a := a) hσ hlam hc.ne'
  change 0 < p at hp0
  change 0 < q at hq0
  change 0 < κ at hκ0
  have hscale : (u / κ) * ∫ s in Ioi (0 : ℝ),
      Real.exp (-(κ / u) * ((u / κ) * s)) * ((u / κ) * s) ^ (p - 1) *
        (1 + (u / κ) * s) ^ q =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(κ / u) * t) * t ^ (p - 1) * (1 + t) ^ q := by
    have hi := (integral_comp_mul_left_Ioi'
      (fun t : ℝ ↦ Real.exp (-(κ / u) * t) * t ^ (p - 1) * (1 + t) ^ q) 0
      (div_pos hu hκ0)).symm
    rw [mul_zero, smul_eq_mul] at hi
    exact hi.symm
  have heq_s : ∫ s in Ioi (0 : ℝ),
      Real.exp (-(κ / u) * ((u / κ) * s)) * ((u / κ) * s) ^ (p - 1) * (1 + (u / κ) * s) ^ q =
      (u / κ) ^ (p - 1) * ∫ s in Ioi (0 : ℝ),
        Real.exp (-s) * s ^ (p - 1) * (1 + u * s / κ) ^ q := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hks : -(κ / u) * ((u / κ) * s) = -s := by field_simp [hu.ne', hκ0.ne']
    rw [hks, mul_rpow (div_pos hu hκ0).le hs0.le, show (u / κ) * s = u * s / κ by ring]
    ring
  rw [affineEigenUp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hc.le)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hc.ne'), kummerGammaPosMom_def]
  change u ^ (-p) * ∫ t in Ioi (0 : ℝ),
      t ^ (0 : ℕ) * Real.exp (-(κ / u) * t) * t ^ (p - 1) * (1 + t) ^ q = _
  have hsimp : (∫ t in Ioi (0 : ℝ),
      t ^ (0 : ℕ) * Real.exp (-(κ / u) * t) * t ^ (p - 1) * (1 + t) ^ q) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(κ / u) * t) * t ^ (p - 1) * (1 + t) ^ q := by
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [pow_zero, one_mul]
  rw [hsimp, ← hscale, heq_s]
  calc u ^ (-p) * (u / κ * ((u / κ) ^ (p - 1) *
          ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (p - 1) * (1 + u * s / κ) ^ q))
      = (u ^ (-p) * (u / κ * (u / κ) ^ (p - 1))) *
          ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (p - 1) * (1 + u * s / κ) ^ q := by ring
    _ = κ ^ (-p) *
          ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (p - 1) * (1 + u * s / κ) ^ q := by
        rw [rpow_neg_mul_div_rpow_pred hu hκ0]
    _ = affineDriftScale c σ ^ affineCharRootNeg a σ lam *
          ∫ s in Ioi (0 : ℝ),
            Real.exp (-s) * s ^ (-affineCharRootNeg a σ lam - 1) *
              (1 + u * s / affineDriftScale c σ) ^ affineCharRootPos a σ lam := by
          dsimp only [p, q, κ]; rw [neg_neg]

/-- For $c > 0$, $\psi_\uparrow(0+) = \kappa^{\rho_-}\Gamma(-\rho_-) \in (0, \infty)$. -/
theorem tendsto_affineEigenUp_zero_of_pos (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : 0 < c) :
    Tendsto (affineEigenUp a c σ lam) (𝓝[>] 0)
      (𝓝 (affineZeroLimitConst a c σ lam)) := by
  let p := -affineCharRootNeg a σ lam
  let q := affineCharRootPos a σ lam
  let κ := affineDriftScale c σ
  have hp0 : 0 < p := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
  have hq0 : 0 < q := affineCharRootPos_pos a hσ hlam
  have hκ0 : 0 < κ := div_pos (mul_pos two_pos (abs_pos.mpr hc.ne')) (sq_pos_of_pos hσ)
  let G : ℝ → ℝ → ℝ := fun u s ↦ Real.exp (-s) * s ^ (p - 1) * (1 + u * s / κ) ^ q
  have hdom : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ (p - 1) * (1 + s) ^ q) (Ioi 0) :=
    (integrableOn_Ioi_rpow_one_add_exp (α := p - 1) (β := q) (by linarith) one_pos).congr_fun
      (fun _ _ ↦ by dsimp only; rw [neg_one_mul]; ring) measurableSet_Ioi
  have hmeas : ∀ᶠ u in 𝓝[>] 0, AEStronglyMeasurable (G u) (volume.restrict (Ioi 0)) := by
    filter_upwards [Ioo_mem_nhdsGT hκ0] with u hu
    have hc_on : ContinuousOn (G u) (Ioi 0) :=
      ((continuous_neg.rexp).continuousOn.mul
        (continuousOn_id.rpow_const fun (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) ↦ Or.inl hs.ne')).mul
        (((continuous_const.add ((continuous_const.mul continuous_id).div_const κ)).continuousOn
          ).rpow_const fun (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) ↦ Or.inl (by
            dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
            have hs0 : 0 < s := hs
            have hu0 : 0 < u := hu.1
            positivity))
    exact hc_on.aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᶠ u in 𝓝[>] 0, ∀ᵐ s ∂(volume.restrict (Ioi 0)),
      ‖G u s‖ ≤ Real.exp (-s) * s ^ (p - 1) * (1 + s) ^ q := by
    filter_upwards [Ioo_mem_nhdsGT hκ0] with u hu
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le
      (rpow_nonneg hs0.le _)) (rpow_nonneg (by positivity) _))]
    have h1u : (1 + u * s / κ) ^ q ≤ (1 + s) ^ q := by
      refine rpow_le_rpow (by positivity) ?_ hq0.le
      have hus : u * s / κ ≤ s := by rw [div_le_iff₀ hκ0]; nlinarith [hu.2]
      linarith
    gcongr
  have hlim : ∀ᵐ s ∂(volume.restrict (Ioi 0)),
      Tendsto (fun u ↦ G u s) (𝓝[>] 0) (𝓝 (Real.exp (-s) * s ^ (p - 1))) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦ ?_
    have hc_at : ContinuousAt (fun u ↦ G u s) 0 :=
      continuousAt_const.mul
        (((continuousAt_const.add ((continuousAt_id.mul continuousAt_const).div_const κ)).rpow_const
          (Or.inl (by norm_num))))
    simpa [G] using hc_at.continuousWithinAt.tendsto
  have hint := tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ Real.exp (-s) * s ^ (p - 1) * (1 + s) ^ q) hmeas hbound hdom hlim
  have hGam : ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (p - 1) = Real.Gamma p := by
    rw [Real.Gamma_eq_integral hp0]
  rw [hGam] at hint
  have hscaled := hint.const_mul (κ ^ (-p))
  have hval : κ ^ (-p) * Real.Gamma p = affineZeroLimitConst a c σ lam := by
    rw [affineZeroLimitConst_def]; dsimp [p, κ]; rw [neg_neg]
  rw [hval] at hscaled
  exact hscaled.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ by
    dsimp only [G, p, q, κ]
    rw [neg_neg]
    exact (affineEigenUp_eq_posDrift_integral (a := a) hσ hlam hc hu).symm)

/-- For $c > 0$, $\psi_\downarrow(u) / (C_\uparrow u^\beta e^{\kappa/u}) \to 1$ as $u \to 0+$. -/
theorem tendsto_affineEigenDown_zero_of_pos (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : 0 < c) :
    Tendsto (fun u ↦ affineEigenDown a c σ lam u /
        (affineUpConst a c σ lam * u ^ affineBoundaryExp a σ *
          Real.exp (affineDriftScale c σ / u)))
      (𝓝[>] 0) (𝓝 1) := by
  let p := -affineCharRootNeg a σ lam
  let q := affineCharRootPos a σ lam
  let κ := affineDriftScale c σ
  obtain ⟨hp0, hq0, hκ0⟩ := affineParams_pos (a := a) hσ hlam hc.ne'
  change 0 < p at hp0
  change 0 < q at hq0
  change 0 < κ at hκ0
  have hsum_exp : 1 + q - p = affineBoundaryExp a σ := affineSumExp a σ lam hσ
  have hGam : ∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ q = Real.Gamma (q + 1) := by
    rw [Real.Gamma_eq_integral (by linarith)]; simp
  have hGam_pos : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hbeta_int : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (p - 1) * r ^ q) (Ioo 0 1) :=
    (integrableOn_Ioo_rpow_one_sub (p := q + 1) (q := p - 1) (by linarith) (by linarith)).congr_fun
      (fun r _ ↦ by dsimp only; rw [add_sub_cancel_right, mul_comm]) measurableSet_Ioo
  let B₂ : ℝ := ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (p - 1) * r ^ q
  let F₁ : ℝ → ℝ → ℝ := fun u y ↦ (Ioo (0 : ℝ) (κ / (2 * u))).indicator
    (fun y ↦ Real.exp (-y) * (1 - u * y / κ) ^ (p - 1) * y ^ q) y
  let tail : ℝ → ℝ := fun u ↦ ∫ r in Ico (1 / 2 : ℝ) 1,
    Real.exp (-(κ / u) * r) * (1 - r) ^ (p - 1) * r ^ q
  have hsplit : ∀ u ∈ Ioi (0 : ℝ),
      affineEigenDown a c σ lam u /
          (affineUpConst a c σ lam * u ^ affineBoundaryExp a σ * Real.exp (κ / u)) =
        (∫ y in Ioi (0 : ℝ), F₁ u y) / Real.Gamma (q + 1) +
          (u ^ (-p - affineBoundaryExp a σ) * tail u) /
            affineUpConst a c σ lam := by
    intro u hu
    have hu0 : 0 < u := hu
    have hpre : affineUpConst a c σ lam * u ^ affineBoundaryExp a σ * Real.exp (κ / u) =
        (κ ^ (-q - 1) * u ^ affineBoundaryExp a σ * Real.exp (κ / u)) * Real.Gamma (q + 1) := by
      rw [affineUpConst_def]; change κ ^ (-q - 1) * Real.Gamma (q + 1) * _ * _ = _
      ring
    have heq_down : affineEigenDown a c σ lam u = u ^ (-p) * Real.exp (κ / u) *
        ∫ r in Ioo (0 : ℝ) 1, Real.exp (-(κ / u) * r) * (1 - r) ^ (p - 1) * r ^ q := by
      rw [affineEigenDown_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hc.le)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc.ne'), kummerBetaMom_def]
      have hsym : (∫ s in Ioo (0 : ℝ) 1, s ^ (0 : ℕ) * Real.exp (1 * (κ / u) * s) * s ^ (p - 1) *
            (1 - s) ^ q) =
          ∫ r in Ioo (0 : ℝ) 1, Real.exp ((κ / u) * (1 - r)) * (1 - r) ^ (p - 1) * r ^ q := by
        rw [integral_Ioo_one_sub (fun s : ℝ ↦ s ^ (0 : ℕ) * Real.exp (1 * (κ / u) * s) *
          s ^ (p - 1) * (1 - s) ^ q)]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
          rw [pow_zero, one_mul, one_mul, sub_sub_cancel]
      change u ^ (-p) * ∫ s in Ioo (0 : ℝ) 1,
          s ^ (0 : ℕ) * Real.exp (1 * (κ / u) * s) * s ^ (p - 1) * (1 - s) ^ q = _
      have hpull : Real.exp (κ / u) *
            ∫ r in Ioo (0 : ℝ) 1, Real.exp (-(κ / u) * r) * (1 - r) ^ (p - 1) * r ^ q =
          ∫ r in Ioo (0 : ℝ) 1, Real.exp ((κ / u) * (1 - r)) * (1 - r) ^ (p - 1) * r ^ q := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
        congr 2; ring_nf
      rw [hsym, ← hpull, mul_assoc]
    have hint_r : IntegrableOn (fun r : ℝ ↦ Real.exp (-(κ / u) * r) * (1 - r) ^ (p - 1) * r ^ q)
        (Ioo 0 1) := by
      refine hbeta_int.mono' ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
      · exact (((continuous_const.mul continuous_id).rexp.continuousOn.mul
            (((continuous_const.sub continuous_id).continuousOn).rpow_const fun (x : ℝ)
              (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by
                dsimp only [Pi.sub_apply, id_eq]; linarith [hx.2]))).mul
            (continuousOn_id.rpow_const fun (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) ↦
              Or.inl hx.1.ne')).aestronglyMeasurable measurableSet_Ioo
      · have hexp_le : Real.exp (-(κ / u) * r) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hκ0 hu0).le) hr.1.le)
        have hpos_b : 0 ≤ (1 - r) ^ (p - 1) * r ^ q :=
          mul_nonneg (rpow_nonneg (sub_pos.mpr hr.2).le _) (rpow_nonneg hr.1.le _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le
          (rpow_nonneg (sub_pos.mpr hr.2).le _)) (rpow_nonneg hr.1.le _))]
        calc Real.exp (-(κ / u) * r) * (1 - r) ^ (p - 1) * r ^ q
            = Real.exp (-(κ / u) * r) * ((1 - r) ^ (p - 1) * r ^ q) := by ring
          _ ≤ 1 * ((1 - r) ^ (p - 1) * r ^ q) := mul_le_mul_of_nonneg_right hexp_le hpos_b
          _ = (1 - r) ^ (p - 1) * r ^ q := one_mul _
    have hunion_r : Ioo (0 : ℝ) (1 / 2) ∪ Ico (1 / 2) 1 = Ioo (0 : ℝ) 1 :=
      Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)
    have hdisj_r : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hadd_r := setIntegral_union hdisj_r measurableSet_Ico
      (hint_r.mono_set (hunion_r ▸ subset_union_left))
      (hint_r.mono_set (hunion_r ▸ subset_union_right))
    rw [hunion_r] at hadd_r
    have huk : 0 < u / κ := div_pos hu0 hκ0
    have hsc := integral_Ioo_upper_comp_mul (a := (1 / 2 : ℝ)) huk
      (fun r : ℝ ↦ Real.exp (-(κ / u) * r) * (1 - r) ^ (p - 1) * r ^ q)
    rw [show (1 / 2 : ℝ) / (u / κ) = κ / (2 * u) by field_simp [hu0.ne', hκ0.ne']] at hsc
    have hind₁ : ∫ y in Ioo (0 : ℝ) (κ / (2 * u)),
          Real.exp (-(κ / u) * ((u / κ) * y)) * (1 - (u / κ) * y) ^ (p - 1) * ((u / κ) * y) ^ q =
        (u / κ) ^ q * ∫ y in Ioi (0 : ℝ), F₁ u y := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      by_cases hy0 : 0 < y
      · have hy_ioi : y ∈ Ioi (0 : ℝ) := hy0
        rw [indicator_of_mem hy_ioi]
        dsimp [F₁]
        by_cases hyu : y < κ / (2 * u)
        · have hmem : y ∈ Ioo (0 : ℝ) (κ / (2 * u)) := ⟨hy0, hyu⟩
          rw [indicator_of_mem hmem, indicator_of_mem hmem,
            mul_rpow huk.le hy0.le,
            show -(κ / u) * ((u / κ) * y) = -y by field_simp [hu0.ne', hκ0.ne'],
            show (u / κ) * y = u * y / κ by ring]
          ring
        · have hnot : y ∉ Ioo (0 : ℝ) (κ / (2 * u)) := fun h ↦ hyu h.2
          rw [indicator_of_notMem hnot, indicator_of_notMem hnot, mul_zero]
      · have hnot : y ∉ Ioo (0 : ℝ) (κ / (2 * u)) := fun h ↦ hy0 h.1
        have hnot' : y ∉ Ioi (0 : ℝ) := hy0
        rw [indicator_of_notMem hnot, indicator_of_notMem hnot', mul_zero]
    rw [hind₁] at hsc
    have hup_pre :
        u ^ (-p) * ((u / κ) * (u / κ) ^ q) = κ ^ (-q - 1) * u ^ affineBoundaryExp a σ := by
      have h1 : (u / κ) * (u / κ) ^ q = (u / κ) ^ (1 + q) := by
        nth_rw 1 [← rpow_one (u / κ)]
        rw [← rpow_add huk]
      rw [h1, div_rpow hu0.le hκ0.le, show (-q - 1 : ℝ) = -(1 + q) by ring, rpow_neg hκ0.le,
        div_eq_mul_inv, mul_left_comm, ← mul_assoc, ← rpow_add hu0,
        show 1 + q + -p = affineBoundaryExp a σ by rw [← hsum_exp]; ring]
      ring
    have hC_pos : 0 < affineUpConst a c σ lam := (affineConsts_pos a c σ lam hσ hlam).1 hc.ne'
    have hup_ne : κ ^ (-q - 1) * u ^ affineBoundaryExp a σ * Real.exp (κ / u) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (rpow_pos_of_pos hκ0 _).ne' (rpow_pos_of_pos hu0 _).ne')
        (exp_pos _).ne'
    rw [heq_down, hadd_r, mul_add, add_div, hsc]
    have h1eq : u ^ (-p) * Real.exp (κ / u) * ((u / κ) * ((u / κ) ^ q *
          ∫ y in Ioi (0 : ℝ), F₁ u y)) /
          (affineUpConst a c σ lam * u ^ affineBoundaryExp a σ * Real.exp (κ / u)) =
        (∫ y in Ioi (0 : ℝ), F₁ u y) / Real.Gamma (q + 1) := by
      rw [hpre]
      have hnum : u ^ (-p) * Real.exp (κ / u) *
            ((u / κ) * ((u / κ) ^ q * ∫ y in Ioi (0 : ℝ), F₁ u y)) =
          (κ ^ (-q - 1) * u ^ affineBoundaryExp a σ * Real.exp (κ / u)) *
            ∫ y in Ioi (0 : ℝ), F₁ u y := by
        linear_combination (Real.exp (κ / u) * ∫ y in Ioi (0 : ℝ), F₁ u y) * hup_pre
      rw [hnum, mul_div_mul_left _ _ hup_ne]
    have h2eq : u ^ (-p) * Real.exp (κ / u) * tail u /
          (affineUpConst a c σ lam * u ^ affineBoundaryExp a σ * Real.exp (κ / u)) =
        u ^ (-p - affineBoundaryExp a σ) * tail u / affineUpConst a c σ lam := by
      have hsub : u ^ (-p - affineBoundaryExp a σ) =
          u ^ (-p) * (u ^ affineBoundaryExp a σ)⁻¹ := by
        rw [sub_eq_add_neg, rpow_add hu0, rpow_neg hu0.le (affineBoundaryExp a σ)]
      rw [hsub]
      have hrexp : Real.exp (κ / u) ≠ 0 := (exp_pos _).ne'
      have hu_p : u ^ (-p) ≠ 0 := (rpow_pos_of_pos hu0 _).ne'
      have hu_b : u ^ affineBoundaryExp a σ ≠ 0 := (rpow_pos_of_pos hu0 _).ne'
      field_simp [hC_pos.ne', hrexp, hu_p, hu_b]
    rw [h1eq, h2eq]
  have hmain_lim : Tendsto (fun u ↦ (∫ y in Ioi (0 : ℝ), F₁ u y) / Real.Gamma (q + 1))
      (𝓝[>] 0) (𝓝 1) := by
    let C₁ : ℝ := max 1 ((1 / 2 : ℝ) ^ (p - 1))
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hdom₁ : IntegrableOn (fun y : ℝ ↦ C₁ * (Real.exp (-y) * y ^ q)) (Ioi 0) :=
      ((integrableOn_Ioi_rpow_mul_exp (m := q) (by linarith) one_pos).congr_fun
        (fun _ _ ↦ by rw [neg_one_mul, mul_comm]) measurableSet_Ioi).const_mul C₁
    have hmeas₁ : ∀ᶠ u in 𝓝[>] 0, AEStronglyMeasurable (F₁ u) (volume.restrict (Ioi 0)) := by
      filter_upwards [Ioo_mem_nhdsGT hκ0] with u hu
      have h2u_pos : 0 < 2 * u := by linarith [hu.1]
      have hcont : ContinuousOn
          (fun y : ℝ ↦ Real.exp (-y) * (1 - u * y / κ) ^ (p - 1) * y ^ q)
          (Ioo 0 (κ / (2 * u))) :=
        (((continuous_neg.rexp).continuousOn.mul
          (((continuous_const.sub ((continuous_const.mul continuous_id).div_const κ)).continuousOn
            ).rpow_const fun (y : ℝ) (hy : y ∈ Ioo 0 (κ / (2 * u))) ↦ Or.inl (by
              have hyu : u * y / κ < 1 / 2 := (div_lt_iff₀ hκ0).mpr (by
                have := (lt_div_iff₀' h2u_pos).mp hy.2; linarith)
              dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; linarith))).mul
          (continuousOn_id.rpow_const fun (y : ℝ) (hy : y ∈ Ioo 0 (κ / (2 * u))) ↦
            Or.inl hy.1.ne'))
      exact aestronglyMeasurable_indicator_Ioo_on_Ioi hcont
    have hbound₁ : ∀ᶠ u in 𝓝[>] 0, ∀ᵐ y ∂(volume.restrict (Ioi 0)),
        ‖F₁ u y‖ ≤ C₁ * (Real.exp (-y) * y ^ q) := by
      filter_upwards [Ioo_mem_nhdsGT hκ0] with u hu
      have h2u_pos : 0 < 2 * u := by linarith [hu.1]
      refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_
      have hy0 : 0 < y := hy
      dsimp [F₁]
      by_cases hyu : y < κ / (2 * u)
      · have hyu_lt : u * y / κ < 1 / 2 := (div_lt_iff₀ hκ0).mpr (by
          have := (lt_div_iff₀' h2u_pos).mp hyu; linarith)
        have h1u_ge : 1 / 2 < 1 - u * y / κ := by linarith
        have h1u_le : 1 - u * y / κ ≤ 1 :=
          sub_le_self _ (div_nonneg (mul_nonneg hu.1.le hy0.le) hκ0.le)
        have hpow_le : (1 - u * y / κ) ^ (p - 1) ≤ C₁ := by
          rcases le_or_gt 0 (p - 1) with hp1 | hp1
          · exact (rpow_le_one (by linarith) h1u_le hp1).trans (le_max_left _ _)
          · exact (rpow_le_rpow_of_nonpos (by norm_num) h1u_ge.le hp1.le).trans (le_max_right _ _)
        have hmem : y ∈ Ioo (0 : ℝ) (κ / (2 * u)) := ⟨hy0, hyu⟩
        rw [indicator_of_mem hmem]
        change |Real.exp (-y) * (1 - u * y / κ) ^ (p - 1) * y ^ q| ≤ C₁ * (Real.exp (-y) * y ^ q)
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (by linarith) _))
          (rpow_nonneg hy0.le _))]
        calc Real.exp (-y) * (1 - u * y / κ) ^ (p - 1) * y ^ q
            = (1 - u * y / κ) ^ (p - 1) * (Real.exp (-y) * y ^ q) := by ring
          _ ≤ C₁ * (Real.exp (-y) * y ^ q) :=
              mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (exp_pos _).le (rpow_nonneg hy0.le _))
      · have hnot : y ∉ Ioo (0 : ℝ) (κ / (2 * u)) := fun h ↦ hyu h.2
        rw [indicator_of_notMem hnot]
        change |0| ≤ C₁ * (Real.exp (-y) * y ^ q)
        rw [abs_zero]
        exact mul_nonneg hC₁_pos.le (mul_nonneg (exp_pos _).le (rpow_nonneg hy0.le _))
    have hlim₁ : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
        Tendsto (fun u ↦ F₁ u y) (𝓝[>] 0) (𝓝 (Real.exp (-y) * y ^ q)) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_
      have hy0 : 0 < y := hy
      have hev : ∀ᶠ u in 𝓝[>] 0, y < κ / (2 * u) :=
        ((Filter.Tendsto.const_mul_atTop (half_pos hκ0) tendsto_inv_nhdsGT_zero).congr fun u ↦ by
          ring).eventually (eventually_gt_atTop y)
      have hsub : Tendsto (fun u ↦ Real.exp (-y) * (1 - u * y / κ) ^ (p - 1) * y ^ q)
          (𝓝[>] 0) (𝓝 (Real.exp (-y) * y ^ q)) := by
        have hc : ContinuousAt
            (fun u : ℝ ↦ Real.exp (-y) * (1 - u * y / κ) ^ (p - 1) * y ^ q) 0 :=
          (continuousAt_const.mul
            ((continuousAt_const.sub
              ((continuousAt_id.mul continuousAt_const).div_const κ)).rpow_const
              (Or.inl (by norm_num)))).mul continuousAt_const
        simpa using hc.continuousWithinAt.tendsto
      refine hsub.congr' (hev.mono fun u hyu ↦ ?_)
      have hmem : y ∈ Ioo (0 : ℝ) (κ / (2 * u)) := ⟨hy0, hyu⟩
      dsimp [F₁]; rw [indicator_of_mem hmem]
    have hint := tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ C₁ * (Real.exp (-y) * y ^ q)) hmeas₁ hbound₁ hdom₁ hlim₁
    rw [hGam] at hint
    simpa [div_self hGam_pos.ne'] using hint.div_const (Real.Gamma (q + 1))
  have htail_lim : Tendsto
      (fun u ↦ u ^ (-p - affineBoundaryExp a σ) * tail u / affineUpConst a c σ lam)
      (𝓝[>] 0) (𝓝 0) := by
    have hC_pos : 0 < affineUpConst a c σ lam := (affineConsts_pos a c σ lam hσ hlam).1 hc.ne'
    have hB₂_nn : 0 ≤ B₂ := setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (rpow_nonneg (sub_pos.mpr hr.2).le _) (rpow_nonneg hr.1.le _)
    have hzero := ((tendsto_rpow_mul_exp_neg_div_zero (β := -p - affineBoundaryExp a σ)
      (half_pos hκ0)).const_mul (B₂ / affineUpConst a c σ lam))
    rw [mul_zero] at hzero
    refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
      (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_) hzero
    · have ht_nn : 0 ≤ tail u := setIntegral_nonneg measurableSet_Ico fun r hr ↦
        mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (by linarith [hr.2]) _))
          (rpow_nonneg (by linarith [hr.1]) _)
      exact div_nonneg (mul_nonneg (rpow_nonneg hu.le _) ht_nn) hC_pos.le
    · have htail_le : tail u ≤ Real.exp (-(κ / (2 * u))) * B₂ := by
        have hint_ico : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (p - 1) * r ^ q) (Ico (1 / 2) 1) :=
          hbeta_int.mono_set fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩
        have hint_tail : IntegrableOn
            (fun r : ℝ ↦ Real.exp (-(κ / u) * r) * (1 - r) ^ (p - 1) * r ^ q) (Ico (1 / 2) 1) := by
          refine hint_ico.mono' ?_ ((ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ ?_)
          · exact (((continuous_const.mul continuous_id).rexp.continuousOn.mul
                (((continuous_const.sub continuous_id).continuousOn).rpow_const fun (x : ℝ)
                  (hx : x ∈ Ico (1 / 2 : ℝ) 1) ↦ Or.inl (by
                    dsimp only [Pi.sub_apply, id_eq]; linarith [hx.2]))).mul
                (continuousOn_id.rpow_const fun (x : ℝ) (hx : x ∈ Ico (1 / 2 : ℝ) 1) ↦
                  Or.inl (by dsimp only [id_eq]; linarith [hx.1]))).aestronglyMeasurable
                measurableSet_Ico
          · have h12 : (0 : ℝ) < r := by linarith [hr.1]
            have hexp : Real.exp (-(κ / u) * r) ≤ 1 := Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hκ0 hu).le) h12.le)
            have hnn : 0 ≤ (1 - r) ^ (p - 1) * r ^ q :=
              mul_nonneg (rpow_nonneg (sub_pos.mpr hr.2).le _) (rpow_nonneg h12.le _)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le
              (rpow_nonneg (sub_pos.mpr hr.2).le _)) (rpow_nonneg h12.le _))]
            calc Real.exp (-(κ / u) * r) * (1 - r) ^ (p - 1) * r ^ q
                = Real.exp (-(κ / u) * r) * ((1 - r) ^ (p - 1) * r ^ q) := by ring
              _ ≤ 1 * ((1 - r) ^ (p - 1) * r ^ q) := mul_le_mul_of_nonneg_right hexp hnn
              _ = (1 - r) ^ (p - 1) * r ^ q := one_mul _
        have hstep1 : tail u ≤ ∫ r in Ico (1 / 2 : ℝ) 1,
            Real.exp (-(κ / (2 * u))) * ((1 - r) ^ (p - 1) * r ^ q) := by
          refine setIntegral_mono_on hint_tail (hint_ico.const_mul _) measurableSet_Ico
            fun r hr ↦ ?_
          have hnn : 0 ≤ (1 - r) ^ (p - 1) * r ^ q :=
            mul_nonneg (rpow_nonneg (sub_pos.mpr hr.2).le _) (rpow_nonneg (by linarith [hr.1]) _)
          have hexp : Real.exp (-(κ / u) * r) ≤ Real.exp (-(κ / (2 * u))) := by
            refine Real.exp_le_exp.mpr ?_
            have hku_pos : 0 < κ / u := div_pos hκ0 hu
            have hq2 : κ / (2 * u) = (κ / u) * (1 / 2) := by ring
            nlinarith [hr.1]
          calc Real.exp (-(κ / u) * r) * (1 - r) ^ (p - 1) * r ^ q
              = Real.exp (-(κ / u) * r) * ((1 - r) ^ (p - 1) * r ^ q) := by ring
            _ ≤ Real.exp (-(κ / (2 * u))) * ((1 - r) ^ (p - 1) * r ^ q) :=
                mul_le_mul_of_nonneg_right hexp hnn
        have hstep2 : ∫ r in Ico (1 / 2 : ℝ) 1, (1 - r) ^ (p - 1) * r ^ q ≤ B₂ :=
          setIntegral_mono_set hbeta_int ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
            mul_nonneg (rpow_nonneg (sub_pos.mpr hr.2).le _) (rpow_nonneg hr.1.le _))
            (Eventually.of_forall fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩)
        rw [integral_const_mul] at hstep1
        exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (exp_pos _).le)
      have hexp_eq : Real.exp (-(κ / (2 * u))) = Real.exp (-(κ / 2) / u) := by ring_nf
      calc u ^ (-p - affineBoundaryExp a σ) * tail u / affineUpConst a c σ lam
          ≤ u ^ (-p - affineBoundaryExp a σ) * (Real.exp (-(κ / (2 * u))) * B₂) /
              affineUpConst a c σ lam := by gcongr
        _ = (B₂ / affineUpConst a c σ lam) *
              (u ^ (-p - affineBoundaryExp a σ) * Real.exp (-(κ / 2) / u)) := by
            rw [hexp_eq]; ring
  have hsum := hmain_lim.add htail_lim
  rw [add_zero] at hsum
  exact hsum.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ (hsplit u hu).symm)

/-- For $c \ge 0$, $\psi_\downarrow(u) \to +\infty$ as $u \to 0+$. -/
theorem tendsto_affineEigenDown_zero_of_nonneg (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : 0 ≤ c) :
    Tendsto (affineEigenDown a c σ lam) (𝓝[>] 0) atTop := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hp : 0 < -affineCharRootNeg a σ lam := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
    have hlim : Tendsto (fun u : ℝ ↦ u ^ affineCharRootNeg a σ lam) (𝓝[>] 0) atTop := by
      simpa only [neg_neg] using tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hp)
    exact hlim.congr fun u ↦ (affineEigenDown_zero_drift a σ lam u).symm
  · let κ := affineDriftScale c σ
    have hκ : 0 < κ := div_pos (mul_pos two_pos (abs_pos.mpr hc_pos.ne')) (sq_pos_of_pos hσ)
    have hC_pos : 0 < affineUpConst a c σ lam := (affineConsts_pos a c σ lam hσ hlam).1 hc_pos.ne'
    have hratio := tendsto_affineEigenDown_zero_of_pos a c σ lam hσ hlam hc_pos
    have hscale : Tendsto (fun u : ℝ ↦ affineUpConst a c σ lam * u ^ affineBoundaryExp a σ *
        Real.exp (κ / u)) (𝓝[>] 0) atTop := by
      have h0 := (tendsto_rpow_mul_exp_neg_div_zero (β := -affineBoundaryExp a σ) hκ).const_mul
        (affineUpConst a c σ lam)⁻¹
      rw [mul_zero] at h0
      have hinv : Tendsto (fun u : ℝ ↦ (affineUpConst a c σ lam * u ^ affineBoundaryExp a σ *
          Real.exp (κ / u))⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨h0.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_),
          eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦
            inv_pos.mpr (mul_pos (mul_pos hC_pos (rpow_pos_of_pos hu _)) (exp_pos _))⟩
        simp only [mul_inv, Real.exp_neg, rpow_neg hu.le, neg_div]
        ring
      exact (tendsto_inv_nhdsGT_zero.comp hinv).congr fun u ↦ inv_inv _
    have hmul := hratio.pos_mul_atTop zero_lt_one hscale
    refine hmul.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
    exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hC_pos.ne' (rpow_pos_of_pos hu _).ne')
      (exp_pos _).ne')

end BoundaryAndInfinityAsymptotics

end ProbabilityTheory
end
end
