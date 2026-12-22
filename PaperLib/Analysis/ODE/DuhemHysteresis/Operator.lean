/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DuhemHysteresis.Basic

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Topology.MetricSpace.BoundedLipschitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Global Well-Posedness and Operator Properties of Scalar Duhem Hysteresis

This module establishes global existence, continuous dependence on initial state, Volterra
causality, the time-shift semigroup property, and rate-independence for the scalar Duhem
hysteresis operator driven by locally absolutely continuous inputs on $[0, \infty)$:

1. **Global existence and canonical operator `duhemOp`**: global Carathéodory solution via
   clamped Lipschitz approximations, Grönwall a priori bounds, and dominated convergence.
2. **Continuous dependence on initial state (`abs_duhemOp_sub_le`, `continuous_duhemOp_initial`)**:
   exponential Lipschitz estimate with respect to the initial state $\gamma_0$ in terms of the
   total variation $\int_0^t |\dot{u}(s)|\,\mathrm{d}s$.
3. **Volterra causality and semigroup property (`duhemOp_rightContinuation`,
   `duhemOp_eqOn_Icc_of_eqOn`, `rightShift_duhemOp`)**: commutation with right continuations
   $\mathcal{R}_\tau$ and right time-shifts $\mathcal{S}_\tau$.
4. **Rate-independence (`locallyACOnNonneg_comp_of_monotoneOn`, `duhemOp_comp_of_monotoneOn`)**:
   invariance under nondecreasing locally absolutely continuous reparameterizations fixing $0$.

## Main declarations

* `DuhemHysteresis.exists_isDuhemSolution`: global existence of Duhem solutions.
* `DuhemHysteresis.duhemOp`: canonical scalar Duhem hysteresis operator.
* `DuhemHysteresis.abs_duhemOp_sub_le`, `DuhemHysteresis.continuous_duhemOp_initial`:
  continuous dependence on initial state.
* `DuhemHysteresis.duhemOp_rightContinuation`, `DuhemHysteresis.duhemOp_eqOn_Icc_of_eqOn`,
  `DuhemHysteresis.rightShift_duhemOp`: causality and semigroup identities.
* `DuhemHysteresis.duhemOp_comp_of_monotoneOn`: rate-independence under monotone time
  reparameterizations.

## References

* M. A. Vasquez-Beltran, B. Jayawardhana, R. Peletier, *Modeling and analysis of Duhem
  hysteresis operators with butterfly loops*, arXiv:2107.10101 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace DuhemHysteresis

section DuhemExistenceAndOperator

private lemma aestronglyMeasurable_ite {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {t | p t}) {f g : ℝ → ℝ} {μ : Measure ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun t ↦ if p t then f t else g t) μ := by
  have heq : (fun t ↦ if p t then f t else g t) =
      {t | p t}.indicator f + {t | ¬ p t}.indicator g := by
    ext t; simp only [Pi.add_apply]; by_cases h : p t <;> simp [h]
  rw [heq]; exact (hf.indicator hp).add (hg.indicator hp.compl)

private lemma abs_clamp_sub_le (B x y : ℝ) :
    |max (-B) (min B x) - max (-B) (min B y)| ≤ |x - y| := by
  have hmin : |min B x - min B y| ≤ |x - y| := by
    rcases le_total B x with hBx | hxB <;> rcases le_total B y with hBy | hyB
    · simp [min_eq_left hBx, min_eq_left hBy]
    · rw [min_eq_left hBx, min_eq_right hyB, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
    · rw [min_eq_right hxB, min_eq_left hBy, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
    · simp [min_eq_right hxB, min_eq_right hyB]
  set a := min B x; set b := min B y
  have hmax : |max (-B) a - max (-B) b| ≤ |a - b| := by
    rcases le_total (-B) a with hBa | haB <;> rcases le_total (-B) b with hBb | hbB
    · simp [max_eq_right hBa, max_eq_right hBb]
    · rw [max_eq_right hBa, max_eq_left hbB, abs_le]
      constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    · rw [max_eq_left haB, max_eq_right hBb, abs_le]
      constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    · simp [max_eq_left haB, max_eq_left hbB]
  exact hmax.trans hmin

private lemma exists_lipschitz_approx_on_box {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (A : ℝ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (M ℓ : ℝ) (G : ℝ → ℝ → ℝ), 0 ≤ M ∧ 0 ≤ ℓ ∧ Continuous (Function.uncurry G) ∧
      (∀ v γ, |G v γ| ≤ M) ∧ (∀ v γ₁ γ₂, |G v γ₁ - G v γ₂| ≤ ℓ * |γ₁ - γ₂|) ∧
      (∀ v γ, G v (max (-B) (min B γ)) = G v γ) ∧
      (∀ v γ, |v| ≤ A → |γ| ≤ B → |f v γ - G v γ| ≤ ε) := by
  let K : Set (ℝ × ℝ) := Icc (-A) A ×ˢ Icc (-B) B
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hfbdd : ∀ p : K, |f p.val.1 p.val.2| ≤ M :=
      fun p ↦ (hM₀ p.val p.property).trans (le_max_left M₀ 0)
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  set ℓ : ℝ := max 1 (2 * M / δ)
  have hℓ : 0 < ℓ := zero_lt_one.trans_le (le_max_left 1 _)
  have hflip : ∀ p q : K, |f p.val.1 p.val.2 - f q.val.1 q.val.2| ≤ ℓ * dist p.val q.val + ε := by
    intro p q
    by_cases hpq : dist p.val q.val < δ
    · have hlt : |f p.val.1 p.val.2 - f q.val.1 q.val.2| < ε := by
        have h := hunif p.val p.property q.val q.property hpq
        rw [Real.dist_eq] at h
        exact h
      linarith [mul_nonneg hℓ.le (dist_nonneg (x := p.val) (y := q.val))]
    · have hle : δ ≤ dist p.val q.val := not_lt.mp hpq
      have habs : |f p.val.1 p.val.2 - f q.val.1 q.val.2| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hfbdd p, hfbdd q])
      have hmul : 2 * M ≤ ℓ * dist p.val q.val :=
        calc 2 * M = (2 * M / δ) * δ := (div_mul_cancel₀ (2 * M) hδ.ne').symm
          _ ≤ ℓ * δ := mul_le_mul_of_nonneg_right (le_max_right 1 _) hδ.le
          _ ≤ ℓ * dist p.val q.val := mul_le_mul_of_nonneg_left hle hℓ.le
      linarith
  obtain ⟨F, hF, happrox⟩ := Metric.exists_lipschitzBoundedBySet_approx_of_abs_le
    (Subtype.val : K → ℝ × ℝ) hℓ.le hM hε.le hfbdd hflip
  rw [Metric.mem_lipschitzBoundedBySet_iff] at hF
  let G : ℝ → ℝ → ℝ := fun v γ ↦ F (v, max (-B) (min B γ))
  refine ⟨M, ℓ, G, hM, hℓ.le, ?_, fun v γ ↦ hF.1 _, fun v γ₁ γ₂ ↦ ?_,
    fun v γ ↦ ?_, fun v γ hv hγ ↦ ?_⟩
  · exact (LipschitzWith.of_dist_le_mul (K := ⟨ℓ, hℓ.le⟩) fun x y ↦ hF.2 x y).continuous.comp
      (continuous_fst.prodMk (continuous_const.max (continuous_const.min continuous_snd)))
  · have hd : dist (v, max (-B) (min B γ₁)) (v, max (-B) (min B γ₂)) ≤ |γ₁ - γ₂| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact abs_clamp_sub_le B γ₁ γ₂
    exact (hF.2 _ _).trans (mul_le_mul_of_nonneg_left hd hℓ.le)
  · dsimp only [G]
    rw [min_eq_right (max_le (by linarith) (min_le_left _ _)), max_eq_right (le_max_left _ _)]
  · have hclamp : max (-B) (min B γ) = γ := by
      rw [min_eq_right (abs_le.mp hγ).2, max_eq_right (abs_le.mp hγ).1]
    simpa only [G, hclamp] using happrox ⟨(v, γ), ⟨abs_le.mp hv, abs_le.mp hγ⟩⟩

private lemma clamped_mul_le {f : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hf : ∀ v γ₁ γ₂, (f v γ₁ - f v γ₂) * (γ₁ - γ₂) ≤ α v * (γ₁ - γ₂) ^ 2)
    {B F₀ Λ : ℝ} (hB : 0 < B) (hΛ : 0 ≤ Λ) (v : ℝ) (hα : α v ≤ Λ) (hf₀ : |f v 0| ≤ F₀)
    (γ : ℝ) :
    γ * f v (max (-B) (min B γ)) ≤ Λ * γ ^ 2 + F₀ * |γ| := by
  have hF₀ : 0 ≤ F₀ := (abs_nonneg _).trans hf₀
  by_cases hle : |γ| ≤ B
  · have hclamp : max (-B) (min B γ) = γ := by
      rw [min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
    rw [hclamp]
    have h1 := hf v γ 0; simp only [sub_zero] at h1
    have h2 : γ * f v 0 ≤ F₀ * |γ| := by
      calc γ * f v 0 ≤ |γ * f v 0| := le_abs_self _
        _ = |γ| * |f v 0| := abs_mul _ _
        _ ≤ |γ| * F₀ := mul_le_mul_of_nonneg_left hf₀ (abs_nonneg _)
        _ = F₀ * |γ| := mul_comm _ _
    nlinarith [sq_nonneg γ]
  · have hne : γ ≠ 0 := fun h ↦ hle (by rw [h, abs_zero]; exact hB.le)
    have hgtB : B < |γ| := lt_of_not_ge hle
    have hbase : ∀ x : ℝ, |x| = B → x * f v x ≤ Λ * B ^ 2 + F₀ * B := by
      intro x hx
      have h1 := hf v x 0; simp only [sub_zero] at h1
      have hx2 : x ^ 2 = B ^ 2 := by rw [← sq_abs x, hx]
      have hB0 : x * f v 0 ≤ F₀ * B :=
        (le_abs_self _).trans (by rw [abs_mul, hx]; exact
          (mul_le_mul_of_nonneg_left hf₀ hB.le).trans_eq (mul_comm _ _))
      nlinarith
    have hscale : 0 < |γ| / B := div_pos (abs_pos.mpr hne) hB
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hlt : γ < -B := by rw [abs_of_neg hneg] at hgtB; linarith
      rw [min_eq_right (by linarith : γ ≤ B), max_eq_left hlt.le]
      have hmul := mul_le_mul_of_nonneg_left
        (hbase (-B) (by rw [abs_neg, abs_of_pos hB])) hscale.le
      rw [abs_of_neg hneg] at hmul ⊢
      rw [show ((-γ) / B) * ((-B) * f v (-B)) = γ * f v (-B) by field_simp [hB.ne'],
        show ((-γ) / B) * (Λ * B ^ 2 + F₀ * B) = Λ * ((-γ) * B) + F₀ * (-γ) by
          field_simp [hB.ne']; ring] at hmul
      nlinarith [show (-γ) * B ≤ γ ^ 2 by nlinarith]
    · have hgt : B < γ := by rw [abs_of_pos hpos] at hgtB; linarith
      rw [min_eq_left hgt.le, max_eq_right (by linarith : -B ≤ B)]
      have hmul := mul_le_mul_of_nonneg_left (hbase B (abs_of_pos hB)) hscale.le
      rw [abs_of_pos hpos] at hmul ⊢
      rw [show (γ / B) * (B * f v B) = γ * f v B by field_simp [hB.ne'],
        show (γ / B) * (Λ * B ^ 2 + F₀ * B) = Λ * (γ * B) + F₀ * γ by
          field_simp [hB.ne']] at hmul
      nlinarith [show γ * B ≤ γ ^ 2 by nlinarith]

private lemma duhem_approx_caratheodory {G₁ G₂ : ℝ → ℝ → ℝ} {M₁ M₂ ℓ₁ ℓ₂ : ℝ}
    (hℓ₁ : 0 ≤ ℓ₁)
    (hG₁c : Continuous (Function.uncurry G₁)) (hG₂c : Continuous (Function.uncurry G₂))
    (hG₁b : ∀ v γ, |G₁ v γ| ≤ M₁) (hG₂b : ∀ v γ, |G₂ v γ| ≤ M₂)
    (hG₁l : ∀ v γ₁ γ₂, |G₁ v γ₁ - G₁ v γ₂| ≤ ℓ₁ * |γ₁ - γ₂|)
    (hG₂l : ∀ v γ₁ γ₂, |G₂ v γ₁ - G₂ v γ₂| ≤ ℓ₂ * |γ₁ - γ₂|)
    {u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_int : IntegrableOn (fun s ↦ |deriv u s|) (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t γ ↦ (if 0 ≤ deriv u t then G₁ (u t) γ else G₂ (u t) γ) * deriv u t)
      0 T (fun t ↦ max ℓ₁ ℓ₂ * |deriv u t|) := by
  set L : ℝ := max ℓ₁ ℓ₂
  have hL : 0 ≤ L := le_max_of_le_left hℓ₁
  have hu_m : AEMeasurable u (volume.restrict (Icc 0 T)) := hu_cont.aemeasurable measurableSet_Icc
  have hset : MeasurableSet {t : ℝ | 0 ≤ deriv u t} :=
    measurableSet_le measurable_const (measurable_deriv u)
  have hmeas_g : ∀ γ : ℝ, AEStronglyMeasurable
      (fun t ↦ (if 0 ≤ deriv u t then G₁ (u t) γ else G₂ (u t) γ) * deriv u t)
      (volume.restrict (Icc 0 T)) := fun γ ↦
    (aestronglyMeasurable_ite hset
      ((hG₁c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.comp_aemeasurable
        hu_m)
      ((hG₂c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.comp_aemeasurable
        hu_m)).mul (measurable_deriv u).aestronglyMeasurable
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hT, hu_int.const_mul L, Eventually.of_forall fun _ ↦ mul_nonneg hL (abs_nonneg _),
    hmeas_g, ?_, Eventually.of_forall fun t x y ↦ ?_⟩
  · refine (hu_int.const_mul (max M₁ M₂)).mono' (hmeas_g 0) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    split_ifs
    · exact (hG₁b _ _).trans (le_max_left _ _)
    · exact (hG₂b _ _).trans (le_max_right _ _)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_mul, abs_mul]
    have hdiff : |if 0 ≤ deriv u t then G₁ (u t) x - G₁ (u t) y else G₂ (u t) x - G₂ (u t) y| ≤
        L * |x - y| := by
      split_ifs
      · exact (hG₁l _ _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      · exact (hG₂l _ _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    calc |(if 0 ≤ deriv u t then G₁ (u t) x else G₂ (u t) x) -
            (if 0 ≤ deriv u t then G₁ (u t) y else G₂ (u t) y)| * |deriv u t|
      _ = |if 0 ≤ deriv u t then G₁ (u t) x - G₁ (u t) y
            else G₂ (u t) x - G₂ (u t) y| * |deriv u t| := by split_ifs <;> rfl
      _ ≤ (L * |x - y|) * |deriv u t| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
      _ = L * |deriv u t| * |x - y| := by ring

private lemma duhem_clamped_approx_mul_le {f G : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hf : ∀ v γ₁ γ₂, (f v γ₁ - f v γ₂) * (γ₁ - γ₂) ≤ α v * (γ₁ - γ₂) ^ 2)
    {B F₀ Λ : ℝ} (hB : 0 < B) (hΛ : 0 ≤ Λ) (v : ℝ) (hα : α v ≤ Λ) (hf₀ : |f v 0| ≤ F₀)
    (hG_clamp : ∀ γ, G v (max (-B) (min B γ)) = G v γ)
    (hG_app : ∀ γ, |γ| ≤ B → |f v γ - G v γ| ≤ 1) (γ : ℝ) :
    γ * G v γ ≤ Λ * γ ^ 2 + (F₀ + 1) * |γ| := by
  set η := max (-B) (min B γ)
  have hηB : |η| ≤ B := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl := clamped_mul_le hf hB hΛ v hα hf₀ γ
  have happ : |f v η - G v γ| ≤ 1 := by rw [← hG_clamp γ]; exact hG_app η hηB
  have herr : γ * (G v γ - f v η) ≤ 1 * |γ| :=
    (le_abs_self _).trans (by rw [abs_mul, abs_sub_comm]; exact
      (mul_le_mul_of_nonneg_left happ (abs_nonneg _)).trans_eq (mul_comm _ _))
  linarith

private lemma duhem_approx_bound {f₁ f₂ G₁ G₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂)
    {u : ℝ → ℝ} {T A F₀ Λ B L : ℝ} (hT : 0 ≤ T) (hF₀ : 0 ≤ F₀) (hΛ : 0 ≤ Λ) (hB : 0 < B)
    (huA : ∀ t ∈ Icc 0 T, |u t| ≤ A)
    (hf₀ : ∀ v ∈ Icc (-A) A, |f₁ v 0| ≤ F₀ ∧ |f₂ v 0| ≤ F₀)
    (hΛ_bd : ∀ v ∈ Icc (-A) A, μ₁ v ≤ Λ ∧ μ₂ v ≤ Λ)
    (hu_int : IntegrableOn (fun s ↦ |deriv u s|) (Icc 0 T))
    (hG₁c : ∀ v γ, G₁ v (max (-B) (min B γ)) = G₁ v γ)
    (hG₂c : ∀ v γ, G₂ v (max (-B) (min B γ)) = G₂ v γ)
    (hG₁a : ∀ v γ, |v| ≤ A → |γ| ≤ B → |f₁ v γ - G₁ v γ| ≤ 1)
    (hG₂a : ∀ v γ, |v| ≤ A → |γ| ≤ B → |f₂ v γ - G₂ v γ| ≤ 1)
    (hcar : ODE.IsCaratheodoryLipschitzOn
      (fun t γ ↦ (if 0 ≤ deriv u t then G₁ (u t) γ else G₂ (u t) γ) * deriv u t)
      0 T (fun t ↦ L * |deriv u t|))
    (y₀ : ℝ) (hB_sq : (y₀ ^ 2 + (F₀ + 1) ^ 2 * ∫ s in 0..T, |deriv u s|) *
      Real.exp ((2 * Λ + 1) * ∫ s in 0..T, |deriv u s|) < B ^ 2) :
    ∀ t ∈ Icc 0 T, |hcar.forwardSol y₀ t| ≤ B := by
  set y := hcar.forwardSol y₀
  set I_u := ∫ s in 0..T, |deriv u s|
  have hineq : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      2 * y s * ((if 0 ≤ deriv u s then G₁ (u s) (y s) else G₂ (u s) (y s)) * deriv u s) ≤
        ((2 * Λ + 1) * |deriv u s|) * y s ^ 2 + ((F₀ + 1) ^ 2 * |deriv u s|) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with s hs
    have hus : u s ∈ Icc (-A) A := abs_le.mp (huA s hs)
    have h1 : ∀ γ : ℝ, γ * G₁ (u s) γ ≤ Λ * γ ^ 2 + (F₀ + 1) * |γ| :=
      duhem_clamped_approx_mul_le hLip.1 hB hΛ (u s) (hΛ_bd _ hus).1 (hf₀ _ hus).1
        (hG₁c (u s)) (fun γ hγ ↦ hG₁a (u s) γ (huA s hs) hγ)
    have h2 : ∀ γ : ℝ, (-γ) * G₂ (u s) γ ≤ Λ * γ ^ 2 + (F₀ + 1) * |γ| := by
      intro γ
      have hf2neg : ∀ v x₁ x₂, ((-f₂ v x₁) - (-f₂ v x₂)) * (x₁ - x₂) ≤ μ₂ v * (x₁ - x₂) ^ 2 :=
        fun v x₁ x₂ ↦ by linarith [hLip.2 v x₁ x₂]
      have hf20 : |-f₂ (u s) 0| ≤ F₀ := by rw [abs_neg]; exact (hf₀ _ hus).2
      have hG2c' : ∀ x, -G₂ (u s) (max (-B) (min B x)) = -G₂ (u s) x :=
        fun x ↦ congrArg Neg.neg (hG₂c (u s) x)
      have happ2 : ∀ η : ℝ, |η| ≤ B → |-f₂ (u s) η - (-G₂ (u s) η)| ≤ 1 := fun η hη ↦ by
        rw [show -f₂ (u s) η - (-G₂ (u s) η) = -(f₂ (u s) η - G₂ (u s) η) by ring, abs_neg]
        exact hG₂a (u s) η (huA s hs) hη
      have h := duhem_clamped_approx_mul_le (f := fun v x ↦ -f₂ v x) (G := fun v x ↦ -G₂ v x)
        hf2neg hB hΛ (u s) (hΛ_bd _ hus).2 hf20 hG2c' happ2 γ
      linarith
    set γ := y s
    have hsq_abs : 2 * (F₀ + 1) * |γ| ≤ (F₀ + 1) ^ 2 + γ ^ 2 := by
      nlinarith [sq_nonneg ((F₀ + 1) - |γ|), sq_abs γ]
    by_cases hdu : 0 ≤ deriv u s
    · rw [ite_eq_left hdu, abs_of_nonneg hdu]
      have hmul := mul_le_mul_of_nonneg_left (h1 γ) hdu
      have halg : 2 * γ * (G₁ (u s) γ * deriv u s) = deriv u s * (2 * (γ * G₁ (u s) γ)) := by ring
      rw [halg]; nlinarith [mul_le_mul_of_nonneg_left hsq_abs hdu]
    · have hdu' : deriv u s < 0 := not_le.mp hdu
      rw [ite_eq_right hdu, abs_of_neg hdu']
      have hmul := mul_le_mul_of_nonneg_left (h2 γ) (neg_nonneg.mpr hdu'.le)
      have halg : 2 * γ * (G₂ (u s) γ * deriv u s) =
          (-deriv u s) * (2 * ((-γ) * G₂ (u s) γ)) := by ring
      rw [halg]; nlinarith [mul_le_mul_of_nonneg_left hsq_abs (neg_nonneg.mpr hdu'.le)]
  have hres := sq_le_of_ae_deriv_le hT (hcar.absolutelyContinuousOnInterval_forwardSol y₀)
    (hcar.ae_hasDerivAt_forwardSol y₀) (hu_int.const_mul (2 * Λ + 1))
    (hu_int.const_mul ((F₀ + 1) ^ 2))
    (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
    (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _)) hineq
  have hI_u : 0 ≤ I_u := intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
  intro t ht
  have h := hres t ht
  rw [hcar.forwardSol_initial y₀, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have hexp : Real.exp ((2 * Λ + 1) * ∫ s in 0..t, |deriv u s|) ≤ Real.exp ((2 * Λ + 1) * I_u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_int)) (by positivity))
  have hle_R : (y t) ^ 2 ≤ (y₀ ^ 2 + (F₀ + 1) ^ 2 * I_u) * Real.exp ((2 * Λ + 1) * I_u) :=
    h.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hle_R.trans hB_sq.le) hB.le)

private lemma exists_isDuhemSolution_on_Icc {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) (y₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ y : ℝ → ℝ, y 0 = y₀ ∧ AbsolutelyContinuousOnInterval y 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt y (duhemField f₁ f₂ u t (y t)) t := by
  have hu_ac : AbsolutelyContinuousOnInterval u 0 T := hu 0 T le_rfl hT
  have hu_cont : ContinuousOn u (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hu_ac.continuousOn
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  set A : ℝ := max A₀ 0
  have huA : ∀ t ∈ Icc 0 T, |u t| ≤ A := fun t ht ↦ (hA₀ t ht).trans (le_max_left A₀ 0)
  have hbox : IsCompact (Icc (-A) A) := isCompact_Icc
  obtain ⟨F₁₀, hF₁₀⟩ := hbox.exists_bound_of_continuousOn
    (hf₁.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨F₂₀, hF₂₀⟩ := hbox.exists_bound_of_continuousOn
    (hf₂.comp (continuous_id.prodMk continuous_const)).continuousOn
  set F₀ : ℝ := max (max F₁₀ F₂₀) 0
  have hf₀_bd : ∀ v ∈ Icc (-A) A, |f₁ v 0| ≤ F₀ ∧ |f₂ v 0| ≤ F₀ := fun v hv ↦
    ⟨(hF₁₀ v hv).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hF₂₀ v hv).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  obtain ⟨Λ₁, hΛ₁⟩ := hbox.exists_bound_of_continuousOn hμ₁.continuousOn
  obtain ⟨Λ₂, hΛ₂⟩ := hbox.exists_bound_of_continuousOn hμ₂.continuousOn
  set Λ : ℝ := max (max Λ₁ Λ₂) 0
  have hΛ : 0 ≤ Λ := le_max_right _ _
  have hΛ_bd : ∀ v ∈ Icc (-A) A, μ₁ v ≤ Λ ∧ μ₂ v ≤ Λ := fun v hv ↦
    ⟨(le_abs_self _).trans ((hΛ₁ v hv).trans ((le_max_left _ _).trans (le_max_left _ _))),
     (le_abs_self _).trans ((hΛ₂ v hv).trans ((le_max_right _ _).trans (le_max_left _ _)))⟩
  have hu_int : IntegrableOn (fun s ↦ |deriv u s|) (Icc 0 T) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hu_ac.intervalIntegrable_deriv).norm
  set I_u : ℝ := ∫ s in 0..T, |deriv u s|
  have hI_u : 0 ≤ I_u := intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
  set R_sq : ℝ := (y₀ ^ 2 + (F₀ + 1) ^ 2 * I_u) * Real.exp ((2 * Λ + 1) * I_u)
  have hR_sq : 0 ≤ R_sq := by positivity
  set B : ℝ := Real.sqrt R_sq + 1
  have hB : 0 < B := by positivity
  have hB_sq : R_sq < B ^ 2 := by
    have hle : Real.sqrt R_sq < B := by linarith
    have hsq : Real.sqrt R_sq ^ 2 = R_sq := Real.sq_sqrt hR_sq
    nlinarith [Real.sqrt_nonneg R_sq]
  let K : Set (ℝ × ℝ) := Icc (-A) A ×ˢ Icc (-B) B
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_f, hM_f⟩ := hK.exists_bound_of_continuousOn hf₁.continuousOn
  obtain ⟨M_f2, hM_f2⟩ := hK.exists_bound_of_continuousOn hf₂.continuousOn
  set M_all : ℝ := max (max M_f M_f2) 0
  have hε_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have happrox1 (n : ℕ) :=
    Classical.choose_spec (exists_lipschitz_approx_on_box hf₁ A hB.le (hε_pos n))
  have happrox2 (n : ℕ) :=
    Classical.choose_spec (exists_lipschitz_approx_on_box hf₂ A hB.le (hε_pos n))
  let ℓ₁ := fun n : ℕ ↦ Classical.choose (happrox1 n)
  let ℓ₂ := fun n : ℕ ↦ Classical.choose (happrox2 n)
  let G₁ := fun n : ℕ ↦ Classical.choose (Classical.choose_spec (happrox1 n))
  let G₂ := fun n : ℕ ↦ Classical.choose (Classical.choose_spec (happrox2 n))
  have hG₁_spec (n : ℕ) := Classical.choose_spec (Classical.choose_spec (happrox1 n))
  have hG₂_spec (n : ℕ) := Classical.choose_spec (Classical.choose_spec (happrox2 n))
  let g : ℕ → ℝ → ℝ → ℝ := fun n t γ ↦
    (if 0 ≤ deriv u t then G₁ n (u t) γ else G₂ n (u t) γ) * deriv u t
  have hg_car (n : ℕ) :
      ODE.IsCaratheodoryLipschitzOn (g n) 0 T (fun t ↦ max (ℓ₁ n) (ℓ₂ n) * |deriv u t|) :=
    duhem_approx_caratheodory (hG₁_spec n).2.1
      (hG₁_spec n).2.2.1 (hG₂_spec n).2.2.1 (hG₁_spec n).2.2.2.1 (hG₂_spec n).2.2.2.1
      (hG₁_spec n).2.2.2.2.1 (hG₂_spec n).2.2.2.2.1 hT hu_cont hu_int
  let y : ℕ → ℝ → ℝ := fun n ↦ (hg_car n).forwardSol y₀
  have hy_bd : ∀ n : ℕ, ∀ t ∈ Icc 0 T, |y n t| ≤ B := fun n ↦
    duhem_approx_bound hLip hT (le_max_right _ _) hΛ hB huA hf₀_bd hΛ_bd hu_int
      (hG₁_spec n).2.2.2.2.2.1 (hG₂_spec n).2.2.2.2.2.1
      (fun v γ hv hγ ↦ ((hG₁_spec n).2.2.2.2.2.2 v γ hv hγ).trans
        (div_le_one_of_le₀ (by linarith) (by positivity)))
      (fun v γ hv hγ ↦ ((hG₂_spec n).2.2.2.2.2.2 v γ hv hγ).trans
        (div_le_one_of_le₀ (by linarith) (by positivity)))
      (hg_car n) y₀ hB_sq
  set C_c : ℝ := 4 * B * I_u * Real.exp (2 * Λ * I_u)
  have hC_c : 0 ≤ C_c := by positivity
  have hy_cauchy : ∀ n m : ℕ, ∀ t ∈ Icc 0 T,
      (y n t - y m t) ^ 2 ≤ C_c * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) := by
    intro n m
    have hd : ∀ k : ℕ, ∀ᵐ s ∂volume.restrict (Icc 0 T),
        HasDerivAt (y k) (duhemField f₁ f₂ u s (y k s) +
          (g k s (y k s) - duhemField f₁ f₂ u s (y k s))) s := fun k ↦ by
      filter_upwards [(hg_car k).ae_hasDerivAt_forwardSol y₀] with s hs
      simpa only [add_sub_cancel] using hs
    have hr : ∀ k : ℕ, ∀ s ∈ Icc 0 T,
        |g k s (y k s) - duhemField f₁ f₂ u s (y k s)| ≤ (1 / ((k : ℝ) + 1)) * |deriv u s| := by
      intro k s hs; dsimp only [g]; rw [duhemField_apply, ← sub_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      split_ifs
      · rw [abs_sub_comm]; exact (hG₁_spec k).2.2.2.2.2.2 (u s) (y k s) (huA s hs) (hy_bd k s hs)
      · rw [abs_sub_comm]; exact (hG₂_spec k).2.2.2.2.2.2 (u s) (y k s) (huA s hs) (hy_bd k s hs)
    have hE : ∀ s ∈ Icc 0 T,
        (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) * |y n s - y m s| ≤
          (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) * (2 * B) := fun s hs ↦
      mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [hy_bd n s hs, hy_bd m s hs])) (by positivity)
    have hsq := sq_sub_le_of_duhem_perturbation hLip hT hu_ac hΛ
      (fun s hs ↦ hΛ_bd (u s) (abs_le.mp (huA s hs)))
      (δ₁ := 1 / ((n : ℝ) + 1)) (δ₂ := 1 / ((m : ℝ) + 1))
      (E_err := (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) * (2 * B))
      (by positivity) (by positivity)
      ((hg_car n).absolutelyContinuousOnInterval_forwardSol y₀)
      ((hg_car m).absolutelyContinuousOnInterval_forwardSol y₀)
      (hd n) (hd m) (hr n) (hr m) hE
    intro t ht
    have h := hsq t ht
    rw [(hg_car n).forwardSol_initial y₀, (hg_car m).forwardSol_initial y₀] at h
    change (y n t - y m t) ^ 2 ≤
      ((y₀ - y₀) ^ 2 + 2 * ((1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) * (2 * B)) * I_u) *
        Real.exp (2 * Λ * ∫ s in 0..t, |deriv u s|) at h
    have hexp : Real.exp (2 * Λ * ∫ s in 0..t, |deriv u s|) ≤ Real.exp (2 * Λ * I_u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_int)) (by positivity))
    rw [sub_self, zero_pow (by norm_num), zero_add] at h
    calc (y n t - y m t) ^ 2
      _ ≤ (2 * ((1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) * (2 * B)) * I_u) *
            Real.exp (2 * Λ * ∫ s in 0..t, |deriv u s|) := h
      _ ≤ (2 * ((1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) * (2 * B)) * I_u) *
            Real.exp (2 * Λ * I_u) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C_c * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) := by simp only [C_c]; ring
  let y_lim : ℝ → ℝ := fun t ↦ if t ∈ Icc 0 T then limUnder atTop (fun n ↦ y n t) else 0
  have hy_tend : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ y n t) atTop (𝓝 (y_lim t)) := by
    intro t ht; dsimp only [y_lim]; rw [ite_eq_left ht]
    refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt
      (div_pos (mul_pos hε hε) (by positivity : 0 < 2 * C_c + 1))
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hn1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hm1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hN' : (1 : ℝ) / ((N : ℝ) + 1) < ε ^ 2 / (2 * C_c + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one, sq] using hN
    have h1 : 2 * C_c * (1 / ((N : ℝ) + 1)) ≤ (2 * C_c + 1) * (1 / ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (2 * C_c + 1) * (1 / ((N : ℝ) + 1)) < (2 * C_c + 1) * (ε ^ 2 / (2 * C_c + 1)) :=
      mul_lt_mul_of_pos_left hN' (by positivity)
    have hsq : (y n t - y m t) ^ 2 < ε ^ 2 := by
      calc (y n t - y m t) ^ 2
        _ ≤ C_c * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) := hy_cauchy n m t ht
        _ ≤ C_c * (2 * (1 / ((N : ℝ) + 1))) := mul_le_mul_of_nonneg_left (by linarith) hC_c
        _ < (2 * C_c + 1) * (ε ^ 2 / (2 * C_c + 1)) := by linarith
        _ = ε ^ 2 := mul_div_cancel₀ _ (by positivity)
    rw [Real.dist_eq]; exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hε.le)
  have hy_lim_bd : ∀ t ∈ Icc 0 T, |y_lim t| ≤ B := fun t ht ↦
    le_of_tendsto ((hy_tend t ht).abs) (Eventually.of_forall fun n ↦ hy_bd n t ht)
  have hy_lim_0 : y_lim 0 = y₀ := by
    have hy0 : (fun n : ℕ ↦ y n 0) = fun _ ↦ y₀ := by ext n; exact (hg_car n).forwardSol_initial y₀
    refine tendsto_nhds_unique (hy_tend 0 (left_mem_Icc.mpr hT)) ?_
    rw [hy0]; exact tendsto_const_nhds
  have htend_pt : ∀ s ∈ Icc 0 T,
      Tendsto (fun n ↦ g n s (y n s)) atTop (𝓝 (duhemField f₁ f₂ u s (y_lim s))) := by
    intro s hsT
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hbranch : ∀ (f : ℝ → ℝ → ℝ) (G : ℕ → ℝ → ℝ → ℝ), Continuous (Function.uncurry f) →
        (∀ n : ℕ, |f (u s) (y n s) - G n (u s) (y n s)| ≤ 1 / ((n : ℝ) + 1)) →
        Tendsto (fun n ↦ G n (u s) (y n s)) atTop (𝓝 (f (u s) (y_lim s))) := by
      intro f G hf_c hG_app
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hf_t : Tendsto (fun n ↦ |f (u s) (y n s) - f (u s) (y_lim s)|) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp
          (((hf_c.comp (continuous_const.prodMk continuous_id)).tendsto (y_lim s)).comp
            (hy_tend s hsT))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [add_zero] using h0.add hf_t)
      rw [Real.norm_eq_abs]
      calc |G n (u s) (y n s) - f (u s) (y_lim s)|
        _ ≤ |G n (u s) (y n s) - f (u s) (y n s)| + |f (u s) (y n s) - f (u s) (y_lim s)| :=
            abs_sub_le _ _ _
        _ ≤ 1 / ((n : ℝ) + 1) + |f (u s) (y n s) - f (u s) (y_lim s)| := by
            rw [abs_sub_comm (G n _ _)]; gcongr; exact hG_app n
    dsimp only [g]; rw [duhemField_apply]
    by_cases hdu : 0 ≤ deriv u s
    · simp only [ite_eq_left hdu]
      exact (hbranch f₁ G₁ hf₁ fun n ↦
        (hG₁_spec n).2.2.2.2.2.2 (u s) (y n s) (huA s hsT) (hy_bd n s hsT)).mul_const _
    · simp only [ite_eq_right hdu]
      exact (hbranch f₂ G₂ hf₂ fun n ↦
        (hG₂_spec n).2.2.2.2.2.2 (u s) (y n s) (huA s hsT) (hy_bd n s hsT)).mul_const _
  have hint_eq : ∀ t ∈ Icc 0 T, y_lim t = y₀ + ∫ s in 0..t, duhemField f₁ f₂ u s (y_lim s) := by
    intro t ht
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hmeas : ∀ n : ℕ,
        AEStronglyMeasurable (fun s ↦ g n s (y n s)) (volume.restrict (Ioc 0 t)) := fun n ↦
      (((hg_car n).integrableOn_comp ((hg_car n).continuousOn_forwardSol y₀)).mono_set
        hsub).aestronglyMeasurable
    have hbound_ae : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        ‖g n s (y n s)‖ ≤ (M_all + 1) * |deriv u s| := fun n ↦ by
      rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with s hs
      have hsT : s ∈ Icc 0 T := hsub hs
      have hmemK : (u s, y n s) ∈ K := ⟨abs_le.mp (huA s hsT), abs_le.mp (hy_bd n s hsT)⟩
      have hε1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      change |if 0 ≤ deriv u s then G₁ n (u s) (y n s) else G₂ n (u s) (y n s)| ≤ M_all + 1
      split_ifs
      · have hf1 : |f₁ (u s) (y n s)| ≤ M_all :=
          (hM_f _ hmemK).trans ((le_max_left _ _).trans (le_max_left _ _))
        have hg1 := ((hG₁_spec n).2.2.2.2.2.2 (u s) (y n s) (huA s hsT) (hy_bd n s hsT)).trans hε1
        linarith [abs_sub_abs_le_abs_sub (G₁ n (u s) (y n s)) (f₁ (u s) (y n s)),
          abs_sub_comm (G₁ n (u s) (y n s)) (f₁ (u s) (y n s))]
      · have hf2 : |f₂ (u s) (y n s)| ≤ M_all :=
          (hM_f2 _ hmemK).trans ((le_max_right _ _).trans (le_max_left _ _))
        have hg2 := ((hG₂_spec n).2.2.2.2.2.2 (u s) (y n s) (huA s hsT) (hy_bd n s hsT)).trans hε1
        linarith [abs_sub_abs_le_abs_sub (G₂ n (u s) (y n s)) (f₂ (u s) (y n s)),
          abs_sub_comm (G₂ n (u s) (y n s)) (f₂ (u s) (y n s))]
    have htend_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        Tendsto (fun n ↦ g n s (y n s)) atTop (𝓝 (duhemField f₁ f₂ u s (y_lim s))) := by
      rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with s hs; exact htend_pt s (hsub hs)
    have hint_t := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun s ↦ (M_all + 1) * |deriv u s|) hmeas ((hu_int.mono_set hsub).const_mul (M_all + 1))
      hbound_ae htend_ae
    simp_rw [← intervalIntegral.integral_of_le ht.1] at hint_t
    have hy_eq_n : ∀ n : ℕ, y n t = y₀ + ∫ s in 0..t, g n s (y n s) := fun n ↦
      (hg_car n).forwardSol_eq_add_intervalIntegral y₀ t ht
    have hy_rhs : Tendsto (fun n ↦ y₀ + ∫ s in 0..t, g n s (y n s)) atTop
        (𝓝 (y₀ + ∫ s in 0..t, duhemField f₁ f₂ u s (y_lim s))) := tendsto_const_nhds.add hint_t
    simp_rw [← hy_eq_n] at hy_rhs; exact tendsto_nhds_unique (hy_tend t ht) hy_rhs
  have hlim_int : IntegrableOn (fun s ↦ duhemField f₁ f₂ u s (y_lim s)) (Icc 0 T) := by
    have hmeas_T : ∀ n : ℕ,
        AEStronglyMeasurable (fun s ↦ g n s (y n s)) (volume.restrict (Icc 0 T)) := fun n ↦
      ((hg_car n).integrableOn_comp ((hg_car n).continuousOn_forwardSol y₀)).aestronglyMeasurable
    have htend_T : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        Tendsto (fun n ↦ g n s (y n s)) atTop (𝓝 (duhemField f₁ f₂ u s (y_lim s))) := by
      rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with s hsT; exact htend_pt s hsT
    refine (hu_int.const_mul (M_all + 1)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas_T htend_T) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hsT
    have hmemK : (u s, y_lim s) ∈ K := ⟨abs_le.mp (huA s hsT), abs_le.mp (hy_lim_bd s hsT)⟩
    rw [Real.norm_eq_abs, duhemField_apply, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    split_ifs
    · exact ((hM_f _ hmemK).trans ((le_max_left _ _).trans (le_max_left _ _))).trans (by linarith)
    · exact ((hM_f2 _ hmemK).trans ((le_max_right _ _).trans (le_max_left _ _))).trans (by linarith)
  have hac_deriv :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := y_lim) hT hlim_int).mpr (fun t ht ↦ by rw [hy_lim_0]; exact hint_eq t ht)
  exact ⟨y_lim, hy_lim_0, hac_deriv.1, hac_deriv.2⟩

/-- **Global existence of Duhem hysteresis solutions** under continuity and the one-sided
Lipschitz condition. -/
theorem exists_isDuhemSolution {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) (y₀ : ℝ) :
    ∃ y : ℝ → ℝ, IsDuhemSolution f₁ f₂ u y₀ y := by
  have hsol (N : ℕ) := Classical.choose_spec
    (exists_isDuhemSolution_on_Icc hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀ (Nat.cast_nonneg N))
  let sol : ℕ → ℝ → ℝ := fun N ↦ Classical.choose
    (exists_isDuhemSolution_on_Icc hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀ (Nat.cast_nonneg N))
  have hagree : ∀ N M : ℕ, N ≤ M → ∀ t ∈ Icc (0 : ℝ) N, sol N t = sol M t := by
    intro N M hNM t ht
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hNM' : (N : ℝ) ≤ M := Nat.cast_le.mpr hNM
    obtain ⟨Λ, hΛ₀, hΛ⟩ := exists_nonneg_bound_on_Icc hμ₁ hμ₂
      (by simpa only [uIcc_of_le hN] using (hu 0 N le_rfl hN).continuousOn)
    have hsub : uIcc (0 : ℝ) N ⊆ uIcc (0 : ℝ) M := by
      rw [uIcc_of_le hN, uIcc_of_le (Nat.cast_nonneg M)]; exact Icc_subset_Icc_right hNM'
    have hsq := sq_sub_le_of_duhem_perturbation hLip hN (hu 0 N le_rfl hN) hΛ₀ hΛ
      (δ₁ := 0) (δ₂ := 0) (E_err := 0) le_rfl le_rfl
      (hsol N).2.1 ((hsol M).2.1.mono hsub) (r₁ := 0) (r₂ := 0)
      (by simpa only [Pi.zero_apply, add_zero] using (hsol N).2.2)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hNM')
        (by simpa only [Pi.zero_apply, add_zero] using (hsol M).2.2))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) t ht
    rw [(hsol N).1, (hsol M).1] at hsq
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero] at hsq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  let y : ℝ → ℝ := fun t ↦ if t ≤ 0 then y₀ else sol (Nat.ceil t) t
  have hy_eq : ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) N, y t = sol N t := by
    intro N t ht; dsimp only [y]
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [ite_eq_left le_rfl]; exact (hsol N).1.symm
    · rw [ite_eq_right (not_le_of_gt ht0)]
      exact hagree (Nat.ceil t) N (Nat.ceil_le.mpr ht.2) t ⟨ht.1, Nat.le_ceil t⟩
  refine ⟨y, by simp only [y, ite_eq_left le_rfl], fun a b ha hab ↦ ?_, ?_⟩
  · set N : ℕ := Nat.ceil b
    have hsub : uIcc a b ⊆ uIcc (0 : ℝ) N := by
      rw [uIcc_of_le hab, uIcc_of_le (Nat.cast_nonneg N)]
      exact Icc_subset_Icc ha (Nat.le_ceil b)
    exact ((hsol N).2.1.mono hsub).congr fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      exact (hy_eq N t ⟨ha.trans ht.1, ht.2.trans (Nat.le_ceil b)⟩).symm
  · rw [ae_restrict_iff' measurableSet_Ici]
    have hN_ae : ∀ N : ℕ, ∀ᵐ t, t ∈ Icc (0 : ℝ) N →
        HasDerivAt y (duhemField f₁ f₂ u t (y t)) t := by
      intro N
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hsol N).2.2,
        (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ 0),
        (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ (N : ℝ))]
        with t hdt ht0 htN ht
      rw [hy_eq N t ht]
      exact (hdt ht).congr_of_eventuallyEq (eventuallyEq_of_mem
        (Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htN)) fun s hs ↦
          hy_eq N s (Ioo_subset_Icc_self hs))
    filter_upwards [ae_all_iff.mpr hN_ae] with t ht_all ht0
    obtain ⟨N, hN⟩ := exists_nat_ge t; exact ht_all N ⟨ht0, hN⟩

/-- The scalar Duhem hysteresis operator `duhemOp f₁ f₂ u y₀`, returning the unique solution
of the Duhem equation on `[0, ∞)` when well-posedness hypotheses hold (and `y₀` otherwise). -/
@[expose] noncomputable def duhemOp (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) : ℝ → ℝ := by
  classical
  exact if h : ∃ y : ℝ → ℝ, IsDuhemSolution f₁ f₂ u y₀ y then Classical.choose h else fun _ ↦ y₀

/-- Initial value of `duhemOp`. -/
@[simp, grind =]
theorem duhemOp_zero (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) :
    duhemOp f₁ f₂ u y₀ 0 = y₀ := by
  classical
  rw [duhemOp]; split_ifs with h
  · exact (Classical.choose_spec h).initial
  · rfl

/-- `duhemOp f₁ f₂ u y₀` is a solution of the scalar Duhem equation whenever the well-posedness
hypotheses hold. -/
theorem isDuhemSolution_duhemOp {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) (y₀ : ℝ) :
    IsDuhemSolution f₁ f₂ u y₀ (duhemOp f₁ f₂ u y₀) := by
  classical
  have hex := exists_isDuhemSolution hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀
  rw [duhemOp, dite_eq_left hex]; exact Classical.choose_spec hex

/-- `duhemOp f₁ f₂ u y₀` is locally absolutely continuous on `[0, ∞)`. -/
theorem locallyACOnNonneg_duhemOp {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) (y₀ : ℝ) :
    LocallyACOnNonneg (duhemOp f₁ f₂ u y₀) :=
  (isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀).locallyACOnNonneg

/-- `duhemOp f₁ f₂ u y₀` is continuous on `[0, ∞)`. -/
theorem continuousOn_Ici_duhemOp {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) (y₀ : ℝ) :
    ContinuousOn (duhemOp f₁ f₂ u y₀) (Ici 0) :=
  (locallyACOnNonneg_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀).continuousOn_Ici

/-- `duhemOp f₁ f₂ u y₀` satisfies the Duhem differential equation almost everywhere on
`[0, ∞)`. -/
theorem ae_hasDerivAt_duhemOp {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) (y₀ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      HasDerivAt (duhemOp f₁ f₂ u y₀) (duhemField f₁ f₂ u t (duhemOp f₁ f₂ u y₀ t)) t :=
  (isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀).ae_hasDerivAt

/-- Any Duhem solution agrees with `duhemOp f₁ f₂ u y₀` on `[0, ∞)`. -/
theorem duhemOp_eq_of_isDuhemSolution {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) {y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsDuhemSolution f₁ f₂ u y₀ y) :
    EqOn (duhemOp f₁ f₂ u y₀) y (Ici 0) := by
  classical
  have hex : ∃ y' : ℝ → ℝ, IsDuhemSolution f₁ f₂ u y₀ y' := ⟨y, hy⟩
  have hsol : IsDuhemSolution f₁ f₂ u y₀ (duhemOp f₁ f₂ u y₀) := by
    rw [duhemOp, dite_eq_left hex]; exact Classical.choose_spec hex
  exact eqOn_Ici_of_isDuhemSolution hLip hμ₁ hμ₂ hu hsol hy

/-- **Continuous dependence on initial state** for `duhemOp`: for any uniform one-sided Lipschitz
bound `Λ ≥ 0` on `u([0, T])`, solutions starting at `γ₁, γ₂` satisfy
`|duhemOp f₁ f₂ u γ₁ t - duhemOp f₁ f₂ u γ₂ t| ≤ |γ₁ - γ₂| * exp (Λ * ∫ s in 0..t, |deriv u s|)`. -/
theorem abs_duhemOp_sub_le {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) {T Λ : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ)
    (hΛ_bd : ∀ t ∈ Icc 0 T, μ₁ (u t) ≤ Λ ∧ μ₂ (u t) ≤ Λ) (γ₁ γ₂ : ℝ) :
    ∀ t ∈ Icc 0 T, |duhemOp f₁ f₂ u γ₁ t - duhemOp f₁ f₂ u γ₂ t| ≤
      |γ₁ - γ₂| * Real.exp (Λ * ∫ s in 0..t, |deriv u s|) := by
  have hy₁ := isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu γ₁
  have hy₂ := isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu γ₂
  have hsq := sq_sub_le_of_duhem_perturbation hLip hT (hu 0 T le_rfl hT) hΛ hΛ_bd
    (δ₁ := 0) (δ₂ := 0) (E_err := 0) le_rfl le_rfl
    (hy₁.locallyACOnNonneg 0 T le_rfl hT) (hy₂.locallyACOnNonneg 0 T le_rfl hT)
    (r₁ := 0) (r₂ := 0)
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
      (by simpa only [Pi.zero_apply, add_zero] using hy₁.ae_hasDerivAt))
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
      (by simpa only [Pi.zero_apply, add_zero] using hy₂.ae_hasDerivAt))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  intro t ht
  have h := hsq t ht
  rw [hy₁.initial, hy₂.initial] at h
  simp only [mul_zero, zero_mul, add_zero] at h
  have hrhs_sq : (|γ₁ - γ₂| * Real.exp (Λ * ∫ s in 0..t, |deriv u s|)) ^ 2 =
      (γ₁ - γ₂) ^ 2 * Real.exp (2 * Λ * ∫ s in 0..t, |deriv u s|) := by
    rw [mul_pow, sq_abs, ← Real.exp_natCast_mul]; ring_nf
  rw [← hrhs_sq] at h
  exact abs_le.mpr (abs_le_of_sq_le_sq' h (by positivity))

/-- Global continuity of the time-`t` evaluation map `γ₀ ↦ duhemOp f₁ f₂ u γ₀ t` for any
`t ≥ 0`. -/
theorem continuous_duhemOp_initial {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun γ₀ : ℝ ↦ duhemOp f₁ f₂ u γ₀ t) := by
  have hu_cont : ContinuousOn u (Icc 0 t) := by
    simpa only [uIcc_of_le ht] using (hu 0 t le_rfl ht).continuousOn
  obtain ⟨Λ, hΛ, hΛ_bd⟩ := exists_nonneg_bound_on_Icc hμ₁ hμ₂ hu_cont
  set C : ℝ := Real.exp (Λ * ∫ s in 0..t, |deriv u s|)
  have hLip_map : LipschitzWith ⟨C, (Real.exp_pos _).le⟩ (fun γ₀ : ℝ ↦ duhemOp f₁ f₂ u γ₀ t) :=
    LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, mul_comm]
      exact abs_duhemOp_sub_le hf₁ hf₂ hLip hμ₁ hμ₂ hu ht hΛ hΛ_bd γ₁ γ₂ t (right_mem_Icc.mpr ht)
  exact hLip_map.continuous

/-- **Volterra causality** of `duhemOp`: if `u₁` and `u₂` agree on `[0, τ]`, then their Duhem
outputs agree on `[0, τ]`. -/
theorem duhemOp_eqOn_Icc_of_eqOn {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : LocallyACOnNonneg u₁) (hu₂ : LocallyACOnNonneg u₂)
    {τ : ℝ} (hτ : 0 ≤ τ) (heq : EqOn u₁ u₂ (Icc 0 τ)) (y₀ : ℝ) :
    EqOn (duhemOp f₁ f₂ u₁ y₀) (duhemOp f₁ f₂ u₂ y₀) (Icc 0 τ) := by
  set y₁ := duhemOp f₁ f₂ u₁ y₀
  set y₂ := duhemOp f₁ f₂ u₂ y₀
  have hy₁ := isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu₁ y₀
  have hy₂ := isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu₂ y₀
  have hu₁_cont : ContinuousOn u₁ (Icc 0 τ) := by
    simpa only [uIcc_of_le hτ] using (hu₁ 0 τ le_rfl hτ).continuousOn
  obtain ⟨Λ, hΛ₀, hΛ⟩ := exists_nonneg_bound_on_Icc hμ₁ hμ₂ hu₁_cont
  have hd₂ : ∀ᵐ t ∂volume.restrict (Icc 0 τ),
      HasDerivAt y₂ (duhemField f₁ f₂ u₁ t (y₂ t) + 0) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hneτ : ∀ᵐ t : ℝ, t ≠ τ := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hy₂.ae_hasDerivAt, hne0, hneτ]
      with t hdt ht0 htτ ht
    have hu_nhds : u₁ =ᶠ[𝓝 t] u₂ := eventuallyEq_of_mem
      (Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htτ)) fun s hs ↦
        heq (Ioo_subset_Icc_self hs)
    have hfield : duhemField f₁ f₂ u₂ t (y₂ t) = duhemField f₁ f₂ u₁ t (y₂ t) := by
      simp only [duhemField_apply, heq ht, hu_nhds.deriv_eq]
    rw [add_zero, ← hfield]; exact hdt ht.1
  have hsq := sq_sub_le_of_duhem_perturbation hLip hτ (hu₁ 0 τ le_rfl hτ) hΛ₀ hΛ
    (δ₁ := 0) (δ₂ := 0) (E_err := 0) le_rfl le_rfl
    (hy₁.locallyACOnNonneg 0 τ le_rfl hτ) (hy₂.locallyACOnNonneg 0 τ le_rfl hτ)
    (r₁ := 0) (r₂ := 0)
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
      (by simpa only [Pi.zero_apply, add_zero] using hy₁.ae_hasDerivAt))
    hd₂ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  intro t ht
  have h := hsq t ht
  rw [hy₁.initial, hy₂.initial] at h
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, add_zero] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

/-- **Right-continuation causality**: holding the input constant after time `τ ≥ 0` holds the
Duhem output constant after time `τ`. -/
theorem duhemOp_rightContinuation {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) (y₀ : ℝ) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    duhemOp f₁ f₂ (rightContinuation τ u) y₀ t = rightContinuation τ (duhemOp f₁ f₂ u y₀) t := by
  set y := duhemOp f₁ f₂ u y₀
  have hy := isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀
  have hsol : IsDuhemSolution f₁ f₂ (rightContinuation τ u) y₀ (rightContinuation τ y) := by
    refine ⟨by rw [rightContinuation_of_le y hτ]; exact hy.initial,
      locallyACOnNonneg_rightContinuation hτ hy.locallyACOnNonneg, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ s : ℝ, s ≠ τ := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hy.ae_hasDerivAt, hne]
      with s hds hsτ hs0
    rcases lt_or_gt_of_ne hsτ with hlt | hgt
    · have hu_eq : rightContinuation τ u =ᶠ[𝓝 s] u :=
        eventuallyEq_of_mem (Iio_mem_nhds hlt) fun r hr ↦ rightContinuation_of_le u (le_of_lt hr)
      have hfield : duhemField f₁ f₂ (rightContinuation τ u) s (rightContinuation τ y s) =
          duhemField f₁ f₂ u s (y s) := by
        simp only [duhemField_apply, rightContinuation_of_le u hlt.le,
          rightContinuation_of_le y hlt.le, hu_eq.deriv_eq]
      rw [hfield]; exact hasDerivAt_rightContinuation_of_lt hlt (hds hs0)
    · have hfield : duhemField f₁ f₂ (rightContinuation τ u) s (rightContinuation τ y s) = 0 := by
        simp only [duhemField_apply, deriv_rightContinuation_of_ne u hsτ,
          ite_eq_right (not_le_of_gt hgt), mul_zero]
      rw [hfield]; exact hasDerivAt_rightContinuation_of_gt y hgt
  exact duhemOp_eq_of_isDuhemSolution hLip hμ₁ hμ₂
    (locallyACOnNonneg_rightContinuation hτ hu) hsol ht

/-- **Semigroup property** of `duhemOp` under right time-shifts `τ ≥ 0`. -/
theorem rightShift_duhemOp {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) (y₀ : ℝ) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    rightShift τ (duhemOp f₁ f₂ u y₀) t =
      duhemOp f₁ f₂ (rightShift τ u) (duhemOp f₁ f₂ u y₀ τ) t := by
  set y := duhemOp f₁ f₂ u y₀
  have hy := isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀
  have hshift_sol : IsDuhemSolution f₁ f₂ (rightShift τ u) (y τ) (rightShift τ y) := by
    refine ⟨by simp only [rightShift_apply, zero_add],
      locallyACOnNonneg_rightShift hτ hy.locallyACOnNonneg, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ici]
    have hae : ∀ᵐ s : ℝ, s + τ ∈ Ici 0 →
        HasDerivAt y (duhemField f₁ f₂ u (s + τ) (y (s + τ))) (s + τ) :=
      (measurePreserving_add_right (volume : Measure ℝ) τ).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Ici).mp hy.ae_hasDerivAt)
    filter_upwards [hae] with s hs hs0
    have hsτ : s + τ ∈ Ici 0 := by change 0 ≤ s + τ; linarith [mem_Ici.mp hs0]
    have hcomp : HasDerivAt (rightShift τ y) (duhemField f₁ f₂ u (s + τ) (y (s + τ)) * 1) s :=
      (hs hsτ).comp s ((hasDerivAt_id s).add_const τ)
    simpa only [mul_one, duhemField_apply, rightShift_apply, deriv_rightShift] using hcomp
  exact (duhemOp_eq_of_isDuhemSolution hLip hμ₁ hμ₂
    (locallyACOnNonneg_rightShift hτ hu) hshift_sol ht).symm

private lemma integrableOn_duhemField {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    {u y : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : AbsolutelyContinuousOnInterval u 0 T) (hy : AbsolutelyContinuousOnInterval y 0 T) :
    IntegrableOn (fun r ↦ duhemField f₁ f₂ u r (y r)) (Icc 0 T) := by
  have hu_c : ContinuousOn u (Icc 0 T) := by simpa only [uIcc_of_le hT] using hu.continuousOn
  have hy_c : ContinuousOn y (Icc 0 T) := by simpa only [uIcc_of_le hT] using hy.continuousOn
  obtain ⟨Au, hAu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c
  obtain ⟨Ay, hAy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_c
  let K : Set (ℝ × ℝ) := Icc (-max Au 0) (max Au 0) ×ˢ Icc (-max Ay 0) (max Ay 0)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hf₁.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hf₂.continuousOn
  have hum : AEMeasurable (fun r ↦ (u r, y r)) (volume.restrict (Icc 0 T)) :=
    (hu_c.aemeasurable measurableSet_Icc).prodMk (hy_c.aemeasurable measurableSet_Icc)
  refine (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
    hu.intervalIntegrable_deriv).norm.const_mul (max (max M₁ M₂) 0)).mono'
    ((aestronglyMeasurable_ite (measurableSet_le measurable_const (measurable_deriv u))
      (hf₁.aestronglyMeasurable.comp_aemeasurable hum)
      (hf₂.aestronglyMeasurable.comp_aemeasurable hum)).mul
      (measurable_deriv u).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hmemK : (u r, y r) ∈ K := ⟨abs_le.mp ((hAu r hr).trans (le_max_left _ _)),
    abs_le.mp ((hAy r hr).trans (le_max_left _ _))⟩
  rw [Real.norm_eq_abs, duhemField_apply, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split_ifs
  · exact (hM₁ _ hmemK).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hM₂ _ hmemK).trans ((le_max_right _ _).trans (le_max_left _ _))

private lemma ae_Ici_of_Icc_nat {p : ℝ → Prop}
    (hp : ∀ N : ℕ, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)), p t) :
    ∀ᵐ t ∂volume.restrict (Ici 0), p t := by
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [ae_all_iff.mpr fun N ↦ (ae_restrict_iff' measurableSet_Icc).mp (hp N)]
    with t ht_all ht0
  obtain ⟨N, hN⟩ := exists_nat_ge t; exact ht_all N ⟨ht0, hN⟩

private lemma comp_monotoneOn_ac_and_deriv {w g φ : ℝ → ℝ}
    (hw : ∀ T : ℝ, 0 ≤ T → IntegrableOn g (Icc 0 T) ∧
      ∀ r ∈ Icc 0 T, w r = w 0 + ∫ s in 0..r, g s)
    (hφ : LocallyACOnNonneg φ) (hφ0 : φ 0 = 0) (hφ_mono : MonotoneOn φ (Ici 0)) :
    LocallyACOnNonneg (w ∘ φ) ∧
      ∀ᵐ s ∂volume.restrict (Ici 0), HasDerivAt (w ∘ φ) (deriv φ s * g (φ s)) s := by
  have hφ_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ φ s := fun s hs ↦
    hφ0 ▸ hφ_mono (mem_Ici.mpr le_rfl) hs hs
  have hkey : ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval (w ∘ φ) 0 T ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt (w ∘ φ) (deriv φ s * g (φ s)) s := by
    intro T hT
    have hTN : 0 ≤ φ T := hφ_nn T hT
    obtain ⟨hg_int, hw_eq⟩ := hw (φ T) hTN
    have hg_ii : IntervalIntegrable g volume (φ 0) (φ T) := by
      rw [hφ0]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hTN).mpr hg_int
    have hcomp_ii : IntervalIntegrable (fun s ↦ deriv φ s * g (φ s)) volume 0 T := by
      simpa only [smul_eq_mul] using
        (hφ 0 T le_rfl hT).intervalIntegrable_deriv_smul_comp_of_monotoneOn
          hT (fun _ hx _ hy hxy ↦ hφ_mono hx.1 hy.1 hxy) hg_ii
    refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := w ∘ φ) hT ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hcomp_ii)).mpr ?_
    intro s hs
    have hg_iis : IntervalIntegrable g volume (φ 0) (φ s) := by
      rw [hφ0]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le (hφ_nn s hs.1)).mpr
        (hg_int.mono_set (Icc_subset_Icc_right (hφ_mono hs.1 hT hs.2)))
    have hsub_eq := (hφ 0 s le_rfl hs.1).integral_deriv_smul_comp_of_monotoneOn
      hs.1 (fun _ hx _ hy hxy ↦ hφ_mono hx.1 hy.1 hxy) hg_iis
    simp only [smul_eq_mul, Function.comp_apply, hφ0] at hsub_eq ⊢
    rw [hsub_eq, ← hw_eq (φ s) ⟨hφ_nn s hs.1, hφ_mono hs.1 hT hs.2⟩]
  refine ⟨fun a b ha hab ↦ ?_, ae_Ici_of_Icc_nat fun N ↦ (hkey N (Nat.cast_nonneg N)).2⟩
  have hb : 0 ≤ b := ha.trans hab
  exact (hkey b hb).1.mono (by rw [uIcc_of_le hab, uIcc_of_le hb]; exact Icc_subset_Icc_left ha)

/-- Composition of `u ∈ LocallyACOnNonneg` with a nondecreasing `φ ∈ LocallyACOnNonneg`
satisfying `φ 0 = 0` belongs to `LocallyACOnNonneg`. -/
theorem locallyACOnNonneg_comp_of_monotoneOn {u φ : ℝ → ℝ}
    (hu : LocallyACOnNonneg u) (hφ : LocallyACOnNonneg φ)
    (hφ0 : φ 0 = 0) (hφ_mono : MonotoneOn φ (Ici 0)) :
    LocallyACOnNonneg (u ∘ φ) := by
  have hu_int_eq : ∀ T : ℝ, 0 ≤ T → IntegrableOn (deriv u) (Icc 0 T) ∧
      ∀ r ∈ Icc 0 T, u r = u 0 + ∫ s in 0..r, deriv u s := fun T hT ↦
    ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (hu 0 T le_rfl hT).intervalIntegrable_deriv, fun r hr ↦ by
        rw [(hu 0 r le_rfl hr.1).integral_deriv_eq_sub, add_sub_cancel]⟩
  exact (comp_monotoneOn_ac_and_deriv hu_int_eq hφ hφ0 hφ_mono).1

/-- **Rate-independence** of `duhemOp` under monotone locally AC time reparameterizations `φ`
with `φ 0 = 0`. -/
theorem duhemOp_comp_of_monotoneOn {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u φ : ℝ → ℝ} (hu : LocallyACOnNonneg u) (hφ : LocallyACOnNonneg φ)
    (hφ0 : φ 0 = 0) (hφ_mono : MonotoneOn φ (Ici 0)) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    duhemOp f₁ f₂ (u ∘ φ) y₀ t = duhemOp f₁ f₂ u y₀ (φ t) := by
  set y := duhemOp f₁ f₂ u y₀
  have hy := isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀
  have hu_int_eq : ∀ T : ℝ, 0 ≤ T → IntegrableOn (deriv u) (Icc 0 T) ∧
      ∀ r ∈ Icc 0 T, u r = u 0 + ∫ s in 0..r, deriv u s := fun T hT ↦
    ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (hu 0 T le_rfl hT).intervalIntegrable_deriv, fun r hr ↦ by
        rw [(hu 0 r le_rfl hr.1).integral_deriv_eq_sub, add_sub_cancel]⟩
  let g : ℝ → ℝ := fun r ↦ duhemField f₁ f₂ u r (y r)
  have hy_int_eq : ∀ T : ℝ, 0 ≤ T → IntegrableOn g (Icc 0 T) ∧
      ∀ r ∈ Icc 0 T, y r = y 0 + ∫ s in 0..r, g s := by
    intro T hT
    have hg_int := integrableOn_duhemField hf₁ hf₂ hT (hu 0 T le_rfl hT)
      (hy.locallyACOnNonneg 0 T le_rfl hT)
    exact ⟨hg_int, (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hg_int).mp ⟨hy.locallyACOnNonneg 0 T le_rfl hT,
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hy.ae_hasDerivAt⟩⟩
  obtain ⟨huφ_ac, huφ_deriv⟩ := comp_monotoneOn_ac_and_deriv hu_int_eq hφ hφ0 hφ_mono
  obtain ⟨hyφ_ac, hyφ_deriv⟩ := comp_monotoneOn_ac_and_deriv hy_int_eq hφ hφ0 hφ_mono
  have hφ_nn_deriv : ∀ᵐ s ∂volume.restrict (Ici 0), 0 ≤ deriv φ s := by
    refine ae_Ici_of_Icc_nat fun N ↦ ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← derivWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)]
    exact (hφ_mono.mono fun _ (hx : _ ∈ Ioo (0 : ℝ) (N : ℝ)) ↦ hx.1.le).derivWithin_nonneg
  have hyφ_sol : IsDuhemSolution f₁ f₂ (u ∘ φ) y₀ (y ∘ φ) := by
    refine ⟨by simp only [Function.comp_apply, hφ0]; exact hy.initial, hyφ_ac, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp huφ_deriv,
      (ae_restrict_iff' measurableSet_Ici).mp hyφ_deriv,
      (ae_restrict_iff' measurableSet_Ici).mp hφ_nn_deriv] with s hsu hsy hsφ hs
    have hdu_eq : deriv (u ∘ φ) s = deriv φ s * deriv u (φ s) := (hsu hs).deriv
    have hfield_eq : deriv φ s * g (φ s) = duhemField f₁ f₂ (u ∘ φ) s ((y ∘ φ) s) := by
      dsimp only [g]; rw [duhemField_apply, duhemField_apply, hdu_eq]
      rcases (hsφ hs).eq_or_lt with h0 | hpos
      · simp [← h0]
      · simp only [mul_nonneg_iff_of_pos_left hpos, Function.comp_apply]; ring
    rw [← hfield_eq]; exact hsy hs
  exact duhemOp_eq_of_isDuhemSolution hLip hμ₁ hμ₂ huφ_ac hyφ_sol ht

end DuhemExistenceAndOperator

end DuhemHysteresis
