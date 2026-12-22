module

public import PaperLib.Analysis.Semigroups.Gevrey
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Operator-Norm $C^\infty$ Smoothness and Gevrey Derivative Equivalence

This module proves that Gevrey-$\delta$ regularity (`IsGevreySemigroupOfOrder δ`) for a strongly
continuous semigroup $(S(t))_{t \ge 0}$ on a real or complex Banach space is equivalent to infinite
differentiability (`ContDiffOn ℝ ⊤`) on $(0, \infty)$ in the uniform operator norm together with the
standard local factorial-power derivative estimates (Pazy, Chapter 2; Chen–Triggiani, 1990;
Hao–Liu–Yong, 2015), under standard Lean axioms:

1. **Real operator-norm smoothness and Gevrey criterion**:
   If `S.IsGevreySemigroupOfOrder δ`, then `t ↦ S.realOperator t` belongs to `ContDiffOn ℝ ⊤` on
   `(0, ∞)` in `X →L[ℝ] X`, and for every `s > δ`, compact `K ⊂ (0, ∞)`, and `μ > 0`, there
   exists `C > 0` such that
   `‖iteratedDeriv n (fun u ↦ S.realOperator u) t‖ ≤ C * μ ^ n * (n!) ^ s` on `K`.
   Conversely, `ContDiffOn ℝ ⊤` on `(0, ∞)` together with local estimates with `R ^ n * (n!) ^ δ`
   on every `[a, b] ⊂ (0, ∞)` characterizes `S.IsGevreySemigroupOfOrder δ` for `δ > 0`.
2. **Complex operator-norm counterparts**:
   When `S` is complex linear, `t ↦ S.complexLinearOperator hS t.toNNReal` satisfies the same
   `ContDiffOn ℝ ⊤` regularity and Gevrey derivative estimates in `X →L[ℂ] X`.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.contDiffOn_Ioi_realOperator_clm`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_iteratedDeriv_realOperator_le`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isGevreySemigroupOfOrder_iff_contDiffOn`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.contDiffOn_Ioi_complexLinearOperator`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_iteratedDeriv_complexLinearOperator_le`

## References

* Fredy M. Sobrado Suárez, Lesly D. Barbosa Sobrado, Gabriel L. Lacerda de Araujo, Filomena B.
  Rodrigues Mendes, *Stability and Regularity for Double Wall Carbon Nanotubes Modeled as
  Timoshenko Beams with Thermoelastic Effects and Intermediate Damping*, arXiv:2309.04906 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### 1. Real Operator-Norm $C^\infty$ Smoothness and Gevrey Derivative Criterion -/

section OperatorNormSmoothness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bounded operator `A^n S(t)` on `X →L[ℝ] X` for `t > 0` under `IsGevreySemigroupOfOrder`. -/
private def gevreyGenOp (S : StronglyContinuousSemigroup X) {δ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ) (n : ℕ) (t : ℝ) : X →L[ℝ] X :=
  if ht : 0 < t then
    let L : X →ₗ[ℝ] X :=
      { toFun := fun z ↦ S.generatorPow n (S.realOperator t z) (hS.2.1 t n z ht)
        map_add' := fun z₁ z₂ ↦ by
          have h1 := S.generatorPow_add_vec n (S.realOperator t z₁) (S.realOperator t z₂)
            (hS.2.1 t n z₁ ht) (hS.2.1 t n z₂ ht)
          rw [← h1]
          exact S.generatorPow_congr ((S.realOperator t).map_add z₁ z₂)
        map_smul' := fun c z ↦ by
          simp only [RingHom.id_apply]
          have h1 := S.generatorPow_smul_vec n c (S.realOperator t z) (hS.2.1 t n z ht)
          rw [← h1]
          exact S.generatorPow_congr ((S.realOperator t).map_smul c z) }
    let C : ℝ := (hS.2.2 ht le_rfl).choose
    let R : ℝ := (hS.2.2 ht le_rfl).choose_spec.2.choose
    L.mkContinuous (C * R ^ n * (n.factorial : ℝ) ^ δ) fun z ↦
      (hS.2.2 ht le_rfl).choose_spec.2.choose_spec.2 n t ⟨le_rfl, le_rfl⟩ z _
  else 0

private lemma gevreyGenOp_apply {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ) (n : ℕ) {t : ℝ} (ht : 0 < t) (z : X) :
    gevreyGenOp S hS n t z = S.generatorPow n (S.realOperator t z) (hS.2.1 t n z ht) := by
  rw [gevreyGenOp, dite_eq_left ht]
  rfl

private lemma gevreyGenOp_zero {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ) {t : ℝ} (ht : 0 < t) :
    gevreyGenOp S hS 0 t = S.realOperator t :=
  ContinuousLinearMap.ext fun z ↦ by
    rw [gevreyGenOp_apply hS 0 ht z, S.generatorPow_zero]

private lemma norm_gevreyGenOp_le_on {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∃ R > 0, ∀ (n : ℕ) (t : ℝ), t ∈ Icc a b →
      ‖gevreyGenOp S hS n t‖ ≤ C * R ^ n * (n.factorial : ℝ) ^ δ := by
  obtain ⟨C, hC, R, hR, hb⟩ := hS.2.2 ha hab
  refine ⟨C, hC, R, hR, fun n t ht ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_⟩
  rw [gevreyGenOp_apply hS n (lt_of_lt_of_le ha ht.1) z]
  exact hb n t ht z _

private lemma realOperator_generatorPow_gevreyGenOp {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ) (k m : ℕ) {v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) (z : X)
    (hmem : gevreyGenOp S hS k v z ∈ S.generator.domainPow m := by
      rw [gevreyGenOp_apply hS k hv z]
      exact S.generatorPow_mem_domainPow k m _ (hS.2.1 v (k + m) z hv)) :
    S.realOperator s (S.generatorPow m (gevreyGenOp S hS k v z) hmem) =
      gevreyGenOp S hS (k + m) (v + s) z := by
  rw [gevreyGenOp_apply hS (k + m) (add_pos_of_pos_of_nonneg hv hs) z]
  have hadd : S.generatorPow m (gevreyGenOp S hS k v z) hmem =
      S.generatorPow (k + m) (S.realOperator v z) (hS.2.1 v (k + m) z hv) :=
    (S.generatorPow_congr (gevreyGenOp_apply hS k hv z)).trans
      (S.generatorPow_add k m (S.realOperator v z) (hS.2.1 v (k + m) z hv)).symm
  rw [hadd, S.generatorPow_realOperator_comm]
  refine S.generatorPow_congr ?_
  rw [← ContinuousLinearMap.comp_apply, ← S.realOperator_add s v hs hv.le, add_comm]

private lemma gevreyGenOp_add_nonneg {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ) (n : ℕ) {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (z : X) :
    gevreyGenOp S hS n (t + h) z = S.realOperator h (gevreyGenOp S hS n t z) := by
  have h1 := realOperator_generatorPow_gevreyGenOp hS n 0 ht hh z
    (by rw [LinearPMap.domainPow_zero]; trivial)
  simpa only [Nat.add_zero, S.generatorPow_zero] using h1.symm

private lemma gevreyGenOp_succ_eq_generator {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ) (n : ℕ) {t : ℝ} (ht : 0 < t) (z : X)
    (hmem : gevreyGenOp S hS n t z ∈ S.generator.domain) :
    S.generator ⟨gevreyGenOp S hS n t z, hmem⟩ = gevreyGenOp S hS (n + 1) t z := by
  obtain ⟨_, heq⟩ := S.generatorPow_succ_eq_generator n (S.realOperator t z)
    (hS.2.1 t (n + 1) z ht)
  rw [gevreyGenOp_apply hS (n + 1) ht z, heq]
  exact congrArg S.generator (Subtype.ext (gevreyGenOp_apply hS n ht z))

private lemma norm_taylor2_gevreyGenOp_le [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    {δ M₂ : ℝ} (hS : S.IsGevreySemigroupOfOrder δ) {n : ℕ} {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d)
    (hbd : ∀ s ∈ Icc (0 : ℝ) d, ‖gevreyGenOp S hS (n + 2) (v + s)‖ ≤ M₂) (z : X)
    (hy2 : gevreyGenOp S hS n v z ∈ S.generator.domainPow 2) :
    ‖S.realOperator d (gevreyGenOp S hS n v z) - gevreyGenOp S hS n v z - d • S.generator
        ⟨gevreyGenOp S hS n v z, LinearPMap.domainPow_succ_le_domain S.generator 1 hy2⟩‖ ≤
      M₂ * d ^ 2 * ‖z‖ := by
  rw [S.realOperator_sub_self_sub_smul_generator_eq_integral hy2 hd]
  have hc := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := d)
    (f := fun s : ℝ ↦ (d - s) • S.realOperator s (S.generatorPow 2 (gevreyGenOp S hS n v z) hy2))
    (C := d * (M₂ * ‖z‖)) fun s hs ↦ by
      rw [uIoc_of_le hd] at hs
      rw [realOperator_generatorPow_gevreyGenOp hS n 2 hv hs.1.le z hy2, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
      have hnorm : ‖gevreyGenOp S hS (n + 2) (v + s) z‖ ≤ M₂ * ‖z‖ :=
        (gevreyGenOp S hS (n + 2) (v + s)).le_opNorm z |>.trans
          (mul_le_mul_of_nonneg_right (hbd s ⟨hs.1.le, hs.2⟩) (norm_nonneg z))
      exact mul_le_mul (by linarith [hs.1]) hnorm (norm_nonneg _) hd
  rw [sub_zero, abs_of_nonneg hd] at hc
  calc _ ≤ d * (M₂ * ‖z‖) * d := hc
    _ = M₂ * d ^ 2 * ‖z‖ := by ring

private lemma hasDerivAt_gevreyGenOp [CompleteSpace X] {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gevreyGenOp S hS n) (gevreyGenOp S hS (n + 1) t) t := by
  obtain ⟨C, hC, R, hR, hbd⟩ :=
    norm_gevreyGenOp_le_on hS (a := t / 2) (b := 3 * t / 2) (half_pos ht) (by linarith)
  set M₂ : ℝ := C * R ^ (n + 2) * ((n + 2).factorial : ℝ) ^ δ
  have hM₂_pos : 0 < M₂ := by positivity
  have hquad : ∀ h : ℝ, |h| < t / 2 →
      ‖gevreyGenOp S hS n (t + h) - gevreyGenOp S hS n t - h • gevreyGenOp S hS (n + 1) t‖ ≤
        (2 * M₂) * h ^ 2 := by
    intro h hh
    have htu_lo : t / 2 ≤ t + h := by linarith [(abs_lt.mp hh).1]
    have htu_hi : t + h ≤ 3 * t / 2 := by linarith [(abs_lt.mp hh).2]
    have htu_pos : 0 < t + h := lt_of_lt_of_le (half_pos ht) htu_lo
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply]
    rcases le_total 0 h with hh0 | hh0
    · set y : X := gevreyGenOp S hS n t z
      have hy2 : y ∈ S.generator.domainPow 2 := by
        dsimp only [y]; rw [gevreyGenOp_apply hS n ht z]
        exact S.generatorPow_mem_domainPow n 2 _ (hS.2.1 t (n + 2) z ht)
      have h1 := norm_taylor2_gevreyGenOp_le hS ht hh0
        (fun s hs ↦ hbd (n + 2) (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩) z hy2
      rw [← gevreyGenOp_add_nonneg hS n ht hh0 z, gevreyGenOp_succ_eq_generator hS n ht z _] at h1
      calc ‖gevreyGenOp S hS n (t + h) z - y - h • gevreyGenOp S hS (n + 1) t z‖
          ≤ M₂ * h ^ 2 * ‖z‖ := h1
        _ ≤ 2 * M₂ * h ^ 2 * ‖z‖ := by
            have : 0 ≤ M₂ * h ^ 2 * ‖z‖ := by positivity
            linarith
    · set δh : ℝ := -h
      have hδh : 0 ≤ δh := neg_nonneg.mpr hh0
      set u : ℝ := t + h
      set y : X := gevreyGenOp S hS n u z
      set w : X := gevreyGenOp S hS (n + 1) u z
      have hy2 : y ∈ S.generator.domainPow 2 := by
        dsimp only [y]; rw [gevreyGenOp_apply hS n htu_pos z]
        exact S.generatorPow_mem_domainPow n 2 _ (hS.2.1 u (n + 2) z htu_pos)
      have hw1 : w ∈ S.generator.domainPow 1 := by
        dsimp only [w]; rw [gevreyGenOp_apply hS (n + 1) htu_pos z]
        exact S.generatorPow_mem_domainPow (n + 1) 1 _ (hS.2.1 u (n + 2) z htu_pos)
      have hnt : gevreyGenOp S hS n t z = S.realOperator δh y := by
        rw [show t = u + δh by dsimp [u, δh]; ring]
        exact gevreyGenOp_add_nonneg hS n htu_pos hδh z
      have hn1t : gevreyGenOp S hS (n + 1) t z = S.realOperator δh w := by
        rw [show t = u + δh by dsimp [u, δh]; ring]
        exact gevreyGenOp_add_nonneg hS (n + 1) htu_pos hδh z
      have hsplit : gevreyGenOp S hS n (t + h) z - gevreyGenOp S hS n t z -
            h • gevreyGenOp S hS (n + 1) t z =
          -(S.realOperator δh y - y - δh • S.generator
              ⟨y, LinearPMap.domainPow_succ_le_domain S.generator 1 hy2⟩) +
            δh • (S.realOperator δh w - w) := by
        have hh_neg : h = -δh := (neg_neg h).symm
        rw [hnt, hn1t, gevreyGenOp_succ_eq_generator hS n htu_pos z _]
        change y - S.realOperator δh y - h • S.realOperator δh w =
          -(S.realOperator δh y - y - δh • w) + δh • (S.realOperator δh w - w)
        rw [hh_neg]
        module
      have hnorm1 := norm_taylor2_gevreyGenOp_le hS htu_pos hδh
        (fun s hs ↦ hbd (n + 2) (u + s)
          ⟨by linarith [hs.1], by dsimp [u, δh]; linarith [hs.2]⟩) z hy2
      have htay2 := S.realOperator_eq_taylor_add_integral 0 hw1 hδh
      rw [Fin.sum_univ_one] at htay2
      simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
        generatorPow_zero, inv_one] at htay2
      have hnorm2 : ‖δh • (S.realOperator δh w - w)‖ ≤ M₂ * δh ^ 2 * ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hδh, sub_eq_of_eq_add' htay2]
        have hc := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δh)
          (f := fun s : ℝ ↦ S.realOperator s (S.generatorPow 1 w hw1))
          (C := M₂ * ‖z‖) fun s hs ↦ by
            rw [uIoc_of_le hδh] at hs
            rw [realOperator_generatorPow_gevreyGenOp hS (n + 1) 1 htu_pos hs.1.le z hw1]
            exact (gevreyGenOp S hS (n + 2) (u + s)).le_opNorm z |>.trans
              (mul_le_mul_of_nonneg_right
                (hbd (n + 2) (u + s) ⟨by linarith [hs.1], by dsimp [u, δh]; linarith [hs.2]⟩)
                (norm_nonneg z))
        rw [sub_zero, abs_of_nonneg hδh] at hc
        calc δh * ‖∫ s in (0 : ℝ)..δh, S.realOperator s (S.generatorPow 1 w hw1)‖
            ≤ δh * (M₂ * ‖z‖ * δh) := mul_le_mul_of_nonneg_left hc hδh
          _ = M₂ * δh ^ 2 * ‖z‖ := by ring
      calc _ = ‖-(S.realOperator δh y - y - δh • S.generator
              ⟨y, LinearPMap.domainPow_succ_le_domain S.generator 1 hy2⟩) +
              δh • (S.realOperator δh w - w)‖ := by rw [hsplit]
        _ ≤ ‖S.realOperator δh y - y - δh • S.generator
              ⟨y, LinearPMap.domainPow_succ_le_domain S.generator 1 hy2⟩‖ +
            ‖δh • (S.realOperator δh w - w)‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_neg]
        _ ≤ M₂ * δh ^ 2 * ‖z‖ + M₂ * δh ^ 2 * ‖z‖ := add_le_add hnorm1 hnorm2
        _ = 2 * M₂ * h ^ 2 * ‖z‖ := by dsimp [δh]; ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds 0
    (lt_min (half_pos ht) (div_pos hε (mul_pos two_pos hM₂_pos)))] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  calc ‖gevreyGenOp S hS n (t + h) - gevreyGenOp S hS n t - h • gevreyGenOp S hS (n + 1) t‖
      ≤ 2 * M₂ * h ^ 2 := hquad h (lt_of_lt_of_le hh (min_le_left _ _))
    _ = (2 * M₂ * |h|) * |h| := by rw [← sq_abs h]; ring
    _ ≤ ε * |h| := mul_le_mul_of_nonneg_right
          ((le_div_iff₀' (mul_pos two_pos hM₂_pos)).mp
            (lt_of_lt_of_le hh (min_le_right _ _)).le)
          (abs_nonneg h)
    _ = ε * ‖h‖ := by rw [Real.norm_eq_abs]

private lemma contDiffOn_Ioi_of_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ℝ → E) (hf : ∀ (r : ℕ) {t : ℝ}, 0 < t → HasDerivAt (f r) (f (r + 1) t) t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (f 0) (Set.Ioi 0) ∧
      ∀ (n : ℕ) {t : ℝ}, 0 < t → iteratedDeriv n (f 0) t = f n t := by
  have h_all : ∀ (k r : ℕ), ContDiffOn ℝ k (f r) (Set.Ioi 0) := by
    intro k
    induction k with
    | zero =>
      intro r
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun t ht ↦ (hf r (mem_Ioi.mp ht)).continuousAt.continuousWithinAt
    | succ k ihk =>
      intro r
      rw [Nat.cast_add_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      exact ⟨fun t ht ↦ (hf r (mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt,
        fun htop ↦ absurd htop (WithTop.coe_ne_top),
        ContDiffOn.congr (ihk (r + 1)) fun t ht ↦ (hf r (mem_Ioi.mp ht)).deriv⟩
  refine ⟨contDiffOn_infty.mpr fun k ↦ h_all k 0, fun n t ht ↦ ?_⟩
  induction n generalizing t with
  | zero => rw [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (f 0) =ᶠ[𝓝 t] f n := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      exact ih u (mem_Ioi.mp hu)
    rw [hev.deriv_eq, (hf n ht).deriv]

/-- **Operator-norm $C^\infty$ smoothness of Gevrey semigroups**: if `S.IsGevreySemigroupOfOrder δ`,
then `t ↦ S.realOperator t` is infinitely differentiable (`ContDiffOn ℝ (⊤ : ℕ∞)`) on `(0, ∞)`
in the operator norm `X →L[ℝ] X`. -/
theorem contDiffOn_Ioi_realOperator_clm [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    {δ : ℝ} (hS : S.IsGevreySemigroupOfOrder δ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ S.realOperator t) (Set.Ioi 0) :=
  (contDiffOn_Ioi_of_step (gevreyGenOp S hS) (hasDerivAt_gevreyGenOp hS)).1.congr
    fun _ ht ↦ (gevreyGenOp_zero hS (mem_Ioi.mp ht)).symm

private lemma iteratedDeriv_realOperator_eq_gevreyGenOp [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {δ : ℝ} (hS : S.IsGevreySemigroupOfOrder δ)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n (fun u : ℝ ↦ S.realOperator u) t = gevreyGenOp S hS n t := by
  have hev : (fun u : ℝ ↦ S.realOperator u) =ᶠ[𝓝 t] gevreyGenOp S hS 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact (gevreyGenOp_zero hS hu).symm
  rw [hev.iteratedDeriv_eq]
  exact (contDiffOn_Ioi_of_step (gevreyGenOp S hS) (hasDerivAt_gevreyGenOp hS)).2 n ht

/-- **Operator-norm Gevrey derivative estimate**: if `S.IsGevreySemigroupOfOrder δ`, then for every
`s > δ`, every compact `K ⊂ (0, ∞)`, and every `μ > 0`, there exists `C > 0` such that
`‖iteratedDeriv n (fun u ↦ S.realOperator u) t‖ ≤ C * μ ^ n * (n.factorial : ℝ) ^ s`
for all `t ∈ K` and `n : ℕ`. -/
theorem norm_iteratedDeriv_realOperator_le [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    {δ s : ℝ} (hS : S.IsGevreySemigroupOfOrder δ) (hδs : δ < s) {K : Set ℝ}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Set.Ioi 0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ C > 0, ∀ t ∈ K, ∀ n : ℕ,
      ‖iteratedDeriv n (fun u ↦ S.realOperator u) t‖ ≤
        C * μ ^ n * (n.factorial : ℝ) ^ s := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ ht ↦ False.elim ht⟩
  obtain ⟨a, ha_mem, ha_min⟩ := hK_comp.exists_isMinOn hKne continuousOn_id
  obtain ⟨b, hb_mem, hb_max⟩ := hK_comp.exists_isMaxOn hKne continuousOn_id
  obtain ⟨C₀, hC₀, R, hR, hbd⟩ :=
    norm_gevreyGenOp_le_on hS (mem_Ioi.mp (hK_sub ha_mem)) (ha_min hb_mem)
  have hsd : 0 < s - δ := sub_pos.mpr hδs
  set r : ℝ := (R / μ) ^ (1 / (s - δ))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (FloorSemiring.tendsto_pow_div_factorial_atTop r))
    1 zero_lt_one
  set B : ℝ := max ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun n ↦ r ^ n / (n.factorial : ℝ)) 1
  have hB_ge : ∀ n : ℕ, r ^ n / (n.factorial : ℝ) ≤ B := fun n ↦ by
    rcases le_or_gt n N with hn | hn
    · exact (Finset.le_sup' (fun k ↦ r ^ k / (k.factorial : ℝ))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
    · have h1 := hN n hn.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1.le.trans (le_max_right _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C₀ * B ^ (s - δ), by positivity, fun t ht n ↦ ?_⟩
  have ht_pos : 0 < t := mem_Ioi.mp (hK_sub ht)
  rw [iteratedDeriv_realOperator_eq_gevreyGenOp hS n ht_pos]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow_eq : (R / μ) ^ n / (n.factorial : ℝ) ^ (s - δ) =
      (r ^ n / (n.factorial : ℝ)) ^ (s - δ) := by
    rw [Real.div_rpow (by positivity) hfac_pos.le]
    congr 1
    dsimp only [r]
    rw [← Real.rpow_natCast ((R / μ) ^ _) n, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (R / μ) n, ← Real.rpow_mul (by positivity)]
    congr 1; field_simp [hsd.ne']
  have hratio : (R / μ) ^ n / (n.factorial : ℝ) ^ (s - δ) ≤ B ^ (s - δ) := by
    rw [hpow_eq]; exact Real.rpow_le_rpow (by positivity) (hB_ge n) hsd.le
  have hfac_s : (n.factorial : ℝ) ^ δ * (n.factorial : ℝ) ^ (s - δ) = (n.factorial : ℝ) ^ s := by
    rw [← Real.rpow_add hfac_pos]; congr 1; ring
  have hR_eq : R ^ n = (R / μ) ^ n * μ ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hμ.ne')]
  calc ‖gevreyGenOp S hS n t‖
      ≤ C₀ * R ^ n * (n.factorial : ℝ) ^ δ := hbd n t ⟨ha_min ht, hb_max ht⟩
    _ = C₀ * ((R / μ) ^ n / (n.factorial : ℝ) ^ (s - δ)) *
          μ ^ n * ((n.factorial : ℝ) ^ δ * (n.factorial : ℝ) ^ (s - δ)) := by
        rw [hR_eq]; field_simp [(Real.rpow_pos_of_pos hfac_pos (s - δ)).ne']
    _ ≤ C₀ * B ^ (s - δ) * μ ^ n * (n.factorial : ℝ) ^ s := by rw [hfac_s]; gcongr

private lemma generatorPow_succ_of_mem_domain {S : StronglyContinuousSemigroup X} (m : ℕ) (w : X)
    (hm : w ∈ S.generator.domainPow m) (hdom : S.generatorPow m w hm ∈ S.generator.domain) :
    ∃ hw : w ∈ S.generator.domainPow (m + 1),
      S.generatorPow (m + 1) w hw = S.generator ⟨S.generatorPow m w hm, hdom⟩ := by
  induction m generalizing w with
  | zero =>
    have hw1 : w ∈ S.generator.domainPow 1 := by
      rw [LinearPMap.domainPow_one]; simpa only [S.generatorPow_zero] using hdom
    refine ⟨hw1, ?_⟩
    rw [S.generatorPow_one]
    exact congrArg S.generator (Subtype.ext (S.generatorPow_zero w hm).symm)
  | succ m ihm =>
    have hw1 : w ∈ S.generator.domain := LinearPMap.domainPow_succ_le_domain S.generator m hm
    have hAw : S.generator ⟨w, hw1⟩ ∈ S.generator.domainPow m := LinearPMap.apply_mem_domainPow hm
    have hdom' : S.generatorPow m (S.generator ⟨w, hw1⟩) hAw ∈ S.generator.domain := by
      simpa only [S.generatorPow_succ] using hdom
    obtain ⟨hAw_succ, heq'⟩ := ihm (S.generator ⟨w, hw1⟩) hAw hdom'
    refine ⟨LinearPMap.mem_domainPow_succ.mpr ⟨hw1, hAw_succ⟩, ?_⟩
    rw [S.generatorPow_succ]
    exact heq'.trans (congrArg S.generator (Subtype.ext (S.generatorPow_succ m w hm).symm))

private lemma iteratedDeriv_realOperator_eq_generatorPow_of_contDiffOn
    {S : StronglyContinuousSemigroup X}
    (hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ S.realOperator t) (Set.Ioi 0))
    (n : ℕ) {t : ℝ} (ht : 0 < t) (z : X) :
    ∃ hmem : S.realOperator t z ∈ S.generator.domainPow n,
      S.generatorPow n (S.realOperator t z) hmem =
        iteratedDeriv n (fun u : ℝ ↦ S.realOperator u) t z := by
  induction n generalizing t z with
  | zero =>
    exact ⟨by rw [LinearPMap.domainPow_zero]; trivial,
      by rw [S.generatorPow_zero, iteratedDeriv_zero]⟩
  | succ n ih =>
    obtain ⟨hmem_n, heq_n⟩ := ih ht z
    set y : X := S.generatorPow n (S.realOperator t z) hmem_n
    have hcd_n : DifferentiableAt ℝ (iteratedDeriv n (fun u : ℝ ↦ S.realOperator u)) t := by
      have hdiff_on := hcd.differentiableOn_iteratedDerivWithin
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)) isOpen_Ioi.uniqueDiffOn
      exact ((hdiff_on t ht).congr
        (fun u hu ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hu).symm)
        (iteratedDerivWithin_of_isOpen isOpen_Ioi ht).symm).differentiableAt
        (isOpen_Ioi.mem_nhds ht)
    have hlim : Tendsto (fun h : ℝ ↦ (1 / h) • (S.realOperator h y - y)) (𝓝[>] 0)
        (𝓝 (iteratedDeriv (n + 1) (fun u : ℝ ↦ S.realOperator u) t z)) := by
      have hderiv_ev : (fun h : ℝ ↦ (1 / h) • (S.realOperator h y - y)) =ᶠ[𝓝[>] 0]
          fun h : ℝ ↦ h⁻¹ • (iteratedDeriv n (fun u : ℝ ↦ S.realOperator u) (t + h) z -
            iteratedDeriv n (fun u : ℝ ↦ S.realOperator u) t z) := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        obtain ⟨hmem_th, heq_th⟩ := ih (add_pos ht hh) z
        have hcomm : S.realOperator h y = S.generatorPow n (S.realOperator (t + h) z) hmem_th := by
          dsimp only [y]
          rw [S.generatorPow_realOperator_comm]
          refine S.generatorPow_congr ?_
          rw [← ContinuousLinearMap.comp_apply, ← S.realOperator_add h t hh.le ht.le, add_comm]
        rw [one_div, hcomm, heq_th, heq_n]
      refine Tendsto.congr' hderiv_ev.symm ?_
      have hslope : Tendsto (fun h : ℝ ↦
            h⁻¹ • (iteratedDeriv n (fun u : ℝ ↦ S.realOperator u) (t + h) -
              iteratedDeriv n (fun u : ℝ ↦ S.realOperator u) t))
          (𝓝[≠] 0) (𝓝 (iteratedDeriv (n + 1) (fun u : ℝ ↦ S.realOperator u) t)) := by
        rw [iteratedDeriv_succ]
        exact hasDerivAt_iff_tendsto_slope_zero.mp hcd_n.hasDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, map_smul, map_sub] using
        (ContinuousLinearMap.apply ℝ X z).continuous.continuousAt.tendsto.comp
          (hslope.mono_left (nhdsWithin_mono 0 fun h (hh : h ∈ Set.Ioi 0) ↦ (mem_Ioi.mp hh).ne'))
    have hy_dom : y ∈ S.domain := (S.mem_domain_iff_tendsto y).mpr ⟨_, hlim⟩
    have hy_gdom : y ∈ S.generator.domain := by rwa [S.generator_domain]
    obtain ⟨hmem_succ, heq_succ⟩ :=
      generatorPow_succ_of_mem_domain n (S.realOperator t z) hmem_n hy_gdom
    exact ⟨hmem_succ, heq_succ.trans (S.generator_eq_of_tendsto hy_dom hlim)⟩

/-- **Equivalence with the operator-norm $C^\infty$ Gevrey derivative criterion**: for `δ > 0`,
`S.IsGevreySemigroupOfOrder δ` holds if and only if `t ↦ S.realOperator t` is `ContDiffOn ℝ ⊤`
on `(0, ∞)` and satisfies the local Gevrey derivative estimates
`‖iteratedDeriv n (fun u ↦ S.realOperator u) t‖ ≤ C * R ^ n * (n!) ^ δ`
on every `[a, b] ⊂ (0, ∞)`. -/
theorem isGevreySemigroupOfOrder_iff_contDiffOn [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {δ : ℝ} (hδ : 0 < δ) :
    S.IsGevreySemigroupOfOrder δ ↔
      ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ S.realOperator t) (Set.Ioi 0) ∧
        ∀ {a b : ℝ}, 0 < a → a ≤ b → ∃ C > 0, ∃ R > 0, ∀ (n : ℕ) (t : ℝ), t ∈ Icc a b →
          ‖iteratedDeriv n (fun u : ℝ ↦ S.realOperator u) t‖ ≤
            C * R ^ n * (n.factorial : ℝ) ^ δ := by
  constructor
  · intro hS
    refine ⟨S.contDiffOn_Ioi_realOperator_clm hS, fun ha hab ↦ ?_⟩
    obtain ⟨C, hC, R, hR, hbd⟩ := norm_gevreyGenOp_le_on hS ha hab
    exact ⟨C, hC, R, hR, fun n t ht ↦ by
      rw [iteratedDeriv_realOperator_eq_gevreyGenOp hS n (lt_of_lt_of_le ha ht.1)]
      exact hbd n t ht⟩
  · rintro ⟨hcd, hbd⟩
    refine ⟨hδ, fun t n z ht ↦
        (iteratedDeriv_realOperator_eq_generatorPow_of_contDiffOn hcd n ht z).1,
      fun ha hab ↦ ?_⟩
    obtain ⟨C, hC, R, hR, hbd'⟩ := hbd ha hab
    refine ⟨C, hC, R, hR, fun n t ht z hmem ↦ ?_⟩
    obtain ⟨hmem', heq⟩ :=
      iteratedDeriv_realOperator_eq_generatorPow_of_contDiffOn hcd n (lt_of_lt_of_le ha ht.1) z
    rw [S.generatorPow_congr_mem hmem hmem', heq]
    exact ((iteratedDeriv n (fun u : ℝ ↦ S.realOperator u) t).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hbd' n t ht) (norm_nonneg z))

end OperatorNormSmoothness

/-! ### 2. Complex Operator-Norm Smoothness Counterparts -/

section ComplexOperatorNormSmoothness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma mem_complexGenerator_domainPow_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (n : ℕ) (x : X) :
    x ∈ (S.complexGenerator hS).domainPow n ↔ x ∈ S.generator.domainPow n := by
  induction n generalizing x with
  | zero => simp [LinearPMap.domainPow_zero]
  | succ n ih =>
    rw [LinearPMap.mem_domainPow_succ, LinearPMap.mem_domainPow_succ]
    refine ⟨fun ⟨hx, hAx⟩ ↦ ?_, fun ⟨hx, hAx⟩ ↦ ?_⟩
    · have hxR : x ∈ S.generator.domain := by
        rwa [S.generator_domain, ← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
      exact ⟨hxR, (ih _).mp (by simpa only [S.complexGenerator_apply hS ⟨x, hx⟩] using hAx)⟩
    · have hxC : x ∈ (S.complexGenerator hS).domain := by
        rwa [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.generator_domain]
      exact ⟨hxC, (ih _).mpr (by simpa only [S.complexGenerator_apply hS ⟨x, hxC⟩] using hAx)⟩

private lemma generatorPow_smul_complex (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (n : ℕ) (c : ℂ) (x : X) (hx : x ∈ S.generator.domainPow n)
    (hcx : c • x ∈ S.generator.domainPow n :=
      (mem_complexGenerator_domainPow_iff S hS n (c • x)).mp
        (((S.complexGenerator hS).domainPow n).smul_mem c
          ((mem_complexGenerator_domainPow_iff S hS n x).mpr hx))) :
    S.generatorPow n (c • x) hcx = c • S.generatorPow n x hx := by
  induction n generalizing x with
  | zero => simp [S.generatorPow_zero]
  | succ n ih =>
    have hxC : x ∈ (S.complexGenerator hS).domain := by
      rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.generator_domain]
      exact LinearPMap.domainPow_succ_le_domain S.generator n hx
    have hsmul_gen :
        S.generator ⟨c • x, LinearPMap.domainPow_succ_le_domain S.generator n hcx⟩ =
          c • S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator n hx⟩ := by
      have h1 : (⟨c • x, (S.complexGenerator hS).domain.smul_mem c hxC⟩ :
          (S.complexGenerator hS).domain) = c • ⟨x, hxC⟩ := Subtype.ext rfl
      have h2 := (S.complexGenerator hS).map_smul c ⟨x, hxC⟩
      rw [← h1] at h2
      simpa only [S.complexGenerator_apply hS] using h2
    rw [S.generatorPow_succ, S.generatorPow_succ]
    have hmem_cAx := (mem_complexGenerator_domainPow_iff S hS n _).mp
      (((S.complexGenerator hS).domainPow n).smul_mem c
        ((mem_complexGenerator_domainPow_iff S hS n _).mpr (LinearPMap.apply_mem_domainPow hx)))
    exact (S.generatorPow_congr (hy := hmem_cAx) hsmul_gen).trans
      (ih _ (LinearPMap.apply_mem_domainPow hx) hmem_cAx)

private def gevreyGenOpℂ (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {δ : ℝ}
    (hG : S.IsGevreySemigroupOfOrder δ) (n : ℕ) (t : ℝ) : X →L[ℂ] X where
  toFun := gevreyGenOp S hG n t
  map_add' := (gevreyGenOp S hG n t).map_add
  map_smul' := fun c z ↦ by
    rw [RingHom.id_apply]
    by_cases ht : 0 < t
    · rw [gevreyGenOp_apply hG n ht, gevreyGenOp_apply hG n ht]
      have hmem_c := (mem_complexGenerator_domainPow_iff S hS n (c • S.realOperator t z)).mp
        (((S.complexGenerator hS).domainPow n).smul_mem c
          ((mem_complexGenerator_domainPow_iff S hS n (S.realOperator t z)).mpr
            (hG.2.1 t n z ht)))
      rw [← generatorPow_smul_complex S hS n c (S.realOperator t z) (hG.2.1 t n z ht) hmem_c]
      exact S.generatorPow_congr (hS.realOperator_map_smul t c z)
    · simp only [gevreyGenOp, dite_eq_right ht, zero_apply, smul_zero]
  cont := (gevreyGenOp S hG n t).continuous

private lemma gevreyGenOpℂ_zero (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {δ : ℝ} (hG : S.IsGevreySemigroupOfOrder δ) {t : ℝ} (ht : 0 < t) :
    gevreyGenOpℂ S hS hG 0 t = S.complexLinearOperator hS t.toNNReal :=
  ContinuousLinearMap.ext fun z ↦ by
    change gevreyGenOp S hG 0 t z = S.complexLinearOperator hS t.toNNReal z
    rw [gevreyGenOp_zero hG ht, S.complexLinearOperator_apply hS, ← S.realOperator_def]

private lemma hasDerivAt_gevreyGenOpℂ [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {δ : ℝ} (hG : S.IsGevreySemigroupOfOrder δ) (n : ℕ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (gevreyGenOpℂ S hS hG n) (gevreyGenOpℂ S hS hG (n + 1) t) t := by
  have hd := hasDerivAt_gevreyGenOp hG n ht
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd ⊢
  intro c hc
  filter_upwards [hd hc] with h hh
  have hnorm : ‖gevreyGenOpℂ S hS hG n (t + h) - gevreyGenOpℂ S hS hG n t -
      h • gevreyGenOpℂ S hS hG (n + 1) t‖ =
      ‖gevreyGenOp S hG n (t + h) - gevreyGenOp S hG n t - h • gevreyGenOp S hG (n + 1) t‖ := by
    rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]; rfl
  rwa [hnorm]

/-- **Complex operator-norm $C^\infty$ smoothness**: if `S` is complex linear and
`S.IsGevreySemigroupOfOrder δ`, then `t ↦ S.complexLinearOperator hS t.toNNReal` is infinitely
differentiable (`ContDiffOn ℝ (⊤ : ℕ∞)`) on `(0, ∞)` in `X →L[ℂ] X`. -/
theorem contDiffOn_Ioi_complexLinearOperator [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {δ : ℝ}
    (hG : S.IsGevreySemigroupOfOrder δ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ S.complexLinearOperator hS t.toNNReal) (Set.Ioi 0) :=
  (contDiffOn_Ioi_of_step (gevreyGenOpℂ S hS hG)
    (hasDerivAt_gevreyGenOpℂ S hS hG)).1.congr fun _ ht ↦
      (gevreyGenOpℂ_zero S hS hG (mem_Ioi.mp ht)).symm

/-- **Complex operator-norm Gevrey derivative estimate**: if `S` is complex linear and
`S.IsGevreySemigroupOfOrder δ`, then for every `s > δ`, compact `K ⊂ (0, ∞)`, and `μ > 0`,
there exists `C > 0` such that
`‖iteratedDeriv n (fun u ↦ S.complexLinearOperator hS u.toNNReal) t‖ ≤ C * μ ^ n * (n!) ^ s`
for all `t ∈ K` and `n : ℕ`. -/
theorem norm_iteratedDeriv_complexLinearOperator_le [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {δ s : ℝ}
    (hG : S.IsGevreySemigroupOfOrder δ) (hδs : δ < s) {K : Set ℝ}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Set.Ioi 0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ C > 0, ∀ t ∈ K, ∀ n : ℕ,
      ‖iteratedDeriv n (fun u ↦ S.complexLinearOperator hS u.toNNReal) t‖ ≤
        C * μ ^ n * (n.factorial : ℝ) ^ s := by
  obtain ⟨C, hC, hbd⟩ := S.norm_iteratedDeriv_realOperator_le hG hδs hK_comp hK_sub hμ
  refine ⟨C, hC, fun t ht n ↦ ?_⟩
  have ht_pos : 0 < t := mem_Ioi.mp (hK_sub ht)
  have hev : (fun u : ℝ ↦ S.complexLinearOperator hS u.toNNReal) =ᶠ[𝓝 t]
      gevreyGenOpℂ S hS hG 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with u hu
    exact (gevreyGenOpℂ_zero S hS hG hu).symm
  rw [hev.iteratedDeriv_eq,
    (contDiffOn_Ioi_of_step (gevreyGenOpℂ S hS hG) (hasDerivAt_gevreyGenOpℂ S hS hG)).2 n ht_pos,
    ← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]
  change ‖gevreyGenOp S hG n t‖ ≤ _
  rw [← iteratedDeriv_realOperator_eq_gevreyGenOp hG n ht_pos]
  exact hbd t ht n

end ComplexOperatorNormSmoothness

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
