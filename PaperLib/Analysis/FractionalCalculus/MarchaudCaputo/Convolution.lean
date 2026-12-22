module

public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Equivalence
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Mittag-Leffler Fractional Differential Equations and Forced Convolutions

Develops the Caputo and Marchaud–Caputo fractional derivatives of the Mittag-Leffler fundamental
solution $t \mapsto E_\alpha(A t^\alpha)$ and the inhomogeneous Mittag-Leffler convolution operator
$$\bigl(\mathcal{K}_{\alpha, A} \eta\bigr)(t) =
  \int_{(0, t)} (t - s)^{\alpha - 1} E_{\alpha, \alpha}\bigl(A(t - s)^\alpha\bigr) \eta(s)\,
  \mathrm{d}s$$
governing linear fractional differential equations $D_{0^+, \mathrm{MC}}^\alpha V(t) = A V(t) +
\eta(t)$ with rough Hölder forcing $\eta$:

1. **Homogeneous Mittag-Leffler eigenfunction derivatives**: for $\mu < 1$, $\alpha > 0$,
   $A \in \mathbb{R}$, and $t > 0$, both `caputoDeriv μ 0` and `marchaudCaputoDeriv μ 0` map
   $s \mapsto E_\alpha(A s^\alpha)$ to $A t^{\alpha - \mu} E_{\alpha, \alpha + 1 - \mu}(A t^\alpha)$
   (reducing to $A E_\alpha(A t^\alpha)$ when $\mu = \alpha$).
2. **Dissipative supremum bounds and horizon-independent Hölder preservation ($A < 0$)**: when
   $0 < \alpha \le 1$, $A < 0$, and $\eta$ is continuous and bounded by $M \ge 0$ on $[0, t]$,
   `|(mittagLefflerConv α A η)(t)| ≤ (1 / (-A)) * M`; when $0 < \alpha < 1$, $A < 0$, $\gamma > 0$,
   $\eta(0) = 0$, and `HolderOnWith C γ η (Set.Icc 0 T)`, `mittagLefflerConv α A η` satisfies
   `|(mittagLefflerConv α A η)(t)| ≤ (1 / (-A)) * C * t ^ γ` on $[0, T]$ and is $\gamma$-Hölder on
   $[0, T]$ with constant `(2 / (-A)).toNNReal * C` independent of $T$.
3. **Marchaud–Caputo variation-of-constants on Hölder forcing**: for any $A \in \mathbb{R}$,
   $0 < \alpha < \gamma \le 1$, and `HolderOnWith C γ η (Set.Icc 0 T)`, the forced convolution
   satisfies `marchaudCaputoDeriv α 0 (mittagLefflerConv α A η) t =
   A * mittagLefflerConv α A η t + η t` for every $t \in (0, T)$, yielding the complete
   inhomogeneous fractional ODE solution with initial state $v_0 \in \mathbb{R}$, complemented by
   the concrete evaluation `(mittagLefflerConv 1 (-1) (fun _ ↦ 1)) 1 = 1 - exp (-1)`.

## Main declarations

* `MeasureTheory.caputoDeriv_mittagLefflerOne_rpow`,
  `MeasureTheory.marchaudCaputoDeriv_mittagLefflerOne_rpow`: Caputo and Marchaud–Caputo derivatives
  of $s \mapsto E_\alpha(A s^\alpha)$ for $\mu < 1$, $\alpha > 0$, and $t > 0$.
* `MeasureTheory.mittagLefflerConv`, `MeasureTheory.mittagLefflerConv_const_mul`,
  `MeasureTheory.mittagLefflerConv_add`: Mittag-Leffler forced convolution operator and algebraic
  linearity API.
* `MeasureTheory.abs_mittagLefflerConv_le_of_neg_of_bdd`,
  `MeasureTheory.abs_mittagLefflerConv_le_of_neg_of_holderOnWith`,
  `MeasureTheory.holderOnWith_mittagLefflerConv_of_neg`: uniform supremum bounds and
  horizon-independent $\gamma$-Hölder preservation for $A < 0$.
* `MeasureTheory.marchaudCaputoDeriv_mittagLefflerConv`,
  `MeasureTheory.marchaudCaputoDeriv_mittagLeffler_add_conv`: variation-of-constants solution of the
  linear Marchaud–Caputo fractional differential equation on $(0, T)$.
* `MeasureTheory.mittagLefflerConv_one_neg_one_const_one`: concrete exponential benchmark witness.

## References

* Pauliina Ilmonen, Milla Laurikkala, Enrica Pirozzi, Luigia Caputo, Lauri Viitasaari,
  *Parameter estimation in generalized fractional neuronal models*, arXiv:2606.09328 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Real Topology

namespace MeasureTheory

section MittagLefflerODE

private lemma integrableOn_rpow_mul_sub_rpow_Ioo {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ b * s ^ a) (Ioo 0 t) := by
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
    (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := t) ha hb)
  refine hI.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [sub_zero, abs_of_pos hs.1, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2), mul_comm]

private lemma integrableOn_sub_rpow_Ioo_pos {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1)) (Ioo a x) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp
    (by simpa [sub_self] using (h0.comp_sub_left x).symm)

private lemma integral_sub_rpow_Ioo_pos {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    (∫ t in Ioo a x, (x - t) ^ (α - 1)) = (x - a) ^ α / α := by
  rcases hax.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma exists_continuous_eqOn_Icc_abs_le {b : ℝ} {f : ℝ → ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Icc 0 b)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g f (Icc 0 b) ∧ ∃ M ≥ 0, ∀ s, |g s| ≤ M := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min b s)
  have hmem : ∀ s, clamp s ∈ Icc 0 b := fun s ↦ ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩
  have hcont : Continuous fun s ↦ f (clamp s) :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨fun s ↦ f (clamp s), hcont, fun s hs ↦ ?_, M,
    (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, hb⟩), fun s ↦ ?_⟩
  · simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  · simpa [Real.norm_eq_abs] using hM (clamp s) (hmem s)

private lemma lip_and_integrableOn_marchaud_of_hasDerivAt_half {μ t : ℝ} {f f' : ℝ → ℝ}
    (hμ1 : μ < 1) (ht : 0 < t) (hf_cont : ContinuousOn f (Icc 0 t))
    (hf_der : ∀ x ∈ Icc (t / 2) t, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc (t / 2) t)) :
    (∃ L ≥ 0, ∀ s ∈ Ico (t - t / 2) t, ‖f t - f s‖ ≤ L * (t - s)) ∧
      IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) • (f t - f s)) (Ioo 0 t) := by
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont
  let L : ℝ := max L₀ 0
  have hf_lip : ∀ s ∈ Ico (t - t / 2) t, ‖f t - f s‖ ≤ L * (t - s) := fun s hs ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := L)
      (f := f) (s := Icc (t / 2) t) (fun x hx ↦ (hf_der x hx).differentiableAt)
      (fun x hx ↦ by rw [(hf_der x hx).deriv]; exact (hL₀ x hx).trans (le_max_left L₀ 0))
      (convex_Icc (t / 2) t) ⟨by linarith [hs.1], hs.2.le⟩ ⟨by linarith, le_rfl⟩
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)] at hmvt
  refine ⟨⟨L, le_max_right L₀ 0, hf_lip⟩, ?_⟩
  have hmid_lt : t / 2 < t := half_lt_self ht
  rw [(Ioo_union_Ico_eq_Ioo (half_pos ht) hmid_lt.le).symm]
  refine IntegrableOn.union ?_ ?_
  · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    refine (ContinuousOn.rpow_const
      ((continuousOn_const (s := Icc 0 (t / 2))).sub continuousOn_id) fun s hs ↦ Or.inl ?_).smul
      (continuousOn_const.sub (hf_cont.mono (Icc_subset_Icc_right hmid_lt.le)))
    change t - s ≠ 0; linarith [hs.2]
  · have hdom : IntegrableOn (fun s : ℝ ↦ L * (t - s) ^ (-μ)) (Ico (t / 2) t) := by
      have h0 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-μ)) (Ioo (t / 2) t) := by
        simpa [show (1 - μ) - 1 = -μ by ring] using
          integrableOn_sub_rpow_Ioo_pos (sub_pos.mpr hμ1) hmid_lt.le
      exact ((integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm).mpr h0).const_mul L
    have hIoo_m : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-1 - μ) • (f t - f s))
        (volume.restrict (Ioo (t / 2) t)) :=
      (((ContinuousOn.rpow_const ((continuousOn_const (s := Ioo (t / 2) t)).sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')).smul
        (continuousOn_const.sub (hf_cont.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩)))
        |>.aestronglyMeasurable measurableSet_Ioo)
    refine hdom.mono' (hIoo_m.mono_measure (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts _)]
    calc (t - s) ^ (-1 - μ) * ‖f t - f s‖
        ≤ (t - s) ^ (-1 - μ) * (L * (t - s)) :=
          mul_le_mul_of_nonneg_left (hf_lip s ⟨by linarith [hs.1], hs.2⟩)
            (Real.rpow_nonneg hts.le _)
      _ = L * ((t - s) ^ (-1 - μ) * (t - s) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = L * (t - s) ^ (-μ) := by rw [← Real.rpow_add hts]; congr 2; ring

private lemma lip_and_integrableOn_marchaud_mittagLefflerOne_rpow {μ α A t : ℝ}
    (hμ1 : μ < 1) (hα : 0 < α) (ht : 0 < t) :
    ContinuousOn (fun s ↦ Real.mittagLefflerOne α (A * s ^ α)) (Icc 0 t) ∧
      (∃ L ≥ 0, ∀ s ∈ Ico (t - t / 2) t,
        ‖Real.mittagLefflerOne α (A * t ^ α) - Real.mittagLefflerOne α (A * s ^ α)‖ ≤
          L * (t - s)) ∧
      IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) •
        (Real.mittagLefflerOne α (A * t ^ α) - Real.mittagLefflerOne α (A * s ^ α))) (Ioo 0 t) := by
  have hcont : ContinuousOn (fun s ↦ Real.mittagLefflerOne α (A * s ^ α)) (Icc 0 t) :=
    (Real.contDiff_mittagLefflerOne hα).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le))
  have hder : ∀ x ∈ Icc (t / 2) t, HasDerivAt (fun s ↦ Real.mittagLefflerOne α (A * s ^ α))
      (A * x ^ (α - 1) * Real.mittagLeffler α α (A * x ^ α)) x := fun x hx ↦
    Real.hasDerivAt_mittagLefflerOne_mul_rpow hα A (by linarith [hx.1])
  have hder_cont : ContinuousOn
      (fun x ↦ A * x ^ (α - 1) * Real.mittagLeffler α α (A * x ^ α)) (Icc (t / 2) t) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id (s := Icc (t / 2) t))
      fun x hx ↦ Or.inl (by change x ≠ 0; linarith [hx.1]))).mul
      ((Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le)))
  exact ⟨hcont, lip_and_integrableOn_marchaud_of_hasDerivAt_half hμ1 ht hcont hder hder_cont⟩

/-- Caputo fractional derivative of the Mittag-Leffler solution: for $\mu < 1$, $\alpha > 0$,
$A \in \mathbb{R}$, and $t > 0$,
$${}^C D_{0^+}^\mu \bigl(s \mapsto E_\alpha(A s^\alpha)\bigr)(t) =
  A t^{\alpha - \mu} E_{\alpha, \alpha + 1 - \mu}(A t^\alpha).$$ -/
theorem caputoDeriv_mittagLefflerOne_rpow {μ α : ℝ} (hμ1 : μ < 1)
    (hα : 0 < α) (A : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv μ 0 (fun s ↦ Real.mittagLefflerOne α (A * s ^ α)) t =
      A * t ^ (α - μ) * Real.mittagLeffler α (α + 1 - μ) (A * t ^ α) := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr fun s hs ↦
    (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα A hs.1).deriv, riemannLiouvilleIntegral_def]
  have hG1μ : 0 < Real.Gamma (1 - μ) := Real.Gamma_pos_of_pos (sub_pos.mpr hμ1)
  let F : ℕ → ℝ → ℝ := fun n s ↦
    ((t - s) ^ ((1 - μ) - 1) / Real.Gamma (1 - μ)) *
      (A * s ^ (α - 1) * ((A * s ^ α) ^ n / Real.Gamma (α * n + α)))
  have hterm_eq : ∀ (n : ℕ) (s : ℝ), s ∈ Ioo 0 t →
      F n s = (A ^ (n + 1) / (Real.Gamma (1 - μ) * Real.Gamma (α * (n : ℝ) + α))) *
        ((t - s) ^ ((1 - μ) - 1) * s ^ (α * (n : ℝ) + α - 1)) := fun n s hs ↦ by
    dsimp only [F]
    have hpow : s ^ (α - 1) * (s ^ α) ^ n = s ^ (α * (n : ℝ) + α - 1) := by
      rw [← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.1.le, ← Real.rpow_add hs.1]
      congr 1; ring
    rw [mul_pow, show (t - s) ^ ((1 - μ) - 1) / Real.Gamma (1 - μ) *
        (A * s ^ (α - 1) * (A ^ n * (s ^ α) ^ n / Real.Gamma (α * (n : ℝ) + α))) =
        ((A * A ^ n) / (Real.Gamma (1 - μ) * Real.Gamma (α * (n : ℝ) + α))) *
          ((t - s) ^ ((1 - μ) - 1) * (s ^ (α - 1) * (s ^ α) ^ n)) by ring, pow_succ', hpow]
  have hbeta_eval : ∀ n : ℕ,
      (∫ s in Ioo 0 t, (t - s) ^ ((1 - μ) - 1) * s ^ (α * (n : ℝ) + α - 1)) =
        Real.Gamma (1 - μ) *
          (Real.Gamma (α * (n : ℝ) + α) / Real.Gamma (α * (n : ℝ) + (α + 1 - μ)) *
            (t ^ (α - μ) * (t ^ α) ^ n)) := fun n ↦ by
    have hr := riemannLiouvilleIntegral_sub_rpow (α := 1 - μ) (β := α * (n : ℝ) + α - 1)
      (a := 0) (x := t) (sub_pos.mpr hμ1)
      (by linarith [show 0 < α * (n : ℝ) + α by positivity]) ht
    rw [riemannLiouvilleIntegral_def, sub_zero,
      show α * (n : ℝ) + α - 1 + 1 = α * (n : ℝ) + α by ring,
      show (1 - μ) + (α * (n : ℝ) + α - 1) + 1 = α * (n : ℝ) + (α + 1 - μ) by ring,
      show (1 - μ) + (α * (n : ℝ) + α - 1) = α * (n : ℝ) + α + (1 - μ) - 1 by ring] at hr
    simp only [sub_zero, smul_eq_mul] at hr
    have ht_pow : t ^ (α * (n : ℝ) + α + (1 - μ) - 1) = t ^ (α - μ) * (t ^ α) ^ n := by
      rw [← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1; ring
    have hr' : (Real.Gamma (1 - μ))⁻¹ *
        ∫ s in Ioo 0 t, (t - s) ^ ((1 - μ) - 1) * s ^ (α * (n : ℝ) + α - 1) =
        Real.Gamma (α * (n : ℝ) + α) / Real.Gamma (α * (n : ℝ) + (α + 1 - μ)) *
          (t ^ (α - μ) * (t ^ α) ^ n) := by
      rw [← integral_const_mul, ← ht_pow, ← hr]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [div_eq_inv_mul, mul_assoc]
    calc ∫ s in Ioo 0 t, (t - s) ^ ((1 - μ) - 1) * s ^ (α * (n : ℝ) + α - 1)
        = Real.Gamma (1 - μ) * ((Real.Gamma (1 - μ))⁻¹ *
            ∫ s in Ioo 0 t, (t - s) ^ ((1 - μ) - 1) * s ^ (α * (n : ℝ) + α - 1)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hG1μ.ne', one_mul]
      _ = _ := by rw [hr']
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 t) := fun n ↦ by
    have h0 := integrableOn_rpow_mul_sub_rpow_Ioo
      (a := α * (n : ℝ) + α - 1) (b := (1 - μ) - 1)
      (by linarith [show 0 < α * (n : ℝ) + α by positivity]) (by linarith) ht
    exact IntegrableOn.congr_fun
      (h0.const_mul (A ^ (n + 1) / (Real.Gamma (1 - μ) * Real.Gamma (α * (n : ℝ) + α))))
      (fun s hs ↦ (hterm_eq n s hs).symm) measurableSet_Ioo
  have hF_int_eval : ∀ n : ℕ, (∫ s in Ioo 0 t, F n s) =
      A * t ^ (α - μ) * ((A * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (α + 1 - μ))) := fun n ↦ by
    have hG_αn : Real.Gamma (α * (n : ℝ) + α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [setIntegral_congr_fun measurableSet_Ioo (hterm_eq n), integral_const_mul,
      hbeta_eval n, mul_pow, pow_succ']
    field_simp [hG1μ.ne', hG_αn]
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Ioo 0 t, ‖F n s‖ := by
    refine ((Real.hasSum_mittagLeffler hα (α + 1 - μ) (|A| * t ^ α)).summable.mul_left
      (|A| * t ^ (α - μ))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hcongr_norm : (∫ s in Ioo 0 t, ‖F n s‖) =
        (|A| ^ (n + 1) / (Real.Gamma (1 - μ) * Real.Gamma (α * (n : ℝ) + α))) *
          ∫ s in Ioo 0 t, (t - s) ^ ((1 - μ) - 1) * s ^ (α * (n : ℝ) + α - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hterm_eq n s hs, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos (mul_pos hG1μ (Real.Gamma_pos_of_pos (by positivity))),
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
          (Real.rpow_nonneg hs.1.le _))]
    have hG_αn : Real.Gamma (α * (n : ℝ) + α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [hcongr_norm, hbeta_eval n, mul_pow, pow_succ']
    field_simp [hG1μ.ne', hG_αn]; exact le_rfl
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hint_eq : (∫ s in Ioo 0 t, ((t - s) ^ ((1 - μ) - 1) / Real.Gamma (1 - μ)) •
        (A * s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α))) =
      ∫ s in Ioo 0 t, ∑' n : ℕ, F n s :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      dsimp only [F]
      rw [smul_eq_mul, ← (Real.hasSum_mittagLeffler hα α (A * s ^ α)).tsum_eq,
        ← tsum_mul_left, ← tsum_mul_left]
  exact hint_eq ▸ htsum.unique
    (((Real.hasSum_mittagLeffler hα (α + 1 - μ) (A * t ^ α)).mul_left
      (A * t ^ (α - μ))).congr_fun hF_int_eval)

private lemma integrableOn_sub_rpow_mul_rpow_mittagLeffler {μ α A t : ℝ}
    (hμ1 : μ < 1) (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn
      (fun s : ℝ ↦ (t - s) ^ (-μ) * (s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)))
      (Ioo 0 t) := by
  have hcont_ml : ContinuousOn (fun s ↦ Real.mittagLeffler α α (A * s ^ α)) (Icc 0 t) :=
    (Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_ml
  have hbase : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-μ) * s ^ (α - 1)) (Ioo 0 t) :=
    integrableOn_rpow_mul_sub_rpow_Ioo (by linarith) (by linarith) ht
  have hmeas : Measurable fun s : ℝ ↦
      (t - s) ^ (-μ) * (s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)) :=
    ((measurable_const.sub measurable_id).pow_const _).mul ((measurable_id.pow_const _).mul
      ((Real.contDiff_mittagLeffler hα α).continuous.measurable.comp
        (measurable_const.mul (measurable_id.pow_const _))))
  refine (hbase.const_mul (max M 0)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hts _),
    abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
  calc (t - s) ^ (-μ) * (s ^ (α - 1) * |Real.mittagLeffler α α (A * s ^ α)|)
      ≤ (t - s) ^ (-μ) * (s ^ (α - 1) * max M 0) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
            (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg hts.le _)
    _ = max M 0 * ((t - s) ^ (-μ) * s ^ (α - 1)) := by ring

/-- Marchaud–Caputo fractional derivative of the Mittag-Leffler solution: for $\mu < 1$,
$\alpha > 0$, $A \in \mathbb{R}$, and $t > 0$,
$$D_{0^+, \mathrm{MC}}^\mu \bigl(s \mapsto E_\alpha(A s^\alpha)\bigr)(t) =
  A t^{\alpha - \mu} E_{\alpha, \alpha + 1 - \mu}(A t^\alpha).$$ -/
theorem marchaudCaputoDeriv_mittagLefflerOne_rpow {μ α : ℝ} (hμ1 : μ < 1)
    (hα : 0 < α) (A : ℝ) {t : ℝ} (ht : 0 < t) :
    marchaudCaputoDeriv μ 0 (fun s ↦ Real.mittagLefflerOne α (A * s ^ α)) t =
      A * t ^ (α - μ) * Real.mittagLeffler α (α + 1 - μ) (A * t ^ α) := by
  rw [← caputoDeriv_mittagLefflerOne_rpow hμ1 hα A ht]
  obtain ⟨hcont, ⟨L, -, hf_lip⟩, -⟩ :=
    lip_and_integrableOn_marchaud_mittagLefflerOne_rpow (A := A) hμ1 hα ht
  have hdiff : ∀ s ∈ Ioo 0 t, HasDerivAt (fun x ↦ Real.mittagLefflerOne α (A * x ^ α))
      (deriv (fun x ↦ Real.mittagLefflerOne α (A * x ^ α)) s) s := fun s hs ↦ by
    have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα A hs.1
    exact hd.deriv ▸ hd
  have hf_int : IntegrableOn (fun s ↦ (t - s) ^ (-μ) •
      deriv (fun x ↦ Real.mittagLefflerOne α (A * x ^ α)) s) (Ioo 0 t) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_sub_rpow_mul_rpow_mittagLeffler (A := A) hμ1 hα ht).const_mul A)
      (fun s hs ↦ ?_) measurableSet_Ioo
    rw [(Real.hasDerivAt_mittagLefflerOne_mul_rpow hα A hs.1).deriv, smul_eq_mul]; ring
  exact marchaudCaputoDeriv_eq_caputoDeriv_of_hasDerivAt hμ1 ht (half_pos ht)
    hcont hdiff hf_int hf_lip

/-- Mittag-Leffler fractional ODE forced convolution on `[0, ∞)`:
`(mittagLefflerConv α A η)(t) = ∫ s in Ioo 0 t, (t - s)^(α - 1) * E_{α, α}(A (t - s)^α) * η s`. -/
noncomputable def mittagLefflerConv (α A : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (A * (t - s) ^ α) * η s

/-- Definitional unfolding of `MeasureTheory.mittagLefflerConv`. -/
lemma mittagLefflerConv_def (α A : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    mittagLefflerConv α A η t =
      ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (A * (t - s) ^ α) * η s := rfl

/-- Vanishing of `mittagLefflerConv` on `(-∞, 0]`. -/
@[grind =] theorem mittagLefflerConv_of_le {α A : ℝ} (η : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    mittagLefflerConv α A η t = 0 := by
  simp [mittagLefflerConv_def, Ioo_eq_empty_of_le ht]

@[simp, grind =] theorem mittagLefflerConv_zero_time (α A : ℝ) (η : ℝ → ℝ) :
    mittagLefflerConv α A η 0 = 0 := mittagLefflerConv_of_le η le_rfl

@[simp, grind =] theorem mittagLefflerConv_zero_fun (α A t : ℝ) :
    mittagLefflerConv α A 0 t = 0 := by simp [mittagLefflerConv_def]

/-- Change-of-variables representation of `mittagLefflerConv`:
`mittagLefflerConv α A η t = ∫ s in Ioo 0 t, s^(α - 1) * E_{α, α}(A s^α) * η (t - s)`. -/
theorem mittagLefflerConv_eq_reverse {α A t : ℝ} (η : ℝ → ℝ) :
    mittagLefflerConv α A η t =
      ∫ s in Ioo 0 t, s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α) * η (t - s) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [Ioo_eq_empty_of_le ht, mittagLefflerConv_of_le η ht]
  · rw [mittagLefflerConv_def, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le]
    have h := intervalIntegral.integral_comp_sub_left
      (fun u ↦ u ^ (α - 1) * Real.mittagLeffler α α (A * u ^ α) * η (t - u)) t (a := 0) (b := t)
    simpa [sub_zero, sub_self] using h

private lemma integrableOn_rpow_mul_mittagLeffler_Ioo {α t : ℝ} (A : ℝ) (hα : 0 < α)
    (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)) (Ioo 0 t) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · simpa using integrableOn_sub_rpow_mul_rpow_mittagLeffler (μ := 0) (A := A) zero_lt_one hα hpos

private lemma integrableOn_reverse_mittagLefflerConv_integrand {α t : ℝ} (A : ℝ) {η : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) (hη : ContinuousOn η (Icc 0 t)) :
    IntegrableOn (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α) * η (t - s))
      (Ioo 0 t) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  have hK : IntegrableOn (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)) (Ioo 0 t) :=
    integrableOn_rpow_mul_mittagLeffler_Ioo A hα ht
  have hη_rev : ContinuousOn (fun s ↦ η (t - s)) (Icc 0 t) :=
    hη.comp ((continuousOn_const (s := Icc 0 t)).sub continuousOn_id) fun s hs ↦
      ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
  refine (hK.norm.const_mul (max M 0)).mono'
    (hK.aestronglyMeasurable.mul
      ((hη_rev.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hM (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans (le_max_left M 0)) (norm_nonneg _)

/-- Homogeneity of `mittagLefflerConv` under left scalar multiplication. -/
@[simp] theorem mittagLefflerConv_const_mul (α A c : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    mittagLefflerConv α A (fun s ↦ c * η s) t = c * mittagLefflerConv α A η t := by
  rw [mittagLefflerConv_def, mittagLefflerConv_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

/-- Additivity of `mittagLefflerConv` on continuous forcings on `[0, t]`. -/
theorem mittagLefflerConv_add {α A t : ℝ} {η₁ η₂ : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 ≤ t)
    (hη₁ : ContinuousOn η₁ (Icc 0 t)) (hη₂ : ContinuousOn η₂ (Icc 0 t)) :
    mittagLefflerConv α A (η₁ + η₂) t =
      mittagLefflerConv α A η₁ t + mittagLefflerConv α A η₂ t := by
  rw [mittagLefflerConv_eq_reverse, mittagLefflerConv_eq_reverse, mittagLefflerConv_eq_reverse,
    ← integral_add (integrableOn_reverse_mittagLefflerConv_integrand A hα ht hη₁)
      (integrableOn_reverse_mittagLefflerConv_integrand A hα ht hη₂)]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp only [Pi.add_apply]; ring

private lemma integral_rpow_mul_mittagLeffler_eq {α A t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)) =
      t ^ α * Real.mittagLeffler α (α + 1) (A * t ^ α) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hα.ne']
  · rcases eq_or_ne A 0 with rfl | hA
    · have hpow : (∫ s in Ioo 0 t, s ^ (α - 1)) = t ^ α / α := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpos.le,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
      have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
      simp only [zero_mul, Real.mittagLeffler_zero, integral_mul_const, hpow,
        Real.Gamma_add_one hα.ne']
      field_simp [hα.ne', hG]
    · have hcap := caputoDeriv_mittagLefflerOne_rpow (μ := 0) zero_lt_one hα A hpos
      simp only [caputoDeriv_def, sub_zero] at hcap
      have hlhs : riemannLiouvilleIntegral 1 0
          (deriv fun s : ℝ ↦ Real.mittagLefflerOne α (A * s ^ α)) t =
          A * ∫ s in Ioo 0 t, s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α) := by
        rw [riemannLiouvilleIntegral_congr fun s hs ↦
          (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα A hs.1).deriv,
          riemannLiouvilleIntegral_one, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_assoc _ _ _
      rw [hlhs, mul_assoc] at hcap
      exact mul_left_cancel₀ hA hcap

private lemma integral_rpow_mul_mittagLeffler_Ioo {α A t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    A * (∫ s in Ioo 0 t, s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)) =
      Real.mittagLefflerOne α (A * t ^ α) - 1 := by
  rw [integral_rpow_mul_mittagLeffler_eq hα ht, ← mul_assoc,
    Real.mul_mittagLeffler_add_left hα 1 (A * t ^ α), Real.Gamma_one, inv_one,
    Real.mittagLefflerOne_def]

private lemma integral_rpow_mul_mittagLeffler_Ioo_le_of_neg {α A t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hA : A < 0) (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)) ≤ 1 / (-A) := by
  have hnegA : 0 < -A := neg_pos.mpr hA
  have h1 := integral_rpow_mul_mittagLeffler_Ioo (A := A) hα0 ht
  have hml_pos : 0 < Real.mittagLefflerOne α (A * t ^ α) := by
    rw [show A * t ^ α = -((-A) * t ^ α) by ring, Real.mittagLefflerOne_def]
    exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 (mul_nonneg hnegA.le (Real.rpow_nonneg ht _))
  exact (le_div_iff₀' hnegA).mpr (by linarith)

/-- Uniform dissipative supremum bound on `mittagLefflerConv`: if $0 < \alpha \le 1$, $A < 0$,
$0 \le t$, $0 \le M$, $\eta$ is continuous on $[0, t]$, and $|\eta(s)| \le M$ on $[0, t]$, then
$|(\mathcal{K}_{\alpha, A} \eta)(t)| \le (1 / (-A)) M$. -/
theorem abs_mittagLefflerConv_le_of_neg_of_bdd {α A t M : ℝ} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hA : A < 0) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hη_cont : ContinuousOn η (Icc 0 t)) (hη_bdd : ∀ s ∈ Icc 0 t, |η s| ≤ M) :
    |mittagLefflerConv α A η t| ≤ (1 / (-A)) * M := by
  rw [mittagLefflerConv_eq_reverse]
  let K : ℝ → ℝ := fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)
  have hK_nn : ∀ s > (0 : ℝ), 0 ≤ K s := fun s hs ↦ by
    dsimp only [K]
    rw [show A * s ^ α = -((-A) * s ^ α) by ring]
    exact mul_nonneg (Real.rpow_nonneg hs.le _)
      (Real.mittagLeffler_neg_pos hα0 hα1 le_rfl
        (mul_nonneg (neg_pos.mpr hA).le (Real.rpow_nonneg hs.le _))).le
  have hf_int : IntegrableOn (fun s ↦ ‖K s * η (t - s)‖) (Ioo 0 t) :=
    (integrableOn_reverse_mittagLefflerConv_integrand A hα0 ht hη_cont).norm
  have hg_int : IntegrableOn (fun s ↦ M * K s) (Ioo 0 t) :=
    (integrableOn_rpow_mul_mittagLeffler_Ioo A hα0 ht).const_mul M
  calc |∫ s in Ioo 0 t, K s * η (t - s)|
      ≤ ∫ s in Ioo 0 t, ‖K s * η (t - s)‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioo 0 t, M * K s := by
        refine setIntegral_mono_on hf_int hg_int measurableSet_Ioo fun s hs ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn s hs.1), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hη_bdd (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) (hK_nn s hs.1)
    _ = M * ∫ s in Ioo 0 t, K s := integral_const_mul M K
    _ ≤ M * (1 / (-A)) :=
        mul_le_mul_of_nonneg_left
          (integral_rpow_mul_mittagLeffler_Ioo_le_of_neg hα0 hα1 hA ht) hM
    _ = (1 / (-A)) * M := mul_comm _ _

/-- Pointwise Hölder growth bound on `mittagLefflerConv` under dissipative drift: if
$0 < \alpha < 1$, $A < 0$, $\gamma > 0$, $\eta(0) = 0$, `HolderOnWith C γ η (Set.Icc 0 T)`, and
$t \in [0, T]$, then $|(\mathcal{K}_{\alpha, A} \eta)(t)| \le (1 / (-A)) C t^\gamma$. -/
theorem abs_mittagLefflerConv_le_of_neg_of_holderOnWith {α A T : ℝ} {C γ : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hA : A < 0) (hγ0 : 0 < (γ : ℝ))
    (hη0 : η 0 = 0) (hη : HolderOnWith C γ η (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |mittagLefflerConv α A η t| ≤ (1 / (-A)) * (C : ℝ) * t ^ (γ : ℝ) := by
  have hη_t : HolderOnWith C γ η (Icc 0 t) := hη.mono (Icc_subset_Icc_right ht.2)
  have hη_cont : ContinuousOn η (Icc 0 t) :=
    (hη_t.uniformContinuousOn (by exact_mod_cast hγ0)).continuousOn
  have hbdd : ∀ s ∈ Icc 0 t, |η s| ≤ (C : ℝ) * t ^ (γ : ℝ) := fun s hs ↦ by
    have hd := hη_t.dist_le hs ⟨le_rfl, ht.1⟩
    rw [Real.dist_eq, hη0, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.1 hs.2 γ.coe_nonneg) C.coe_nonneg)
  calc |mittagLefflerConv α A η t|
      ≤ (1 / (-A)) * ((C : ℝ) * t ^ (γ : ℝ)) :=
        abs_mittagLefflerConv_le_of_neg_of_bdd hα0 hα1.le hA ht.1
          (mul_nonneg C.coe_nonneg (Real.rpow_nonneg ht.1 _)) hη_cont hbdd
    _ = (1 / (-A)) * (C : ℝ) * t ^ (γ : ℝ) := by ring

private lemma holderOnWith_mittagLefflerConv_of_integral_norm_le
    {α A T B : ℝ} {C γ : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hB : 0 ≤ B) (hγ0 : 0 < (γ : ℝ))
    (hK_le : ∀ w ∈ Icc 0 T,
      (∫ s in Ioo 0 w, ‖s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)‖) ≤ B)
    (hη0 : η 0 = 0) (hη : HolderOnWith C γ η (Icc 0 T)) :
    HolderOnWith (Real.toNNReal (2 * B) * C) γ (mittagLefflerConv α A η) (Icc 0 T) := by
  have hη_cont : ContinuousOn η (Icc 0 T) :=
    (hη.uniformContinuousOn (by exact_mod_cast hγ0)).continuousOn
  let K : ℝ → ℝ := fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)
  have hbound_ordered : ∀ {u t : ℝ}, u ∈ Icc 0 T → t ∈ Icc 0 T → u ≤ t →
      |mittagLefflerConv α A η t - mittagLefflerConv α A η u| ≤
        (2 * B) * (C : ℝ) * (t - u) ^ (γ : ℝ) := fun {u t} hu ht hut ↦ by
    rcases hut.eq_or_lt with rfl | hlt
    · simp [Real.zero_rpow hγ0.ne']
    · have hK_int_t : IntegrableOn (fun s ↦ ‖K s‖) (Ioo 0 t) :=
        (integrableOn_rpow_mul_mittagLeffler_Ioo A hα0 ht.1).norm
      have hK_int_u : IntegrableOn (fun s ↦ ‖K s‖) (Ioo 0 u) :=
        (integrableOn_rpow_mul_mittagLeffler_Ioo A hα0 hu.1).norm
      have hint_t := integrableOn_reverse_mittagLefflerConv_integrand A hα0 ht.1
        (hη_cont.mono (Icc_subset_Icc_right ht.2))
      have hint_u := integrableOn_reverse_mittagLefflerConv_integrand A hα0 hu.1
        (hη_cont.mono (Icc_subset_Icc_right hu.2))
      rw [mittagLefflerConv_eq_reverse, mittagLefflerConv_eq_reverse]
      change |(∫ s in Ioo 0 t, K s * η (t - s)) - ∫ s in Ioo 0 u, K s * η (u - s)| ≤ _
      have hsplit_t : (∫ s in Ioo 0 t, K s * η (t - s)) =
          (∫ s in Ioo 0 u, K s * η (t - s)) + ∫ s in Ioo u t, K s * η (t - s) := by
        rcases hu.1.eq_or_lt with rfl | hu_pos
        · simp
        · have hdisj : Disjoint (Ioo 0 u) (Ico u t) :=
            disjoint_left.mpr fun s h1 h2 ↦ not_lt_of_ge h2.1 h1.2
          rw [(Ioo_union_Ico_eq_Ioo hu_pos hlt.le).symm, setIntegral_union hdisj measurableSet_Ico
            (hint_t.mono_set (Ioo_subset_Ioo_right hlt.le))
            (hint_t.mono_set (Ico_subset_Ioo_left hu_pos)), integral_Ico_eq_integral_Ioo]
      have hsub_int : (∫ s in Ioo 0 u, K s * η (t - s)) - (∫ s in Ioo 0 u, K s * η (u - s)) =
          ∫ s in Ioo 0 u, K s * (η (t - s) - η (u - s)) := by
        rw [← integral_sub (hint_t.mono_set (Ioo_subset_Ioo_right hlt.le)) hint_u]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (mul_sub _ _ _).symm
      have hdiff_eq : (∫ s in Ioo 0 t, K s * η (t - s)) - (∫ s in Ioo 0 u, K s * η (u - s)) =
          (∫ s in Ioo 0 u, K s * (η (t - s) - η (u - s))) +
            ∫ s in Ioo u t, K s * η (t - s) := by linarith [hsplit_t, hsub_int]
      have hI₁ : |∫ s in Ioo 0 u, K s * (η (t - s) - η (u - s))| ≤
          B * (C : ℝ) * (t - u) ^ (γ : ℝ) := by
        have h1 : ‖∫ s in Ioo 0 u, K s * (η (t - s) - η (u - s))‖ ≤
            ∫ s in Ioo 0 u, ((C : ℝ) * (t - u) ^ (γ : ℝ)) * ‖K s‖ := by
          refine norm_integral_le_of_norm_le (hK_int_u.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hd := hη.dist_le (x := t - s) (y := u - s)
            ⟨by linarith [hs.2, hlt], by linarith [hs.1, ht.2]⟩
            ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
          rw [Real.dist_eq, Real.dist_eq, show (t - s) - (u - s) = t - u by ring,
            abs_of_pos (sub_pos.mpr hlt)] at hd
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        rw [Real.norm_eq_abs, integral_const_mul] at h1
        exact (h1.trans (mul_le_mul_of_nonneg_left (hK_le u hu) (by positivity))).trans_eq (by ring)
      have hI₂ : |∫ s in Ioo u t, K s * η (t - s)| ≤
          B * (C : ℝ) * (t - u) ^ (γ : ℝ) := by
        have hsub_ut : Ioo u t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hu.1
        have h1 : ‖∫ s in Ioo u t, K s * η (t - s)‖ ≤
            ∫ s in Ioo u t, ((C : ℝ) * (t - u) ^ (γ : ℝ)) * ‖K s‖ := by
          refine norm_integral_le_of_norm_le ((hK_int_t.mono_set hsub_ut).const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts : 0 < t - s := sub_pos.mpr hs.2
          have hd := hη.dist_le (x := t - s) (y := 0)
            ⟨hts.le, by linarith [hu.1, hs.1, ht.2]⟩ ⟨le_rfl, ht.1.trans ht.2⟩
          rw [Real.dist_eq, hη0, sub_zero, Real.dist_eq, sub_zero, abs_of_pos hts] at hd
          have hpow : (t - s) ^ (γ : ℝ) ≤ (t - u) ^ (γ : ℝ) :=
            Real.rpow_le_rpow hts.le (by linarith [hs.1]) γ.coe_nonneg
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hd.trans (mul_le_mul_of_nonneg_left hpow C.coe_nonneg)) (abs_nonneg _)
        rw [Real.norm_eq_abs, integral_const_mul] at h1
        have hK_mono : ∫ s in Ioo u t, ‖K s‖ ≤ ∫ s in Ioo 0 t, ‖K s‖ :=
          setIntegral_mono_set hK_int_t (ae_of_all _ fun _ ↦ norm_nonneg _) hsub_ut.eventuallySubset
        calc |∫ s in Ioo u t, K s * η (t - s)|
            ≤ (C : ℝ) * (t - u) ^ (γ : ℝ) * B :=
              h1.trans (mul_le_mul_of_nonneg_left (hK_mono.trans (hK_le t ht)) (by positivity))
          _ = B * (C : ℝ) * (t - u) ^ (γ : ℝ) := by ring
      rw [hdiff_eq]
      calc |(∫ s in Ioo 0 u, K s * (η (t - s) - η (u - s))) + ∫ s in Ioo u t, K s * η (t - s)|
          ≤ B * (C : ℝ) * (t - u) ^ (γ : ℝ) + B * (C : ℝ) * (t - u) ^ (γ : ℝ) :=
            (abs_add_le _ _).trans (add_le_add hI₁ hI₂)
        _ = (2 * B) * (C : ℝ) * (t - u) ^ (γ : ℝ) := by ring
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal (2 * B) (by positivity)]
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, abs_sub_comm, Real.dist_eq, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hbound_ordered hx hy hxy
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hbound_ordered hy hx hyx

/-- Horizon-independent $\gamma$-Hölder preservation for the Mittag-Leffler ODE convolution under
dissipative drift: if $0 < \alpha < 1$, $A < 0$, $\gamma > 0$, $\eta(0) = 0$, and
`HolderOnWith C γ η (Set.Icc 0 T)`, then `mittagLefflerConv α A η` is $\gamma$-Hölder on $[0, T]$
with constant `(2 / (-A)).toNNReal * C`. -/
theorem holderOnWith_mittagLefflerConv_of_neg {α A T : ℝ} {C γ : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hA : A < 0) (hγ0 : 0 < (γ : ℝ))
    (hη0 : η 0 = 0) (hη : HolderOnWith C γ η (Icc 0 T)) :
    HolderOnWith ((Real.toNNReal (2 / (-A))) * C) γ (mittagLefflerConv α A η) (Icc 0 T) := by
  have hnegA : 0 < -A := neg_pos.mpr hA
  rw [show 2 / (-A) = 2 * (1 / (-A)) by ring]
  refine holderOnWith_mittagLefflerConv_of_integral_norm_le hα0 (by positivity) hγ0
    (fun w hw ↦ ?_) hη0 hη
  have hcongr : (∫ s in Ioo 0 w, ‖s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)‖) =
      ∫ s in Ioo 0 w, s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ Real.norm_of_nonneg ?_
    rw [show A * s ^ α = -((-A) * s ^ α) by ring]
    exact mul_nonneg (Real.rpow_nonneg hs.1.le _)
      (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl
        (mul_nonneg hnegA.le (Real.rpow_nonneg hs.1.le _))).le
  rw [hcongr]
  exact integral_rpow_mul_mittagLeffler_Ioo_le_of_neg hα0 hα1.le hA hw.1

private lemma riemannLiouvilleIntegral_rpow_mul_mittagLeffler {α A w : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 < w) :
    riemannLiouvilleIntegral (1 - α) 0
        (fun v ↦ v ^ (α - 1) * Real.mittagLeffler α α (A * v ^ α)) w =
      Real.mittagLefflerOne α (A * w ^ α) := by
  rcases eq_or_ne A 0 with rfl | hA
  · have hcongr : riemannLiouvilleIntegral (1 - α) 0
        (fun v ↦ v ^ (α - 1) * Real.mittagLeffler α α (0 * v ^ α)) w =
        riemannLiouvilleIntegral (1 - α) 0
          ((Real.Gamma α)⁻¹ • fun v : ℝ ↦ (v - 0) ^ (α - 1)) w :=
      riemannLiouvilleIntegral_congr fun _ _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα1) (by linarith) hw,
      show α - 1 + 1 = α by ring, show (1 - α) + (α - 1) + 1 = 1 by ring,
      show (1 - α) + (α - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
      inv_mul_cancel₀ (Real.Gamma_pos_of_pos hα0).ne', zero_mul, Real.mittagLefflerOne_zero]
  · have hcap := caputoDeriv_mittagLefflerOne_rpow hα1 hα0 A hw
    rw [caputoDeriv_def, show α - α = 0 by ring, Real.rpow_zero, mul_one,
      show α + 1 - α = 1 by ring, ← Real.mittagLefflerOne_def] at hcap
    have hderiv : riemannLiouvilleIntegral (1 - α) 0
        (deriv fun s : ℝ ↦ Real.mittagLefflerOne α (A * s ^ α)) w =
        A * riemannLiouvilleIntegral (1 - α) 0
          (fun v ↦ v ^ (α - 1) * Real.mittagLeffler α α (A * v ^ α)) w := by
      rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
      refine riemannLiouvilleIntegral_congr fun v hv ↦ ?_
      rw [(Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 A hv.1).deriv, Pi.smul_apply,
        smul_eq_mul, mul_assoc]
    exact mul_left_cancel₀ hA (hderiv.symm.trans hcap)

private lemma fubini_mittagLeffler_triangle {α A y : ℝ} {w g : ℝ → ℝ}
    (hα0 : 0 < α) (hy : 0 < y) (hw_meas : Measurable w)
    (hw_int : IntegrableOn w (Ioo 0 y)) (hg : ContinuousOn g (Icc 0 y)) :
    IntegrableOn (fun u ↦ w u * mittagLefflerConv α A g u) (Ioo 0 y) ∧
      IntegrableOn (fun s ↦ (∫ u in Ioo s y,
          w u * ((u - s) ^ (α - 1) * Real.mittagLeffler α α (A * (u - s) ^ α))) * g s)
        (Ioo 0 y) ∧
      (∫ u in Ioo 0 y, w u * mittagLefflerConv α A g u) =
        ∫ s in Ioo 0 y,
          (∫ u in Ioo s y,
            w u * ((u - s) ^ (α - 1) * Real.mittagLeffler α α (A * (u - s) ^ α))) * g s := by
  obtain ⟨gext, hgext_cont, hgext_eq, Mg, -, hgext_le⟩ :=
    exists_continuous_eqOn_Icc_abs_le hy.le hg
  have hcont_ml : ContinuousOn (fun r ↦ Real.mittagLeffler α α (A * r ^ α)) (Icc 0 y) :=
    (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
  obtain ⟨Mml, hMml⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_ml
  have hMml_nn : 0 ≤ Mml := (norm_nonneg _).trans (hMml 0 ⟨le_rfl, hy.le⟩)
  let μy : Measure ℝ := volume.restrict (Ioo 0 y)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let Φ : ℝ × ℝ → ℝ := S.indicator fun p ↦
    w p.1 * ((p.1 - p.2) ^ (α - 1) * Real.mittagLeffler α α (A * (p.1 - p.2) ^ α) * gext p.2)
  have hΦ_meas : Measurable Φ :=
    ((hw_meas.comp measurable_fst).mul
      ((((measurable_fst.sub measurable_snd).pow_const (α - 1)).mul
        ((Real.contDiff_mittagLeffler hα0 α).continuous.measurable.comp
          (measurable_const.mul ((measurable_fst.sub measurable_snd).pow_const α)))).mul
        (hgext_cont.comp continuous_snd).measurable)).indicator hS
  have hΦ_bd : ∀ u ∈ Ioo 0 y, ∀ s ∈ Ioo 0 y, ‖Φ (u, s)‖ ≤
      (Ioo 0 u).indicator (fun s ↦ (|w u| * (Mml * Mg)) * (u - s) ^ (α - 1)) s := by
    intro u hu s hs; dsimp only [Φ]
    by_cases hsu : s < u
    · have hus : 0 < u - s := sub_pos.mpr hsu
      have hml_s : |Real.mittagLeffler α α (A * (u - s) ^ α)| ≤ Mml := by
        simpa [Real.norm_eq_abs] using hMml (u - s) ⟨hus.le, by linarith [hs.1, hu.2]⟩
      rw [indicator_of_mem (show (u, s) ∈ S from hsu),
        indicator_of_mem (show s ∈ Ioo 0 u from ⟨hs.1, hsu⟩)]
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hus _)]
      calc |w u| * ((u - s) ^ (α - 1) * |Real.mittagLeffler α α (A * (u - s) ^ α)| * |gext s|)
          ≤ |w u| * ((u - s) ^ (α - 1) * Mml * Mg) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hml_s (Real.rpow_nonneg hus.le _))
                (hgext_le s) (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hus.le _) hMml_nn))
              (abs_nonneg _)
        _ = (|w u| * (Mml * Mg)) * (u - s) ^ (α - 1) := by ring
    · rw [indicator_of_notMem (show (u, s) ∉ S from hsu),
        indicator_of_notMem (show s ∉ Ioo 0 u from fun hm ↦ hsu hm.2), norm_zero]
  have hdom_slice : ∀ u ∈ Ioo 0 y,
      Integrable ((Ioo 0 u).indicator fun s ↦ (|w u| * (Mml * Mg)) * (u - s) ^ (α - 1)) μy :=
    fun u hu ↦ by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hu.2.le)]
      exact (integrableOn_sub_rpow_Ioo_pos hα0 hu.1.le).const_mul _
  have hΦ_slice_int : ∀ u ∈ Ioo 0 y, Integrable (fun s ↦ Φ (u, s)) μy := fun u hu ↦
    (hdom_slice u hu).mono'
      (hΦ_meas.comp ((measurable_const (a := u)).prodMk measurable_id)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono (hΦ_bd u hu))
  have hΦ_int : Integrable Φ (μy.prod μy) := by
    rw [integrable_prod_iff hΦ_meas.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono hΦ_slice_int, ?_⟩
    refine (hw_int.norm.const_mul ((Mml * Mg) * (y ^ α / α))).mono'
      hΦ_meas.norm.aestronglyMeasurable.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Real.norm_eq_abs]
    have h1 : ∫ s, ‖Φ (u, s)‖ ∂μy ≤
        ∫ s, (Ioo 0 u).indicator (fun s ↦ (|w u| * (Mml * Mg)) * (u - s) ^ (α - 1)) s ∂μy :=
      setIntegral_mono_on (hΦ_slice_int u hu).norm (hdom_slice u hu) measurableSet_Ioo (hΦ_bd u hu)
    rw [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hu.2.le),
      integral_const_mul, integral_sub_rpow_Ioo_pos hα0 hu.1.le, sub_zero] at h1
    have hMg_nn : 0 ≤ Mg := (abs_nonneg _).trans (hgext_le 0)
    calc ∫ s, ‖Φ (u, s)‖ ∂μy
        ≤ (|w u| * (Mml * Mg)) * (y ^ α / α) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Real.rpow_le_rpow hu.1.le hu.2.le hα0.le) hα0.le)
            (by positivity))
      _ = ((Mml * Mg) * (y ^ α / α)) * |w u| := by ring
  have hslice_u : ∀ u ∈ Ioo 0 y, (∫ s, Φ (u, s) ∂μy) = w u * mittagLefflerConv α A g u :=
    fun u hu ↦ by
      have hcon : ∫ s in Ioo 0 y, Φ (u, s) = ∫ s in Ioo 0 y, (Ioo 0 u).indicator
          (fun s ↦ w u * ((u - s) ^ (α - 1) * Real.mittagLeffler α α (A * (u - s) ^ α) * g s)) s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp only [Φ]
          by_cases hsu : s < u
          · rw [indicator_of_mem (show (u, s) ∈ S from hsu),
              indicator_of_mem (show s ∈ Ioo 0 u from ⟨hs.1, hsu⟩),
              hgext_eq (Ioo_subset_Icc_self hs)]
          · rw [indicator_of_notMem (show (u, s) ∉ S from hsu),
              indicator_of_notMem (show s ∉ Ioo 0 u from fun hm ↦ hsu hm.2)]
      rw [hcon, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hu.2.le),
        integral_const_mul, mittagLefflerConv_def]
  have hslice_s : ∀ s ∈ Ioo 0 y, (∫ u, Φ (u, s) ∂μy) =
      (∫ u in Ioo s y, w u * ((u - s) ^ (α - 1) * Real.mittagLeffler α α (A * (u - s) ^ α))) *
        g s := fun s hs ↦ by
    have hcon : ∫ u in Ioo 0 y, Φ (u, s) = ∫ u in Ioo 0 y, (Ioo s y).indicator
        (fun u ↦ (w u * ((u - s) ^ (α - 1) * Real.mittagLeffler α α (A * (u - s) ^ α))) * g s) u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        dsimp only [Φ]
        by_cases hsu : s < u
        · rw [indicator_of_mem (show (u, s) ∈ S from hsu),
            indicator_of_mem (show u ∈ Ioo s y from ⟨hsu, hu.2⟩)]
          dsimp only; rw [hgext_eq (Ioo_subset_Icc_self hs)]; ring
        · rw [indicator_of_notMem (show (u, s) ∉ S from hsu),
            indicator_of_notMem (show u ∉ Ioo s y from fun hm ↦ hsu hm.1)]
    rw [hcon, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le), integral_mul_const]
  refine ⟨hΦ_int.integral_prod_left.congr
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hslice_u)),
    hΦ_int.integral_prod_right.congr
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hslice_s)), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo hslice_u,
    MeasureTheory.integral_integral_swap (f := fun u s ↦ Φ (u, s)) hΦ_int,
    setIntegral_congr_fun measurableSet_Ioo hslice_s]

private lemma riemannLiouvilleIntegral_mittagLefflerConv {α A y : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 ≤ y) (hg : ContinuousOn g (Icc 0 y)) :
    riemannLiouvilleIntegral (1 - α) 0 (mittagLefflerConv α A g) y =
      ∫ u in Ioo 0 y, (A * mittagLefflerConv α A g u + g u) := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp
  · have hw₁_int : IntegrableOn (fun u : ℝ ↦ (y - u) ^ (-α) / Real.Gamma (1 - α)) (Ioo 0 y) := by
      have h0 : IntegrableOn (fun u : ℝ ↦ (y - u) ^ (-α)) (Ioo 0 y) := by
        simpa [show (1 - α) - 1 = -α by ring] using
          integrableOn_sub_rpow_Ioo_pos (sub_pos.mpr hα1) hy
      exact h0.div_const _
    have hfub₁ := (fubini_mittagLeffler_triangle (A := A)
      (w := fun u ↦ (y - u) ^ (-α) / Real.Gamma (1 - α)) hα0 hy_pos
      (((measurable_const.sub measurable_id).pow_const (-α)).div_const _) hw₁_int hg).2.2
    have hstep₁ : riemannLiouvilleIntegral (1 - α) 0 (mittagLefflerConv α A g) y =
        ∫ s in Ioo 0 y, Real.mittagLefflerOne α (A * (y - s) ^ α) * g s := by
      rw [riemannLiouvilleIntegral_def, show (1 - α) - 1 = -α by ring]
      simp only [smul_eq_mul]; rw [hfub₁]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      congr 1
      have hrl_eq : (∫ u in Ioo s y, ((y - u) ^ (-α) / Real.Gamma (1 - α)) *
            ((u - s) ^ (α - 1) * Real.mittagLeffler α α (A * (u - s) ^ α))) =
          riemannLiouvilleIntegral (1 - α) (0 + s)
            (fun u ↦ (u - s) ^ (α - 1) * Real.mittagLeffler α α (A * (u - s) ^ α))
            ((y - s) + s) := by
        rw [riemannLiouvilleIntegral_def, zero_add, sub_add_cancel,
          show (1 - α) - 1 = -α by ring]; rfl
      rw [hrl_eq, riemannLiouvilleIntegral_comp_sub_right (1 - α) 0 s
          (fun v ↦ v ^ (α - 1) * Real.mittagLeffler α α (A * v ^ α)) (y - s),
        riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα0 hα1 (sub_pos.mpr hs.2)]
    obtain ⟨hint_conv₁, hint_s₁, hfub₂⟩ := fubini_mittagLeffler_triangle (A := A)
      (w := fun _ ↦ 1) hα0 hy_pos measurable_const
      (integrableOn_const (by simp [Real.volume_Ioo])) hg
    simp only [one_mul] at hint_conv₁ hint_s₁ hfub₂
    have hs_eval : ∀ s ∈ Ioo 0 y,
        A * ((∫ u in Ioo s y, (u - s) ^ (α - 1) * Real.mittagLeffler α α (A * (u - s) ^ α)) *
          g s) + g s = Real.mittagLefflerOne α (A * (y - s) ^ α) * g s := fun s hs ↦ by
      have hshift : (∫ u in Ioo s y,
            (u - s) ^ (α - 1) * Real.mittagLeffler α α (A * (u - s) ^ α)) =
          ∫ r in Ioo 0 (y - s), r ^ (α - 1) * Real.mittagLeffler α α (A * r ^ α) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hs.2.le,
          ← intervalIntegral.integral_of_le (sub_pos.mpr hs.2).le]
        simpa [sub_self] using intervalIntegral.integral_comp_sub_right
          (fun r ↦ r ^ (α - 1) * Real.mittagLeffler α α (A * r ^ α)) s (a := s) (b := y)
      rw [hshift, ← mul_assoc, integral_rpow_mul_mittagLeffler_Ioo hα0 (sub_pos.mpr hs.2).le]
      ring
    have hint_g : IntegrableOn g (Ioo 0 y) := hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hstep₁, ← setIntegral_congr_fun measurableSet_Ioo hs_eval,
      integral_add (hint_s₁.const_mul A) hint_g, integral_const_mul, ← hfub₂,
      ← integral_const_mul, ← integral_add (hint_conv₁.const_mul A) hint_g]

private lemma marchaudCaputoDeriv_mittagLefflerConv_of_zero
    {α A T : ℝ} {C γ : ℝ≥0} {η₀ : ℝ → ℝ}
    (hα0 : 0 < α) (hαγ : α < (γ : ℝ)) (hγ1 : (γ : ℝ) ≤ 1)
    (hη₀0 : η₀ 0 = 0) (hη₀ : HolderOnWith C γ η₀ (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IntegrableOn (fun s ↦ (t - s) ^ (-1 - α) •
        (mittagLefflerConv α A η₀ t - mittagLefflerConv α A η₀ s)) (Ioo 0 t) ∧
      marchaudCaputoDeriv α 0 (mittagLefflerConv α A η₀) t =
        A * mittagLefflerConv α A η₀ t + η₀ t := by
  have hα1 : α < 1 := lt_of_lt_of_le hαγ hγ1
  have hγ0 : 0 < (γ : ℝ) := lt_trans hα0 hαγ
  have hT_pos : 0 < T := ht.1.trans ht.2
  have hKT_int : IntegrableOn
      (fun s ↦ ‖s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)‖) (Ioo 0 T) :=
    (integrableOn_rpow_mul_mittagLeffler_Ioo A hα0 hT_pos.le).norm
  let B : ℝ := ∫ s in Ioo 0 T, ‖s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)‖
  have hF₀_hol : HolderOnWith (Real.toNNReal (2 * B) * C) γ
      (mittagLefflerConv α A η₀) (Icc 0 T) :=
    holderOnWith_mittagLefflerConv_of_integral_norm_le hα0
      (integral_nonneg fun _ ↦ norm_nonneg _) hγ0
      (fun w hw ↦ setIntegral_mono_set hKT_int (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Filter.EventuallySubset.of_subset (Ioo_subset_Ioo_right hw.2))) hη₀0 hη₀
  let F₀ : ℝ → ℝ := mittagLefflerConv α A η₀
  refine ⟨integrableOn_marchaud_of_holderOnWith hγ0 hαγ ht.1.le
    (hF₀_hol.mono (Icc_subset_Icc_right ht.2.le)), ?_⟩
  have hd₁ : HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 F₀)
      (marchaudCaputoDeriv α 0 F₀ t) t := by
    simpa [F₀, mittagLefflerConv_zero_time] using
      hasDerivAt_riemannLiouvilleIntegral_sub_eq_marchaudCaputoDeriv hα0 hαγ hγ1 ht hF₀_hol
  have hη₀_cont : ContinuousOn η₀ (Icc 0 T) :=
    (hη₀.uniformContinuousOn (by exact_mod_cast hγ0)).continuousOn
  have hh_cont : ContinuousOn (fun u ↦ A * F₀ u + η₀ u) (Icc 0 T) :=
    (continuousOn_const.mul
      ((hF₀_hol.uniformContinuousOn (by exact_mod_cast hγ0)).continuousOn)).add hη₀_cont
  obtain ⟨hext, hhext_cont, hhext_eq, -⟩ := exists_continuous_eqOn_Icc_abs_le hT_pos.le hh_cont
  have hd_ext : HasDerivAt (fun y ↦ ∫ u in 0..y, hext u) (hext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hhext_cont.intervalIntegrable 0 t)
      hhext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hhext_cont.continuousAt
  rw [hhext_eq (Ioo_subset_Icc_self ht)] at hd_ext
  have hd₂ : HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 F₀) (A * F₀ t + η₀ t) t := by
    refine hd_ext.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [riemannLiouvilleIntegral_mittagLefflerConv hα0 hα1 hy.1.le
      (hη₀_cont.mono (Icc_subset_Icc_right hy.2.le)),
      intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      (hhext_eq ⟨hu.1.le, hu.2.le.trans hy.2.le⟩).symm
  exact hd₁.unique hd₂

private lemma marchaudCaputoDeriv_mittagLefflerConv_const {α A c t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    IntegrableOn (fun s ↦ (t - s) ^ (-1 - α) •
        (mittagLefflerConv α A (fun _ ↦ c) t - mittagLefflerConv α A (fun _ ↦ c) s)) (Ioo 0 t) ∧
      marchaudCaputoDeriv α 0 (mittagLefflerConv α A (fun _ ↦ c)) t =
        A * mittagLefflerConv α A (fun _ ↦ c) t + c := by
  let fc : ℝ → ℝ := mittagLefflerConv α A (fun _ ↦ c)
  let E₁ : ℝ → ℝ := fun s ↦ s ^ α * Real.mittagLeffler α (α + 1) (A * s ^ α)
  have heq : EqOn fc (c • E₁) (Icc 0 t) := fun s hs ↦ by
    dsimp only [fc, E₁, Pi.smul_apply, smul_eq_mul]
    rw [mittagLefflerConv_eq_reverse, integral_mul_const,
      integral_rpow_mul_mittagLeffler_eq hα0 hs.1, mul_comm]
  have hE₁_cont : ContinuousOn E₁ (Icc 0 t) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le).mul
      ((Real.contDiff_mittagLeffler hα0 (α + 1)).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)))
  have hE₁_der : ∀ x > (0 : ℝ),
      HasDerivAt E₁ (x ^ (α - 1) * Real.mittagLeffler α α (A * x ^ α)) x := fun x hx ↦ by
    simpa only [E₁, add_sub_cancel_right, show α + 1 - 2 = α - 1 by ring, Real.prabhakar_one_gamma]
      using Real.hasDerivAt_rpow_mul_prabhakar hα0 (α + 1) 1 A hx
  have hE₁_der_cont : ContinuousOn
      (fun x ↦ x ^ (α - 1) * Real.mittagLeffler α α (A * x ^ α)) (Icc (t / 2) t) :=
    (ContinuousOn.rpow_const (continuousOn_id (s := Icc (t / 2) t))
      fun x hx ↦ Or.inl (by change x ≠ 0; linarith [hx.1])).mul
      ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)))
  obtain ⟨⟨L, -, hE₁_lip⟩, hE₁_mc_int⟩ := lip_and_integrableOn_marchaud_of_hasDerivAt_half
    hα1 ht hE₁_cont (fun x hx ↦ hE₁_der x (by linarith [hx.1])) hE₁_der_cont
  have hfc_mc_int : IntegrableOn (fun s ↦ (t - s) ^ (-1 - α) • (fc t - fc s)) (Ioo 0 t) := by
    refine IntegrableOn.congr_fun (hE₁_mc_int.const_mul c) (fun s hs ↦ ?_) measurableSet_Ioo
    rw [heq ⟨ht.le, le_rfl⟩, heq (Ioo_subset_Icc_self hs)]; simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hE₁_diff : ∀ s ∈ Ioo 0 t, HasDerivAt E₁ (deriv E₁ s) s := fun s hs ↦
    (hE₁_der s hs.1).deriv ▸ hE₁_der s hs.1
  have hE₁_der_int : IntegrableOn (fun s ↦ (t - s) ^ (-α) • deriv E₁ s) (Ioo 0 t) :=
    (integrableOn_sub_rpow_mul_rpow_mittagLeffler (A := A) hα1 hα0 ht).congr_fun
      (fun s hs ↦ by rw [(hE₁_der s hs.1).deriv, smul_eq_mul]) measurableSet_Ioo
  have hE₁_mc : marchaudCaputoDeriv α 0 E₁ t = A * E₁ t + 1 := by
    rw [marchaudCaputoDeriv_eq_caputoDeriv_of_hasDerivAt hα1 ht (half_pos ht)
      hE₁_cont hE₁_diff hE₁_der_int hE₁_lip, caputoDeriv_def,
      riemannLiouvilleIntegral_congr fun s hs ↦ (hE₁_der s hs.1).deriv,
      riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα0 hα1 ht]
    have hsh := Real.mul_mittagLeffler_add_left hα0 1 (A * t ^ α)
    rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hsh; dsimp only [E₁]; linarith
  refine ⟨hfc_mc_int, ?_⟩
  change marchaudCaputoDeriv α 0 fc t = A * fc t + c
  rw [marchaudCaputoDeriv_congr heq, marchaudCaputoDeriv_const_smul, hE₁_mc,
    heq ⟨ht.le, le_rfl⟩, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma integrableOn_and_marchaudCaputoDeriv_mittagLefflerConv {α A T : ℝ} {C γ : ℝ≥0}
    {η : ℝ → ℝ} (hα0 : 0 < α) (hαγ : α < (γ : ℝ)) (hγ1 : (γ : ℝ) ≤ 1)
    (hη : HolderOnWith C γ η (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IntegrableOn (fun s ↦ (t - s) ^ (-1 - α) •
        (mittagLefflerConv α A η t - mittagLefflerConv α A η s)) (Ioo 0 t) ∧
      marchaudCaputoDeriv α 0 (mittagLefflerConv α A η) t =
        A * mittagLefflerConv α A η t + η t := by
  let η₀ : ℝ → ℝ := fun s ↦ η s - η 0
  have hη₀_hol : HolderOnWith C γ η₀ (Icc 0 T) := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    simpa [η₀, Real.dist_eq, sub_sub_sub_cancel_right] using hη.dist_le hx hy
  have hη₀_cont : ContinuousOn η₀ (Icc 0 T) :=
    (hη₀_hol.uniformContinuousOn (by exact_mod_cast hα0.trans hαγ)).continuousOn
  obtain ⟨hF₀_int, hF₀_mc⟩ := marchaudCaputoDeriv_mittagLefflerConv_of_zero
    hα0 hαγ hγ1 (sub_self (η 0)) hη₀_hol ht
  obtain ⟨hfc_int, hfc_mc⟩ := marchaudCaputoDeriv_mittagLefflerConv_const
    (A := A) (c := η 0) hα0 (lt_of_lt_of_le hαγ hγ1) ht.1
  let fc : ℝ → ℝ := mittagLefflerConv α A (fun _ ↦ η 0)
  let F₀ : ℝ → ℝ := mittagLefflerConv α A η₀
  have hsplit : EqOn (mittagLefflerConv α A η) (fc + F₀) (Icc 0 t) := fun s hs ↦ by
    have hsum_η : η = (fun _ : ℝ ↦ η 0) + η₀ := by ext u; simp [η₀]
    have hadd := mittagLefflerConv_add (α := α) (A := A) (t := s) (η₁ := fun _ ↦ η 0) (η₂ := η₀)
      hα0 hs.1 continuousOn_const (hη₀_cont.mono (Icc_subset_Icc_right (hs.2.trans ht.2.le)))
    rwa [← hsum_η] at hadd
  have htot_int : IntegrableOn (fun s ↦ (t - s) ^ (-1 - α) •
      (mittagLefflerConv α A η t - mittagLefflerConv α A η s)) (Ioo 0 t) := by
    refine IntegrableOn.congr_fun (hfc_int.add hF₀_int) (fun s hs ↦ ?_) measurableSet_Ioo
    rw [hsplit ⟨ht.1.le, le_rfl⟩, hsplit (Ioo_subset_Icc_self hs)]
    simp only [Pi.add_apply, smul_eq_mul]; ring
  refine ⟨htot_int, ?_⟩
  rw [marchaudCaputoDeriv_congr hsplit, marchaudCaputoDeriv_add hfc_int hF₀_int,
    hfc_mc, hF₀_mc, hsplit ⟨ht.1.le, le_rfl⟩]; simp only [Pi.add_apply, fc, F₀, η₀]; ring

/-- **Marchaud–Caputo variation-of-constants for forced Mittag-Leffler convolutions**: for any
$A \in \mathbb{R}$, $0 < \alpha < \gamma \le 1$, `HolderOnWith C γ η (Set.Icc 0 T)`, and
$t \in (0, T)$,
$$D_{0^+, \mathrm{MC}}^\alpha \bigl(\mathcal{K}_{\alpha, A} \eta\bigr)(t) =
  A \bigl(\mathcal{K}_{\alpha, A} \eta\bigr)(t) + \eta(t).$$ -/
theorem marchaudCaputoDeriv_mittagLefflerConv {α A T : ℝ} {C γ : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαγ : α < (γ : ℝ)) (hγ1 : (γ : ℝ) ≤ 1)
    (hη : HolderOnWith C γ η (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    marchaudCaputoDeriv α 0 (mittagLefflerConv α A η) t =
      A * mittagLefflerConv α A η t + η t :=
  (integrableOn_and_marchaudCaputoDeriv_mittagLefflerConv hα0 hαγ hγ1 hη ht).2

/-- **Inhomogeneous linear Marchaud–Caputo fractional ODE solution**: for any $A, v_0 \in
\mathbb{R}$, $0 < \alpha < \gamma \le 1$, `HolderOnWith C γ η (Set.Icc 0 T)`, and $t \in (0, T)$,
$V(s) = v_0 E_\alpha(A s^\alpha) + (\mathcal{K}_{\alpha, A} \eta)(s)$ satisfies
$$D_{0^+, \mathrm{MC}}^\alpha V(t) = A V(t) + \eta(t).$$ -/
theorem marchaudCaputoDeriv_mittagLeffler_add_conv {α A v₀ T : ℝ} {C γ : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαγ : α < (γ : ℝ)) (hγ1 : (γ : ℝ) ≤ 1)
    (hη : HolderOnWith C γ η (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    marchaudCaputoDeriv α 0
        (fun s ↦ v₀ * Real.mittagLefflerOne α (A * s ^ α) + mittagLefflerConv α A η s) t =
      A * (v₀ * Real.mittagLefflerOne α (A * t ^ α) + mittagLefflerConv α A η t) + η t := by
  have hα1 : α < 1 := lt_of_lt_of_le hαγ hγ1
  obtain ⟨-, -, hml_int⟩ :=
    lip_and_integrableOn_marchaud_mittagLefflerOne_rpow (A := A) hα1 hα0 ht.1
  have hv₀_int : IntegrableOn (fun s ↦ (t - s) ^ (-1 - α) •
      (v₀ * Real.mittagLefflerOne α (A * t ^ α) -
        v₀ * Real.mittagLefflerOne α (A * s ^ α))) (Ioo 0 t) :=
    IntegrableOn.congr_fun (hml_int.const_mul v₀) (fun _ _ ↦ by simp only [smul_eq_mul]; ring)
      measurableSet_Ioo
  obtain ⟨hconv_int, hconv_mc⟩ :=
    integrableOn_and_marchaudCaputoDeriv_mittagLefflerConv hα0 hαγ hγ1 hη ht
  rw [show (fun s ↦ v₀ * Real.mittagLefflerOne α (A * s ^ α) + mittagLefflerConv α A η s) =
    (v₀ • fun s ↦ Real.mittagLefflerOne α (A * s ^ α)) + mittagLefflerConv α A η from rfl,
    marchaudCaputoDeriv_add hv₀_int hconv_int, marchaudCaputoDeriv_const_smul,
    marchaudCaputoDeriv_mittagLefflerOne_rpow hα1 hα0 A ht.1, hconv_mc,
    show α - α = 0 by ring, Real.rpow_zero, mul_one,
    show α + 1 - α = 1 by ring, ← Real.mittagLefflerOne_def, smul_eq_mul]
  ring

/-- Concrete evaluation witness at $\alpha = 1$, $A = -1$, $\eta \equiv 1$, and $t = 1$:
$(\mathcal{K}_{1, -1} 1)(1) = \int_{(0, 1)} e^{-(1 - s)}\,\mathrm{d}s = 1 - e^{-1}$. -/
theorem mittagLefflerConv_one_neg_one_const_one :
    mittagLefflerConv 1 (-1) (fun _ ↦ 1) 1 = 1 - Real.exp (-1) := by
  have h := integral_rpow_mul_mittagLeffler_Ioo (α := 1) (A := -1) (t := 1) one_pos zero_le_one
  rw [mittagLefflerConv_eq_reverse]
  simp only [mul_one, Real.one_rpow, Real.mittagLefflerOne_one] at h ⊢; linarith

end MittagLefflerODE

end MeasureTheory
