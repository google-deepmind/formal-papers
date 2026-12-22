/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.CaratheodoryKato

import PaperLib.Analysis.NonlinearPotentialPDE.MoserCaccioppoli
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedTestFunc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Negative-Power and Annular Caccioppoli Inequalities for Carathéodory Elliptic Supersolutions

Under standard Lean axioms, this module develops Caccioppoli-type energy estimates for local
weak supersolutions $-\mathrm{div}\, A(x, \nabla u) \ge a$ of Carathéodory $p$-elliptic
inequalities ($1 < p < \infty$):

1. **Integrability and master negative-power Caccioppoli inequality**:
   `EllipticPDE.integrableOn_caratheodory_negPow_lhs`,
   `EllipticPDE.integrableOn_caratheodory_negPow_rhs`, and
   `EllipticPDE.caratheodory_negPow_caccioppoli`, obtained by testing the supersolution directly
   with $\eta^{\lceil p \rceil} \Phi(u)$ via `caratheodory_supersol_test_cut_comp` and
   `negPowTest` (requiring no $k$-truncation because $0 \le \eta^{\lceil p \rceil} \Phi(u) \le
   \varepsilon^{-\beta}$ a.e. on $\mathrm{supp}\,\eta$), then absorbing the gradient term via
   `young_p_absorb`.
2. **Scale-invariant annular Caccioppoli inequality**:
   `EllipticPDE.caratheodory_annular_caccioppoli`, bounding the ball average
   $(|B(x_0, r)|)^{-1} \int_{B(x_0, r)} a\, dx$ for nonnegative supersolutions by
   $C r^{-p} ((|A(x_0, r)|)^{-1} \int_{A(x_0, r)} u^\lambda\, dx)^{(p - 1) / \lambda}$ on the
   annulus $A(x_0, r) = B(x_0, 2r) \setminus B(x_0, r)$ for every $\lambda > p - 1$, with $C > 0$
   depending only on $N, p, \lambda, C_1, C_2$.
3. **Non-vacuity witness**: `EllipticPDE.exists_caratheodory_annular_caccioppoli_witness` on
   $B_1(0) \subset \mathbb{R}^1$ with $u(x) = 1 - x_1^2$, $p = 2$, and $a \equiv 2$.

## Main declarations

* `EllipticPDE.integrableOn_caratheodory_negPow_lhs`,
  `EllipticPDE.integrableOn_caratheodory_negPow_rhs`,
  `EllipticPDE.caratheodory_negPow_caccioppoli`
* `EllipticPDE.caratheodory_annular_caccioppoli`
* `EllipticPDE.exists_caratheodory_annular_caccioppoli_witness`

## References

* A. A. Kon'kov, A. E. Shishkov, *On global solutions of quasilinear second-order elliptic
  inequalities*, arXiv:2401.07095 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

namespace EllipticPDE

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Master negative-power Caccioppoli inequality -/

section NegPowCaccioppoli

private lemma aestronglyMeasurable_val_grad_of_isLocW1pOn {N : ℕ} {p : ℝ} {Ω : Opens ℝ^[N]}
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} (hloc : IsLocW1pOn p Ω u grad_u) :
    AEStronglyMeasurable u (volume.restrict Ω) ∧
      AEStronglyMeasurable grad_u (volume.restrict Ω) := by
  have hgrad_eq :
      grad_u = fun x ↦ (InnerProductSpace.toDual ℝ ℝ^[N]).symm (innerSL ℝ (grad_u x)) := by
    funext x
    apply (innerSL_inj (𝕜 := ℝ) (E := ℝ^[N])).mp
    ext z
    simp [InnerProductSpace.toDual_symm_apply]
  obtain ⟨hweak, _⟩ := isLocW1pOn_iff.mp hloc
  refine ⟨hweak.locallyIntegrableOn.aestronglyMeasurable, ?_⟩
  rw [hgrad_eq]
  exact (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp_aestronglyMeasurable
    hweak.locallyIntegrableOn_deriv.aestronglyMeasurable

private lemma rpow_le_one_add_rpow {t q p : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) (hqp : q ≤ p) :
    t ^ q ≤ 1 + t ^ p := by
  rcases le_or_gt t 1 with ht1 | ht1
  · linarith [Real.rpow_le_one ht ht1 hq, Real.rpow_nonneg ht p]
  · linarith [Real.rpow_le_rpow_of_exponent_le ht1.le hqp]

private lemma integrableOn_of_subset_eq_zero {N : ℕ} {V B : Set ℝ^[N]} (hVm : MeasurableSet V)
    {f : ℝ^[N] → ℝ} (hfV : IntegrableOn f V volume) (hf0 : ∀ x ∉ V, f x = 0) :
    IntegrableOn f B volume := by
  have heq : f = V.indicator f := by
    ext x
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hf0 x hx]
  rw [heq]
  exact ((integrable_indicator_iff hVm).mpr hfV).integrableOn

private lemma setIntegral_eq_of_subset_eq_zero {N : ℕ} {V B : Set ℝ^[N]} (hVB : V ⊆ B)
    {f : ℝ^[N] → ℝ} (hf0 : ∀ x ∉ V, f x = 0) :
    ∫ x in B, f x ∂volume = ∫ x in V, f x ∂volume := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun x hx ↦
      hf0 x fun hm ↦ hx (hVB hm),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) hf0]

private lemma two_le_natCeil {p : ℝ} (hp : 1 < p) : 2 ≤ Nat.ceil p := by
  have h1 : 1 < Nat.ceil p := by exact_mod_cast (hp.trans_le (Nat.le_ceil p))
  omega

/-- Integrability of the weighted gradient energy `η ^ ⌈p⌉ * (u - b + ε) ^ (-β - 1) * ‖grad_u‖ ^ p`
on `Metric.ball y r₂` under `IsCaratheodoryPElliptic` and `IsLocW1pOn` hypotheses. -/
theorem integrableOn_caratheodory_negPow_lhs {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (hA : IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ}
    (hsol : IsCaratheodoryEllipticSupersol Ω A p u grad_u a)
    {b ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    {y : ℝ^[N]} {r₂ : ℝ} (hBΩ : Metric.ball y r₂ ⊆ (Ω : Set ℝ^[N]))
    (hb_le : ∀ᵐ x ∂(volume.restrict (Metric.ball y r₂)), b ≤ u x)
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηB : tsupport η ⊆ Metric.ball y r₂) :
    IntegrableOn
      (fun x ↦ η x ^ Nat.ceil p * (u x - b + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p)
      (Metric.ball y r₂) volume := by
  obtain ⟨hp1, _, _, _, _⟩ := isCaratheodoryPElliptic_iff.mp hA
  obtain ⟨hloc, _, _⟩ := isCaratheodoryEllipticSupersol_iff.mp hsol
  set m : ℕ := Nat.ceil p
  have hm_ne : m ≠ 0 := by have := two_le_natCeil hp1; omega
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨V₀, hV₀_open, hKV₀, hV₀B, hV₀c⟩ :=
    exists_open_between_and_isCompact_closure hηc isOpen_ball hηB
  let V : Opens ℝ^[N] := ⟨V₀, hV₀_open⟩
  have hVB : (V : Set ℝ^[N]) ⊆ Metric.ball y r₂ := subset_closure.trans hV₀B
  have hVΩ : closure (V : Set ℝ^[N]) ⊆ (Ω : Set ℝ^[N]) := hV₀B.trans hBΩ
  obtain ⟨hu_m, _⟩ := aestronglyMeasurable_val_grad_of_isLocW1pOn hloc
  have hu_mV : AEStronglyMeasurable u (volume.restrict (V : Set ℝ^[N])) :=
    hu_m.mono_measure (Measure.restrict_mono (hVB.trans hBΩ) le_rfl)
  let u₀ : ℝ^[N] → ℝ := hu_mV.mk u
  have hu₀_m : Measurable u₀ := hu_mV.stronglyMeasurable_mk.measurable
  have hgrad_lpV : MemLp grad_u (ENNReal.ofReal p) (volume.restrict (V : Set ℝ^[N])) :=
    ((isLocW1pOn_iff.mp hloc).2 V hV₀c hVΩ).2
  have hgrad_intV : IntegrableOn (fun x ↦ ‖grad_u x‖ ^ p) (V : Set ℝ^[N]) volume := by
    change Integrable _ (volume.restrict (V : Set ℝ^[N]))
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hgrad_lpV.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  let F : ℝ^[N] → ℝ := fun x ↦ η x ^ m * (u x - b + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p
  let F₀ : ℝ^[N] → ℝ := fun x ↦ η x ^ m * (u₀ x - b + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p
  have hF₀_m : AEStronglyMeasurable F₀ (volume.restrict (V : Set ℝ^[N])) := by
    have hm1 : Measurable (fun x ↦ η x ^ m * (u₀ x - b + ε) ^ (-β - 1)) :=
      (hη.continuous.pow m).measurable.mul
        (((hu₀_m.sub measurable_const).add measurable_const).pow_const (-β - 1))
    exact hm1.aestronglyMeasurable.restrict.mul hgrad_intV.aestronglyMeasurable
  have hF_ae : F₀ =ᵐ[volume.restrict (V : Set ℝ^[N])] F := by
    filter_upwards [hu_mV.ae_eq_mk] with x hx
    dsimp only [F₀, F, u₀]; rw [hx]
  have hF_m : AEStronglyMeasurable F (volume.restrict (V : Set ℝ^[N])) := hF₀_m.congr hF_ae
  have hb_V : ∀ᵐ x ∂(volume.restrict (V : Set ℝ^[N])), b ≤ u x :=
    ae_mono (Measure.restrict_mono hVB le_rfl) hb_le
  have hFV : IntegrableOn F (V : Set ℝ^[N]) volume := by
    refine (hgrad_intV.const_mul (ε ^ (-β - 1))).mono' hF_m ?_
    filter_upwards [hb_V] with x hbx
    have hv_lo : ε ≤ u x - b + ε := by linarith
    have hv_pos : 0 < u x - b + ε := hε.trans_le hv_lo
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (pow_nonneg (hη01 x).1 m) (Real.rpow_nonneg hv_pos.le _))
      (Real.rpow_nonneg (norm_nonneg _) p))]
    calc η x ^ m * (u x - b + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p
        ≤ 1 * ε ^ (-β - 1) * ‖grad_u x‖ ^ p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_one₀ (hη01 x).1 (hη01 x).2)
              (Real.rpow_le_rpow_of_nonpos hε hv_lo (by linarith))
              (Real.rpow_nonneg hv_pos.le _) zero_le_one)
            (Real.rpow_nonneg (norm_nonneg _) p)
      _ = ε ^ (-β - 1) * ‖grad_u x‖ ^ p := by ring
  exact integrableOn_of_subset_eq_zero V.isOpen.measurableSet hFV fun x hx ↦ by
    have hnot : x ∉ tsupport η := fun hm ↦ hx (hKV₀ hm)
    simp [image_eq_zero_of_notMem_tsupport hnot, zero_pow hm_ne]

/-- Integrability of the boundary-gradient energy `(u - b + ε) ^ (p - 1 - β) * ‖∇ η‖ ^ p`
on `Metric.ball y r₂` under `IsCaratheodoryPElliptic` and `IsLocW1pOn` hypotheses (`0 < β`). -/
theorem integrableOn_caratheodory_negPow_rhs {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (hA : IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ}
    (hsol : IsCaratheodoryEllipticSupersol Ω A p u grad_u a)
    {b ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    {y : ℝ^[N]} {r₂ : ℝ} (hBΩ : Metric.ball y r₂ ⊆ (Ω : Set ℝ^[N]))
    (hb_le : ∀ᵐ x ∂(volume.restrict (Metric.ball y r₂)), b ≤ u x)
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηB : tsupport η ⊆ Metric.ball y r₂) :
    IntegrableOn
      (fun x ↦ (u x - b + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p)
      (Metric.ball y r₂) volume := by
  obtain ⟨hp1, _, _, _, _⟩ := isCaratheodoryPElliptic_iff.mp hA
  obtain ⟨hloc, _, _⟩ := isCaratheodoryEllipticSupersol_iff.mp hsol
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨V₀, hV₀_open, hKV₀, hV₀B, hV₀c⟩ :=
    exists_open_between_and_isCompact_closure hηc isOpen_ball hηB
  let V : Opens ℝ^[N] := ⟨V₀, hV₀_open⟩
  have hVB : (V : Set ℝ^[N]) ⊆ Metric.ball y r₂ := subset_closure.trans hV₀B
  have hVΩ : closure (V : Set ℝ^[N]) ⊆ (Ω : Set ℝ^[N]) := hV₀B.trans hBΩ
  obtain ⟨hu_m, _⟩ := aestronglyMeasurable_val_grad_of_isLocW1pOn hloc
  have hu_mV : AEStronglyMeasurable u (volume.restrict (V : Set ℝ^[N])) :=
    hu_m.mono_measure (Measure.restrict_mono (hVB.trans hBΩ) le_rfl)
  let u₀ : ℝ^[N] → ℝ := hu_mV.mk u
  have hu₀_m : Measurable u₀ := hu_mV.stronglyMeasurable_mk.measurable
  have hgη_cont : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  obtain ⟨M₁, hM₁⟩ := ((hηc.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hgη_cont
  let M : ℝ := max M₁ 0
  have hM_nn : 0 ≤ M := le_max_right M₁ 0
  have hgη_bd : ∀ x, ‖∇ η x‖ ^ p ≤ M ^ p := fun x ↦
    Real.rpow_le_rpow (norm_nonneg _) ((hM₁ x).trans (le_max_left M₁ 0)) hp0.le
  let G : ℝ^[N] → ℝ := fun x ↦ (u x - b + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p
  let G₀ : ℝ^[N] → ℝ := fun x ↦ (u₀ x - b + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p
  have hG₀_m : AEStronglyMeasurable G₀ (volume.restrict (V : Set ℝ^[N])) :=
    ((((hu₀_m.sub measurable_const).add measurable_const).pow_const (p - 1 - β)).mul
      (hgη_cont.norm.measurable.pow_const p)).aestronglyMeasurable.restrict
  have hG_m : AEStronglyMeasurable G (volume.restrict (V : Set ℝ^[N])) :=
    hG₀_m.congr (hu_mV.ae_eq_mk.mono fun x hx ↦ by dsimp only [G₀, G, u₀]; rw [hx])
  have hb_V : ∀ᵐ x ∂(volume.restrict (V : Set ℝ^[N])), b ≤ u x :=
    ae_mono (Measure.restrict_mono hVB le_rfl) hb_le
  have hV_fin : (volume.restrict (V : Set ℝ^[N])) univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hV₀c.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (V : Set ℝ^[N])) := ⟨hV_fin⟩
  have hGV : IntegrableOn G (V : Set ℝ^[N]) volume := by
    rcases le_or_gt (p - 1 - β) 0 with hq_nonpos | hq_pos
    · refine (integrableOn_const (C := ε ^ (p - 1 - β) * M ^ p)
        (by simpa [Measure.restrict_apply_univ] using hV_fin.ne)).mono' hG_m ?_
      filter_upwards [hb_V] with x hbx
      have hv_lo : ε ≤ u x - b + ε := by linarith
      have hv_pos : 0 < u x - b + ε := hε.trans_le hv_lo
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
        (Real.rpow_nonneg (norm_nonneg _) p))]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε hv_lo hq_nonpos) (hgη_bd x)
        (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg hε.le _)
    · have hv_lpV : MemLp (fun x ↦ u x - b + ε) (ENNReal.ofReal p)
          (volume.restrict (V : Set ℝ^[N])) :=
        (((isLocW1pOn_iff.mp hloc).2 V hV₀c hVΩ).1.sub (memLp_const b)).add (memLp_const ε)
      have hv_intV : IntegrableOn (fun x ↦ ‖u x - b + ε‖ ^ p) (V : Set ℝ^[N]) volume := by
        change Integrable _ (volume.restrict (V : Set ℝ^[N]))
        simpa [ENNReal.toReal_ofReal hp0.le] using
          hv_lpV.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      have hdom : IntegrableOn (fun x ↦ (1 + ‖u x - b + ε‖ ^ p) * M ^ p)
          (V : Set ℝ^[N]) volume :=
        ((integrableOn_const (by simpa [Measure.restrict_apply_univ] using hV_fin.ne)).add
          hv_intV).mul_const (M ^ p)
      refine hdom.mono' hG_m ?_
      filter_upwards [hb_V] with x hbx
      have hv_pos : 0 < u x - b + ε := hε.trans_le (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
        (Real.rpow_nonneg (norm_nonneg _) p))]
      have hrp : (u x - b + ε) ^ (p - 1 - β) ≤ 1 + ‖u x - b + ε‖ ^ p := by
        rw [Real.norm_eq_abs, abs_of_pos hv_pos]
        exact rpow_le_one_add_rpow hv_pos.le hq_pos.le (by linarith)
      exact mul_le_mul hrp (hgη_bd x) (Real.rpow_nonneg (norm_nonneg _) p) (by positivity)
  exact integrableOn_of_subset_eq_zero V.isOpen.measurableSet hGV fun x hx ↦ by
    have hnot : x ∉ tsupport η := fun hm ↦ hx (hKV₀ hm)
    have hgn0 : ∇ η x = 0 := by rw [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero]
    simp [hgn0, Real.zero_rpow hp0.ne']

/-- **Master negative-power Caccioppoli inequality** for Carathéodory $p$-elliptic supersolutions
$-\mathrm{div}\, A(x, \nabla u) \ge a$ on `Metric.ball y r₂ ⊆ Ω` where `b ≤ u` and `0 ≤ a` a.e.
on `Metric.ball y r₂`. Testing directly with $\eta^{\lceil p \rceil} \mathrm{negPowTest}\, b\,
\varepsilon\, \beta\, (u)$ (`0 < ε`, `0 < β`) avoids any $k$-truncation. -/
theorem caratheodory_negPow_caccioppoli {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (hA : IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ}
    (hsol : IsCaratheodoryEllipticSupersol Ω A p u grad_u a)
    {b ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    {y : ℝ^[N]} {r₂ : ℝ} (hBΩ : Metric.ball y r₂ ⊆ (Ω : Set ℝ^[N]))
    (hb_le : ∀ᵐ x ∂(volume.restrict (Metric.ball y r₂)), b ≤ u x)
    (ha_nn : ∀ᵐ x ∂(volume.restrict (Metric.ball y r₂)), 0 ≤ a x)
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηB : tsupport η ⊆ Metric.ball y r₂) :
    let m := Nat.ceil p
    ∫ x in Metric.ball y r₂, η x ^ m * (u x - b + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p ∂volume ≤
      ((2 * C₂ / (C₁ * β)) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p) *
        ∫ x in Metric.ball y r₂, (u x - b + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p ∂volume := by
  intro m
  obtain ⟨hp1, hC₁, hC₂, _, hA_bd⟩ := isCaratheodoryPElliptic_iff.mp hA
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hm2 : 2 ≤ m := two_le_natCeil hp1
  have hm_ne : m ≠ 0 := by omega
  set ηm : ℝ^[N] → ℝ := fun x ↦ η x ^ m
  have hηm_cd : ContDiff ℝ 1 ηm := hη.pow m
  have hηm_c : HasCompactSupport ηm := hasCompactSupport_pow_of_ne_zero hηc hm_ne
  have hηm_B : tsupport ηm ⊆ Metric.ball y r₂ := (tsupport_pow_le hm_ne).trans hηB
  have hηm_Ω : tsupport ηm ⊆ (Ω : Set ℝ^[N]) := hηm_B.trans hBΩ
  set Φ := negPowTest b ε β
  have hL_nn : 0 ≤ β * ε ^ (-β - 1) := by positivity
  have hbound : ∀ᵐ x ∂(volume.restrict (tsupport ηm)),
      0 ≤ ηm x * Φ (u x) ∧ ηm x * Φ (u x) ≤ ε ^ (-β) := by
    filter_upwards [ae_mono (Measure.restrict_mono hηm_B le_rfl) hb_le] with x hbx
    have hΦ_eq : Φ (u x) = (u x - b + ε) ^ (-β) := negPowTest_eq_of_ge hbx
    have hv_lo : ε ≤ u x - b + ε := by linarith
    have hv_pos : 0 < u x - b + ε := hε.trans_le hv_lo
    have hΦ_le : Φ (u x) ≤ ε ^ (-β) := by
      rw [hΦ_eq]
      exact Real.rpow_le_rpow_of_nonpos hε hv_lo (by linarith)
    have hΦ_pos : 0 < Φ (u x) := negPowTest_pos hε hβ (u x)
    have hηm_01 : 0 ≤ ηm x ∧ ηm x ≤ 1 :=
      ⟨pow_nonneg (hη01 x).1 m, pow_le_one₀ (hη01 x).1 (hη01 x).2⟩
    exact ⟨mul_nonneg hηm_01.1 hΦ_pos.le,
      (mul_le_of_le_one_left hΦ_pos.le hηm_01.2).trans hΦ_le⟩
  obtain ⟨_, hiA_Ω, hle_Ω⟩ := caratheodory_supersol_test_cut_comp hA hsol hηm_cd hηm_c
    hηm_Ω (contDiff_negPowTest hε) hL_nn (abs_deriv_negPowTest_le hε hβ) hbound
  have ha_zero_out : ∀ x ∉ Metric.ball y r₂, a x * (ηm x * Φ (u x)) = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport ηm := fun hm ↦ hx (hηm_B hm)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hA_zero_out : ∀ x ∉ Metric.ball y r₂,
      ⟪A x (grad_u x), ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x⟫_ℝ = 0 :=
    fun x hx ↦ by
      have hnot : x ∉ tsupport ηm := fun hm ↦ hx (hηm_B hm)
      have h1 : ηm x = 0 := image_eq_zero_of_notMem_tsupport hnot
      have h2 : ∇ ηm x = 0 := by rw [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero]
      simp [h1, h2]
  have hA_B_int : IntegrableOn (fun x ↦
      ⟪A x (grad_u x), ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x⟫_ℝ)
      (Metric.ball y r₂) volume := IntegrableOn.mono_set hiA_Ω hBΩ
  have hle_B : ∫ x in Metric.ball y r₂, a x * (ηm x * Φ (u x)) ∂volume ≤
      ∫ x in Metric.ball y r₂,
        ⟪A x (grad_u x), ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x⟫_ℝ ∂volume := by
    rwa [setIntegral_eq_of_subset_eq_zero hBΩ ha_zero_out,
      setIntegral_eq_of_subset_eq_zero hBΩ hA_zero_out] at hle_Ω
  have ha_nonneg_B : 0 ≤ ∫ x in Metric.ball y r₂, a x * (ηm x * Φ (u x)) ∂volume := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ha_nn] with x hax
    exact mul_nonneg hax (mul_nonneg (pow_nonneg (hη01 x).1 m)
      (negPowTest_pos hε hβ (u x)).le)
  have hsup_B : 0 ≤ ∫ x in Metric.ball y r₂,
      ⟪A x (grad_u x), ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x⟫_ℝ ∂volume :=
    ha_nonneg_B.trans hle_B
  set v : ℝ^[N] → ℝ := fun x ↦ u x - b + ε
  set c₁ : ℝ := β * C₁ / 2
  set c₂ : ℝ := C₂ * (2 * C₂ * (p - 1) / (C₁ * β)) ^ (p - 1) * ((m : ℝ) / p) ^ p
  have hpt : ∀ᵐ x ∂(volume.restrict (Metric.ball y r₂)),
      ⟪A x (grad_u x), ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x⟫_ℝ ≤
        -(c₁ * (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p)) +
          c₂ * (v x ^ (p - 1 - β) * ‖∇ η x‖ ^ p) := by
    filter_upwards [hb_le, ae_mono (Measure.restrict_mono hBΩ le_rfl) hA_bd]
      with x hbx ⟨_, hbd⟩
    have hv_pos : 0 < v x := by dsimp only [v]; linarith
    have hΦ_eq : Φ (u x) = v x ^ (-β) := negPowTest_eq_of_ge hbx
    have hdΦ_eq : deriv Φ (u x) = -(β * v x ^ (-β - 1)) := deriv_negPowTest_eq_of_ge hε hbx
    have hgradηm : ∇ ηm x = ((m : ℝ) * η x ^ (m - 1)) • ∇ η x := gradient_pow_apply hη m x
    have hsplit :
        ⟪A x (grad_u x), ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x⟫_ℝ =
          -(η x ^ m * β * v x ^ (-β - 1)) * ⟪A x (grad_u x), grad_u x⟫_ℝ +
            ((m : ℝ) * η x ^ (m - 1) * v x ^ (-β)) * ⟪A x (grad_u x), ∇ η x⟫_ℝ := by
      simp only [ηm, hΦ_eq, hdΦ_eq, hgradηm, inner_add_right, real_inner_smul_right, smul_smul]
      ring
    obtain ⟨hcoer, hgrow⟩ := hbd (grad_u x)
    have hcoer' : C₁ * ‖grad_u x‖ ^ p ≤ ⟪A x (grad_u x), grad_u x⟫_ℝ := by
      rwa [real_inner_comm]
    have hterm1 : -(η x ^ m * β * v x ^ (-β - 1)) * ⟪A x (grad_u x), grad_u x⟫_ℝ ≤
        -(β * C₁) * (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p) := by
      have hcoeff_nn : 0 ≤ η x ^ m * β * v x ^ (-β - 1) :=
        mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 m) hβ.le) (Real.rpow_nonneg hv_pos.le _)
      nlinarith
    have hterm2_raw : ((m : ℝ) * η x ^ (m - 1) * v x ^ (-β)) * ⟪A x (grad_u x), ∇ η x⟫_ℝ ≤
        C₂ * ((m : ℝ) * η x ^ (m - 1) * v x ^ (-β) * (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖)) := by
      have hcoeff_nn : 0 ≤ (m : ℝ) * η x ^ (m - 1) * v x ^ (-β) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hη01 x).1 (m - 1)))
          (Real.rpow_nonneg hv_pos.le _)
      have hcs : ⟪A x (grad_u x), ∇ η x⟫_ℝ ≤ C₂ * (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖) := by
        calc ⟪A x (grad_u x), ∇ η x⟫_ℝ
            ≤ ‖A x (grad_u x)‖ * ‖∇ η x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ (C₂ * ‖grad_u x‖ ^ (p - 1)) * ‖∇ η x‖ :=
              mul_le_mul_of_nonneg_right hgrow (norm_nonneg _)
          _ = C₂ * (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖) := by ring
      calc ((m : ℝ) * η x ^ (m - 1) * v x ^ (-β)) * ⟪A x (grad_u x), ∇ η x⟫_ℝ
          ≤ ((m : ℝ) * η x ^ (m - 1) * v x ^ (-β)) *
              (C₂ * (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖)) :=
            mul_le_mul_of_nonneg_left hcs hcoeff_nn
        _ = C₂ * ((m : ℝ) * η x ^ (m - 1) * v x ^ (-β) * (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖)) := by
            ring
    have hη_pow := rpow_nat_pred_le_ceil_div hp1 (hη01 x).1 (hη01 x).2
    set A₀ : ℝ := η x ^ ((m : ℝ) / p) * v x ^ ((-β - 1) / p) * ‖grad_u x‖
    set B₀ : ℝ := ((m : ℝ) / p) * v x ^ ((p - 1 - β) / p) * ‖∇ η x‖
    have hA₀_nn : 0 ≤ A₀ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _) (Real.rpow_nonneg hv_pos.le _))
        (norm_nonneg _)
    have hB₀_nn : 0 ≤ B₀ :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hv_pos.le _)) (norm_nonneg _)
    have hY := young_p_absorb hp1 hA₀_nn hB₀_nn (c := β * C₁ / C₂) (by positivity)
    have hAB : (m : ℝ) * η x ^ (m - 1) * v x ^ (-β) * (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖) ≤
        p * A₀ ^ (p - 1) * B₀ := by
      have hAp : A₀ ^ (p - 1) = (η x ^ ((m : ℝ) / p)) ^ (p - 1) *
          v x ^ ((-β - 1) * (p - 1) / p) * ‖grad_u x‖ ^ (p - 1) := by
        dsimp only [A₀]
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _)
            (Real.rpow_nonneg hv_pos.le _)) (norm_nonneg _),
          Real.mul_rpow (Real.rpow_nonneg (hη01 x).1 _) (Real.rpow_nonneg hv_pos.le _),
          ← Real.rpow_mul hv_pos.le]
        congr 3; ring
      have hv_eq : v x ^ ((-β - 1) * (p - 1) / p) * v x ^ ((p - 1 - β) / p) = v x ^ (-β) := by
        rw [← Real.rpow_add hv_pos]; congr 1; field_simp [hp0.ne']; ring
      have hprod : p * A₀ ^ (p - 1) * B₀ =
          ((m : ℝ) * (η x ^ ((m : ℝ) / p)) ^ (p - 1) * v x ^ (-β)) *
            (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖) := by
        rw [hAp]; dsimp only [B₀]
        calc p * ((η x ^ ((m : ℝ) / p)) ^ (p - 1) * v x ^ ((-β - 1) * (p - 1) / p) *
                ‖grad_u x‖ ^ (p - 1)) * (((m : ℝ) / p) * v x ^ ((p - 1 - β) / p) * ‖∇ η x‖)
            = (m : ℝ) * (η x ^ ((m : ℝ) / p)) ^ (p - 1) *
                (v x ^ ((-β - 1) * (p - 1) / p) * v x ^ ((p - 1 - β) / p)) *
                (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖) := by field_simp [hp0.ne']
          _ = ((m : ℝ) * (η x ^ ((m : ℝ) / p)) ^ (p - 1) * v x ^ (-β)) *
                (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖) := by rw [hv_eq]
      rw [hprod]
      gcongr
    have hApow : A₀ ^ p = η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p := by
      dsimp only [A₀]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _)
          (Real.rpow_nonneg hv_pos.le _)) (norm_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg (hη01 x).1 _) (Real.rpow_nonneg hv_pos.le _),
        ← Real.rpow_mul (hη01 x).1, ← Real.rpow_mul hv_pos.le,
        div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
    have hBpow : B₀ ^ p = ((m : ℝ) / p) ^ p * (v x ^ (p - 1 - β) * ‖∇ η x‖ ^ p) := by
      dsimp only [B₀]
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hv_pos.le _)) (norm_nonneg _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hv_pos.le _),
        ← Real.rpow_mul hv_pos.le, div_mul_cancel₀ _ hp0.ne']
      ring
    have hc_eq : (2 * (p - 1) / (β * C₁ / C₂)) = 2 * C₂ * (p - 1) / (C₁ * β) := by
      field_simp [hC₁.ne', hC₂.ne', hβ.ne']
    have hC₂_mul : C₂ * ((β * C₁ / C₂ / 2) * A₀ ^ p +
        (2 * (p - 1) / (β * C₁ / C₂)) ^ (p - 1) * B₀ ^ p) =
        (β * C₁ / 2) * (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p) +
          c₂ * (v x ^ (p - 1 - β) * ‖∇ η x‖ ^ p) := by
      rw [hApow, hBpow, hc_eq]
      have hc1 : C₂ * (β * C₁ / C₂ / 2) = β * C₁ / 2 := by field_simp [hC₂.ne']
      dsimp only [c₂]
      linear_combination (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p) * hc1
    have hterm2 := hterm2_raw.trans ((mul_le_mul_of_nonneg_left (hAB.trans hY) hC₂.le).trans_eq
      hC₂_mul)
    rw [hsplit]
    dsimp only [c₁]
    linarith
  have hLHS_int : IntegrableOn (fun x ↦ η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p)
      (Metric.ball y r₂) volume :=
    integrableOn_caratheodory_negPow_lhs hA hsol hε hβ hBΩ hb_le hη hηc hη01 hηB
  have hRHS_int : IntegrableOn (fun x ↦ v x ^ (p - 1 - β) * ‖∇ η x‖ ^ p)
      (Metric.ball y r₂) volume :=
    integrableOn_caratheodory_negPow_rhs hA hsol hε hβ hBΩ hb_le hη hηc hηB
  have hc1_int : IntegrableOn (fun x ↦ -(c₁ * (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p)))
      (Metric.ball y r₂) volume := (hLHS_int.const_mul c₁).neg
  have hc2_int : IntegrableOn (fun x ↦ c₂ * (v x ^ (p - 1 - β) * ‖∇ η x‖ ^ p))
      (Metric.ball y r₂) volume := hRHS_int.const_mul c₂
  have hint_le : ∫ x in Metric.ball y r₂,
      ⟪A x (grad_u x), ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x⟫_ℝ ∂volume ≤
      ∫ x in Metric.ball y r₂,
        (-(c₁ * (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p)) +
          c₂ * (v x ^ (p - 1 - β) * ‖∇ η x‖ ^ p)) ∂volume :=
    integral_mono_ae hA_B_int (hc1_int.add hc2_int) hpt
  rw [integral_add hc1_int hc2_int, integral_neg, integral_const_mul, integral_const_mul] at hint_le
  have hfinal : c₁ * ∫ x in Metric.ball y r₂, η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p ∂volume ≤
      c₂ * ∫ x in Metric.ball y r₂, v x ^ (p - 1 - β) * ‖∇ η x‖ ^ p ∂volume := by linarith
  have hconst : c₂ / c₁ = (2 * C₂ / (C₁ * β)) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p := by
    dsimp only [c₁, c₂]
    have hmul : (2 * C₂ * (p - 1) / (C₁ * β)) ^ (p - 1) =
        (2 * C₂ / (C₁ * β)) ^ (p - 1) * (p - 1) ^ (p - 1) := by
      rw [show 2 * C₂ * (p - 1) / (C₁ * β) = (2 * C₂ / (C₁ * β)) * (p - 1) by ring,
        Real.mul_rpow (by positivity) (sub_pos.mpr hp1).le]
    have hp_add : (2 * C₂ / (C₁ * β)) ^ (p - 1) * (2 * C₂ / (C₁ * β)) =
        (2 * C₂ / (C₁ * β)) ^ p := by
      rw [← Real.rpow_add_one (by positivity : 2 * C₂ / (C₁ * β) ≠ 0)]; congr 1; ring
    calc C₂ * (2 * C₂ * (p - 1) / (C₁ * β)) ^ (p - 1) * ((m : ℝ) / p) ^ p / (β * C₁ / 2)
        = (2 * C₂ / (C₁ * β)) * (2 * C₂ * (p - 1) / (C₁ * β)) ^ (p - 1) * ((m : ℝ) / p) ^ p := by
          field_simp [hC₁.ne', hβ.ne']
      _ = ((2 * C₂ / (C₁ * β)) ^ (p - 1) * (2 * C₂ / (C₁ * β))) * (p - 1) ^ (p - 1) *
            ((m : ℝ) / p) ^ p := by
          rw [hmul]; ring
      _ = (2 * C₂ / (C₁ * β)) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p := by rw [hp_add]
  calc ∫ x in Metric.ball y r₂, η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p ∂volume
      ≤ (c₂ * ∫ x in Metric.ball y r₂, v x ^ (p - 1 - β) * ‖∇ η x‖ ^ p ∂volume) / c₁ :=
        (le_div_iff₀' (by dsimp only [c₁]; positivity)).mpr hfinal
    _ = ((2 * C₂ / (C₁ * β)) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p) *
          ∫ x in Metric.ball y r₂, v x ^ (p - 1 - β) * ‖∇ η x‖ ^ p ∂volume := by
        rw [← hconst]; ring

end NegPowCaccioppoli

/-! ### 2. Scale-invariant annular Caccioppoli inequality -/

section AnnularCaccioppoli

private lemma lintegral_rpow_le_of_le {N : ℕ} {S : Set ℝ^[N]}
    {f : ℝ^[N] → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict S))
    {q lam : ℝ} (hq : 0 < q) (hqlam : q ≤ lam) :
    ∫⁻ x in S, f x ^ q ∂volume ≤
      (∫⁻ x in S, f x ^ lam ∂volume) ^ (q / lam) * volume S ^ (1 - q / lam) := by
  have hlam : 0 < lam := hq.trans_le hqlam
  rcases eq_or_lt_of_le hqlam with rfl | hlt
  · rw [div_self hq.ne', sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, mul_one]
  · set s : ℝ := lam / q
    set s' : ℝ := lam / (lam - q)
    have hconj : Real.HolderConjugate s s' := by
      refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hq).mpr hlt, ?_⟩
      dsimp only [s, s']
      rw [inv_div, inv_div]
      field_simp [hlam.ne']
      ring
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hconj
      (hf.pow_const q) aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
      Measure.restrict_apply, univ_inter, one_mul] at hhol
    have hfq : (fun x ↦ (f x ^ q) ^ s) = fun x ↦ f x ^ lam := by
      ext x; rw [← ENNReal.rpow_mul]; dsimp only [s]; field_simp [hq.ne']
    have hs1 : 1 / s = q / lam := by dsimp only [s]; rw [one_div_div]
    have hs2 : 1 / s' = 1 - q / lam := by
      dsimp only [s']; rw [one_div_div]; field_simp [hlam.ne']
    rwa [hfq, hs1, hs2] at hhol

/-- **Scale-invariant annular Caccioppoli inequality** for Carathéodory $p$-elliptic supersolutions:
for $N \ge 1$, $1 < p$, $C_1, C_2 > 0$, and $\lambda > p - 1$, there exists a constant $C > 0$
depending only on $N, p, \lambda, C_1, C_2$ such that for any Carathéodory $p$-elliptic
supersolution $-\mathrm{div}\, A(x, \nabla u) \ge a$ on $\Omega$ with $u \ge 0$ and $a \ge 0$
a.e. on $B(x_0, 2r) \subseteq \Omega$ and $u \in L^\lambda(B(x_0, 2r))$,
$(|B(x_0, r)|)^{-1} \int_{B(x_0, r)} a \le
C r^{-p} ((|A_r|)^{-1} \int_{A_r} u^\lambda)^{(p - 1)/\lambda}$,
where $A_r = B(x_0, 2r) \setminus B(x_0, r)$. -/
theorem caratheodory_annular_caccioppoli {N : ℕ} [NeZero N] {p lam C₁ C₂ : ℝ}
    (hp : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hlam : p - 1 < lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Opens ℝ^[N]} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ}
        {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ},
        IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂ →
        IsCaratheodoryEllipticSupersol Ω A p u grad_u a →
        ∀ {x₀ : ℝ^[N]} {r : ℝ}, 0 < r → Metric.ball x₀ (2 * r) ⊆ (Ω : Set ℝ^[N]) →
        (∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (2 * r))), 0 ≤ u x) →
        (∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (2 * r))), 0 ≤ a x) →
        IntegrableOn (fun x ↦ u x ^ lam) (Metric.ball x₀ (2 * r)) volume →
        (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, a x ∂volume ≤
          C * r ^ (-p) *
            ((volume.real (Metric.ball x₀ (2 * r) \ Metric.ball x₀ r))⁻¹ *
              ∫ x in Metric.ball x₀ (2 * r) \ Metric.ball x₀ r, u x ^ lam ∂volume) ^
              ((p - 1) / lam) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hlam_pos : 0 < lam := hp1_pos.trans hlam
  set lam₀ : ℝ := min lam (((p + 1) / 2) * (p - 1))
  have hlam₀_gt : p - 1 < lam₀ :=
    lt_min hlam (lt_mul_of_one_lt_left hp1_pos (by linarith))
  have hlam₀_pos : 0 < lam₀ := hp1_pos.trans hlam₀_gt
  have hlam₀_le : lam₀ ≤ lam := min_le_left _ _
  have hlam₀_lt_pp1 : lam₀ < p * (p - 1) := by
    have hlt : (p + 1) / 2 < p := by linarith
    exact (min_le_right _ _).trans_lt (mul_lt_mul_of_pos_right hlt hp1_pos)
  set β : ℝ := lam₀ / (p - 1) - 1
  have hβ_pos : 0 < β := sub_pos.mpr ((one_lt_div hp1_pos).mpr hlam₀_gt)
  have hβ_lt : β < p - 1 := by
    have h1 : lam₀ / (p - 1) < p := (div_lt_iff₀ hp1_pos).mpr hlam₀_lt_pp1
    linarith
  set q₁ : ℝ := p - 1 - β
  have hq₁_pos : 0 < q₁ := sub_pos.mpr hβ_lt
  have hq₁_lt : q₁ < lam := by dsimp only [q₁]; linarith
  have hβ_id : (β + 1) * (p - 1) = lam₀ := by
    dsimp only [β]; field_simp [hp1_pos.ne']; ring
  set m : ℕ := Nat.ceil p
  have hm2 : 2 ≤ m := two_le_natCeil hp
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set C_cac : ℝ := (2 * C₂ / (C₁ * β)) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p
  have hC_cac_pos : 0 < C_cac := by positivity
  obtain ⟨c_η, hc_η, hcut⟩ := exists_smooth_radial_cutoff N
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hpow2_sub : (0 : ℝ) < (2 : ℝ) ^ N - 1 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN1
    linarith
  set C : ℝ := (m : ℝ) * C₂ * C_cac ^ ((p - 1) / p) * c_η ^ p * ((2 : ℝ) ^ N - 1)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro Ω A u grad_u a hA hsol x₀ r hr hB2Ω hu_nn ha_nn hu_lam
  obtain ⟨_, _, _, _, hA_bd⟩ := isCaratheodoryPElliptic_iff.mp hA
  obtain ⟨hloc, _, _⟩ := isCaratheodoryEllipticSupersol_iff.mp hsol
  set B_r : Set ℝ^[N] := Metric.ball x₀ r
  set B_2r : Set ℝ^[N] := Metric.ball x₀ (2 * r)
  set A_r : Set ℝ^[N] := B_2r \ B_r
  have hB_sub : B_r ⊆ B_2r := Metric.ball_subset_ball (by linarith)
  have hA_sub : A_r ⊆ B_2r := sdiff_subset
  have hB_m : MeasurableSet B_r := measurableSet_ball
  have hA_m : MeasurableSet A_r := measurableSet_ball.diff measurableSet_ball
  have hVol_B_pos : 0 < volume B_r := measure_ball_pos volume x₀ hr
  have hVol_B_top : volume B_r < ⊤ := measure_ball_lt_top
  have hVol_2B_top : volume B_2r < ⊤ := measure_ball_lt_top
  have hVol_A_eq : volume A_r = ENNReal.ofReal ((2 : ℝ) ^ N - 1) * volume B_r := by
    rw [show A_r = B_2r \ B_r from rfl,
      measure_sdiff hB_sub hB_m.nullMeasurableSet hVol_B_top.ne]
    have hV2 : volume B_2r = ENNReal.ofReal ((2 : ℝ) ^ N) * volume B_r := by
      rw [volume_ball_eq_ofReal_pow x₀ (by positivity : 0 < 2 * r),
        volume_ball_eq_ofReal_pow x₀ hr, mul_pow,
        ENNReal.ofReal_mul (pow_nonneg zero_le_two N), mul_assoc]
    have h2N_eq : ENNReal.ofReal ((2 : ℝ) ^ N) = ENNReal.ofReal ((2 : ℝ) ^ N - 1) + 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hpow2_sub.le zero_le_one]
      congr 1; ring
    rw [hV2, h2N_eq, add_mul, one_mul, ENNReal.add_sub_cancel_right hVol_B_top.ne]
  have hVol_A_pos : 0 < volume A_r := by
    rw [hVol_A_eq]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hpow2_sub).ne' hVol_B_pos.ne'
  have hVol_A_top : volume A_r < ⊤ := by
    rw [hVol_A_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVol_B_top
  have hVolR_B_pos : 0 < volume.real B_r := ENNReal.toReal_pos hVol_B_pos.ne' hVol_B_top.ne
  have hVolR_A_pos : 0 < volume.real A_r := ENNReal.toReal_pos hVol_A_pos.ne' hVol_A_top.ne
  have hVolR_A_eq : volume.real A_r = ((2 : ℝ) ^ N - 1) * volume.real B_r := by
    rw [measureReal_def, hVol_A_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hpow2_sub.le, ← measureReal_def]
  obtain ⟨η, hη_sm, hηc, hη01, hη_one, hηB, hη_grad⟩ :=
    hcut x₀ hr.le (by linarith : r < 2 * r)
  have hη : ContDiff ℝ 1 η := hη_sm.of_le (by simp)
  have hη_grad_r : ∀ x, ‖∇ η x‖ ≤ c_η / r := fun x ↦ by
    have h1 := hη_grad x
    rwa [show 2 * r - r = r by ring] at h1
  have hgrad_eta_out : ∀ x ∉ A_r, ∇ η x = 0 := fun x hx ↦ by
    by_cases hx2 : x ∈ B_2r
    · have hx1 : x ∈ B_r := by
        by_contra hnot
        exact hx ⟨hx2, hnot⟩
      have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        eventually_of_mem (isOpen_ball.mem_nhds hx1) fun y hy ↦
          hη_one y (Metric.ball_subset_closedBall hy)
      rw [gradient, hev.fderiv_eq, (hasFDerivAt_const (1 : ℝ) x).fderiv, map_zero]
    · have hnot : x ∉ tsupport η := fun hm ↦ hx2 (hηB hm)
      rw [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero]
  -- Step 1: test supersolution with `η^m * 1` to bound `∫_{B_r} a` by `m * C₂ * ∫_{A_r} ...`
  set ηm : ℝ^[N] → ℝ := fun x ↦ η x ^ m
  have hηm_cd : ContDiff ℝ 1 ηm := hη.pow m
  have hηm_c : HasCompactSupport ηm := hasCompactSupport_pow_of_ne_zero hηc hm_ne
  have hηm_B : tsupport ηm ⊆ B_2r := (tsupport_pow_le hm_ne).trans hηB
  have hηm_Ω : tsupport ηm ⊆ (Ω : Set ℝ^[N]) := hηm_B.trans hB2Ω
  have hbound_1 : ∀ᵐ x ∂(volume.restrict (tsupport ηm)),
      0 ≤ ηm x * (fun _ : ℝ ↦ (1 : ℝ)) (u x) ∧
      ηm x * (fun _ : ℝ ↦ (1 : ℝ)) (u x) ≤ 1 :=
    Eventually.of_forall fun x ↦
      ⟨by simpa [ηm] using pow_nonneg (hη01 x).1 m,
       by simpa [ηm] using pow_le_one₀ (hη01 x).1 (hη01 x).2⟩
  obtain ⟨hia_Ω, hiA_Ω, hle_Ω⟩ := caratheodory_supersol_test_cut_comp hA hsol hηm_cd hηm_c
    hηm_Ω contDiff_const le_rfl (fun _ ↦ by simp) hbound_1
  have ha_B2r_le : ∫ x in B_r, a x ∂volume ≤ ∫ x in Ω, a x * (ηm x * 1) ∂volume := by
    have ha_zero_out : ∀ x ∉ B_2r, a x * (ηm x * 1) = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport ηm := fun hm ↦ hx (hηm_B hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [setIntegral_eq_of_subset_eq_zero hB2Ω ha_zero_out]
    have hBr_eq : ∫ x in B_r, a x ∂volume = ∫ x in B_r, a x * (ηm x * 1) ∂volume := by
      refine setIntegral_congr_fun hB_m fun x hx ↦ ?_
      have hη1 : η x = 1 := hη_one x (Metric.ball_subset_closedBall hx)
      simp [ηm, hη1]
    rw [hBr_eq]
    refine setIntegral_mono_set (IntegrableOn.mono_set hia_Ω hB2Ω) ?_ hB_sub.eventuallySubset
    filter_upwards [ha_nn] with x hax
    exact mul_nonneg hax (mul_nonneg (pow_nonneg (hη01 x).1 m) zero_le_one)
  obtain ⟨hu_mΩ, hgrad_mΩ⟩ := aestronglyMeasurable_val_grad_of_isLocW1pOn hloc
  have hu_mA : AEStronglyMeasurable u (volume.restrict A_r) :=
    hu_mΩ.mono_measure (Measure.restrict_mono (hA_sub.trans hB2Ω) le_rfl)
  have hgrad_mA : AEStronglyMeasurable grad_u (volume.restrict A_r) :=
    hgrad_mΩ.mono_measure (Measure.restrict_mono (hA_sub.trans hB2Ω) le_rfl)
  set G₀ : ℝ^[N] → ℝ := fun x ↦ η x ^ (m - 1) * ‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖
  have hG₀_int : IntegrableOn G₀ A_r volume := by
    obtain ⟨V₀, hV₀_open, hKV₀, hV₀B, hV₀c⟩ :=
      exists_open_between_and_isCompact_closure hηc isOpen_ball hηB
    let V : Opens ℝ^[N] := ⟨V₀, hV₀_open⟩
    have hVΩ : closure (V : Set ℝ^[N]) ⊆ (Ω : Set ℝ^[N]) := hV₀B.trans hB2Ω
    have hgrad_lpV : MemLp grad_u (ENNReal.ofReal p) (volume.restrict (V : Set ℝ^[N])) :=
      ((isLocW1pOn_iff.mp hloc).2 V hV₀c hVΩ).2
    have hgrad_intV : IntegrableOn (fun x ↦ ‖grad_u x‖ ^ p) (V : Set ℝ^[N]) volume := by
      change Integrable _ (volume.restrict (V : Set ℝ^[N]))
      simpa [ENNReal.toReal_ofReal hp0.le] using
        hgrad_lpV.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have hV_fin : (volume.restrict (V : Set ℝ^[N])) univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hV₀c.measure_lt_top
    have hG₀_mV : AEStronglyMeasurable G₀ (volume.restrict (V : Set ℝ^[N])) := by
      have h1 : AEStronglyMeasurable (fun x ↦ η x ^ (m - 1) * ‖grad_u x‖ ^ (p - 1))
          (volume.restrict (V : Set ℝ^[N])) :=
        ((hη.continuous.pow (m - 1)).aestronglyMeasurable.restrict).mul
          ((measurable_id.pow_const (p - 1)).comp_aemeasurable
            hgrad_lpV.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable
      have hgη_c : Continuous (∇ η) :=
        (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
      exact h1.mul hgη_c.norm.aestronglyMeasurable.restrict
    have hdomV : IntegrableOn (fun x ↦ (1 + ‖grad_u x‖ ^ p) * (c_η / r))
        (V : Set ℝ^[N]) volume :=
      ((integrableOn_const (by simpa [Measure.restrict_apply_univ] using hV_fin.ne)).add
        hgrad_intV).mul_const (c_η / r)
    have hG₀_V : IntegrableOn G₀ (V : Set ℝ^[N]) volume := by
      refine hdomV.mono' hG₀_mV (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg (pow_nonneg (hη01 x).1 (m - 1)) (Real.rpow_nonneg (norm_nonneg _) _))
        (norm_nonneg _))]
      have hη_le1 : η x ^ (m - 1) ≤ 1 := pow_le_one₀ (hη01 x).1 (hη01 x).2
      have hnp : ‖grad_u x‖ ^ (p - 1) ≤ 1 + ‖grad_u x‖ ^ p :=
        rpow_le_one_add_rpow (norm_nonneg _) hp1_pos.le (by linarith)
      calc η x ^ (m - 1) * ‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖
          ≤ 1 * (1 + ‖grad_u x‖ ^ p) * (c_η / r) :=
            mul_le_mul (mul_le_mul hη_le1 hnp (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one)
              (hη_grad_r x) (norm_nonneg _) (by positivity)
        _ = (1 + ‖grad_u x‖ ^ p) * (c_η / r) := by ring
    exact integrableOn_of_subset_eq_zero V.isOpen.measurableSet hG₀_V fun x hx ↦ by
      have hnot : x ∉ tsupport η := fun hm ↦ hx (hKV₀ hm)
      have hgn0 : ∇ η x = 0 := by rw [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero]
      simp [G₀, hgn0]
  have hstep1 : ∫ x in B_r, a x ∂volume ≤ ((m : ℝ) * C₂) * ∫ x in A_r, G₀ x ∂volume := by
    have hRHS_eq : ∫ x in Ω, ⟪A x (grad_u x),
          ηm x • (deriv (fun _ : ℝ ↦ (1 : ℝ)) (u x) • grad_u x) + (1 : ℝ) • ∇ ηm x⟫_ℝ ∂volume =
        ∫ x in A_r, ((m : ℝ) * η x ^ (m - 1)) * ⟪A x (grad_u x), ∇ η x⟫_ℝ ∂volume := by
      have hpt_eq : ∀ x,
          ⟪A x (grad_u x),
            ηm x • (deriv (fun _ : ℝ ↦ (1 : ℝ)) (u x) • grad_u x) + (1 : ℝ) • ∇ ηm x⟫_ℝ =
          ((m : ℝ) * η x ^ (m - 1)) * ⟪A x (grad_u x), ∇ η x⟫_ℝ := fun x ↦ by
        rw [deriv_const (u x) (1 : ℝ), zero_smul, smul_zero, zero_add, one_smul,
          gradient_pow_apply hη m x, real_inner_smul_right]
      simp_rw [hpt_eq]
      exact setIntegral_eq_of_subset_eq_zero (hA_sub.trans hB2Ω) fun x hx ↦ by
        rw [hgrad_eta_out x hx, inner_zero_right, mul_zero]
    have hRHS_int_A : IntegrableOn
        (fun x ↦ ((m : ℝ) * η x ^ (m - 1)) * ⟪A x (grad_u x), ∇ η x⟫_ℝ) A_r volume := by
      have hiA' : IntegrableOn (fun x ↦
          ⟪A x (grad_u x),
            ηm x • (deriv (fun _ : ℝ ↦ (1 : ℝ)) (u x) • grad_u x) + (1 : ℝ) • ∇ ηm x⟫_ℝ)
          A_r volume := IntegrableOn.mono_set hiA_Ω (hA_sub.trans hB2Ω)
      refine hiA'.congr_fun (fun x _ ↦ ?_) hA_m
      dsimp only
      rw [deriv_const (u x) (1 : ℝ), zero_smul, smul_zero, zero_add, one_smul,
        gradient_pow_apply hη m x, real_inner_smul_right]
    have hRHS_le : ∫ x in A_r, ((m : ℝ) * η x ^ (m - 1)) * ⟪A x (grad_u x), ∇ η x⟫_ℝ ∂volume ≤
        ((m : ℝ) * C₂) * ∫ x in A_r, G₀ x ∂volume := by
      rw [← integral_const_mul]
      refine integral_mono_ae hRHS_int_A (hG₀_int.const_mul _) ?_
      filter_upwards [ae_mono (Measure.restrict_mono (hA_sub.trans hB2Ω) le_rfl) hA_bd]
        with x ⟨_, hbd⟩
      have hcoeff_nn : 0 ≤ (m : ℝ) * η x ^ (m - 1) :=
        mul_nonneg hm_pos.le (pow_nonneg (hη01 x).1 (m - 1))
      have hcs : ⟪A x (grad_u x), ∇ η x⟫_ℝ ≤ C₂ * (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖) := by
        calc ⟪A x (grad_u x), ∇ η x⟫_ℝ
            ≤ ‖A x (grad_u x)‖ * ‖∇ η x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ (C₂ * ‖grad_u x‖ ^ (p - 1)) * ‖∇ η x‖ :=
              mul_le_mul_of_nonneg_right (hbd (grad_u x)).2 (norm_nonneg _)
          _ = C₂ * (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖) := by ring
      calc ((m : ℝ) * η x ^ (m - 1)) * ⟪A x (grad_u x), ∇ η x⟫_ℝ
          ≤ ((m : ℝ) * η x ^ (m - 1)) * (C₂ * (‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖)) :=
            mul_le_mul_of_nonneg_left hcs hcoeff_nn
        _ = (m : ℝ) * C₂ * G₀ x := by dsimp only [G₀]; ring
    linarith [ha_B2r_le, hle_Ω, hRHS_eq ▸ hRHS_le]
  -- Step 2 & 3: for any `δ ∈ (0, 1]`, Hölder + `caratheodory_negPow_caccioppoli` + Hölder to `L^λ`
  have hconj_p : Real.HolderConjugate (p / (p - 1)) p := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hp1_pos).mpr (by linarith), ?_⟩
    field_simp [hp0.ne', hp1_pos.ne']
    ring
  have hdelta : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (volume.real B_r)⁻¹ * ∫ x in B_r, a x ∂volume ≤
        C * r ^ (-p) * ((volume.real A_r)⁻¹ * ∫ x in A_r, (u x + δ) ^ lam ∂volume) ^
          ((p - 1) / lam) := fun {δ} hδ _ ↦ by
    set v : ℝ^[N] → ℝ := fun x ↦ u x + δ
    have hu_nn_A : ∀ᵐ x ∂(volume.restrict A_r), 0 ≤ u x :=
      ae_mono (Measure.restrict_mono hA_sub le_rfl) hu_nn
    have hv_mA : AEStronglyMeasurable v (volume.restrict A_r) :=
      hu_mA.add aestronglyMeasurable_const
    have hv_mA_enn : AEMeasurable (fun x ↦ ENNReal.ofReal (v x)) (volume.restrict A_r) :=
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hv_mA.aemeasurable)
    have hG₀_nn : ∀ᵐ x ∂(volume.restrict A_r), 0 ≤ G₀ x := Eventually.of_forall fun x ↦
      mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 (m - 1)) (Real.rpow_nonneg (norm_nonneg _) _))
        (norm_nonneg _)
    set f₁ : ℝ^[N] → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p) ^ ((p - 1) / p)
    set f₂ : ℝ^[N] → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (v x ^ lam₀ * ‖∇ η x‖ ^ p) ^ (1 / p)
    have hf₁_m : AEMeasurable f₁ (volume.restrict A_r) := by
      let u₀ : ℝ^[N] → ℝ := hu_mA.mk u
      have hu₀_m : Measurable u₀ := hu_mA.stronglyMeasurable_mk.measurable
      let g₀ : ℝ^[N] → ℝ^[N] := hgrad_mA.mk grad_u
      have hg₀_m : Measurable g₀ := hgrad_mA.stronglyMeasurable_mk.measurable
      have hm_aux : Measurable (fun x ↦ ENNReal.ofReal
          (η x ^ m * (u₀ x + δ) ^ (-β - 1) * ‖g₀ x‖ ^ p) ^ ((p - 1) / p)) :=
        (ENNReal.continuous_ofReal.measurable.comp
          (((hη.continuous.pow m).measurable.mul
            ((hu₀_m.add_const δ).pow_const (-β - 1))).mul
              (hg₀_m.norm.pow_const p))).pow_const _
      refine hm_aux.aemeasurable.congr ?_
      filter_upwards [hu_mA.ae_eq_mk, hgrad_mA.ae_eq_mk] with x hux hgx
      dsimp only [f₁, v, u₀, g₀]
      rw [hux, hgx]
    have hf₂_m : AEMeasurable f₂ (volume.restrict A_r) := by
      let u₀ : ℝ^[N] → ℝ := hu_mA.mk u
      have hu₀_m : Measurable u₀ := hu_mA.stronglyMeasurable_mk.measurable
      have hgη_c : Continuous (∇ η) :=
        (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
      have hm_aux : Measurable (fun x ↦
          ENNReal.ofReal ((u₀ x + δ) ^ lam₀ * ‖∇ η x‖ ^ p) ^ (1 / p)) :=
        (ENNReal.continuous_ofReal.measurable.comp
          (((hu₀_m.add_const δ).pow_const lam₀).mul
            (hgη_c.norm.measurable.pow_const p))).pow_const _
      refine hm_aux.aemeasurable.congr ?_
      filter_upwards [hu_mA.ae_eq_mk] with x hux
      dsimp only [f₂, v, u₀]; rw [hux]
    have hsplit : ∀ᵐ x ∂(volume.restrict A_r), ENNReal.ofReal (G₀ x) ≤ f₁ x * f₂ x := by
      filter_upwards [hu_nn_A] with x hux
      have hv_pos : 0 < v x := by dsimp only [v]; linarith
      have hη_pow := rpow_nat_pred_le_ceil_div hp (hη01 x).1 (hη01 x).2
      have hterm1_nn : 0 ≤ η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p :=
        mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 m) (Real.rpow_nonneg hv_pos.le _))
          (Real.rpow_nonneg (norm_nonneg _) p)
      have hterm2_nn : 0 ≤ v x ^ lam₀ * ‖∇ η x‖ ^ p :=
        mul_nonneg (Real.rpow_nonneg hv_pos.le _) (Real.rpow_nonneg (norm_nonneg _) p)
      dsimp only [f₁, f₂]
      rw [ENNReal.ofReal_rpow_of_nonneg hterm1_nn (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hterm2_nn (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr1 : (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p) ^ ((p - 1) / p) =
          (η x ^ ((m : ℝ) / p)) ^ (p - 1) * v x ^ ((-β - 1) * (p - 1) / p) *
            ‖grad_u x‖ ^ (p - 1) := by
        rw [Real.mul_rpow (mul_nonneg (pow_nonneg (hη01 x).1 m) (Real.rpow_nonneg hv_pos.le _))
            (Real.rpow_nonneg (norm_nonneg _) p),
          Real.mul_rpow (pow_nonneg (hη01 x).1 m) (Real.rpow_nonneg hv_pos.le _),
          ← Real.rpow_natCast (η x) m, ← Real.rpow_mul (hη01 x).1,
          ← Real.rpow_mul (hη01 x).1, ← Real.rpow_mul hv_pos.le,
          ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp0.ne']
        congr 3 <;> ring
      have hr2 : (v x ^ lam₀ * ‖∇ η x‖ ^ p) ^ (1 / p) = v x ^ (lam₀ / p) * ‖∇ η x‖ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hv_pos.le _) (Real.rpow_nonneg (norm_nonneg _) p),
          ← Real.rpow_mul hv_pos.le, ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hp0.ne', Real.rpow_one, mul_one_div]
      have hv_cancel : v x ^ ((-β - 1) * (p - 1) / p) * v x ^ (lam₀ / p) = 1 := by
        rw [← Real.rpow_add hv_pos,
          show (-β - 1) * (p - 1) / p + lam₀ / p = ((-β - 1) * (p - 1) + lam₀) / p by ring,
          show (-β - 1) * (p - 1) + lam₀ = 0 by linarith [hβ_id],
          zero_div, Real.rpow_zero]
      rw [hr1, hr2]
      calc G₀ x = η x ^ (m - 1) * ‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖ := rfl
        _ ≤ (η x ^ ((m : ℝ) / p)) ^ (p - 1) * ‖grad_u x‖ ^ (p - 1) * ‖∇ η x‖ := by gcongr
        _ = ((η x ^ ((m : ℝ) / p)) ^ (p - 1) *
              (v x ^ ((-β - 1) * (p - 1) / p) * v x ^ (lam₀ / p)) * ‖grad_u x‖ ^ (p - 1)) *
              ‖∇ η x‖ := by rw [hv_cancel, mul_one]
        _ = _ := by ring
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A_r) hconj_p hf₁_m hf₂_m
    have hf₁_pow : (fun x ↦ f₁ x ^ (p / (p - 1))) =
        fun x ↦ ENNReal.ofReal (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p) := by
      ext x; dsimp only [f₁]
      rw [← ENNReal.rpow_mul, div_mul_div_comm, mul_comm (p - 1) p,
        div_self (mul_pos hp0 hp1_pos).ne', ENNReal.rpow_one]
    have hf₂_pow : (fun x ↦ f₂ x ^ p) = fun x ↦ ENNReal.ofReal (v x ^ lam₀ * ‖∇ η x‖ ^ p) := by
      ext x; dsimp only [f₂]
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp0.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply] at hhol
    rw [hf₁_pow, hf₂_pow, one_div_div] at hhol
    have hcac := caratheodory_negPow_caccioppoli hA hsol hδ hβ_pos
      hB2Ω hu_nn ha_nn hη hηc hη01 hηB
    simp only [sub_zero] at hcac
    have hLHS_cac_int := integrableOn_caratheodory_negPow_lhs hA hsol hδ hβ_pos hB2Ω hu_nn
      hη hηc hη01 hηB
    simp only [sub_zero] at hLHS_cac_int
    have hLHS_cac_nn : ∀ᵐ x ∂(volume.restrict B_2r),
        0 ≤ η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p := by
      filter_upwards [hu_nn] with x hux
      have hv_pos : 0 < v x := by dsimp only [v]; linarith
      exact mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 m) (Real.rpow_nonneg hv_pos.le _))
        (Real.rpow_nonneg (norm_nonneg _) p)
    have hRHS_cac_int := integrableOn_caratheodory_negPow_rhs hA hsol hδ hβ_pos hB2Ω hu_nn
      hη hηc hηB
    simp only [sub_zero] at hRHS_cac_int
    have hI1_bound : ∫⁻ x in A_r, ENNReal.ofReal (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p)
          ∂volume ≤
        ENNReal.ofReal (C_cac * (c_η / r) ^ p) *
          ∫⁻ x in A_r, ENNReal.ofReal (v x) ^ q₁ ∂volume := by
      have hRHS_eq_Ar : ∫ x in B_2r, v x ^ q₁ * ‖∇ η x‖ ^ p ∂volume =
          ∫ x in A_r, v x ^ q₁ * ‖∇ η x‖ ^ p ∂volume :=
        setIntegral_eq_of_subset_eq_zero hA_sub fun x hx ↦ by
          rw [hgrad_eta_out x hx, norm_zero, Real.zero_rpow hp0.ne', mul_zero]
      have hRHS_Ar_int : IntegrableOn (fun x ↦ v x ^ q₁ * ‖∇ η x‖ ^ p) A_r volume :=
        hRHS_cac_int.mono_set hA_sub
      have hVq₁_int : IntegrableOn (fun x ↦ v x ^ q₁) A_r volume := by
        have hv_lam_int : IntegrableOn (fun x ↦ v x ^ lam) A_r volume := by
          have hdom : IntegrableOn (fun x ↦ 2 ^ lam * (u x ^ lam + 1)) A_r volume :=
            ((hu_lam.mono_set hA_sub).add (integrableOn_const hVol_A_top.ne)).const_mul _
          refine hdom.mono' ?_ ?_
          · let u₀ : ℝ^[N] → ℝ := hu_mA.mk u
            have hu₀_m : Measurable u₀ := hu_mA.stronglyMeasurable_mk.measurable
            exact ((hu₀_m.add_const δ).pow_const lam).aestronglyMeasurable.restrict.congr
              (hu_mA.ae_eq_mk.mono fun x hx ↦ by dsimp only [v, u₀]; rw [hx])
          · filter_upwards [hu_nn_A] with x hux
            have hv_pos : 0 < v x := by dsimp only [v]; linarith
            rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv_pos _)]
            calc (u x + δ) ^ lam ≤ (u x + 1) ^ lam :=
                  Real.rpow_le_rpow hv_pos.le (by linarith) hlam_pos.le
              _ ≤ 2 ^ lam * (u x ^ lam + 1 ^ lam) :=
                  rpow_add_le_two_rpow hlam_pos.le hux zero_le_one
              _ = 2 ^ lam * (u x ^ lam + 1) := by rw [Real.one_rpow]
        have hdom : IntegrableOn (fun x ↦ 1 + v x ^ lam) A_r volume :=
          (integrableOn_const hVol_A_top.ne).add hv_lam_int
        refine hdom.mono' ?_ ?_
        · let u₀ : ℝ^[N] → ℝ := hu_mA.mk u
          have hu₀_m : Measurable u₀ := hu_mA.stronglyMeasurable_mk.measurable
          exact ((hu₀_m.add_const δ).pow_const q₁).aestronglyMeasurable.restrict.congr
            (hu_mA.ae_eq_mk.mono fun x hx ↦ by dsimp only [v, u₀]; rw [hx])
        · filter_upwards [hu_nn_A] with x hux
          have hv_pos : 0 < v x := by dsimp only [v]; linarith
          rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv_pos _)]
          exact rpow_le_one_add_rpow hv_pos.le hq₁_pos.le hq₁_lt.le
      have hRHS_Ar_le : ∫ x in A_r, v x ^ q₁ * ‖∇ η x‖ ^ p ∂volume ≤
          (c_η / r) ^ p * ∫ x in A_r, v x ^ q₁ ∂volume := by
        rw [← integral_const_mul]
        refine integral_mono_ae hRHS_Ar_int (hVq₁_int.const_mul _) ?_
        filter_upwards [hu_nn_A] with x hux
        have hv_pos : 0 < v x := by dsimp only [v]; linarith
        rw [mul_comm ((c_η / r) ^ p)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hη_grad_r x) hp0.le)
          (Real.rpow_nonneg hv_pos.le _)
      have hVq₁_eq : ENNReal.ofReal (∫ x in A_r, v x ^ q₁ ∂volume) =
          ∫⁻ x in A_r, ENNReal.ofReal (v x) ^ q₁ ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hVq₁_int
          (hu_nn_A.mono fun x hux ↦ Real.rpow_nonneg (by dsimp only [v]; linarith) _)]
        refine lintegral_congr_ae (hu_nn_A.mono fun x hux ↦ ?_)
        exact (ENNReal.ofReal_rpow_of_pos (by dsimp only [v]; linarith)).symm
      calc ∫⁻ x in A_r, ENNReal.ofReal (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p) ∂volume
          ≤ ∫⁻ x in B_2r, ENNReal.ofReal (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p) ∂volume :=
            lintegral_mono_set hA_sub
        _ = ENNReal.ofReal (∫ x in B_2r, η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal hLHS_cac_int hLHS_cac_nn).symm
        _ ≤ ENNReal.ofReal (C_cac * ((c_η / r) ^ p * ∫ x in A_r, v x ^ q₁ ∂volume)) := by
            refine ENNReal.ofReal_le_ofReal (hcac.trans ?_)
            rw [hRHS_eq_Ar]
            exact mul_le_mul_of_nonneg_left hRHS_Ar_le hC_cac_pos.le
        _ = ENNReal.ofReal (C_cac * (c_η / r) ^ p) *
              ∫⁻ x in A_r, ENNReal.ofReal (v x) ^ q₁ ∂volume := by
            rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), hVq₁_eq]
    have hI2_bound : ∫⁻ x in A_r, ENNReal.ofReal (v x ^ lam₀ * ‖∇ η x‖ ^ p) ∂volume ≤
        ENNReal.ofReal ((c_η / r) ^ p) * ∫⁻ x in A_r, ENNReal.ofReal (v x) ^ lam₀ ∂volume := by
      have hpt2 : ∀ᵐ x ∂(volume.restrict A_r),
          ENNReal.ofReal (v x ^ lam₀ * ‖∇ η x‖ ^ p) ≤
            ENNReal.ofReal ((c_η / r) ^ p) * ENNReal.ofReal (v x) ^ lam₀ := by
        filter_upwards [hu_nn_A] with x hux
        have hv_pos : 0 < v x := by dsimp only [v]; linarith
        rw [ENNReal.ofReal_rpow_of_pos hv_pos, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm ((c_η / r) ^ p)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hη_grad_r x) hp0.le)
          (Real.rpow_nonneg hv_pos.le _)
      calc ∫⁻ x in A_r, ENNReal.ofReal (v x ^ lam₀ * ‖∇ η x‖ ^ p) ∂volume
          ≤ ∫⁻ x in A_r, ENNReal.ofReal ((c_η / r) ^ p) * ENNReal.ofReal (v x) ^ lam₀ ∂volume :=
            lintegral_mono_ae hpt2
        _ = ENNReal.ofReal ((c_η / r) ^ p) * ∫⁻ x in A_r, ENNReal.ofReal (v x) ^ lam₀ ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    set I_lam : ℝ≥0∞ := ∫⁻ x in A_r, ENNReal.ofReal (v x) ^ lam ∂volume
    have hJ1 : ∫⁻ x in A_r, ENNReal.ofReal (v x) ^ q₁ ∂volume ≤
        I_lam ^ (q₁ / lam) * volume A_r ^ (1 - q₁ / lam) :=
      lintegral_rpow_le_of_le hv_mA_enn hq₁_pos hq₁_lt.le
    have hJ2 : ∫⁻ x in A_r, ENNReal.ofReal (v x) ^ lam₀ ∂volume ≤
        I_lam ^ (lam₀ / lam) * volume A_r ^ (1 - lam₀ / lam) :=
      lintegral_rpow_le_of_le hv_mA_enn hlam₀_pos hlam₀_le
    have hG₀_enn : ENNReal.ofReal (∫ x in A_r, G₀ x ∂volume) ≤
        ENNReal.ofReal (C_cac ^ ((p - 1) / p) * (c_η / r) ^ p) *
          (I_lam ^ ((p - 1) / lam) * volume A_r ^ (1 - (p - 1) / lam)) := by
      have hp1_p_nn : 0 ≤ (p - 1) / p := by positivity
      have h1_p_nn : 0 ≤ 1 / p := by positivity
      have hexp_I : q₁ / lam * ((p - 1) / p) + lam₀ / lam * (1 / p) = (p - 1) / lam := by
        dsimp only [q₁]
        have hsum : (p - 1 - β) * (p - 1) + lam₀ = p * (p - 1) := by linarith [hβ_id]
        field_simp [hlam_pos.ne', hp0.ne']
        nlinarith [hsum]
      have hexp_V : (1 - q₁ / lam) * ((p - 1) / p) + (1 - lam₀ / lam) * (1 / p) =
          1 - (p - 1) / lam := by
        calc (1 - q₁ / lam) * ((p - 1) / p) + (1 - lam₀ / lam) * (1 / p)
            = ((p - 1) / p + 1 / p) - (q₁ / lam * ((p - 1) / p) + lam₀ / lam * (1 / p)) := by
              ring
          _ = 1 - (p - 1) / lam := by
              rw [hexp_I, show (p - 1) / p + 1 / p = 1 by field_simp [hp0.ne']; ring]
      have hF1_pow :
          (ENNReal.ofReal (C_cac * (c_η / r) ^ p) *
            (I_lam ^ (q₁ / lam) * volume A_r ^ (1 - q₁ / lam))) ^ ((p - 1) / p) =
          ENNReal.ofReal (C_cac ^ ((p - 1) / p) * (c_η / r) ^ (p - 1)) *
            (I_lam ^ (q₁ / lam * ((p - 1) / p)) *
              volume A_r ^ ((1 - q₁ / lam) * ((p - 1) / p))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp1_p_nn, ENNReal.mul_rpow_of_nonneg _ _ hp1_p_nn,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1_p_nn,
          Real.mul_rpow hC_cac_pos.le (by positivity),
          ← Real.rpow_mul (by positivity : 0 ≤ c_η / r),
          show p * ((p - 1) / p) = p - 1 by field_simp [hp0.ne']]
      have hF2_pow :
          (ENNReal.ofReal ((c_η / r) ^ p) *
            (I_lam ^ (lam₀ / lam) * volume A_r ^ (1 - lam₀ / lam))) ^ (1 / p) =
          ENNReal.ofReal (c_η / r) *
            (I_lam ^ (lam₀ / lam * (1 / p)) * volume A_r ^ ((1 - lam₀ / lam) * (1 / p))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1_p_nn, ENNReal.mul_rpow_of_nonneg _ _ h1_p_nn,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) h1_p_nn,
          ← Real.rpow_mul (by positivity : 0 ≤ c_η / r),
          mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hF1 : (∫⁻ x in A_r, ENNReal.ofReal (η x ^ m * v x ^ (-β - 1) * ‖grad_u x‖ ^ p)
            ∂volume) ^ ((p - 1) / p) ≤
          ENNReal.ofReal (C_cac ^ ((p - 1) / p) * (c_η / r) ^ (p - 1)) *
            (I_lam ^ (q₁ / lam * ((p - 1) / p)) *
              volume A_r ^ ((1 - q₁ / lam) * ((p - 1) / p))) := by
        rw [← hF1_pow]
        exact ENNReal.rpow_le_rpow
          (hI1_bound.trans (mul_le_mul' le_rfl hJ1)) hp1_p_nn
      have hF2 : (∫⁻ x in A_r, ENNReal.ofReal (v x ^ lam₀ * ‖∇ η x‖ ^ p) ∂volume) ^ (1 / p) ≤
          ENNReal.ofReal (c_η / r) *
            (I_lam ^ (lam₀ / lam * (1 / p)) * volume A_r ^ ((1 - lam₀ / lam) * (1 / p))) := by
        rw [← hF2_pow]
        exact ENNReal.rpow_le_rpow
          (hI2_bound.trans (mul_le_mul' le_rfl hJ2)) h1_p_nn
      calc ENNReal.ofReal (∫ x in A_r, G₀ x ∂volume)
          = ∫⁻ x in A_r, ENNReal.ofReal (G₀ x) ∂volume :=
            ofReal_integral_eq_lintegral_ofReal hG₀_int hG₀_nn
        _ ≤ ∫⁻ x in A_r, f₁ x * f₂ x ∂volume := lintegral_mono_ae hsplit
        _ ≤ _ := hhol
        _ ≤ (ENNReal.ofReal (C_cac ^ ((p - 1) / p) * (c_η / r) ^ (p - 1)) *
              (I_lam ^ (q₁ / lam * ((p - 1) / p)) *
                volume A_r ^ ((1 - q₁ / lam) * ((p - 1) / p)))) *
              (ENNReal.ofReal (c_η / r) *
                (I_lam ^ (lam₀ / lam * (1 / p)) * volume A_r ^ ((1 - lam₀ / lam) * (1 / p)))) :=
            mul_le_mul' hF1 hF2
        _ = (ENNReal.ofReal (C_cac ^ ((p - 1) / p) * (c_η / r) ^ (p - 1)) *
              ENNReal.ofReal (c_η / r)) *
              ((I_lam ^ (q₁ / lam * ((p - 1) / p)) * I_lam ^ (lam₀ / lam * (1 / p))) *
                (volume A_r ^ ((1 - q₁ / lam) * ((p - 1) / p)) *
                  volume A_r ^ ((1 - lam₀ / lam) * (1 / p)))) := by ring
        _ = ENNReal.ofReal (C_cac ^ ((p - 1) / p) * (c_η / r) ^ p) *
              (I_lam ^ ((p - 1) / lam) * volume A_r ^ (1 - (p - 1) / lam)) := by
            congr 1
            · rw [← ENNReal.ofReal_mul (by positivity), mul_assoc,
                ← Real.rpow_add_one (by positivity : c_η / r ≠ 0), sub_add_cancel]
            · congr 1
              · rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hexp_I]
              · rw [← ENNReal.rpow_add _ _ hVol_A_pos.ne' hVol_A_top.ne, hexp_V]
    have hI_lam_rew : I_lam ^ ((p - 1) / lam) * volume A_r ^ (1 - (p - 1) / lam) =
        volume A_r * ((volume A_r)⁻¹ * I_lam) ^ ((p - 1) / lam) := by
      have hI_eq : I_lam = volume A_r * ((volume A_r)⁻¹ * I_lam) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hVol_A_pos.ne' hVol_A_top.ne, one_mul]
      conv_lhs => rw [hI_eq]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_right_comm,
        ← ENNReal.rpow_add _ _ hVol_A_pos.ne' hVol_A_top.ne, add_sub_cancel, ENNReal.rpow_one]
    have hI_lam_real : ((volume A_r)⁻¹ * I_lam) =
        ENNReal.ofReal ((volume.real A_r)⁻¹ * ∫ x in A_r, v x ^ lam ∂volume) := by
      have hv_lam_int : IntegrableOn (fun x ↦ v x ^ lam) A_r volume := by
        have hdom : IntegrableOn (fun x ↦ 2 ^ lam * (u x ^ lam + 1)) A_r volume :=
          ((hu_lam.mono_set hA_sub).add (integrableOn_const hVol_A_top.ne)).const_mul _
        refine hdom.mono' ?_ ?_
        · let u₀ : ℝ^[N] → ℝ := hu_mA.mk u
          have hu₀_m : Measurable u₀ := hu_mA.stronglyMeasurable_mk.measurable
          exact ((hu₀_m.add_const δ).pow_const lam).aestronglyMeasurable.restrict.congr
            (hu_mA.ae_eq_mk.mono fun x hx ↦ by dsimp only [v, u₀]; rw [hx])
        · filter_upwards [hu_nn_A] with x hux
          have hv_pos : 0 < v x := by dsimp only [v]; linarith
          rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv_pos _)]
          calc (u x + δ) ^ lam ≤ (u x + 1) ^ lam :=
                Real.rpow_le_rpow hv_pos.le (by linarith) hlam_pos.le
            _ ≤ 2 ^ lam * (u x ^ lam + 1 ^ lam) :=
                rpow_add_le_two_rpow hlam_pos.le hux zero_le_one
            _ = 2 ^ lam * (u x ^ lam + 1) := by rw [Real.one_rpow]
      have hv_lam_nn : ∀ᵐ x ∂(volume.restrict A_r), 0 ≤ v x ^ lam :=
        hu_nn_A.mono fun x hux ↦ Real.rpow_nonneg (by dsimp only [v]; linarith) _
      have hI_eq : I_lam = ENNReal.ofReal (∫ x in A_r, v x ^ lam ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hv_lam_int hv_lam_nn]
        refine lintegral_congr_ae (hu_nn_A.mono fun x hux ↦ ?_)
        exact ENNReal.ofReal_rpow_of_pos (by dsimp only [v]; linarith)
      have hvolA_inv : ENNReal.ofReal (volume.real A_r)⁻¹ = (volume A_r)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hVolR_A_pos, measureReal_def,
          ENNReal.ofReal_toReal hVol_A_top.ne]
      rw [hI_eq, ENNReal.ofReal_mul (inv_nonneg.mpr hVolR_A_pos.le), hvolA_inv]
    have hrhs_nn : 0 ≤ (volume.real A_r)⁻¹ * ∫ x in A_r, v x ^ lam ∂volume :=
      mul_nonneg (inv_nonneg.mpr hVolR_A_pos.le)
        (integral_nonneg_of_ae (hu_nn_A.mono fun x hux ↦
          Real.rpow_nonneg (by dsimp only [v]; linarith) _))
    have hLHS_enn : ENNReal.ofReal ((volume.real B_r)⁻¹ * ∫ x in B_r, a x ∂volume) ≤
        ENNReal.ofReal (C * r ^ (-p) *
          ((volume.real A_r)⁻¹ * ∫ x in A_r, v x ^ lam ∂volume) ^ ((p - 1) / lam)) := by
      have hvol_ratio : (volume B_r)⁻¹ * volume A_r = ENNReal.ofReal ((2 : ℝ) ^ N - 1) := by
        rw [hVol_A_eq, mul_left_comm, ENNReal.inv_mul_cancel hVol_B_pos.ne' hVol_B_top.ne, mul_one]
      have hrp_eq : (c_η / r) ^ p = c_η ^ p * r ^ (-p) := by
        rw [Real.div_rpow hc_η.le hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]
      have hvolB_inv : ENNReal.ofReal (volume.real B_r)⁻¹ = (volume B_r)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hVolR_B_pos, measureReal_def,
          ENNReal.ofReal_toReal hVol_B_top.ne]
      calc ENNReal.ofReal ((volume.real B_r)⁻¹ * ∫ x in B_r, a x ∂volume)
          = (volume B_r)⁻¹ * ENNReal.ofReal (∫ x in B_r, a x ∂volume) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hVolR_B_pos.le), hvolB_inv]
        _ ≤ (volume B_r)⁻¹ * ENNReal.ofReal (((m : ℝ) * C₂) * ∫ x in A_r, G₀ x ∂volume) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hstep1)
        _ = (volume B_r)⁻¹ * (ENNReal.ofReal ((m : ℝ) * C₂) *
              ENNReal.ofReal (∫ x in A_r, G₀ x ∂volume)) := by
            rw [ENNReal.ofReal_mul (by positivity)]
        _ ≤ (volume B_r)⁻¹ * (ENNReal.ofReal ((m : ℝ) * C₂) *
              (ENNReal.ofReal (C_cac ^ ((p - 1) / p) * (c_η / r) ^ p) *
                (volume A_r * ((volume A_r)⁻¹ * I_lam) ^ ((p - 1) / lam)))) := by
            refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
            rwa [← hI_lam_rew]
        _ = (ENNReal.ofReal ((m : ℝ) * C₂) * ENNReal.ofReal (C_cac ^ ((p - 1) / p) *
              (c_η / r) ^ p) * ((volume B_r)⁻¹ * volume A_r)) *
              ((volume A_r)⁻¹ * I_lam) ^ ((p - 1) / lam) := by ring
        _ = ENNReal.ofReal (C * r ^ (-p)) *
              ENNReal.ofReal (((volume.real A_r)⁻¹ * ∫ x in A_r, v x ^ lam ∂volume) ^
                ((p - 1) / lam)) := by
            congr 1
            · rw [hvol_ratio, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp only [C]; rw [hrp_eq]; ring
            · rw [hI_lam_real, ENNReal.ofReal_rpow_of_nonneg hrhs_nn (by positivity)]
        _ = ENNReal.ofReal (C * r ^ (-p) *
              ((volume.real A_r)⁻¹ * ∫ x in A_r, v x ^ lam ∂volume) ^ ((p - 1) / lam)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (Real.rpow_nonneg hrhs_nn _))).mp hLHS_enn
  -- Step 4: send `δ_k = 1 / (k + 1) → 0⁺` via Dominated Convergence
  let seq : ℕ → ℝ := fun k ↦
    C * r ^ (-p) * ((volume.real A_r)⁻¹ * ∫ x in A_r, (u x + (1 : ℝ) / ((k : ℝ) + 1)) ^ lam
      ∂volume) ^ ((p - 1) / lam)
  have hseq_ge : ∀ k : ℕ, (volume.real B_r)⁻¹ * ∫ x in B_r, a x ∂volume ≤ seq k := fun k ↦
    hdelta (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
  have hδ_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hint_tend :
      Tendsto (fun k : ℕ ↦ ∫ x in A_r, (u x + (1 : ℝ) / ((k : ℝ) + 1)) ^ lam ∂volume) atTop
        (𝓝 (∫ x in A_r, u x ^ lam ∂volume)) := by
    have hdom : IntegrableOn (fun x ↦ 2 ^ lam * (u x ^ lam + 1)) A_r volume :=
      ((hu_lam.mono_set hA_sub).add (integrableOn_const hVol_A_top.ne)).const_mul _
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 ^ lam * (u x ^ lam + 1)) (fun k ↦ ?_) hdom (fun k ↦ ?_) ?_
    · let u₀ : ℝ^[N] → ℝ := hu_mA.mk u
      have hu₀_m : Measurable u₀ := hu_mA.stronglyMeasurable_mk.measurable
      exact ((hu₀_m.add_const ((1 : ℝ) / ((k : ℝ) + 1))).pow_const
        lam).aestronglyMeasurable.restrict.congr
        (hu_mA.ae_eq_mk.mono fun x hx ↦ by dsimp only [u₀]; rw [hx])
    · filter_upwards [ae_mono (Measure.restrict_mono hA_sub le_rfl) hu_nn] with x hux
      have hδ1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      have hpos : 0 < u x + (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      calc (u x + (1 : ℝ) / ((k : ℝ) + 1)) ^ lam ≤ (u x + 1) ^ lam :=
            Real.rpow_le_rpow hpos.le (by linarith) hlam_pos.le
        _ ≤ 2 ^ lam * (u x ^ lam + 1 ^ lam) :=
            rpow_add_le_two_rpow hlam_pos.le hux zero_le_one
        _ = 2 ^ lam * (u x ^ lam + 1) := by rw [Real.one_rpow]
    · filter_upwards [ae_mono (Measure.restrict_mono hA_sub le_rfl) hu_nn] with x _
      have hc : Continuous (fun t : ℝ ↦ t ^ lam) :=
        continuous_id.rpow_const fun _ ↦ Or.inr hlam_pos.le
      have hδ_tend' : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using hδ_tend
      have hadd : Tendsto (fun k : ℕ ↦ u x + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (u x)) := by
        simpa using (tendsto_const_nhds (x := u x)).add hδ_tend'
      simpa [Function.comp_def, one_div] using (hc.tendsto (u x)).comp hadd
  have hseq_tend : Tendsto seq atTop
      (𝓝 (C * r ^ (-p) * ((volume.real A_r)⁻¹ * ∫ x in A_r, u x ^ lam ∂volume) ^
        ((p - 1) / lam))) := by
    have hpow_c : Continuous (fun t : ℝ ↦ t ^ ((p - 1) / lam)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
    exact tendsto_const_nhds.mul
      ((hpow_c.tendsto _).comp (tendsto_const_nhds.mul hint_tend))
  exact ge_of_tendsto hseq_tend (Eventually.of_forall hseq_ge)

end AnnularCaccioppoli

/-! ### 3. Non-vacuity witness on ℝ¹ -/

section Witness

/-- Concrete non-vacuity witness for `caratheodory_negPow_caccioppoli` and
`caratheodory_annular_caccioppoli` on `Ω = B₁(0) ⊆ ℝ¹` with `p = 2`, the 2-Laplace vector
field `A(x, ξ) = ‖ξ‖^0 • ξ`, `u(x) = 1 - (x 0)^2`, `a ≡ 2`, `x₀ = 0`, `r = 1 / 4`, and
`lam = 2`: all hypotheses are jointly satisfied and the left-hand average is `2 > 0`. -/
theorem exists_caratheodory_annular_caccioppoli_witness :
    let Ω : Opens ℝ^[1] := ⟨Metric.ball 0 1, isOpen_ball⟩
    let A : ℝ^[1] → ℝ^[1] → ℝ^[1] := fun _ ξ ↦ ‖ξ‖ ^ ((2 : ℝ) - 2) • ξ
    let u : ℝ^[1] → ℝ := fun x ↦ 1 - (x 0) ^ 2
    let a : ℝ^[1] → ℝ := fun _ ↦ 2
    let r : ℝ := 1 / 4
    IsCaratheodoryPElliptic (Ω : Set ℝ^[1]) A 2 1 1 ∧
      IsCaratheodoryEllipticSupersol Ω A 2 u (∇ u) a ∧
      0 < r ∧ Metric.ball (0 : ℝ^[1]) (2 * r) ⊆ (Ω : Set ℝ^[1]) ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[1]) (2 * r))), 0 ≤ u x) ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[1]) (2 * r))), 0 ≤ a x) ∧
      IntegrableOn (fun x ↦ u x ^ (2 : ℝ)) (Metric.ball (0 : ℝ^[1]) (2 * r)) volume ∧
      0 < (volume.real (Metric.ball (0 : ℝ^[1]) r))⁻¹ *
        ∫ x in Metric.ball (0 : ℝ^[1]) r, a x ∂volume := by
  intro Ω A u a r
  have hA : IsCaratheodoryPElliptic (Ω : Set ℝ^[1]) A 2 1 1 :=
    isCaratheodoryPElliptic_pLaplace (Ω : Set ℝ^[1]) (by norm_num)
  let e₀ : ℝ^[1] := EuclideanSpace.single 0 1
  let coord : ℝ^[1] →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hu_cd : ContDiff ℝ 1 u := contDiff_const.sub (coord.contDiff.pow 2)
  have hloc : IsLocW1pOn 2 Ω u (∇ u) := IsLocW1pOn.of_contDiffOn (by norm_num) hu_cd.contDiffOn
  have hgrad_u : ∀ x : ℝ^[1], ∇ u x = (-2 * x 0) • e₀ := fun x ↦ by
    have hcomp : u = (fun t : ℝ ↦ 1 - t ^ 2) ∘ coord := rfl
    have hfd : HasFDerivAt u ((-2 * x 0) • coord) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x 0) (x 0) := by
        simpa [mul_comm, neg_mul] using ((hasDerivAt_pow 2 (x 0)).const_sub 1)
      rw [hcomp]
      exact hd.comp_hasFDerivAt x coord.hasFDerivAt
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_gradient_left, hfd.fderiv, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp [coord]
  have hA_eq : ∀ ξ : ℝ^[1], A 0 ξ = ξ := fun ξ ↦ by
    dsimp only [A]; rw [sub_self, Real.rpow_zero, one_smul]
  have hsol : IsCaratheodoryEllipticSupersol Ω A 2 u (∇ u) a := by
    refine isCaratheodoryEllipticSupersol_iff.mpr
      ⟨hloc, locallyIntegrableOn_const 2, fun φ _ ↦ ?_⟩
    have hcontA : Continuous (fun x ↦ ⟪A x (∇ u x), ∇ (φ : ℝ^[1] → ℝ) x⟫_ℝ) := by
      simp_rw [show ∀ x : ℝ^[1], A x (∇ u x) = ∇ u x from fun x ↦ hA_eq (∇ u x)]
      exact ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hu_cd.continuous_fderiv one_ne_zero)).inner
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero))
    have hcsA : HasCompactSupport (fun x ↦ ⟪A x (∇ u x), ∇ (φ : ℝ^[1] → ℝ) x⟫_ℝ) :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
        by_contra hnot; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot])
    have hiA := (hcontA.integrable_of_hasCompactSupport (μ := volume) hcsA).integrableOn
      (s := (Ω : Set ℝ^[1]))
    have hia := ((show Continuous (fun x ↦ a x * φ x) from
      continuous_const.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
      (μ := volume) φ.hasCompactSupport.mul_left).integrableOn (s := (Ω : Set ℝ^[1]))
    refine ⟨hiA, hia, ?_⟩
    let w : ℝ^[1] → ℝ := fun x ↦ -2 * x 0
    have hw_cont : Continuous w := continuous_const.mul coord.continuous
    have hw_weak : HasWeakLineDerivOn volume Ω w (fun _ ↦ (-2 : ℝ)) e₀ := by
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        ((hw_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn _)
        ((continuous_const.locallyIntegrable (μ := volume)).locallyIntegrableOn _)
        fun x _ ↦ ?_
      have hw_comp : w = (fun t : ℝ ↦ -2 * t) ∘ coord := rfl
      have hd : HasFDerivAt w ((-2 : ℝ) • coord) x := by
        rw [hw_comp]
        simpa using ((hasDerivAt_id (x 0)).const_mul (-2)).comp_hasFDerivAt x
          coord.hasFDerivAt
      simpa [coord, e₀] using hd.hasLineDerivAt e₀
    have h1 : ∫ x in (Ω : Set ℝ^[1]), ⟪A x (∇ u x), ∇ (φ : ℝ^[1] → ℝ) x⟫_ℝ ∂volume =
        ∫ x, lineDeriv ℝ (φ : ℝ^[1] → ℝ) x e₀ • w x ∂volume := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [gradient, fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (φ.tsupport_subset hm)]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hA_eq, hgrad_u x, real_inner_smul_left, real_inner_comm, inner_gradient_left,
        ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, smul_eq_mul, mul_comm]
    have h2 : ∫ x in (Ω : Set ℝ^[1]), a x * φ x ∂volume =
        -(∫ x, (φ : ℝ^[1] → ℝ) x • (-2 : ℝ) ∂volume) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm), mul_zero]]
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [a]; simp [smul_eq_mul, mul_comm]
    rw [h1, hw_weak.integral_lineDeriv_smul_eq_neg_integral_smul φ, h2]
  have hr : 0 < r := by dsimp only [r]; norm_num
  have hB2Ω : Metric.ball (0 : ℝ^[1]) (2 * r) ⊆ (Ω : Set ℝ^[1]) :=
    Metric.ball_subset_ball (by dsimp only [r]; norm_num)
  have hu_nn : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[1]) (2 * r))), 0 ≤ u x := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx_le : |x 0| < 2 * r := by
      have hn : ‖x‖ < 2 * r := by simpa [Metric.mem_ball, dist_zero_right] using hx
      exact (PiLp.norm_apply_le x 0).trans_lt hn
    have hsq : (x 0) ^ 2 < 1 := by
      have ha : |x 0| < 1 := hx_le.trans (by dsimp only [r]; norm_num)
      have hsq_abs : |x 0| ^ 2 < 1 := by nlinarith [abs_nonneg (x 0)]
      rwa [sq_abs] at hsq_abs
    dsimp only [u]; linarith
  have ha_nn : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[1]) (2 * r))), 0 ≤ a x :=
    Eventually.of_forall fun _ ↦ by dsimp only [a]; norm_num
  have hu_int : IntegrableOn (fun x ↦ u x ^ (2 : ℝ)) (Metric.ball (0 : ℝ^[1]) (2 * r)) volume :=
    (hu_cd.continuous.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall
  have hVol_pos : 0 < volume.real (Metric.ball (0 : ℝ^[1]) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  have hLHS_pos : 0 < (volume.real (Metric.ball (0 : ℝ^[1]) r))⁻¹ *
      ∫ x in Metric.ball (0 : ℝ^[1]) r, a x ∂volume := by
    have heq : (volume.real (Metric.ball (0 : ℝ^[1]) r))⁻¹ *
        ∫ x in Metric.ball (0 : ℝ^[1]) r, a x ∂volume = 2 := by
      rw [setIntegral_const, smul_eq_mul]
      field_simp [hVol_pos.ne']
    rw [heq]; norm_num
  exact ⟨hA, hsol, hr, hB2Ω, hu_nn, ha_nn, hu_int, hLHS_pos⟩

end Witness

end EllipticPDE

end
