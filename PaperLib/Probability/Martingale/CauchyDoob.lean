module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.Holder

/-!
# Cauchy–Doob Maximal Inequality on Concentric Disks

This module establishes the Cauchy–Doob $L^q$ ($q > 1$) maximal inequality on concentric closed
complex disks for families of complex-valued martingales that are holomorphic on an open planar
domain $\mathcal{O} \subseteq \mathbb{C}$, under standard Lean axioms:

1. **Measurability of disk running maxima**: for any nonnegative Carathéodory family on a closed
   disk $\overline{B}(z_0, r)$, its pointwise supremum over $\overline{B}(z_0, r)$ is
   measurable (via restriction to a countable dense sequence). In particular, the running maximum
   $\omega \mapsto \sup_{z \in \overline{B}(z_0, r)} \max_{n \le m \le N}
   \|M_m(\omega, z) - M_n(\omega, z)\|$ is measurable for an adapted holomorphic family.
2. **Concentric-disk Cauchy–Doob $L^q$ maximal inequality**: combining Cauchy's integral formula on
   $\partial B(z_0, 2 r)$ with Jensen's inequality on $[0, 2\pi]$, Tonelli's theorem, and Doob's
   $L^q$ maximal inequality from `PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob`,
   we establish lower-integral (`ℝ≥0∞`), integrability, and Bochner-integral bounds for
   $\mathbb{E}[(\sup_{z \in \overline{B}(z_0, r)} \max_{n \le m \le N}
   \|M_m(z) - M_n(z)\|)^q]$ in terms of the circular average of $\mathbb{E}[\|M_N - M_n\|^q]$
   over $\partial B(z_0, 2 r)$.

## Main declarations

* `ProbabilityTheory.measurable_sSup_closedBall`: measurability of the closed-disk supremum of a
  nonnegative Carathéodory family on $\overline{B}(z_0, r)$.
* `ProbabilityTheory.measurable_sup_closedBall_max_sub`: measurability of the closed-disk running
  maximum $\sup_{z \in \overline{B}(z_0, r)} \max_{n \le m \le N} \|M_m(\omega, z) -
  M_n(\omega, z)\|$.
* `ProbabilityTheory.lintegral_sup_closedBall_max_sub_rpow_le`: lower-integral (`ℝ≥0∞`)
  Cauchy–Doob $L^q$ maximal inequality on concentric disks (without outer integrability
  assumptions).
* `ProbabilityTheory.integrable_sup_closedBall_max_sub_rpow`: $L^q$-integrability of the
  closed-disk running maximum when the boundary-circle $L^q$ profile is interval-integrable.
* `ProbabilityTheory.integral_sup_closedBall_max_sub_rpow_le`: Bochner-integral Cauchy–Doob $L^q$
  maximal inequality on concentric disks.

## References

* Emmanuel Kammerer, *Depth profile of depth-weighted trees with bounded weights*,
  arXiv:2607.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Measurability of closed-disk running maxima -/

section Measurability

private lemma circleMap_two_mul_eq (z₀ : ℂ) (r θ : ℝ) :
    circleMap z₀ (2 * r) θ = z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ) := by
  simp [circleMap, mul_comm]

/-- Measurability of the closed-disk supremum of a nonnegative Carathéodory family on
$\overline{B}(z_0, r)$, obtained by restricting to a countable dense sequence. -/
theorem measurable_sSup_closedBall {Ω : Type*} {mΩ : MeasurableSpace Ω} {z₀ : ℂ} {r : ℝ}
    (hr : 0 ≤ r) {g : Ω → ℂ → ℝ} (hg_nn : ∀ ω z, z ∈ Metric.closedBall z₀ r → 0 ≤ g ω z)
    (hg_cont : ∀ ω, ContinuousOn (g ω) (Metric.closedBall z₀ r))
    (hg_meas : ∀ z ∈ Metric.closedBall z₀ r, Measurable (fun ω ↦ g ω z)) :
    Measurable (fun ω ↦ sSup (g ω '' Metric.closedBall z₀ r)) := by
  let D : Set ℂ := Metric.closedBall z₀ r
  have : Nonempty D := (Metric.nonempty_closedBall.mpr hr).to_subtype
  let dseq : ℕ → D := TopologicalSpace.denseSeq D
  let Y : Ω → ℝ≥0∞ := fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (g ω (dseq k).val)
  have h_eq : (fun ω ↦ sSup (g ω '' D)) = fun ω ↦ (Y ω).toReal := by
    ext ω
    have hbdd := ((isCompact_closedBall z₀ r).image_of_continuousOn (hg_cont ω)).bddAbove
    have hsup_nn : 0 ≤ sSup (g ω '' D) :=
      Real.sSup_nonneg fun _ ⟨z, hz, h⟩ ↦ h ▸ hg_nn ω z hz
    have hY_le : Y ω ≤ ENNReal.ofReal (sSup (g ω '' D)) :=
      iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd (mem_image_of_mem _
          (dseq k).property))
    have hY_fin : Y ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hY_le
    have hY_eq : Y ω = ENNReal.ofReal (sSup (g ω '' D)) := by
      refine le_antisymm hY_le ((ENNReal.ofReal_le_iff_le_toReal hY_fin).mpr
        (csSup_le ((Metric.nonempty_closedBall.mpr hr).image _) ?_))
      rintro _ ⟨z, hz, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp ((hg_cont ω) z hz) ε hε
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
        Metric.mem_closure_iff.mp (TopologicalSpace.denseRange_denseSeq D ⟨z, hz⟩) δ hδ
      have hlt := hδ_lt (dseq k).property (dist_comm (dseq k).val z ▸ hk)
      rw [Real.dist_eq] at hlt
      have hreal := (ENNReal.ofReal_le_iff_le_toReal hY_fin).mp
        (le_iSup (fun j : ℕ ↦ ENNReal.ofReal (g ω (dseq j).val)) k)
      linarith [(abs_lt.mp hlt).1]
    rw [hY_eq, ENNReal.toReal_ofReal hsup_nn]
  rw [h_eq]
  exact (Measurable.iSup fun k ↦ ENNReal.measurable_ofReal.comp
    (hg_meas (dseq k).val (dseq k).property)).ennreal_toReal

/-- Measurability of the closed-disk running maximum
$\omega \mapsto \sup_{z \in \overline{B}(z_0, r)} \max_{n \le m \le N} \|M_m(\omega, z) -
M_n(\omega, z)\|$ for a holomorphic adapted family. -/
theorem measurable_sup_closedBall_max_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ} {M : ℕ → Ω → ℂ → ℂ} {n₀ n N : ℕ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall z₀ r ⊆ 𝒪) (hn₀ : n₀ ≤ n) (hnN : n ≤ N)
    (hHol : ∀ k ≥ n₀, ∀ ω, DifferentiableOn ℂ (M k ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ k ≥ n₀, StronglyMeasurable[𝒢 k] (fun ω ↦ M k ω z)) :
    Measurable (fun ω ↦ sSup ((fun z ↦ (Finset.Icc n N).sup'
      (Finset.nonempty_Icc.mpr hnN) (fun m ↦ ‖M m ω z - M n ω z‖)) ''
        Metric.closedBall z₀ r)) := by
  have hne : (Finset.Icc n N).Nonempty := Finset.nonempty_Icc.mpr hnN
  refine measurable_sSup_closedBall hr.le (fun ω z _ ↦ (norm_nonneg _).trans
    (Finset.le_sup' (f := fun m ↦ ‖M m ω z - M n ω z‖) (Finset.mem_Icc.mpr ⟨le_rfl, hnN⟩)))
    (fun ω ↦ ?_) (fun z hz ↦ ?_)
  · rw [show (fun z ↦ (Finset.Icc n N).sup' hne fun m ↦ ‖M m ω z - M n ω z‖) =
        (Finset.Icc n N).sup' hne (fun m z ↦ ‖M m ω z - M n ω z‖) by
      ext z; exact (Finset.sup'_apply hne (fun m w ↦ ‖M m ω w - M n ω w‖) z).symm]
    exact Finset.sup'_induction _ _ (p := fun h : ℂ → ℝ ↦ ContinuousOn h (Metric.closedBall z₀ r))
      (fun _ hf₁ _ hf₂ ↦ hf₁.sup hf₂) fun m hm ↦
        (((hHol m (hn₀.trans (Finset.mem_Icc.mp hm).1) ω).continuousOn.sub
          (hHol n hn₀ ω).continuousOn).mono hsub).norm
  · rw [show (fun ω ↦ (Finset.Icc n N).sup' hne fun m ↦ ‖M m ω z - M n ω z‖) =
        (Finset.Icc n N).sup' hne (fun m ω ↦ ‖M m ω z - M n ω z‖) by
      ext ω; exact (Finset.sup'_apply hne (fun m ω' ↦ ‖M m ω' z - M n ω' z‖) ω).symm]
    exact Finset.sup'_induction _ _ (p := fun h : Ω → ℝ ↦ Measurable h)
      (fun _ hf₁ _ hf₂ ↦ hf₁.sup hf₂) fun m hm ↦
        (((hMeas z (hsub hz) m (hn₀.trans (Finset.mem_Icc.mp hm).1)).mono (𝒢.le m)).sub
          ((hMeas z (hsub hz) n hn₀).mono (𝒢.le n))).norm.measurable

end Measurability

/-! ### 2. Concentric-disk Cauchy–Doob $L^q$ maximal inequalities -/

section CauchyDoobMaximal

private lemma lintegral_swap_ofReal_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {G : β → α → ℝ} (hG : Measurable (Function.uncurry G)) :
    (∫⁻ ω, (∫⁻ θ, ENNReal.ofReal (G θ ω) ∂ν) ∂μ) =
      ∫⁻ θ, (∫⁻ ω, ENNReal.ofReal (G θ ω) ∂μ) ∂ν :=
  lintegral_lintegral_swap
    (ENNReal.measurable_ofReal.comp (hG.comp measurable_swap)).aemeasurable

private lemma sup_max_sub_rpow_pointwise_le {𝒪 : Set ℂ} {f : ℕ → ℂ → ℂ} {n N : ℕ}
    {z₀ : ℂ} {r q : ℝ} (hr : 0 < r) (hsub : Metric.closedBall z₀ (2 * r) ⊆ 𝒪) (hq : 1 < q)
    (hnN : n ≤ N) (hHol : ∀ m ∈ Finset.Icc n N, DifferentiableOn ℂ (f m) 𝒪) :
    (sSup ((fun z ↦ (Finset.Icc n N).sup' (Finset.nonempty_Icc.mpr hnN)
        (fun m ↦ ‖f m z - f n z‖)) '' Metric.closedBall z₀ r)) ^ q ≤
      (2 : ℝ) ^ q * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Finset.Icc n N).sup' (Finset.nonempty_Icc.mpr hnN)
          (fun m ↦ ‖f m (circleMap z₀ (2 * r) θ) - f n (circleMap z₀ (2 * r) θ)‖)) ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hne : (Finset.Icc n N).Nonempty := Finset.nonempty_Icc.mpr hnN
  have hn_mem : n ∈ Finset.Icc n N := Finset.mem_Icc.mpr ⟨le_rfl, hnN⟩
  let G : ℝ → ℝ := fun θ ↦
    (Finset.Icc n N).sup' hne
      fun m ↦ ‖f m (circleMap z₀ (2 * r) θ) - f n (circleMap z₀ (2 * r) θ)‖
  have hG_nn : ∀ θ, 0 ≤ G θ := fun θ ↦
    (norm_nonneg _).trans (Finset.le_sup' (f := fun m ↦
      ‖f m (circleMap z₀ (2 * r) θ) - f n (circleMap z₀ (2 * r) θ)‖) hn_mem)
  have hcm_sphere : ∀ θ, ‖circleMap z₀ (2 * r) θ - z₀‖ = 2 * r := fun θ ↦ by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (mul_pos two_pos hr)]
  have hcm_mem : ∀ θ, circleMap z₀ (2 * r) θ ∈ 𝒪 := fun θ ↦
    hsub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, hcm_sphere θ]))
  have hG_cont : Continuous G := by
    rw [show G = (Finset.Icc n N).sup' hne
        (fun m θ ↦ ‖f m (circleMap z₀ (2 * r) θ) - f n (circleMap z₀ (2 * r) θ)‖) by
      ext θ; exact (Finset.sup'_apply hne
        (fun m t ↦ ‖f m (circleMap z₀ (2 * r) t) - f n (circleMap z₀ (2 * r) t)‖) θ).symm]
    refine Finset.sup'_induction _ _ (p := fun h : ℝ → ℝ ↦ Continuous h)
      (fun _ hf₁ _ hf₂ ↦ hf₁.sup hf₂) fun m hm ↦ continuous_norm.comp
        ((((hHol m hm).continuousOn).sub ((hHol n hn_mem).continuousOn)).comp_continuous
          (continuous_circleMap z₀ (2 * r)) hcm_mem)
  have h_bound_z : ∀ z ∈ Metric.closedBall z₀ r, ∀ m ∈ Finset.Icc n N,
      ‖f m z - f n z‖ ≤ 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ) := by
    intro z hz m hm
    let g : ℂ → ℂ := fun w ↦ f m w - f n w
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall z₀ (2 * r)) :=
      ((hHol m hm).sub (hHol n hn_mem)).mono hsub
    have hnorm_eq : 2 * Real.pi * ‖g z‖ = ‖∮ w in C(z₀, 2 * r), (w - z)⁻¹ • g w‖ := by
      rw [hg_diff.circleIntegral_sub_inv_smul (Metric.closedBall_subset_ball (by linarith) hz),
        norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hdist_ge : ∀ θ, r ≤ ‖circleMap z₀ (2 * r) θ - z‖ := fun θ ↦ by
      have htri := norm_sub_norm_le (circleMap z₀ (2 * r) θ - z₀) (z - z₀)
      rw [sub_sub_sub_cancel_right, hcm_sphere θ] at htri
      linarith [show ‖z - z₀‖ ≤ r by simpa [dist_eq_norm] using hz]
    have h_int_norm : ‖∮ w in C(z₀, 2 * r), (w - z)⁻¹ • g w‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * G θ := by
      rw [circleIntegral]
      refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
        (intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_
          ((hG_cont.const_mul 2).intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ ?_)
      · refine ContinuousOn.intervalIntegrable fun θ _ ↦ ?_
        have hgc : ContinuousAt (fun t ↦ g (circleMap z₀ (2 * r) t)) θ :=
          (hg_diff.continuousOn.comp_continuous (continuous_circleMap z₀ (2 * r)) fun t ↦
            Metric.mem_closedBall.mpr (by rw [dist_eq_norm, hcm_sphere t])).continuousAt
        have hderiv : ContinuousAt (deriv (circleMap z₀ (2 * r))) θ := by
          rw [funext (deriv_circleMap z₀ (2 * r))]
          exact ((continuous_circleMap 0 (2 * r)).mul continuous_const).continuousAt
        exact (hderiv.smul ((((continuous_circleMap z₀ (2 * r)).sub continuous_const).continuousAt
          |>.inv₀ (norm_pos_iff.mp (hr.trans_le (hdist_ge θ)))).smul hgc)).norm.continuousWithinAt
      · rw [norm_smul, norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
          norm_circleMap_zero, abs_of_pos (mul_pos two_pos hr), norm_inv]
        have hinv_le : ‖circleMap z₀ (2 * r) θ - z‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr (hdist_ge θ)
        have hg_le : ‖g (circleMap z₀ (2 * r) θ)‖ ≤ G θ := Finset.le_sup' (f := fun k ↦
          ‖f k (circleMap z₀ (2 * r) θ) - f n (circleMap z₀ (2 * r) θ)‖) hm
        calc 2 * r * (‖circleMap z₀ (2 * r) θ - z‖⁻¹ * ‖g (circleMap z₀ (2 * r) θ)‖)
            ≤ 2 * r * (r⁻¹ * G θ) := by gcongr
          _ = 2 * G θ := by field_simp [hr.ne']
    rw [intervalIntegral.integral_const_mul] at h_int_norm
    have hdiv := mul_le_mul_of_nonneg_left (hnorm_eq.trans_le h_int_norm)
      (inv_nonneg.mpr Real.two_pi_pos.le)
    rwa [inv_mul_cancel_left₀ Real.two_pi_pos.ne',
      show (2 * Real.pi)⁻¹ * (2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ) =
        2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ) by ring] at hdiv
  set A : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ
  have hA_nn : 0 ≤ A := mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hG_nn θ)
  have hsSup_le : sSup ((fun z ↦ (Finset.Icc n N).sup' hne (fun m ↦ ‖f m z - f n z‖)) ''
      Metric.closedBall z₀ r) ≤ 2 * A :=
    Real.sSup_le (by
      rintro _ ⟨z, hz, rfl⟩; exact Finset.sup'_le hne _ fun m hm ↦ h_bound_z z hz m hm)
      (mul_nonneg zero_le_two hA_nn)
  have hsSup_nn : 0 ≤ sSup ((fun z ↦ (Finset.Icc n N).sup' hne (fun m ↦ ‖f m z - f n z‖)) ''
      Metric.closedBall z₀ r) :=
    Real.sSup_nonneg fun y hy ↦ by
      rcases hy with ⟨z, _, rfl⟩
      exact (norm_nonneg _).trans (Finset.le_sup' (f := fun m ↦ ‖f m z - f n z‖) hn_mem)
  have hrpow_le : (sSup ((fun z ↦ (Finset.Icc n N).sup' hne (fun m ↦ ‖f m z - f n z‖)) ''
      Metric.closedBall z₀ r)) ^ q ≤ (2 : ℝ) ^ q * A ^ q :=
    (Real.rpow_le_rpow hsSup_nn hsSup_le hq0.le).trans_eq (Real.mul_rpow zero_le_two hA_nn)
  have hjensen : A ^ q ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ ^ q := by
    let t : Set ℝ := Set.Ioc 0 (2 * Real.pi)
    have hvol : volume t = ENNReal.ofReal (2 * Real.pi) := by simp [t, Real.volume_Ioc]
    have hconv := (convexOn_rpow hq.le).map_set_average_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le) isClosed_Ici
      (hvol ▸ (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne') (hvol ▸ ENNReal.ofReal_ne_top)
      (Eventually.of_forall fun θ ↦ mem_Ici.mpr (hG_nn θ)) hG_cont.integrableOn_Ioc
      (hG_cont.rpow_const fun _ ↦ Or.inr hq0.le).integrableOn_Ioc
    have hvol_real : (volume.restrict t).real Set.univ = 2 * Real.pi := by
      rw [Measure.real, Measure.restrict_apply_univ, hvol,
        ENNReal.toReal_ofReal Real.two_pi_pos.le]
    simpa only [Function.comp_def, average_eq, hvol_real, smul_eq_mul, t,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le] using hconv
  exact hrpow_le.trans (mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg zero_le_two q))

private lemma rpow_finset_sup'_eq {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) {q : ℝ} (hq : 0 ≤ q) :
    (s.sup' hne a) ^ q = s.sup' hne (fun i ↦ a i ^ q) := by
  refine le_antisymm ?_
    (Finset.sup'_le hne _ fun i hi ↦ Real.rpow_le_rpow (ha i hi) (Finset.le_sup' a hi) hq)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hne a
  rw [hmax]; exact Finset.le_sup' (f := fun i ↦ a i ^ q) hi₀

private lemma integral_max_sub_rpow_le_doob {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → ℂ} {n N : ℕ}
    {q : ℝ} (hq : 1 < q) (hnN : n ≤ N)
    (hMeas : ∀ k ∈ Finset.Icc n N, StronglyMeasurable[𝒢 k] (M k))
    (hLp : ∀ k ∈ Finset.Icc n N, MemLp (M k) (ENNReal.ofReal q) P)
    (hMart : ∀ k ∈ Finset.Ico n N, P[fun ω ↦ M (k + 1) ω - M k ω | 𝒢 k] =ᵐ[P] 0) :
    Integrable (fun ω ↦ ((Finset.Icc n N).sup' (Finset.nonempty_Icc.mpr hnN)
        (fun m ↦ ‖M m ω - M n ω‖)) ^ q) P ∧
      ∫ ω, ((Finset.Icc n N).sup' (Finset.nonempty_Icc.mpr hnN)
          (fun m ↦ ‖M m ω - M n ω‖)) ^ q ∂P ≤
        (q / (q - 1)) ^ q * ∫ ω, ‖M N ω - M n ω‖ ^ q ∂P := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hn_mem : n ∈ Finset.Icc n N := Finset.mem_Icc.mpr ⟨le_rfl, hnN⟩
  set T : ℕ := N - n
  have h_mem : ∀ j : ℕ, n + min j T ∈ Finset.Icc n N := fun j ↦
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let 𝒢' : Filtration ℕ mΩ :=
    { seq := fun j ↦ 𝒢 (n + min j T)
      mono' := fun _ _ hij ↦ 𝒢.mono (Nat.add_le_add_left (min_le_min_right T hij) n)
      le' := fun _ ↦ 𝒢.le _ }
  let Y : ℕ → Ω → ℂ := fun j ω ↦ M (n + min j T) ω - M n ω
  have hY_adp : StronglyAdapted 𝒢' Y := fun j ↦
    (hMeas _ (h_mem j)).sub ((hMeas n hn_mem).mono (𝒢.mono (by omega)))
  have hY_lp : ∀ j, MemLp (Y j) (ENNReal.ofReal q) P := fun j ↦
    (hLp _ (h_mem j)).sub (hLp n hn_mem)
  have hY_int : ∀ j, Integrable (Y j) P := fun j ↦
    (hY_lp j).integrable (by rw [ENNReal.one_le_ofReal]; exact hq.le)
  have hY_mart : Martingale Y 𝒢' P := by
    refine martingale_nat hY_adp hY_int fun j ↦ ?_
    rcases lt_or_ge j T with hjT | hjT
    · have hj1 : min j T = j := min_eq_left hjT.le
      have hj2 : min (j + 1) T = j + 1 := min_eq_left (Nat.succ_le_of_lt hjT)
      have hdiff_eq : Y (j + 1) = Y j + fun ω ↦ M (n + j + 1) ω - M (n + j) ω := by
        ext ω; simp [Y, hj1, hj2, Nat.add_assoc, sub_add_sub_cancel']
      have hinc_int : Integrable (fun ω ↦ M (n + j + 1) ω - M (n + j) ω) P :=
        ((hLp _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).sub
          (hLp _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le)
      have hce_yj := condExp_of_stronglyMeasurable (𝒢'.le j) (hY_adp j) (hY_int j)
      have hce_inc : P[fun ω ↦ M (n + j + 1) ω - M (n + j) ω | 𝒢' j] =ᵐ[P] 0 := by
        dsimp [𝒢']; rw [hj1]; exact hMart (n + j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [hdiff_eq]
      filter_upwards [condExp_add (hY_int j) hinc_int (𝒢' j), hce_inc] with ω ha hz
      rw [ha, Pi.add_apply, hce_yj, hz, Pi.zero_apply, add_zero]
    · have heq : Y (j + 1) = Y j := by
        ext ω; simp [Y, min_eq_right hjT, min_eq_right (hjT.trans (Nat.le_succ j))]
      rw [heq, condExp_of_stronglyMeasurable (𝒢'.le j) (hY_adp j) (hY_int j)]
  let S : ℕ → Ω → ℝ := fun j ω ↦ ‖Y j ω‖
  have hS_sub : Submartingale S 𝒢' P :=
    ⟨fun j ↦ (hY_adp j).norm, fun {i j} hij ↦ by
      filter_upwards [norm_condExp_le (m := 𝒢' i) (Y j), hY_mart.condExp_ae_eq hij] with ω h1 h2
      simpa only [S, h2] using h1, fun j ↦ (hY_int j).norm⟩
  have hS_sup_eq : ∀ ω, partialSups S T ω =
      (Finset.Icc n N).sup' (Finset.nonempty_Icc.mpr hnN) (fun m ↦ ‖M m ω - M n ω‖) :=
    fun ω ↦ by
      rw [Pi.partialSups_apply, partialSups_eq_sup'_range]
      refine le_antisymm
        (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' (f := fun m ↦ ‖M m ω - M n ω‖) (h_mem j))
        (Finset.sup'_le _ _ fun m hm ↦ ?_)
      rcases Finset.mem_Icc.mp hm with ⟨hnm, hmN⟩
      have hm_eq : n + min (m - n) T = m := by omega
      simpa only [S, Y, hm_eq] using
        Finset.le_sup' (f := fun j ↦ S j ω) (Finset.mem_range.mpr (by omega : m - n < T + 1))
  have hST_eq : S T = fun ω ↦ ‖M N ω - M n ω‖ := by
    ext ω; simp [S, Y, T, Nat.add_sub_of_le hnN]
  have hdoob := hS_sub.integral_rpow_partialSups_le_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) T (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hq (by simpa only [S] using (hY_lp T).norm)
  rw [hST_eq] at hdoob
  have hint_sup : Integrable (fun ω ↦ ((Finset.Icc n N).sup' (Finset.nonempty_Icc.mpr hnN)
      (fun m ↦ ‖M m ω - M n ω‖)) ^ q) P := by
    rw [show (fun ω ↦ ((Finset.Icc n N).sup' (Finset.nonempty_Icc.mpr hnN)
        (fun m ↦ ‖M m ω - M n ω‖)) ^ q) = (Finset.Icc n N).sup' (Finset.nonempty_Icc.mpr hnN)
        (fun m ω ↦ ‖M m ω - M n ω‖ ^ q) by
      ext ω; rw [rpow_finset_sup'_eq _ _ _ (fun _ _ ↦ norm_nonneg _) hq0.le, Finset.sup'_apply]]
    exact Finset.sup'_induction _ _ (p := fun g : Ω → ℝ ↦ Integrable g P)
      (fun _ hf _ hg ↦ hf.sup hg) fun m hm ↦ by
        simpa only [ENNReal.toReal_ofReal hq0.le, Pi.sub_apply] using
          ((hLp m hm).sub (hLp n hn_mem)).integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
  exact ⟨hint_sup, by simpa only [hS_sup_eq] using hdoob⟩

/-- Lower-integral (`ℝ≥0∞`) Cauchy–Doob $L^q$ maximal inequality on concentric disks: requires no
auxiliary outer integrability hypothesis since Tonelli's theorem applies in `[0, ∞]`. -/
theorem lintegral_sup_closedBall_max_sub_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {z₀ : ℂ} {r q : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall z₀ (2 * r) ⊆ 𝒪) (hq : 1 < q)
    (hHol : ∀ k ≥ n₀, ∀ ω, DifferentiableOn ℂ (M k ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ k ≥ n₀, StronglyMeasurable[𝒢 k] (fun ω ↦ M k ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ k ≥ n₀, MemLp (fun ω ↦ M k ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ k ≥ n₀, P[fun ω ↦ M (k + 1) ω z | 𝒢 k] =ᵐ[P] fun ω ↦ M k ω z)
    {n N : ℕ} (hn₀ : n₀ ≤ n) (hnN : n ≤ N) :
    (∫⁻ ω, ENNReal.ofReal ((sSup ((fun z ↦ (Finset.Icc n N).sup' (Finset.nonempty_Icc.mpr hnN)
        (fun m ↦ ‖M m ω z - M n ω z‖)) '' Metric.closedBall z₀ r)) ^ q) ∂P) ≤
      ENNReal.ofReal ((2 * (q / (q - 1))) ^ q * (2 * Real.pi)⁻¹) *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (∫ ω,
            ‖M N ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
              M n ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hne : (Finset.Icc n N).Nonempty := Finset.nonempty_Icc.mpr hnN
  let G : ℝ → Ω → ℝ := fun θ ω ↦
    ((Finset.Icc n N).sup' hne
      fun m ↦ ‖M m ω (circleMap z₀ (2 * r) θ) - M n ω (circleMap z₀ (2 * r) θ)‖) ^ q
  have hcm_mem : ∀ θ, circleMap z₀ (2 * r) θ ∈ 𝒪 := fun θ ↦
    hsub (Metric.sphere_subset_closedBall (by simp [abs_of_pos (mul_pos two_pos hr)]))
  have hG_cont : ∀ ω, Continuous (fun θ ↦ G θ ω) := fun ω ↦ by
    rw [show (fun θ ↦ G θ ω) = fun θ ↦ ((Finset.Icc n N).sup' hne (fun m t ↦
        ‖M m ω (circleMap z₀ (2 * r) t) - M n ω (circleMap z₀ (2 * r) t)‖) θ) ^ q by
      ext θ; simp [G, Finset.sup'_apply]]
    refine (Finset.sup'_induction _ _ (p := fun h : ℝ → ℝ ↦ Continuous h)
      (fun _ hf₁ _ hf₂ ↦ hf₁.sup hf₂) fun m hm ↦ continuous_norm.comp
        ((((hHol m (hn₀.trans (Finset.mem_Icc.mp hm).1) ω).continuousOn).sub
          ((hHol n hn₀ ω).continuousOn)).comp_continuous
            (continuous_circleMap z₀ (2 * r)) hcm_mem)).rpow_const fun _ ↦ Or.inr hq0.le
  have hG_meas_θ : ∀ θ, Measurable (G θ) := fun θ ↦ by
    rw [show G θ = fun ω ↦ ((Finset.Icc n N).sup' hne (fun m ω' ↦
        ‖M m ω' (circleMap z₀ (2 * r) θ) - M n ω' (circleMap z₀ (2 * r) θ)‖) ω) ^ q by
      ext ω; simp [G, Finset.sup'_apply]]
    refine (Finset.sup'_induction _ _ (p := fun h : Ω → ℝ ↦ Measurable h)
      (fun _ hf₁ _ hf₂ ↦ hf₁.sup hf₂) fun m hm ↦
        (((hMeas _ (hcm_mem θ) m (hn₀.trans (Finset.mem_Icc.mp hm).1)).mono (𝒢.le m)).sub
          ((hMeas _ (hcm_mem θ) n hn₀).mono (𝒢.le n))).norm.measurable).pow_const q
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hpt : ∀ ω, ENNReal.ofReal ((sSup ((fun z ↦ (Finset.Icc n N).sup' hne
      (fun m ↦ ‖M m ω z - M n ω z‖)) '' Metric.closedBall z₀ r)) ^ q) ≤
      ENNReal.ofReal ((2 : ℝ) ^ q * (2 * Real.pi)⁻¹) * ∫⁻ θ, ENNReal.ofReal (G θ ω) ∂ν :=
    fun ω ↦ by
      have hle := sup_max_sub_rpow_pointwise_le (f := fun k ↦ M k ω) hr hsub hq hnN
        (fun m hm ↦ hHol m (hn₀.trans (Finset.mem_Icc.mp hm).1) ω)
      have hG_nn : ∀ θ, 0 ≤ G θ ω := fun θ ↦ Real.rpow_nonneg ((norm_nonneg _).trans
        (Finset.le_sup' (f := fun m ↦
          ‖M m ω (circleMap z₀ (2 * r) θ) - M n ω (circleMap z₀ (2 * r) θ)‖)
          (Finset.mem_Icc.mpr ⟨le_rfl, hnN⟩))) q
      have h_int_eq : ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), G θ ω) =
          ∫⁻ θ, ENNReal.ofReal (G θ ω) ∂ν := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        exact ofReal_integral_eq_lintegral_ofReal (hG_cont ω).integrableOn_Ioc
          (Eventually.of_forall hG_nn)
      calc ENNReal.ofReal ((sSup ((fun z ↦ (Finset.Icc n N).sup' hne
              (fun m ↦ ‖M m ω z - M n ω z‖)) '' Metric.closedBall z₀ r)) ^ q)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ q * ((2 * Real.pi)⁻¹ *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ ω)) := ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal ((2 : ℝ) ^ q * (2 * Real.pi)⁻¹) *
              ∫⁻ θ, ENNReal.ofReal (G θ ω) ∂ν := by
            rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), h_int_eq]
  have hdoob_θ : ∀ θ, (∫⁻ ω, ENNReal.ofReal (G θ ω) ∂P) ≤
      ENNReal.ofReal ((q / (q - 1)) ^ q) *
        ENNReal.ofReal (∫ ω,
          ‖M N ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
            M n ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P) := fun θ ↦ by
    set w := circleMap z₀ (2 * r) θ; have hw : w ∈ 𝒪 := hcm_mem θ
    obtain ⟨hint_G, hle_G⟩ := integral_max_sub_rpow_le_doob (M := fun k ω ↦ M k ω w) hq hnN
      (fun k hk ↦ hMeas w hw k (hn₀.trans (Finset.mem_Icc.mp hk).1))
      (fun k hk ↦ hLp w hw k (hn₀.trans (Finset.mem_Icc.mp hk).1)) fun k hk ↦ by
        have hk0 : n₀ ≤ k := hn₀.trans (Finset.mem_Ico.mp hk).1
        have hk1 := (hLp w hw (k + 1) (by omega)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le)
        have hk2 := (hLp w hw k hk0).integrable (by rw [ENNReal.one_le_ofReal]; exact hq.le)
        refine (condExp_sub hk1 hk2 (𝒢 k)).trans ?_
        filter_upwards [hMart w hw k hk0,
          (condExp_of_stronglyMeasurable (𝒢.le k) (hMeas w hw k hk0) hk2).eventuallyEq]
          with ω h1 h2
        simp [h1, h2]
    have hG_nn : ∀ ω, 0 ≤ G θ ω := fun ω ↦ Real.rpow_nonneg ((norm_nonneg _).trans
      (Finset.le_sup' (f := fun m ↦ ‖M m ω w - M n ω w‖) (Finset.mem_Icc.mpr ⟨le_rfl, hnN⟩))) q
    rw [← ofReal_integral_eq_lintegral_ofReal hint_G (Eventually.of_forall hG_nn),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hq0.le hq1.le) q),
      ← circleMap_two_mul_eq]
    exact ENNReal.ofReal_le_ofReal hle_G
  calc (∫⁻ ω, ENNReal.ofReal ((sSup ((fun z ↦ (Finset.Icc n N).sup' hne
          (fun m ↦ ‖M m ω z - M n ω z‖)) '' Metric.closedBall z₀ r)) ^ q) ∂P)
      ≤ ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) ^ q * (2 * Real.pi)⁻¹) *
          (∫⁻ θ, ENNReal.ofReal (G θ ω) ∂ν) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal ((2 : ℝ) ^ q * (2 * Real.pi)⁻¹) *
          ∫⁻ θ, (∫⁻ ω, ENNReal.ofReal (G θ ω) ∂P) ∂ν := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_swap_ofReal_of_measurable
            (measurable_uncurry_of_continuous_of_measurable hG_cont hG_meas_θ)]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q * (2 * Real.pi)⁻¹) *
          ∫⁻ θ, ENNReal.ofReal ((q / (q - 1)) ^ q) *
            ENNReal.ofReal (∫ ω,
              ‖M N ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
                M n ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P) ∂ν := by
        gcongr with θ; exact hdoob_θ θ
    _ = ENNReal.ofReal ((2 * (q / (q - 1))) ^ q * (2 * Real.pi)⁻¹) *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (∫ ω,
            ‖M N ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
              M n ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow zero_le_two (div_nonneg hq0.le hq1.le)]
        dsimp only [ν]; ring_nf

/-- Integrability of the $q$-th power of the closed-disk running maximum in the Cauchy–Doob
inequality whenever the boundary-circle $L^q$ profile is interval-integrable. -/
theorem integrable_sup_closedBall_max_sub_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {z₀ : ℂ} {r q : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall z₀ (2 * r) ⊆ 𝒪) (hq : 1 < q)
    (hHol : ∀ k ≥ n₀, ∀ ω, DifferentiableOn ℂ (M k ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ k ≥ n₀, StronglyMeasurable[𝒢 k] (fun ω ↦ M k ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ k ≥ n₀, MemLp (fun ω ↦ M k ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ k ≥ n₀, P[fun ω ↦ M (k + 1) ω z | 𝒢 k] =ᵐ[P] fun ω ↦ M k ω z)
    {n N : ℕ} (hn₀ : n₀ ≤ n) (hnN : n ≤ N)
    (hInt : IntervalIntegrable (fun θ ↦ ∫ ω,
      ‖M N ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
        M n ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P)
      volume 0 (2 * Real.pi)) :
    Integrable (fun ω ↦ (sSup ((fun z ↦ (Finset.Icc n N).sup'
      (Finset.nonempty_Icc.mpr hnN) (fun m ↦ ‖M m ω z - M n ω z‖)) ''
        Metric.closedBall z₀ r)) ^ q) P := by
  have hS := measurable_sup_closedBall_max_sub hr
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hsub) hn₀ hnN hHol hMeas
  refine ⟨(hS.pow_const q).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_congr fun ω ↦ Real.eNorm_of_nonneg
    (Real.rpow_nonneg (Real.sSup_nonneg fun y hy ↦ by
      rcases hy with ⟨z, _, rfl⟩
      exact (norm_nonneg _).trans (Finset.le_sup' (f := fun m ↦ ‖M m ω z - M n ω z‖)
        (Finset.mem_Icc.mpr ⟨le_rfl, hnN⟩))) q)]
  have hIoc : IntegrableOn (fun θ : ℝ ↦ ∫ ω,
      ‖M N ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
        M n ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hInt
  refine (lintegral_sup_closedBall_max_sub_rpow_le hr hsub hq hHol hMeas hLp hMart
    hn₀ hnN).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hIoc (Eventually.of_forall fun _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
  exact ENNReal.ofReal_lt_top

/-- Cauchy–Doob $L^q$ maximal inequality on concentric disks: for a family of holomorphic
$(\mathcal{G}_k)$-martingales $(M_k)_{k \ge n_0}$ in $L^q(\mathbb{P})$ ($q > 1$) on a set
$\mathcal{O} \supseteq \overline{B}(z_0, 2 r)$ ($r > 0$), the $L^q$ moment of
$\sup_{z \in \overline{B}(z_0, r)} \max_{n \le m \le N} \|M_m(z) - M_n(z)\|$ is bounded by
$2^q (q / (q - 1))^q$ times the circular average of $\mathbb{E}[\|M_N - M_n\|^q]$ over
$\partial B(z_0, 2 r)$. -/
theorem integral_sup_closedBall_max_sub_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {z₀ : ℂ} {r q : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall z₀ (2 * r) ⊆ 𝒪) (hq : 1 < q)
    (hHol : ∀ k ≥ n₀, ∀ ω, DifferentiableOn ℂ (M k ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ k ≥ n₀, StronglyMeasurable[𝒢 k] (fun ω ↦ M k ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ k ≥ n₀, MemLp (fun ω ↦ M k ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ k ≥ n₀, P[fun ω ↦ M (k + 1) ω z | 𝒢 k] =ᵐ[P] fun ω ↦ M k ω z)
    {n N : ℕ} (hn₀ : n₀ ≤ n) (hnN : n ≤ N)
    (hInt : IntervalIntegrable (fun θ ↦ ∫ ω,
      ‖M N ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
        M n ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P)
      volume 0 (2 * Real.pi)) :
    ∫ ω, (sSup ((fun z ↦ (Finset.Icc n N).sup' (Finset.nonempty_Icc.mpr hnN)
        (fun m ↦ ‖M m ω z - M n ω z‖)) '' Metric.closedBall z₀ r)) ^ q ∂P ≤
      (2 * (q / (q - 1))) ^ q * ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ω,
          ‖M N ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
            M n ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hint := integrable_sup_closedBall_max_sub_rpow hr hsub hq hHol hMeas hLp hMart hn₀ hnN hInt
  have hlin := lintegral_sup_closedBall_max_sub_rpow_le hr hsub hq hHol hMeas hLp hMart hn₀ hnN
  have hIoc : IntegrableOn (fun θ : ℝ ↦ ∫ ω,
      ‖M N ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
        M n ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hInt
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω ↦
      Real.rpow_nonneg (Real.sSup_nonneg fun y hy ↦ by
        rcases hy with ⟨z, _, rfl⟩
        exact (norm_nonneg _).trans (Finset.le_sup' (f := fun m ↦ ‖M m ω z - M n ω z‖)
          (Finset.mem_Icc.mpr ⟨le_rfl, hnN⟩))) q),
    ← ofReal_integral_eq_lintegral_ofReal hIoc (Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q),
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) q)
      (inv_nonneg.mpr Real.two_pi_pos.le)), mul_assoc] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (by positivity) q)
    (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (intervalIntegral.integral_nonneg
      Real.two_pi_pos.le fun _ _ ↦ integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) q)))).mp hlin

end CauchyDoobMaximal

end ProbabilityTheory
