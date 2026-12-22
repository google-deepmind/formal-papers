module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Inverse Taylor Coefficient Bounds for Normalized Univalent Maps

This module proves the classical inverse-coefficient bound $|b_k| \le 4^{k-1}$ for every
normalized schlicht map $g \in \mathcal{S}$ (`Complex.IsSchlicht`) and any holomorphic local
inverse $f$ satisfying $f(0) = 0$ and $f(g(u)) = u$ near $0$, where $b_k = f^{(k)}(0) / k!$:
1. **$k = 2$**: differentiating $f(g(u)) = u$ twice at $0$ gives $b_2 = -g''(0) / 2$, so
   $|b_2| \le 2 \le 4$ by Bieberbach's theorem
   (`Complex.norm_iteratedDeriv_two_zero_div_two_le_two`).
2. **$k \ge 15$**: by Koebe's $1/4$-theorem (`Complex.ball_one_fourth_subset_image_of_isSchlicht`),
   $\tilde{h}(z) \coloneqq g^{-1}(z / 4)$ maps $B(0, 1)$ injectively into $B(0, 1)$, and the
   Parseval area inequality gives $(1/16) + k |b_k|^2 / 4^{2k} \le 1$, hence
   $|b_k| \le 4^{k-1}$.
3. **$3 \le k \le 14$**: Lagrange--Bürmann via Cauchy's integral on small circles expresses
   $b_k = \frac{1}{k (k-1)!} \bigl(\Phi^k\bigr)^{(k-1)}(0)$ for $\Phi(u) = u / g(u)$. Applying
   Gronwall's area theorem to $G(\zeta) = 1 / g(1/\zeta)$ together with Bieberbach's bound and
   Cauchy--Schwarz yields $|\Phi(u)| \le 2 + \frac{1}{2\sqrt{3}}$ on $|u| = 1/2$, whence Cauchy's
   estimate on $C(0, 1/2)$ gives $|b_k| \le \frac{1}{2k}(206/45)^k \le 4^{k-1}$ for
   $3 \le k \le 14$.

## Main declarations

* `Complex.norm_iteratedDeriv_two_zero_div_two_le_four_of_comp`: $k = 2$ bound $|f''(0)/2| \le 4$.
* `Complex.norm_iteratedDeriv_inverse_div_factorial_le_four_pow`:
  $|f^{(k)}(0) / k!| \le 4^{k-1}$ for all $k \ge 2$.

## References

* K. Mahesh Krishna, *C*-algebraic Smale Mean Value Conjecture and Dubinin-Sugawa Dual Mean
  Value Conjecture*, arXiv:2206.08154 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Bieberbach bound for `k = 2` -/

private lemma hasDerivAt_inverse_comp_zero {f g : ℂ → ℂ}
    (hg : IsSchlicht g) (hf_an : AnalyticAt ℂ f 0) (hfg : (fun u ↦ f (g u)) =ᶠ[𝓝 0] id) :
    deriv f 0 = 1 := by
  have hd_comp : HasDerivAt (fun u ↦ f (g u)) (deriv f (g 0) * deriv g 0) 0 :=
    HasDerivAt.comp (h₂ := f) (h := g) 0
      ((hg.map_zero.symm ▸ hf_an.differentiableAt).hasDerivAt)
      (hg.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hd_id : HasDerivAt (fun u ↦ f (g u)) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hfg
  have h1 := hd_comp.unique hd_id
  simpa [hg.map_zero, hg.deriv_zero] using h1

/-- For $g \in \mathcal{S}$ and a local holomorphic inverse $f$ satisfying $f(g(u)) = u$ near $0$
(so $f(0) = 0$), the second Taylor coefficient $b_2 = f''(0)/2$ satisfies
$|b_2| = |g''(0)/2| \le 2 \le 4$. -/
theorem norm_iteratedDeriv_two_zero_div_two_le_four_of_comp {f g : ℂ → ℂ} (hg : IsSchlicht g)
    (hf_an : AnalyticAt ℂ f 0) (hfg : (fun u ↦ f (g u)) =ᶠ[𝓝 0] id) :
    ‖iteratedDeriv 2 f 0 / 2‖ ≤ 4 := by
  have hf1 : deriv f 0 = 1 := hasDerivAt_inverse_comp_zero hg hf_an hfg
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_an : AnalyticAt ℂ g 0 := hg.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0_mem)
  have hd1_ev : (fun u ↦ deriv f (g u) * deriv g u) =ᶠ[𝓝 0] 1 := by
    obtain ⟨r, hr, hball⟩ := hf_an.exists_ball_analyticOnNhd
    have hg_cont : ContinuousAt g 0 := hg_an.continuousAt
    have h_pre : g ⁻¹' Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) :=
      hg_cont.preimage_mem_nhds (hg.map_zero.symm ▸ isOpen_ball.mem_nhds (mem_ball_self hr))
    have h_f_diff : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ f (g u) := by
      filter_upwards [h_pre] with u hu
      exact (hball (g u) hu).differentiableAt
    have h_g_diff : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ g u := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with u hu
      exact hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hu)
    filter_upwards [h_f_diff, h_g_diff, hfg.deriv] with u hfd hgd heq
    have hd_comp : HasDerivAt (fun x ↦ f (g x)) (deriv f (g u) * deriv g u) u :=
      hfd.hasDerivAt.comp u hgd.hasDerivAt
    simpa [hd_comp.deriv] using heq
  have hdd_f : DifferentiableAt ℂ (deriv f) (g 0) := by
    rw [hg.map_zero]; exact hf_an.deriv.differentiableAt
  have hdd_g : DifferentiableAt ℂ (deriv g) 0 := hg_an.deriv.differentiableAt
  have h_leib : HasDerivAt (fun u ↦ deriv f (g u) * deriv g u)
      ((deriv (deriv f) (g 0) * deriv g 0) * deriv g 0 + deriv f (g 0) * deriv (deriv g) 0) 0 :=
    (hdd_f.hasDerivAt.comp 0 hg_an.differentiableAt.hasDerivAt).mul hdd_g.hasDerivAt
  have h_zero : HasDerivAt (fun u ↦ deriv f (g u) * deriv g u) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq hd1_ev
  have h_sum := h_leib.unique h_zero
  rw [hg.map_zero, hg.deriv_zero, hf1, mul_one, mul_one, one_mul,
    ← iteratedDeriv_one (f := f), ← iteratedDeriv_succ,
    ← iteratedDeriv_one (f := g), ← iteratedDeriv_succ] at h_sum
  have hb2_eq : iteratedDeriv 2 f 0 / 2 = -(iteratedDeriv 2 g 0 / 2) := by
    linear_combination h_sum / 2
  have h2le := norm_iteratedDeriv_two_zero_div_two_le_two hg
  rw [hb2_eq, norm_neg]
  linarith

/-! ### Area inequality for `k ≥ 15` -/

private lemma fourierCoeffOn_circleMap_eq_div_two_pi' {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ g (circleMap 0 r θ)) n =
      (2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ n *
        ∫ θ in 0..2 * Real.pi, circleMap 0 r θ ^ (-n) * g (circleMap 0 r θ) := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [sub_zero, real_smul, smul_eq_mul, one_div, ofReal_inv, ofReal_mul, ofReal_ofNat]
  rw [mul_assoc]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [AddCircle.fourier_coe_apply]
  simp only [sub_zero, circleMap, zero_add]
  rw [mul_zpow, ← Complex.exp_intCast_mul]
  have hexp : Complex.exp (2 * ↑Real.pi * I * ↑(-n) * ↑θ / ↑(2 * Real.pi)) =
      Complex.exp (↑(-n) * (↑θ * I)) := by congr 1; push_cast; field_simp [hpi]
  have hrpow : (r : ℂ) ^ n * ((r : ℂ) ^ (-n) * Complex.exp (↑(-n) * (↑θ * I))) =
      Complex.exp (↑(-n) * (↑θ * I)) := by
    rw [← mul_assoc, ← zpow_add₀ hr0, add_neg_cancel, zpow_zero, one_mul]
  rw [hexp]; linear_combination -hrpow * g (↑r * Complex.exp (↑θ * I))

private lemma fourierCoeffOn_circleMap_of_diffContOnCl_nat' {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball 0 r)) (m : ℕ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ g (circleMap 0 r θ)) (m : ℤ) =
      (r : ℂ) ^ m * (iteratedDeriv m g 0 / (m.factorial : ℂ)) := by
  rw [fourierCoeffOn_circleMap_eq_div_two_pi' hr (m : ℤ)]
  have h1 := TauCeti.circleIntegral_sub_zpow_sub_one_smul g 0 hr.ne' (-(m : ℤ))
  have h2 := hg.circleIntegral_one_div_sub_center_pow_smul hr m
  have hcongr : (∮ z in C(0, r), (z - 0) ^ (-(m : ℤ) - 1) • g z) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (m + 1)) • g z := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [sub_zero, smul_eq_mul, one_div]
    congr 2
    rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hcongr, show (∮ z in C(0, r), (1 / (z - 0) ^ (m + 1)) • g z) =
      (2 * ↑Real.pi * I / (m.factorial : ℂ)) • iteratedDeriv m g 0 by
      simpa [one_div, inv_pow] using h2] at h1
  simp only [smul_eq_mul] at h1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hint : (∫ θ in 0..2 * Real.pi, circleMap 0 r θ ^ (-(m : ℤ)) * g (circleMap 0 r θ)) =
      2 * Real.pi * (iteratedDeriv m g 0 / (m.factorial : ℂ)) := by
    apply mul_left_cancel₀ I_ne_zero; rw [← h1]; field_simp [hfac]
  rw [hint, zpow_natCast]; field_simp [hpi]

private lemma fourierCoeffOn_circleMap_of_diffContOnCl_neg' {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball 0 r)) {n : ℤ} (hn : n < 0) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ g (circleMap 0 r θ)) n = 0 := by
  rw [fourierCoeffOn_circleMap_eq_div_two_pi' hr n]
  have h0 := hg.intervalIntegral_circleMap_zpow_smul_eq_zero hr.le (neg_pos.mpr hn)
  simp only [smul_eq_mul] at h0; rw [h0, mul_zero]

private lemma norm_iteratedDeriv_inverse_div_factorial_le_of_fifteen_le {f g : ℂ → ℂ}
    (hg : IsSchlicht g) (hf_an : AnalyticAt ℂ f 0) (hfg : (fun u ↦ f (g u)) =ᶠ[𝓝 0] id)
    {k : ℕ} (hk : 15 ≤ k) :
    ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ (4 : ℝ) ^ (k - 1) := by
  have hquarter : Metric.ball (0 : ℂ) (1 / 4) ⊆ g '' Metric.ball 0 1 :=
    ball_one_fourth_subset_image_of_isSchlicht hg
  let hInv : ℂ → ℂ := fun z ↦ Function.invFunOn g (Metric.ball 0 1) (z / 4)
  have hInv_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, z / 4 ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    linarith
  have hInv_diff : DifferentiableOn ℂ hInv (Metric.ball 0 1) := by
    have hg_inv := DifferentiableOn.invFunOn hg.differentiableOn isOpen_ball hg.injOn
    refine (hg_inv.mono hquarter).comp (differentiableOn_id.div_const 4) fun z hz ↦ hInv_ball z hz
  have hInv_inj : Set.InjOn hInv (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hm1 : z₁ / 4 ∈ g '' Metric.ball 0 1 := hquarter (hInv_ball z₁ hz₁)
    have hm2 : z₂ / 4 ∈ g '' Metric.ball 0 1 := hquarter (hInv_ball z₂ hz₂)
    have h1 : g (hInv z₁) = z₁ / 4 := Function.invFunOn_eq hm1
    have h2 : g (hInv z₂) = z₂ / 4 := Function.invFunOn_eq hm2
    have hdiv : z₁ / 4 = z₂ / 4 := by rw [← h1, heq, h2]
    linear_combination 4 * hdiv
  have hInv_maps : ∀ z ∈ Metric.ball (0 : ℂ) 1, hInv z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have hm : z / 4 ∈ g '' Metric.ball 0 1 := hquarter (hInv_ball z hz)
    exact Function.invFunOn_mem hm
  have hf_eq_inv : f =ᶠ[𝓝 0] (fun w ↦ Function.invFunOn g (Metric.ball 0 1) w) := by
    have h_img_open : IsOpen (g '' Metric.ball 0 1) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hg.differentiableOn hg.injOn
    have h0_img : (0 : ℂ) ∈ g '' Metric.ball 0 1 := ⟨0, mem_ball_self one_pos, hg.map_zero⟩
    have h_inv_cont : ContinuousAt (Function.invFunOn g (Metric.ball 0 1)) 0 :=
      ((DifferentiableOn.invFunOn hg.differentiableOn isOpen_ball hg.injOn).differentiableAt
        (h_img_open.mem_nhds h0_img)).continuousAt
    have h_inv0 : Function.invFunOn g (Metric.ball 0 1) 0 = 0 := by
      simpa [hg.map_zero] using hg.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
    have h_pre : (Function.invFunOn g (Metric.ball 0 1)) ⁻¹' {u | f (g u) = u} ∈ 𝓝 (0 : ℂ) :=
      h_inv_cont.preimage_mem_nhds (h_inv0.symm ▸ hfg)
    filter_upwards [h_img_open.mem_nhds h0_img, h_pre] with w hw_img hw_eq
    have hw_fg : f (g (Function.invFunOn g (Metric.ball 0 1) w)) =
        Function.invFunOn g (Metric.ball 0 1) w := hw_eq
    rwa [Function.invFunOn_eq hw_img] at hw_fg
  have hInv_deriv_eq : ∀ m : ℕ,
      iteratedDeriv m hInv 0 = ((1 / 4 : ℂ) ^ m) * iteratedDeriv m f 0 := by
    have h_ev : hInv =ᶠ[𝓝 0] fun z ↦ f ((1 / 4 : ℂ) * z) := by
      have h_div_cont : ContinuousAt (fun z : ℂ ↦ (1 / 4 : ℂ) * z) 0 :=
        continuousAt_const.mul continuousAt_id
      have h_div_tend : Tendsto (fun z : ℂ ↦ (1 / 4 : ℂ) * z) (𝓝 0) (𝓝 0) := by
        simpa [one_div] using h_div_cont.tendsto
      filter_upwards [h_div_tend.eventually hf_eq_inv] with z hz
      change Function.invFunOn g (Metric.ball 0 1) (z / 4) = f ((1 / 4 : ℂ) * z)
      rw [show z / 4 = (1 / 4 : ℂ) * z by ring, ← hz]
    have h_all : ∀ m : ℕ,
        iteratedDeriv m (fun z ↦ f ((1 / 4 : ℂ) * z)) =ᶠ[𝓝 0]
          fun z ↦ ((1 / 4 : ℂ) ^ m) * iteratedDeriv m f ((1 / 4 : ℂ) * z) := by
      obtain ⟨r, hr, hball⟩ := hf_an.exists_ball_analyticOnNhd
      have h_cont : ContinuousAt (fun z : ℂ ↦ (1 / 4 : ℂ) * z) 0 :=
        continuousAt_const.mul continuousAt_id
      have h_pre : (fun z : ℂ ↦ (1 / 4 : ℂ) * z) ⁻¹' Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) :=
        h_cont.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds (mem_ball_self hr))
      have h_an_all : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
          AnalyticAt ℂ (iteratedDeriv n f) w := by
        intro n
        induction n with
        | zero => intro w hw; simpa using hball w hw
        | succ j ihj =>
          intro w hw
          have h_an_j : AnalyticOnNhd ℂ (iteratedDeriv j f) (Metric.ball 0 r) := ihj
          exact (h_an_j w hw).deriv.congr
            (EventuallyEq.of_eq (iteratedDeriv_succ (f := f) (n := j)).symm)
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h_diff_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
            DifferentiableAt ℂ (iteratedDeriv m f) ((1 / 4 : ℂ) * z) := by
          filter_upwards [h_pre] with z hz
          exact (h_an_all m _ hz).differentiableAt
        filter_upwards [ih.deriv, h_diff_ev] with z heq hdz
        have h_lhs_eq : iteratedDeriv (m + 1) (fun x ↦ f ((1 / 4 : ℂ) * x)) z =
            deriv (fun x ↦ ((1 / 4 : ℂ) ^ m) * iteratedDeriv m f ((1 / 4 : ℂ) * x)) z := by
          rw [iteratedDeriv_succ]; exact heq
        have h_comp_at :
            HasDerivAt (fun x ↦ ((1 / 4 : ℂ) ^ m) * iteratedDeriv m f ((1 / 4 : ℂ) * x))
              (((1 / 4 : ℂ) ^ m) *
                (deriv (iteratedDeriv m f) ((1 / 4 : ℂ) * z) * (1 / 4 : ℂ))) z := by
          have hc : HasDerivAt (fun x : ℂ ↦ (1 / 4 : ℂ) * x) (1 / 4 : ℂ) z := by
            simpa using (hasDerivAt_id z).const_mul (1 / 4 : ℂ)
          exact (hdz.hasDerivAt.comp z hc).const_mul ((1 / 4 : ℂ) ^ m)
        rw [h_lhs_eq, h_comp_at.deriv, ← iteratedDeriv_succ (f := f), pow_succ]
        ring
    intro m
    rw [h_ev.iteratedDeriv_eq m]
    simpa using (h_all m).eq_of_nhds
  have hInv_deriv1 : deriv hInv 0 = 1 / 4 := by
    have hf1 : deriv f 0 = 1 := hasDerivAt_inverse_comp_zero hg hf_an hfg
    have h1 := hInv_deriv_eq 1
    rw [iteratedDeriv_one, iteratedDeriv_one, pow_one, hf1, mul_one] at h1
    exact h1
  have h_area : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
      (1 / 16 : ℝ) * ρ ^ 2 + (k : ℝ) * ‖iteratedDeriv k hInv 0 / (k.factorial : ℂ)‖ ^ 2 *
        ρ ^ (2 * k) ≤ 1 := by
    intro ρ hρ0 hρ1
    let γ : ℝ → ℂ := fun θ ↦ hInv (circleMap 0 ρ θ)
    have hmem : ∀ θ : ℝ, circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1
    have hAC : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
      (TauCeti.absolutelyContinuousOnInterval_circleMap 0 ρ 0 (2 * Real.pi)).comp_of_contDiffAt
        fun _ ⟨θ, _, hθ⟩ ↦ ((hInv_diff.contDiffOn isOpen_ball).contDiffAt
          (isOpen_ball.mem_nhds (hθ ▸ hmem θ))).restrict_scalars ℝ
    have hclosed : γ 0 = γ (2 * Real.pi) := by
      change hInv (circleMap 0 ρ 0) = hInv (circleMap 0 ρ (2 * Real.pi))
      rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, (periodic_circleMap 0 ρ) 0]
    have hinj : Set.InjOn γ (Ico 0 (2 * Real.pi)) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦
      injOn_circleMap_of_abs_sub_le' hρ0.ne' (by linarith) hθ₁ hθ₂
        (hInv_inj (hmem θ₁) (hmem θ₂) heq)
    have hderiv : ∀ θ : ℝ, HasDerivAt γ ((circleMap 0 ρ θ * I) • deriv hInv (circleMap 0 ρ θ)) θ :=
      fun θ ↦ ((hInv_diff.differentiableAt
        (isOpen_ball.mem_nhds (hmem θ))).hasDerivAt).scomp θ (hasDerivAt_circleMap 0 ρ θ)
    have hcont_γ' : Continuous (fun θ ↦ (circleMap 0 ρ θ * I) • deriv hInv (circleMap 0 ρ θ)) :=
      Continuous.smul ((continuous_circleMap 0 ρ).mul continuous_const)
        ((hInv_diff.deriv isOpen_ball).continuousOn.comp_continuous
          (continuous_circleMap 0 ρ) hmem)
    have harea := TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea Real.two_pi_pos hAC
      (Eventually.of_forall fun θ _ ↦ hderiv θ) hclosed
      ((hcont_γ'.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self).mono_exponent le_top)
    have hdc : DiffContOnCl ℂ hInv (Metric.ball 0 ρ) :=
      (hInv_diff.mono (Metric.closedBall_subset_ball hρ1)).diffContOnCl_ball subset_rfl
    have hneg_zero : ∀ n : ℕ,
        Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) *
          ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n ↦ by
      rw [fourierCoeffOn_circleMap_of_diffContOnCl_neg' hρ0 hdc (by omega)]; simp
    have hpos_sum : HasSum (fun m : ℕ ↦ Real.pi * ((m : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (m : ℤ)‖ ^ 2) (TauCeti.signedArea γ 0
            (2 * Real.pi)) := by
      have hnat : HasSum (fun m : ℕ ↦ Real.pi * ((m : ℤ) : ℝ) *
          ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (m : ℤ)‖ ^ 2)
          (∑' m : ℕ, Real.pi * ((m : ℤ) : ℝ) *
            ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (m : ℤ)‖ ^ 2) :=
        (harea.summable.comp_injective fun _ _ hmn ↦ by omega).hasSum
      have heq := harea.unique (HasSum.of_nat_of_neg_add_one hnat
        (hasSum_zero.congr_fun fun n ↦ hneg_zero n))
      rw [add_zero] at heq; rwa [← heq] at hnat
    have hpos_eq : HasSum
        (fun m : ℕ ↦ (m : ℝ) * ‖iteratedDeriv m hInv 0 / (m.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * m))
        (TauCeti.signedArea γ 0 (2 * Real.pi) / Real.pi) := by
      rw [div_eq_inv_mul]
      refine (hpos_sum.mul_left Real.pi⁻¹).congr_fun fun m ↦ ?_
      rw [fourierCoeffOn_circleMap_of_diffContOnCl_nat' hρ0 hdc m]
      simp only [Int.cast_natCast, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le, mul_pow, ← pow_mul, mul_comm m 2]
      field_simp [Real.pi_ne_zero]
    have him_sub : γ '' uIcc 0 (2 * Real.pi) ⊆ Metric.closedBall 0 1 := by
      rintro _ ⟨θ, _, rfl⟩
      exact ball_subset_closedBall (hInv_maps _ (hmem θ))
    have hfill_sub : TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \ (γ '' uIcc 0 (2 * Real.pi)) ⊆
        Metric.closedBall 0 1 := by
      have hne : (γ '' uIcc 0 (2 * Real.pi)).Nonempty := ⟨γ 0, 0, left_mem_uIcc, rfl⟩
      exact sdiff_subset.trans ((TauCeti.filledHull_subset_closedConvexHull hne).trans
        (closedConvexHull_min him_sub (convex_closedBall 0 1) isClosed_closedBall))
    have hsigned_le : TauCeti.signedArea γ 0 (2 * Real.pi) / Real.pi ≤ 1 := by
      rw [div_le_iff₀ Real.pi_pos]
      calc TauCeti.signedArea γ 0 (2 * Real.pi)
          ≤ |TauCeti.signedArea γ 0 (2 * Real.pi)| := le_abs_self _
        _ = volume.real (TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
              (γ '' uIcc 0 (2 * Real.pi))) :=
            hAC.abs_signedArea_eq_volume_real Real.two_pi_pos hclosed hinj
        _ ≤ volume.real (Metric.closedBall (0 : ℂ) 1) :=
            measureReal_mono hfill_sub measure_closedBall_lt_top.ne
        _ = 1 * Real.pi := by
            simp [Measure.real, Complex.volume_closedBall]
    have hpair_le :
        ((1 : ℕ) : ℝ) * ‖iteratedDeriv 1 hInv 0 / ((Nat.factorial 1 : ℕ) : ℂ)‖ ^ 2 * ρ ^ (2 * 1) +
          (k : ℝ) * ‖iteratedDeriv k hInv 0 / (k.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * k) ≤
          ∑' m : ℕ, (m : ℝ) * ‖iteratedDeriv m hInv 0 / (m.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * m) := by
      have hfin : ({1, k} : Finset ℕ).sum
          (fun m ↦ (m : ℝ) * ‖iteratedDeriv m hInv 0 / (m.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * m)) ≤
          ∑' m : ℕ, (m : ℝ) * ‖iteratedDeriv m hInv 0 / (m.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * m) :=
        hpos_eq.summable.sum_le_tsum {1, k} fun m _ ↦ by positivity
      rwa [Finset.sum_pair (by omega : (1 : ℕ) ≠ k)] at hfin
    have h1_val :
        ((1 : ℕ) : ℝ) * ‖iteratedDeriv 1 hInv 0 / ((Nat.factorial 1 : ℕ) : ℂ)‖ ^ 2 * ρ ^ (2 * 1) =
          (1 / 16 : ℝ) * ρ ^ 2 := by
      rw [iteratedDeriv_one, hInv_deriv1, Nat.factorial_one, Nat.cast_one, Nat.cast_one,
        div_one, one_mul, norm_div, norm_one, Complex.norm_ofNat]
      norm_num
    rw [h1_val] at hpair_le
    exact hpair_le.trans (hpos_eq.tsum_eq ▸ hsigned_le)
  have hlim : (1 / 16 : ℝ) + (k : ℝ) * ‖iteratedDeriv k hInv 0 / (k.factorial : ℂ)‖ ^ 2 ≤ 1 := by
    have htend : Tendsto (fun ρ : ℝ ↦
        (1 / 16 : ℝ) * ρ ^ 2 + (k : ℝ) * ‖iteratedDeriv k hInv 0 / (k.factorial : ℂ)‖ ^ 2 *
          ρ ^ (2 * k)) (𝓝[<] (1 : ℝ))
        (𝓝 ((1 / 16 : ℝ) * (1 : ℝ) ^ 2 +
          (k : ℝ) * ‖iteratedDeriv k hInv 0 / (k.factorial : ℂ)‖ ^ 2 * (1 : ℝ) ^ (2 * k))) := by
      have hid := tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
      exact ((tendsto_const_nhds.mul (hid.pow 2)).add
        (tendsto_const_nhds.mul (hid.pow (2 * k))))
    have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ),
        (1 / 16 : ℝ) * ρ ^ 2 + (k : ℝ) * ‖iteratedDeriv k hInv 0 / (k.factorial : ℂ)‖ ^ 2 *
          ρ ^ (2 * k) ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
      exact h_area hρ.1 hρ.2
    have hle := le_of_tendsto htend hev
    simpa using hle
  have hnorm_hinv : ‖iteratedDeriv k hInv 0 / (k.factorial : ℂ)‖ =
      ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ / 4 ^ k := by
    rw [hInv_deriv_eq k, mul_div_assoc, norm_mul, norm_pow, norm_div, norm_one,
      Complex.norm_ofNat, div_pow, one_pow, one_div, inv_mul_eq_div]
  rw [hnorm_hinv, div_pow, ← pow_mul] at hlim
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ (k * 2) := by positivity
  have hsq_le : ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 ≤ ((4 : ℝ) ^ (k - 1)) ^ 2 := by
    have hk15 : (15 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (k : ℝ) * (‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 / (4 : ℝ) ^ (k * 2)) ≤
        15 / 16 := by linarith
    have h2 : ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 / (4 : ℝ) ^ (k * 2) ≤
        15 / (16 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show (k : ℝ) * (‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 / (4 : ℝ) ^ (k * 2)) *
        16 = 16 * (k : ℝ) * (‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 / (4 : ℝ) ^ (k * 2))
        by ring]
    have h3 : (15 : ℝ) / (16 * k) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h4 : ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 ≤ (4 : ℝ) ^ (k * 2) / 16 := by
      have h23 := h2.trans h3
      rw [div_le_iff₀ h4k_pos] at h23
      linarith [show (1 / 16 : ℝ) * (4 : ℝ) ^ (k * 2) = (4 : ℝ) ^ (k * 2) / 16 by ring]
    have hpow_eq : (4 : ℝ) ^ (k * 2) / 16 = ((4 : ℝ) ^ (k - 1)) ^ 2 := by
      have hk1 : 1 ≤ k := by omega
      calc (4 : ℝ) ^ (k * 2) / 16
          = ((4 : ℝ) ^ (2 * (k - 1)) * 4 ^ 2) / 16 := by
              rw [← pow_add, show 2 * (k - 1) + 2 = k * 2 by omega]
        _ = (4 : ℝ) ^ (2 * (k - 1)) := by norm_num
        _ = ((4 : ℝ) ^ (k - 1)) ^ 2 := by rw [mul_comm, pow_mul]
    exact h4.trans_eq hpow_eq
  nlinarith [norm_nonneg (iteratedDeriv k f 0 / (k.factorial : ℂ)),
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (k - 1)]

/-! ### Lagrange–Bürmann and Gronwall–Cauchy bound for `3 ≤ k ≤ 14` -/

private lemma dslope_zero_ne_zero_of_isSchlicht' {g : ℂ → ℂ} (hg : IsSchlicht g)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) : dslope g 0 u ≠ 0 := by
  intro h0
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [dslope_same, hg.deriv_zero] at h0; exact one_ne_zero h0
  · rw [dslope_of_ne _ hu0, slope_def_field, hg.map_zero, sub_zero, div_eq_zero_iff] at h0
    exact hu0 (h0.elim (fun hgu ↦ hg.injOn hu (mem_ball_self one_pos)
      (hgu.trans hg.map_zero.symm)) sub_eq_zero.mp)

private lemma circleIntegral_neg_pow_div_deriv_comp_zero {g : ℂ → ℂ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_lt1 : ρ < 1) (hg : IsSchlicht g) {m : ℕ} (hm : 1 ≤ m) :
    (∮ u in C(0, ρ), deriv g u / g u ^ (m + 1)) = 0 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt hρ_pos.le
    (f := fun u ↦ -(((m : ℂ) * g u ^ m)⁻¹)) fun u hu ↦ ?_
  have hu_norm : ‖u‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hu
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (hu_norm ▸ hρ_pos)
  have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hu_norm]; exact hρ_lt1
  have hgu_ne : g u ≠ 0 := fun h0 ↦ hu_ne (hg.injOn hu_ball h0_mem (h0.trans hg.map_zero.symm))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (m : ℂ) * g u ^ m ≠ 0 := mul_ne_zero hm_ne (pow_ne_zero m hgu_ne)
  have hdg : HasDerivAt g (deriv g u) u :=
    (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hu_ball)).hasDerivAt
  have hd_pow : HasDerivAt (fun x ↦ g x ^ m) ((m : ℂ) * g u ^ (m - 1) * deriv g u) u := by
    have h1 := hdg.fun_pow m
    refine h1.congr_deriv ?_
    ring
  have hd_mul : HasDerivAt (fun x ↦ (m : ℂ) * g x ^ m)
      ((m : ℂ) * ((m : ℂ) * g u ^ (m - 1) * deriv g u)) u := hd_pow.const_mul (m : ℂ)
  have hd_inv := (hd_mul.inv hden_ne).neg
  refine hd_inv.congr_deriv ?_ |>.hasDerivWithinAt
  have hpow_m : (g u ^ m) ^ 2 = g u ^ (m - 1) * g u ^ (m + 1) := by
    rw [← pow_add, ← pow_mul, show m * 2 = m - 1 + (m + 1) by omega]
  rw [mul_pow, hpow_m]
  field_simp [hm_ne, hgu_ne]

private lemma lagrange_burmann_formula {f g : ℂ → ℂ} (hf0 : f 0 = 0)
    (hg : IsSchlicht g) (hf_an : AnalyticAt ℂ f 0) (hfg : (fun u ↦ f (g u)) =ᶠ[𝓝 0] id)
    {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k f 0 / (k.factorial : ℂ) =
      iteratedDeriv (k - 1) (fun u ↦ (dslope g 0 u)⁻¹ ^ k) 0 /
        ((k : ℂ) * ((k - 1).factorial : ℂ)) := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_an : AnalyticAt ℂ g 0 := hg.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0_mem)
  let q : ℂ → ℂ := fun u ↦ (dslope g 0 u)⁻¹
  have hq_hol : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hg.differentiableOn).inv
      fun u hu ↦ dslope_zero_ne_zero_of_isSchlicht' hg hu
  let Φ : ℂ → ℂ := fun u ↦ q u ^ k
  have hΦ_hol : DifferentiableOn ℂ Φ (Metric.ball 0 1) := hq_hol.pow k
  obtain ⟨Rf, hRf_an, hRf_eq⟩ := hf_an.exists_eq_sum_add_pow_mul (k + 1)
  have hf_sum_eq : ∀ w : ℂ, f w =
      (∑ m ∈ Finset.Ico 1 (k + 1), (iteratedDeriv m f 0 / (m.factorial : ℂ)) * w ^ m) +
        w ^ (k + 1) * Rf w := by
    intro w
    have h := hRf_eq w
    simp only [smul_eq_mul] at h
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)] at h
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      iteratedDeriv_zero, hf0, mul_zero, zero_add] at h
    convert h using 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  obtain ⟨r₀, hr₀, hball_f⟩ := hf_an.exists_ball_analyticOnNhd
  obtain ⟨r₁, hr₁, hball_rf⟩ := hRf_an.exists_ball_analyticOnNhd
  have hg_cont : ContinuousAt g 0 := hg_an.continuousAt
  have hr_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      (∀ u ∈ Metric.closedBall (0 : ℂ) ρ, g u ∈ Metric.ball (0 : ℂ) (min r₀ r₁)) ∧
      (∀ u ∈ Metric.closedBall (0 : ℂ) ρ, f (g u) = u) := by
    have h1 : g ⁻¹' Metric.ball (0 : ℂ) (min r₀ r₁) ∩ {u : ℂ | f (g u) = u} ∈ 𝓝 (0 : ℂ) :=
      Filter.inter_mem
        (hg_cont.preimage_mem_nhds (hg.map_zero.symm ▸ isOpen_ball.mem_nhds
          (mem_ball_self (lt_min hr₀ hr₁))))
        hfg
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp h1
    let ρ : ℝ := min (δ / 2) (1 / 2)
    have hρ_pos : 0 < ρ := lt_min (half_pos hδ_pos) (by norm_num)
    have hρ_lt1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hρ_lt_δ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    refine ⟨ρ, hρ_pos, hρ_lt1, ?_, ?_⟩
    · intro u hu
      exact (hδ_sub (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt hρ_lt_δ))).1
    · intro u hu
      exact (hδ_sub (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt hρ_lt_δ))).2
  obtain ⟨ρ, hρ_pos, hρ_lt1, hg_maps, hfg_cl⟩ := hr_ex
  have hmem_ball_of_cl : ∀ u ∈ Metric.closedBall (0 : ℂ) ρ, u ∈ Metric.ball (0 : ℂ) 1 :=
    fun u hu ↦ Metric.closedBall_subset_ball hρ_lt1 hu
  have hgu_ne_of_sphere : ∀ u ∈ Metric.sphere (0 : ℂ) ρ, u ≠ 0 ∧ g u ≠ 0 := by
    intro u hu
    have hu_norm : ‖u‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hu
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (hu_norm ▸ hρ_pos)
    have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hu_norm]; exact hρ_lt1
    have hgu_ne : g u ≠ 0 := fun h0 ↦ hu_ne (hg.injOn hu_ball h0_mem (h0.trans hg.map_zero.symm))
    exact ⟨hu_ne, hgu_ne⟩
  have hg_cont_sph : ContinuousOn g (Metric.sphere 0 ρ) :=
    hg.differentiableOn.continuousOn.mono (Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_ball hρ_lt1))
  have hg'_cont_sph : ContinuousOn (deriv g) (Metric.sphere 0 ρ) :=
    (hg.differentiableOn.deriv isOpen_ball).continuousOn.mono
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρ_lt1))
  have hΦ_cl : DifferentiableOn ℂ Φ (Metric.closedBall 0 ρ) :=
    hΦ_hol.mono (Metric.closedBall_subset_ball hρ_lt1)
  have hg_div_int : ∀ m : ℕ,
      CircleIntegrable (fun u ↦ deriv g u / g u ^ (m + 1)) 0 ρ := by
    intro m
    refine ContinuousOn.circleIntegrable hρ_pos.le ?_
    refine hg'_cont_sph.div (hg_cont_sph.pow (m + 1)) fun u hu ↦
      pow_ne_zero (m + 1) (hgu_ne_of_sphere u hu).2
  have h_ibp : (∮ u in C(0, ρ), deriv g u * u / g u ^ (k + 1)) =
      (k : ℂ)⁻¹ * ∮ u in C(0, ρ), Φ u / u ^ k := by
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hderiv_id :
        (∮ u in C(0, ρ), ((k : ℂ)⁻¹ * (g u ^ k)⁻¹) - (deriv g u * u / g u ^ (k + 1))) = 0 := by
      refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt hρ_pos.le
        (f := fun u ↦ (k : ℂ)⁻¹ * (u / g u ^ k)) fun u hu ↦ ?_
      have hu_ball := hmem_ball_of_cl u (Metric.sphere_subset_closedBall hu)
      have hgu_ne := (hgu_ne_of_sphere u hu).2
      have hdg : HasDerivAt g (deriv g u) u :=
        (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hu_ball)).hasDerivAt
      have hdiv : HasDerivAt (fun x ↦ x / g x ^ k)
          ((1 * g u ^ k - u * ((k : ℂ) * g u ^ (k - 1) * deriv g u)) / (g u ^ k) ^ 2) u := by
        have hkpow : HasDerivAt (fun x ↦ g x ^ k) ((k : ℂ) * g u ^ (k - 1) * deriv g u) u := by
          have h1 := hdg.fun_pow k
          refine h1.congr_deriv ?_
          ring
        have h1 : HasDerivAt (fun x : ℂ ↦ x / g x ^ k) _ u :=
          (hasDerivAt_id u).div hkpow (pow_ne_zero k hgu_ne)
        refine h1.congr_deriv ?_
        simp only [id_eq]
      refine (hdiv.const_mul (k : ℂ)⁻¹).congr_deriv ?_ |>.hasDerivWithinAt
      have hpow_2k : (g u ^ k) ^ 2 = g u ^ (k - 1) * g u ^ (k + 1) := by
        rw [← pow_add, ← pow_mul, show k * 2 = k - 1 + (k + 1) by omega]
      have hpow_km : g u ^ k = g u ^ (k - 1) * g u := by
        have hkm : g u ^ (k - 1) * g u = g u ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        exact hkm.symm
      have hpow_succ : g u ^ (k + 1) = g u ^ (k - 1) * g u ^ 2 := by
        rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
      rw [hpow_2k, hpow_km, hpow_succ]
      field_simp [hk_ne, hgu_ne]
    have hint1 : CircleIntegrable (fun u ↦ (k : ℂ)⁻¹ * (g u ^ k)⁻¹) 0 ρ := by
      refine ContinuousOn.circleIntegrable hρ_pos.le ?_
      exact continuousOn_const.mul ((hg_cont_sph.pow k).inv₀ fun u hu ↦
        pow_ne_zero k (hgu_ne_of_sphere u hu).2)
    have hint2 : CircleIntegrable (fun u ↦ deriv g u * u / g u ^ (k + 1)) 0 ρ := by
      refine ContinuousOn.circleIntegrable hρ_pos.le ?_
      exact (hg'_cont_sph.mul continuousOn_id).div (hg_cont_sph.pow (k + 1)) fun u hu ↦
        pow_ne_zero (k + 1) (hgu_ne_of_sphere u hu).2
    rw [circleIntegral.integral_sub hint1 hint2, sub_eq_zero] at hderiv_id
    have hcongr_phi : (∮ u in C(0, ρ), (g u ^ k)⁻¹) = ∮ u in C(0, ρ), Φ u / u ^ k := by
      refine circleIntegral.integral_congr hρ_pos.le fun u hu ↦ ?_
      obtain ⟨hu_ne, hgu_ne⟩ := hgu_ne_of_sphere u hu
      dsimp [Φ, q]
      rw [dslope_of_ne _ hu_ne, slope_def_field, hg.map_zero, sub_zero, inv_div, div_pow, sub_zero]
      field_simp [hu_ne, hgu_ne]
    rw [← hderiv_id, circleIntegral.integral_const_mul, hcongr_phi]
  have h_lhs_val : (∮ u in C(0, ρ), Φ u / u ^ k) =
      (2 * ↑Real.pi * I / ((k - 1).factorial : ℂ)) * iteratedDeriv (k - 1) Φ 0 := by
    have hcf := hΦ_cl.circleIntegral_one_div_sub_center_pow_smul hρ_pos (k - 1)
    have hcongr : (∮ u in C(0, ρ), (1 / (u - 0) ^ (k - 1 + 1)) • Φ u) =
        ∮ u in C(0, ρ), Φ u / u ^ k := by
      refine circleIntegral.integral_congr hρ_pos.le fun u hu ↦ ?_
      simp [sub_zero, Nat.sub_add_cancel hk, div_eq_mul_inv, mul_comm]
    rw [hcongr] at hcf
    simpa [smul_eq_mul] using hcf
  let b : ℕ → ℂ := fun m ↦ iteratedDeriv m f 0 / (m.factorial : ℂ)
  have h_ptwise : ∀ u ∈ Metric.sphere (0 : ℂ) ρ,
      deriv g u * u / g u ^ (k + 1) =
        (∑ m ∈ Finset.Ico 1 k, b m * (deriv g u / g u ^ (k - m + 1))) +
          b k * (deriv g u / g u) +
          Rf (g u) * deriv g u := by
    intro u hu
    obtain ⟨_, hgu_ne⟩ := hgu_ne_of_sphere u hu
    have hfu := hfg_cl u (Metric.sphere_subset_closedBall hu)
    have hsum := hf_sum_eq (g u)
    rw [hfu] at hsum
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert Finset.right_notMem_Ico] at hsum
    have hsum' : u = (∑ m ∈ Finset.Ico 1 k, b m * g u ^ m) +
        b k * g u ^ k + g u ^ (k + 1) * Rf (g u) := by
      dsimp [b]
      linear_combination hsum
    have h_split : deriv g u * u / g u ^ (k + 1) =
        (∑ m ∈ Finset.Ico 1 k, (b m * g u ^ m) * deriv g u / g u ^ (k + 1)) +
          ((b k * g u ^ k) * deriv g u / g u ^ (k + 1)) +
          ((g u ^ (k + 1) * Rf (g u)) * deriv g u / g u ^ (k + 1)) := by
      have hnum : deriv g u * u =
          deriv g u * ((∑ m ∈ Finset.Ico 1 k, b m * g u ^ m) +
            b k * g u ^ k + g u ^ (k + 1) * Rf (g u)) := by
        rw [← hsum']
      rw [hnum, mul_add, mul_add, Finset.mul_sum, add_div, add_div, Finset.sum_div]
      simp only [mul_comm (deriv g u)]
    rw [h_split]
    congr 2
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := (Finset.mem_Ico.mp hm).2
      have hpow : g u ^ (k + 1) = g u ^ m * g u ^ (k - m + 1) := by
        rw [← pow_add, show m + (k - m + 1) = k + 1 by omega]
      rw [hpow]
      field_simp [hgu_ne]
    · rw [pow_succ']
      field_simp [hgu_ne]
    · field_simp [hgu_ne]
  have hint_m : ∀ m ∈ Finset.Ico 1 k,
      CircleIntegrable (fun u ↦ b m * (deriv g u / g u ^ (k - m + 1))) 0 ρ := fun m _ ↦
    (hg_div_int (k - m)).const_mul (b m)
  have hint_k : CircleIntegrable (fun u ↦ b k * (deriv g u / g u)) 0 ρ := by
    have h0 := hg_div_int 0
    simp only [zero_add, pow_one] at h0
    exact h0.const_mul (b k)
  have hRf_comp_an : AnalyticOnNhd ℂ (fun u ↦ Rf (g u)) (Metric.closedBall 0 ρ) := fun u hu ↦
    (hball_rf (g u) (Metric.ball_subset_ball (min_le_right _ _) (hg_maps u hu))).comp
      (hg.differentiableOn.analyticAt (isOpen_ball.mem_nhds (hmem_ball_of_cl u hu)))
  have hdiff_R : DifferentiableOn ℂ (fun u ↦ Rf (g u) * deriv g u) (Metric.closedBall 0 ρ) :=
    (hRf_comp_an.differentiableOn).mul ((hg.differentiableOn.deriv isOpen_ball).mono
      (Metric.closedBall_subset_ball hρ_lt1))
  have hint_R : CircleIntegrable (fun u ↦ Rf (g u) * deriv g u) 0 ρ :=
    (hdiff_R.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hρ_pos.le
  have hR_zero : (∮ u in C(0, ρ), Rf (g u) * deriv g u) = 0 :=
    (hdiff_R.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hρ_pos.le
  have hk_val : (∮ u in C(0, ρ), deriv g u / g u) = 2 * ↑Real.pi * I := by
    have hsplit : ∀ u ∈ Metric.sphere (0 : ℂ) ρ,
        deriv g u / g u = (u - 0)⁻¹ + deriv (dslope g 0) u / dslope g 0 u := by
      intro u hu
      obtain ⟨hu_ne, _⟩ := hgu_ne_of_sphere u hu
      have hu_ball := hmem_ball_of_cl u (Metric.sphere_subset_closedBall hu)
      have hds_ne : dslope g 0 u ≠ 0 := dslope_zero_ne_zero_of_isSchlicht' hg hu_ball
      have hds_diff : DifferentiableAt ℂ (dslope g 0) u :=
        ((differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr
          hg.differentiableOn).differentiableAt (isOpen_ball.mem_nhds hu_ball)
      have hd_prod : HasDerivAt (fun x ↦ x * dslope g 0 x)
          (1 * dslope g 0 u + u * deriv (dslope g 0) u) u :=
        (hasDerivAt_id u).mul hds_diff.hasDerivAt
      have hev_g : (fun x ↦ x * dslope g 0 x) = g := by
        ext x; simpa [smul_eq_mul, hg.map_zero] using sub_smul_dslope g 0 x
      rw [hev_g] at hd_prod
      have hdg_eq : deriv g u = dslope g 0 u + u * deriv (dslope g 0) u := by
        simpa using hd_prod.deriv
      have hgu_eq : g u = u * dslope g 0 u := by
        simpa [smul_eq_mul, hg.map_zero] using (sub_smul_dslope g 0 u).symm
      rw [hdg_eq, hgu_eq, sub_zero]
      field_simp [hu_ne, hds_ne]
    have hi1 : CircleIntegrable (fun u : ℂ ↦ (u - 0)⁻¹) 0 ρ :=
      circleIntegrable_sub_inv_iff.mpr (Or.inr fun hmem ↦ by
        rw [mem_sphere_iff_norm, zero_sub, norm_neg, norm_zero, abs_of_pos hρ_pos] at hmem
        exact hρ_pos.ne hmem)
    have hi2 : CircleIntegrable (fun u ↦ deriv (dslope g 0) u / dslope g 0 u) 0 ρ := by
      refine ContinuousOn.circleIntegrable hρ_pos.le ?_
      have hds_diff :=
        (differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hg.differentiableOn
      have hsub : Metric.sphere (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) 1 :=
        Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρ_lt1)
      exact ((hds_diff.deriv isOpen_ball).continuousOn.mono hsub).div
        (hds_diff.continuousOn.mono hsub) fun u hu ↦
        dslope_zero_ne_zero_of_isSchlicht' hg (hsub hu)
    have h2_zero : (∮ u in C(0, ρ), deriv (dslope g 0) u / dslope g 0 u) = 0 := by
      have hds_diff :=
        (differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hg.differentiableOn
      have hlog : DifferentiableOn ℂ (fun u ↦ deriv (dslope g 0) u / dslope g 0 u)
          (Metric.closedBall 0 ρ) := by
        have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) 1 :=
          Metric.closedBall_subset_ball hρ_lt1
        exact ((hds_diff.deriv isOpen_ball).mono hsub).div (hds_diff.mono hsub) fun u hu ↦
          dslope_zero_ne_zero_of_isSchlicht' hg (hsub hu)
      exact (hlog.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hρ_pos.le
    rw [circleIntegral.integral_congr hρ_pos.le hsplit, circleIntegral.integral_add hi1 hi2,
      circleIntegral.integral_sub_center_inv 0 hρ_pos.ne', h2_zero, add_zero]
  have h_sum_zero : (∑ m ∈ Finset.Ico 1 k, ∮ u in C(0, ρ),
      b m * (deriv g u / g u ^ (k - m + 1))) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : m < k := (Finset.mem_Ico.mp hm).2
    rw [circleIntegral.integral_const_mul,
      circleIntegral_neg_pow_div_deriv_comp_zero hρ_pos hρ_lt1 hg (by omega), mul_zero]
  have hint_sum : CircleIntegrable
      (fun u ↦ ∑ m ∈ Finset.Ico 1 k, b m * (deriv g u / g u ^ (k - m + 1))) 0 ρ := by
    refine ContinuousOn.circleIntegrable hρ_pos.le ?_
    refine continuousOn_finsetSum _ fun m _ ↦ ?_
    exact continuousOn_const.mul (hg'_cont_sph.div (hg_cont_sph.pow (k - m + 1)) fun u hu ↦
      pow_ne_zero _ (hgu_ne_of_sphere u hu).2)
  have h_rhs_val : (∮ u in C(0, ρ), deriv g u * u / g u ^ (k + 1)) =
      (2 * ↑Real.pi * I) * b k := by
    rw [circleIntegral.integral_congr hρ_pos.le h_ptwise,
      circleIntegral.integral_add (f := fun u ↦ (∑ m ∈ Finset.Ico 1 k,
        b m * (deriv g u / g u ^ (k - m + 1))) + b k * (deriv g u / g u))
        (g := fun u ↦ Rf (g u) * deriv g u) (hint_sum.add hint_k) hint_R,
      circleIntegral.integral_add (f := fun u ↦ ∑ m ∈ Finset.Ico 1 k,
        b m * (deriv g u / g u ^ (k - m + 1)))
        (g := fun u ↦ b k * (deriv g u / g u)) hint_sum hint_k,
      circleIntegral.integral_fun_sum hint_m,
      h_sum_zero, zero_add, hR_zero, add_zero,
      circleIntegral.integral_const_mul, hk_val, mul_comm]
  have h_tot := (h_ibp.trans (by rw [h_lhs_val])).symm.trans h_rhs_val
  have h2piI_ne : (2 * ↑Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have h_div := mul_left_cancel₀ h2piI_ne (show (2 * ↑Real.pi * I) *
      (iteratedDeriv (k - 1) Φ 0 / ((k : ℂ) * ((k - 1).factorial : ℂ))) =
      (2 * ↑Real.pi * I) * b k by
    linear_combination h_tot)
  exact h_div.symm

private lemma isSchlicht_exterior_inversion {g : ℂ → ℂ} (hg : IsSchlicht g) :
    ∃ c : ℕ → ℂ, HasExteriorSchlichtExpansion (fun ζ ↦ (g ζ⁻¹)⁻¹) (-iteratedDeriv 2 g 0 / 2) c := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_ne : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 → g z ≠ 0 := fun hz hz0 hgz ↦
    hz0 (hg.injOn hz h0_mem (hgz.trans hg.map_zero.symm))
  have hinv_mem : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := fun hζ ↦ by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ
  let G : ℂ → ℂ := fun ζ ↦ (g ζ⁻¹)⁻¹
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 1 < ‖z‖} := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    exact ((hg.differentiableOn ζ⁻¹ (hinv_mem hζ)).comp ζ
      (differentiableWithinAt_inv hζ0 {z : ℂ | 1 < ‖z‖})
      fun _ hw ↦ hinv_mem hw).inv (h_ne (hinv_mem hζ) (inv_ne_zero hζ0))
  have hG_inj : Set.InjOn G {z : ℂ | 1 < ‖z‖} := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦
    inv_inj.mp (hg.injOn (hinv_mem hζ₁) (hinv_mem hζ₂) (inv_inj.mp heq))
  let q : ℂ → ℂ := fun u ↦ (dslope g 0 u)⁻¹
  have hq_hol : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hg.differentiableOn).inv
      fun u hu ↦ dslope_zero_ne_zero_of_isSchlicht' hg hu
  have hLq := (hq_hol.mono fun z (hz : z ∈ Metric.eball (0 : ℂ) 1 \ Metric.closedBall 0 0) ↦ by
    rw [mem_ball_zero_iff]; have he := hz.1; rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm] at he
    exact_mod_cast he).hasLaurentSeriesOnAnnulus le_rfl (ρ := 1 / 2) (by norm_num) (by norm_num)
  have hq_an : AnalyticAt ℂ q 0 := (hq_hol.analyticOnNhd isOpen_ball) 0 h0_mem
  have hc0_eq := hLq.coeff_zero_eq_of_analyticAt hq_an Filter.EventuallyEq.rfl
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    TauCeti.laurentPosPowerSeries (TauCeti.circleLaurentCoeff q 0 (1 / 2))
  have hq_fp : HasFPowerSeriesOnBall q p 0 1 := by
    have h1 := hLq.hasFPowerSeriesOnBall_update_of_neg_eq_zero
      (hLq.coeff_neg_add_one_eq_zero_of_analyticAt hq_an Filter.EventuallyEq.rfl)
    rwa [hc0_eq, Function.update_eq_self] at h1
  let d : ℕ → ℂ := fun m ↦ p.coeff m
  have hq0_val : q 0 = 1 := by simp [q, hg.deriv_zero]
  have hd0 : d 0 = 1 := by
    change p.coeff 0 = 1
    rw [TauCeti.coeff_laurentPosPowerSeries, Nat.cast_zero, hc0_eq, hq0_val]
  have hds_g_deriv : deriv (dslope g 0) 0 = iteratedDeriv 2 g 0 / 2 := by
    have hg_an : AnalyticAt ℂ g 0 := hg.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0_mem)
    obtain ⟨Rg, hRg, hEg⟩ := hg_an.exists_eq_sum_add_pow_mul 3
    have hev : dslope g 0 =ᶠ[𝓝 0] fun w ↦ 1 + (iteratedDeriv 2 g 0 / 2) * w + w ^ 2 * Rg w := by
      filter_upwards with w
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [hg.deriv_zero]
      · have he := hEg w
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
          iteratedDeriv_one, hg.map_zero, hg.deriv_zero, Nat.factorial_zero, Nat.factorial_one,
          Nat.factorial_two, pow_zero, Nat.cast_one, div_one, pow_one, smul_eq_mul,
          Nat.cast_ofNat] at he
        rw [dslope_of_ne _ hw0, slope_def_field, hg.map_zero, sub_zero, he]
        field_simp [hw0]; ring
    have hd_rhs : HasDerivAt (fun w : ℂ ↦ 1 + (iteratedDeriv 2 g 0 / 2) * w + w ^ 2 * Rg w)
        (iteratedDeriv 2 g 0 / 2) 0 := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ 1 + (iteratedDeriv 2 g 0 / 2) * w)
          (iteratedDeriv 2 g 0 / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (iteratedDeriv 2 g 0 / 2)).const_add 1
      have hd2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 * Rg w) 0 0 := by
        have h := (hasDerivAt_pow 2 (0 : ℂ)).fun_mul hRg.differentiableAt.hasDerivAt
        simpa using h
      have hadd := hd1.fun_add hd2
      exact hadd.congr_deriv (by simp)
    rw [hev.deriv_eq, hd_rhs.deriv]
  have hq_deriv0 : deriv q 0 = -iteratedDeriv 2 g 0 / 2 := by
    have hds_diff : DifferentiableAt ℂ (dslope g 0) 0 :=
      ((differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr
        hg.differentiableOn).differentiableAt (isOpen_ball.mem_nhds h0_mem)
    have hds0 : dslope g 0 0 = 1 := by simp [hg.deriv_zero]
    have hdq : HasDerivAt q (-deriv (dslope g 0) 0 / dslope g 0 0 ^ 2) 0 :=
      hds_diff.hasDerivAt.inv (by rw [hds0]; exact one_ne_zero)
    rw [hdq.deriv, hds0, hds_g_deriv, one_pow, div_one, neg_div]
  have hd1 : d 1 = -iteratedDeriv 2 g 0 / 2 := hq_fp.hasFPowerSeriesAt.deriv.symm.trans hq_deriv0
  refine ⟨fun n ↦ d (n + 1), hasExteriorSchlichtExpansion_iff.mpr ⟨hG_diff, hG_inj, fun ζ hζ ↦ ?_⟩⟩
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
  have hs := hq_fp.hasSum (y := ζ⁻¹) (by
    rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast mem_ball_zero_iff.mp (hinv_mem hζ))
  rw [zero_add] at hs
  have hsum_q : HasSum (fun m : ℕ ↦ (ζ⁻¹) ^ m * d m) (q ζ⁻¹) :=
    hs.congr_fun fun m ↦ by rw [p.apply_eq_pow_smul_coeff, smul_eq_mul]
  have hshift : HasSum (fun n : ℕ ↦ (ζ⁻¹) ^ (n + 2) * d (n + 2))
      (q ζ⁻¹ - 1 - (-iteratedDeriv 2 g 0 / 2) * ζ⁻¹) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr hsum_q
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one, hd0, hd1] at h2
    convert h2 using 1
    ring
  have hG_eq : G ζ - ζ - (-iteratedDeriv 2 g 0 / 2) =
      ζ * (q ζ⁻¹ - 1 - (-iteratedDeriv 2 g 0 / 2) * ζ⁻¹) := by
    have hinv_ne : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
    have hgz_ne : g ζ⁻¹ ≠ 0 := h_ne (hinv_mem hζ) hinv_ne
    dsimp [G, q]
    rw [dslope_of_ne _ hinv_ne, slope_def_field, hg.map_zero, sub_zero, sub_zero]
    field_simp [hζ0, hgz_ne]
  rw [hG_eq]
  refine (hshift.mul_left ζ).congr_fun fun n ↦ ?_
  have hexp : ζ * (ζ⁻¹) ^ (n + 2) = ζ ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow, show n + 2 = (n + 1) + 1 by omega, pow_succ ζ (n + 1)]
    field_simp [hζ0]
  rw [show d (n + 1 + 1) = d (n + 2) by rfl, ← hexp]; ring

private lemma norm_dslope_inv_le_on_sphere_half {g : ℂ → ℂ} (hg : IsSchlicht g)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) (1 / 2)) :
    ‖(dslope g 0 u)⁻¹‖ ≤ 2 + 1 / (2 * Real.sqrt 3) := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hu_norm : ‖u‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hu
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by rw [hu_norm]; norm_num)
  have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hu_norm]; norm_num
  have hgu_ne : g u ≠ 0 := fun h0 ↦ hu_ne (hg.injOn hu_ball h0_mem (h0.trans hg.map_zero.symm))
  obtain ⟨c, hG⟩ := isSchlicht_exterior_inversion hg
  have hgron_sum := summable_mul_norm_sq_of_hasExteriorSchlichtExpansion hG
  have hgron_le := tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion hG
  have hbieb := norm_iteratedDeriv_two_zero_div_two_le_two hg
  let ζ : ℂ := u⁻¹
  have hζ_norm : ‖ζ‖ = 2 := by dsimp [ζ]; rw [norm_inv, hu_norm]; norm_num
  have hζ_gt1 : 1 < ‖ζ‖ := by rw [hζ_norm]; norm_num
  have hsum_tail := (hasExteriorSchlichtExpansion_iff.mp hG).2.2 hζ_gt1
  have hG_val : (g ζ⁻¹)⁻¹ = (g u)⁻¹ := by simp [ζ]
  have hΦ_eq : (dslope g 0 u)⁻¹ = u * (g ζ⁻¹)⁻¹ := by
    rw [dslope_of_ne _ hu_ne, slope_def_field, hg.map_zero, sub_zero, sub_zero, inv_div, hG_val,
      div_eq_mul_inv]
  have htri_val : (dslope g 0 u)⁻¹ =
      1 + u * (-iteratedDeriv 2 g 0 / 2) +
        u * ∑' n : ℕ, c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ)) := by
    have h1 : (g ζ⁻¹)⁻¹ = ζ + (-iteratedDeriv 2 g 0 / 2) +
        ∑' n : ℕ, c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ)) := by
      have hts := hsum_tail.tsum_eq
      change ∑' n : ℕ, c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ)) =
          (g ζ⁻¹)⁻¹ - ζ - (-iteratedDeriv 2 g 0 / 2) at hts
      linear_combination -hts
    rw [hΦ_eq, h1, mul_add, mul_add, show u * ζ = 1 by dsimp [ζ]; exact mul_inv_cancel₀ hu_ne]
  have htail_le : ‖∑' n : ℕ, c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖ ≤ 1 / Real.sqrt 3 := by
    have hterm_norm : ∀ n : ℕ, ‖c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖ =
        ‖c (n + 1)‖ * (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      rw [norm_mul, norm_zpow, hζ_norm, zpow_neg, zpow_natCast, ← inv_pow]
      norm_num
    have hcs_fin : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, ‖c (n + 1)‖ * (1 / 2 : ℝ) ^ (n + 1)) ^ 2 ≤ 1 / 3 := by
      intro N
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ) * ‖c (n + 1)‖)
        (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) / Real.sqrt (n + 1 : ℝ))
      have hprod_eq : ∑ n ∈ Finset.range N,
          (Real.sqrt (n + 1 : ℝ) * ‖c (n + 1)‖) *
            ((1 / 2 : ℝ) ^ (n + 1) / Real.sqrt (n + 1 : ℝ)) =
          ∑ n ∈ Finset.range N, ‖c (n + 1)‖ * (1 / 2 : ℝ) ^ (n + 1) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hsn : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hsn]
      have h1_le : ∑ n ∈ Finset.range N, (Real.sqrt (n + 1 : ℝ) * ‖c (n + 1)‖) ^ 2 ≤ 1 := by
        have h_eq : ∑ n ∈ Finset.range N, (Real.sqrt (n + 1 : ℝ) * ‖c (n + 1)‖) ^ 2 =
            ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
        rw [h_eq]
        exact (hgron_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans hgron_le
      have h2_le : ∑ n ∈ Finset.range N,
          ((1 / 2 : ℝ) ^ (n + 1) / Real.sqrt (n + 1 : ℝ)) ^ 2 ≤ 1 / 3 := by
        have hgeom_sum : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
            fun _ _ h ↦ by omega
        have hterm_le : ∀ n : ℕ,
            ((1 / 2 : ℝ) ^ (n + 1) / Real.sqrt (n + 1 : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) ^ (n + 1) := by
          intro n
          rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, show (1 / 2 : ℝ) ^ ((n + 1) * 2) =
            (1 / 4 : ℝ) ^ (n + 1) by rw [mul_comm, pow_mul]; norm_num]
          exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hgeom_tsum : (∑' n : ℕ, (1 / 4 : ℝ) ^ (n + 1)) = 1 / 3 := by
          have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ))
            (by norm_num) (by norm_num))
          have ht := hshift.tsum_eq
          simp only [Finset.sum_range_one, pow_zero] at ht
          rw [ht]
          norm_num
        exact ((Finset.sum_le_sum fun n _ ↦ hterm_le n).trans
          (hgeom_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)).trans_eq hgeom_tsum
      rw [hprod_eq] at hcs
      have hmul_le : (∑ i ∈ Finset.range N, (Real.sqrt (↑i + 1) * ‖c (i + 1)‖) ^ 2) *
          (∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ (i + 1) / Real.sqrt (↑i + 1)) ^ 2) ≤ 1 * (1 / 3) :=
        mul_le_mul h1_le h2_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
      linarith
    have hnorm_sum_le : Summable (fun n : ℕ ↦ ‖c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖) := by
      refine summable_of_sum_range_le (c := 1 / Real.sqrt 3) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
      have hsq : (∑ n ∈ Finset.range N, ‖c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖) ^ 2 ≤
          (1 / Real.sqrt 3) ^ 2 := by
        calc (∑ n ∈ Finset.range N, ‖c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖) ^ 2
            = (∑ n ∈ Finset.range N, ‖c (n + 1)‖ * (1 / 2 : ℝ) ^ (n + 1)) ^ 2 := by
                congr 1; exact Finset.sum_congr rfl fun n _ ↦ hterm_norm n
          _ ≤ 1 / 3 := hcs_fin N
          _ = (1 / Real.sqrt 3) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hnn : 0 ≤ ∑ n ∈ Finset.range N, ‖c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg 3)]
    have htsum_le : ∑' n : ℕ, ‖c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖ ≤ 1 / Real.sqrt 3 := by
      refine hnorm_sum_le.tsum_le_of_sum_range_le fun N ↦ ?_
      have hsq : (∑ n ∈ Finset.range N, ‖c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖) ^ 2 ≤
          (1 / Real.sqrt 3) ^ 2 := by
        calc (∑ n ∈ Finset.range N, ‖c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖) ^ 2
            = (∑ n ∈ Finset.range N, ‖c (n + 1)‖ * (1 / 2 : ℝ) ^ (n + 1)) ^ 2 := by
                congr 1; exact Finset.sum_congr rfl fun n _ ↦ hterm_norm n
          _ ≤ 1 / 3 := hcs_fin N
          _ = (1 / Real.sqrt 3) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hnn : 0 ≤ ∑ n ∈ Finset.range N, ‖c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg 3)]
    exact (norm_tsum_le_tsum_norm hnorm_sum_le).trans htsum_le
  rw [htri_val]
  calc ‖1 + u * (-iteratedDeriv 2 g 0 / 2) +
          u * ∑' n : ℕ, c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖
      ≤ ‖1 + u * (-iteratedDeriv 2 g 0 / 2)‖ +
          ‖u * ∑' n : ℕ, c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖u * (-iteratedDeriv 2 g 0 / 2)‖) +
          ‖u‖ * ‖∑' n : ℕ, c (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))‖ := by
          gcongr
          · exact norm_add_le _ _
          · exact (norm_mul _ _).le
    _ ≤ (1 + (1 / 2 : ℝ) * 2) + (1 / 2 : ℝ) * (1 / Real.sqrt 3) := by
          rw [norm_one, norm_mul, hu_norm,
            show -iteratedDeriv 2 g 0 / 2 = -(iteratedDeriv 2 g 0 / 2) by ring, norm_neg]
          gcongr
    _ = 2 + 1 / (2 * Real.sqrt 3) := by ring

private lemma norm_iteratedDeriv_inverse_div_factorial_le_of_le_fourteen {f g : ℂ → ℂ}
    (hf0 : f 0 = 0) (hg : IsSchlicht g) (hf_an : AnalyticAt ℂ f 0)
    (hfg : (fun u ↦ f (g u)) =ᶠ[𝓝 0] id) {k : ℕ} (hk3 : 3 ≤ k) (hk14 : k ≤ 14) :
    ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ (4 : ℝ) ^ (k - 1) := by
  have hk1 : 1 ≤ k := by omega
  rw [lagrange_burmann_formula hf0 hg hf_an hfg hk1]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let q : ℂ → ℂ := fun u ↦ (dslope g 0 u)⁻¹
  have hq_hol : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hg.differentiableOn).inv
      fun u hu ↦ dslope_zero_ne_zero_of_isSchlicht' hg hu
  let Φ : ℂ → ℂ := fun u ↦ q u ^ k
  have hΦ_hol : DifferentiableOn ℂ Φ (Metric.ball 0 1) := hq_hol.pow k
  have hΦ_dc : DiffContOnCl ℂ Φ (Metric.ball 0 (1 / 2)) :=
    (hΦ_hol.mono (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))).diffContOnCl_ball
      subset_rfl
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (k - 1)
    (by norm_num : (0 : ℝ) < 1 / 2) hΦ_dc (C := (2 + 1 / (2 * Real.sqrt 3)) ^ k) fun u hu ↦ by
      dsimp [Φ, q]
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_dslope_inv_le_on_sphere_half hg hu) k
  have hbase_lt : 2 * (2 + 1 / (2 * Real.sqrt 3)) < 206 / 45 := by
    have hsqrt_gt : (45 / 26 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hinv_lt : 1 / Real.sqrt 3 < 26 / 45 := by
      rw [one_div, inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      linarith
    have hhalf_inv : 1 / (2 * Real.sqrt 3) = (1 / 2) * (1 / Real.sqrt 3) := by ring
    rw [hhalf_inv]
    linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
  have hpow_half : ((1 / 2 : ℝ) ^ (k - 1))⁻¹ = 2 ^ (k - 1) := by
    rw [one_div, inv_pow, inv_inv]
  have hmain_le :
      ‖iteratedDeriv (k - 1) Φ 0 / ((k : ℂ) * ((k - 1).factorial : ℂ))‖ ≤
        (1 / (2 * (k : ℝ))) * (206 / 45 : ℝ) ^ k := by
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have h1 : ‖iteratedDeriv (k - 1) Φ 0‖ / ((k : ℝ) * ((k - 1).factorial : ℝ)) ≤
        (((k - 1).factorial : ℝ) * (2 + 1 / (2 * Real.sqrt 3)) ^ k / (1 / 2 : ℝ) ^ (k - 1)) /
          ((k : ℝ) * ((k - 1).factorial : ℝ)) := by
      gcongr
    refine h1.trans ?_
    have h_eq :
        (((k - 1).factorial : ℝ) * (2 + 1 / (2 * Real.sqrt 3)) ^ k / (1 / 2 : ℝ) ^ (k - 1)) /
          ((k : ℝ) * ((k - 1).factorial : ℝ)) =
        (1 / (2 * (k : ℝ))) * (2 * (2 + 1 / (2 * Real.sqrt 3))) ^ k := by
      have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := hfac_pos.ne'
      have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      rw [div_div, div_eq_mul_inv _ ((1 / 2 : ℝ) ^ (k - 1) * _), mul_inv, hpow_half,
        mul_pow, h2k_eq]
      field_simp [hk_pos.ne', hfac_ne]
    rw [h_eq]
    gcongr
  refine hmain_le.trans ?_
  interval_cases k <;> norm_num

/-- **Inverse Taylor Coefficient Bound:** for $g \in \mathcal{S}$ and any local holomorphic
inverse $f$ satisfying $f(0) = 0$ and $f(g(u)) = u$ near $0$, all Taylor coefficients
$b_k = f^{(k)}(0) / k!$ ($k \ge 2$) satisfy $|b_k| \le 4^{k-1}$. -/
theorem norm_iteratedDeriv_inverse_div_factorial_le_four_pow {f g : ℂ → ℂ} (hf0 : f 0 = 0)
    (hg : IsSchlicht g) (hf_an : AnalyticAt ℂ f 0) (hfg : (fun u ↦ f (g u)) =ᶠ[𝓝 0] id)
    {k : ℕ} (hk : 2 ≤ k) :
    ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ (4 : ℝ) ^ (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa using norm_iteratedDeriv_two_zero_div_two_le_four_of_comp hg hf_an hfg
  · by_cases hk15 : 15 ≤ k
    · exact norm_iteratedDeriv_inverse_div_factorial_le_of_fifteen_le hg hf_an hfg hk15
    · exact norm_iteratedDeriv_inverse_div_factorial_le_of_le_fourteen hf0 hg hf_an hfg
        (by omega) (by omega)

end Complex
