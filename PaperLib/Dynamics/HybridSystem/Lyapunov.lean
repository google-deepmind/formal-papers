module

public import PaperLib.Dynamics.HybridSystem.HybridArc

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hybrid Lyapunov Functions, Average Dwell-Time Stability, and Multiple Lyapunov Functions

Quantitative Lyapunov stability and instability theory for hybrid, switched, and impulsive
dynamical systems (Goebel–Sanfelice–Teel, Hespanha–Morse, Branicky):
1. **Integrating-factor flow decay and master hybrid comparison bound**:
   `Dynamics.HasHybridLyapunovBound` packages slicewise continuity, interior decay $V' \le -r_c V$,
   and jump ratio bounds $V(\varphi(t, j + 1)) \le \mu V(\varphi(t, j))$ on any hybrid time domain
   $E$, yielding $V(\varphi(t, j)) \le \mu^j e^{-r_c t} V(\varphi(0, 0))$
   (`Dynamics.HasHybridLyapunovBound.apply_le`) and its normed-space Fréchet chain-rule corollary
   (`Dynamics.HybridInclusion.IsSolution.lyapunov_le_pow_mul_exp`).
2. **Global $(t + j)$-exponential stability under common Lyapunov functions**: for
   $\mu \le e^{-r_d}$, value and seminormed state decay exponentially in $t + j$ at rate
   $\min(r_c, r_d) > 0$ (`Dynamics.HasHybridLyapunovBound.apply_le_exp_min_add`,
   `Dynamics.HasHybridLyapunovBound.norm_le_exp_min_add`).
3. **Hespanha–Morse average dwell-time stability and impulsive stabilization**: under
   `Dynamics.HasAverageDwellTime` ($\mu \ge 1$, $\ln \mu < r_c \tau_a$), stabilizing flows overcome
   destabilizing jumps at rate $r_c - \ln \mu / \tau_a > 0$
   (`Dynamics.HasAverageDwellTime.lyapunov_le_rpow_mul_exp`); under `Dynamics.HasReverseDwellTime`
   ($0 < \mu < 1$, $\alpha \tau_{\max} < -\ln \mu$), contractive jumps stabilize unstable flows at
   rate $-\ln \mu / \tau_{\max} - \alpha > 0$
   (`Dynamics.HasReverseDwellTime.lyapunov_le_inv_mul_exp`).
4. **Branicky's finite-mode Multiple Lyapunov Functions theorem**: over a finite mode type $Q$,
   intra-mode nonincrease, re-entry nonincrease, and single-switch ratio $C \ge 1$ yield
   $V_{\sigma(k)}(\varphi(t, k)) \le C^{|Q| - 1} V_{\sigma(0)}(\varphi(0, 0))$
   (`Dynamics.IsEventSchedule.multiple_lyapunov_le`), seminormed growth $(c_2 / c_1)^{|Q| / p}$,
   and explicit $\varepsilon$-$\delta$ Lyapunov stability.
5. **Rapidly switched Hurwitz planar instability**: each planar spiral flow
   `Dynamics.switchedSpiralFlow` satisfies $V_a(\Phi_a(t) z) = e^{-2 t} V_a(z)$, yet alternating
   $\Phi_4$ and $\Phi_{1/4}$ along `Dynamics.quarterPeriodSchedule` ($\tau_k = k / 2 < \ln 4$)
   produces `Dynamics.divergentSwitchedArc` with $\varphi(m, 2m) = (0, (-16 / e)^m)$ diverging
   exponentially.

## Main declarations

- `Dynamics.HasHybridLyapunovBound`, `Dynamics.IsHybridTimeDomain.slice_lyapunov_le_exp_mul`,
  `Dynamics.HasHybridLyapunovBound.apply_le`, `Dynamics.IsHybridTimeDomain.lyapunov_le_pow_mul_exp`,
  `Dynamics.HybridInclusion.IsSolution.lyapunov_le_pow_mul_exp`.
- `Dynamics.HasHybridLyapunovBound.apply_le_exp_min_add`,
  `Dynamics.HasHybridLyapunovBound.exp_stability_of_common_lyapunov`,
  `Dynamics.HasHybridLyapunovBound.norm_le_exp_min_add`.
- `Dynamics.HasAverageDwellTime.rate_pos_of_log_lt`,
  `Dynamics.HasAverageDwellTime.lyapunov_le_rpow_mul_exp`,
  `Dynamics.HasAverageDwellTime.norm_le_rpow_mul_exp`, `Dynamics.HasReverseDwellTime`,
  `Dynamics.HasReverseDwellTime.impulsive_rate_pos`,
  `Dynamics.HasReverseDwellTime.lyapunov_le_inv_mul_exp`.
- `Dynamics.IsEventSchedule.multiple_lyapunov_le`,
  `Dynamics.IsEventSchedule.norm_le_of_multiple_lyapunov`,
  `Dynamics.IsEventSchedule.norm_lt_of_multiple_lyapunov`.
- `Dynamics.switchedSpiralMap`, `Dynamics.switchedSpiralFlow`, `Dynamics.switchedSpiralLyapunov`,
  `Dynamics.quarterPeriodSchedule`, `Dynamics.divergentSwitchedEntry`,
  `Dynamics.divergentSwitchedArc`, `Dynamics.divergentSwitchedArc_even`,
  `Dynamics.tendsto_abs_divergentSwitchedArc_snd`.
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics

private lemma le_rpow_div_mul_exp_of_rpow_le {a b c₁ B ν s p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc₁ : 0 < c₁) (hB : 0 ≤ B) (hp : 0 < p)
    (hle : c₁ * a ^ p ≤ B * Real.exp (-ν * s) * b ^ p) :
    a ≤ (B / c₁) ^ (1 / p) * Real.exp (-(ν / p) * s) * b := by
  have hdiv : a ^ p ≤ B / c₁ * Real.exp (-ν * s) * b ^ p := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg ha p) hdiv (one_div_nonneg.mpr hp.le)
  have hexp_pos : 0 ≤ Real.exp (-ν * s) := (Real.exp_pos _).le
  have hbc : 0 ≤ B / c₁ := div_nonneg hB hc₁.le
  rw [← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow (mul_nonneg hbc hexp_pos) (Real.rpow_nonneg hb p),
    Real.mul_rpow hbc hexp_pos, ← Real.exp_mul, ← Real.rpow_mul hb,
    mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
  rwa [show (-ν * s) * (1 / p) = -(ν / p) * s by ring] at hrpow

/-! ### Integrating-factor flow decay and master hybrid comparison bound -/
section MasterComparison

/-- Quantitative hybrid Lyapunov differential-and-difference comparison hypothesis on a hybrid time
domain $E \subseteq \mathbb{R} \times \mathbb{N}$ along $\varphi : \mathbb{R} \times \mathbb{N} \to
X$ for $V : X \to \mathbb{R}$ with flow decay rate $r_c \in \mathbb{R}$ and jump multiplier
$\mu \ge 0$. -/
def HasHybridLyapunovBound {X : Type*} (E : Set (ℝ × ℕ)) (φ : ℝ × ℕ → X) (V : X → ℝ)
    (r_c μ : ℝ) : Prop :=
  IsHybridTimeDomain E ∧ 0 ≤ μ ∧
    (∀ j : ℕ, ContinuousOn (fun t ↦ V (φ (t, j))) (hybridTimeSlice E j)) ∧
    (∀ j : ℕ, (hybridTimeSlice E j).Nontrivial →
      ∀ t ∈ interior (hybridTimeSlice E j),
        ∃ v' : ℝ, HasDerivAt (fun s ↦ V (φ (s, j))) v' t ∧ v' ≤ -r_c * V (φ (t, j))) ∧
    ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E → (t, j + 1) ∈ E → V (φ (t, j + 1)) ≤ μ * V (φ (t, j))
section Projections
variable {X : Type*} {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} {V : X → ℝ} {r_c μ : ℝ}

lemma hasHybridLyapunovBound_def (E : Set (ℝ × ℕ)) (φ : ℝ × ℕ → X) (V : X → ℝ) (r_c μ : ℝ) :
    HasHybridLyapunovBound E φ V r_c μ =
      (IsHybridTimeDomain E ∧ 0 ≤ μ ∧
        (∀ j : ℕ, ContinuousOn (fun t ↦ V (φ (t, j))) (hybridTimeSlice E j)) ∧
        (∀ j : ℕ, (hybridTimeSlice E j).Nontrivial →
          ∀ t ∈ interior (hybridTimeSlice E j),
            ∃ v' : ℝ, HasDerivAt (fun s ↦ V (φ (s, j))) v' t ∧ v' ≤ -r_c * V (φ (t, j))) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
          (t, j) ∈ E → (t, j + 1) ∈ E → V (φ (t, j + 1)) ≤ μ * V (φ (t, j))) := rfl

@[simp, grind =] lemma hasHybridLyapunovBound_iff :
    HasHybridLyapunovBound E φ V r_c μ ↔
      IsHybridTimeDomain E ∧ 0 ≤ μ ∧
        (∀ j : ℕ, ContinuousOn (fun t ↦ V (φ (t, j))) (hybridTimeSlice E j)) ∧
        (∀ j : ℕ, (hybridTimeSlice E j).Nontrivial →
          ∀ t ∈ interior (hybridTimeSlice E j),
            ∃ v' : ℝ, HasDerivAt (fun s ↦ V (φ (s, j))) v' t ∧ v' ≤ -r_c * V (φ (t, j))) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
          (t, j) ∈ E → (t, j + 1) ∈ E → V (φ (t, j + 1)) ≤ μ * V (φ (t, j)) := Iff.rfl

lemma HasHybridLyapunovBound.isHybridTimeDomain (h : HasHybridLyapunovBound E φ V r_c μ) :
    IsHybridTimeDomain E := h.1

lemma HasHybridLyapunovBound.jump_mul_nonneg (h : HasHybridLyapunovBound E φ V r_c μ) :
    0 ≤ μ := h.2.1

lemma HasHybridLyapunovBound.continuousOn_slice (h : HasHybridLyapunovBound E φ V r_c μ) (j : ℕ) :
    ContinuousOn (fun t ↦ V (φ (t, j))) (hybridTimeSlice E j) := h.2.2.1 j

lemma HasHybridLyapunovBound.exists_hasDerivAt_of_mem_interior
    (h : HasHybridLyapunovBound E φ V r_c μ) {j : ℕ} (hnt : (hybridTimeSlice E j).Nontrivial)
    {t : ℝ} (ht : t ∈ interior (hybridTimeSlice E j)) :
    ∃ v' : ℝ, HasDerivAt (fun s ↦ V (φ (s, j))) v' t ∧ v' ≤ -r_c * V (φ (t, j)) :=
  h.2.2.2.1 j hnt t ht

lemma HasHybridLyapunovBound.jump_le (h : HasHybridLyapunovBound E φ V r_c μ) {t : ℝ} {j : ℕ}
    (ht : (t, j) ∈ E) (ht1 : (t, j + 1) ∈ E) : V (φ (t, j + 1)) ≤ μ * V (φ (t, j)) :=
  h.2.2.2.2 ht ht1

/-- Single-slice integrating-factor decay $V(\varphi(b, j)) \le e^{-r_c (b - a)} V(\varphi(a, j))$
for $(a, j), (b, j) \in E$ with $a \le b$. -/
theorem IsHybridTimeDomain.slice_lyapunov_le_exp_mul (hE : IsHybridTimeDomain E) {j : ℕ} {a b : ℝ}
    (ha : (a, j) ∈ E) (hb : (b, j) ∈ E) (hab : a ≤ b)
    (hcont : ContinuousOn (fun t ↦ V (φ (t, j))) (hybridTimeSlice E j))
    (hderiv : (hybridTimeSlice E j).Nontrivial → ∀ t ∈ interior (hybridTimeSlice E j),
      ∃ v' : ℝ, HasDerivAt (fun s ↦ V (φ (s, j))) v' t ∧ v' ≤ -r_c * V (φ (t, j))) :
    V (φ (b, j)) ≤ Real.exp (-r_c * (b - a)) * V (φ (a, j)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hnt := hE.nontrivial_hybridTimeSlice_of_lt ha hb hlt
    have hIoo := hE.Ioo_subset_interior_hybridTimeSlice ha hb hlt
    let g : ℝ → ℝ := fun s ↦ Real.exp (r_c * s) * V (φ (s, j))
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn.mul
        (hcont.mono (hE.Icc_subset_hybridTimeSlice ha hb))
    have hg_step : ∀ s ∈ Set.Ioo a b, ∃ g' : ℝ, HasDerivAt g g' s ∧ g' ≤ 0 := by
      intro s hs
      obtain ⟨v', hv', hv'_le⟩ := hderiv hnt s (hIoo hs)
      have hexp : HasDerivAt (fun u ↦ Real.exp (r_c * u)) (Real.exp (r_c * s) * r_c) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul r_c).exp
      refine ⟨Real.exp (r_c * s) * r_c * V (φ (s, j)) + Real.exp (r_c * s) * v', hexp.mul hv', ?_⟩
      rw [show Real.exp (r_c * s) * r_c * V (φ (s, j)) + Real.exp (r_c * s) * v' =
        Real.exp (r_c * s) * (v' + r_c * V (φ (s, j))) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hg_cont
      (fun s hs ↦ (hg_step s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
    obtain ⟨g', hg'_deriv, hg'_nonpos⟩ := hg_step ξ hξ
    have hslope_nonpos : (g b - g a) / (b - a) ≤ 0 := by rwa [← hslope, hg'_deriv.deriv]
    have hgb_le_ga : g b ≤ g a := by nlinarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hslope_nonpos]
    have hmul := mul_le_mul_of_nonneg_left hgb_le_ga (Real.exp_pos (-r_c * b)).le
    have hlhs : Real.exp (-r_c * b) * g b = V (φ (b, j)) := by
      dsimp only [g]
      rw [← mul_assoc, ← Real.exp_add, show -r_c * b + r_c * b = 0 by ring, Real.exp_zero, one_mul]
    have hrhs : Real.exp (-r_c * b) * g a = Real.exp (-r_c * (b - a)) * V (φ (a, j)) := by
      dsimp only [g]
      rw [← mul_assoc, ← Real.exp_add, show -r_c * b + r_c * a = -r_c * (b - a) by ring]
    rwa [hlhs, hrhs] at hmul

/-- Master hybrid Lyapunov comparison bound: under `HasHybridLyapunovBound E φ V r_c μ`, every
$(t, j) \in E$ satisfies $V(\varphi(t, j)) \le \mu^j e^{-r_c t} V(\varphi(0, 0))$. -/
theorem HasHybridLyapunovBound.apply_le (h : HasHybridLyapunovBound E φ V r_c μ) {t : ℝ} {j : ℕ}
    (hp : (t, j) ∈ E) : V (φ (t, j)) ≤ μ ^ j * Real.exp (-r_c * t) * V (φ (0, 0)) := by
  refine h.isHybridTimeDomain.prop_of_mem
    (P := fun p ↦ V (φ p) ≤ μ ^ p.2 * Real.exp (-r_c * p.1) * V (φ (0, 0)))
    (fun _ ↦ by simp) ?_ ?_ hp
  · intro k a b hab ha hb hPa
    calc
      V (φ (b, k)) ≤ Real.exp (-r_c * (b - a)) * V (φ (a, k)) :=
        Dynamics.IsHybridTimeDomain.slice_lyapunov_le_exp_mul h.isHybridTimeDomain ha hb hab
          (h.continuousOn_slice k) (fun hnt s hs ↦ h.exists_hasDerivAt_of_mem_interior hnt hs)
      _ ≤ Real.exp (-r_c * (b - a)) * (μ ^ k * Real.exp (-r_c * a) * V (φ (0, 0))) :=
        mul_le_mul_of_nonneg_left hPa (Real.exp_pos _).le
      _ = μ ^ k * (Real.exp (-r_c * (b - a)) * Real.exp (-r_c * a)) * V (φ (0, 0)) := by ring
      _ = μ ^ k * Real.exp (-r_c * b) * V (φ (0, 0)) := by
        rw [← Real.exp_add, show -r_c * (b - a) + -r_c * a = -r_c * b by ring]
  · intro s k hs hs1 hPs
    calc
      V (φ (s, k + 1)) ≤ μ * V (φ (s, k)) := h.jump_le hs hs1
      _ ≤ μ * (μ ^ k * Real.exp (-r_c * s) * V (φ (0, 0))) :=
        mul_le_mul_of_nonneg_left hPs h.jump_mul_nonneg
      _ = μ ^ (k + 1) * Real.exp (-r_c * s) * V (φ (0, 0)) := by rw [pow_succ']; ring

/-- Direct hypothesis form of the master hybrid comparison bound on a hybrid time domain $E$. -/
theorem IsHybridTimeDomain.lyapunov_le_pow_mul_exp (hE : IsHybridTimeDomain E) (hμ : 0 ≤ μ)
    (hcont : ∀ j : ℕ, ContinuousOn (fun t ↦ V (φ (t, j))) (hybridTimeSlice E j))
    (hderiv : ∀ j : ℕ, (hybridTimeSlice E j).Nontrivial → ∀ t ∈ interior (hybridTimeSlice E j),
      ∃ v' : ℝ, HasDerivAt (fun s ↦ V (φ (s, j))) v' t ∧ v' ≤ -r_c * V (φ (t, j)))
    (hjump : ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E → (t, j + 1) ∈ E → V (φ (t, j + 1)) ≤ μ * V (φ (t, j)))
    {t : ℝ} {j : ℕ} (hp : (t, j) ∈ E) :
    V (φ (t, j)) ≤ μ ^ j * Real.exp (-r_c * t) * V (φ (0, 0)) :=
  HasHybridLyapunovBound.apply_le ⟨hE, hμ, hcont, hderiv, hjump⟩ hp
end Projections
section NormedInclusion
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : HybridInclusion Y}
  {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → Y} {V : Y → ℝ} {DV : Y → (Y →L[ℝ] ℝ)} {r_c μ : ℝ}

/-- Normed-space Fréchet chain-rule criterion for `HasHybridLyapunovBound` along any hybrid solution
$(E_{\mathrm{dom}}, \varphi)$ of a hybrid inclusion $\mathcal{H} = (C, F, D, G)$ on a real normed
vector space $Y$. -/
theorem HybridInclusion.IsSolution.hasHybridLyapunovBound (hsol : H.IsSolution E_dom φ)
    (hμ : 0 ≤ μ) (hV_cont : Continuous V)
    (hV_fderiv : ∀ x ∈ H.flowSet, HasFDerivAt V (DV x) x ∧ ∀ v ∈ H.flowMap x, DV x v ≤ -r_c * V x)
    (hV_jump : ∀ x ∈ H.jumpSet, ∀ y ∈ H.jumpMap x, V y ≤ μ * V x) :
    HasHybridLyapunovBound E_dom φ V r_c μ := by
  refine ⟨hsol.isHybridTimeDomain, hμ, fun j ↦ hV_cont.comp_continuousOn
    (hsol.isHybridArc.continuousOn_slice j), ?_, ?_⟩
  · intro j _ t ht
    obtain ⟨v, hvF, hv_deriv⟩ := hsol.exists_hasDerivAt ht
    obtain ⟨hV_fd, hDV_le⟩ := hV_fderiv (φ (t, j)) (hsol.mem_flowSet ht)
    exact ⟨DV (φ (t, j)) v, hV_fd.comp_hasDerivAt t hv_deriv, hDV_le v hvF⟩
  · intro t j ht ht1
    exact hV_jump (φ (t, j)) (hsol.mem_jumpSet ht ht1) (φ (t, j + 1)) (hsol.mem_jumpMap ht ht1)

/-- Normed-space Fréchet chain-rule trajectory comparison bound along any hybrid solution
$(E_{\mathrm{dom}}, \varphi)$ of a hybrid inclusion $\mathcal{H} = (C, F, D, G)$ on a real normed
vector space $Y$. -/
theorem HybridInclusion.IsSolution.lyapunov_le_pow_mul_exp (hsol : H.IsSolution E_dom φ)
    (hμ : 0 ≤ μ) (hV_cont : Continuous V)
    (hV_fderiv : ∀ x ∈ H.flowSet, HasFDerivAt V (DV x) x ∧ ∀ v ∈ H.flowMap x, DV x v ≤ -r_c * V x)
    (hV_jump : ∀ x ∈ H.jumpSet, ∀ y ∈ H.jumpMap x, V y ≤ μ * V x)
    {t : ℝ} {j : ℕ} (hp : (t, j) ∈ E_dom) :
    V (φ (t, j)) ≤ μ ^ j * Real.exp (-r_c * t) * V (φ (0, 0)) :=
  (hsol.hasHybridLyapunovBound hμ hV_cont hV_fderiv hV_jump).apply_le hp
end NormedInclusion

/-- Positive witness for `HasHybridLyapunovBound` on $\mathbb{R}$ over `pureFlowTimeDomain`. -/
lemma hasHybridLyapunovBound_pureFlowTimeDomain_exp :
    HasHybridLyapunovBound pureFlowTimeDomain (fun p ↦ Real.exp (-p.1))
      (fun x : ℝ ↦ x ^ 2) 2 1 := by
  refine ⟨isHybridTimeDomain_pureFlowTimeDomain, zero_le_one,
    fun _ ↦ ((Real.continuous_exp.comp continuous_neg).pow 2).continuousOn, ?_,
    fun _ j _ ht1 ↦ (Nat.succ_ne_zero j (mem_pureFlowTimeDomain_iff.mp ht1).2).elim⟩
  intro _ _ t _
  have hfn : (fun s : ℝ ↦ Real.exp (-s) ^ 2) = fun s : ℝ ↦ Real.exp (-2 * s) := by
    ext s; rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * -2) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
  refine ⟨Real.exp (-2 * t) * -2, hfn ▸ hexp, ?_⟩
  have hsq : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  linarith

/-- Negative witness for `HasHybridLyapunovBound` on $\mathbb{R}$ over `pureFlowTimeDomain`. -/
lemma not_hasHybridLyapunovBound_pureFlowTimeDomain_id :
    ¬ HasHybridLyapunovBound pureFlowTimeDomain (fun p ↦ p.1 + 1) (fun x : ℝ ↦ x) 1 1 := by
  intro h
  have h0 : ((0 : ℝ), 0) ∈ pureFlowTimeDomain := mem_pureFlowTimeDomain_iff.mpr ⟨le_rfl, rfl⟩
  have h2 : ((2 : ℝ), 0) ∈ pureFlowTimeDomain := mem_pureFlowTimeDomain_iff.mpr ⟨by norm_num, rfl⟩
  have hnt := isHybridTimeDomain_pureFlowTimeDomain.nontrivial_hybridTimeSlice_of_lt h0 h2
    (by norm_num)
  have hmem : (1 : ℝ) ∈ interior (hybridTimeSlice pureFlowTimeDomain 0) :=
    isHybridTimeDomain_pureFlowTimeDomain.Ioo_subset_interior_hybridTimeSlice h0 h2 (by norm_num)
      ⟨by norm_num, by norm_num⟩
  obtain ⟨v', hv', hle⟩ := h.exists_hasDerivAt_of_mem_interior hnt hmem
  linarith [hv'.unique ((hasDerivAt_id' (1 : ℝ)).add_const (1 : ℝ))]

/-- Non-vacuity witness: `HasHybridLyapunovBound` is satisfiable on $\mathbb{R}$. -/
lemma exists_hasHybridLyapunovBound :
    ∃ (E : Set (ℝ × ℕ)) (φ : ℝ × ℕ → ℝ) (V : ℝ → ℝ),
      E.Nonempty ∧ HasHybridLyapunovBound E φ V 2 1 :=
  ⟨pureFlowTimeDomain, fun p ↦ Real.exp (-p.1), fun x ↦ x ^ 2,
    ⟨(0, 0), mem_pureFlowTimeDomain_iff.mpr ⟨le_rfl, rfl⟩⟩,
    hasHybridLyapunovBound_pureFlowTimeDomain_exp⟩

/-- Non-tautology witness: `HasHybridLyapunovBound` is refutable on $\mathbb{R}$. -/
lemma exists_not_hasHybridLyapunovBound :
    ∃ (E : Set (ℝ × ℕ)) (φ : ℝ × ℕ → ℝ) (V : ℝ → ℝ),
      IsHybridTimeDomain E ∧ ¬ HasHybridLyapunovBound E φ V 1 1 :=
  ⟨pureFlowTimeDomain, fun p ↦ p.1 + 1, id, isHybridTimeDomain_pureFlowTimeDomain,
    not_hasHybridLyapunovBound_pureFlowTimeDomain_id⟩
end MasterComparison

/-! ### Global hybrid-time exponential stability under common Lyapunov functions -/
section CommonLyapunov
section SetCarrier
variable {X : Type*} {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} {V : X → ℝ} {r_c r_d μ : ℝ}

/-- Global hybrid-time comparison bound $V(\varphi(t, j)) \le e^{-\min(r_c, r_d)(t + j)}
V(\varphi(0, 0))$ under $\mu \le e^{-r_d}$ and $V(\varphi(0, 0)) \ge 0$. -/
theorem HasHybridLyapunovBound.apply_le_exp_min_add (h : HasHybridLyapunovBound E φ V r_c μ)
    (hμ : μ ≤ Real.exp (-r_d)) (hV0 : 0 ≤ V (φ (0, 0))) {t : ℝ} {j : ℕ} (hp : (t, j) ∈ E) :
    V (φ (t, j)) ≤ Real.exp (-min r_c r_d * (t + j)) * V (φ (0, 0)) := by
  have ht0 : 0 ≤ t := h.isHybridTimeDomain.nonneg_of_mem hp
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpow_le : μ ^ j ≤ Real.exp (-min r_c r_d * j) := by
    calc
      μ ^ j ≤ (Real.exp (-r_d)) ^ j := pow_le_pow_left₀ h.jump_mul_nonneg hμ j
      _ = Real.exp (j * (-r_d)) := (Real.exp_natCast_mul j (-r_d)).symm
      _ ≤ Real.exp (-min r_c r_d * j) := Real.exp_le_exp.mpr (by nlinarith [min_le_right r_c r_d])
  have hexp_le : Real.exp (-r_c * t) ≤ Real.exp (-min r_c r_d * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left r_c r_d])
  have hprod_le : μ ^ j * Real.exp (-r_c * t) ≤ Real.exp (-min r_c r_d * (t + j)) := by
    calc
      μ ^ j * Real.exp (-r_c * t) ≤ Real.exp (-min r_c r_d * j) * Real.exp (-min r_c r_d * t) :=
        mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-min r_c r_d * (t + j)) := by rw [← Real.exp_add]; congr 1; ring
  exact (h.apply_le hp).trans (mul_le_mul_of_nonneg_right hprod_le hV0)

/-- Global hybrid-time exponential stability under $r_c > 0$, $r_d > 0$, and $\mu \le e^{-r_d}$. -/
theorem HasHybridLyapunovBound.exp_stability_of_common_lyapunov
    (h : HasHybridLyapunovBound E φ V r_c μ) (hrc : 0 < r_c) (hrd : 0 < r_d)
    (hμ : μ ≤ Real.exp (-r_d)) (hV0 : 0 ≤ V (φ (0, 0))) :
    0 < min r_c r_d ∧
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E →
        V (φ (t, j)) ≤ Real.exp (-min r_c r_d * (t + j)) * V (φ (0, 0)) :=
  ⟨lt_min hrc hrd, fun _ _ hp ↦ h.apply_le_exp_min_add hμ hV0 hp⟩
end SetCarrier

/-- Seminormed state $(t + j)$-exponential decay under $c_1 \|x\|^p \le V(x) \le c_2 \|x\|^p$. -/
theorem HasHybridLyapunovBound.norm_le_exp_min_add {X : Type*} [SeminormedAddCommGroup X]
    {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} {V : X → ℝ} {r_c r_d μ c₁ c₂ p : ℝ}
    (h : HasHybridLyapunovBound E φ V r_c μ) (hμ : μ ≤ Real.exp (-r_d)) (hc₁ : 0 < c₁)
    (hc₂ : 0 ≤ c₂) (hp_pos : 0 < p) (hsandwich : ∀ x : X, c₁ * ‖x‖ ^ p ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ p)
    {t : ℝ} {j : ℕ} (hp : (t, j) ∈ E) :
    ‖φ (t, j)‖ ≤
      (c₂ / c₁) ^ (1 / p) * Real.exp (-(min r_c r_d / p) * (t + j)) * ‖φ (0, 0)‖ := by
  have hV0 : 0 ≤ V (φ (0, 0)) :=
    (mul_nonneg hc₁.le (Real.rpow_nonneg (norm_nonneg _) p)).trans (hsandwich (φ (0, 0))).1
  have hV_le : c₁ * ‖φ (t, j)‖ ^ p ≤
      c₂ * Real.exp (-min r_c r_d * (t + j)) * ‖φ (0, 0)‖ ^ p := by
    calc
      c₁ * ‖φ (t, j)‖ ^ p ≤ V (φ (t, j)) := (hsandwich (φ (t, j))).1
      _ ≤ Real.exp (-min r_c r_d * (t + j)) * V (φ (0, 0)) := h.apply_le_exp_min_add hμ hV0 hp
      _ ≤ Real.exp (-min r_c r_d * (t + j)) * (c₂ * ‖φ (0, 0)‖ ^ p) :=
        mul_le_mul_of_nonneg_left (hsandwich (φ (0, 0))).2 (Real.exp_pos _).le
      _ = c₂ * Real.exp (-min r_c r_d * (t + j)) * ‖φ (0, 0)‖ ^ p := by ring
  exact le_rpow_div_mul_exp_of_rpow_le (norm_nonneg _) (norm_nonneg _) hc₁ hc₂ hp_pos hV_le
end CommonLyapunov

/-! ### Hespanha–Morse average dwell-time stability and reverse dwell-time stabilization -/
section AverageAndReverseDwellTime
section AverageProps
variable {X : Type*} {τ : ℕ → ℝ} {τ_a N₀ r_c μ : ℝ}

/-- Net Hespanha–Morse decay rate positivity $r_c - \ln \mu / \tau_a > 0$ under
$\ln \mu < r_c \tau_a$. -/
lemma HasAverageDwellTime.rate_pos_of_log_lt (hτ : HasAverageDwellTime τ τ_a N₀)
    (hlog : Real.log μ < r_c * τ_a) : 0 < r_c - Real.log μ / τ_a :=
  sub_pos.mpr ((div_lt_iff₀ hτ.pos).mpr hlog)

/-- Hespanha–Morse average dwell-time Lyapunov bound $V(\varphi(t, j)) \le \mu^{N_0}
\exp(-(r_c - \ln \mu / \tau_a) t) V(\varphi(0, 0))$ on `eventTimeDomain τ` for $\mu \ge 1$. -/
theorem HasAverageDwellTime.lyapunov_le_rpow_mul_exp (hτ : HasAverageDwellTime τ τ_a N₀)
    {φ : ℝ × ℕ → X} {V : X → ℝ} (hV : HasHybridLyapunovBound (eventTimeDomain τ) φ V r_c μ)
    (hμ : 1 ≤ μ) (hV0 : 0 ≤ V (φ (0, 0))) {t : ℝ} {j : ℕ} (hp : (t, j) ∈ eventTimeDomain τ) :
    V (φ (t, j)) ≤ μ ^ N₀ * Real.exp (-(r_c - Real.log μ / τ_a) * t) * V (φ (0, 0)) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ
  have hpow_le : μ ^ j ≤ μ ^ N₀ * Real.exp (Real.log μ / τ_a * t) := by
    rw [← Real.rpow_natCast μ j, Real.rpow_def_of_pos hμ_pos, Real.rpow_def_of_pos hμ_pos,
      ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left (hτ.cast_le_of_mem_eventTimeDomain hp)
      (Real.log_nonneg hμ)
    rwa [show Real.log μ * (N₀ + t / τ_a) = Real.log μ * N₀ + Real.log μ / τ_a * t by ring]
      at hmul
  have hprod_le :
      μ ^ j * Real.exp (-r_c * t) ≤ μ ^ N₀ * Real.exp (-(r_c - Real.log μ / τ_a) * t) := by
    calc
      μ ^ j * Real.exp (-r_c * t)
        ≤ (μ ^ N₀ * Real.exp (Real.log μ / τ_a * t)) * Real.exp (-r_c * t) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = μ ^ N₀ * (Real.exp (Real.log μ / τ_a * t) * Real.exp (-r_c * t)) := by ring
      _ = μ ^ N₀ * Real.exp (-(r_c - Real.log μ / τ_a) * t) := by rw [← Real.exp_add]; congr 2; ring
  exact (hV.apply_le hp).trans (mul_le_mul_of_nonneg_right hprod_le hV0)

/-- Combined Hespanha–Morse average dwell-time exponential stability theorem under $\mu \ge 1$ and
$\ln \mu < r_c \tau_a$. -/
theorem HasAverageDwellTime.exp_stability_of_log_lt (hτ : HasAverageDwellTime τ τ_a N₀)
    {φ : ℝ × ℕ → X} {V : X → ℝ} (hV : HasHybridLyapunovBound (eventTimeDomain τ) φ V r_c μ)
    (hμ : 1 ≤ μ) (hlog : Real.log μ < r_c * τ_a) (hV0 : 0 ≤ V (φ (0, 0))) :
    0 < r_c - Real.log μ / τ_a ∧
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ eventTimeDomain τ →
        V (φ (t, j)) ≤ μ ^ N₀ * Real.exp (-(r_c - Real.log μ / τ_a) * t) * V (φ (0, 0)) :=
  ⟨Dynamics.HasAverageDwellTime.rate_pos_of_log_lt hτ hlog,
    fun _ _ hp ↦ Dynamics.HasAverageDwellTime.lyapunov_le_rpow_mul_exp hτ hV hμ hV0 hp⟩
end AverageProps

/-- Seminormed state exponential decay under Hespanha–Morse average dwell time and $p$-power
Lyapunov sandwich $c_1 \|x\|^p \le V(x) \le c_2 \|x\|^p$. -/
theorem HasAverageDwellTime.norm_le_rpow_mul_exp {X : Type*} [SeminormedAddCommGroup X]
    {τ : ℕ → ℝ} {τ_a N₀ r_c μ c₁ c₂ p : ℝ} (hτ : HasAverageDwellTime τ τ_a N₀)
    {φ : ℝ × ℕ → X} {V : X → ℝ} (hV : HasHybridLyapunovBound (eventTimeDomain τ) φ V r_c μ)
    (hμ : 1 ≤ μ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hp_pos : 0 < p)
    (hsandwich : ∀ x : X, c₁ * ‖x‖ ^ p ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ p)
    {t : ℝ} {j : ℕ} (hp : (t, j) ∈ eventTimeDomain τ) :
    ‖φ (t, j)‖ ≤
      (c₂ * μ ^ N₀ / c₁) ^ (1 / p) *
        Real.exp (-((r_c - Real.log μ / τ_a) / p) * t) * ‖φ (0, 0)‖ := by
  have hV0 : 0 ≤ V (φ (0, 0)) :=
    (mul_nonneg hc₁.le (Real.rpow_nonneg (norm_nonneg _) p)).trans (hsandwich (φ (0, 0))).1
  have hμN : 0 ≤ c₂ * μ ^ N₀ := mul_nonneg hc₂ (Real.rpow_nonneg (zero_le_one.trans hμ) N₀)
  have hV_le : c₁ * ‖φ (t, j)‖ ^ p ≤
      (c₂ * μ ^ N₀) * Real.exp (-(r_c - Real.log μ / τ_a) * t) * ‖φ (0, 0)‖ ^ p := by
    calc
      c₁ * ‖φ (t, j)‖ ^ p ≤ V (φ (t, j)) := (hsandwich (φ (t, j))).1
      _ ≤ μ ^ N₀ * Real.exp (-(r_c - Real.log μ / τ_a) * t) * V (φ (0, 0)) :=
        Dynamics.HasAverageDwellTime.lyapunov_le_rpow_mul_exp hτ hV hμ hV0 hp
      _ ≤ μ ^ N₀ * Real.exp (-(r_c - Real.log μ / τ_a) * t) * (c₂ * ‖φ (0, 0)‖ ^ p) :=
        mul_le_mul_of_nonneg_left (hsandwich (φ (0, 0))).2
          (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hμ) N₀) (Real.exp_pos _).le)
      _ = (c₂ * μ ^ N₀) * Real.exp (-(r_c - Real.log μ / τ_a) * t) * ‖φ (0, 0)‖ ^ p := by ring
  exact le_rpow_div_mul_exp_of_rpow_le (norm_nonneg _) (norm_nonneg _) hc₁ hμN hp_pos hV_le

/-- Reverse dwell-time (maximum inter-impulse interval) condition on an event schedule $\tau$:
$\tau$ is an event schedule with $\tau_{k+1} - \tau_k \le \tau_{\max}$ for all $k \in \mathbb{N}$
and $\tau_{\max} > 0$. -/
def HasReverseDwellTime (τ : ℕ → ℝ) (τ_max : ℝ) : Prop :=
  IsEventSchedule τ ∧ 0 < τ_max ∧ ∀ k : ℕ, τ (k + 1) - τ k ≤ τ_max
section ReverseProps
variable {τ : ℕ → ℝ} {τ_max : ℝ}

lemma hasReverseDwellTime_def (τ : ℕ → ℝ) (τ_max : ℝ) :
    HasReverseDwellTime τ τ_max =
      (IsEventSchedule τ ∧ 0 < τ_max ∧ ∀ k : ℕ, τ (k + 1) - τ k ≤ τ_max) := rfl

@[simp, grind =] lemma hasReverseDwellTime_iff :
    HasReverseDwellTime τ τ_max ↔
      IsEventSchedule τ ∧ 0 < τ_max ∧ ∀ k : ℕ, τ (k + 1) - τ k ≤ τ_max := Iff.rfl

lemma HasReverseDwellTime.isEventSchedule (h : HasReverseDwellTime τ τ_max) :
    IsEventSchedule τ := h.1

lemma HasReverseDwellTime.pos (h : HasReverseDwellTime τ τ_max) : 0 < τ_max := h.2.1

lemma HasReverseDwellTime.step_le (h : HasReverseDwellTime τ τ_max) (k : ℕ) :
    τ (k + 1) - τ k ≤ τ_max := h.2.2 k

/-- Telescoping upper bound $\tau_j - \tau_i \le (j - i) \tau_{\max}$ for $i \le j$. -/
lemma HasReverseDwellTime.sub_le_mul (h : HasReverseDwellTime τ τ_max) {i j : ℕ} (hij : i ≤ j) :
    τ j - τ i ≤ ((j - i : ℕ) : ℝ) * τ_max := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; simp
  | succ k ih =>
    rcases Nat.of_le_succ hij with hik | rfl
    · rw [show (k + 1 - i : ℕ) = (k - i) + 1 by omega]; push_cast; linarith [ih hik, h.step_le k]
    · simp

/-- Linear upper bound $\tau_j \le j \tau_{\max}$ under reverse dwell time $\tau_{\max}$. -/
lemma HasReverseDwellTime.apply_le_mul (h : HasReverseDwellTime τ τ_max) (j : ℕ) :
    τ j ≤ (j : ℝ) * τ_max := by
  simpa [h.isEventSchedule.zero_eq] using h.sub_le_mul (Nat.zero_le j)

/-- At any $(t, j) \in \mathrm{eventTimeDomain}(\tau)$, reverse dwell time yields
$t / \tau_{\max} - 1 \le j$. -/
lemma HasReverseDwellTime.sub_one_le_cast_of_mem_eventTimeDomain (h : HasReverseDwellTime τ τ_max)
    {t : ℝ} {j : ℕ} (hp : (t, j) ∈ eventTimeDomain τ) : t / τ_max - 1 ≤ (j : ℝ) := by
  have hdiv : t / τ_max ≤ ((j + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ h.pos).mpr ((mem_eventTimeDomain_iff.mp hp).2.trans (h.apply_le_mul (j + 1)))
  push_cast at hdiv; linarith

/-- Positivity of the net impulsive stabilization rate $-\ln \mu / \tau_{\max} - \alpha > 0$. -/
lemma HasReverseDwellTime.impulsive_rate_pos {α μ : ℝ} (hτ : HasReverseDwellTime τ τ_max)
    (hlog : α * τ_max < -Real.log μ) : 0 < -Real.log μ / τ_max - α :=
  sub_pos.mpr ((lt_div_iff₀ hτ.pos).mpr hlog)

/-- Impulsive stabilization comparison bound $V(\varphi(t, j)) \le \mu^{-1}
\exp(-(-\ln \mu / \tau_{\max} - \alpha) t) V(\varphi(0, 0))$ on `eventTimeDomain τ`. -/
theorem HasReverseDwellTime.lyapunov_le_inv_mul_exp {X : Type*} {α μ : ℝ}
    (hτ : HasReverseDwellTime τ τ_max) {φ : ℝ × ℕ → X} {V : X → ℝ}
    (hV : HasHybridLyapunovBound (eventTimeDomain τ) φ V (-α) μ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hV0 : 0 ≤ V (φ (0, 0))) {t : ℝ} {j : ℕ} (hp : (t, j) ∈ eventTimeDomain τ) :
    V (φ (t, j)) ≤ μ⁻¹ * Real.exp (-(-Real.log μ / τ_max - α) * t) * V (φ (0, 0)) := by
  have hj_ge := hτ.sub_one_le_cast_of_mem_eventTimeDomain hp
  have hpow_le : μ ^ j ≤ μ⁻¹ * Real.exp (-(-Real.log μ / τ_max) * t) := by
    have hmul := mul_le_mul_of_nonpos_left hj_ge (Real.log_nonpos hμ0.le hμ1)
    have hexp_in : Real.log μ * (j : ℝ) ≤ -Real.log μ + -(-Real.log μ / τ_max) * t := by
      rwa [show Real.log μ * (t / τ_max - 1) = -Real.log μ + -(-Real.log μ / τ_max) * t by ring]
        at hmul
    rw [← Real.rpow_natCast μ j, Real.rpow_def_of_pos hμ0,
      show μ⁻¹ = Real.exp (-Real.log μ) by rw [Real.exp_neg, Real.exp_log hμ0], ← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp_in
  have hprod_le :
      μ ^ j * Real.exp (-(-α) * t) ≤ μ⁻¹ * Real.exp (-(-Real.log μ / τ_max - α) * t) := by
    calc
      μ ^ j * Real.exp (-(-α) * t)
        ≤ (μ⁻¹ * Real.exp (-(-Real.log μ / τ_max) * t)) * Real.exp (-(-α) * t) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = μ⁻¹ * (Real.exp (-(-Real.log μ / τ_max) * t) * Real.exp (-(-α) * t)) := by ring
      _ = μ⁻¹ * Real.exp (-(-Real.log μ / τ_max - α) * t) := by rw [← Real.exp_add]; congr 2; ring
  exact (hV.apply_le hp).trans (mul_le_mul_of_nonneg_right hprod_le hV0)

/-- Combined Hespanha–Morse impulsive stabilization theorem under $0 < \mu < 1$ and
$\alpha \tau_{\max} < -\ln \mu$. -/
theorem HasReverseDwellTime.impulsive_exp_stability {X : Type*} {α μ : ℝ}
    (hτ : HasReverseDwellTime τ τ_max) {φ : ℝ × ℕ → X} {V : X → ℝ}
    (hV : HasHybridLyapunovBound (eventTimeDomain τ) φ V (-α) μ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlog : α * τ_max < -Real.log μ) (hV0 : 0 ≤ V (φ (0, 0))) :
    0 < -Real.log μ / τ_max - α ∧
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ eventTimeDomain τ →
        V (φ (t, j)) ≤ μ⁻¹ * Real.exp (-(-Real.log μ / τ_max - α) * t) * V (φ (0, 0)) :=
  ⟨hτ.impulsive_rate_pos hlog, fun _ _ hp ↦ hτ.lyapunov_le_inv_mul_exp hV hμ0 hμ1.le hV0 hp⟩
end ReverseProps

/-- Negative witness for `HasReverseDwellTime`: $\tau_k = k^2$ admits no finite $\tau_{\max}$. -/
lemma not_hasReverseDwellTime_sq (τ_max : ℝ) :
    ¬ HasReverseDwellTime (fun k : ℕ ↦ (k : ℝ) ^ 2) τ_max := by
  intro h; obtain ⟨k, hk⟩ := exists_nat_gt τ_max
  have hstep := h.step_le k; push_cast at hstep; nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Non-vacuity witness: `HasReverseDwellTime` is satisfiable on $\mathbb{N} \to \mathbb{R}$. -/
lemma exists_hasReverseDwellTime : ∃ (τ : ℕ → ℝ) (τ_max : ℝ), HasReverseDwellTime τ τ_max :=
  ⟨fun k : ℕ ↦ (k : ℝ), 1, ⟨by simp, fun _ _ h ↦ Nat.cast_le.mpr h⟩, one_pos,
    fun k ↦ by push_cast; linarith⟩

/-- Non-tautology witness: an event schedule violating `HasReverseDwellTime` for every
$\tau_{\max}$. -/
lemma exists_not_hasReverseDwellTime :
    ∃ τ : ℕ → ℝ, IsEventSchedule τ ∧ ∀ τ_max : ℝ, ¬ HasReverseDwellTime τ τ_max :=
  ⟨fun k : ℕ ↦ (k : ℝ) ^ 2,
    ⟨by simp, fun a b hab ↦ pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) 2⟩,
    not_hasReverseDwellTime_sq⟩
end AverageAndReverseDwellTime

/-! ### Branicky's finite-mode Multiple Lyapunov Functions theorem -/
section MultipleLyapunov

/-- Branicky's finite-mode Multiple Lyapunov Functions bound: over a finite mode type $Q$,
intra-mode nonincrease, switch-in re-entry nonincrease, and single-switch ratio $C \ge 1$ imply
$V_{\sigma(k)}(\varphi(t, k)) \le C^{|Q| - 1} V_{\sigma(0)}(\varphi(0, 0))$ on `eventTimeDomain τ`.
-/
theorem IsEventSchedule.multiple_lyapunov_le {Q X : Type*} [Fintype Q] {τ : ℕ → ℝ}
    (hτ : IsEventSchedule τ) {σ : ℕ → Q} {φ : ℝ × ℕ → X} {V : Q → X → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hV0 : 0 ≤ V (σ 0) (φ (0, 0)))
    (hflow : ∀ (k : ℕ) ⦃t : ℝ⦄,
      t ∈ Set.Icc (τ k) (τ (k + 1)) → V (σ k) (φ (t, k)) ≤ V (σ k) (φ (τ k, k)))
    (hreentry : ∀ ⦃i k : ℕ⦄, i ≤ k → σ i = σ k → V (σ k) (φ (τ k, k)) ≤ V (σ i) (φ (τ i, i)))
    (hswitch : ∀ k : ℕ, V (σ (k + 1)) (φ (τ (k + 1), k + 1)) ≤ C * V (σ k) (φ (τ (k + 1), k)))
    {t : ℝ} {k : ℕ} (hp : (t, k) ∈ eventTimeDomain τ) :
    V (σ k) (φ (t, k)) ≤ C ^ (Fintype.card Q - 1) * V (σ 0) (φ (0, 0)) := by
  classical
  let S : ℕ → Finset Q := fun m ↦ (Finset.Iic m).image σ
  have hS_pos : ∀ m : ℕ, 1 ≤ (S m).card := fun m ↦
    Finset.one_le_card.mpr ⟨σ 0, Finset.mem_image_of_mem σ (Finset.mem_Iic.mpr (Nat.zero_le m))⟩
  have hS_mono : ∀ ⦃i m : ℕ⦄, i ≤ m → (S i).card ≤ (S m).card := fun _ _ him ↦
    Finset.card_le_card (Finset.image_subset_image (Finset.Iic_subset_Iic.mpr him))
  have hS_succ : ∀ m : ℕ, S (m + 1) = insert (σ (m + 1)) (S m) := by
    intro m; ext q; simp only [S, Finset.mem_image, Finset.mem_Iic, Finset.mem_insert]
    exact ⟨by rintro ⟨i, hi, rfl⟩; rcases Nat.of_le_succ hi with him | rfl
              · exact Or.inr ⟨i, him, rfl⟩
              · exact Or.inl rfl,
      by rintro (rfl | ⟨i, hi, rfl⟩); exacts [⟨m + 1, le_rfl, rfl⟩, ⟨i, Nat.le_succ_of_le hi, rfl⟩]⟩
  have hentry : ∀ n m : ℕ, m ≤ n →
      V (σ m) (φ (τ m, m)) ≤ C ^ ((S m).card - 1) * V (σ 0) (φ (0, 0)) := by
    intro n; induction n with
    | zero =>
      intro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
      have hS0 : S 0 = {σ 0} := by ext q; simp [S]
      rw [hτ.zero_eq, hS0, Finset.card_singleton]; simp
    | succ n ih =>
      intro m hm; rcases Nat.of_le_succ hm with hmn | rfl
      · exact ih m hmn
      · by_cases hmem : σ (n + 1) ∈ S n
        · obtain ⟨i, hi_mem, hσi⟩ := Finset.mem_image.mp hmem
          have hi : i ≤ n := Finset.mem_Iic.mp hi_mem
          have hcard_le : (S i).card - 1 ≤ (S (n + 1)).card - 1 :=
            Nat.sub_le_sub_right (hS_mono (Nat.le_succ_of_le hi)) 1
          exact (hreentry (Nat.le_succ_of_le hi) hσi).trans
            ((ih i hi).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hcard_le) hV0))
        · have hcard_succ : (S (n + 1)).card - 1 = ((S n).card - 1) + 1 := by
            have h1 := hS_pos n; rw [hS_succ n, Finset.card_insert_of_notMem hmem]; omega
          have hC0 : 0 ≤ C := zero_le_one.trans hC
          calc
            V (σ (n + 1)) (φ (τ (n + 1), n + 1))
              ≤ C * V (σ n) (φ (τ (n + 1), n)) := hswitch n
            _ ≤ C * V (σ n) (φ (τ n, n)) :=
              mul_le_mul_of_nonneg_left (hflow n ⟨hτ.monotone (Nat.le_succ n), le_rfl⟩) hC0
            _ ≤ C * (C ^ ((S n).card - 1) * V (σ 0) (φ (0, 0))) :=
              mul_le_mul_of_nonneg_left (ih n le_rfl) hC0
            _ = C ^ ((S (n + 1)).card - 1) * V (σ 0) (φ (0, 0)) := by
              rw [hcard_succ, pow_succ']; ring
  have hcard_univ : (S k).card - 1 ≤ Fintype.card Q - 1 :=
    Nat.sub_le_sub_right (Finset.card_le_univ (S k)) 1
  exact (hflow k (mem_eventTimeDomain_iff.mp hp)).trans
    ((hentry k k le_rfl).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hcard_univ) hV0))
section Seminormed
variable {Q X : Type*} [Fintype Q] [SeminormedAddCommGroup X] {τ : ℕ → ℝ} {σ : ℕ → Q}
  {φ : ℝ × ℕ → X} {V : Q → X → ℝ} {c₁ c₂ p : ℝ}

/-- Seminormed state bound $\|\varphi(t, k)\| \le (c_2 / c_1)^{|Q| / p} \|\varphi(0, 0)\|$ along a
continuous-state switched trajectory under Branicky's Multiple Lyapunov Functions hypotheses. -/
theorem IsEventSchedule.norm_le_of_multiple_lyapunov (hτ : IsEventSchedule τ) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hp_pos : 0 < p)
    (hsandwich : ∀ (q : Q) (x : X), c₁ * ‖x‖ ^ p ≤ V q x ∧ V q x ≤ c₂ * ‖x‖ ^ p)
    (hcont_jump : ∀ k : ℕ, φ (τ (k + 1), k + 1) = φ (τ (k + 1), k))
    (hflow : ∀ (k : ℕ) ⦃t : ℝ⦄,
      t ∈ Set.Icc (τ k) (τ (k + 1)) → V (σ k) (φ (t, k)) ≤ V (σ k) (φ (τ k, k)))
    (hreentry : ∀ ⦃i k : ℕ⦄, i ≤ k → σ i = σ k → V (σ k) (φ (τ k, k)) ≤ V (σ i) (φ (τ i, i)))
    {t : ℝ} {k : ℕ} (hp : (t, k) ∈ eventTimeDomain τ) :
    ‖φ (t, k)‖ ≤ (c₂ / c₁) ^ ((Fintype.card Q : ℝ) / p) * ‖φ (0, 0)‖ := by
  have hC : 1 ≤ c₂ / c₁ := (one_le_div hc₁).mpr hc₁₂
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₁₂
  have hV0 : 0 ≤ V (σ 0) (φ (0, 0)) :=
    (mul_nonneg hc₁.le (Real.rpow_nonneg (norm_nonneg _) p)).trans (hsandwich (σ 0) (φ (0, 0))).1
  have hswitch : ∀ m : ℕ,
      V (σ (m + 1)) (φ (τ (m + 1), m + 1)) ≤ (c₂ / c₁) * V (σ m) (φ (τ (m + 1), m)) := by
    intro m; rw [hcont_jump m]
    calc
      V (σ (m + 1)) (φ (τ (m + 1), m))
        ≤ c₂ * ‖φ (τ (m + 1), m)‖ ^ p := (hsandwich (σ (m + 1)) (φ (τ (m + 1), m))).2
      _ = (c₂ / c₁) * (c₁ * ‖φ (τ (m + 1), m)‖ ^ p) := by field_simp [hc₁.ne']
      _ ≤ (c₂ / c₁) * V (σ m) (φ (τ (m + 1), m)) :=
        mul_le_mul_of_nonneg_left (hsandwich (σ m) (φ (τ (m + 1), m))).1 (zero_le_one.trans hC)
  have hpow_card : (c₂ / c₁) ^ (Fintype.card Q - 1) * c₂ = c₁ * (c₂ / c₁) ^ Fintype.card Q := by
    have hsub : (Fintype.card Q - 1) + 1 = Fintype.card Q :=
      Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨σ 0⟩)
    nth_rw 2 [← hsub]; rw [pow_succ]; field_simp [hc₁.ne']
  have hV_le : c₁ * ‖φ (t, k)‖ ^ p ≤
      (c₁ * (c₂ / c₁) ^ Fintype.card Q) * Real.exp (-0 * 0) * ‖φ (0, 0)‖ ^ p := by
    calc
      c₁ * ‖φ (t, k)‖ ^ p ≤ V (σ k) (φ (t, k)) := (hsandwich (σ k) (φ (t, k))).1
      _ ≤ (c₂ / c₁) ^ (Fintype.card Q - 1) * V (σ 0) (φ (0, 0)) :=
        Dynamics.IsEventSchedule.multiple_lyapunov_le hτ hC hV0 hflow hreentry hswitch hp
      _ ≤ (c₂ / c₁) ^ (Fintype.card Q - 1) * (c₂ * ‖φ (0, 0)‖ ^ p) :=
        mul_le_mul_of_nonneg_left (hsandwich (σ 0) (φ (0, 0))).2
          (pow_nonneg (zero_le_one.trans hC) _)
      _ = (c₁ * (c₂ / c₁) ^ Fintype.card Q) * Real.exp (-0 * 0) * ‖φ (0, 0)‖ ^ p := by
        rw [← mul_assoc, hpow_card]; simp
  have hB : 0 ≤ c₁ * (c₂ / c₁) ^ Fintype.card Q :=
    mul_nonneg hc₁.le (pow_nonneg (zero_le_one.trans hC) _)
  have hstep := le_rpow_div_mul_exp_of_rpow_le (norm_nonneg _) (norm_nonneg _) hc₁ hB hp_pos hV_le
  have hsimp : (c₁ * (c₂ / c₁) ^ Fintype.card Q / c₁) ^ (1 / p) * Real.exp (-(0 / p) * 0) =
      (c₂ / c₁) ^ ((Fintype.card Q : ℝ) / p) := by
    rw [mul_div_cancel_left₀ _ hc₁.ne', ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg hc₂_pos.le hc₁.le), ← div_eq_mul_one_div]; simp
  rwa [hsimp] at hstep

/-- Explicit $\varepsilon$-$\delta$ Lyapunov stability under Branicky's Multiple Lyapunov Functions
theorem with $\delta = (c_1 / c_2)^{|Q| / p} \varepsilon > 0$. -/
theorem IsEventSchedule.norm_lt_of_multiple_lyapunov (hτ : IsEventSchedule τ) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hp_pos : 0 < p)
    (hsandwich : ∀ (q : Q) (x : X), c₁ * ‖x‖ ^ p ≤ V q x ∧ V q x ≤ c₂ * ‖x‖ ^ p)
    (hcont_jump : ∀ k : ℕ, φ (τ (k + 1), k + 1) = φ (τ (k + 1), k))
    (hflow : ∀ (k : ℕ) ⦃t : ℝ⦄,
      t ∈ Set.Icc (τ k) (τ (k + 1)) → V (σ k) (φ (t, k)) ≤ V (σ k) (φ (τ k, k)))
    (hreentry : ∀ ⦃i k : ℕ⦄, i ≤ k → σ i = σ k → V (σ k) (φ (τ k, k)) ≤ V (σ i) (φ (τ i, i)))
    {ε : ℝ} (hε : 0 < ε) :
    0 < (c₁ / c₂) ^ ((Fintype.card Q : ℝ) / p) * ε ∧
      (‖φ (0, 0)‖ < (c₁ / c₂) ^ ((Fintype.card Q : ℝ) / p) * ε →
        ∀ ⦃t : ℝ⦄ ⦃k : ℕ⦄, (t, k) ∈ eventTimeDomain τ → ‖φ (t, k)‖ < ε) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set q : ℝ := (Fintype.card Q : ℝ) / p
  refine ⟨mul_pos (Real.rpow_pos_of_pos (div_pos hc₁ hc₂) q) hε, fun hinit t k hp ↦ ?_⟩
  have hle := Dynamics.IsEventSchedule.norm_le_of_multiple_lyapunov hτ hc₁ hc₁₂ hp_pos hsandwich
    hcont_jump hflow hreentry hp
  have hlt := mul_lt_mul_of_pos_left hinit (Real.rpow_pos_of_pos (div_pos hc₂ hc₁) q)
  have hprod : (c₂ / c₁) ^ q * ((c₁ / c₂) ^ q * ε) = ε := by
    rw [← mul_assoc, ← Real.mul_rpow (div_nonneg hc₂.le hc₁.le) (div_nonneg hc₁.le hc₂.le),
      show c₂ / c₁ * (c₁ / c₂) = 1 by field_simp [hc₁.ne', hc₂.ne'], Real.one_rpow, one_mul]
  exact hle.trans_lt (hprod ▸ hlt)
end Seminormed
end MultipleLyapunov

/-! ### Exponential divergence of a rapidly switched pair of Hurwitz planar flows -/
section SwitchedHurwitzInstability

/-- Underlying planar map $\Phi_a(t)(x, y) = e^{-t}(x \cos(\pi t) + a y \sin(\pi t),
-a^{-1} x \sin(\pi t) + y \cos(\pi t))$ of the parameter-$a$ Hurwitz spiral flow. -/
noncomputable def switchedSpiralMap (a t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (-t) * (z.1 * Real.cos (Real.pi * t) + a * z.2 * Real.sin (Real.pi * t)),
    Real.exp (-t) * (-a⁻¹ * z.1 * Real.sin (Real.pi * t) + z.2 * Real.cos (Real.pi * t)))

lemma switchedSpiralMap_def (a t : ℝ) (z : ℝ × ℝ) :
    switchedSpiralMap a t z =
      (Real.exp (-t) * (z.1 * Real.cos (Real.pi * t) + a * z.2 * Real.sin (Real.pi * t)),
        Real.exp (-t) * (-a⁻¹ * z.1 * Real.sin (Real.pi * t) + z.2 * Real.cos (Real.pi * t))) :=
  rfl

@[simp, grind =] lemma switchedSpiralMap_fst (a t : ℝ) (z : ℝ × ℝ) :
    (switchedSpiralMap a t z).1 =
      Real.exp (-t) * (z.1 * Real.cos (Real.pi * t) + a * z.2 * Real.sin (Real.pi * t)) := rfl

@[simp, grind =] lemma switchedSpiralMap_snd (a t : ℝ) (z : ℝ × ℝ) :
    (switchedSpiralMap a t z).2 =
      Real.exp (-t) * (-a⁻¹ * z.1 * Real.sin (Real.pi * t) + z.2 * Real.cos (Real.pi * t)) := rfl

@[simp] lemma switchedSpiralMap_zero (a : ℝ) (z : ℝ × ℝ) : switchedSpiralMap a 0 z = z := by
  ext <;> simp

/-- Group action law $\Phi_a(t + s)(z) = \Phi_a(t)(\Phi_a(s)(z))$ for $a \ne 0$. -/
lemma switchedSpiralMap_add {a : ℝ} (ha : a ≠ 0) (t s : ℝ) (z : ℝ × ℝ) :
    switchedSpiralMap a (t + s) z = switchedSpiralMap a t (switchedSpiralMap a s z) := by
  ext <;> simp only [switchedSpiralMap_fst, switchedSpiralMap_snd] <;>
    rw [show -(t + s) = -t + -s by ring, Real.exp_add, mul_add Real.pi t s, Real.cos_add,
      Real.sin_add] <;> (field_simp [ha]; ring)

/-- Quarter-period evaluation $\Phi_a(1 / 2)(x, y) = (e^{-1/2} a y, -e^{-1/2} a^{-1} x)$. -/
lemma switchedSpiralMap_one_half (a : ℝ) (z : ℝ × ℝ) :
    switchedSpiralMap a (1 / 2) z =
      (Real.exp (-(1 / 2)) * (a * z.2), Real.exp (-(1 / 2)) * (-a⁻¹ * z.1)) := by
  ext <;> simp only [switchedSpiralMap_fst, switchedSpiralMap_snd,
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring

/-- The continuous Hurwitz planar spiral flow $\Phi_a : \mathrm{Flow}\;\mathbb{R}\;(\mathbb{R}
\times \mathbb{R})$ for parameter $a > 0$. -/
noncomputable def switchedSpiralFlow (a : ℝ) (ha : 0 < a) : Flow ℝ (ℝ × ℝ) where
  toFun := switchedSpiralMap a
  cont' := by
    change Continuous fun p : ℝ × (ℝ × ℝ) ↦ switchedSpiralMap a p.1 p.2
    simp only [switchedSpiralMap_def]; fun_prop
  map_add' t₁ t₂ z := switchedSpiralMap_add ha.ne' t₁ t₂ z
  map_zero' z := switchedSpiralMap_zero a z

lemma switchedSpiralFlow_toFun (a : ℝ) (ha : 0 < a) :
    (switchedSpiralFlow a ha).toFun = switchedSpiralMap a := rfl

@[simp, grind =] lemma switchedSpiralFlow_apply (a : ℝ) (ha : 0 < a) (t : ℝ) (z : ℝ × ℝ) :
    switchedSpiralFlow a ha t z = switchedSpiralMap a t z := rfl

/-- Anisotropic quadratic Lyapunov function $V_a(x, y) = x^2 + a^2 y^2$ on $\mathbb{R} \times
\mathbb{R}$. -/
def switchedSpiralLyapunov (a : ℝ) (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + a ^ 2 * z.2 ^ 2

@[simp, grind =] lemma switchedSpiralLyapunov_apply (a : ℝ) (z : ℝ × ℝ) :
    switchedSpiralLyapunov a z = z.1 ^ 2 + a ^ 2 * z.2 ^ 2 := rfl

lemma switchedSpiralLyapunov_nonneg (a : ℝ) (z : ℝ × ℝ) : 0 ≤ switchedSpiralLyapunov a z := by
  rw [switchedSpiralLyapunov_apply]; positivity

/-- Exact quadratic Lyapunov decay $V_a(\Phi_a(t) z) = e^{-2 t} V_a(z)$ for $a > 0$. -/
theorem switchedSpiralLyapunov_flow {a : ℝ} (ha : 0 < a) (t : ℝ) (z : ℝ × ℝ) :
    switchedSpiralLyapunov a (switchedSpiralFlow a ha t z) =
      Real.exp (-2 * t) * switchedSpiralLyapunov a z := by
  simp only [switchedSpiralFlow_apply, switchedSpiralLyapunov_apply, switchedSpiralMap_fst,
    switchedSpiralMap_snd]
  rw [show Real.exp (-2 * t) = Real.exp (-t) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]
  have halg :
      (Real.exp (-t) * (z.1 * Real.cos (Real.pi * t) + a * z.2 * Real.sin (Real.pi * t))) ^ 2 +
        a ^ 2 * (Real.exp (-t) * (-a⁻¹ * z.1 * Real.sin (Real.pi * t) +
          z.2 * Real.cos (Real.pi * t))) ^ 2 =
      Real.exp (-t) ^ 2 * (z.1 ^ 2 + a ^ 2 * z.2 ^ 2) *
        (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) := by field_simp [ha.ne']; ring
  rw [halg, Real.cos_sq_add_sin_sq, mul_one]

/-- Symmetric cross-mode ratio bound $\mu = 16$ between $\frac{1}{4} V_4$ and $4 V_{1/4}$. -/
lemma switchedSpiralLyapunov_cross_ratio_le (z : ℝ × ℝ) :
    (1 / 4 : ℝ) * switchedSpiralLyapunov 4 z ≤ 16 * (4 * switchedSpiralLyapunov (1 / 4) z) ∧
      4 * switchedSpiralLyapunov (1 / 4) z ≤ 16 * ((1 / 4 : ℝ) * switchedSpiralLyapunov 4 z) := by
  simp only [switchedSpiralLyapunov_apply]; constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

/-- The quarter-period uniform switching schedule $\tau_k = k / 2$ ($k \in \mathbb{N}$). -/
noncomputable def quarterPeriodSchedule (k : ℕ) : ℝ := (k : ℝ) / 2

@[simp, grind =] lemma quarterPeriodSchedule_apply (k : ℕ) :
    quarterPeriodSchedule k = (k : ℝ) / 2 := rfl

/-- `quarterPeriodSchedule` is an event schedule. -/
lemma isEventSchedule_quarterPeriodSchedule : IsEventSchedule quarterPeriodSchedule :=
  ⟨by simp, fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)⟩

/-- `quarterPeriodSchedule` has uniform dwell time $1 / 2$. -/
lemma hasDwellTime_quarterPeriodSchedule : HasDwellTime quarterPeriodSchedule (1 / 2) :=
  ⟨isEventSchedule_quarterPeriodSchedule, by norm_num, fun k ↦ by simp; linarith⟩

/-- `quarterPeriodSchedule` has reverse dwell time $1 / 2$. -/
lemma hasReverseDwellTime_quarterPeriodSchedule :
    HasReverseDwellTime quarterPeriodSchedule (1 / 2) :=
  ⟨isEventSchedule_quarterPeriodSchedule, by norm_num, fun k ↦ by simp; linarith⟩

private lemma one_half_lt_log_four : (1 / 2 : ℝ) < Real.log 4 := by
  linarith [(Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mpr
    (Real.exp_one_lt_d9.trans (by norm_num))]

/-- Every inter-switch step of `quarterPeriodSchedule` violates the critical threshold $\ln 4$. -/
lemma quarterPeriodSchedule_step_lt_log_four (k : ℕ) :
    quarterPeriodSchedule (k + 1) - quarterPeriodSchedule k < Real.log 4 := by
  have hstep : quarterPeriodSchedule (k + 1) - quarterPeriodSchedule k = 1 / 2 := by
    simp only [quarterPeriodSchedule_apply]; push_cast; ring
  exact hstep ▸ one_half_lt_log_four

/-- `quarterPeriodSchedule` violates `HasAverageDwellTime` whenever $\ln 16 < 2 \tau_a$. -/
lemma not_hasAverageDwellTime_quarterPeriodSchedule_of_log_lt {τ_a N₀ : ℝ}
    (hlog : Real.log 16 < 2 * τ_a) :
    ¬ HasAverageDwellTime quarterPeriodSchedule τ_a N₀ := by
  intro h
  have hlog16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h1 : (1 : ℝ) < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  have hpos : 0 < 1 - 1 / (2 * τ_a) := by
    have hdiv : 1 / (2 * τ_a) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (N₀ / (1 - 1 / (2 * τ_a)))
  have hsub := h.sub_le (Nat.zero_le j)
  simp only [Nat.sub_zero, quarterPeriodSchedule_apply, Nat.cast_zero, zero_div, sub_zero] at hsub
  have hlin : (j : ℝ) * (1 - 1 / (2 * τ_a)) ≤ N₀ := by
    have heq : (j : ℝ) / 2 / τ_a = (j : ℝ) * (1 / (2 * τ_a)) := by ring
    linarith
  linarith [(div_lt_iff₀ hpos).mp hj]

/-- Epoch-entry state sequence $x_k = \varphi(\tau_k, k) \in \mathbb{R} \times \mathbb{R}$ of the
quarter-period alternating Hurwitz trajectory starting at $(0, 1)$. -/
noncomputable def divergentSwitchedEntry : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    switchedSpiralMap (if k % 2 = 0 then 4 else 1 / 4) (1 / 2) (divergentSwitchedEntry k)

lemma divergentSwitchedEntry_def (k : ℕ) :
    divergentSwitchedEntry k =
      match k with
      | 0 => (0, 1)
      | m + 1 =>
        switchedSpiralMap (if m % 2 = 0 then 4 else 1 / 4) (1 / 2) (divergentSwitchedEntry m) := by
  cases k <;> rfl

@[simp, grind =] lemma divergentSwitchedEntry_zero : divergentSwitchedEntry 0 = (0, 1) := rfl

@[simp, grind =] lemma divergentSwitchedEntry_succ (k : ℕ) :
    divergentSwitchedEntry (k + 1) =
      switchedSpiralMap (if k % 2 = 0 then 4 else 1 / 4) (1 / 2) (divergentSwitchedEntry k) := rfl

/-- Closed form $x_{2m} = (0, (-16 / e)^m)$ at the start of every even epoch $2m$. -/
lemma divergentSwitchedEntry_two_mul (m : ℕ) :
    divergentSwitchedEntry (2 * m) = (0, (-16 / Real.exp 1) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hite0 : (if (2 * m) % 2 = 0 then (4 : ℝ) else 1 / 4) = 4 := by simp [Nat.mul_mod_right]
    have hite1 : (if (2 * m + 1) % 2 = 0 then (4 : ℝ) else 1 / 4) = 1 / 4 := by simp
    have hstep1 : divergentSwitchedEntry (2 * m + 1) =
        (Real.exp (-(1 / 2)) * (4 * (-16 / Real.exp 1) ^ m), 0) := by
      rw [divergentSwitchedEntry_succ, hite0, ih, switchedSpiralMap_one_half]; ext <;> simp
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, divergentSwitchedEntry_succ, hite1, hstep1,
      switchedSpiralMap_one_half]
    ext
    · simp
    · dsimp only
      have hexp : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) = (Real.exp 1)⁻¹ := by
        rw [← Real.exp_add, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.exp_neg]
      calc
        Real.exp (-(1 / 2)) *
            (-(1 / 4 : ℝ)⁻¹ * (Real.exp (-(1 / 2)) * (4 * (-16 / Real.exp 1) ^ m)))
          = -16 * (Real.exp (-(1 / 2)) * Real.exp (-(1 / 2))) * (-16 / Real.exp 1) ^ m := by ring
        _ = (-16 / Real.exp 1) ^ (m + 1) := by rw [hexp, pow_succ']; ring

/-- Continuous-state switched planar trajectory $\varphi : \mathbb{R} \times \mathbb{N} \to
\mathbb{R} \times \mathbb{R}$ initialized at $(0, 1)$ and alternating along `quarterPeriodSchedule`
between $\Phi_4$ on even epochs and $\Phi_{1/4}$ on odd epochs. -/
noncomputable def divergentSwitchedArc (p : ℝ × ℕ) : ℝ × ℝ :=
  switchedSpiralMap (if p.2 % 2 = 0 then 4 else 1 / 4)
    (p.1 - quarterPeriodSchedule p.2) (divergentSwitchedEntry p.2)

lemma divergentSwitchedArc_def (p : ℝ × ℕ) :
    divergentSwitchedArc p =
      switchedSpiralMap (if p.2 % 2 = 0 then 4 else 1 / 4)
        (p.1 - quarterPeriodSchedule p.2) (divergentSwitchedEntry p.2) := rfl

@[simp, grind =] lemma divergentSwitchedArc_apply (t : ℝ) (k : ℕ) :
    divergentSwitchedArc (t, k) =
      switchedSpiralMap (if k % 2 = 0 then 4 else 1 / 4)
        (t - quarterPeriodSchedule k) (divergentSwitchedEntry k) := rfl

/-- Initial condition $\varphi(0, 0) = (0, 1)$ of `divergentSwitchedArc`. -/
lemma divergentSwitchedArc_zero : divergentSwitchedArc (0, 0) = (0, 1) := by simp

/-- Slice continuity of `divergentSwitchedArc` on every slice of
`eventTimeDomain quarterPeriodSchedule`. -/
lemma continuousOn_divergentSwitchedArc_slice (k : ℕ) :
    ContinuousOn (fun t ↦ divergentSwitchedArc (t, k))
      (hybridTimeSlice (eventTimeDomain quarterPeriodSchedule) k) := by
  refine Continuous.continuousOn ?_
  simp only [divergentSwitchedArc_apply, switchedSpiralMap_def]; fun_prop

/-- State continuity across every discrete switch of `divergentSwitchedArc`. -/
lemma divergentSwitchedArc_switch_eq (k : ℕ) :
    divergentSwitchedArc (quarterPeriodSchedule (k + 1), k + 1) =
      divergentSwitchedArc (quarterPeriodSchedule (k + 1), k) := by
  have hstep : quarterPeriodSchedule (k + 1) - quarterPeriodSchedule k = 1 / 2 := by
    simp only [quarterPeriodSchedule_apply]; push_cast; ring
  rw [divergentSwitchedArc_apply, sub_self, switchedSpiralMap_zero, divergentSwitchedEntry_succ,
    divergentSwitchedArc_apply, hstep]

/-- Evolution of `divergentSwitchedArc` along $\Phi_4$ on every even epoch $2j$. -/
lemma divergentSwitchedArc_even_epoch (j : ℕ) (t : ℝ) :
    divergentSwitchedArc (t, 2 * j) =
      switchedSpiralFlow 4 (by norm_num) (t - j) (divergentSwitchedArc (j, 2 * j)) := by
  have htau : quarterPeriodSchedule (2 * j) = (j : ℝ) := by
    simp only [quarterPeriodSchedule_apply]; push_cast; ring
  have hite : (if (2 * j) % 2 = 0 then (4 : ℝ) else 1 / 4) = 4 := by simp [Nat.mul_mod_right]
  rw [divergentSwitchedArc_apply, divergentSwitchedArc_apply, htau, sub_self,
    switchedSpiralMap_zero, hite, switchedSpiralFlow_apply]

/-- Evolution of `divergentSwitchedArc` along $\Phi_{1/4}$ on every odd epoch $2j + 1$. -/
lemma divergentSwitchedArc_odd_epoch (j : ℕ) (t : ℝ) :
    divergentSwitchedArc (t, 2 * j + 1) =
      switchedSpiralFlow (1 / 4) (by norm_num) (t - (j + 1 / 2))
        (divergentSwitchedArc (j + 1 / 2, 2 * j + 1)) := by
  have htau : quarterPeriodSchedule (2 * j + 1) = (j : ℝ) + 1 / 2 := by
    simp only [quarterPeriodSchedule_apply]; push_cast; ring
  have hite : (if (2 * j + 1) % 2 = 0 then (4 : ℝ) else 1 / 4) = 1 / 4 := by simp
  rw [divergentSwitchedArc_apply, divergentSwitchedArc_apply, htau, sub_self,
    switchedSpiralMap_zero, hite, switchedSpiralFlow_apply]

/-- Exact closed form $\varphi(m, 2m) = (0, (-16 / e)^m)$ at integer times $m \in \mathbb{N}$. -/
theorem divergentSwitchedArc_even (m : ℕ) :
    divergentSwitchedArc (m, 2 * m) = (0, (-16 / Real.exp 1) ^ m) := by
  have htau : (m : ℝ) - quarterPeriodSchedule (2 * m) = 0 := by
    simp only [quarterPeriodSchedule_apply]; push_cast; ring
  rw [divergentSwitchedArc_apply, htau, switchedSpiralMap_zero, divergentSwitchedEntry_two_mul]

/-- Exact vertical amplitude $|\varphi_2(m, 2m)| = (16 / e)^m$ at $(m, 2m)$. -/
lemma abs_divergentSwitchedArc_even_snd (m : ℕ) :
    |(divergentSwitchedArc (m, 2 * m)).2| = (16 / Real.exp 1) ^ m := by
  rw [divergentSwitchedArc_even, abs_pow, abs_div, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos (Real.exp_pos 1)]

/-- Exponential divergence $|\varphi_2(m, 2m)| \to +\infty$ as $m \to \infty$ of the rapidly
switched pair of individually exponentially stable Hurwitz planar flows. -/
theorem tendsto_abs_divergentSwitchedArc_snd :
    Filter.Tendsto (fun m : ℕ ↦ |(divergentSwitchedArc (m, 2 * m)).2|)
      Filter.atTop Filter.atTop := by
  simp_rw [abs_divergentSwitchedArc_even_snd]
  have hgt : 1 < 16 / Real.exp 1 := by
    rw [one_lt_div (Real.exp_pos 1)]; exact Real.exp_one_lt_d9.trans (by norm_num)
  exact tendsto_pow_atTop_atTop_of_one_lt hgt
end SwitchedHurwitzInstability
end Dynamics
