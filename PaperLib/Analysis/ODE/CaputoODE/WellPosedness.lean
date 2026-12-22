module

public import PaperLib.Analysis.ODE.CaputoODE.Basic
public import PaperLib.Analysis.ODE.CaputoODE.Comparison

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Well-Posedness of Caputo Fractional Initial Value Problems

Well-posedness, continuation, approximation, and time-change theory for the Caputo IVP
$({}^C D_{t_0^+}^m x)(t) = F(t, x(t))$, $x(t_0) = x_0$ of order $m \in (0, 1]$ on real Banach and
finite-dimensional spaces:
1. Fractional Gronwall inequality & local Lipschitz uniqueness (`PaperLib.ODE.caputo_gronwall_le`,
   `PaperLib.ODE.eqOn_of_isCaputoIVPSolOn_of_locallyLipschitzOn`,
   `PaperLib.ODE.eqOn_of_isCaputoIVPSolIci_of_locallyLipschitzOn`).
2. Local Picard–Banach contraction (`PaperLib.ODE.existsUnique_isCaputoIVPSolOn_of_lipschitzOn`).
3. Bielecki global well-posedness & compact-trapping continuation
   (`PaperLib.ODE.existsUnique_isCaputoIVPSolOn_of_lipschitz`,
   `PaperLib.ODE.existsUnique_isCaputoIVPSolIci_of_lipschitz`,
   `PaperLib.ODE.existsUnique_isCaputoIVPSolIci_of_compact_trapping`).
4. Peano local existence on finite-dimensional spaces
   (`PaperLib.ODE.exists_isCaputoIVPSolOn_of_continuousOn`).
5. Time-change valid cases ($m = 1$ and constant forcing) and nonlinear counterexample
   (`PaperLib.ODE.isCaputoIVPSolIci_timeChange_of_eq_one`,
   `PaperLib.ODE.isCaputoIVPSolIci_timeChange_of_const`,
   `PaperLib.ODE.not_isCaputoIVPSolOn_timeChange_exp_half`).

## References

* Shuvojit Mondal, Nandadulal Bairagi, *On the stability of fractional order Leslie-Gower type
  model with non-monotone functional response of intermediate predator*, arXiv:2401.06734 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ODE

open PaperLib.MeasureTheory

/-! ### Private Interval-Extension, Closed-Ball BCF, and Fractional Kernel Helpers -/

section Helpers
private noncomputable def extendBCF {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    (φ : BoundedContinuousFunction (Icc a b) E) (t : ℝ) : E :=
  φ (projIcc a b hab t)

private lemma continuous_extendBCF {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    (φ : BoundedContinuousFunction (Icc a b) E) : Continuous (extendBCF hab φ) :=
  φ.continuous.comp continuous_projIcc

private lemma extendBCF_eq_of_mem {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    (φ : BoundedContinuousFunction (Icc a b) E) {t : ℝ} (ht : t ∈ Icc a b) :
    extendBCF hab φ t = φ ⟨t, ht⟩ :=
  congrArg φ (projIcc_of_mem hab ht)

private lemma isClosed_closedBall_bcf {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (z : E) (r : ℝ) :
    IsClosed {φ : BoundedContinuousFunction (Icc a b) E | ∀ t, φ t ∈ Metric.closedBall z r} := by
  rw [show {φ : BoundedContinuousFunction (Icc a b) E | ∀ t, φ t ∈ Metric.closedBall z r} =
      ⋂ t : Icc a b, (fun φ : BoundedContinuousFunction (Icc a b) E ↦ φ t) ⁻¹'
        Metric.closedBall z r by ext φ; simp]
  exact isClosed_iInter fun t ↦ Metric.isClosed_closedBall.preimage (Metric.continuous_iff.mpr
    fun φ ε hε ↦ ⟨ε, hε, fun ψ hψ ↦ (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hψ⟩)

private lemma completeSpace_closedBall_bcf {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {a b : ℝ} (z : E) (r : ℝ) :
    CompleteSpace {φ : BoundedContinuousFunction (Icc a b) E | ∀ t, φ t ∈ Metric.closedBall z r} :=
  (isClosed_closedBall_bcf z r).completeSpace_coe

private lemma norm_riemannLiouvilleIntegral_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m a t₁ t₂ M : ℝ} {g : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hat₁ : a ≤ t₁) (ht₁t₂ : t₁ ≤ t₂) (hM_nn : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc a t₂)) (hM : ∀ s ∈ Icc a t₂, ‖g s‖ ≤ M) :
    ‖riemannLiouvilleIntegral m a g t₂ - riemannLiouvilleIntegral m a g t₁‖ ≤
      2 * M * (t₂ - t₁) ^ m / Real.Gamma (m + 1) := by
  have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  rcases ht₁t₂.eq_or_lt with rfl | ht₁_lt_t₂
  · simp [Real.zero_rpow hm0.ne']
  · rcases hat₁.eq_or_lt with rfl | ha_lt_t₁
    · rw [riemannLiouvilleIntegral_same, sub_zero]
      have h1 := norm_riemannLiouvilleIntegral_le hm0 ht₁_lt_t₂.le
        (fun s hs ↦ hM s (Ioo_subset_Icc_self hs))
      have h2 : 0 ≤ M * (t₂ - a) ^ m / Real.Gamma (m + 1) := by positivity
      linarith [show 2 * M * (t₂ - a) ^ m / Real.Gamma (m + 1) =
        2 * (M * (t₂ - a) ^ m / Real.Gamma (m + 1)) by ring]
    · have hint_all : IntegrableOn (fun s ↦ ((t₂ - s) ^ (m - 1) / Real.Gamma m) • g s) (Ioo a t₂) :=
        riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0 hg_cont)
      have hsplit : riemannLiouvilleIntegral m a g t₂ =
          (∫ s in Ioo a t₁, ((t₂ - s) ^ (m - 1) / Real.Gamma m) • g s) +
            riemannLiouvilleIntegral m t₁ g t₂ := by
        rw [riemannLiouvilleIntegral_def, (Ioo_union_Ico_eq_Ioo ha_lt_t₁ ht₁_lt_t₂.le).symm,
          setIntegral_union
            (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo a t₁) (h2 : _ ∈ Ico t₁ t₂) ↦
              not_lt_of_ge h2.1 h1.2) measurableSet_Ico
            (hint_all.mono_set (Ioo_subset_Ioo_right ht₁_lt_t₂.le))
            (hint_all.mono_set (Ico_subset_Ioo_left ha_lt_t₁)),
          integral_Ico_eq_integral_Ioo, ← riemannLiouvilleIntegral_def]
      have hi₁ : IntegrableOn (fun s : ℝ ↦ (t₁ - s) ^ (m - 1)) (Ioo a t₁) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ha_lt_t₁.le).mp (by
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (by linarith) :
            IntervalIntegrable (fun u : ℝ ↦ u ^ (m - 1)) volume 0 (t₁ - a)).comp_sub_left
            t₁ |>.symm)
      have hi₂ : IntegrableOn (fun s : ℝ ↦ (t₂ - s) ^ (m - 1)) (Ioo a t₁) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (ha_lt_t₁.trans ht₁_lt_t₂).le).mp (by
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (by linarith) :
            IntervalIntegrable (fun u : ℝ ↦ u ^ (m - 1)) volume 0 (t₂ - a)).comp_sub_left t₂
            |>.symm)).mono_set (Ioo_subset_Ioo_right ht₁_lt_t₂.le)
      have hbound1 : ‖(∫ s in Ioo a t₁, ((t₂ - s) ^ (m - 1) / Real.Gamma m) • g s) -
          riemannLiouvilleIntegral m a g t₁‖ ≤ M * (t₂ - t₁) ^ m / Real.Gamma (m + 1) := by
        have hdiff_eq : (∫ s in Ioo a t₁, ((t₂ - s) ^ (m - 1) / Real.Gamma m) • g s) -
            riemannLiouvilleIntegral m a g t₁ =
            ∫ s in Ioo a t₁, (((t₂ - s) ^ (m - 1) - (t₁ - s) ^ (m - 1)) / Real.Gamma m) • g s := by
          rw [riemannLiouvilleIntegral_def,
            ← integral_sub (hint_all.mono_set (Ioo_subset_Ioo_right ht₁_lt_t₂.le))
              (riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0
                (hg_cont.mono (Icc_subset_Icc_right ht₁_lt_t₂.le))))]
          exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [sub_div, sub_smul]
        rw [hdiff_eq]
        have h1 : ‖∫ s in Ioo a t₁,
              (((t₂ - s) ^ (m - 1) - (t₁ - s) ^ (m - 1)) / Real.Gamma m) • g s‖ ≤
            ∫ s in Ioo a t₁, (M / Real.Gamma m) * ((t₁ - s) ^ (m - 1) - (t₂ - s) ^ (m - 1)) := by
          refine norm_integral_le_of_norm_le ((hi₁.sub hi₂).const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hrpow : (t₂ - s) ^ (m - 1) ≤ (t₁ - s) ^ (m - 1) :=
            Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith) (by linarith)
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hG, abs_of_nonpos (by linarith),
            neg_sub]
          calc ((t₁ - s) ^ (m - 1) - (t₂ - s) ^ (m - 1)) / Real.Gamma m * ‖g s‖
              ≤ ((t₁ - s) ^ (m - 1) - (t₂ - s) ^ (m - 1)) / Real.Gamma m * M :=
                mul_le_mul_of_nonneg_left
                  (hM s ⟨hs.1.le, hs.2.le.trans ht₁_lt_t₂.le⟩) (by positivity)
            _ = (M / Real.Gamma m) * ((t₁ - s) ^ (m - 1) - (t₂ - s) ^ (m - 1)) := by ring
        have hint_val₁ : (∫ s in Ioo a t₁, (t₁ - s) ^ (m - 1)) = (t₁ - a) ^ m / m := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_lt_t₁.le,
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (m - 1)) t₁, sub_self,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hm0.ne', sub_zero]
        have hint_val₂ : (∫ s in Ioo a t₁, (t₂ - s) ^ (m - 1)) =
            ((t₂ - a) ^ m - (t₂ - t₁) ^ m) / m := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_lt_t₁.le,
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (m - 1)) t₂,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel]
        have hrpow_mono : (t₁ - a) ^ m ≤ (t₂ - a) ^ m :=
          Real.rpow_le_rpow (sub_nonneg.mpr ha_lt_t₁.le) (by linarith) hm0.le
        calc ‖∫ s in Ioo a t₁,
                (((t₂ - s) ^ (m - 1) - (t₁ - s) ^ (m - 1)) / Real.Gamma m) • g s‖
            ≤ ∫ s in Ioo a t₁, (M / Real.Gamma m) * ((t₁ - s) ^ (m - 1) - (t₂ - s) ^ (m - 1)) := h1
          _ = (M / Real.Gamma m) * (((t₁ - a) ^ m - ((t₂ - a) ^ m - (t₂ - t₁) ^ m)) / m) := by
              rw [integral_const_mul, integral_sub hi₁ hi₂, hint_val₁, hint_val₂]; ring
          _ ≤ (M / Real.Gamma m) * ((t₂ - t₁) ^ m / m) := by gcongr; linarith
          _ = M * (t₂ - t₁) ^ m / Real.Gamma (m + 1) := by
              rw [Real.Gamma_add_one hm0.ne']; field_simp [hm0.ne', hG.ne']
      have hbound2 := norm_riemannLiouvilleIntegral_le hm0 ht₁_lt_t₂.le
        (fun s hs ↦ hM s ⟨ha_lt_t₁.le.trans hs.1.le, hs.2.le⟩)
      rw [hsplit, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by
        linarith [add_le_add hbound1 hbound2, show 2 * M * (t₂ - t₁) ^ m / Real.Gamma (m + 1) =
          M * (t₂ - t₁) ^ m / Real.Gamma (m + 1) + M * (t₂ - t₁) ^ m / Real.Gamma (m + 1) by ring])
end Helpers

/-! ### 1. Fractional Gronwall Inequality and Local Lipschitz Uniqueness -/

section GronwallAndUniqueness
/-- **Caputo–Volterra fractional Gronwall inequality**: if $0 \le w(t) \le A + L (I_{t_0^+}^m w)(t)$
on $[t_0, T]$ with $w$ continuous, $m > 0$, and $A, L \ge 0$, then
$w(t) \le A E_m(L(t - t_0)^m)$ on $[t_0, T]$. -/
theorem caputo_gronwall_le {m t₀ T A L : ℝ} {w : ℝ → ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hL : 0 ≤ L) (hw_cont : ContinuousOn w (Icc t₀ T))
    (hw_nn : ∀ t ∈ Icc t₀ T, 0 ≤ w t)
    (hw_le : ∀ t ∈ Icc t₀ T, w t ≤ A + L * riemannLiouvilleIntegral m t₀ w t) :
    ∀ t ∈ Icc t₀ T, w t ≤ A * Real.mittagLefflerOne m (L * (t - t₀) ^ m) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hlt
  · have h0 := hw_le t₀ ht; rw [riemannLiouvilleIntegral_same, mul_zero, add_zero] at h0
    simpa [sub_self, Real.zero_rpow hm.ne', Real.mittagLefflerOne_zero] using h0
  · let b : ℝ := T - t₀; let u : ℝ → ℝ := fun s ↦ w (t₀ + s)
    let g : ℝ → ℝ := fun _ ↦ L / Real.Gamma m
    have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
    have hu_cont : ContinuousOn u (Icc 0 b) :=
      hw_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        ⟨by linarith [hs.1], by dsimp only [b] at hs; linarith [hs.2]⟩
    have hstep : ∀ r ∈ Ioc 0 b,
        u r ≤ A * r ^ ((1 : ℝ) - 1) + g r * ∫ s in (0 : ℝ)..r, (r - s) ^ (m - 1) * u s := by
      intro r hr
      have hrl : riemannLiouvilleIntegral m t₀ w (t₀ + r) =
          (Real.Gamma m)⁻¹ * ∫ s in (0 : ℝ)..r, (r - s) ^ (m - 1) * u s := by
        rw [show riemannLiouvilleIntegral m t₀ w (t₀ + r) = riemannLiouvilleIntegral m 0 u r by
              rw [add_comm t₀ r]
              simpa [u, zero_add] using riemannLiouvilleIntegral_comp_sub_right m 0 t₀ u r,
          riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hr.1.le,
          integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [smul_eq_mul]; ring
      have hbound := hw_le (t₀ + r) ⟨by linarith [hr.1], by dsimp only [b] at hr; linarith [hr.2]⟩
      rw [hrl] at hbound; dsimp only [u, g]
      rw [sub_self, Real.rpow_zero, mul_one, div_eq_mul_inv, mul_assoc]; exact hbound
    have hgr := fractional_gronwall_rpow_mittagLeffler (β := m) (γ := 1) (b := b)
      (c := A) (w := L / Real.Gamma m) (u := u) (g := g) hm zero_lt_one hA
      (fun s hs ↦ hw_nn (t₀ + s) ⟨by linarith [hs.1], by dsimp only [b] at hs; linarith [hs.2]⟩)
      (hu_cont.intervalIntegrable_of_Icc (by dsimp only [b]; linarith [ht.1, ht.2]))
      (fun _ _ ↦ div_nonneg hL hGm.le) (fun _ _ _ _ _ ↦ le_rfl) hstep
      (t := t - t₀) ⟨sub_pos.mpr hlt, sub_le_sub_right ht.2 t₀⟩ le_rfl
    simpa [u, Real.Gamma_one, Real.rpow_zero, Real.mittagLefflerOne_def,
      div_mul_cancel₀ _ hGm.ne'] using hgr

/-- **Local Lipschitz uniqueness on $[t_0, T]$**: on a real Banach space $E$, for $0 < m \le 1$,
if $F$ is continuous on $[t_0, T] \times U$ and locally Lipschitz in $x$ on closed balls in $U$
uniformly on $[t_0, T]$, then any two solutions in $U$ with the same initial value agree on
$[t_0, T]$. -/
theorem eqOn_of_isCaputoIVPSolOn_of_locallyLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m t₀ T : ℝ} {U : Set E} {F : ℝ → E → E} {x₀ : E} {x y : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hF_cont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Icc t₀ T ×ˢ U))
    (hF_lip : ∀ z ∈ U, ∃ r > 0, ∃ L : ℝ≥0, Metric.closedBall z r ⊆ U ∧
      ∀ t ∈ Icc t₀ T, LipschitzOnWith L (F t) (Metric.closedBall z r))
    (hx_sol : IsCaputoIVPSolOn m F t₀ T x₀ x) (hy_sol : IsCaputoIVPSolOn m F t₀ T x₀ y)
    (hx_maps : MapsTo x (Icc t₀ T) U) (hy_maps : MapsTo y (Icc t₀ T) U) :
    EqOn x y (Icc t₀ T) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht₀_lt
  · exact hx_sol.init.trans hy_sol.init.symm
  · let S : Set ℝ := {s ∈ Icc t₀ T | EqOn x y (Icc t₀ s)}
    have ht₀_mem : t₀ ∈ S := ⟨⟨le_rfl, ht.1.trans ht.2⟩, fun s hs ↦ by
      have hs_eq : s = t₀ := le_antisymm hs.2 hs.1
      subst hs_eq; exact hx_sol.init.trans hy_sol.init.symm⟩
    have hS_bdd : BddAbove S := ⟨T, fun _ hs ↦ hs.1.2⟩
    let t₁ : ℝ := sSup S
    have ht₁_mem : t₁ ∈ Icc t₀ T :=
      ⟨le_csSup hS_bdd ht₀_mem, csSup_le ⟨t₀, ht₀_mem⟩ fun _ hs ↦ hs.1.2⟩
    have heq_t₁ : EqOn x y (Icc t₀ t₁) := by
      rcases ht₁_mem.1.eq_or_lt with ht₁_eq | hlt₁
      · intro s hs
        have hs_eq : s = t₀ := le_antisymm (hs.2.trans ht₁_eq.symm.le) hs.1
        subst hs_eq; exact hx_sol.init.trans hy_sol.init.symm
      · have hcl : Icc t₀ t₁ ⊆ {s ∈ Icc t₀ T | x s - y s = 0} := by
          have hsub : Ico t₀ t₁ ⊆ {s ∈ Icc t₀ T | x s - y s = 0} := fun s hs ↦ by
            obtain ⟨u, huS, hsu⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀_mem⟩ hs.2
            exact ⟨⟨hs.1, hs.2.le.trans ht₁_mem.2⟩, sub_eq_zero.mpr (huS.2 ⟨hs.1, hsu.le⟩)⟩
          simpa [closure_Ico hlt₁.ne] using closure_minimal hsub
            ((hx_sol.continuousOn.sub hy_sol.continuousOn).preimage_isClosed_of_isClosed
              isClosed_Icc isClosed_singleton)
        exact fun s hs ↦ sub_eq_zero.mp (hcl hs).2
    by_cases ht₁T : t₁ = T
    · exact heq_t₁ ⟨ht.1, ht₁T ▸ ht.2⟩
    · exfalso
      have ht₁_lt_T : t₁ < T := lt_of_le_of_ne ht₁_mem.2 ht₁T
      let z : E := x t₁
      obtain ⟨r, hr, L, _, hLip⟩ := hF_lip z (hx_maps ht₁_mem)
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
        Metric.continuousWithinAt_iff.mp (hx_sol.continuousOn t₁ ht₁_mem) r hr
      obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
        Metric.continuousWithinAt_iff.mp (hy_sol.continuousOn t₁ ht₁_mem) r hr
      let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (T - t₁)
      have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (sub_pos.mpr ht₁_lt_T)
      have ht₂_le_T : t₁ + δ ≤ T := by
        dsimp only [δ]; linarith [min_le_right (min (δ₁ / 2) (δ₂ / 2)) (T - t₁)]
      have hx_ball : ∀ s ∈ Icc t₁ (t₁ + δ), x s ∈ Metric.closedBall z r := fun s hs ↦ by
        rw [Metric.mem_closedBall]
        refine (hδ₁_spec ⟨ht₁_mem.1.trans hs.1, hs.2.trans ht₂_le_T⟩ ?_).le
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, ((min_le_left _ _).trans (min_le_left _ _) : δ ≤ δ₁ / 2)]
      have hy_ball : ∀ s ∈ Icc t₁ (t₁ + δ), y s ∈ Metric.closedBall z r := fun s hs ↦ by
        rw [Metric.mem_closedBall, show z = y t₁ from heq_t₁ ⟨ht₁_mem.1, le_rfl⟩]
        refine (hδ₂_spec ⟨ht₁_mem.1.trans hs.1, hs.2.trans ht₂_le_T⟩ ?_).le
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, ((min_le_left _ _).trans (min_le_right _ _) : δ ≤ δ₂ / 2)]
      have hFu_cont : ∀ {u : ℝ → E}, ContinuousOn u (Icc t₀ T) → MapsTo u (Icc t₀ T) U →
          ContinuousOn (fun s ↦ F s (u s)) (Icc t₀ (t₁ + δ)) := fun hu_c hu_m ↦
        hF_cont.comp (continuousOn_id.prodMk (hu_c.mono (Icc_subset_Icc_right ht₂_le_T)))
          fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht₂_le_T⟩, hu_m ⟨hs.1, hs.2.trans ht₂_le_T⟩⟩
      have hFx_cont := hFu_cont hx_sol.continuousOn hx_maps
      have hFy_cont := hFu_cont hy_sol.continuousOn hy_maps
      let w : ℝ → ℝ := fun s ↦ ‖x s - y s‖
      have hw_cont : ContinuousOn w (Icc t₀ (t₁ + δ)) :=
        ((hx_sol.continuousOn.mono (Icc_subset_Icc_right ht₂_le_T)).sub
          (hy_sol.continuousOn.mono (Icc_subset_Icc_right ht₂_le_T))).norm
      have hF_diff : ∀ s ∈ Icc t₀ (t₁ + δ), ‖F s (x s) - F s (y s)‖ ≤ (L : ℝ) * w s := by
        intro s hs
        by_cases hst₁ : s ≤ t₁
        · simp [w, heq_t₁ ⟨hs.1, hst₁⟩]
        · push Not at hst₁
          simpa [dist_eq_norm, w] using (hLip s ⟨hs.1, hs.2.trans ht₂_le_T⟩).dist_le_mul
            (x s) (hx_ball s ⟨hst₁.le, hs.2⟩) (y s) (hy_ball s ⟨hst₁.le, hs.2⟩)
      have hw_le : ∀ s ∈ Icc t₀ (t₁ + δ),
          w s ≤ 0 + (L : ℝ) * riemannLiouvilleIntegral m t₀ w s := by
        intro s hs
        rw [zero_add]
        have hsub_rl : x s - y s =
            riemannLiouvilleIntegral m t₀ (fun τ ↦ F τ (x τ) - F τ (y τ)) s := by
          rw [(hx_sol.mono ht₂_le_T).eq_add_riemannLiouvilleIntegral hm0 hm1 hFx_cont s hs,
            (hy_sol.mono ht₂_le_T).eq_add_riemannLiouvilleIntegral hm0 hm1 hFy_cont s hs,
            add_sub_add_left_eq_sub,
            ← riemannLiouvilleIntegral_sub
              (ContinuousOn.riemannLiouvilleIntegrable hm0
                (hFx_cont.mono (Icc_subset_Icc_right hs.2)))
              (ContinuousOn.riemannLiouvilleIntegrable hm0
                (hFy_cont.mono (Icc_subset_Icc_right hs.2)))]
          rfl
        have hnorm_rl : ‖riemannLiouvilleIntegral m t₀ (fun τ ↦ F τ (x τ) - F τ (y τ)) s‖ ≤
            riemannLiouvilleIntegral m t₀ (fun τ ↦ (L : ℝ) * w τ) s := by
          rcases hs.1.eq_or_lt with rfl | ht₀s
          · simp
          · have hdom : IntegrableOn
                (fun τ : ℝ ↦ ((s - τ) ^ (m - 1) / Real.Gamma m) * ((L : ℝ) * w τ)) (Ioo t₀ s) := by
              simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul] using
                ContinuousOn.riemannLiouvilleIntegrable hm0
                  (continuousOn_const.mul (hw_cont.mono (Icc_subset_Icc_right hs.2)))
            rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
            refine norm_integral_le_of_norm_le hdom ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
            rw [norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _),
              abs_of_pos (Real.Gamma_pos_of_pos hm0)]
            exact mul_le_mul_of_nonneg_left (hF_diff τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩)
              (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
                (Real.Gamma_pos_of_pos hm0).le)
        calc w s = ‖riemannLiouvilleIntegral m t₀ (fun τ ↦ F τ (x τ) - F τ (y τ)) s‖ := by
                change ‖x s - y s‖ = _; rw [hsub_rl]
          _ ≤ riemannLiouvilleIntegral m t₀ (fun τ ↦ (L : ℝ) * w τ) s := hnorm_rl
          _ = (L : ℝ) * riemannLiouvilleIntegral m t₀ w s :=
              riemannLiouvilleIntegral_const_smul m t₀ (L : ℝ) w s
      have hgr := caputo_gronwall_le hm0 le_rfl L.coe_nonneg hw_cont (fun _ _ ↦ norm_nonneg _) hw_le
      have ht₂_mem_S : t₁ + δ ∈ S := by
        refine ⟨⟨by linarith [ht₁_mem.1], ht₂_le_T⟩, fun s hs ↦ ?_⟩
        have h0 : w s ≤ 0 := by simpa using hgr s hs
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
      linarith [le_csSup hS_bdd ht₂_mem_S]

/-- **Global local-Lipschitz uniqueness on $[t_0, \infty)$**: on a real Banach space $E$, for
$0 < m \le 1$, if $F$ is continuous on $[t_0, \infty) \times U$ and locally Lipschitz in $x$ on
closed balls in $U$ uniformly on compact intervals, any two global solutions in $U$ with the same
initial value agree on $[t_0, \infty)$. -/
theorem eqOn_of_isCaputoIVPSolIci_of_locallyLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m t₀ : ℝ} {U : Set E} {F : ℝ → E → E} {x₀ : E} {x y : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hF_cont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Ici t₀ ×ˢ U))
    (hF_lip : ∀ T > t₀, ∀ z ∈ U, ∃ r > 0, ∃ L : ℝ≥0, Metric.closedBall z r ⊆ U ∧
      ∀ t ∈ Icc t₀ T, LipschitzOnWith L (F t) (Metric.closedBall z r))
    (hx_sol : IsCaputoIVPSolIci m F t₀ x₀ x) (hy_sol : IsCaputoIVPSolIci m F t₀ x₀ y)
    (hx_maps : MapsTo x (Ici t₀) U) (hy_maps : MapsTo y (Ici t₀) U) :
    EqOn x y (Ici t₀) := fun t (ht : t₀ ≤ t) ↦
  eqOn_of_isCaputoIVPSolOn_of_locallyLipschitzOn hm0 hm1
    (hF_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) (hF_lip (t + 1) (by linarith))
    (hx_sol.isCaputoIVPSolOn (t + 1)) (hy_sol.isCaputoIVPSolOn (t + 1))
    (hx_maps.mono_left Icc_subset_Ici_self)
    (hy_maps.mono_left Icc_subset_Ici_self) ⟨ht, by linarith⟩
end GronwallAndUniqueness

/-! ### 2. Local Picard–Banach Contraction on Banach Spaces -/

section PicardLocal
/-- **Picard–Lindelöf local existence and uniqueness**: for $0 < m \le 1$, $a, b, N > 0$,
$L \ge 0$, and $0 < \delta \le a$ with $N \delta^m / \Gamma(m + 1) \le b$ and
$L \delta^m / \Gamma(m + 1) \le 1/2$, if $F$ is continuous, bounded by $N$, and $L$-Lipschitz in
$x$ on $[t_0, t_0 + a] \times \overline{B}(x_0, b)$, then `ODE.IsCaputoIVPSolOn m F t₀ (t₀ + δ) x₀`
has a unique solution staying in $\overline{B}(x_0, b)$. -/
theorem existsUnique_isCaputoIVPSolOn_of_lipschitzOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m t₀ a b N δ : ℝ} {L : ℝ≥0} {F : ℝ → E → E} {x₀ : E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hb : 0 < b) (hN : 0 < N) (hδ : 0 < δ)
    (hδ_a : δ ≤ a) (hδ_b : N * δ ^ m / Real.Gamma (m + 1) ≤ b)
    (hδ_L : (L : ℝ) * δ ^ m / Real.Gamma (m + 1) ≤ 1 / 2)
    (hF_cont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Icc t₀ (t₀ + a) ×ˢ Metric.closedBall x₀ b))
    (hF_bound : ∀ t ∈ Icc t₀ (t₀ + a), ∀ x ∈ Metric.closedBall x₀ b, ‖F t x‖ ≤ N)
    (hF_lip : ∀ t ∈ Icc t₀ (t₀ + a), LipschitzOnWith L (F t) (Metric.closedBall x₀ b)) :
    ∃ x : ℝ → E, IsCaputoIVPSolOn m F t₀ (t₀ + δ) x₀ x ∧
      (∀ t ∈ Icc t₀ (t₀ + δ), x t ∈ Metric.closedBall x₀ b) ∧
      ∀ y : ℝ → E, IsCaputoIVPSolOn m F t₀ (t₀ + δ) x₀ y →
        (∀ t ∈ Icc t₀ (t₀ + δ), y t ∈ Metric.closedBall x₀ b) → EqOn x y (Icc t₀ (t₀ + δ)) := by
  have htδ : t₀ ≤ t₀ + δ := by linarith
  let S : Set (BoundedContinuousFunction (Icc t₀ (t₀ + δ)) E) :=
    {φ | ∀ t, φ t ∈ Metric.closedBall x₀ b}
  have : CompleteSpace S := completeSpace_closedBall_bcf x₀ b
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hx_ball_of : ∀ φ : S, ∀ s ∈ Icc t₀ (t₀ +
      δ), extendBCF htδ φ.val s ∈ Metric.closedBall x₀ b :=
    fun φ s hs ↦ by rw [extendBCF_eq_of_mem htδ φ.val hs]; exact φ.property ⟨s, hs⟩
  have hFx_of : ∀ φ : S, ContinuousOn (fun s ↦ F s (extendBCF htδ φ.val s)) (Icc t₀ (t₀ + δ)) :=
    fun φ ↦ hF_cont.comp (continuousOn_id.prodMk (continuous_extendBCF htδ φ.val).continuousOn)
      fun s hs ↦ by
        dsimp only [Function.comp_def, id_eq]
        exact ⟨⟨hs.1, by linarith [hs.2, hδ_a]⟩, hx_ball_of φ s hs⟩
  let picardStep : S → S := fun φ ↦ by
    let ψ : BoundedContinuousFunction (Icc t₀ (t₀ + δ)) E :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun t ↦ x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (extendBCF htδ φ.val s)) t.val,
          continuousOn_iff_continuous_domRestrict.mp
            (continuousOn_const.add
              (continuousOn_riemannLiouvilleIntegral hm0 htδ (hFx_of φ)))⟩
    refine ⟨ψ, fun t ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ψ t - x₀ =
        riemannLiouvilleIntegral m t₀ (fun s ↦ F s (extendBCF htδ φ.val s)) t.val := by
      dsimp only [ψ, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      exact add_sub_cancel_left _ _
    rw [hsub]
    have hrpow : (t.val - t₀) ^ m ≤ δ ^ m :=
      Real.rpow_le_rpow (sub_nonneg.mpr t.property.1) (by linarith [t.property.2]) hm0.le
    exact (norm_riemannLiouvilleIntegral_le hm0 t.property.1
      (fun s hs ↦ hF_bound s ⟨hs.1.le, by linarith [hs.2, t.property.2, hδ_a]⟩
        (extendBCF htδ φ.val s) (hx_ball_of φ s ⟨hs.1.le, hs.2.le.trans t.property.2⟩))).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hN.le) hG1.le).trans hδ_b)
  let K : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hcontr : ContractingWith K picardStep := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, fun φ ψ ↦ ?_⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Subtype.dist_eq,
      BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg K) dist_nonneg)]
    intro t
    have hdiff : dist ((picardStep φ).val t) ((picardStep ψ).val t) =
        ‖riemannLiouvilleIntegral m t₀
          (fun s ↦ F s (extendBCF htδ φ.val s) - F s (extendBCF htδ ψ.val s)) t.val‖ := by
      rw [dist_eq_norm]
      change ‖(x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (extendBCF htδ φ.val s)) t.val) -
        (x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (extendBCF htδ ψ.val s)) t.val)‖ = _
      rw [add_sub_add_left_eq_sub,
        ← riemannLiouvilleIntegral_sub
          (ContinuousOn.riemannLiouvilleIntegrable hm0
            ((hFx_of φ).mono (Icc_subset_Icc_right t.property.2)))
          (ContinuousOn.riemannLiouvilleIntegrable hm0
            ((hFx_of ψ).mono (Icc_subset_Icc_right t.property.2)))]
      rfl
    rw [hdiff]
    have hlip_bound : ∀ s ∈ Ioo t₀ t.val,
        ‖F s (extendBCF htδ φ.val s) - F s (extendBCF htδ ψ.val s)‖ ≤ (L : ℝ) * dist φ ψ := by
      intro s hs
      have hs_mem : s ∈ Icc t₀ (t₀ + δ) := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
      have h2 : dist (extendBCF htδ φ.val s) (extendBCF htδ ψ.val s) ≤ dist φ ψ := by
        rw [extendBCF_eq_of_mem htδ φ.val hs_mem, extendBCF_eq_of_mem htδ ψ.val hs_mem,
            Subtype.dist_eq]
        exact BoundedContinuousFunction.dist_coe_le_dist (⟨s, hs_mem⟩ : Icc t₀ (t₀ + δ))
      rw [← dist_eq_norm]
      exact ((hF_lip s ⟨hs.1.le, by linarith [hs.2, t.property.2, hδ_a]⟩).dist_le_mul
        (extendBCF htδ φ.val s) (hx_ball_of φ s hs_mem)
        (extendBCF htδ ψ.val s) (hx_ball_of ψ s hs_mem)).trans
        (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
    have hrpow : (t.val - t₀) ^ m ≤ δ ^ m :=
      Real.rpow_le_rpow (sub_nonneg.mpr t.property.1) (by linarith [t.property.2]) hm0.le
    calc ‖riemannLiouvilleIntegral m t₀
            (fun s ↦ F s (extendBCF htδ φ.val s) - F s (extendBCF htδ ψ.val s)) t.val‖
        ≤ ((L : ℝ) * dist φ ψ) * (t.val - t₀) ^ m / Real.Gamma (m + 1) :=
          norm_riemannLiouvilleIntegral_le hm0 t.property.1 hlip_bound
      _ = ((L : ℝ) * (t.val - t₀) ^ m / Real.Gamma (m + 1)) * dist φ ψ := by ring
      _ ≤ ((L : ℝ) * δ ^ m / Real.Gamma (m + 1)) * dist φ ψ := by gcongr
      _ ≤ (K : ℝ) * dist φ ψ := by
          have hK : (L : ℝ) * δ ^ m / Real.Gamma (m + 1) ≤ (K : ℝ) := hδ_L; gcongr
  let φ₀ : S := ⟨BoundedContinuousFunction.const _ x₀, fun _ ↦ by
    rw [Metric.mem_closedBall, BoundedContinuousFunction.const_apply, dist_self]; exact hb.le⟩
  have : Nonempty S := ⟨φ₀⟩
  obtain ⟨φ_fix, hfix, -, -⟩ := hcontr.exists_fixedPoint φ₀ (edist_ne_top _ _)
  let x : ℝ → E := extendBCF htδ φ_fix.val
  have hvolt : ∀ t ∈ Icc t₀ (t₀ + δ),
      x t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (x s)) t := fun t ht ↦ by
    dsimp only [x]
    rw [extendBCF_eq_of_mem htδ φ_fix.val ht, ← congrArg (fun u : S ↦ u.val ⟨t, ht⟩) hfix]; rfl
  refine ⟨x, isCaputoIVPSolOn_of_volterra hm0 hm1 htδ (hFx_of φ_fix) hvolt, hx_ball_of φ_fix,
    fun y hy_sol hy_b ↦ ?_⟩
  let φ_y : S := ⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ y t.val, continuousOn_iff_continuous_domRestrict.mp hy_sol.continuousOn⟩,
    fun t ↦ hy_b t.val t.property⟩
  have hFy_cont : ContinuousOn (fun s ↦ F s (y s)) (Icc t₀ (t₀ + δ)) :=
    hF_cont.comp (continuousOn_id.prodMk hy_sol.continuousOn) fun s hs ↦ by
      dsimp only [Function.comp_def, id_eq]; exact ⟨⟨hs.1, by linarith [hs.2, hδ_a]⟩, hy_b s hs⟩
  have hfix_y : picardStep φ_y = φ_y := by
    ext t
    have hcongr : riemannLiouvilleIntegral m t₀ (fun s ↦ F s (extendBCF htδ φ_y.val s)) t.val =
        riemannLiouvilleIntegral m t₀ (fun s ↦ F s (y s)) t.val :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        rw [extendBCF_eq_of_mem htδ φ_y.val ⟨hs.1.le, hs.2.le.trans t.property.2⟩]; rfl
    change x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (extendBCF htδ φ_y.val s)) t.val =
        y t.val
    rw [hcongr]; exact (hy_sol.eq_add_riemannLiouvilleIntegral hm0 hm1 hFy_cont t.val
        t.property).symm
  have hφ_eq : φ_fix = φ_y :=
    (hcontr.fixedPoint_unique hfix).trans (hcontr.fixedPoint_unique hfix_y).symm
  intro t ht; dsimp only [x]
  rw [extendBCF_eq_of_mem htδ φ_fix.val ht, congrArg (fun u : S ↦ u.val ⟨t, ht⟩) hφ_eq]; rfl

end PicardLocal

/-! ### 3. Global Lipschitz Well-Posedness and Compact-Trapping Continuation -/

section GlobalAndContinuation
private lemma exists_isCaputoIVPSolOn_step_extend
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m t₀ T₁ T₂ N r₀ : ℝ} {L₀ : ℝ≥0} {F : ℝ → E → E} {x₀ : E} {x_prev : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T₁ : t₀ ≤ T₁) (hT₁T₂ : T₁ < T₂) (hN : 0 < N) (hr₀ : 0 < r₀)
    (hstep_b : 4 * N * (T₂ - T₁) ^ m / Real.Gamma (m + 1) ≤ r₀)
    (hstep_L : (L₀ : ℝ) * (T₂ - T₁) ^ m / Real.Gamma (m + 1) ≤ 1 / 2)
    (hprev_sol : IsCaputoIVPSolOn m F t₀ T₁ x₀ x_prev)
    (hprev_bound : ∀ s ∈ Icc t₀ T₁, ‖F s (x_prev s)‖ ≤ N)
    (hprev_cont : ContinuousOn (fun s ↦ F s (x_prev s)) (Icc t₀ T₁))
    (hF_cont_ball : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2)
      (Icc t₀ T₂ ×ˢ Metric.closedBall (x_prev T₁) r₀))
    (hF_bound_ball : ∀ t ∈ Icc T₁ T₂, ∀ y ∈ Metric.closedBall (x_prev T₁) r₀, ‖F t y‖ ≤ N)
    (hF_lip_ball : ∀ t ∈ Icc T₁ T₂, LipschitzOnWith L₀ (F t) (Metric.closedBall (x_prev T₁) r₀)) :
    ∃ x : ℝ → E, IsCaputoIVPSolOn m F t₀ T₂ x₀ x ∧ EqOn x x_prev (Icc t₀ T₁) ∧
      ∀ t ∈ Icc T₁ T₂, x t ∈ Metric.closedBall (x_prev T₁) r₀ := by
  let z : E := x_prev T₁
  let x_clamp : ℝ → E := fun s ↦ x_prev (projIcc t₀ T₁ ht₀T₁ s)
  have hx_clamp_cont : Continuous x_clamp :=
    (continuousOn_iff_continuous_domRestrict.mp hprev_sol.continuousOn).comp continuous_projIcc
  have hunion_Icc : ∀ {f : ℝ → E}, ContinuousOn f (Icc t₀ T₁) → ContinuousOn f (Icc T₁ T₂) →
      ContinuousOn f (Icc t₀ T₂) := fun h1 h2 ↦ by
    simpa [Icc_union_Icc_eq_Icc ht₀T₁ hT₁T₂.le] using
      ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
  let g_ext : ℝ → E := fun s ↦ F s (x_clamp s)
  have hg_ext_eq : ∀ s ∈ Icc t₀ T₁, g_ext s = F s (x_prev s) := fun s hs ↦ by
    simp only [g_ext, x_clamp, projIcc_of_mem ht₀T₁ hs]
  have hg_ext_cont : ContinuousOn g_ext (Icc t₀ T₂) :=
    hunion_Icc (hprev_cont.congr hg_ext_eq)
      (hF_cont_ball.comp (continuousOn_id.prodMk hx_clamp_cont.continuousOn) fun s hs ↦ by
        simp only [id_eq, x_clamp, projIcc_of_right_le ht₀T₁ hs.1]
        exact ⟨⟨ht₀T₁.trans hs.1, hs.2⟩, Metric.mem_closedBall_self hr₀.le⟩)
  have hg_ext_bound : ∀ s ∈ Icc t₀ T₂, ‖g_ext s‖ ≤ N := by
    intro s hs
    by_cases hsT₁ : s ≤ T₁
    · rw [hg_ext_eq s ⟨hs.1, hsT₁⟩]; exact hprev_bound s ⟨hs.1, hsT₁⟩
    · push Not at hsT₁; simp only [g_ext, x_clamp, projIcc_of_right_le ht₀T₁ hsT₁.le]
      exact hF_bound_ball s ⟨hsT₁.le, hs.2⟩ z (Metric.mem_closedBall_self hr₀.le)
  let hist : ℝ → E := fun t ↦
    x₀ + riemannLiouvilleIntegral m t₀ g_ext t - riemannLiouvilleIntegral m T₁ g_ext t
  have hhist_cont : ContinuousOn hist (Icc T₁ T₂) :=
    ((continuousOn_const.add
        ((continuousOn_riemannLiouvilleIntegral hm0 (ht₀T₁.trans hT₁T₂.le) hg_ext_cont).mono
          (Icc_subset_Icc_left ht₀T₁))).sub
      (continuousOn_riemannLiouvilleIntegral hm0 hT₁T₂.le
        (hg_ext_cont.mono (Icc_subset_Icc_left ht₀T₁))))
  have hhist_T₁ : hist T₁ = z := by
    dsimp only [hist, z]
    rw [riemannLiouvilleIntegral_same, sub_zero,
      riemannLiouvilleIntegral_congr (fun s hs ↦ hg_ext_eq s (Ioo_subset_Icc_self hs))]
    exact (hprev_sol.eq_add_riemannLiouvilleIntegral hm0 hm1 hprev_cont T₁ ⟨ht₀T₁, le_rfl⟩).symm
  have hhist_bound : ∀ t ∈ Icc T₁ T₂, ‖hist t - z‖ ≤ 3 * N * (t - T₁) ^ m / Real.Gamma (m + 1) := by
    intro t ht
    rw [show hist t - z =
        (riemannLiouvilleIntegral m t₀ g_ext t - riemannLiouvilleIntegral m t₀ g_ext T₁) -
          riemannLiouvilleIntegral m T₁ g_ext t by
      rw [← hhist_T₁]; dsimp only [hist]; rw [riemannLiouvilleIntegral_same]; abel]
    have h1 := norm_riemannLiouvilleIntegral_sub_le hm0 hm1 ht₀T₁ ht.1 hN.le
      (hg_ext_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hg_ext_bound s ⟨hs.1, hs.2.trans ht.2⟩)
    have h2 := norm_riemannLiouvilleIntegral_le hm0 ht.1
      (fun s hs ↦ hg_ext_bound s ⟨ht₀T₁.trans hs.1.le, hs.2.le.trans ht.2⟩)
    calc ‖(riemannLiouvilleIntegral m t₀ g_ext t - riemannLiouvilleIntegral m t₀ g_ext T₁) -
            riemannLiouvilleIntegral m T₁ g_ext t‖
        ≤ ‖riemannLiouvilleIntegral m t₀ g_ext t - riemannLiouvilleIntegral m t₀ g_ext T₁‖ +
            ‖riemannLiouvilleIntegral m T₁ g_ext t‖ := norm_sub_le _ _
      _ ≤ 3 * N * (t - T₁) ^ m / Real.Gamma (m + 1) := by
            linarith [add_le_add h1 h2, show 3 * N * (t - T₁) ^ m / Real.Gamma (m + 1) =
              2 * N * (t - T₁) ^ m / Real.Gamma (m + 1) +
                N * (t - T₁) ^ m / Real.Gamma (m + 1) by ring]
  let S : Set (BoundedContinuousFunction (Icc T₁ T₂) E) := {φ | ∀ t, φ t ∈ Metric.closedBall z r₀}
  have : CompleteSpace S := completeSpace_closedBall_bcf z r₀
  have hy_ball_of : ∀ φ : S, ∀ s ∈ Icc T₁ T₂, extendBCF hT₁T₂.le φ.val s ∈ Metric.closedBall z r₀ :=
    fun φ s hs ↦ by rw [extendBCF_eq_of_mem hT₁T₂.le φ.val hs]; exact φ.property ⟨s, hs⟩
  have hFy_of : ∀ φ : S, ContinuousOn (fun s ↦ F s (extendBCF hT₁T₂.le φ.val s)) (Icc T₁ T₂) :=
    fun φ ↦ (hF_cont_ball.mono (prod_mono (Icc_subset_Icc_left ht₀T₁) Subset.rfl)).comp
      (continuousOn_id.prodMk (continuous_extendBCF hT₁T₂.le φ.val).continuousOn)
      fun s hs ↦ ⟨hs, hy_ball_of φ s hs⟩
  let stepOp : S → S := fun φ ↦
    ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ hist t.val +
          riemannLiouvilleIntegral m T₁ (fun s ↦ F s (extendBCF hT₁T₂.le φ.val s)) t.val,
        continuousOn_iff_continuous_domRestrict.mp
          (hhist_cont.add (continuousOn_riemannLiouvilleIntegral hm0 hT₁T₂.le (hFy_of φ)))⟩,
     fun t ↦ by
       rw [Metric.mem_closedBall, dist_eq_norm]
       change ‖(hist t.val +
           riemannLiouvilleIntegral m T₁ (fun s ↦ F s (extendBCF hT₁T₂.le φ.val s)) t.val) - z‖ ≤ r₀
       rw [show (hist t.val +
           riemannLiouvilleIntegral m T₁ (fun s ↦ F s (extendBCF hT₁T₂.le φ.val s)) t.val) - z =
           (hist t.val - z) +
             riemannLiouvilleIntegral m T₁ (fun s ↦ F s (extendBCF hT₁T₂.le φ.val s)) t.val by abel]
       have hrl_b := norm_riemannLiouvilleIntegral_le hm0 t.property.1
         (fun s hs ↦ hF_bound_ball s ⟨hs.1.le, hs.2.le.trans t.property.2⟩
           (extendBCF hT₁T₂.le φ.val s) (hy_ball_of φ s ⟨hs.1.le, hs.2.le.trans t.property.2⟩))
       have hrpow : (t.val - T₁) ^ m ≤ (T₂ - T₁) ^ m :=
         Real.rpow_le_rpow (sub_nonneg.mpr t.property.1) (sub_le_sub_right t.property.2 T₁) hm0.le
       calc ‖(hist t.val - z) +
               riemannLiouvilleIntegral m T₁ (fun s ↦ F s (extendBCF hT₁T₂.le φ.val s)) t.val‖
           ≤ ‖hist t.val - z‖ +
               ‖riemannLiouvilleIntegral m T₁ (fun s ↦ F s (extendBCF hT₁T₂.le φ.val s)) t.val‖ :=
             norm_add_le _ _
         _ ≤ 4 * N * (t.val - T₁) ^ m / Real.Gamma (m + 1) := by
               linarith [add_le_add (hhist_bound t.val t.property) hrl_b,
                 show 4 * N * (t.val - T₁) ^ m / Real.Gamma (m + 1) =
                   3 * N * (t.val - T₁) ^ m / Real.Gamma (m + 1) +
                     N * (t.val - T₁) ^ m / Real.Gamma (m + 1) by ring]
         _ ≤ 4 * N * (T₂ - T₁) ^ m / Real.Gamma (m + 1) := by gcongr
         _ ≤ r₀ := hstep_b⟩
  let K : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hcontr : ContractingWith K stepOp := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, fun φ ψ ↦ ?_⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Subtype.dist_eq, BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg K)
      dist_nonneg)]
    intro t
    have hdiff : dist ((stepOp φ).val t) ((stepOp ψ).val t) =
        ‖riemannLiouvilleIntegral m T₁
          (fun s ↦ F s (extendBCF hT₁T₂.le φ.val s) - F s (extendBCF hT₁T₂.le ψ.val s)) t.val‖ := by
      rw [dist_eq_norm]
      change ‖(hist t.val +
          riemannLiouvilleIntegral m T₁ (fun s ↦ F s (extendBCF hT₁T₂.le φ.val s)) t.val) -
        (hist t.val +
          riemannLiouvilleIntegral m T₁ (fun s ↦ F s (extendBCF hT₁T₂.le ψ.val s)) t.val)‖ = _
      rw [add_sub_add_left_eq_sub,
        ← riemannLiouvilleIntegral_sub
          (ContinuousOn.riemannLiouvilleIntegrable hm0
            ((hFy_of φ).mono (Icc_subset_Icc_right t.property.2)))
          (ContinuousOn.riemannLiouvilleIntegrable hm0
            ((hFy_of ψ).mono (Icc_subset_Icc_right t.property.2)))]
      rfl
    rw [hdiff]
    have hlip_b : ∀ s ∈ Ioo T₁ t.val,
        ‖F s (extendBCF hT₁T₂.le φ.val s) - F s (extendBCF hT₁T₂.le ψ.val s)‖ ≤
          (L₀ : ℝ) * dist φ ψ := by
      intro s hs
      have hs_mem : s ∈ Icc T₁ T₂ := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
      have h2 : dist (extendBCF hT₁T₂.le φ.val s) (extendBCF hT₁T₂.le ψ.val s) ≤ dist φ ψ := by
        rw [extendBCF_eq_of_mem hT₁T₂.le φ.val hs_mem, extendBCF_eq_of_mem hT₁T₂.le ψ.val hs_mem,
          Subtype.dist_eq]
        exact BoundedContinuousFunction.dist_coe_le_dist (⟨s, hs_mem⟩ : Icc T₁ T₂)
      rw [← dist_eq_norm]
      exact ((hF_lip_ball s hs_mem).dist_le_mul
        (extendBCF hT₁T₂.le φ.val s) (hy_ball_of φ s hs_mem)
        (extendBCF hT₁T₂.le ψ.val s) (hy_ball_of ψ s hs_mem)).trans
        (mul_le_mul_of_nonneg_left h2 L₀.coe_nonneg)
    have hrpow : (t.val - T₁) ^ m ≤ (T₂ - T₁) ^ m :=
      Real.rpow_le_rpow (sub_nonneg.mpr t.property.1) (sub_le_sub_right t.property.2 T₁) hm0.le
    calc ‖riemannLiouvilleIntegral m T₁
            (fun s ↦ F s (extendBCF hT₁T₂.le φ.val s) - F s (extendBCF hT₁T₂.le ψ.val s)) t.val‖
        ≤ ((L₀ : ℝ) * dist φ ψ) * (t.val - T₁) ^ m / Real.Gamma (m + 1) :=
          norm_riemannLiouvilleIntegral_le hm0 t.property.1 hlip_b
      _ = ((L₀ : ℝ) * (t.val - T₁) ^ m / Real.Gamma (m + 1)) * dist φ ψ := by ring
      _ ≤ ((L₀ : ℝ) * (T₂ - T₁) ^ m / Real.Gamma (m + 1)) * dist φ ψ := by gcongr
      _ ≤ (K : ℝ) * dist φ ψ := by
          have hK : (L₀ : ℝ) * (T₂ - T₁) ^ m / Real.Gamma (m + 1) ≤ (K : ℝ) := hstep_L; gcongr
  let φ₀ : S := ⟨BoundedContinuousFunction.const _ z, fun _ ↦ by
    rw [Metric.mem_closedBall, BoundedContinuousFunction.const_apply, dist_self]; exact hr₀.le⟩
  have : Nonempty S := ⟨φ₀⟩
  obtain ⟨φ_fix, hfix, -, -⟩ := hcontr.exists_fixedPoint φ₀ (edist_ne_top _ _)
  let x : ℝ → E := fun t ↦ if t ≤ T₁ then x_prev t else extendBCF hT₁T₂.le φ_fix.val t
  have hx_eq_prev : EqOn x x_prev (Icc t₀ T₁) :=
    fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have hx_right : ∀ t ∈ Icc T₁ T₂, x t = extendBCF hT₁T₂.le φ_fix.val t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [hx_eq_prev ⟨ht₀T₁, le_rfl⟩, extendBCF_eq_of_mem hT₁T₂.le φ_fix.val ht,
        ← congrArg (fun u : S ↦ u.val ⟨T₁, ht⟩) hfix]
      change z = hist T₁ + riemannLiouvilleIntegral m T₁ _ T₁
      rw [hhist_T₁, riemannLiouvilleIntegral_same, add_zero]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
  have hx_ball : ∀ t ∈ Icc T₁ T₂, x t ∈ Metric.closedBall z r₀ := fun t ht ↦ by
    rw [hx_right t ht]; exact hy_ball_of φ_fix t ht
  have hx_cont : ContinuousOn x (Icc t₀ T₂) := hunion_Icc (hprev_sol.continuousOn.congr hx_eq_prev)
    ((continuous_extendBCF hT₁T₂.le φ_fix.val).continuousOn.congr hx_right)
  have hFx_cont : ContinuousOn (fun s ↦ F s (x s)) (Icc t₀ T₂) :=
    hunion_Icc (hprev_cont.congr fun s hs ↦ by rw [hx_eq_prev hs])
      ((hF_cont_ball.mono (prod_mono (Icc_subset_Icc_left ht₀T₁) Subset.rfl)).comp
        (continuousOn_id.prodMk (hx_cont.mono (Icc_subset_Icc_left ht₀T₁)))
        fun s hs ↦ ⟨hs, hx_ball s hs⟩)
  have hvolt : ∀ t ∈ Icc t₀ T₂, x t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (x s)) t := by
    intro t ht
    by_cases htT₁ : t ≤ T₁
    · rw [hx_eq_prev ⟨ht.1, htT₁⟩,
        riemannLiouvilleIntegral_congr fun s hs ↦ by rw [hx_eq_prev ⟨hs.1.le, hs.2.le.trans htT₁⟩]]
      exact hprev_sol.eq_add_riemannLiouvilleIntegral hm0 hm1 hprev_cont t ⟨ht.1, htT₁⟩
    · push Not at htT₁; have ht_mem : t ∈ Icc T₁ T₂ := ⟨htT₁.le, ht.2⟩
      rw [hx_right t ht_mem, extendBCF_eq_of_mem hT₁T₂.le φ_fix.val ht_mem,
        ← congrArg (fun u : S ↦ u.val ⟨t, ht_mem⟩) hfix]
      change hist t + riemannLiouvilleIntegral m T₁
        (fun s ↦ F s (extendBCF hT₁T₂.le φ_fix.val s)) t = _
      rw [riemannLiouvilleIntegral_congr fun s hs ↦
        congrArg (F s) (hx_right s ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm]
      have hsplit_of : ∀ {h : ℝ → E}, ContinuousOn h (Icc t₀ T₂) →
          riemannLiouvilleIntegral m t₀ h t =
            (∫ s in Ioo t₀ T₁, ((t - s) ^ (m - 1) / Real.Gamma m) • h s) +
              riemannLiouvilleIntegral m T₁ h t := by
        intro h hh_cont
        rcases ht₀T₁.eq_or_lt with rfl | ht₀_lt_T₁
        · simp
        · have hint_h := riemannLiouvilleIntegrable_iff.mp
            (ContinuousOn.riemannLiouvilleIntegrable hm0 (hh_cont.mono (Icc_subset_Icc_right ht.2)))
          rw [riemannLiouvilleIntegral_def, (Ioo_union_Ico_eq_Ioo ht₀_lt_T₁ htT₁.le).symm,
            setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo t₀ T₁) (h2 : _ ∈ Ico T₁ t) ↦
              not_lt_of_ge h2.1 h1.2) measurableSet_Ico
              (hint_h.mono_set (Ioo_subset_Ioo_right htT₁.le))
              (hint_h.mono_set (Ico_subset_Ioo_left ht₀_lt_T₁)),
            integral_Ico_eq_integral_Ioo, ← riemannLiouvilleIntegral_def]
      have hsplit_g : riemannLiouvilleIntegral m t₀ g_ext t =
          (∫ s in Ioo t₀ T₁, ((t - s) ^ (m - 1) / Real.Gamma m) • F s (x s)) +
            riemannLiouvilleIntegral m T₁ g_ext t := by
        rw [hsplit_of hg_ext_cont]; congr 1
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [hg_ext_eq s (Ioo_subset_Icc_self hs), hx_eq_prev (Ioo_subset_Icc_self hs)]
      dsimp only [hist]; rw [hsplit_g, hsplit_of hFx_cont]; abel_nf
  exact ⟨x, isCaputoIVPSolOn_of_volterra hm0 hm1 (ht₀T₁.trans hT₁T₂.le) hFx_cont hvolt,
    hx_eq_prev, hx_ball⟩

private lemma min_add_succ_mul_sub_le {B t₀ δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    (hlt : min B (t₀ + (k : ℝ) * δ) < min B (t₀ + ((k + 1 : ℕ) : ℝ) * δ)) :
    min B (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - min B (t₀ + (k : ℝ) * δ) ≤ δ := by
  have hlt_B : t₀ + (k : ℝ) * δ < B := by
    by_contra hle; push Not at hle
    rw [min_eq_left hle, min_eq_left (hle.trans (by push_cast; linarith))] at hlt
    exact lt_irrefl _ hlt
  have h2 : min B (t₀ + ((k + 1 : ℕ) : ℝ) * δ) ≤ t₀ + ((k + 1 : ℕ) : ℝ) * δ := min_le_right _ _
  rw [min_eq_right hlt_B.le]; push_cast at h2 ⊢; linarith

/-- **Global existence and uniqueness on $[t_0, T]$ under global Lipschitz condition**: on a real
Banach space $E$, for $0 < m \le 1$, $t_0 \le T$, and $L \ge 0$, if $F$ is continuous on
$[t_0, T] \times E$ and globally $L$-Lipschitz in $x$, `ODE.IsCaputoIVPSolOn m F t₀ T x₀` has a
unique solution on $[t_0, T]$. -/
theorem existsUnique_isCaputoIVPSolOn_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m t₀ T : ℝ} {L : ℝ≥0} {F : ℝ → E → E} {x₀ : E} (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T)
    (hF_cont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Icc t₀ T ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc t₀ T, LipschitzWith L (F t)) :
    ∃ x : ℝ → E, IsCaputoIVPSolOn m F t₀ T x₀ x ∧
      ∀ y : ℝ → E, IsCaputoIVPSolOn m F t₀ T x₀ y → EqOn x y (Icc t₀ T) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, mem_univ _⟩)
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  let δ : ℝ := (Real.Gamma (m + 1) / (8 * ((L : ℝ) + 1))) ^ (1 / m)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hL_δ : (L : ℝ) * δ ^ m / Real.Gamma (m + 1) ≤ 1 / 8 := by
    have hpos : 0 < 8 * ((L : ℝ) + 1) := by positivity
    calc (L : ℝ) * δ ^ m / Real.Gamma (m + 1)
        = (L : ℝ) * (Real.Gamma (m + 1) / (8 * ((L : ℝ) + 1))) / Real.Gamma (m + 1) := by
            dsimp only [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne',
              Real.rpow_one]
      _ ≤ ((L : ℝ) + 1) * (Real.Gamma (m + 1) / (8 * ((L : ℝ) + 1))) / Real.Gamma (m + 1) := by
            gcongr; linarith
      _ = 1 / 8 := by field_simp [hG1.ne', hpos.ne']
  have hind : ∀ k : ℕ, ∃ x : ℝ → E, IsCaputoIVPSolOn m F t₀ (min T (t₀ + k * δ)) x₀ x := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right ht₀T]
      exact ⟨fun _ ↦ x₀, continuousOn_const, rfl, fun t ht ↦ by exfalso; linarith [ht.1, ht.2]⟩
    | succ k ih =>
      obtain ⟨x_prev, hprev_sol⟩ := ih
      let T₁ : ℝ := min T (t₀ + k * δ)
      let T₂ : ℝ := min T (t₀ + (k + 1 : ℕ) * δ)
      have ht₀T₁ : t₀ ≤ T₁ := le_min ht₀T (by linarith [mul_nonneg (Nat.cast_nonneg k) hδ.le])
      have hT₁T₂_le : T₁ ≤ T₂ := min_le_min_left T (by push_cast; linarith)
      rcases hT₁T₂_le.eq_or_lt with hT_eq | hT_lt
      · dsimp only [T₁, T₂] at hT_eq; exact ⟨x_prev, hT_eq ▸ hprev_sol⟩
      · have hprev_cont : ContinuousOn (fun s ↦ F s (x_prev s)) (Icc t₀ T₁) :=
          hF_cont.comp (continuousOn_id.prodMk hprev_sol.continuousOn) fun s hs ↦
            ⟨⟨hs.1, hs.2.trans (min_le_left _ _)⟩, mem_univ _⟩
        obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hprev_cont
        let A : ℝ := max 1 (B₁ + M₀ + (L : ℝ) * ‖x_prev T₁ - x₀‖)
        have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
        let r₀ : ℝ := 8 * A * δ ^ m / Real.Gamma (m + 1)
        have hr₀ : 0 < r₀ := by positivity
        let N : ℝ := A + (L : ℝ) * r₀
        have hN : 0 < N := by positivity
        have hrp : (T₂ - T₁) ^ m ≤ δ ^ m :=
          Real.rpow_le_rpow (sub_nonneg.mpr hT_lt.le) (min_add_succ_mul_sub_le hδ k hT_lt) hm0.le
        have hB₁_A : B₁ ≤ A := by
          linarith [le_max_right 1 (B₁ + M₀ + (L : ℝ) * ‖x_prev T₁ - x₀‖),
            (norm_nonneg (F t₀ x₀)).trans (hM₀ t₀ ⟨le_rfl, ht₀T⟩),
            mul_nonneg L.coe_nonneg (norm_nonneg (x_prev T₁ - x₀))]
        obtain ⟨x_ext, hext_sol, -, -⟩ := exists_isCaputoIVPSolOn_step_extend
          hm0 hm1 ht₀T₁ hT_lt hN hr₀
          (calc 4 * N * (T₂ - T₁) ^ m / Real.Gamma (m + 1)
              ≤ 4 * N * δ ^ m / Real.Gamma (m + 1) := by gcongr
            _ = r₀ / 2 + 4 * ((L : ℝ) * δ ^ m / Real.Gamma (m + 1)) * r₀ := by
                  dsimp only [N, r₀]; ring
            _ ≤ r₀ / 2 + 4 * (1 / 8) * r₀ := by gcongr
            _ = r₀ := by ring)
          ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp L.coe_nonneg) hG1.le).trans
            (hL_δ.trans (by norm_num)))
          hprev_sol (fun s hs ↦ (hB₁ s hs).trans
            (hB₁_A.trans (le_add_of_nonneg_right (mul_nonneg L.coe_nonneg hr₀.le))))
          hprev_cont
          (hF_cont.mono (prod_mono (Icc_subset_Icc_right (min_le_left _ _)) (subset_univ _)))
          (fun t ht y hy ↦ by
            have ht_T : t ∈ Icc t₀ T := ⟨ht₀T₁.trans ht.1, ht.2.trans (min_le_left _ _)⟩
            have hlip_y : ‖F t y - F t x₀‖ ≤ (L : ℝ) * ‖y - x₀‖ := by
              rw [← dist_eq_norm, ← dist_eq_norm]; exact (hF_lip t ht_T).dist_le_mul y x₀
            have hy_x₀ : ‖y - x₀‖ ≤ r₀ + ‖x_prev T₁ - x₀‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm] at hy
              calc ‖y - x₀‖ = ‖(y - x_prev T₁) + (x_prev T₁ - x₀)‖ := by abel_nf
                _ ≤ ‖y - x_prev T₁‖ + ‖x_prev T₁ - x₀‖ := norm_add_le _ _
                _ ≤ r₀ + ‖x_prev T₁ - x₀‖ := add_le_add_left hy _
            have hA_ge : B₁ + M₀ + (L : ℝ) * ‖x_prev T₁ - x₀‖ ≤ A := le_max_right _ _
            have hB₁_nn : 0 ≤ B₁ := (norm_nonneg (F t₀ (x_prev t₀))).trans (hB₁ t₀ ⟨le_rfl, ht₀T₁⟩)
            calc ‖F t y‖ ≤ ‖F t y - F t x₀‖ + ‖F t x₀‖ := by
                  simpa [sub_add_cancel] using norm_add_le (F t y - F t x₀) (F t x₀)
              _ ≤ (L : ℝ) * (r₀ + ‖x_prev T₁ - x₀‖) + M₀ :=
                  add_le_add (hlip_y.trans (mul_le_mul_of_nonneg_left hy_x₀ L.coe_nonneg))
                    (hM₀ t ht_T)
              _ ≤ A + (L : ℝ) * r₀ := by nlinarith [L.coe_nonneg])
          (fun t ht ↦ (hF_lip t ⟨ht₀T₁.trans ht.1, ht.2.trans (min_le_left _ _)⟩).lipschitzOnWith)
        exact ⟨x_ext, hext_sol⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((T - t₀) / δ)
  obtain ⟨x, hx_sol⟩ := hind k
  have hmin_eq : min T (t₀ + k * δ) = T := min_eq_left (by have := (div_lt_iff₀ hδ).mp hk; linarith)
  exact ⟨x, hmin_eq ▸ hx_sol, fun y hy_sol ↦
    eqOn_of_isCaputoIVPSolOn_of_locallyLipschitzOn hm0 hm1 hF_cont
      (fun z _ ↦ ⟨1, zero_lt_one, L, subset_univ _, fun t ht ↦ (hF_lip t ht).lipschitzOnWith⟩)
      (hmin_eq ▸ hx_sol) hy_sol (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)⟩

private noncomputable def glueIVPSeq {E : Type*} (xseq : ℕ → ℝ → E) (t₀ t : ℝ) : E :=
  xseq (Nat.floor (max 0 (t - t₀))) t

private lemma mem_Icc_glue_floor {t₀ t : ℝ} (ht : t₀ ≤ t) :
    t ∈ Icc t₀ (t₀ + (Nat.floor (max 0 (t - t₀)) + 1 : ℕ)) :=
  ⟨ht, by
    have := Nat.lt_floor_add_one (max 0 (t - t₀))
    push_cast; linarith [le_max_right (0 : ℝ) (t - t₀)]⟩

private lemma glueIVPSeq_eqOn {E : Type*} {xseq : ℕ → ℝ → E} {t₀ : ℝ}
    (hcompat : ∀ n k : ℕ, n ≤ k → EqOn (xseq k) (xseq n) (Icc t₀ (t₀ + (n + 1 : ℕ)))) (T : ℝ) :
    ∃ n : ℕ, T ≤ t₀ + (n + 1 : ℕ) ∧ EqOn (glueIVPSeq xseq t₀) (xseq n) (Icc t₀ T) := by
  let n : ℕ := Nat.floor (max 0 (T - t₀))
  refine ⟨n, ?_, fun t ht ↦ (hcompat _ n
    (Nat.floor_mono (max_le_max_left 0 (sub_le_sub_right ht.2 t₀))) (mem_Icc_glue_floor ht.1)).symm⟩
  have := Nat.lt_floor_add_one (max 0 (T - t₀)); push_cast; linarith [le_max_right (0 : ℝ) (T - t₀)]

private lemma isCaputoIVPSolIci_glueIVPSeq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m t₀ : ℝ} {F : ℝ → E → E} {x₀ : E} {xseq : ℕ → ℝ → E}
    (hxseq_sol : ∀ n : ℕ, IsCaputoIVPSolOn m F t₀ (t₀ + (n + 1 : ℕ)) x₀ (xseq n))
    (hcompat : ∀ n k : ℕ, n ≤ k → EqOn (xseq k) (xseq n) (Icc t₀ (t₀ + (n + 1 : ℕ)))) :
    IsCaputoIVPSolIci m F t₀ x₀ (glueIVPSeq xseq t₀) := by
  rw [isCaputoIVPSolIci_iff_forall_isCaputoIVPSolOn]; intro T hT
  obtain ⟨n, hn_bound, heq⟩ := glueIVPSeq_eqOn hcompat T
  have hsol_T := (hxseq_sol n).mono hn_bound
  refine ⟨hsol_T.continuousOn.congr heq, by rw [heq ⟨le_rfl, hT.le⟩]; exact hsol_T.init,
    fun t ht ↦ ?_⟩
  have hder := (hsol_T.hasCaputoDerivAt ht).congr_of_eqOn_Icc ht heq.symm
  rwa [← heq (Ioo_subset_Icc_self ht)] at hder

private lemma glueIVPSeq_mem_of_mem {E : Type*} {xseq : ℕ → ℝ → E} {t₀ : ℝ} {K : Set E}
    (hxseq_K : ∀ n : ℕ, ∀ t ∈ Icc t₀ (t₀ + (n + 1 : ℕ)), xseq n t ∈ K) :
    ∀ t ∈ Ici t₀, glueIVPSeq xseq t₀ t ∈ K :=
  fun t (ht : t₀ ≤ t) ↦ hxseq_K _ t (mem_Icc_glue_floor ht)

/-- **Global existence and uniqueness on $[t_0, \infty)$ under global Lipschitz condition**: on a
real Banach space $E$, for $0 < m \le 1$ and $L \ge 0$, if $F$ is continuous on
$[t_0, \infty) \times E$ and globally $L$-Lipschitz in $x$, `ODE.IsCaputoIVPSolIci m F t₀ x₀` has a
unique solution on $[t_0, \infty)$. -/
theorem existsUnique_isCaputoIVPSolIci_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m t₀ : ℝ} {L : ℝ≥0} {F : ℝ → E → E} {x₀ : E} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hF_cont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Ici t₀ ×ˢ univ))
    (hF_lip : ∀ t ∈ Ici t₀, LipschitzWith L (F t)) :
    ∃ x : ℝ → E, IsCaputoIVPSolIci m F t₀ x₀ x ∧
      ∀ y : ℝ → E, IsCaputoIVPSolIci m F t₀ x₀ y → EqOn x y (Ici t₀) := by
  have hex : ∀ n : ℕ, ∃ x_n : ℝ → E, IsCaputoIVPSolOn m F t₀ (t₀ + (n + 1 : ℕ)) x₀ x_n ∧
      ∀ y : ℝ → E, IsCaputoIVPSolOn m F t₀ (t₀ + (n + 1 : ℕ)) x₀ y →
        EqOn x_n y (Icc t₀ (t₀ + (n + 1 : ℕ))) := fun n ↦
    existsUnique_isCaputoIVPSolOn_of_lipschitz hm0 hm1
      (by have hpos : (0 : ℝ) < (n + 1 : ℕ) := (by positivity); linarith)
      (hF_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) fun t ht ↦ hF_lip t ht.1
  choose xseq hxseq_sol hxseq_uniq using hex
  have hcompat : ∀ n k : ℕ, n ≤ k → EqOn (xseq k) (xseq n) (Icc t₀ (t₀ + (n + 1 : ℕ))) :=
    fun n k hnk ↦ (hxseq_uniq n (xseq k) ((hxseq_sol k).mono (by
      have := Nat.cast_le (α := ℝ).mpr (Nat.add_le_add_right hnk 1); linarith))).symm
  let x : ℝ → E := glueIVPSeq xseq t₀
  have hx_ici : IsCaputoIVPSolIci m F t₀ x₀ x := isCaputoIVPSolIci_glueIVPSeq hxseq_sol hcompat
  exact ⟨x, hx_ici, fun y hy_sol ↦
    eqOn_of_isCaputoIVPSolIci_of_locallyLipschitzOn hm0 hm1 hF_cont
      (fun T _ z _ ↦ ⟨1, zero_lt_one, L, subset_univ _, fun t ht ↦ (hF_lip t ht.1).lipschitzOnWith⟩)
      hx_ici hy_sol (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)⟩

/-- **Global continuation under compact trapping**: on a real Banach space $E$, for $0 < m \le 1$,
with $K \subseteq U$ compact, $x_0 \in K$, and $F$ continuous and locally Lipschitz on
$[t_0, \infty) \times U$, if every local solution in $U$ stays in $K$, then there exists a unique
global solution in $K$, agreeing with every global solution in $U$. -/
theorem existsUnique_isCaputoIVPSolIci_of_compact_trapping
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m t₀ : ℝ} {U K : Set E} {F : ℝ → E → E} {x₀ : E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hK_compact : IsCompact K) (hKU : K ⊆ U) (hx₀K : x₀ ∈ K)
    (hF_cont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Ici t₀ ×ˢ U))
    (hF_lip : ∀ T > t₀, ∀ z ∈ U, ∃ r > 0, ∃ L : ℝ≥0, Metric.closedBall z r ⊆ U ∧
      ∀ t ∈ Icc t₀ T, LipschitzOnWith L (F t) (Metric.closedBall z r))
    (htrap : ∀ T₁ > t₀, ∀ x : ℝ → E, IsCaputoIVPSolOn m F t₀ T₁ x₀ x →
      MapsTo x (Icc t₀ T₁) U → ∀ t ∈ Icc t₀ T₁, x t ∈ K) :
    ∃ x : ℝ → E, IsCaputoIVPSolIci m F t₀ x₀ x ∧ (∀ t ∈ Ici t₀, x t ∈ K) ∧
      ∀ y : ℝ → E, IsCaputoIVPSolIci m F t₀ x₀ y → MapsTo y (Ici t₀) U → EqOn x y (Ici t₀) := by
  have hex_fin : ∀ T_star > t₀, ∃ x : ℝ → E,
      IsCaputoIVPSolOn m F t₀ T_star x₀ x ∧ ∀ t ∈ Icc t₀ T_star, x t ∈ K := by
    intro T_star hT_star
    have hlocal_box : ∀ p : Icc t₀ T_star ×ˢ K, ∃ δ > 0, ∃ ρ > 0, ∃ L₁ : ℝ≥0,
        Metric.closedBall p.val.2 ρ ⊆ U ∧
        (∀ s ∈ Icc t₀ T_star, LipschitzOnWith L₁ (F s) (Metric.closedBall p.val.2 ρ)) ∧
        ∀ s ∈ Icc t₀ T_star, s ∈ Metric.ball p.val.1 δ →
          ∀ w ∈ Metric.closedBall p.val.2 ρ, ‖F s w‖ ≤ ‖F p.val.1 p.val.2‖ + 1 := by
      intro ⟨⟨t, z⟩, ht, hz⟩
      obtain ⟨r₁, hr₁, L₁, hball_U, hlip_r₁⟩ := hF_lip T_star hT_star z (hKU hz)
      obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousWithinAt_iff.mp
        ((hF_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) (t, z) ⟨ht, hKU hz⟩) 1
        zero_lt_one
      have hρ_sub : Metric.closedBall z (min r₁ (δ₁ / 2)) ⊆ Metric.closedBall z r₁ :=
        Metric.closedBall_subset_closedBall (min_le_left _ _)
      refine ⟨δ₁ / 2, half_pos hδ₁, min r₁ (δ₁ / 2), lt_min hr₁ (half_pos hδ₁), L₁,
        hρ_sub.trans hball_U, fun s hs ↦ (hlip_r₁ s hs).mono hρ_sub, fun s hs hs_ball w hw ↦ ?_⟩
      have hdist_lt : dist (s, w) (t, z) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨(Metric.mem_ball.mp hs_ball).trans (half_lt_self hδ₁),
          (Metric.mem_closedBall.mp hw).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁))⟩
      have hc := hclose ⟨hs, hball_U (hρ_sub hw)⟩ hdist_lt
      rw [dist_eq_norm] at hc; linarith [norm_sub_norm_le (F s w) (F t z)]
    choose δ_of hδ_pos ρ_of hρ_pos L_of hball_U hlip_of hbound_of using hlocal_box
    obtain ⟨s, hs_cov⟩ := (isCompact_Icc.prod hK_compact).elim_finite_subcover
      (fun p : Icc t₀ T_star ×ˢ K ↦
        Metric.ball p.val.1 (δ_of p / 2) ×ˢ Metric.ball p.val.2 (ρ_of p / 2))
      (fun _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball)
      fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩,
        ⟨Metric.mem_ball_self (half_pos (hδ_pos ⟨q, hq⟩)),
          Metric.mem_ball_self (half_pos (hρ_pos ⟨q, hq⟩))⟩⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨p, hp_s, _⟩ := mem_iUnion₂.mp (hs_cov (a := (t₀, x₀)) ⟨⟨le_rfl, hT_star.le⟩, hx₀K⟩)
      exact ⟨p, hp_s⟩
    let N : ℝ := s.sup' hs_ne fun p ↦ ‖F p.val.1 p.val.2‖ + 1
    have hN : 0 < N := (Finset.lt_sup'_iff hs_ne).mpr ⟨_, hs_ne.choose_spec, by positivity⟩
    let r₀ : ℝ := s.inf' hs_ne fun p ↦ ρ_of p / 2
    have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ half_pos (hρ_pos p)
    let τ₀ : ℝ := s.inf' hs_ne fun p ↦ δ_of p / 2
    have hτ₀ : 0 < τ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ half_pos (hδ_pos p)
    let L₀ : ℝ≥0 := s.sup fun p ↦ L_of p
    have hunif : ∀ T₁ ∈ Icc t₀ T_star, ∀ y ∈ K, Metric.closedBall y r₀ ⊆ U ∧
        LipschitzOnWith L₀ (F T₁) (Metric.closedBall y r₀) ∧
        ∀ t ∈ Icc t₀ T_star, dist t T₁ ≤ τ₀ → ∀ w ∈ Metric.closedBall y r₀, ‖F t w‖ ≤ N := by
      intro T₁ hT₁ y hy
      obtain ⟨p, hp_s, hT₁_ball, hy_ball⟩ := mem_iUnion₂.mp (hs_cov (a := (T₁, y)) ⟨hT₁, hy⟩)
      have hsub_p : Metric.closedBall y r₀ ⊆ Metric.closedBall p.val.2 (ρ_of p) := fun w hw ↦ by
        rw [Metric.mem_closedBall] at hw ⊢; rw [Metric.mem_ball] at hy_ball
        linarith [dist_triangle w y p.val.2, Finset.inf'_le (fun q ↦ ρ_of q / 2) hp_s]
      refine ⟨hsub_p.trans (hball_U p),
        ((hlip_of p T₁ hT₁).mono hsub_p).weaken (Finset.le_sup hp_s), fun t ht ht_dist w hw ↦ ?_⟩
      have ht_ball : t ∈ Metric.ball p.val.1 (δ_of p) := by
        rw [Metric.mem_ball] at hT₁_ball ⊢
        linarith [dist_triangle t T₁ p.val.1, Finset.inf'_le (fun q ↦ δ_of q / 2) hp_s]
      exact (hbound_of p t ht ht_ball w (hsub_p hw)).trans
        (Finset.le_sup' (fun q : Icc t₀ T_star ×ˢ K ↦ ‖F q.val.1 q.val.2‖ + 1) hp_s)
    have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
    let δ₁ : ℝ := (r₀ * Real.Gamma (m + 1) / (4 * N)) ^ (1 / m)
    let δ₂ : ℝ := (Real.Gamma (m + 1) / (2 * ((L₀ : ℝ) + 1))) ^ (1 / m)
    let δ : ℝ := min (min δ₁ δ₂) τ₀
    have hδ : 0 < δ := lt_min
      (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)) hτ₀
    have hδ_b : 4 * N * δ ^ m / Real.Gamma (m + 1) ≤ r₀ := by
      have h1 : δ ^ m ≤ δ₁ ^ m :=
        Real.rpow_le_rpow hδ.le ((min_le_left _ _).trans (min_le_left _ _)) hm0.le
      calc 4 * N * δ ^ m / Real.Gamma (m + 1)
          ≤ 4 * N * δ₁ ^ m / Real.Gamma (m + 1) := by gcongr
        _ = 4 * N * (r₀ * Real.Gamma (m + 1) / (4 * N)) / Real.Gamma (m + 1) := by
              dsimp only [δ₁]
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one]
        _ = r₀ := by field_simp [hN.ne', hG1.ne']
    have hδ_L : (L₀ : ℝ) * δ ^ m / Real.Gamma (m + 1) ≤ 1 / 2 := by
      have h1 : δ ^ m ≤ δ₂ ^ m :=
        Real.rpow_le_rpow hδ.le ((min_le_left _ _).trans (min_le_right _ _)) hm0.le
      calc (L₀ : ℝ) * δ ^ m / Real.Gamma (m + 1)
          ≤ ((L₀ : ℝ) + 1) * δ₂ ^ m / Real.Gamma (m + 1) := by gcongr; linarith
        _ = ((L₀ : ℝ) + 1) * (Real.Gamma (m + 1) / (2 * ((L₀ : ℝ) + 1))) / Real.Gamma (m + 1) := by
              dsimp only [δ₂]
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one]
        _ = 1 / 2 := by field_simp [hG1.ne']
    have hind : ∀ k : ℕ, ∃ x : ℝ → E, IsCaputoIVPSolOn m F t₀ (min T_star (t₀ + k * δ)) x₀ x ∧
        ∀ t ∈ Icc t₀ (min T_star (t₀ + k * δ)), x t ∈ K := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hT_star.le]
        exact ⟨fun _ ↦ x₀,
          ⟨continuousOn_const, rfl, fun t ht ↦ by exfalso; linarith [ht.1, ht.2]⟩,
          fun t ht ↦ by have ht_eq : t = t₀ := le_antisymm ht.2 ht.1; subst ht_eq; exact hx₀K⟩
      | succ k ih =>
        obtain ⟨x_prev, hprev_sol, hprev_K⟩ := ih
        let T₁ : ℝ := min T_star (t₀ + k * δ)
        let T₂ : ℝ := min T_star (t₀ + (k + 1 : ℕ) * δ)
        have ht₀T₁ : t₀ ≤ T₁ :=
          le_min hT_star.le (by linarith [mul_nonneg (Nat.cast_nonneg k) hδ.le])
        have hT₁T₂_le : T₁ ≤ T₂ := min_le_min_left T_star (by push_cast; linarith)
        rcases hT₁T₂_le.eq_or_lt with hT_eq | hT_lt
        · dsimp only [T₁, T₂] at hT_eq; exact ⟨x_prev, hT_eq ▸ hprev_sol, hT_eq ▸ hprev_K⟩
        · have hdiff_le := min_add_succ_mul_sub_le hδ k hT_lt
          obtain ⟨hball_U, _, hball_bound⟩ :=
            hunif T₁ ⟨ht₀T₁, min_le_left _ _⟩ (x_prev T₁) (hprev_K T₁ ⟨ht₀T₁, le_rfl⟩)
          have hprev_cont : ContinuousOn (fun s ↦ F s (x_prev s)) (Icc t₀ T₁) :=
            hF_cont.comp (continuousOn_id.prodMk hprev_sol.continuousOn) fun s hs ↦
              ⟨hs.1, hKU (hprev_K s hs)⟩
          have hrp : (T₂ - T₁) ^ m ≤ δ ^ m :=
            Real.rpow_le_rpow (sub_nonneg.mpr hT_lt.le) hdiff_le hm0.le
          obtain ⟨x_ext, hext_sol, hext_eq, hext_ball⟩ := exists_isCaputoIVPSolOn_step_extend
            hm0 hm1 ht₀T₁ hT_lt hN hr₀
            ((div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrp (by positivity)) hG1.le).trans hδ_b)
            ((div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrp L₀.coe_nonneg) hG1.le).trans hδ_L)
            hprev_sol
            (fun s hs ↦ (hunif s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ (x_prev s)
              (hprev_K s hs)).2.2 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ (by simp [hτ₀.le])
              (x_prev s) (Metric.mem_closedBall_self hr₀.le))
            hprev_cont (hF_cont.mono (prod_mono Icc_subset_Ici_self hball_U))
            (fun t ht y hy ↦ hball_bound t ⟨ht₀T₁.trans ht.1, ht.2.trans (min_le_left _ _)⟩
              (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
                  exact (sub_le_sub_right ht.2 T₁).trans (hdiff_le.trans (min_le_right _ _)))
              y hy)
            (fun t ht ↦ (hunif t ⟨ht₀T₁.trans ht.1, ht.2.trans (min_le_left _ _)⟩
              (x_prev T₁) (hprev_K T₁ ⟨ht₀T₁, le_rfl⟩)).2.1)
          refine ⟨x_ext, hext_sol, htrap T₂ (ht₀T₁.trans_lt hT_lt) x_ext hext_sol fun s hs ↦ ?_⟩
          by_cases hsT₁ : s ≤ T₁
          · rw [hext_eq ⟨hs.1, hsT₁⟩]; exact hKU (hprev_K s ⟨hs.1, hsT₁⟩)
          · push Not at hsT₁; exact hball_U (hext_ball s ⟨hsT₁.le, hs.2⟩)
    obtain ⟨k, hk⟩ := exists_nat_gt ((T_star - t₀) / δ)
    obtain ⟨x, hx_sol, hx_K⟩ := hind k
    have hmin_eq : min T_star (t₀ + k * δ) = T_star :=
      min_eq_left (by have := (div_lt_iff₀ hδ).mp hk; linarith)
    exact ⟨x, hmin_eq ▸ hx_sol, hmin_eq ▸ hx_K⟩
  choose xseq hxseq_sol hxseq_K using fun n : ℕ ↦
    hex_fin (t₀ + (n + 1 : ℕ)) (by have hpos : (0 : ℝ) < (n + 1 : ℕ) := (by positivity); linarith)
  have hcompat : ∀ n k : ℕ, n ≤ k → EqOn (xseq k) (xseq n) (Icc t₀ (t₀ + (n + 1 : ℕ))) :=
    fun n k hnk ↦ by
    have hle : t₀ + (n + 1 : ℕ) ≤ t₀ + (k + 1 : ℕ) := by
      have := Nat.cast_le (α := ℝ).mpr (Nat.add_le_add_right hnk 1); linarith
    exact eqOn_of_isCaputoIVPSolOn_of_locallyLipschitzOn hm0 hm1
      (hF_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
      (hF_lip (t₀ + (n + 1 : ℕ))
        (by have hpos : (0 : ℝ) < (n + 1 : ℕ) := (by positivity); linarith))
      ((hxseq_sol k).mono hle) (hxseq_sol n)
      (fun t ht ↦ hKU (hxseq_K k t ⟨ht.1, ht.2.trans hle⟩)) (fun t ht ↦ hKU (hxseq_K n t ht))
  let x : ℝ → E := glueIVPSeq xseq t₀
  have hx_ici : IsCaputoIVPSolIci m F t₀ x₀ x := isCaputoIVPSolIci_glueIVPSeq hxseq_sol hcompat
  have hx_K_all : ∀ t ∈ Ici t₀, x t ∈ K := glueIVPSeq_mem_of_mem hxseq_K
  exact ⟨x, hx_ici, hx_K_all, fun y hy_sol hy_maps ↦
    eqOn_of_isCaputoIVPSolIci_of_locallyLipschitzOn hm0 hm1 hF_cont hF_lip
      hx_ici hy_sol (fun t ht ↦ hKU (hx_K_all t ht)) hy_maps⟩
end GlobalAndContinuation

/-! ### 4. Peano Local Existence on Finite-Dimensional Spaces via Tonelli Approximants -/

section PeanoLocal
/-- **Peano local existence on finite-dimensional spaces**: on a finite-dimensional real normed
space $E$, for $0 < m \le 1$, $a, b, N > 0$, and $0 < \gamma \le \min(a, (b\Gamma(m+1)/N)^{1/m})$,
if $F$ is continuous and bounded by $N$ on $[t_0, t_0 + a] \times \overline{B}(x_0, b)$, then
`ODE.IsCaputoIVPSolOn m F t₀ (t₀ + γ) x₀` has a solution in $\overline{B}(x_0, b)$. -/
theorem exists_isCaputoIVPSolOn_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m t₀ a b N γ : ℝ} {F : ℝ → E → E} {x₀ : E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hb : 0 < b) (hN : 0 < N) (hγ : 0 < γ)
    (hγ_a : γ ≤ a) (hγ_b : γ ≤ (b * Real.Gamma (m + 1) / N) ^ (1 / m))
    (hF_cont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Icc t₀ (t₀ + a) ×ˢ Metric.closedBall x₀ b))
    (hF_bound : ∀ t ∈ Icc t₀ (t₀ + a), ∀ x ∈ Metric.closedBall x₀ b, ‖F t x‖ ≤ N) :
    ∃ x : ℝ → E, IsCaputoIVPSolOn m F t₀ (t₀ + γ) x₀ x ∧
      ∀ t ∈ Icc t₀ (t₀ + γ), x t ∈ Metric.closedBall x₀ b := by
  have htγ : t₀ ≤ t₀ + γ := by linarith
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hγ_ball : N * γ ^ m / Real.Gamma (m + 1) ≤ b := by
    have hpow : γ ^ m ≤ b * Real.Gamma (m + 1) / N :=
      (Real.rpow_le_rpow hγ.le hγ_b hm0.le).trans_eq
        (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one])
    rw [div_le_iff₀ hG1]; have := (le_div_iff₀ hN).mp hpow; linarith
  let S : Set (BoundedContinuousFunction (Icc t₀ (t₀ + γ)) E) :=
    {φ | ∀ t, φ t ∈ Metric.closedBall x₀ b}
  have hx_ball_of : ∀ φ : S, ∀ s ∈ Icc t₀ (t₀ +
      γ), extendBCF htγ φ.val s ∈ Metric.closedBall x₀ b :=
    fun φ s hs ↦ by rw [extendBCF_eq_of_mem htγ φ.val hs]; exact φ.property ⟨s, hs⟩
  have hFx_of : ∀ φ : S, ContinuousOn (fun s ↦ F s (extendBCF htγ φ.val s)) (Icc t₀ (t₀ + γ)) :=
    fun φ ↦ hF_cont.comp (continuousOn_id.prodMk (continuous_extendBCF htγ φ.val).continuousOn)
      fun s hs ↦ by
        dsimp only [Function.comp_def, id_eq]
        exact ⟨⟨hs.1, by linarith [hs.2, hγ_a]⟩, hx_ball_of φ s hs⟩
  let tonelliOp (h : ℝ) (hh : 0 < h) (φ : S) : S :=
    ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ x₀ + riemannLiouvilleIntegral m t₀
          (fun s ↦ F s (extendBCF htγ φ.val s)) (max t₀ (t.val - h)),
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_const.add
          ((continuousOn_riemannLiouvilleIntegral hm0 htγ (hFx_of φ)).comp
            (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
            fun t (ht : t ∈ Icc t₀ (t₀ + γ)) ↦ by
              dsimp only [Function.comp_def, Pi.sub_apply, id_eq]
              exact ⟨le_max_left _ _, (max_le ht.1 (by linarith [hh.le])).trans ht.2⟩))⟩,
     fun t ↦ by
       rw [Metric.mem_closedBall, dist_eq_norm]
       change ‖(x₀ + riemannLiouvilleIntegral m t₀
           (fun s ↦ F s (extendBCF htγ φ.val s)) (max t₀ (t.val - h))) - x₀‖ ≤ b
       rw [add_sub_cancel_left]
       have hle_γ : max t₀ (t.val - h) - t₀ ≤ γ := by
         have h1 : max t₀ (t.val - h) ≤ max t₀ t.val := max_le_max_left t₀ (sub_le_self t.val hh.le)
         rw [max_eq_right t.property.1] at h1; linarith [t.property.2]
       have hrp : (max t₀ (t.val - h) - t₀) ^ m ≤ γ ^ m :=
         Real.rpow_le_rpow (sub_nonneg.mpr (le_max_left _ _)) hle_γ hm0.le
       exact (norm_riemannLiouvilleIntegral_le hm0 (le_max_left _ _)
         (fun s hs ↦ hF_bound s ⟨hs.1.le, by linarith [hs.2, hle_γ, hγ_a]⟩
           (extendBCF htγ φ.val s) (hx_ball_of φ s ⟨hs.1.le, by linarith [hs.2, hle_γ]⟩))).trans
         ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hN.le) hG1.le).trans hγ_ball)⟩
  have htonelli_inc : ∀ (h : ℝ) (hh : 0 < h) (φ : S) (t₁ t₂ : Icc t₀ (t₀ + γ)), t₁.val ≤ t₂.val →
      ‖(tonelliOp h hh φ).val t₂ - (tonelliOp h hh φ).val t₁‖ ≤
        2 * N * (t₂.val - t₁.val) ^ m / Real.Gamma (m + 1) := by
    intro h hh φ t₁ t₂ ht₁t₂
    let u₁ : ℝ := max t₀ (t₁.val - h)
    let u₂ : ℝ := max t₀ (t₂.val - h)
    have hu₁u₂ : u₁ ≤ u₂ := max_le_max_left t₀ (by linarith)
    have hdiff_le : u₂ - u₁ ≤ t₂.val - t₁.val := by
      dsimp only [u₁, u₂]
      rcases le_total (t₂.val - h) t₀ with h2 | h2
      · rw [max_eq_left h2]; linarith [le_max_left t₀ (t₁.val - h), t₁.property.1]
      · rw [max_eq_right h2]; linarith [le_max_right t₀ (t₁.val - h)]
    have hu₂_γ : u₂ ≤ t₀ + γ := (max_le t₂.property.1 (by linarith)).trans t₂.property.2
    change ‖(x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (extendBCF htγ φ.val s)) u₂) -
      (x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (extendBCF htγ φ.val s)) u₁)‖ ≤ _
    rw [add_sub_add_left_eq_sub]
    have hrp : (u₂ - u₁) ^ m ≤ (t₂.val - t₁.val) ^ m :=
      Real.rpow_le_rpow (sub_nonneg.mpr hu₁u₂) hdiff_le hm0.le
    exact (norm_riemannLiouvilleIntegral_sub_le hm0 hm1 (le_max_left _ _) hu₁u₂ hN.le
      ((hFx_of φ).mono (Icc_subset_Icc_right hu₂_γ))
      (fun s hs ↦ hF_bound s ⟨hs.1, by linarith [hs.2, hu₂_γ, hγ_a]⟩
        (extendBCF htγ φ.val s) (hx_ball_of φ s ⟨hs.1, hs.2.trans hu₂_γ⟩))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by positivity)) hG1.le)
  let φ₀ : S := ⟨BoundedContinuousFunction.const _ x₀, fun _ ↦ by
    rw [Metric.mem_closedBall, BoundedContinuousFunction.const_apply, dist_self]; exact hb.le⟩
  have hiter_agree : ∀ (h : ℝ) (hh : 0 < h) (j : ℕ) (t : ℝ) (ht : t ∈ Icc t₀ (t₀ + γ)),
      t ≤ t₀ + min γ ((j : ℝ) * h) →
      ((tonelliOp h hh)^[j + 1] φ₀).val ⟨t, ht⟩ = ((tonelliOp h hh)^[j] φ₀).val ⟨t, ht⟩ := by
    intro h hh j
    induction j with
    | zero =>
      intro t ht hle
      simp only [Nat.cast_zero, zero_mul, min_eq_right hγ.le, add_zero] at hle
      have ht_eq : t = t₀ := le_antisymm hle ht.1; subst t
      change x₀ + riemannLiouvilleIntegral m t₀ _ (max t₀ (t₀ - h)) = x₀
      rw [max_eq_left (by linarith), riemannLiouvilleIntegral_same, add_zero]
    | succ j ih =>
      intro t ht hle
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine congrArg (fun u : E ↦ x₀ + u) (riemannLiouvilleIntegral_congr fun s hs ↦ ?_)
      have hs_mem : s ∈ Icc t₀ (t₀ + γ) :=
        ⟨hs.1.le, hs.2.le.trans ((max_le ht.1 (by linarith)).trans ht.2)⟩
      have hs_bound : s ≤ t₀ + min γ ((j : ℝ) * h) := by
        rcases le_total (t - h) t₀ with hth | hth
        · rw [max_eq_left hth] at hs; linarith [hs.1, hs.2]
        · rw [max_eq_right hth] at hs
          have hle' : t ≤ t₀ + ((j : ℝ) + 1) * h := by
            push_cast at hle; exact hle.trans (by linarith [min_le_right γ (((j : ℝ) + 1) * h)])
          have hmin : s - t₀ ≤ min γ ((j : ℝ) * h) :=
            le_min (by linarith [hs.2, ht.2]) (by linarith [hs.2])
          linarith
      have h1 : extendBCF htγ (tonelliOp h hh ((tonelliOp h hh)^[j] φ₀)).val s =
          ((tonelliOp h hh)^[j + 1] φ₀).val ⟨s, hs_mem⟩ := by
        rw [Function.iterate_succ_apply' (tonelliOp h hh) j φ₀]
        exact extendBCF_eq_of_mem htγ _ hs_mem
      have h2 := extendBCF_eq_of_mem htγ ((tonelliOp h hh)^[j] φ₀).val hs_mem
      exact congrArg (F s) (h1.trans ((ih s hs_mem hs_bound).trans h2.symm))
  let hk : ℕ → ℝ := fun k ↦ γ / ((k : ℝ) + 1)
  have hhk : ∀ k : ℕ, 0 < hk k := fun k ↦ by dsimp only [hk]; positivity
  let z_seq : ℕ → S := fun k ↦ (tonelliOp (hk k) (hhk k))^[k] φ₀
  let y_seq : ℕ → S := fun k ↦ (tonelliOp (hk k) (hhk k))^[k + 1] φ₀
  have hzy_diff : ∀ k : ℕ, ∀ t : Icc t₀ (t₀ + γ),
      ‖(y_seq k).val t - (z_seq k).val t‖ ≤ 4 * N * (hk k) ^ m / Real.Gamma (m + 1) := by
    intro k t
    let Tk : ℝ := t₀ + (k : ℝ) * hk k
    have hkhk : (k : ℝ) * hk k ≤ γ := by
      dsimp only [hk]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith [mul_nonneg (Nat.cast_nonneg k) hγ.le, hγ]
    have hTk_mem : Tk ∈ Icc t₀ (t₀ + γ) :=
      ⟨by dsimp only [Tk]; linarith [mul_nonneg (Nat.cast_nonneg k) (hhk k).le],
        by dsimp only [Tk]; linarith⟩
    have hagree_Tk : (y_seq k).val ⟨Tk, hTk_mem⟩ = (z_seq k).val ⟨Tk, hTk_mem⟩ :=
      hiter_agree (hk k) (hhk k) k Tk hTk_mem (by dsimp only [Tk]; linarith [le_min hkhk le_rfl])
    by_cases htTk : t.val ≤ Tk
    · rw [hiter_agree (hk k) (hhk k) k t.val t.property
        (htTk.trans (by dsimp only [Tk]; linarith [le_min hkhk le_rfl])), sub_self, norm_zero]
      positivity
    · push Not at htTk
      have hrp : (t.val - Tk) ^ m ≤ (hk k) ^ m := by
        refine Real.rpow_le_rpow (sub_nonneg.mpr htTk.le) ?_ hm0.le
        have hsum : (k : ℝ) * hk k + hk k = γ := by
          dsimp only [hk]; field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
        dsimp only [Tk]; linarith [t.property.2]
      have hstep_Tk : ∀ w : S, ‖(tonelliOp (hk k) (hhk k) w).val t -
          (tonelliOp (hk k) (hhk k) w).val ⟨Tk, hTk_mem⟩‖ ≤
              2 * N * (hk k) ^ m / Real.Gamma (m + 1) :=
        fun w ↦ (htonelli_inc (hk k) (hhk k) w ⟨Tk, hTk_mem⟩ t htTk.le).trans (by gcongr)
      have hy_inc : ‖(y_seq k).val t - (y_seq k).val ⟨Tk, hTk_mem⟩‖ ≤
          2 * N * (hk k) ^ m / Real.Gamma (m + 1) := by
        have h1 : (y_seq k).val = (tonelliOp (hk k) (hhk k) (z_seq k)).val := by
          dsimp only [y_seq, z_seq]; rw [Function.iterate_succ_apply']
        rw [h1]; exact hstep_Tk (z_seq k)
      have hz_inc : ‖(z_seq k).val t - (z_seq k).val ⟨Tk, hTk_mem⟩‖ ≤
          2 * N * (hk k) ^ m / Real.Gamma (m + 1) := by
        cases k with
        | zero => change ‖x₀ - x₀‖ ≤ _; rw [sub_self, norm_zero]; positivity
        | succ j =>
          have h1 : (z_seq (j + 1)).val = (tonelliOp (hk (j + 1)) (hhk (j + 1))
              ((tonelliOp (hk (j + 1)) (hhk (j + 1)))^[j] φ₀)).val := by
            dsimp only [z_seq]; rw [Function.iterate_succ_apply']
          rw [h1]; exact hstep_Tk _
      rw [show (y_seq k).val t - (z_seq k).val t = ((y_seq k).val t - (y_seq k).val ⟨Tk, hTk_mem⟩) -
        ((z_seq k).val t - (z_seq k).val ⟨Tk, hTk_mem⟩) by rw [hagree_Tk]; abel]
      exact (norm_sub_le _ _).trans (by
        linarith [add_le_add hy_inc hz_inc, show 4 * N * (hk k) ^ m / Real.Gamma (m + 1) =
          2 * N * (hk k) ^ m / Real.Gamma (m + 1) +
            2 * N * (hk k) ^ m / Real.Gamma (m + 1) by ring])
  have hequi : Equicontinuous
      (fun x : range (fun k : ℕ ↦ (y_seq k).val) ↦ (x.val : Icc t₀ (t₀ + γ) → E)) := by
    intro t₁; rw [Metric.equicontinuousAt_iff]; intro ε hε
    let δ : ℝ := ((ε / 2) * Real.Gamma (m + 1) / (2 * N)) ^ (1 / m)
    have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨δ, hδ, fun t₂ ht₂ ⟨_, k, rfl⟩ ↦ ?_⟩
    rw [dist_eq_norm]
    have hdist : |t₁.val - t₂.val| < δ := by
      rw [dist_comm] at ht₂; simpa [Subtype.dist_eq, Real.dist_eq] using ht₂
    have hrp : |t₁.val - t₂.val| ^ m ≤ δ ^ m := Real.rpow_le_rpow (abs_nonneg _) hdist.le hm0.le
    have hinc : ‖(y_seq k).val t₁ - (y_seq k).val t₂‖ ≤
        2 * N * |t₁.val - t₂.val| ^ m / Real.Gamma (m + 1) := by
      have hyk : (y_seq k).val = (tonelliOp (hk k) (hhk k) (z_seq k)).val := by
        dsimp only [y_seq, z_seq]; rw [Function.iterate_succ_apply']
      rw [hyk]
      rcases le_total t₂.val t₁.val with h21 | h12
      · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
        exact htonelli_inc (hk k) (hhk k) (z_seq k) t₂ t₁ h21
      · rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub, norm_sub_rev]
        exact htonelli_inc (hk k) (hhk k) (z_seq k) t₁ t₂ h12
    calc ‖(y_seq k).val t₁ - (y_seq k).val t₂‖
        ≤ 2 * N * |t₁.val - t₂.val| ^ m / Real.Gamma (m + 1) := hinc
      _ ≤ 2 * N * δ ^ m / Real.Gamma (m + 1) := by gcongr
      _ = 2 * N * ((ε / 2) * Real.Gamma (m + 1) / (2 * N)) / Real.Gamma (m + 1) := by
            dsimp only [δ]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one]
      _ = ε / 2 := by field_simp [hN.ne', hG1.ne']
      _ < ε := half_lt_self hε
  have hcomp_cl : IsCompact (closure (range fun k : ℕ ↦ (y_seq k).val)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall x₀ b)
      (ProperSpace.isCompact_closedBall x₀ b) (range fun k : ℕ ↦ (y_seq k).val)
      (by rintro _ t ⟨k, rfl⟩; exact (y_seq k).property t) hequi
  obtain ⟨x_bcf, hx_cl, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_cl.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  let x_sol : S := ⟨x_bcf, (isClosed_closedBall_bcf x₀ b).closure_subset_iff.mpr
    (range_subset_iff.mpr fun k ↦ (y_seq k).property) hx_cl⟩
  let x : ℝ → E := extendBCF htγ x_bcf
  have heval_cont : ∀ u : Icc t₀ (t₀ + γ),
      Continuous (fun f : BoundedContinuousFunction (Icc t₀ (t₀ + γ)) E ↦ f u) := fun u ↦
    Metric.continuous_iff.mpr fun f ε hε ↦
      ⟨ε, hε, fun g hg ↦ (BoundedContinuousFunction.dist_coe_le_dist u).trans_lt hg⟩
  have hhk_tendsto : Tendsto (fun n : ℕ ↦ (hk (φ n)) ^ m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ hk (φ n)) atTop (𝓝 0) := by
      simpa [hk] using tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    simpa [Real.zero_rpow hm0.ne'] using h1.rpow_const (Or.inr hm0.le)
  have hz_tendsto : ∀ s ∈ Icc t₀ (t₀ + γ),
      Tendsto (fun n : ℕ ↦ extendBCF htγ (z_seq (φ n)).val s) atTop (𝓝 (x s)) := by
    intro s hs
    have hy_pt : Tendsto (fun n : ℕ ↦ (y_seq (φ n)).val ⟨s, hs⟩) atTop (𝓝 (x s)) := by
      dsimp only [x]; rw [extendBCF_eq_of_mem htγ x_bcf hs]
      exact ((heval_cont ⟨s, hs⟩).tendsto x_bcf).comp hφ_lim
    have hdiff0 :
        Tendsto (fun n : ℕ ↦ (z_seq (φ n)).val ⟨s, hs⟩ -
            (y_seq (φ n)).val ⟨s, hs⟩) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (hhk_tendsto.const_mul (4 * N)).div_const (Real.Gamma (m + 1)))
      rw [norm_sub_rev]; exact hzy_diff (φ n) ⟨s, hs⟩
    have hsum : Tendsto (fun n : ℕ ↦ (z_seq (φ n)).val ⟨s, hs⟩) atTop (𝓝 (x s)) := by
      simpa only [add_sub_cancel, add_zero] using hy_pt.add hdiff0
    exact hsum.congr fun n ↦ (extendBCF_eq_of_mem htγ _ hs).symm
  have hvolt : ∀ t ∈ Icc t₀ (t₀ + γ),
      x t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (x s)) t := by
    intro t ht
    have hy_t : Tendsto (fun n : ℕ ↦ (y_seq (φ n)).val ⟨t, ht⟩) atTop (𝓝 (x t)) := by
      dsimp only [x]; rw [extendBCF_eq_of_mem htγ x_bcf ht]
      exact ((heval_cont ⟨t, ht⟩).tendsto x_bcf).comp hφ_lim
    rcases ht.1.eq_or_lt with rfl | ht₀_lt
    · rw [riemannLiouvilleIntegral_same, add_zero]
      have hy0 : ∀ n : ℕ, (y_seq (φ n)).val ⟨t₀, ht⟩ = x₀ := fun n ↦ by
        dsimp only [y_seq]; rw [Function.iterate_succ_apply']
        change x₀ + riemannLiouvilleIntegral m t₀ _ (max t₀ (t₀ - hk (φ n))) = x₀
        rw [max_eq_left (by linarith [hhk (φ n)]), riemannLiouvilleIntegral_same, add_zero]
      exact tendsto_nhds_unique hy_t (by simp [hy0])
    · have happrox : Tendsto (fun n : ℕ ↦ x₀ + riemannLiouvilleIntegral m t₀
          (fun s ↦ F s (extendBCF htγ (z_seq (φ n)).val s)) t) atTop (𝓝 (x t)) := by
        have hrem : Tendsto (fun n : ℕ ↦ (x₀ + riemannLiouvilleIntegral m t₀
            (fun s ↦ F s (extendBCF htγ (z_seq (φ n)).val s)) t) - (y_seq (φ n)).val ⟨t, ht⟩)
            atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (by simpa using (hhk_tendsto.const_mul (2 * N)).div_const (Real.Gamma (m + 1)))
          have hyn : (y_seq (φ n)).val ⟨t, ht⟩ = x₀ + riemannLiouvilleIntegral m t₀
              (fun s ↦ F s (extendBCF htγ (z_seq (φ n)).val s)) (max t₀ (t - hk (φ n))) := by
            dsimp only [y_seq, z_seq]; rw [Function.iterate_succ_apply']; rfl
          rw [hyn, add_sub_add_left_eq_sub]
          have hle_t : max t₀ (t - hk (φ n)) ≤ t := max_le ht.1 (by linarith [hhk (φ n)])
          have hrp : (t - max t₀ (t - hk (φ n))) ^ m ≤ (hk (φ n)) ^ m := by
            refine Real.rpow_le_rpow (sub_nonneg.mpr hle_t) ?_ hm0.le
            rcases le_total (t - hk (φ n)) t₀ with h1 | h1
            · rw [max_eq_left h1]; linarith
            · rw [max_eq_right h1]; linarith
          exact (norm_riemannLiouvilleIntegral_sub_le hm0 hm1 (le_max_left _ _) hle_t hN.le
            ((hFx_of (z_seq (φ n))).mono (Icc_subset_Icc_right ht.2))
            (fun s hs ↦ hF_bound s ⟨hs.1, by linarith [hs.2, ht.2, hγ_a]⟩
              (extendBCF htγ (z_seq (φ n)).val s)
              (hx_ball_of (z_seq (φ n)) s ⟨hs.1, hs.2.trans ht.2⟩))).trans (by gcongr)
        simpa [add_sub_cancel] using hy_t.add hrem
      have hdom_int : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (m - 1) / Real.Gamma m) * N)
          (Ioo t₀ t) := by
        simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul] using
          ContinuousOn.riemannLiouvilleIntegrable hm0
            (continuousOn_const (c := N) : ContinuousOn (fun _ : ℝ ↦ N) (Icc t₀ t))
      have hrl_lim : Tendsto (fun n : ℕ ↦ riemannLiouvilleIntegral m t₀
            (fun s ↦ F s (extendBCF htγ (z_seq (φ n)).val s)) t) atTop
          (𝓝 (riemannLiouvilleIntegral m t₀ (fun s ↦ F s (x s)) t)) := by
        rw [riemannLiouvilleIntegral_def]
        refine tendsto_integral_of_dominated_convergence
          (fun s : ℝ ↦ ((t - s) ^ (m - 1) / Real.Gamma m) * N)
          (fun n ↦ (riemannLiouvilleIntegrable_iff.mp
            (ContinuousOn.riemannLiouvilleIntegrable hm0
              ((hFx_of (z_seq (φ n))).mono (Icc_subset_Icc_right ht.2)))).aestronglyMeasurable)
          hdom_int (fun n ↦ ?_) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hker_nn : 0 ≤ (t - s) ^ (m - 1) / Real.Gamma m :=
            div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.Gamma_pos_of_pos hm0).le
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker_nn]
          exact mul_le_mul_of_nonneg_left
            (hF_bound s ⟨hs.1.le, by linarith [hs.2, ht.2, hγ_a]⟩
              (extendBCF htγ (z_seq (φ n)).val s)
              (hx_ball_of (z_seq (φ n)) s ⟨hs.1.le, hs.2.le.trans ht.2⟩)) hker_nn
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hs_γ : s ∈ Icc t₀ (t₀ + γ) := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          refine tendsto_const_nhds.smul
            ((hF_cont.continuousWithinAt ⟨⟨hs.1.le, by linarith [hs.2, ht.2, hγ_a]⟩,
              hx_ball_of x_sol s hs_γ⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (tendsto_const_nhds.prodMk_nhds (hz_tendsto s hs_γ))
                (Eventually.of_forall fun n ↦ ⟨⟨hs.1.le, by linarith [hs.2, ht.2, hγ_a]⟩,
                  hx_ball_of (z_seq (φ n)) s hs_γ⟩)))
      exact tendsto_nhds_unique happrox (tendsto_const_nhds.add hrl_lim)
  exact ⟨x, isCaputoIVPSolOn_of_volterra hm0 hm1 htγ (hFx_of x_sol) hvolt, hx_ball_of x_sol⟩
end PeanoLocal

/-! ### 5. Time-Change Valid Cases and Counterexample -/

section TimeChange
private lemma gamma_two_eq_one : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one zero_lt_one.ne', Real.Gamma_one, mul_one]

private lemma half_series_coeff_le (n : ℕ) :
    (2 / Real.sqrt Real.pi) ^ n / (n.factorial : ℝ) ≤ 1 / Real.Gamma ((1 / 2 : ℝ) * n + 1) := by
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  induction n using Nat.twoStepInduction with
  | zero => simp [Real.Gamma_one]
  | one =>
    rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    field_simp [hpi_pos.ne']; linarith
  | more n ih _ =>
    have hG_pos : 0 < Real.Gamma ((1 / 2 : ℝ) * n + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG_step : Real.Gamma ((1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) + 1) =
        ((1 / 2 : ℝ) * n + 1) * Real.Gamma ((1 / 2 : ℝ) * n + 1) := by
      rw [show (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) + 1 = ((1 / 2 : ℝ) * n + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have hpow_step : (2 / Real.sqrt Real.pi) ^ (n + 2) =
        (2 / Real.sqrt Real.pi) ^ n * (4 / Real.pi) := by
      rw [pow_add]; congr 1
      rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt Real.pi_pos.le]
    have hfac_step : (((n + 2).factorial : ℝ)) =
        ((n + 2 : ℝ) * (n + 1 : ℝ)) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hmult : 4 / (Real.pi * ((n + 2 : ℝ) * (n + 1 : ℝ))) ≤ 1 / ((1 / 2 : ℝ) * n + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : 4 * ((1 / 2 : ℝ) * n + 1) ≤ 3 * ((n + 2 : ℝ) * (n + 1 : ℝ)) := by nlinarith
      have h2 : 3 * ((n + 2 : ℝ) * (n + 1 : ℝ)) ≤ Real.pi * ((n + 2 : ℝ) * (n + 1 : ℝ)) := by
        nlinarith
      exact h1.trans h2
    calc (2 / Real.sqrt Real.pi) ^ (n + 2) / (((n + 2).factorial : ℝ))
        = ((2 / Real.sqrt Real.pi) ^ n / (n.factorial : ℝ)) *
            (4 / (Real.pi * ((n + 2 : ℝ) * (n + 1 : ℝ)))) := by
          rw [hpow_step, hfac_step]; field_simp [hpi_pos.ne']
      _ ≤ (1 / Real.Gamma ((1 / 2 : ℝ) * n + 1)) * (1 / ((1 / 2 : ℝ) * n + 1)) :=
          mul_le_mul ih hmult (by positivity) (by positivity)
      _ = 1 / Real.Gamma ((1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) + 1) := by
          rw [hG_step]; field_simp [hG_pos.ne']

private lemma exp_two_div_sqrt_pi_lt_mittagLefflerOne_half {z : ℝ} (hz : 0 < z) :
    Real.exp (2 * z / Real.sqrt Real.pi) < Real.mittagLefflerOne (1 / 2) z := by
  have hexp_sum : HasSum (fun n : ℕ ↦ (2 * z / Real.sqrt Real.pi) ^ n / (n.factorial : ℝ))
      (Real.exp (2 * z / Real.sqrt Real.pi)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_div_hasSum_exp (2 * z / Real.sqrt Real.pi)
  have hml_sum : HasSum (fun n : ℕ ↦ z ^ n / Real.Gamma ((1 / 2 : ℝ) * n + 1))
      (Real.mittagLefflerOne (1 / 2) z) := by
    rw [Real.mittagLefflerOne_def]
    exact Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) 1 z
  rw [← hexp_sum.tsum_eq, ← hml_sum.tsum_eq]
  refine hexp_sum.summable.tsum_lt_tsum (fun n ↦ ?_) (i := 2) ?_ hml_sum.summable
  · have hl : (2 * z / Real.sqrt Real.pi) ^ n / (n.factorial : ℝ) =
        ((2 / Real.sqrt Real.pi) ^ n / (n.factorial : ℝ)) * z ^ n := by
      rw [show 2 * z / Real.sqrt Real.pi = (2 / Real.sqrt Real.pi) * z by ring, mul_pow]; ring
    rw [hl, show z ^ n / Real.Gamma ((1 / 2 : ℝ) * n + 1) =
      (1 / Real.Gamma ((1 / 2 : ℝ) * n + 1)) * z ^ n by ring]
    exact mul_le_mul_of_nonneg_right (half_series_coeff_le n) (pow_nonneg hz.le n)
  · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [show (2 * z / Real.sqrt Real.pi) ^ 2 / ((2 : ℕ).factorial : ℝ) = (2 / Real.pi) * z ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num [Nat.factorial]; ring,
      show z ^ 2 / Real.Gamma ((1 / 2 : ℝ) * (2 : ℕ) + 1) = z ^ 2 by
        rw [show (1 / 2 : ℝ) * (2 : ℕ) + 1 = 2 by norm_num, gamma_two_eq_one, div_one]]
    have h2pi : 2 / Real.pi < 1 := by rw [div_lt_one Real.pi_pos]; linarith
    nlinarith [pow_pos hz 2]

/-- **Exact time-change invariance at order $m = 1$**: if $x_*$ solves $x_*'(t) = f(x_*(t))$,
$x_*(0) = x_0$ on $[0, \infty)$, then $t \mapsto x_*(t / \Gamma(2))$ coincides with $x_*$ and
solves `ODE.IsCaputoIVPSolIci 1`. -/
theorem isCaputoIVPSolIci_timeChange_of_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {x₀ : E} {x_star : ℝ → E}
    (hsol : IsCaputoIVPSolIci 1 (fun _ x ↦ f x) 0 x₀ x_star) :
    IsCaputoIVPSolIci 1 (fun _ x ↦ f x) 0 x₀ (fun t ↦ x_star (t / Real.Gamma 2)) := by
  have heq : (fun t ↦ x_star (t / Real.Gamma 2)) = x_star := by
    funext t; rw [gamma_two_eq_one, div_one]
  rwa [heq]

/-- **Exact time-change invariance for constant vector fields**: on a real Banach space $E$, for
$0 < m \le 1$ and $c, x_0 \in E$, $t \mapsto x_*(t^m / \Gamma(m + 1))$ of $x_*(s) = x_0 + s \cdot c$
solves the Caputo IVP of order $m$ with constant vector field $c$ on $[0, \infty)$. -/
theorem isCaputoIVPSolIci_timeChange_of_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (c x₀ : E) :
    IsCaputoIVPSolIci m (fun _ _ ↦ c) 0 x₀
      (fun t ↦ (fun s ↦ x₀ + s • c) (t ^ m / Real.Gamma (m + 1))) := by
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hcont : ContinuousOn (fun t : ℝ ↦ x₀ + (t ^ m / Real.Gamma (m + 1)) • c) (Ici 0) :=
    continuousOn_const.add (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hm0.le).div_const _).smul
      continuousOn_const)
  refine ⟨hcont, by simp [Real.zero_rpow hm0.ne'], fun t (ht : 0 < t) ↦ ?_⟩
  dsimp only; have hcap_rpow := hasCaputoDerivAt_sub_rpow_self hm0 hm1 ht
  by_cases hm_eq : m = 1
  · subst hm_eq; rw [hasCaputoDerivAt_one_iff]
    simpa [show (1 : ℝ) + 1 = 2 by norm_num, gamma_two_eq_one] using
      ((hasDerivAt_id t).smul_const c).const_add x₀
  · rw [hasCaputoDerivAt_of_ne_one_iff hm_eq]
    have h1m : 0 < 1 - m := sub_pos.mpr (lt_of_le_of_ne hm1 hm_eq)
    have h_eq_fn : riemannLiouvilleIntegral (1 - m) 0
        (fun s ↦ (x₀ + (s ^ m / Real.Gamma (m + 1)) • c) -
          (x₀ + (0 ^ m / Real.Gamma (m + 1)) • c)) =
        fun y ↦ ((Real.Gamma (m + 1))⁻¹ *
          riemannLiouvilleIntegral (1 - m) 0 (fun s ↦ (s - 0) ^ m) y) • c := by
      ext y; simp only [Real.zero_rpow hm0.ne', zero_div, zero_smul, add_zero]
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, mul_smul,
        ← integral_smul_const (𝕜 := ℝ) (E := E), ← integral_smul]
      refine setIntegral_congr_fun (measurableSet_Ioo (a := (0 : ℝ)) (b := y)) fun s _ ↦ ?_
      simp only [add_sub_cancel_left, sub_zero, div_eq_inv_mul, smul_eq_mul, smul_smul]; ring_nf
    rw [h_eq_fn]
    have hd_rpow : HasDerivAt (riemannLiouvilleIntegral (1 - m) 0 (fun s ↦ (s - 0) ^ m))
        (Real.Gamma (m + 1)) t := by
      have hcap' := (hasCaputoDerivAt_of_ne_one_iff hm_eq).mp hcap_rpow
      rwa [show (fun s : ℝ ↦ (s - 0) ^ m - (0 - 0) ^ m) = fun s ↦ (s - 0) ^ m by
        ext s; simp only [sub_self, Real.zero_rpow hm0.ne', sub_zero]] at hcap'
    have hd_final := (hd_rpow.const_mul (Real.Gamma (m + 1))⁻¹).smul_const c
    rwa [inv_mul_cancel₀ hG1.ne', one_smul] at hd_final

/-- **Counterexample to naive nonlinear time-change**: for $E = \mathbb{R}$, $m = 1/2$, $f(x) = x$,
and $x_0 = 1$, $\tilde{x}(t) = \exp(2\sqrt{t}/\sqrt{\pi}) < E_{1/2}(\sqrt{t})$ for all $t > 0$
and fails to solve `ODE.IsCaputoIVPSolOn (1 / 2) (fun _ y ↦ y) 0 T 1` for every $T > 0$. -/
theorem not_isCaputoIVPSolOn_timeChange_exp_half {T : ℝ} (hT : 0 < T) :
    ¬ IsCaputoIVPSolOn (1 / 2) (fun _ y ↦ y) 0 T 1
        (fun t ↦ Real.exp (2 * Real.sqrt t / Real.sqrt Real.pi)) := by
  intro hsol
  have hsol' : IsCaputoIVPSolOn (1 / 2) (fun _ y ↦ -(-1 : ℝ) * y + 0) 0 T 1
      (fun t ↦ Real.exp (2 * Real.sqrt t / Real.sqrt Real.pi)) := by simpa using hsol
  have heq := (caputo_affine_sol_eq (m := 1 / 2) (t₀ := 0) (T := T) (lam := -1) (μ := 0)
    (u₀ := 1) (by norm_num) (by norm_num) hT.le (by norm_num)).mp hsol' T ⟨hT.le, le_rfl⟩
  simp only [sub_zero, zero_div, one_mul, add_zero, neg_neg] at heq
  rw [← Real.sqrt_eq_rpow] at heq
  exact (exp_two_div_sqrt_pi_lt_mittagLefflerOne_half (Real.sqrt_pos.mpr hT)).ne heq
end TimeChange

end PaperLib.ODE
