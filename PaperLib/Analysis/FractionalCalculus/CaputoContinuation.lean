module

public import PaperLib.Analysis.FractionalCalculus.CaputoODE

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local Picard–Lindelöf Existence and Dissipative Global Continuation for Caputo ODEs

Establishes contraction-mapping local existence and global continuation on $[a, \infty)$ for
autonomous Caputo fractional differential equations $({}^C D_{a^+}^\alpha x)(t) = f(x(t))$,
$x(a) = x_0$, of order $0 < \alpha < 1$:

1. **Local Picard–Lindelöf existence (`ODE.exists_localVolterraCaputoSolution_Icc`,
   `ODE.exists_localCaputoSolution_Icc`)**: via the Banach fixed-point theorem on
   $C([a, T_1], \overline{B}(x_0, r))$ for $M(T_1 - a)^\alpha / \Gamma(\alpha + 1) \le r$ and
   $L(T_1 - a)^\alpha / \Gamma(\alpha + 1) < 1$.
2. **Global existence and uniqueness under a priori bounds
   (`ODE.existsUnique_volterraCaputoSolution_Icc_of_bound`,
   `ODE.existsUnique_globalVolterraCaputoSolution_of_dissipative_bound`,
   `ODE.existsUnique_globalCaputoSolution_of_dissipative_bound`)**: uniform-step tail-shifted
   Volterra continuation across arbitrary compact horizons $[a, T]$ and diagonal assembly onto
   $[a, \infty)$ whenever solutions admit a monotone a priori norm bound.

## Main declarations

* `ODE.exists_localVolterraCaputoSolution_Icc`,
  `ODE.exists_localCaputoSolution_Icc`,
  `ODE.existsUnique_volterraCaputoSolution_Icc_of_bound`,
  `ODE.existsUnique_globalVolterraCaputoSolution_of_dissipative_bound`,
  `ODE.existsUnique_globalCaputoSolution_of_dissipative_bound`.

## References

* Yuncheng You, *Robust Synchronization of Time-Fractional Memristive Hopfield Neural Networks*,
  arXiv:2510.20949 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace ODE

section LocalAndGlobalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ae_eq_Ioo_split_local {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    (Ioo a b : Set ℝ) =ᵐ[volume] Ioo a c ∪ Ioo c b := by
  refine (ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo_right hcb.le)
    (Ioo_subset_Ioo_left hac.le)), measure_empty], measure_mono_null (fun u ⟨hu, hnot⟩ ↦ ?_)
    (measure_singleton c)⟩).symm
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · exact hnot.1.elim (not_lt_of_ge · hu.1) (not_lt_of_ge · h)
  · exact hnot.2.elim (not_lt_of_ge · h) (not_lt_of_ge · hu.2)

private lemma riemannLiouvilleIntegral_self_eq_zero (α a : ℝ) (f : ℝ → E) :
    riemannLiouvilleIntegral α a f a = 0 := by
  rw [riemannLiouvilleIntegral_def, Ioo_self, setIntegral_empty]

private lemma continuousOn_riemannLiouvilleIntegral_Icc {α a b : ℝ} {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (riemannLiouvilleIntegral α a g) (Icc a b) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.norm
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM : ∀ t ∈ Icc a b, ‖g t‖ ≤ M := fun t ht ↦ by
    have h1 : ‖g t‖ ≤ M₀ := by simpa only [Real.norm_eq_abs, abs_norm] using hM₀ t ht
    exact h1.trans (le_max_left M₀ 0)
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let C : ℝ := 2 * M / Real.Gamma (α + 1) + 1
  have hC_pos : 0 < C := by positivity
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  refine ⟨(ε / 2 / C) ^ (1 / α), Real.rpow_pos_of_pos (div_pos (half_pos hε) hC_pos) _,
    fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have habs_le : |t - t₀| ≤ (ε / 2 / C) ^ (1 / α) := hdist.le
  have hrp : |t - t₀| ^ α ≤ ε / 2 / C := by
    calc |t - t₀| ^ α ≤ ((ε / 2 / C) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) habs_le hα0.le
      _ = ε / 2 / C := by
          rw [← Real.rpow_mul (div_nonneg (half_pos hε).le hC_pos.le),
            one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hbound : ‖riemannLiouvilleIntegral α a g t - riemannLiouvilleIntegral α a g t₀‖ ≤
      (2 * M / Real.Gamma (α + 1)) * |t - t₀| ^ α := by
    rcases le_total t₀ t with h12 | h21
    · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
      exact norm_riemannLiouvilleIntegral_sub_le_holder hα0 hα1 hg hM_nn hM ht₀.1 h12 ht.2
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact norm_riemannLiouvilleIntegral_sub_le_holder hα0 hα1 hg hM_nn hM ht.1 h21 ht₀.2
  rw [dist_eq_norm]
  calc ‖riemannLiouvilleIntegral α a g t - riemannLiouvilleIntegral α a g t₀‖
      ≤ (2 * M / Real.Gamma (α + 1)) * |t - t₀| ^ α := hbound
    _ ≤ C * (ε / 2 / C) := mul_le_mul (by dsimp [C]; linarith) hrp
        (Real.rpow_nonneg (abs_nonneg _) _) hC_pos.le
    _ < ε := by rw [mul_div_cancel₀ _ hC_pos.ne']; linarith

private lemma exists_stepVolterraCaputoSolution_Icc [CompleteSpace E] {α a c d r L M_hist M : ℝ}
    {g_hist : ℝ → E} {f : E → E} {x₀ : E}
    (hα0 : 0 < α) (hα1 : α < 1) (hac : a ≤ c) (hcd : c < d)
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hM_hist : 0 ≤ M_hist) (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g_hist (Icc a c)) (hg_bound : ∀ s ∈ Icc a c, ‖g_hist s‖ ≤ M_hist)
    (hf_lip : LipschitzOnWith (Real.toNNReal L) f
      (Metric.closedBall (x₀ + riemannLiouvilleIntegral α a g_hist c) r))
    (hf_bound : ∀ z ∈ Metric.closedBall (x₀ + riemannLiouvilleIntegral α a g_hist c) r,
      ‖f z‖ ≤ M)
    (h_rad : (3 * M_hist + M) * (d - c) ^ α / Real.Gamma (α + 1) ≤ r)
    (h_contr : L * (d - c) ^ α / Real.Gamma (α + 1) < 1) :
    ∃ y : ℝ → E, ContinuousOn y (Icc c d) ∧
      (∀ t : ℝ, y t ∈ Metric.closedBall (x₀ + riemannLiouvilleIntegral α a g_hist c) r) ∧
      ∀ t ∈ Icc c d, y t =
        x₀ + (∫ s in Ioo a c, ((t - s) ^ (α - 1) / Real.Gamma α) • g_hist s) +
          riemannLiouvilleIntegral α c (f ∘ y) t := by
  let x_c : E := x₀ + riemannLiouvilleIntegral α a g_hist c
  let I := Icc c d
  let clamp : ℝ → I := fun t ↦
    ⟨min (max t c) d, ⟨le_min (le_max_right t c) hcd.le, min_le_right _ _⟩⟩
  have hclamp_cont : Continuous clamp := by fun_prop
  have hclamp_eq : ∀ t ∈ Icc c d, (clamp t : ℝ) = t := fun t ht ↦ by
    dsimp [clamp]; rw [max_eq_left ht.1, min_eq_left ht.2]
  let S : Set C(I, E) := {u | ∀ t : I, u t ∈ Metric.closedBall x_c r}
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ t : I, (fun u : C(I, E) ↦ u t) ⁻¹' Metric.closedBall x_c r by ext u; simp [S]]
    exact isClosed_iInter fun t ↦ Metric.isClosed_closedBall.preimage (continuous_eval_const t)
  have hS_comp : CompleteSpace S := hS_closed.completeSpace_coe
  let g_ext : ℝ → E := fun s ↦ g_hist (min s c)
  have hg_ext_cont : ContinuousOn g_ext (Icc a d) :=
    hg_cont.comp (continuous_id.min continuous_const).continuousOn fun s hs ↦
      ⟨le_min hs.1 hac, min_le_right s c⟩
  have hg_ext_bound : ∀ s ∈ Icc a d, ‖g_ext s‖ ≤ M_hist := fun s hs ↦
    hg_bound _ ⟨le_min hs.1 hac, min_le_right s c⟩
  have hg_ext_c : riemannLiouvilleIntegral α a g_ext c = riemannLiouvilleIntegral α a g_hist c :=
    riemannLiouvilleIntegral_congr fun s hs ↦ by dsimp [g_ext]; rw [min_eq_left hs.2.le]
  let hist : ℝ → E := fun t ↦
    riemannLiouvilleIntegral α a g_ext t - riemannLiouvilleIntegral α c g_ext t
  have hhist_cont : ContinuousOn hist (Icc c d) :=
    ((continuousOn_riemannLiouvilleIntegral_Icc hα0 hα1 hg_ext_cont).mono
      (Icc_subset_Icc_left hac)).sub
      (continuousOn_riemannLiouvilleIntegral_Icc hα0 hα1
        (hg_ext_cont.mono (Icc_subset_Icc_left hac)))
  have hhist_eq : ∀ t ∈ Icc c d,
      hist t = ∫ s in Ioo a c, ((t - s) ^ (α - 1) / Real.Gamma α) • g_hist s := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hct
    · dsimp [hist]
      rw [riemannLiouvilleIntegral_self_eq_zero, sub_zero, hg_ext_c, riemannLiouvilleIntegral_def]
    · rcases eq_or_lt_of_le hac with rfl | hac_lt
      · dsimp [hist]; rw [sub_self, Ioo_self, setIntegral_empty]
      · dsimp [hist]; rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
          setIntegral_congr_set (ae_eq_Ioo_split_local hac_lt hct)]
        have hfull := (hg_ext_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
        rw [setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
          measurableSet_Ioo (hfull.mono_set (Ioo_subset_Ioo_right hct.le))
          (hfull.mono_set (Ioo_subset_Ioo_left hac_lt.le)), add_sub_cancel_right]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp [g_ext]; rw [min_eq_left hs.2.le]
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hhist_diff : ∀ t ∈ Icc c d,
      ‖hist t - riemannLiouvilleIntegral α a g_hist c‖ ≤
        3 * M_hist * (d - c) ^ α / Real.Gamma (α + 1) := by
    intro t ht
    have h1 := norm_riemannLiouvilleIntegral_sub_le_holder hα0 hα1 hg_ext_cont hM_hist
      hg_ext_bound hac ht.1 ht.2
    have h2 : ‖riemannLiouvilleIntegral α c g_ext t‖ ≤
        M_hist * (t - c) ^ α / Real.Gamma (α + 1) :=
      norm_riemannLiouvilleIntegral_le hα0 ht.1 fun s hs ↦
        hg_ext_bound s ⟨hac.trans hs.1.le, hs.2.le.trans ht.2⟩
    have hrp : (t - c) ^ α ≤ (d - c) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 c) hα0.le
    have hsub : hist t - riemannLiouvilleIntegral α a g_hist c =
        (riemannLiouvilleIntegral α a g_ext t - riemannLiouvilleIntegral α a g_ext c) -
          riemannLiouvilleIntegral α c g_ext t := by
      dsimp [hist]; rw [hg_ext_c]; abel_nf
    rw [hsub]
    calc ‖(riemannLiouvilleIntegral α a g_ext t - riemannLiouvilleIntegral α a g_ext c) -
            riemannLiouvilleIntegral α c g_ext t‖
        ≤ ‖riemannLiouvilleIntegral α a g_ext t - riemannLiouvilleIntegral α a g_ext c‖ +
            ‖riemannLiouvilleIntegral α c g_ext t‖ := norm_sub_le _ _
      _ ≤ (2 * M_hist / Real.Gamma (α + 1)) * (t - c) ^ α +
            M_hist * (t - c) ^ α / Real.Gamma (α + 1) := add_le_add h1 h2
      _ = (3 * M_hist / Real.Gamma (α + 1)) * (t - c) ^ α := by ring
      _ ≤ (3 * M_hist / Real.Gamma (α + 1)) * (d - c) ^ α :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
      _ = 3 * M_hist * (d - c) ^ α / Real.Gamma (α + 1) := by ring
  let Φ_fun : S → C(I, E) := fun u ↦
    ⟨fun t ↦ x₀ + hist t.val + riemannLiouvilleIntegral α c (fun s ↦ f (u.val (clamp s))) t.val, by
      have hfu : Continuous (fun s ↦ f (u.val (clamp s))) :=
        hf_lip.continuousOn.comp_continuous
            (u.val.continuous.comp hclamp_cont) fun s ↦ u.property (clamp s)
      exact (continuousOn_const.add hhist_cont).comp_continuous continuous_subtypeVal
        (fun t ↦ t.property) |>.add
          ((continuousOn_riemannLiouvilleIntegral_Icc hα0 hα1
            hfu.continuousOn).comp_continuous continuous_subtypeVal fun t ↦ t.property)⟩
  let Φ : S → S := fun u ↦ ⟨Φ_fun u, fun t ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : Φ_fun u t - x_c =
        (hist t.val - riemannLiouvilleIntegral α a g_hist c) +
          riemannLiouvilleIntegral α c (fun s ↦ f (u.val (clamp s))) t.val := by
      dsimp [Φ_fun, x_c]; abel_nf
    have hint2 : ‖riemannLiouvilleIntegral α c (fun s ↦ f (u.val (clamp s))) t.val‖ ≤
        M * (d - c) ^ α / Real.Gamma (α + 1) := by
      refine (norm_riemannLiouvilleIntegral_le hα0 t.property.1 fun s _ ↦
        hf_bound _ (u.property (clamp s))).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr t.property.1)
            (sub_le_sub_right t.property.2 c) hα0.le) hM) hGα1.le
    rw [hdiff]
    calc ‖(hist t.val - riemannLiouvilleIntegral α a g_hist c) +
            riemannLiouvilleIntegral α c (fun s ↦ f (u.val (clamp s))) t.val‖
        ≤ ‖hist t.val - riemannLiouvilleIntegral α a g_hist c‖ +
            ‖riemannLiouvilleIntegral α c (fun s ↦ f (u.val (clamp s))) t.val‖ := norm_add_le _ _
      _ ≤ 3 * M_hist * (d - c) ^ α / Real.Gamma (α + 1) +
            M * (d - c) ^ α / Real.Gamma (α + 1) := add_le_add (hhist_diff t.val t.property) hint2
      _ = (3 * M_hist + M) * (d - c) ^ α / Real.Gamma (α + 1) := by ring
      _ ≤ r := h_rad⟩
  let K : ℝ≥0 := Real.toNNReal (L * (d - c) ^ α / Real.Gamma (α + 1))
  have hK : K < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]; exact h_contr
  have hΦ_contr : ContractingWith K Φ := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    refine (ContinuousMap.dist_le (mul_nonneg K.val_nonneg dist_nonneg)).mpr fun t ↦ ?_
    rw [dist_eq_norm]
    have hsub : Φ_fun u t - Φ_fun v t =
        riemannLiouvilleIntegral α c (fun s ↦ f (u.val (clamp s)) - f (v.val (clamp s))) t.val := by
      have hf_u : RiemannLiouvilleIntegrable α c (fun s ↦ f (u.val (clamp s))) t.val :=
        ((hf_lip.continuousOn.comp_continuous (u.val.continuous.comp hclamp_cont)
          fun s ↦ u.property (clamp s)).continuousOn).riemannLiouvilleIntegrable hα0
      have hf_v : RiemannLiouvilleIntegrable α c (fun s ↦ f (v.val (clamp s))) t.val :=
        ((hf_lip.continuousOn.comp_continuous (v.val.continuous.comp hclamp_cont)
          fun s ↦ v.property (clamp s)).continuousOn).riemannLiouvilleIntegrable hα0
      dsimp [Φ_fun]
      rw [add_sub_add_left_eq_sub, ← riemannLiouvilleIntegral_sub hf_u hf_v]
      rfl
    rw [hsub]
    have hb : ∀ s ∈ Ioo c t.val, ‖f (u.val (clamp s)) - f (v.val (clamp s))‖ ≤ L * dist u v := by
      intro s _
      have hl := hf_lip.dist_le_mul (u.val (clamp s)) (u.property (clamp s)) (v.val (clamp s))
          (v.property (clamp s))
      rw [dist_eq_norm, Real.coe_toNNReal _ hL] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (clamp s)) hL)
    refine (norm_riemannLiouvilleIntegral_le hα0 t.property.1 hb).trans ?_
    have hrp : (t.val - c) ^ α ≤ (d - c) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr t.property.1) (sub_le_sub_right t.property.2 c) hα0.le
    calc L * dist u v * (t.val - c) ^ α / Real.Gamma (α + 1)
        ≤ L * dist u v * (d - c) ^ α / Real.Gamma (α + 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrp (mul_nonneg hL dist_nonneg)) hGα1.le
      _ = (L * (d - c) ^ α / Real.Gamma (α + 1)) * dist u v := by ring
      _ = (K : ℝ) * dist u v := by rw [Real.coe_toNNReal _ (by positivity)]
  let u₀ : S := ⟨ContinuousMap.const I x_c, fun _ ↦ Metric.mem_closedBall_self hr⟩
  obtain ⟨u, hu_fix, _⟩ := hΦ_contr.exists_fixedPoint u₀ (edist_ne_top _ _)
  let y : ℝ → E := fun t ↦ u.val (clamp t)
  refine ⟨y, u.val.continuous.comp_continuousOn hclamp_cont.continuousOn, fun t ↦ u.property
      (clamp t),
    fun t ht ↦ ?_⟩
  have h1 : y t = Φ_fun u ⟨t, ht⟩ := by
    have hcl : clamp t = ⟨t, ht⟩ := Subtype.ext (hclamp_eq t ht)
    dsimp [y]
    rw [hcl]
    exact congrArg (fun v : S ↦ v.val ⟨t, ht⟩) hu_fix.symm
  rw [h1]
  dsimp [Φ_fun]
  rw [hhist_eq t ht]; rfl

/-- **Local Picard–Lindelöf existence (Volterra formulation)** on $[a, T_1]$ for $0 < \alpha < 1$
when $f$ is Lipschitz with constant $L$ and bounded by $M$ on $\overline{B}(x_0, r)$, with
$M(T_1 - a)^\alpha / \Gamma(\alpha + 1) \le r$ and $L(T_1 - a)^\alpha / \Gamma(\alpha + 1) < 1$. -/
theorem exists_localVolterraCaputoSolution_Icc [CompleteSpace E] {α a T₁ r L M : ℝ}
    {f : E → E} {x₀ : E} (hα0 : 0 < α) (hα1 : α < 1) (haT₁ : a < T₁)
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf_lip : LipschitzOnWith (Real.toNNReal L) f (Metric.closedBall x₀ r))
    (hf_bound : ∀ z ∈ Metric.closedBall x₀ r, ‖f z‖ ≤ M)
    (h_rad : M * (T₁ - a) ^ α / Real.Gamma (α + 1) ≤ r)
    (h_contr : L * (T₁ - a) ^ α / Real.Gamma (α + 1) < 1) :
    ∃ x : ℝ → E, IsVolterraCaputoSolutionOn α a (Icc a T₁) (Metric.closedBall x₀ r) f x₀ x := by
  have hx₀_eq : x₀ + riemannLiouvilleIntegral α a (fun _ : ℝ ↦ (0 : E)) a = x₀ := by
    rw [riemannLiouvilleIntegral_self_eq_zero, add_zero]
  obtain ⟨x, hx_cont, hx_ball, hx_eq⟩ := exists_stepVolterraCaputoSolution_Icc
    (g_hist := fun _ : ℝ ↦ (0 : E)) hα0 hα1 le_rfl haT₁
    hr hL le_rfl hM continuousOn_const (fun _ _ ↦ by simp)
    (by rwa [hx₀_eq]) (by rwa [hx₀_eq])
    (by simpa only [mul_zero, zero_add] using h_rad) h_contr
  refine ⟨x, hx_cont, ?_, fun t _ ↦ by rw [hx₀_eq] at hx_ball; exact hx_ball t, fun t ht _ ↦ ?_⟩
  · have := hx_eq a ⟨le_rfl, haT₁.le⟩
    rwa [Ioo_self, setIntegral_empty, add_zero, riemannLiouvilleIntegral_self_eq_zero,
      add_zero] at this
  · have := hx_eq t ht
    rwa [Ioo_self, setIntegral_empty, add_zero] at this

/-- **Local Picard–Lindelöf existence (Caputo formulation)** on $[a, T_1]$ in finite dimension
for $0 < \alpha < 1$. -/
theorem exists_localCaputoSolution_Icc [FiniteDimensional ℝ E] {α a T₁ r L M : ℝ}
    {Ω : Set E} {f : E → E} {x₀ : E} (hα0 : 0 < α) (hα1 : α < 1) (haT₁ : a < T₁)
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hM : 0 ≤ M) (hball : Metric.closedBall x₀ r ⊆ Ω)
    (hf : LocallyLipschitzOn Ω f)
    (hf_lip : LipschitzOnWith (Real.toNNReal L) f (Metric.closedBall x₀ r))
    (hf_bound : ∀ z ∈ Metric.closedBall x₀ r, ‖f z‖ ≤ M)
    (h_rad : M * (T₁ - a) ^ α / Real.Gamma (α + 1) ≤ r)
    (h_contr : L * (T₁ - a) ^ α / Real.Gamma (α + 1) < 1) :
    ∃ x : ℝ → E, IsCaputoSolutionOn α a (Icc a T₁) Ω f x₀ x := by
  obtain ⟨x, hx⟩ := exists_localVolterraCaputoSolution_Icc hα0 hα1 haT₁ hr hL hM hf_lip hf_bound
    h_rad h_contr
  have hc := hx.isCaputoSolutionOn_Icc hα0 hα1 haT₁.le (hf.mono hball)
  exact ⟨x, hc.init, fun t ht ↦ hball (hc.mapsTo ht), hc.ac_on, hc.rlIntegrable_deriv,
    hc.caputoDeriv_eq⟩

/-- **Existence and uniqueness on arbitrary compact horizons $[a, T]$ under an a priori bound**:
in finite dimension, for $0 < \alpha < 1$ and $f$ locally Lipschitz on `univ`, if every Volterra
solution on $[a, S]$ ($a \le S \le T$) satisfies $\|x(t)\| \le B$, then there exists a unique
Volterra (and Caputo) solution on $[a, T]$. -/
theorem existsUnique_volterraCaputoSolution_Icc_of_bound [FiniteDimensional ℝ E] {α a T B : ℝ}
    {f : E → E} {x₀ : E} (hα0 : 0 < α) (hα1 : α < 1) (haT : a ≤ T)
    (hf : LocallyLipschitzOn univ f)
    (hbound : ∀ S ∈ Icc a T, ∀ x : ℝ → E,
      IsVolterraCaputoSolutionOn α a (Icc a S) univ f x₀ x → ∀ t ∈ Icc a S, ‖x t‖ ≤ B) :
    ∃ x : ℝ → E, IsVolterraCaputoSolutionOn α a (Icc a T) univ f x₀ x ∧
      ∀ y : ℝ → E, IsVolterraCaputoSolutionOn α a (Icc a T) univ f x₀ y → EqOn y x (Icc a T) := by
  let R : ℝ := max ‖x₀‖ B + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg x₀, le_max_left ‖x₀‖ B]
  obtain ⟨L₀, hLip⟩ := (hf.mono (subset_univ _)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) (R + 1))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
    hLip.continuousOn
  let L : ℝ := max (L₀ : ℝ) 1
  let M : ℝ := max M₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hLip' : LipschitzOnWith (Real.toNNReal L) f (Metric.closedBall 0 (R + 1)) :=
    hLip.weaken (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hL_pos.le]; exact le_max_left _ _)
  have hM' : ∀ z ∈ Metric.closedBall (0 : E) (R + 1), ‖f z‖ ≤ M := fun z hz ↦
    (hM₀ z hz).trans (le_max_left _ _)
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let C : ℝ := (4 * M + L + 1) / Real.Gamma (α + 1)
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := (1 / (2 * C)) ^ (1 / α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδ_pow : C * δ ^ α = 1 / 2 := by
    dsimp [δ]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    field_simp [hC_pos.ne']
  have hstep : ∀ n : ℕ, ∃ x : ℝ → E,
      IsVolterraCaputoSolutionOn α a (Icc a (min (a + (n : ℝ) * δ) T)) univ f x₀ x := by
    intro n
    induction n with
    | zero =>
      have hmin : min (a + ((0 : ℕ) : ℝ) * δ) T = a := by simp [haT]
      rw [hmin]
      exact ⟨fun _ ↦ x₀, continuousOn_const, rfl, fun _ _ ↦ mem_univ _, fun t ht _ ↦ by
        have hta : t = a := le_antisymm ht.2 ht.1; subst hta; simp⟩
    | succ n ih =>
      obtain ⟨xn, hxn⟩ := ih
      let tn : ℝ := min (a + (n : ℝ) * δ) T
      let tn1 : ℝ := min (a + ((n + 1 : ℕ) : ℝ) * δ) T
      have hatn : a ≤ tn := le_min (by nlinarith) haT
      have htn_le : tn ≤ tn1 := min_le_min_right T (by push_cast; nlinarith)
      rcases eq_or_lt_of_le htn_le with heq | hlt
      · exact ⟨xn, by dsimp [tn, tn1] at heq; rw [← heq]; exact hxn⟩
      · have htnT : tn ≤ T := min_le_right _ _
        have htn_eq : tn = a + (n : ℝ) * δ := by
          by_contra hne
          have hT_eq : tn = T := min_eq_right (le_of_not_ge fun hle ↦ hne (min_eq_left hle))
          have htn1_le : tn1 ≤ T := min_le_right _ _
          linarith
        have hdiff_le : tn1 - tn ≤ δ := by
          have h1 : tn1 ≤ a + ((n + 1 : ℕ) : ℝ) * δ := min_le_left _ _
          push_cast at h1; linarith
        have hxn_tn_norm : ‖xn tn‖ ≤ R := by
          have hb := hbound tn ⟨hatn, htnT⟩ xn hxn tn ⟨hatn, le_rfl⟩
          dsimp [R]; linarith [le_max_right ‖x₀‖ B]
        have hball_sub : Metric.closedBall (xn tn) 1 ⊆ Metric.closedBall 0 (R + 1) := by
          intro z hz
          rw [Metric.mem_closedBall, dist_zero_right]
          rw [Metric.mem_closedBall, dist_eq_norm] at hz
          have := norm_le_insert' z (xn tn)
          linarith
        have hx_c_eq : x₀ + riemannLiouvilleIntegral α a (f ∘ xn) tn = xn tn :=
          (hxn.volterra_eq tn ⟨hatn, le_rfl⟩ hatn).symm
        have hrp_le : (tn1 - tn) ^ α ≤ δ ^ α :=
          Real.rpow_le_rpow (sub_nonneg.mpr hlt.le) hdiff_le hα0.le
        have h_rad : (3 * M + M) * (tn1 - tn) ^ α / Real.Gamma (α + 1) ≤ 1 := by
          calc (3 * M + M) * (tn1 - tn) ^ α / Real.Gamma (α + 1)
              ≤ (4 * M + L + 1) / Real.Gamma (α + 1) * δ ^ α := by
                rw [show 3 * M + M = 4 * M by ring, div_mul_eq_mul_div]
                refine div_le_div_of_nonneg_right ?_ hGα1.le
                exact mul_le_mul (by linarith) hrp_le (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _)
                  (by positivity)
            _ = C * δ ^ α := rfl
            _ = 1 / 2 := hδ_pow
            _ ≤ 1 := by norm_num
        have h_contr : L * (tn1 - tn) ^ α / Real.Gamma (α + 1) < 1 := by
          calc L * (tn1 - tn) ^ α / Real.Gamma (α + 1)
              ≤ (4 * M + L + 1) / Real.Gamma (α + 1) * δ ^ α := by
                rw [div_mul_eq_mul_div]
                refine div_le_div_of_nonneg_right ?_ hGα1.le
                exact mul_le_mul (by linarith) hrp_le (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _)
                  (by positivity)
            _ = C * δ ^ α := rfl
            _ = 1 / 2 := hδ_pow
            _ < 1 := by norm_num
        obtain ⟨y, hy_cont, hy_ball, hy_eq⟩ := exists_stepVolterraCaputoSolution_Icc hα0 hα1
          hatn hlt zero_le_one hL_pos.le hM_pos.le hM_pos.le
          ((hLip'.continuousOn.comp hxn.continuousOn fun s hs ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            have := hbound tn ⟨hatn, htnT⟩ xn hxn s hs
            dsimp [R]; linarith [le_max_right ‖x₀‖ B]))
          (fun s hs ↦ hM' _ (by
            rw [Metric.mem_closedBall, dist_zero_right]
            have := hbound tn ⟨hatn, htnT⟩ xn hxn s hs
            dsimp [R]; linarith [le_max_right ‖x₀‖ B]))
          (by rw [hx_c_eq]; exact hLip'.mono hball_sub)
          (fun z hz ↦ by rw [hx_c_eq] at hz; exact hM' z (hball_sub hz))
          h_rad h_contr
        let x : ℝ → E := fun t ↦ if t ≤ tn then xn t else y t
        have hy_tn : y tn = xn tn := by
          have := hy_eq tn ⟨le_rfl, hlt.le⟩
          rw [riemannLiouvilleIntegral_self_eq_zero, add_zero,
            ← riemannLiouvilleIntegral_def] at this
          exact this.trans (hxn.volterra_eq tn ⟨hatn, le_rfl⟩ hatn).symm
        have hx_cont : ContinuousOn x (Icc a tn1) := by
          rw [← Icc_union_Icc_eq_Icc hatn hlt.le]
          refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
          · exact hxn.continuousOn.congr fun t ht ↦ ite_eq_left ht.2
          · exact hy_cont.congr fun t ht ↦ by
              rcases eq_or_lt_of_le ht.1 with rfl | hgt
              · simp [x, hy_tn]
              · exact ite_eq_right (not_le.mpr hgt)
        refine ⟨x, hx_cont, ?_, fun _ _ ↦ mem_univ _, fun t ht _ ↦ ?_⟩
        · dsimp [x]; rw [ite_eq_left hatn]; exact hxn.init
        · by_cases httn : t ≤ tn
          · have hxt : x t = xn t := ite_eq_left httn
            rw [hxt, hxn.volterra_eq t ⟨ht.1, httn⟩ ht.1]
            congr 1
            exact riemannLiouvilleIntegral_congr fun s hs ↦ by
              dsimp [Function.comp_apply, x]
              congr 1
              exact (ite_eq_left (hs.2.le.trans httn)).symm
          · push Not at httn
            have hxt : x t = y t := ite_eq_right (not_le.mpr httn)
            have hfx_cont : ContinuousOn (f ∘ x) (Icc a tn1) :=
              hLip'.continuousOn.comp hx_cont fun s hs ↦ by
                by_cases hstn : s ≤ tn
                · have hxs : x s = xn s := ite_eq_left hstn
                  rw [hxs, Metric.mem_closedBall, dist_zero_right]
                  have := hbound tn ⟨hatn, htnT⟩ xn hxn s ⟨hs.1, hstn⟩
                  dsimp [R]; linarith [le_max_right ‖x₀‖ B]
                · push Not at hstn
                  have hxs : x s = y s := ite_eq_right (not_le.mpr hstn)
                  rw [hxs]
                  exact hball_sub (by simpa [hx_c_eq] using hy_ball s)
            rcases eq_or_lt_of_le hatn with hatn_eq | hatn_lt
            · rw [hxt, hy_eq t ⟨httn.le, ht.2⟩, ← hatn_eq, Ioo_self, setIntegral_empty, add_zero]
              congr 1
              exact riemannLiouvilleIntegral_congr fun s hs ↦ by
                dsimp [Function.comp_apply, x]
                congr 1
                exact (ite_eq_right (not_le.mpr (hatn_eq ▸ hs.1))).symm
            · have hfull :=
                (hfx_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
              rw [hxt, hy_eq t ⟨httn.le, ht.2⟩, riemannLiouvilleIntegral_def,
                riemannLiouvilleIntegral_def,
                setIntegral_congr_set (ae_eq_Ioo_split_local hatn_lt httn),
                setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
                  measurableSet_Ioo (hfull.mono_set (Ioo_subset_Ioo_right httn.le))
                  (hfull.mono_set (Ioo_subset_Ioo_left hatn_lt.le)), add_assoc]
              congr 2
              · exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
                  dsimp [Function.comp_apply, x]
                  congr 1
                  exact congrArg f (ite_eq_left hs.2.le).symm
              · exact riemannLiouvilleIntegral_congr fun s hs ↦ by
                  dsimp [Function.comp_apply, x]
                  congr 1
                  exact (ite_eq_right (not_le.mpr hs.1)).symm
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - a) / δ)
  have hT_le : T ≤ a + (n : ℝ) * δ := by
    have := (div_lt_iff₀ hδ_pos).mp hn; linarith
  obtain ⟨x, hx⟩ := hstep n
  rw [min_eq_right hT_le] at hx
  exact ⟨x, hx, fun y hy ↦ hy.eqOn hα0 hf hx ⟨le_rfl, haT⟩ Icc_subset_Ici_self⟩

/-- **Global existence and uniqueness on $[a, \infty)$ (Volterra formulation)** under a monotone
a priori norm bound on compact subintervals $[a, S]$. -/
theorem existsUnique_globalVolterraCaputoSolution_of_dissipative_bound [FiniteDimensional ℝ E]
    {α a : ℝ} {B : ℝ → ℝ} {f : E → E} {x₀ : E}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : LocallyLipschitzOn univ f)
    (hB_mono : MonotoneOn B (Ici a))
    (hbound : ∀ S : ℝ, a ≤ S → ∀ x : ℝ → E,
      IsVolterraCaputoSolutionOn α a (Icc a S) univ f x₀ x → ∀ t ∈ Icc a S, ‖x t‖ ≤ B S) :
    ∃ x : ℝ → E, IsVolterraCaputoSolutionOn α a (Ici a) univ f x₀ x ∧
      ∀ y : ℝ → E, IsVolterraCaputoSolutionOn α a (Ici a) univ f x₀ y → EqOn y x (Ici a) := by
  have hex : ∀ T : ℝ, a ≤ T → ∃ x : ℝ → E,
      IsVolterraCaputoSolutionOn α a (Icc a T) univ f x₀ x := by
    intro T hT
    obtain ⟨x, hx, _⟩ := existsUnique_volterraCaputoSolution_Icc_of_bound hα0 hα1 hT hf
      fun S hS x hx t ht ↦ (hbound S hS.1 x hx t ht).trans (hB_mono hS.1 hT hS.2)
    exact ⟨x, hx⟩
  let xT : ∀ T : ℝ, a ≤ T → ℝ → E := fun T hT ↦ Classical.choose (hex T hT)
  have hxT_spec : ∀ (T : ℝ) (hT : a ≤ T),
      IsVolterraCaputoSolutionOn α a (Icc a T) univ f x₀ (xT T hT) :=
    fun T hT ↦ Classical.choose_spec (hex T hT)
  let x : ℝ → E := fun t ↦ if h : a ≤ t then xT t h t else x₀
  have hx_agree : ∀ (T : ℝ) (hT : a ≤ T), EqOn x (xT T hT) (Icc a T) := by
    intro T hT t ht
    simp only [x, dite_eq_left_of_eq_true (eq_true ht.1)]
    exact ((hxT_spec t ht.1).eqOn hα0 hf ((hxT_spec T hT).mono (Icc_subset_Icc_right ht.2))
      ⟨le_rfl, ht.1⟩ Icc_subset_Ici_self) ⟨ht.1, le_rfl⟩
  have hx_sol : IsVolterraCaputoSolutionOn α a (Ici a) univ f x₀ x := by
    refine ⟨?_, ?_, fun _ _ ↦ mem_univ _, fun t ht _ ↦ ?_⟩
    · intro t ht
      let T₁ : ℝ := max (a + 1) (t + 1)
      have hT : a ≤ T₁ := le_max_of_le_left (by linarith)
      have ht_lt : t < T₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hnhds : Icc a T₁ ∈ 𝓝[Ici a] t :=
        mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht_lt))
          fun s hs ↦ ⟨hs.1, hs.2.le⟩
      exact (((hxT_spec T₁ hT).continuousOn.congr (hx_agree T₁ hT)) t
        ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin hnhds
    · exact (hx_agree a le_rfl ⟨le_rfl, le_rfl⟩).trans (hxT_spec a le_rfl).init
    · have hT : a ≤ t := ht
      have h1 := (hxT_spec t hT).volterra_eq t ⟨hT, le_rfl⟩ hT
      have h2 := hx_agree t hT ⟨hT, le_rfl⟩
      rw [h2, h1]
      congr 1
      exact riemannLiouvilleIntegral_congr fun s hs ↦ by
        dsimp [Function.comp_apply]; rw [hx_agree t hT ⟨hs.1.le, hs.2.le⟩]
  exact ⟨x, hx_sol, fun y hy t ht ↦
    ((hy.mono (Icc_subset_Ici_self : Icc a t ⊆ Ici a)).eqOn hα0 hf
      (hx_sol.mono (Icc_subset_Ici_self : Icc a t ⊆ Ici a))
      ⟨le_rfl, ht⟩ Icc_subset_Ici_self) ⟨ht, le_rfl⟩⟩

/-- **Global existence and uniqueness on $[a, \infty)$ (Caputo formulation)** under a monotone
a priori norm bound on compact subintervals $[a, S]$. -/
theorem existsUnique_globalCaputoSolution_of_dissipative_bound [FiniteDimensional ℝ E]
    {α a : ℝ} {B : ℝ → ℝ} {f : E → E} {x₀ : E}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : LocallyLipschitzOn univ f)
    (hB_mono : MonotoneOn B (Ici a))
    (hbound : ∀ S : ℝ, a ≤ S → ∀ x : ℝ → E,
      IsVolterraCaputoSolutionOn α a (Icc a S) univ f x₀ x → ∀ t ∈ Icc a S, ‖x t‖ ≤ B S) :
    ∃ x : ℝ → E, IsCaputoSolutionOn α a (Ici a) univ f x₀ x ∧
      ∀ y : ℝ → E, IsCaputoSolutionOn α a (Ici a) univ f x₀ y → EqOn y x (Ici a) := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_globalVolterraCaputoSolution_of_dissipative_bound
    hα0 hα1 hf hB_mono hbound
  exact ⟨x, (isCaputoSolutionOn_Ici_iff_isVolterraCaputoSolutionOn hα0 hα1 hf).mpr hx,
    fun y hy ↦ huniq y ((isCaputoSolutionOn_Ici_iff_isVolterraCaputoSolutionOn hα0 hα1 hf).mp hy)⟩

end LocalAndGlobalExistence

end ODE
