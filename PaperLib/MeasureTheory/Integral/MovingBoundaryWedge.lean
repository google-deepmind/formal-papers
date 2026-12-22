module

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Moving-Interface Chain Rule, Volterra Continuity, 1D Poincaré--Agmon Bounds, and Moving-Wedge Flux

Extends `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz` with four domain-agnostic
analytic pillars on compact intervals and space-time rectangles $[A, B] \times [t_1, t_2]$:
(1) one-sided moving-interface chain rule within $[t_1, t_2]$ (no global $C^1(\mathbb{R}^2)$
extension) and continuity of `Function.invFunOn f K` on $f(K)$ for compact $K$ and Hausdorff
codomain; (2) joint continuity of moving-limit Volterra integrals with two-variable kernels
$K(x, \sigma)$ and shift kernels $K(x - \sigma)$ ($K$ continuous only on $[A - B, B - A]$);
(3) guarded 1D Cauchy--Schwarz, Agmon, Poincaré, and inhomogeneous left-trace inequalities on
$[0, s]$ ($0 \le s \le s_{\max}$); (4) rectangular and moving-wedge space-time heat-flux
identities using only relative `HasDerivWithinAt s (s' τ) (Icc t₁ t₂) τ`, automatic `StrictMonoOn`
inversion, zero-interface reduction, monotonicity-free conservation balance, and active/sharpness
witnesses.

## Main declarations

- `hasDerivWithinAt_comp_moving_interface_Icc`, `eq_neg_mul_of_moving_interface_eq_zero_Icc`,
  `continuousOn_invFunOn_of_isCompact`.
- `intervalIntegral.continuousOn_volterra_kernel_prod`,
  `intervalIntegral.continuousOn_volterra_shift_prod`.
- `intervalIntegral.sq_integral_le_sub_mul_integral_sq`,
  `intervalIntegral.sq_sub_le_sub_mul_integral_deriv_sq`,
  `intervalIntegral.sq_le_mul_integral_deriv_sq_of_left_eq_zero`,
  `intervalIntegral.sq_le_mul_integral_deriv_sq_of_right_eq_zero`,
  `intervalIntegral.integral_sq_le_half_sq_mul_integral_deriv_sq_of_left_eq_zero`,
  `intervalIntegral.integral_sq_le_half_sq_mul_integral_deriv_sq_of_right_eq_zero`,
  `intervalIntegral.sq_right_le_two_mul_left_add_two_mul_integral_deriv_sq`,
  `intervalIntegral.integral_sq_le_two_mul_left_add_sq_mul_integral_deriv_sq`.
- `intervalIntegral.integral_heat_flux_fixed_interval`,
  `intervalIntegral.integral_heat_flux_moving_wedge`,
  `intervalIntegral.integral_heat_flux_moving_wedge_of_left_inv`,
  `intervalIntegral.integral_heat_flux_moving_wedge_of_strictMonoOn`,
  `intervalIntegral.integral_heat_flux_moving_wedge_of_interface_eq_zero`,
  `intervalIntegral.integral_moving_upper_flux_balance`.
-/

@[expose] public section

section MovingInterfaceChainRule

open Set Filter Topology

private lemma abs_sub_linear_le_of_hasDerivWithinAt {f f' : ℝ → ℝ} {I : Set ℝ} {a b c ε : ℝ}
    (hsub : uIcc a b ⊆ I) (hderiv : ∀ x ∈ uIcc a b, HasDerivWithinAt f (f' x) I x)
    (hbound : ∀ x ∈ uIcc a b, |f' x - c| ≤ ε) :
    |f b - f a - (b - a) * c| ≤ ε * |b - a| := by
  let g : ℝ → ℝ := fun x ↦ f x - x * c
  have hg : ∀ x ∈ uIcc a b, HasDerivWithinAt g (f' x - c) (uIcc a b) x := fun x hx ↦
    ((hderiv x hx).mono hsub).sub
      (((hasDerivWithinAt_id x (uIcc a b)).mul_const c).congr_deriv (one_mul c))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hbound x hx)
    (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  have hge : g b - g a = f b - f a - (b - a) * c := by dsimp only [g]; ring
  rwa [hge, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt

/-- One-sided moving-interface chain rule on $[A, B] \times [t_1, t_2]$: if $w_x$ and $w_t$ are
jointly continuous on $[A, B] \times [t_1, t_2]$, $w$ has relative spatial derivative $w_x$ within
$[A, B]$ and relative temporal derivative $w_t$ within $[t_1, t_2]$, $s$ maps $[t_1, t_2]$ into
$[A, B]$, and $s$ has relative derivative $s'$ within $[t_1, t_2]$ at $t_0 \in [t_1, t_2]$, then
$t \mapsto w(s(t), t)$ has relative derivative $w_t(s(t_0), t_0) + s' w_x(s(t_0), t_0)$ within
$[t_1, t_2]$ at $t_0$. -/
theorem hasDerivWithinAt_comp_moving_interface_Icc {w wx wt : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B t₁ t₂ t₀ s' : ℝ}
    (hwx : ContinuousOn (Function.uncurry wx) (Icc A B ×ˢ Icc t₁ t₂))
    (hwt : ContinuousOn (Function.uncurry wt) (Icc A B ×ˢ Icc t₁ t₂))
    (hdx : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun y ↦ w y t) (wx x t) (Icc A B) x)
    (hdt : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ w x τ) (wt x t) (Icc t₁ t₂) t)
    (hs_mem : MapsTo s (Icc t₁ t₂) (Icc A B)) (ht₀ : t₀ ∈ Icc t₁ t₂)
    (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ w (s t) t) (wt (s t₀) t₀ + s' * wx (s t₀) t₀) (Icc t₁ t₂) t₀ := by
  have hst₀ : s t₀ ∈ Icc A B := hs_mem ht₀
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set ε₁ : ℝ := ε / (3 * (|s'| + 1))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
    (hwx (s t₀, t₀) ⟨hst₀, ht₀⟩) ε₁ (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp
    (hwt (s t₀, t₀) ⟨hst₀, ht₀⟩) (ε / 3) (by positivity)
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hs_so := Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hs)
  filter_upwards [eventually_mem_nhdsWithin, hs_so one_pos,
    hs_so (div_pos hε (by positivity : (0 : ℝ) < 3 * (|wx (s t₀) t₀| + 1))),
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds t₀ hδ_pos),
    hs.continuousWithinAt.eventually (Metric.ball_mem_nhds (s t₀) hδ_pos)]
    with t ht hso1 hso2 htd hsd
  simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hso1 hso2 ⊢
  have hst : s t ∈ Icc A B := hs_mem ht
  have htd_abs : |t - t₀| < δ := Real.dist_eq t t₀ ▸ htd
  have hsd_abs : |s t - s t₀| < δ := Real.dist_eq (s t) (s t₀) ▸ hsd
  have hlip : |s t - s t₀| ≤ (|s'| + 1) * |t - t₀| := by
    have htri := abs_add_le (s t - s t₀ - (t - t₀) * s') ((t - t₀) * s')
    rw [sub_add_cancel, abs_mul] at htri; linarith
  have hmvt_x : |w (s t) t - w (s t₀) t - (s t - s t₀) * wx (s t₀) t₀| ≤ ε₁ * |s t - s t₀| :=
    abs_sub_linear_le_of_hasDerivWithinAt (uIcc_subset_Icc hst₀ hst)
      (fun y hy ↦ hdx y (uIcc_subset_Icc hst₀ hst hy) t ht) fun y hy ↦ by
        have hyd : dist y (s t₀) < δ₁ := Real.dist_eq y (s t₀) ▸
          (abs_sub_left_of_mem_uIcc hy).trans_lt (hsd_abs.trans_le (min_le_left _ _))
        have hpd : dist (y, t) (s t₀, t₀) < δ₁ := by
          rw [Prod.dist_eq]; exact max_lt hyd (htd.trans_le (min_le_left _ _))
        exact Real.dist_eq (wx y t) (wx (s t₀) t₀) ▸
          (hδ₁ (x := (y, t)) ⟨uIcc_subset_Icc hst₀ hst hy, ht⟩ hpd).le
  have hmvt_t : |w (s t₀) t - w (s t₀) t₀ - (t - t₀) * wt (s t₀) t₀| ≤ (ε / 3) * |t - t₀| :=
    abs_sub_linear_le_of_hasDerivWithinAt (uIcc_subset_Icc ht₀ ht)
      (fun τ hτ ↦ hdt (s t₀) hst₀ τ (uIcc_subset_Icc ht₀ ht hτ)) fun τ hτ ↦ by
        have hτd : dist τ t₀ < δ₂ := Real.dist_eq τ t₀ ▸
          (abs_sub_left_of_mem_uIcc hτ).trans_lt (htd_abs.trans_le (min_le_right _ _))
        have hpd : dist (s t₀, τ) (s t₀, t₀) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hτd
        exact Real.dist_eq (wt (s t₀) τ) (wt (s t₀) t₀) ▸
          (hδ₂ (x := (s t₀, τ)) ⟨hst₀, uIcc_subset_Icc ht₀ ht hτ⟩ hpd).le
  have he1 : ε₁ * |s t - s t₀| ≤ (ε / 3) * |t - t₀| :=
    (mul_le_mul_of_nonneg_left hlip (by positivity)).trans_eq
      (by dsimp [ε₁]; field_simp [show |s'| + 1 ≠ 0 by positivity])
  have he2 : |wx (s t₀) t₀| * |s t - s t₀ - (t - t₀) * s'| ≤ (ε / 3) * |t - t₀| :=
    calc |wx (s t₀) t₀| * |s t - s t₀ - (t - t₀) * s'|
        ≤ (|wx (s t₀) t₀| + 1) * (ε / (3 * (|wx (s t₀) t₀| + 1)) * |t - t₀|) :=
          mul_le_mul (by linarith) hso2 (abs_nonneg _) (by positivity)
      _ = (ε / 3) * |t - t₀| := by field_simp [show |wx (s t₀) t₀| + 1 ≠ 0 by positivity]
  have hsplit : w (s t) t - w (s t₀) t₀ - (t - t₀) * (wt (s t₀) t₀ + s' * wx (s t₀) t₀) =
      ((w (s t) t - w (s t₀) t - (s t - s t₀) * wx (s t₀) t₀) +
        (w (s t₀) t - w (s t₀) t₀ - (t - t₀) * wt (s t₀) t₀)) +
        wx (s t₀) t₀ * (s t - s t₀ - (t - t₀) * s') := by ring
  rw [hsplit]
  have h1 := abs_add_le
    ((w (s t) t - w (s t₀) t - (s t - s t₀) * wx (s t₀) t₀) +
      (w (s t₀) t - w (s t₀) t₀ - (t - t₀) * wt (s t₀) t₀))
    (wx (s t₀) t₀ * (s t - s t₀ - (t - t₀) * s'))
  have h2 := abs_add_le (w (s t) t - w (s t₀) t - (s t - s t₀) * wx (s t₀) t₀)
    (w (s t₀) t - w (s t₀) t₀ - (t - t₀) * wt (s t₀) t₀)
  rw [abs_mul] at h1; linarith

/-- One-sided interface boundary-vanishing identity on a nondegenerate interval $[t_1, t_2]$
($t_1 < t_2$): if $w(s(t), t) = 0$ on $[t_1, t_2]$, then
$w_t(s(t_0), t_0) = -s'\, w_x(s(t_0), t_0)$. -/
theorem eq_neg_mul_of_moving_interface_eq_zero_Icc {w wx wt : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B t₁ t₂ t₀ s' : ℝ} (ht₁₂ : t₁ < t₂)
    (hwx : ContinuousOn (Function.uncurry wx) (Icc A B ×ˢ Icc t₁ t₂))
    (hwt : ContinuousOn (Function.uncurry wt) (Icc A B ×ˢ Icc t₁ t₂))
    (hdx : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun y ↦ w y t) (wx x t) (Icc A B) x)
    (hdt : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ w x τ) (wt x t) (Icc t₁ t₂) t)
    (hs_mem : MapsTo s (Icc t₁ t₂) (Icc A B)) (ht₀ : t₀ ∈ Icc t₁ t₂)
    (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀)
    (hzero : ∀ t ∈ Icc t₁ t₂, w (s t) t = 0) :
    wt (s t₀) t₀ = -s' * wx (s t₀) t₀ := by
  have hU : UniqueDiffWithinAt ℝ (Icc t₁ t₂) t₀ := uniqueDiffOn_Icc ht₁₂ t₀ ht₀
  have hd := hasDerivWithinAt_comp_moving_interface_Icc hwx hwt hdx hdt hs_mem ht₀ hs
  have hd0 : HasDerivWithinAt (fun t ↦ w (s t) t) 0 (Icc t₁ t₂) t₀ :=
    (hasDerivWithinAt_const t₀ (Icc t₁ t₂) (0 : ℝ)).congr hzero (hzero t₀ ht₀)
  linarith [(hd.derivWithin hU).symm.trans (hd0.derivWithin hU)]

/-- Continuity of `Function.invFunOn f K` on $f(K)$ whenever $K$ is compact, $f$ is continuous
and injective on $K$, and the codomain is Hausdorff. -/
theorem continuousOn_invFunOn_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {f : X → Y} {K : Set X} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hinj : InjOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ (f '' K) := Equiv.Set.imageOfInjOn f K hinj
  have he_cont : Continuous e :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hf) _
  let h : K ≃ₜ (f '' K) := he_cont.homeoOfEquivCompactToT2
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : (f '' K).domRestrict (Function.invFunOn f K) = fun y ↦ (h.symm y : X) := by
    ext ⟨y, x, hx, rfl⟩
    change Function.invFunOn f K (f x) = (h.symm (h ⟨x, hx⟩) : X)
    rw [h.symm_apply_apply]
    exact hinj.leftInvOn_invFunOn hx
  rw [hEq]
  exact continuous_subtypeVal.comp h.symm.continuous

end MovingInterfaceChainRule

section VolterraContinuity

open MeasureTheory Set Filter Topology

namespace intervalIntegral

/-- Joint continuity of a normed-space-valued moving-limit Volterra integral on
$[A, B] \times [t_1, t_2]$: $(x, t) \mapsto \int_x^{s(t)} K(x, \sigma) \cdot F(\sigma, t)\,
\mathrm{d}\sigma$ is jointly continuous whenever $K$ is continuous on $[A, B]^2$, $F$ is jointly
continuous on $[A, B] \times [t_1, t_2]$, and $s$ is continuous on $[t_1, t_2]$ into $[A, B]$. -/
theorem continuousOn_volterra_kernel_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → ℝ → ℝ} {F : ℝ → ℝ → E} {s : ℝ → ℝ} {A B t₁ t₂ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc A B ×ˢ Icc A B))
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hs : ContinuousOn s (Icc t₁ t₂)) (hs_mem : MapsTo s (Icc t₁ t₂) (Icc A B)) :
    ContinuousOn (Function.uncurry fun x t ↦ ∫ σ in x..(s t), K x σ • F σ t)
      (Icc A B ×ˢ Icc t₁ t₂) := by
  intro ⟨x₀, t₀⟩ hp₀
  have hx₀ : x₀ ∈ Icc A B := hp₀.1
  have ht₀ : t₀ ∈ Icc t₁ t₂ := hp₀.2
  have hA : A ∈ Icc A B := ⟨le_rfl, hx₀.1.trans hx₀.2⟩
  let G : ℝ → ℝ × ℝ → E := fun σ p ↦ K p.1 σ • F σ p.2
  have hG : ContinuousOn (Function.uncurry G) (Icc A B ×ˢ (Icc A B ×ˢ Icc t₁ t₂)) := by
    have hK_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ K q.2.1 q.1)
        (Icc A B ×ˢ (Icc A B ×ˢ Icc t₁ t₂)) :=
      hK.comp (continuous_snd.fst.prodMk continuous_fst).continuousOn
        fun _ ⟨hσ, hx, _⟩ ↦ ⟨hx, hσ⟩
    have hF_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.2)
        (Icc A B ×ˢ (Icc A B ×ˢ Icc t₁ t₂)) :=
      hF.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
        fun _ ⟨hσ, _, ht⟩ ↦ ⟨hσ, ht⟩
    exact hK_c.smul hF_c
  have hK_cpt : IsCompact (Icc A B ×ˢ (Icc A B ×ˢ Icc t₁ t₂)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨q₀, _, hq₀_max⟩ := hK_cpt.exists_isMaxOn ⟨(A, (x₀, t₀)), hA, hp₀⟩
    (continuous_norm.comp_continuousOn hG)
  set M : ℝ := ‖Function.uncurry G q₀‖
  have hG_le : ∀ σ ∈ Icc A B, ∀ p ∈ Icc A B ×ˢ Icc t₁ t₂, ‖G σ p‖ ≤ M :=
    fun σ hσ p hp ↦ isMaxOn_iff.mp hq₀_max (σ, p) ⟨hσ, hp⟩
  have hunif := Metric.uniformContinuousOn_iff.mp (hK_cpt.uniformContinuousOn_of_continuous hG)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hBA1 : 0 < B - A + 1 := by linarith [hx₀.1, hx₀.2]
  have hM1 : 0 < M + 1 := by positivity
  set δ₃ : ℝ := ε / (3 * (M + 1))
  obtain ⟨δ₁, hδ₁, hG_unif⟩ := hunif (ε / (3 * (B - A + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hs_c⟩ := Metric.continuousWithinAt_iff.mp (hs t₀ ht₀) δ₃
    (div_pos hε (by positivity))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ (div_pos hε (by positivity))),
    fun ⟨x, t⟩ hp hdist ↦ ?_⟩
  have hst : s t ∈ Icc A B := hs_mem hp.2
  have hst₀ : s t₀ ∈ Icc A B := hs_mem ht₀
  have hi : ∀ a b, a ∈ Icc A B → b ∈ Icc A B → ∀ q ∈ Icc A B ×ˢ Icc t₁ t₂,
      IntervalIntegrable (fun σ ↦ G σ q) volume a b := fun a b ha hb q hq ↦
    ((hG.comp (continuousOn_id.prodMk continuousOn_const)
      fun σ hσ ↦ ⟨hσ, hq⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hsplit : (∫ σ in x..(s t), G σ (x, t)) - (∫ σ in x₀..(s t₀), G σ (x₀, t₀)) =
      (∫ σ in x..x₀, G σ (x, t)) + (∫ σ in x₀..(s t₀), (G σ (x, t) - G σ (x₀, t₀))) +
        ∫ σ in (s t₀)..(s t), G σ (x, t) := by
    rw [(integral_add_adjacent_intervals (hi x x₀ hp.1 hx₀ (x, t) hp)
        (hi x₀ (s t) hx₀ hst (x, t) hp)).symm,
      (integral_add_adjacent_intervals (hi x₀ (s t₀) hx₀ hst₀ (x, t) hp)
        (hi (s t₀) (s t) hst₀ hst (x, t) hp)).symm,
      integral_sub (hi x₀ (s t₀) hx₀ hst₀ (x, t) hp) (hi x₀ (s t₀) hx₀ hst₀ (x₀, t₀) hp₀)]
    abel
  have hmax : max (dist x x₀) (dist t t₀) < min δ₁ (min δ₂ δ₃) := by rwa [Prod.dist_eq] at hdist
  have hboundM : ∀ {a b : ℝ}, a ∈ Icc A B → b ∈ Icc A B → |b - a| < δ₃ →
      ‖∫ σ in a..b, G σ (x, t)‖ < ε / 3 := fun {a b} ha hb hlt ↦
    calc ‖∫ σ in a..b, G σ (x, t)‖
        ≤ M * |b - a| := norm_integral_le_of_norm_le_const fun σ hσ ↦
          hG_le σ (uIcc_subset_Icc ha hb (uIoc_subset_uIcc hσ)) (x, t) hp
      _ ≤ (M + 1) * |b - a| := by nlinarith [abs_nonneg (b - a)]
      _ < (M + 1) * δ₃ := mul_lt_mul_of_pos_left hlt hM1
      _ = ε / 3 := by dsimp [δ₃]; field_simp [hM1.ne']
  have hb1 : ‖∫ σ in x..x₀, G σ (x, t)‖ < ε / 3 := hboundM hp.1 hx₀ (by
    have hd_x : dist x x₀ < δ₃ :=
      (le_max_left _ _).trans_lt (hmax.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [Real.dist_eq, abs_sub_comm] at hd_x)
  have hb2 : ‖∫ σ in x₀..(s t₀), (G σ (x, t) - G σ (x₀, t₀))‖ < ε / 3 := by
    have hle := norm_integral_le_of_norm_le_const (f := fun σ ↦ G σ (x, t) - G σ (x₀, t₀))
      (a := x₀) (b := s t₀) (C := ε / (3 * (B - A + 1))) fun σ hσ ↦ by
        rw [← dist_eq_norm]
        have hd_pair : dist ((σ, (x, t)) : ℝ × (ℝ × ℝ)) (σ, (x₀, t₀)) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact hdist.trans_le (min_le_left _ _)
        exact (hG_unif (σ, (x, t)) ⟨uIcc_subset_Icc hx₀ hst₀ (uIoc_subset_uIcc hσ), hp⟩
          (σ, (x₀, t₀)) ⟨uIcc_subset_Icc hx₀ hst₀ (uIoc_subset_uIcc hσ), hp₀⟩ hd_pair).le
    have hsx₀ : |s t₀ - x₀| ≤ B - A :=
      abs_sub_le_iff.mpr ⟨by linarith [hst₀.2, hx₀.1], by linarith [hx₀.2, hst₀.1]⟩
    calc ‖∫ σ in x₀..(s t₀), (G σ (x, t) - G σ (x₀, t₀))‖
        ≤ (ε / (3 * (B - A + 1))) * |s t₀ - x₀| := hle
      _ ≤ (ε / (3 * (B - A + 1))) * (B - A) :=
          mul_le_mul_of_nonneg_left hsx₀ (div_nonneg hε.le (by positivity))
      _ < (ε / (3 * (B - A + 1))) * (B - A + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε / 3 := by field_simp [hBA1.ne']
  have hb3 : ‖∫ σ in (s t₀)..(s t), G σ (x, t)‖ < ε / 3 := hboundM hst₀ hst (by
    have hd_t : dist t t₀ < δ₂ :=
      (le_max_right _ _).trans_lt (hmax.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    simpa [Real.dist_eq] using hs_c hp.2 hd_t)
  change dist (∫ σ in x..(s t), G σ (x, t)) (∫ σ in x₀..(s t₀), G σ (x₀, t₀)) < ε
  rw [dist_eq_norm, hsplit]
  have h1 := norm_add_le
    ((∫ σ in x..x₀, G σ (x, t)) + ∫ σ in x₀..(s t₀), (G σ (x, t) - G σ (x₀, t₀)))
    (∫ σ in (s t₀)..(s t), G σ (x, t))
  have h2 := norm_add_le (∫ σ in x..x₀, G σ (x, t))
    (∫ σ in x₀..(s t₀), (G σ (x, t) - G σ (x₀, t₀)))
  linarith

/-- Joint continuity of shift-kernel moving-limit Volterra integrals on
$[A, B] \times [t_1, t_2]$: if $K : \mathbb{R} \to \mathbb{R}$ is continuous on
$[A - B, B - A]$, $F$ is jointly continuous on $[A, B] \times [t_1, t_2]$, and $s$ is continuous
on $[t_1, t_2]$ with $s([t_1, t_2]) \subseteq [A, B]$, then
$(x, t) \mapsto \int_x^{s(t)} K(x - \sigma) F(\sigma, t)\,\mathrm{d}\sigma$ is jointly continuous
on $[A, B] \times [t_1, t_2]$. -/
theorem continuousOn_volterra_shift_prod {K : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B t₁ t₂ : ℝ} (hK : ContinuousOn K (Icc (A - B) (B - A)))
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hs : ContinuousOn s (Icc t₁ t₂)) (hs_mem : MapsTo s (Icc t₁ t₂) (Icc A B)) :
    ContinuousOn (Function.uncurry fun x t ↦ ∫ σ in x..(s t), K (x - σ) * F σ t)
      (Icc A B ×ˢ Icc t₁ t₂) := by
  have hK_prod : ContinuousOn (Function.uncurry fun x σ ↦ K (x - σ)) (Icc A B ×ˢ Icc A B) :=
    hK.comp (continuousOn_fst.sub continuousOn_snd) fun p hp ↦
      ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
  simpa only [smul_eq_mul] using
    continuousOn_volterra_kernel_prod (K := fun x σ ↦ K (x - σ)) hK_prod hF hs hs_mem

end intervalIntegral

end VolterraContinuity

section PoincareAgmonInequalities

open MeasureTheory Set

namespace intervalIntegral

/-- Guarded 1D Cauchy--Schwarz inequality on $[a, b]$ ($a \le b$):
$\left(\int_a^b f(x)\,\mathrm{d}x\right)^2 \le (b - a)\int_a^b f(x)^2\,\mathrm{d}x$. -/
theorem sq_integral_le_sub_mul_integral_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hf_sq : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  by_cases heq : a = b
  · subst heq; simp
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    set I : ℝ := ∫ x in a..b, f x
    set J : ℝ := ∫ x in a..b, f x ^ 2
    have hnn : 0 ≤ ∫ x in a..b, ((b - a) * f x - I) ^ 2 :=
      integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hcongr : (∫ x in a..b, ((b - a) * f x - I) ^ 2) =
        ∫ x in a..b, ((b - a) ^ 2 * f x ^ 2 - 2 * (b - a) * I * f x + I ^ 2) :=
      integral_congr fun _ _ ↦ by ring
    have h1 : IntervalIntegrable (fun x ↦ (b - a) ^ 2 * f x ^ 2) volume a b := hf_sq.const_mul _
    have h2 : IntervalIntegrable (fun x ↦ 2 * (b - a) * I * f x) volume a b := hf.const_mul _
    have hcalc : (∫ x in a..b, ((b - a) * f x - I) ^ 2) = (b - a) * ((b - a) * J - I ^ 2) := by
      rw [hcongr, integral_add (h1.sub h2) intervalIntegrable_const, integral_sub h1 h2,
        integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
      change (b - a) ^ 2 * J - 2 * (b - a) * I * I + (b - a) * I ^ 2 =
        (b - a) * ((b - a) * J - I ^ 2)
      ring
    rw [hcalc] at hnn; nlinarith

/-- Guarded 1D Cauchy--Schwarz inequality on $[0, s]$ ($0 \le s$). -/
theorem sq_integral_zero_le_mul_integral_sq {f : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : IntervalIntegrable f volume 0 s)
    (hf_sq : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 s) :
    (∫ x in (0 : ℝ)..s, f x) ^ 2 ≤ s * ∫ x in (0 : ℝ)..s, f x ^ 2 := by
  simpa only [sub_zero] using sq_integral_le_sub_mul_integral_sq hs hf hf_sq

/-- Length-bounded 1D Cauchy--Schwarz inequality on $[0, s]$ ($0 \le s \le s_{\max}$). -/
theorem sq_integral_zero_le_max_mul_integral_sq {f : ℝ → ℝ} {s sMax : ℝ} (hs : 0 ≤ s)
    (hle : s ≤ sMax) (hf : IntervalIntegrable f volume 0 s)
    (hf_sq : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 s) :
    (∫ x in (0 : ℝ)..s, f x) ^ 2 ≤ sMax * ∫ x in (0 : ℝ)..s, f x ^ 2 :=
  (sq_integral_zero_le_mul_integral_sq hs hf hf_sq).trans
    (mul_le_mul_of_nonneg_right hle (integral_nonneg hs fun _ _ ↦ sq_nonneg _))

/-- Fundamental increment inequality on $[a, b]$ ($a \le b$):
$(f(b) - f(a))^2 \le (b - a)\int_a^b f'(x)^2\,\mathrm{d}x$. -/
theorem sq_sub_le_sub_mul_integral_deriv_sq {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hdf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b)
    (hint_sq : IntervalIntegrable (fun x ↦ f' x ^ 2) volume a b) :
    (f b - f a) ^ 2 ≤ (b - a) * ∫ x in a..b, f' x ^ 2 := by
  rw [← integral_eq_sub_of_hasDerivAt_of_le hab hf hdf hint]
  exact sq_integral_le_sub_mul_integral_sq hab hint hint_sq

private lemma integral_sq_mono_left {g : ℝ → ℝ} {s x : ℝ} (hx : x ∈ Icc 0 s)
    (hint_sq : IntervalIntegrable (fun y ↦ g y ^ 2) volume 0 s) :
    (∫ y in (0 : ℝ)..x, g y ^ 2) ≤ ∫ y in (0 : ℝ)..s, g y ^ 2 := by
  have h1 := hint_sq.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (hx.1.trans hx.2) ▸ hx))
  have h2 := hint_sq.mono_set (uIcc_subset_uIcc (uIcc_of_le (hx.1.trans hx.2) ▸ hx) right_mem_uIcc)
  have hnn : 0 ≤ ∫ y in x..s, g y ^ 2 := integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
  linarith [integral_add_adjacent_intervals h1 h2]

private lemma integral_sq_mono_right {g : ℝ → ℝ} {s x : ℝ} (hx : x ∈ Icc 0 s)
    (hint_sq : IntervalIntegrable (fun y ↦ g y ^ 2) volume 0 s) :
    (∫ y in x..s, g y ^ 2) ≤ ∫ y in (0 : ℝ)..s, g y ^ 2 := by
  have h1 := hint_sq.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (hx.1.trans hx.2) ▸ hx))
  have h2 := hint_sq.mono_set (uIcc_subset_uIcc (uIcc_of_le (hx.1.trans hx.2) ▸ hx) right_mem_uIcc)
  have hnn : 0 ≤ ∫ y in (0 : ℝ)..x, g y ^ 2 := integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
  linarith [integral_add_adjacent_intervals h1 h2]

section RegularOnIccZero

variable {f f' : ℝ → ℝ} {s sMax x : ℝ} (hs : 0 ≤ s) (hf : ContinuousOn f (Icc 0 s))
  (hdf : ∀ y ∈ Ioo 0 s, HasDerivAt f (f' y) y) (hint : IntervalIntegrable f' volume 0 s)
  (hint_sq : IntervalIntegrable (fun y ↦ f' y ^ 2) volume 0 s)

include hs hf hdf hint hint_sq

/-- Pointwise sharp left-pinned inequality on $[0, s]$ ($0 \le s$): if $f(0) = 0$, then for every
$x \in [0, s]$, $f(x)^2 \le x \int_0^s f'(y)^2\,\mathrm{d}y$. -/
theorem sq_le_self_mul_integral_deriv_sq_of_left_eq_zero (hf0 : f 0 = 0) (hx : x ∈ Icc 0 s) :
    f x ^ 2 ≤ x * ∫ y in (0 : ℝ)..s, f' y ^ 2 := by
  have hsub : uIcc 0 x ⊆ uIcc 0 s := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hs ▸ hx)
  have hinc := sq_sub_le_sub_mul_integral_deriv_sq hx.1 (hf.mono (Icc_subset_Icc_right hx.2))
    (fun y hy ↦ hdf y ⟨hy.1, hy.2.trans_le hx.2⟩) (hint.mono_set hsub) (hint_sq.mono_set hsub)
  rw [hf0, sub_zero, sub_zero] at hinc
  exact hinc.trans (mul_le_mul_of_nonneg_left (integral_sq_mono_left hx hint_sq) hx.1)

/-- Left-pinned Agmon inequality on $[0, s]$ ($0 \le s$): $f(0) = 0$ implies
$f(x)^2 \le s \int_0^s f'(y)^2\,\mathrm{d}y$ for all $x \in [0, s]$. -/
theorem sq_le_mul_integral_deriv_sq_of_left_eq_zero (hf0 : f 0 = 0) (hx : x ∈ Icc 0 s) :
    f x ^ 2 ≤ s * ∫ y in (0 : ℝ)..s, f' y ^ 2 :=
  (sq_le_self_mul_integral_deriv_sq_of_left_eq_zero hs hf hdf hint hint_sq hf0 hx).trans
    (mul_le_mul_of_nonneg_right hx.2 (integral_nonneg hs fun _ _ ↦ sq_nonneg _))

/-- Length-bounded left-pinned Agmon inequality on $[0, s]$ ($0 \le s \le s_{\max}$). -/
theorem sq_le_max_mul_integral_deriv_sq_of_left_eq_zero (hle : s ≤ sMax) (hf0 : f 0 = 0)
    (hx : x ∈ Icc 0 s) :
    f x ^ 2 ≤ sMax * ∫ y in (0 : ℝ)..s, f' y ^ 2 :=
  (sq_le_mul_integral_deriv_sq_of_left_eq_zero hs hf hdf hint hint_sq hf0 hx).trans
    (mul_le_mul_of_nonneg_right hle (integral_nonneg hs fun _ _ ↦ sq_nonneg _))

/-- Right-endpoint Agmon inequality on $[0, s]$ ($0 \le s \le s_{\max}$): if $f(0) = 0$, then
$f(s)^2 \le s_{\max} \int_0^s f'(x)^2\,\mathrm{d}x$. -/
theorem sq_right_le_max_mul_integral_deriv_sq_of_left_eq_zero (hle : s ≤ sMax) (hf0 : f 0 = 0) :
    f s ^ 2 ≤ sMax * ∫ y in (0 : ℝ)..s, f' y ^ 2 :=
  sq_le_max_mul_integral_deriv_sq_of_left_eq_zero hs hf hdf hint hint_sq hle hf0 ⟨hs, le_rfl⟩

/-- Pointwise sharp right-pinned inequality on $[0, s]$ ($0 \le s$): if $f(s) = 0$, then for every
$x \in [0, s]$, $f(x)^2 \le (s - x) \int_0^s f'(y)^2\,\mathrm{d}y$. -/
theorem sq_le_sub_mul_integral_deriv_sq_of_right_eq_zero (hfs : f s = 0) (hx : x ∈ Icc 0 s) :
    f x ^ 2 ≤ (s - x) * ∫ y in (0 : ℝ)..s, f' y ^ 2 := by
  have hsub : uIcc x s ⊆ uIcc 0 s := uIcc_subset_uIcc (uIcc_of_le hs ▸ hx) right_mem_uIcc
  have hinc := sq_sub_le_sub_mul_integral_deriv_sq hx.2 (hf.mono (Icc_subset_Icc_left hx.1))
    (fun y hy ↦ hdf y ⟨hx.1.trans_lt hy.1, hy.2⟩) (hint.mono_set hsub) (hint_sq.mono_set hsub)
  rw [hfs, zero_sub, neg_sq] at hinc
  exact hinc.trans (mul_le_mul_of_nonneg_left (integral_sq_mono_right hx hint_sq)
    (sub_nonneg.mpr hx.2))

/-- Right-pinned Agmon inequality on $[0, s]$ ($0 \le s$): $f(s) = 0$ implies
$f(x)^2 \le s \int_0^s f'(y)^2\,\mathrm{d}y$ for all $x \in [0, s]$. -/
theorem sq_le_mul_integral_deriv_sq_of_right_eq_zero (hfs : f s = 0) (hx : x ∈ Icc 0 s) :
    f x ^ 2 ≤ s * ∫ y in (0 : ℝ)..s, f' y ^ 2 :=
  (sq_le_sub_mul_integral_deriv_sq_of_right_eq_zero hs hf hdf hint hint_sq hfs hx).trans
    (mul_le_mul_of_nonneg_right (by linarith [hx.1]) (integral_nonneg hs fun _ _ ↦ sq_nonneg _))

/-- Length-bounded right-pinned Agmon inequality on $[0, s]$ ($0 \le s \le s_{\max}$). -/
theorem sq_le_max_mul_integral_deriv_sq_of_right_eq_zero (hle : s ≤ sMax) (hfs : f s = 0)
    (hx : x ∈ Icc 0 s) :
    f x ^ 2 ≤ sMax * ∫ y in (0 : ℝ)..s, f' y ^ 2 :=
  (sq_le_mul_integral_deriv_sq_of_right_eq_zero hs hf hdf hint hint_sq hfs hx).trans
    (mul_le_mul_of_nonneg_right hle (integral_nonneg hs fun _ _ ↦ sq_nonneg _))

/-- Left-pinned 1D Poincaré inequality on $[0, s]$ ($0 \le s$): if $f(0) = 0$, then
$\int_0^s f(x)^2\,\mathrm{d}x \le \frac{s^2}{2}\int_0^s f'(x)^2\,\mathrm{d}x$. -/
theorem integral_sq_le_half_sq_mul_integral_deriv_sq_of_left_eq_zero (hf0 : f 0 = 0) :
    (∫ y in (0 : ℝ)..s, f y ^ 2) ≤ (s ^ 2 / 2) * ∫ y in (0 : ℝ)..s, f' y ^ 2 := by
  set J : ℝ := ∫ y in (0 : ℝ)..s, f' y ^ 2
  have hf_sq : IntervalIntegrable (fun y ↦ f y ^ 2) volume 0 s :=
    (uIcc_of_le hs ▸ hf.pow 2).intervalIntegrable
  have hlin : IntervalIntegrable (fun y : ℝ ↦ y * J) volume 0 s :=
    (by fun_prop : Continuous fun y : ℝ ↦ y * J).intervalIntegrable 0 s
  have hmono := integral_mono_on hs hf_sq hlin fun y hy ↦
    sq_le_self_mul_integral_deriv_sq_of_left_eq_zero hs hf hdf hint hint_sq hf0 hy
  have heval : (∫ y in (0 : ℝ)..s, y * J) = (s ^ 2 / 2) * J := by
    rw [integral_mul_const, integral_id]; ring
  linarith

/-- Length-bounded left-pinned 1D Poincaré inequality on $[0, s]$ ($0 \le s \le s_{\max}$). -/
theorem integral_sq_le_half_max_sq_mul_integral_deriv_sq_of_left_eq_zero (hle : s ≤ sMax)
    (hf0 : f 0 = 0) :
    (∫ y in (0 : ℝ)..s, f y ^ 2) ≤ (sMax ^ 2 / 2) * ∫ y in (0 : ℝ)..s, f' y ^ 2 :=
  (integral_sq_le_half_sq_mul_integral_deriv_sq_of_left_eq_zero hs hf hdf hint hint_sq hf0).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg hs fun _ _ ↦ sq_nonneg _))

/-- Right-pinned 1D Poincaré inequality on $[0, s]$ ($0 \le s$): if $f(s) = 0$, then
$\int_0^s f(x)^2\,\mathrm{d}x \le \frac{s^2}{2}\int_0^s f'(x)^2\,\mathrm{d}x$. -/
theorem integral_sq_le_half_sq_mul_integral_deriv_sq_of_right_eq_zero (hfs : f s = 0) :
    (∫ y in (0 : ℝ)..s, f y ^ 2) ≤ (s ^ 2 / 2) * ∫ y in (0 : ℝ)..s, f' y ^ 2 := by
  set J : ℝ := ∫ y in (0 : ℝ)..s, f' y ^ 2
  have hf_sq : IntervalIntegrable (fun y ↦ f y ^ 2) volume 0 s :=
    (uIcc_of_le hs ▸ hf.pow 2).intervalIntegrable
  have hlin : IntervalIntegrable (fun y : ℝ ↦ (s - y) * J) volume 0 s :=
    (by fun_prop : Continuous fun y : ℝ ↦ (s - y) * J).intervalIntegrable 0 s
  have hmono := integral_mono_on hs hf_sq hlin fun y hy ↦
    sq_le_sub_mul_integral_deriv_sq_of_right_eq_zero hs hf hdf hint hint_sq hfs hy
  have heval : (∫ y in (0 : ℝ)..s, (s - y) * J) = (s ^ 2 / 2) * J := by
    have hid : IntervalIntegrable (fun y : ℝ ↦ y) volume 0 s :=
      (by fun_prop : Continuous fun y : ℝ ↦ y).intervalIntegrable 0 s
    rw [integral_mul_const, integral_sub intervalIntegrable_const hid, integral_const,
      smul_eq_mul, integral_id]
    ring
  linarith

/-- Length-bounded right-pinned 1D Poincaré inequality on $[0, s]$ ($0 \le s \le s_{\max}$). -/
theorem integral_sq_le_half_max_sq_mul_integral_deriv_sq_of_right_eq_zero (hle : s ≤ sMax)
    (hfs : f s = 0) :
    (∫ y in (0 : ℝ)..s, f y ^ 2) ≤ (sMax ^ 2 / 2) * ∫ y in (0 : ℝ)..s, f' y ^ 2 :=
  (integral_sq_le_half_sq_mul_integral_deriv_sq_of_right_eq_zero hs hf hdf hint hint_sq hfs).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg hs fun _ _ ↦ sq_nonneg _))

/-- Pointwise inhomogeneous left-trace inequality on $[0, s]$ ($0 \le s$):
$f(x)^2 \le 2 f(0)^2 + 2 x \int_0^s f'(y)^2\,\mathrm{d}y$ for every $x \in [0, s]$. -/
theorem sq_le_two_mul_left_add_two_mul_self_mul_integral_deriv_sq (hx : x ∈ Icc 0 s) :
    f x ^ 2 ≤ 2 * f 0 ^ 2 + 2 * x * ∫ y in (0 : ℝ)..s, f' y ^ 2 := by
  have hsub : uIcc 0 x ⊆ uIcc 0 s := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hs ▸ hx)
  have hinc := sq_sub_le_sub_mul_integral_deriv_sq hx.1 (hf.mono (Icc_subset_Icc_right hx.2))
    (fun y hy ↦ hdf y ⟨hy.1, hy.2.trans_le hx.2⟩) (hint.mono_set hsub) (hint_sq.mono_set hsub)
  rw [sub_zero] at hinc
  have hle : (f x - f 0) ^ 2 ≤ x * ∫ y in (0 : ℝ)..s, f' y ^ 2 :=
    hinc.trans (mul_le_mul_of_nonneg_left (integral_sq_mono_left hx hint_sq) hx.1)
  nlinarith [sq_nonneg (f x - 2 * f 0)]

/-- Right-endpoint inhomogeneous left-trace inequality on $[0, s]$ ($0 \le s$):
$f(s)^2 \le 2 f(0)^2 + 2 s \int_0^s f'(x)^2\,\mathrm{d}x$. -/
theorem sq_right_le_two_mul_left_add_two_mul_integral_deriv_sq :
    f s ^ 2 ≤ 2 * f 0 ^ 2 + 2 * s * ∫ y in (0 : ℝ)..s, f' y ^ 2 :=
  sq_le_two_mul_left_add_two_mul_self_mul_integral_deriv_sq hs hf hdf hint hint_sq ⟨hs, le_rfl⟩

/-- Integral inhomogeneous left-trace Poincaré inequality on $[0, s]$ ($0 \le s$):
$\int_0^s f(x)^2\,\mathrm{d}x \le 2 s f(0)^2 + s^2 \int_0^s f'(x)^2\,\mathrm{d}x$. -/
theorem integral_sq_le_two_mul_left_add_sq_mul_integral_deriv_sq :
    (∫ y in (0 : ℝ)..s, f y ^ 2) ≤ 2 * s * f 0 ^ 2 + s ^ 2 * ∫ y in (0 : ℝ)..s, f' y ^ 2 := by
  set J : ℝ := ∫ y in (0 : ℝ)..s, f' y ^ 2
  have hf_sq : IntervalIntegrable (fun y ↦ f y ^ 2) volume 0 s :=
    (uIcc_of_le hs ▸ hf.pow 2).intervalIntegrable
  have hlin : IntervalIntegrable (fun y : ℝ ↦ 2 * y * J) volume 0 s :=
    (by fun_prop : Continuous fun y : ℝ ↦ 2 * y * J).intervalIntegrable 0 s
  have hmono := integral_mono_on hs hf_sq (intervalIntegrable_const.add hlin) fun y hy ↦
    sq_le_two_mul_left_add_two_mul_self_mul_integral_deriv_sq hs hf hdf hint hint_sq hy
  have h2 : (∫ y in (0 : ℝ)..s, 2 * y * J) = s ^ 2 * J := by
    rw [integral_congr fun (_ : ℝ) _ ↦ show 2 * _ * J = (2 * J) * _ by ring,
      integral_const_mul, integral_id]
    ring
  rw [integral_add intervalIntegrable_const hlin, integral_const, smul_eq_mul,
    sub_zero, h2] at hmono
  linarith

end RegularOnIccZero

end intervalIntegral

end PoincareAgmonInequalities

section HeatFluxAndMovingWedge

open MeasureTheory Set Filter Topology

namespace intervalIntegral

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {F f : ℝ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hderiv : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt F (f τ) (Icc t₁ t₂) τ)
    (hf : ContinuousOn f (Icc t₁ t₂)) :
    (∫ τ in t₁..t₂, f τ) = F t₂ - F t₁ :=
  integral_eq_sub_of_hasDerivAt_of_le ht (fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hderiv τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (uIcc_of_le ht ▸ hf).intervalIntegrable

/-- Rectangular space-time heat-flux balance on $[a, b] \times [t_1, t_2]$ ($a \le b$,
$t_1 \le t_2$):
$\int_a^b u(x, t_2)\,\mathrm{d}x - \int_a^b u(x, t_1)\,\mathrm{d}x =
\int_{t_1}^{t_2} (u_x(b, \tau) - u_x(a, \tau))\,\mathrm{d}\tau$. -/
theorem integral_heat_flux_fixed_interval {u ux ut : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hab : a ≤ b) (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc t₁ t₂))
    (hux : ContinuousOn (Function.uncurry ux) (Icc a b ×ˢ Icc t₁ t₂))
    (hut : ContinuousOn (Function.uncurry ut) (Icc a b ×ˢ Icc t₁ t₂))
    (hd_time : ∀ x ∈ Icc a b, ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun θ ↦ u x θ) (ut x τ) (Icc t₁ t₂) τ)
    (h_heat : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo a b, HasDerivAt (fun y ↦ ux y τ) (ut x τ) x) :
    (∫ x in a..b, u x t₂) - (∫ x in a..b, u x t₁) = ∫ τ in t₁..t₂, (ux b τ - ux a τ) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  let G : ℝ → ℝ := fun τ ↦ ∫ x in a..b, u x τ
  have hG_deriv : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt G (ux b τ - ux a τ) (Icc t₁ t₂) τ := by
    intro τ hτ
    have hleib := hasDerivWithinAt_integral_upper_of_continuousOn (s := fun _ ↦ b) (s' := 0)
      hu hut hd_time ha hτ (Eventually.of_forall fun _ ↦ hb)
      (hasDerivWithinAt_const τ (Icc t₁ t₂) b)
    have hftc : (∫ x in a..b, ut x τ) = ux b τ - ux a τ :=
      integral_eq_sub_of_hasDerivAt_of_le hab (continuousOn_slice_left hux hτ) (h_heat τ hτ)
        (intervalIntegrable_slice_left hut ha hb hτ)
    exact hleib.congr_deriv (by rw [mul_zero, zero_add, hftc])
  have hflux_cont : ContinuousOn (fun τ ↦ ux b τ - ux a τ) (Icc t₁ t₂) :=
    (hux.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hb, hτ⟩).sub
      (hux.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨ha, hτ⟩)
  exact (integral_eq_sub_of_hasDerivWithinAt_Icc ht hG_deriv hflux_cont).symm

section MovingWedge

variable {u ux ut : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {A B t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
  (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc t₁ t₂))
  (hux : ContinuousOn (Function.uncurry ux) (Icc A B ×ˢ Icc t₁ t₂))
  (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc t₁ t₂))
  (hd_time : ∀ x ∈ Icc A B, ∀ τ ∈ Icc t₁ t₂,
    HasDerivWithinAt (fun θ ↦ u x θ) (ut x τ) (Icc t₁ t₂) τ)
  (hs_mem : MapsTo s (Icc t₁ t₂) (Icc A B))

include ht hu hux hut hd_time hs_mem

private lemma hasDerivWithinAt_lower_heat_flux {τ s' : ℝ} (hτ : τ ∈ Icc t₁ t₂)
    (hs_le : s τ ≤ s t₂) (hds : HasDerivWithinAt s s' (Icc t₁ t₂) τ)
    (h_heat : ∀ x ∈ Ioo (s τ) (s t₂), HasDerivAt (fun y ↦ ux y τ) (ut x τ) x) :
    HasDerivWithinAt (fun θ ↦ ∫ x in (s θ)..(s t₂), u x θ)
      (-u (s τ) τ * s' + (ux (s t₂) τ - ux (s τ) τ)) (Icc t₁ t₂) τ := by
  have hst₂ : s t₂ ∈ Icc A B := hs_mem ⟨ht, le_rfl⟩
  have hsτ : s τ ∈ Icc A B := hs_mem hτ
  have hleib := hasDerivWithinAt_integral_lower_of_continuousOn hu hut hd_time hst₂ hτ
    (eventually_mem_nhdsWithin.mono fun _ hθ ↦ hs_mem hθ) hds
  have hftc : (∫ x in (s τ)..(s t₂), ut x τ) = ux (s t₂) τ - ux (s τ) τ :=
    integral_eq_sub_of_hasDerivAt_of_le hs_le
      ((continuousOn_slice_left hux hτ).mono (Icc_subset_Icc hsτ.1 hst₂.2))
      h_heat (intervalIntegrable_slice_left hut hsτ hst₂ hτ)
  exact hleib.congr_deriv (by rw [hftc])

/-- Fundamental moving-wedge space-time heat-flux identity on $[A, B] \times [t_1, t_2]$ using
only the relative derivative `HasDerivWithinAt s (s' τ) (Icc t₁ t₂) τ`:
$\int_{t_1}^{t_2} (u_x(s(t_2), \tau) - u_x(s(\tau), \tau))\,\mathrm{d}\tau =
\int_{t_1}^{t_2} u(s(\tau), \tau)\,s'(\tau)\,\mathrm{d}\tau -
\int_{s(t_1)}^{s(t_2)} u(x, t_1)\,\mathrm{d}x$. -/
theorem integral_heat_flux_moving_wedge {s' : ℝ → ℝ}
    (hs_le_end : ∀ τ ∈ Icc t₁ t₂, s τ ≤ s t₂) (hs' : ContinuousOn s' (Icc t₁ t₂))
    (hds : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt s (s' τ) (Icc t₁ t₂) τ)
    (h_heat : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo (s τ) (s t₂),
      HasDerivAt (fun y ↦ ux y τ) (ut x τ) x) :
    (∫ τ in t₁..t₂, (ux (s t₂) τ - ux (s τ) τ)) =
      (∫ τ in t₁..t₂, u (s τ) τ * s' τ) - ∫ x in (s t₁)..(s t₂), u x t₁ := by
  have hs_cont : ContinuousOn s (Icc t₁ t₂) := fun τ hτ ↦ (hds τ hτ).continuousWithinAt
  let H : ℝ → ℝ := fun τ ↦ ∫ x in (s τ)..(s t₂), u x τ
  have hH_deriv : ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt H (-u (s τ) τ * s' τ + (ux (s t₂) τ - ux (s τ) τ)) (Icc t₁ t₂) τ :=
    fun τ hτ ↦ hasDerivWithinAt_lower_heat_flux ht hu hux hut hd_time hs_mem hτ
      (hs_le_end τ hτ) (hds τ hτ) (h_heat τ hτ)
  have hu_s_cont : ContinuousOn (fun τ ↦ u (s τ) τ) (Icc t₁ t₂) :=
    hu.comp (hs_cont.prodMk continuousOn_id) fun _ hτ ↦ ⟨hs_mem hτ, hτ⟩
  have hflux_cont : ContinuousOn (fun τ ↦ ux (s t₂) τ - ux (s τ) τ) (Icc t₁ t₂) :=
    (hux.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hs_mem ⟨ht, le_rfl⟩, hτ⟩).sub
      (hux.comp (hs_cont.prodMk continuousOn_id) fun _ hτ ↦ ⟨hs_mem hτ, hτ⟩)
  have hneg_cont : ContinuousOn (fun τ ↦ -u (s τ) τ * s' τ) (Icc t₁ t₂) := hu_s_cont.neg.mul hs'
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc ht hH_deriv (hneg_cont.add hflux_cont)
  have hHt₂ : H t₂ = 0 := integral_same
  have hneg_eq : (∫ τ in t₁..t₂, -u (s τ) τ * s' τ) = -(∫ τ in t₁..t₂, u (s τ) τ * s' τ) := by
    rw [← integral_neg]; exact integral_congr fun _ _ ↦ by ring
  rw [integral_add (uIcc_of_le ht ▸ hneg_cont).intervalIntegrable
    (uIcc_of_le ht ▸ hflux_cont).intervalIntegrable, hHt₂, hneg_eq] at hftc
  linarith

/-- Moving-wedge heat-flux identity via a continuous left inverse $\sigma$ of $s$ on
$s([t_1, t_2])$ into $[t_1, t_2]$, using only relative `HasDerivWithinAt s (s' τ) (Icc t₁ t₂) τ`. -/
theorem integral_heat_flux_moving_wedge_of_left_inv {s' σ : ℝ → ℝ}
    (hs_le_end : ∀ τ ∈ Icc t₁ t₂, s τ ≤ s t₂) (hs' : ContinuousOn s' (Icc t₁ t₂))
    (hds : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt s (s' τ) (Icc t₁ t₂) τ)
    (h_heat : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo (s τ) (s t₂),
      HasDerivAt (fun y ↦ ux y τ) (ut x τ) x)
    (hσ_cont : ContinuousOn σ (s '' Icc t₁ t₂))
    (hσ_mem : MapsTo σ (s '' Icc t₁ t₂) (Icc t₁ t₂))
    (hσ_inv : ∀ τ ∈ Icc t₁ t₂, σ (s τ) = τ) :
    (∫ τ in t₁..t₂, (ux (s t₂) τ - ux (s τ) τ)) =
      ∫ x in (s t₁)..(s t₂), (u x (σ x) - u x t₁) := by
  have hs_cont : ContinuousOn s (Icc t₁ t₂) := fun τ hτ ↦ (hds τ hτ).continuousWithinAt
  have hbase := integral_heat_flux_moving_wedge ht hu hux hut hd_time hs_mem hs_le_end hs' hds
    h_heat
  let g : ℝ → ℝ := fun x ↦ u x (σ x)
  have hg_cont : ContinuousOn g (s '' Icc t₁ t₂) :=
    hu.comp (continuousOn_id.prodMk hσ_cont) fun x hx ↦ by
      rcases hx with ⟨τ, hτ, rfl⟩; exact ⟨hs_mem hτ, hσ_mem ⟨τ, hτ, rfl⟩⟩
  have hcov : (∫ τ in t₁..t₂, (g ∘ s) τ * s' τ) = ∫ x in (s t₁)..(s t₂), g x :=
    integral_comp_mul_deriv'' (uIcc_of_le ht ▸ hs_cont)
      (fun τ hτ ↦ by
        rw [min_eq_left ht, max_eq_right ht] at hτ
        exact ((hds τ (Ioo_subset_Icc_self hτ)).hasDerivAt
          (Icc_mem_nhds hτ.1 hτ.2)).hasDerivWithinAt)
      (uIcc_of_le ht ▸ hs') (uIcc_of_le ht ▸ hg_cont)
  have hcongr : (∫ τ in t₁..t₂, u (s τ) τ * s' τ) = ∫ τ in t₁..t₂, (g ∘ s) τ * s' τ :=
    integral_congr fun τ hτ ↦ by
      dsimp only [Function.comp_apply, g]; rw [hσ_inv τ (uIcc_of_le ht ▸ hτ)]
  have hsub_img : uIcc (s t₁) (s t₂) ⊆ s '' Icc t₁ t₂ := by
    rw [uIcc_of_le (hs_le_end t₁ ⟨le_rfl, ht⟩)]; exact intermediate_value_Icc ht hs_cont
  have hg_int : IntervalIntegrable g volume (s t₁) (s t₂) :=
    (hg_cont.mono hsub_img).intervalIntegrable
  have hu_int : IntervalIntegrable (fun x ↦ u x t₁) volume (s t₁) (s t₂) :=
    intervalIntegrable_slice_left hu (hs_mem ⟨le_rfl, ht⟩) (hs_mem ⟨ht, le_rfl⟩) ⟨le_rfl, ht⟩
  rw [hbase, hcongr, hcov, ← integral_sub hg_int hu_int]

/-- Automatic moving-wedge heat-flux identity when $s$ is strictly increasing on $[t_1, t_2]$,
constructing the continuous left inverse canonically via `Function.invFunOn s (Icc t₁ t₂)`. -/
theorem integral_heat_flux_moving_wedge_of_strictMonoOn {s' : ℝ → ℝ}
    (hs_mono : StrictMonoOn s (Icc t₁ t₂)) (hs' : ContinuousOn s' (Icc t₁ t₂))
    (hds : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt s (s' τ) (Icc t₁ t₂) τ)
    (h_heat : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo (s τ) (s t₂),
      HasDerivAt (fun y ↦ ux y τ) (ut x τ) x) :
    (∫ τ in t₁..t₂, (ux (s t₂) τ - ux (s τ) τ)) =
      ∫ x in (s t₁)..(s t₂), (u x (Function.invFunOn s (Icc t₁ t₂) x) - u x t₁) := by
  have hs_cont : ContinuousOn s (Icc t₁ t₂) := fun τ hτ ↦ (hds τ hτ).continuousWithinAt
  have hσ_cont := continuousOn_invFunOn_of_isCompact isCompact_Icc hs_cont hs_mono.injOn
  have hσ_mem : MapsTo (Function.invFunOn s (Icc t₁ t₂)) (s '' Icc t₁ t₂) (Icc t₁ t₂) := by
    rintro _ ⟨τ, hτ, rfl⟩; rw [hs_mono.injOn.leftInvOn_invFunOn hτ]; exact hτ
  exact integral_heat_flux_moving_wedge_of_left_inv ht hu hux hut hd_time hs_mem
    (fun τ hτ ↦ hs_mono.monotoneOn hτ ⟨ht, le_rfl⟩ hτ.2) hs' hds h_heat
    hσ_cont hσ_mem fun τ hτ ↦ hs_mono.injOn.leftInvOn_invFunOn hτ

/-- Moving-wedge heat-flux identity when the state vanishes on the moving interface
($u(s(\tau), \tau) = 0$ on $[t_1, t_2]$): requires only relative differentiability of $s$
(no monotonicity or continuity of $s'$ needed). -/
theorem integral_heat_flux_moving_wedge_of_interface_eq_zero
    (hs_le_end : ∀ τ ∈ Icc t₁ t₂, s τ ≤ s t₂)
    (hs_diff : ∀ τ ∈ Icc t₁ t₂, DifferentiableWithinAt ℝ s (Icc t₁ t₂) τ)
    (h_heat : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo (s τ) (s t₂),
      HasDerivAt (fun y ↦ ux y τ) (ut x τ) x)
    (hu_zero : ∀ τ ∈ Icc t₁ t₂, u (s τ) τ = 0) :
    (∫ τ in t₁..t₂, (ux (s t₂) τ - ux (s τ) τ)) = -∫ x in (s t₁)..(s t₂), u x t₁ := by
  have hs_cont : ContinuousOn s (Icc t₁ t₂) := fun τ hτ ↦ (hs_diff τ hτ).continuousWithinAt
  let H : ℝ → ℝ := fun τ ↦ ∫ x in (s τ)..(s t₂), u x τ
  have hH_deriv : ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt H (ux (s t₂) τ - ux (s τ) τ) (Icc t₁ t₂) τ := fun τ hτ ↦
    (hasDerivWithinAt_lower_heat_flux ht hu hux hut hd_time hs_mem hτ (hs_le_end τ hτ)
      (hs_diff τ hτ).hasDerivWithinAt (h_heat τ hτ)).congr_deriv (by rw [hu_zero τ hτ]; ring)
  have hflux_cont : ContinuousOn (fun τ ↦ ux (s t₂) τ - ux (s τ) τ) (Icc t₁ t₂) :=
    (hux.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hs_mem ⟨ht, le_rfl⟩, hτ⟩).sub
      (hux.comp (hs_cont.prodMk continuousOn_id) fun _ hτ ↦ ⟨hs_mem hτ, hτ⟩)
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc ht hH_deriv hflux_cont
  have hHt₂ : H t₂ = 0 := integral_same
  rwa [hHt₂, zero_sub] at hftc

/-- Monotonicity-free moving-upper conservation balance on $[A, B] \times [t_1, t_2]$:
if $u(s(\tau), \tau) = 0$, $\partial_x u_x = u_t$ on $(a, s(\tau))$, $s$ is relatively
differentiable on $[t_1, t_2]$ with $a \le s(\tau) \in [A, B]$, and
$\dot{\vartheta}(\tau) = -u_x(s(\tau), \tau)$ within $[t_1, t_2]$, then
$\int_a^{s(t_2)} u(x, t_2)\,\mathrm{d}x + \vartheta(t_2) =
\int_a^{s(t_1)} u(x, t_1)\,\mathrm{d}x + \vartheta(t_1) -
\int_{t_1}^{t_2} u_x(a, \tau)\,\mathrm{d}\tau$. -/
theorem integral_moving_upper_flux_balance {ϑ : ℝ → ℝ} {a : ℝ} (ha : a ∈ Icc A B)
    (hs_ge : ∀ τ ∈ Icc t₁ t₂, a ≤ s τ)
    (hs_diff : ∀ τ ∈ Icc t₁ t₂, DifferentiableWithinAt ℝ s (Icc t₁ t₂) τ)
    (h_heat : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo a (s τ), HasDerivAt (fun y ↦ ux y τ) (ut x τ) x)
    (hu_zero : ∀ τ ∈ Icc t₁ t₂, u (s τ) τ = 0)
    (hϑ : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt ϑ (-ux (s τ) τ) (Icc t₁ t₂) τ) :
    (∫ x in a..(s t₂), u x t₂) + ϑ t₂ =
      (∫ x in a..(s t₁), u x t₁) + ϑ t₁ - ∫ τ in t₁..t₂, ux a τ := by
  let Φ : ℝ → ℝ := fun τ ↦ (∫ x in a..(s τ), u x τ) + ϑ τ
  have hΦ_deriv : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt Φ (-ux a τ) (Icc t₁ t₂) τ := by
    intro τ hτ
    have hleib := hasDerivWithinAt_integral_upper_of_continuousOn hu hut hd_time ha hτ
      (eventually_mem_nhdsWithin.mono fun _ hθ ↦ hs_mem hθ) (hs_diff τ hτ).hasDerivWithinAt
    have hftc : (∫ x in a..(s τ), ut x τ) = ux (s τ) τ - ux a τ :=
      integral_eq_sub_of_hasDerivAt_of_le (hs_ge τ hτ)
        ((continuousOn_slice_left hux hτ).mono (Icc_subset_Icc ha.1 (hs_mem hτ).2))
        (h_heat τ hτ) (intervalIntegrable_slice_left hut ha (hs_mem hτ) hτ)
    exact (hleib.add (hϑ τ hτ)).congr_deriv (by rw [hu_zero τ hτ, hftc]; ring)
  have hflux_cont : ContinuousOn (fun τ ↦ -ux a τ) (Icc t₁ t₂) :=
    (hux.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨ha, hτ⟩).neg
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc ht hΦ_deriv hflux_cont
  rw [integral_neg] at hftc
  linarith

end MovingWedge

end intervalIntegral

end HeatFluxAndMovingWedge

section Witnesses

open MeasureTheory Set

private lemma hasDerivAt_exp_shift_x (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (t + 1 - y)) (-Real.exp (t + 1 - x)) x :=
  ((Real.hasDerivAt_exp _).comp x
    (by simpa using (hasDerivAt_id x).const_sub (t + 1))).congr_deriv (by ring)

private lemma hasDerivAt_exp_shift_t (x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (τ + 1 - x)) (Real.exp (t + 1 - x)) t :=
  ((Real.hasDerivAt_exp _).comp t
    (by simpa using ((hasDerivAt_id t).add_const 1).sub_const x)).congr_deriv (by ring)

private lemma continuous_exp_shift : Continuous (fun p : ℝ × ℝ ↦ Real.exp (p.2 + 1 - p.1)) :=
  Real.continuous_exp.comp ((continuous_snd.add continuous_const).sub continuous_fst)

/-- Active witness for `eq_neg_mul_of_moving_interface_eq_zero_Icc` using the traveling wave
$u(x, t) = e^{t + 1 - x} - 1$ vanishing along $s(t) = t + 1$ on $[0, 2] \times [0, 1]$. -/
theorem moving_interface_chain_rule_exp_witness (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    Real.exp (t₀ + 1 - (t₀ + 1)) = -(1 : ℝ) * (-Real.exp (t₀ + 1 - (t₀ + 1))) :=
  eq_neg_mul_of_moving_interface_eq_zero_Icc (w := fun x t ↦ Real.exp (t + 1 - x) - 1)
    (wx := fun x t ↦ -Real.exp (t + 1 - x)) (wt := fun x t ↦ Real.exp (t + 1 - x))
    (s := fun t ↦ t + 1) (A := 0) (B := 2) (t₁ := 0) (t₂ := 1) (t₀ := t₀) (s' := 1) zero_lt_one
    continuous_exp_shift.neg.continuousOn continuous_exp_shift.continuousOn
    (fun x _ t _ ↦ ((hasDerivAt_exp_shift_x t x).sub_const 1).hasDerivWithinAt)
    (fun x _ t _ ↦ ((hasDerivAt_exp_shift_t x t).sub_const 1).hasDerivWithinAt)
    (fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht₀
    ((hasDerivAt_id t₀).add_const 1).hasDerivWithinAt
    (fun _ _ ↦ by ring_nf; simp)

namespace intervalIntegral

/-- Active positive witness and sharpness check for the left-pinned Agmon and Poincaré inequalities
on $[0, 1]$: for $f(x) = x$, equality holds in Agmon ($1^2 = 1 \cdot \int_0^1 1^2$) and
$\int_0^1 x^2\,\mathrm{d}x = \frac{1}{3} \le \frac{1^2}{2}\int_0^1 1^2\,\mathrm{d}x$. -/
theorem poincare_agmon_linear_witness :
    ((1 : ℝ) ^ 2 = (1 : ℝ) * ∫ _x in (0 : ℝ)..1, (1 : ℝ) ^ 2) ∧
      (∫ x in (0 : ℝ)..1, x ^ 2) = (1 / 3 : ℝ) ∧
      (∫ x in (0 : ℝ)..1, x ^ 2) ≤ ((1 : ℝ) ^ 2 / 2) * ∫ _x in (0 : ℝ)..1, (1 : ℝ) ^ 2 := by
  have hpoinc := integral_sq_le_half_sq_mul_integral_deriv_sq_of_left_eq_zero
    (f := fun x : ℝ ↦ x) (f' := fun _ ↦ (1 : ℝ)) (s := 1) zero_le_one
    continuousOn_id (fun x _ ↦ hasDerivAt_id x) intervalIntegrable_const intervalIntegrable_const
    rfl
  refine ⟨by simp, ?_, hpoinc⟩
  rw [integral_pow]; norm_num

/-- Sharpness counterexample showing endpoint pinning cannot be omitted: for $f(x) = 1$ on
$[0, 1]$ ($f' \equiv 0$, $f(0) = 1 \neq 0$), both the pointwise Agmon bound and the $L^2$ Poincaré
bound fail for every constant $C \in \mathbb{R}$, whereas the inhomogeneous left-trace bounds
hold. -/
theorem poincare_agmon_sharpness_without_pinning :
    (∀ C : ℝ, ¬ ((1 : ℝ) ^ 2 ≤ C * ∫ _x in (0 : ℝ)..1, (0 : ℝ) ^ 2) ∧
      ¬ ((∫ _x in (0 : ℝ)..1, (1 : ℝ) ^ 2) ≤ C * ∫ _x in (0 : ℝ)..1, (0 : ℝ) ^ 2)) ∧
      ((1 : ℝ) ^ 2 ≤ 2 * (1 : ℝ) ^ 2 + 2 * 1 * ∫ _x in (0 : ℝ)..1, (0 : ℝ) ^ 2) ∧
      ((∫ _x in (0 : ℝ)..1, (1 : ℝ) ^ 2) ≤
        2 * 1 * (1 : ℝ) ^ 2 + 1 ^ 2 * ∫ _x in (0 : ℝ)..1, (0 : ℝ) ^ 2) := by
  have h1 := sq_right_le_two_mul_left_add_two_mul_integral_deriv_sq
    (f := fun _ : ℝ ↦ (1 : ℝ)) (f' := fun _ ↦ (0 : ℝ)) (s := 1) zero_le_one
    continuousOn_const (fun x _ ↦ hasDerivAt_const x (1 : ℝ)) intervalIntegrable_const
    intervalIntegrable_const
  have h2 := integral_sq_le_two_mul_left_add_sq_mul_integral_deriv_sq
    (f := fun _ : ℝ ↦ (1 : ℝ)) (f' := fun _ ↦ (0 : ℝ)) (s := 1) zero_le_one
    continuousOn_const (fun x _ ↦ hasDerivAt_const x (1 : ℝ)) intervalIntegrable_const
    intervalIntegrable_const
  refine ⟨fun C ↦ ⟨?_, ?_⟩, h1, h2⟩ <;> norm_num

/-- Active witness for `integral_moving_upper_flux_balance` using the traveling wave
$u(x, t) = e^{t + 1 - x} - 1$, $s(t) = t + 1$, and $\vartheta(t) = t + 1$ on
$[0, 2] \times [0, 1]$. -/
theorem integral_moving_upper_flux_balance_exp_witness :
    (∫ x in (0 : ℝ)..(2 : ℝ), (Real.exp (1 + 1 - x) - 1)) + (1 + 1) =
      (∫ x in (0 : ℝ)..(1 : ℝ), (Real.exp (0 + 1 - x) - 1)) + (0 + 1) -
        ∫ τ in (0 : ℝ)..(1 : ℝ), (-Real.exp (τ + 1 - 0)) := by
  let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (t + 1 - x) - 1
  let ux : ℝ → ℝ → ℝ := fun x t ↦ -Real.exp (t + 1 - x)
  let ut : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (t + 1 - x)
  let s : ℝ → ℝ := fun t ↦ t + 1
  have hu_c : ContinuousOn (Function.uncurry u) (Icc 0 2 ×ˢ Icc 0 1) :=
    (continuous_exp_shift.sub continuous_const).continuousOn
  have hbal := integral_moving_upper_flux_balance (u := u) (ux := ux) (ut := ut) (s := s) (ϑ := s)
    (A := 0) (B := 2) (t₁ := 0) (t₂ := 1) (a := 0) zero_le_one
    hu_c continuous_exp_shift.neg.continuousOn continuous_exp_shift.continuousOn
    (fun x _ τ _ ↦ ((hasDerivAt_exp_shift_t x τ).sub_const 1).hasDerivWithinAt)
    (fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) ⟨le_rfl, by norm_num⟩
    (fun _ hτ ↦ by dsimp only [s]; linarith [hτ.1])
    (fun τ _ ↦ ((hasDerivAt_id τ).add_const 1).differentiableAt.differentiableWithinAt)
    (fun τ _ x _ ↦ (hasDerivAt_exp_shift_x τ x).neg.congr_deriv (by ring))
    (fun _ _ ↦ by dsimp only [u, s]; ring_nf; simp)
    (fun τ _ ↦ by
      have h1 : -ux (s τ) τ = 1 := by dsimp only [ux, s]; ring_nf; simp
      rw [h1]; exact ((hasDerivAt_id τ).add_const 1).hasDerivWithinAt)
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  have h1 : (0 : ℝ) + 1 = 1 := zero_add 1
  simpa only [u, ux, s, h1, h2] using hbal

/-- Active witness for both `integral_heat_flux_moving_wedge_of_strictMonoOn` (nonzero interface
value $u(x, t) = e^{t + 1 - x}$) and `integral_heat_flux_moving_wedge_of_interface_eq_zero`
(zero interface value $u(x, t) = e^{t + 1 - x} - 1$) along $s(t) = t + 1$ on
$[0, 2] \times [0, 1]$. -/
theorem integral_heat_flux_moving_wedge_exp_witness :
    ((∫ τ in (0 : ℝ)..(1 : ℝ), (-Real.exp (τ + 1 - 2) - (-Real.exp (τ + 1 - (τ + 1))))) =
      ∫ x in (1 : ℝ)..(2 : ℝ),
        (Real.exp (Function.invFunOn (fun t : ℝ ↦ t + 1) (Icc 0 1) x + 1 - x) -
          Real.exp (0 + 1 - x))) ∧
      ((∫ τ in (0 : ℝ)..(1 : ℝ), (-Real.exp (τ + 1 - 2) - (-Real.exp (τ + 1 - (τ + 1))))) =
        -∫ x in (1 : ℝ)..(2 : ℝ), (Real.exp (0 + 1 - x) - 1)) := by
  let u0 : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (t + 1 - x) - 1
  let ux : ℝ → ℝ → ℝ := fun x t ↦ -Real.exp (t + 1 - x)
  let ut : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (t + 1 - x)
  let s : ℝ → ℝ := fun t ↦ t + 1
  have hu0_c : ContinuousOn (Function.uncurry u0) (Icc 0 2 ×ˢ Icc 0 1) :=
    (continuous_exp_shift.sub continuous_const).continuousOn
  have hheat : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ioo (s τ) (s 1),
      HasDerivAt (fun y ↦ ux y τ) (ut x τ) x := fun τ _ x _ ↦
    (hasDerivAt_exp_shift_x τ x).neg.congr_deriv (by ring)
  have hsmem : MapsTo s (Icc 0 1) (Icc 0 2) := fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hmono : StrictMonoOn s (Icc 0 1) := fun _ _ _ _ h ↦ by dsimp only [s]; linarith
  have h1 := integral_heat_flux_moving_wedge_of_strictMonoOn (u := ut) (ux := ux) (ut := ut)
    (s := s) (s' := fun _ ↦ 1) (A := 0) (B := 2) (t₁ := 0) (t₂ := 1) zero_le_one
    continuous_exp_shift.continuousOn continuous_exp_shift.neg.continuousOn
    continuous_exp_shift.continuousOn
    (fun x _ τ _ ↦ (hasDerivAt_exp_shift_t x τ).hasDerivWithinAt) hsmem hmono continuousOn_const
    (fun τ _ ↦ ((hasDerivAt_id τ).add_const 1).hasDerivWithinAt) hheat
  have h2 := integral_heat_flux_moving_wedge_of_interface_eq_zero (u := u0) (ux := ux) (ut := ut)
    (s := s) (A := 0) (B := 2) (t₁ := 0) (t₂ := 1) zero_le_one
    hu0_c continuous_exp_shift.neg.continuousOn continuous_exp_shift.continuousOn
    (fun x _ τ _ ↦ ((hasDerivAt_exp_shift_t x τ).sub_const 1).hasDerivWithinAt)
    hsmem (fun _ hτ ↦ by dsimp only [s]; linarith [hτ.2])
    (fun τ _ ↦ ((hasDerivAt_id τ).add_const 1).differentiableAt.differentiableWithinAt)
    hheat (fun _ _ ↦ by dsimp only [u0, s]; ring_nf; simp)
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
  exact ⟨by simpa only [ux, ut, s, h01, h11] using h1,
    by simpa only [u0, ux, s, h01, h11] using h2⟩

end intervalIntegral

end Witnesses
