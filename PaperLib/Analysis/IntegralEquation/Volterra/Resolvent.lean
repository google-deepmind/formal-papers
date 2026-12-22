module

public import PaperLib.Analysis.IntegralEquation.Volterra.Bounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Volterra Resolvent Equations, Global Unique Solvability, and Constant-Kernel Evaluations

This module establishes the completeness-dependent theory of linear Volterra integral equations of
the second kind on Banach spaces:
* Uniform convergence and continuity of the Volterra Neumann series
  `MeasureTheory.volterraNeumannSolution` on `[a, b]`, global existence and uniqueness of continuous
  solutions of `u - volterraOp K a u = f` on `[a, b]`, and the Grönwall–Volterra a priori bound
  $\|u(t)\| \le C \exp(M (t - a))$.
* Uniform convergence and joint continuity of the Volterra resolvent kernel
  `MeasureTheory.volterraResolventKernel` on `[a, b] × [a, b]`, the two-sided Volterra resolvent
  equations $R_K - K = K \star R_K = R_K \star K$, and the resolvent representation formula
  $u(t) = f(t) + \int_a^t R_K(t, s)(f(s))\,ds$.
* Closed-form evaluations for the constant scalar kernel $K(t, s) = c\,\mathrm{id}_E$ together with
  nontrivial positive and negative solution witnesses on `[Nontrivial E]`.

## Main declarations

* `MeasureTheory.summable_iteratedVolterraOp`,
  `MeasureTheory.tendstoUniformlyOn_iteratedVolterraOp`,
  `MeasureTheory.continuousOn_volterraNeumannSolution`,
  `MeasureTheory.isVolterraSecondKindSolutionOn_volterraNeumannSolution`,
  `MeasureTheory.IsVolterraSecondKindSolutionOn.eq_volterraNeumannSolution`,
  `MeasureTheory.IsVolterraSecondKindSolutionOn.eqOn`,
  `MeasureTheory.exists_isVolterraSecondKindSolutionOn_and_eqOn`,
  `MeasureTheory.IsVolterraSecondKindSolutionOn.norm_le_exp`.
* `MeasureTheory.summable_iteratedVolterraKernel`,
  `MeasureTheory.tendstoUniformlyOn_iteratedVolterraKernel`,
  `MeasureTheory.continuousOn_volterraResolventKernel`,
  `MeasureTheory.volterraResolventKernel_sub_eq_integral_comp_right`,
  `MeasureTheory.volterraResolventKernel_sub_eq_integral_comp_left`,
  `MeasureTheory.volterraNeumannSolution_eq_add_integral_volterraResolventKernel`,
  `MeasureTheory.IsVolterraSecondKindSolutionOn.eq_add_integral_volterraResolventKernel`.
* `MeasureTheory.iteratedVolterraKernel_const_smul_id`,
  `MeasureTheory.volterraResolventKernel_const_smul_id`,
  `MeasureTheory.isVolterraSecondKindSolutionOn_exp_smul_const`,
  `MeasureTheory.volterraNeumannSolution_const_smul_id_const`,
  `MeasureTheory.exists_isVolterraSecondKindSolutionOn_const_smul_id`,
  `MeasureTheory.exists_not_isVolterraSecondKindSolutionOn_const_smul_id`.

## References

* Monica Conti, Lorenzo Liverani, Vittorino Pata, *On the Moore-Gibson-Thompson equation with
  memory with nonconvex kernels*, arXiv:2106.12391 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter intervalIntegral
open scoped Nat Topology

namespace MeasureTheory

section ResolventHelpers

private lemma intervalIntegral_tsum_of_uniform_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {s t : ℝ} {g : ℕ → ℝ → F} {u : ℕ → ℝ}
    (hg : ∀ n, ContinuousOn (g n) (uIcc s t)) (hu : Summable u)
    (hbound : ∀ n τ, τ ∈ uIcc s t → ‖g n τ‖ ≤ u n) :
    (∫ τ in s..t, ∑' n, g n τ) = ∑' n, ∫ τ in s..t, g n τ := by
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ u n)
    (fun n ↦ ((hg n).aestronglyMeasurable measurableSet_Icc).mono_set uIoc_subset_uIcc)
    (fun n ↦ ae_of_all _ fun τ hτ ↦ hbound n τ (uIoc_subset_uIcc hτ))
    (ae_of_all _ fun _ _ ↦ hu) intervalIntegrable_const
    (ae_of_all _ fun τ hτ ↦
      (Summable.of_norm_bounded hu fun n ↦ hbound n τ (uIoc_subset_uIcc hτ)).hasSum)).tsum_eq.symm

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n ! : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma exists_nonneg_bounds_Icc {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧
      (∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖K t s‖ ≤ M) ∧
      (∀ s ∈ Icc a b, ‖f s‖ ≤ C) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  exact ⟨M, C, (norm_nonneg _).trans (hM (a, a) ⟨ha, ha⟩), (norm_nonneg _).trans (hC a ha),
    fun t ht s hs ↦ hM (t, s) ⟨ht, hs⟩, hC⟩

private lemma exists_kernel_bound_Icc {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖K t s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  exact ⟨M, (norm_nonneg _).trans (hM (a, a) ⟨ha, ha⟩), fun t ht s hs ↦ hM (t, s) ⟨ht, hs⟩⟩

end ResolventHelpers

/-! ### 1. Neumann Series Convergence, Global Solvability, and Grönwall–Volterra Bounds -/

section NeumannCompleteness

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Summability of `iteratedVolterraOp K a n f t` in `E` for `t ∈ [a, b]`. -/
theorem summable_iteratedVolterraOp {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    Summable fun n ↦ iteratedVolterraOp K a n f t :=
  (summable_norm_iteratedVolterraOp hab hK hf ht).of_norm

/-- Uniform convergence of the Volterra Neumann partial sums to `volterraNeumannSolution K a f` on
`[a, b]`. -/
theorem tendstoUniformlyOn_iteratedVolterraOp {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ n ∈ Finset.range N, iteratedVolterraOp K a n f t)
      (volterraNeumannSolution K a f) atTop (Icc a b) := by
  obtain ⟨M, C, hM0, hC0, hKM, hC⟩ := exists_nonneg_bounds_Icc hab hK hf
  refine tendstoUniformlyOn_tsum_nat
    ((Real.summable_pow_div_factorial (M * (b - a))).mul_left C) fun n t ht ↦ ?_
  have hta0 : 0 ≤ t - a := sub_nonneg.2 ht.1
  have htab : t - a ≤ b - a := sub_le_sub_right ht.2 a
  calc ‖iteratedVolterraOp K a n f t‖
      ≤ C * (M * (t - a)) ^ n / n ! := norm_iteratedVolterraOp_le hab hKM hC n ht
    _ ≤ C * (M * (b - a)) ^ n / n ! := by gcongr
    _ = C * ((M * (b - a)) ^ n / (n ! : ℝ)) := mul_div_assoc _ _ _

/-- Continuity of `volterraNeumannSolution K a f` on `[a, b]`. -/
theorem continuousOn_volterraNeumannSolution {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (volterraNeumannSolution K a f) (Icc a b) :=
  (tendstoUniformlyOn_iteratedVolterraOp hab hK hf).continuousOn
    (Frequently.of_forall fun _ ↦
      continuousOn_finsetSum _ fun n _ ↦ continuousOn_iteratedVolterraOp hab hK hf n)

/-- **Global existence via the Volterra Neumann series.** For `K` jointly continuous on
`[a, b] × [a, b]` and `f` continuous on `[a, b]`, `volterraNeumannSolution K a f` is a continuous
solution of `u - volterraOp K a u = f` on `[a, b]`. -/
theorem isVolterraSecondKindSolutionOn_volterraNeumannSolution {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    IsVolterraSecondKindSolutionOn K a b f (volterraNeumannSolution K a f) := by
  refine ⟨continuousOn_volterraNeumannSolution hab hK hf, fun t ht ↦ ?_⟩
  obtain ⟨M, C, hM0, hC0, hKM, hC⟩ := exists_nonneg_bounds_Icc hab hK hf
  have hsub : uIcc a t ⊆ Icc a b := uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2
  have hv_eq : volterraOp K a (volterraNeumannSolution K a f) t =
      ∫ s in a..t, ∑' n : ℕ, K t s (iteratedVolterraOp K a n f s) := by
    rw [volterraOp_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [volterraNeumannSolution_apply]
    exact ((K t s).toAddMonoidHom.toRealLinearMap (K t s).continuous).map_tsum
      (summable_iteratedVolterraOp hab hK hf (hsub hs))
  have hu := (Real.summable_pow_div_factorial (M * (b - a))).mul_left (M * C)
  have hg_cont : ∀ n : ℕ,
      ContinuousOn (fun s ↦ K t s (iteratedVolterraOp K a n f s)) (uIcc a t) := fun n ↦ by
    have h1 : ContinuousOn (K t) (Icc a b) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
    exact (h1.clm_apply (continuousOn_iteratedVolterraOp hab hK hf n)).mono hsub
  have hg_bound : ∀ (n : ℕ) s, s ∈ uIcc a t →
      ‖K t s (iteratedVolterraOp K a n f s)‖ ≤ (M * C) * ((M * (b - a)) ^ n / (n ! : ℝ)) := by
    intro n s hs
    have hs_ab : s ∈ Icc a b := hsub hs
    have hsa0 : 0 ≤ s - a := sub_nonneg.2 hs_ab.1
    have hsab : s - a ≤ b - a := sub_le_sub_right hs_ab.2 a
    calc ‖K t s (iteratedVolterraOp K a n f s)‖
        ≤ ‖K t s‖ * ‖iteratedVolterraOp K a n f s‖ := (K t s).le_opNorm _
      _ ≤ M * (C * (M * (s - a)) ^ n / n !) :=
          mul_le_mul (hKM t ht s hs_ab) (norm_iteratedVolterraOp_le hab hKM hC n hs_ab)
            (norm_nonneg _) hM0
      _ ≤ M * (C * (M * (b - a)) ^ n / n !) := by gcongr
      _ = (M * C) * ((M * (b - a)) ^ n / (n ! : ℝ)) := by ring
  rw [hv_eq, intervalIntegral_tsum_of_uniform_bound hg_cont hu hg_bound,
    volterraNeumannSolution_apply, (summable_iteratedVolterraOp hab hK hf ht).tsum_eq_zero_add,
    iteratedVolterraOp_zero]
  simp_rw [← volterraOp_apply, ← iteratedVolterraOp_succ]
  exact add_sub_cancel_right (f t) (∑' n : ℕ, iteratedVolterraOp K a (n + 1) f t)

/-- Any continuous solution `u` of `u - volterraOp K a u = f` on `[a, b]` agrees with the Volterra
Neumann series `volterraNeumannSolution K a f` throughout `[a, b]`. -/
theorem IsVolterraSecondKindSolutionOn.eq_volterraNeumannSolution {K : ℝ → ℝ → E →L[𝕜] E}
    {a b : ℝ} (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b))
    {u : ℝ → E} (hu : IsVolterraSecondKindSolutionOn K a b f u)
    {t : ℝ} (ht : t ∈ Icc a b) :
    u t = volterraNeumannSolution K a f t := by
  have hV_sum : ∀ M : ℕ, ∀ τ ∈ Icc a b,
      volterraOp K a (fun r ↦ ∑ n ∈ Finset.range M, iteratedVolterraOp K a n f r) τ =
        ∑ n ∈ Finset.range M, iteratedVolterraOp K a (n + 1) f τ := by
    intro M
    induction M with
    | zero =>
      intro τ _
      exact volterraOp_zero_right K a τ
    | succ M ihM =>
      intro τ hτ
      have hc1 : ContinuousOn
          (fun r ↦ ∑ n ∈ Finset.range M, iteratedVolterraOp K a n f r) (Icc a b) :=
        continuousOn_finsetSum _ fun n _ ↦ continuousOn_iteratedVolterraOp hab hK hf n
      have hc2 := continuousOn_iteratedVolterraOp hab hK hf M
      have hfn : (fun r ↦ ∑ n ∈ Finset.range (M + 1), iteratedVolterraOp K a n f r) =
          (fun r ↦ ∑ n ∈ Finset.range M, iteratedVolterraOp K a n f r) +
            iteratedVolterraOp K a M f := by ext r; simp [Finset.sum_range_succ]
      rw [hfn, volterraOp_add hab hK hc1 hc2 hτ, ihM τ hτ, Finset.sum_range_succ,
        iteratedVolterraOp_succ]
  have hiter : ∀ N : ℕ, ∀ s ∈ Icc a b,
      u s = (∑ n ∈ Finset.range N, iteratedVolterraOp K a n f s) +
        iteratedVolterraOp K a N u s := by
    intro N
    induction N with
    | zero => intro s _; simp
    | succ N ih =>
      intro s hs
      have hsum_cont : ContinuousOn
          (fun τ ↦ ∑ n ∈ Finset.range N, iteratedVolterraOp K a n f τ) (Icc a b) :=
        continuousOn_finsetSum _ fun n _ ↦ continuousOn_iteratedVolterraOp hab hK hf n
      rw [eq_add_of_sub_eq (hu.2 s hs), volterraOp_congr_Icc hab (fun τ hτ ↦ ih τ hτ) hs,
        show (fun τ ↦ (∑ n ∈ Finset.range N, iteratedVolterraOp K a n f τ) +
            iteratedVolterraOp K a N u τ) =
          (fun τ ↦ ∑ n ∈ Finset.range N, iteratedVolterraOp K a n f τ) +
            iteratedVolterraOp K a N u from rfl,
        volterraOp_add hab hK hsum_cont (continuousOn_iteratedVolterraOp hab hK hu.1 N) hs,
        hV_sum N s hs, ← iteratedVolterraOp_succ, Finset.sum_range_succ', iteratedVolterraOp_zero]
      abel
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  have hKM : ∀ t' ∈ Icc a b, ∀ s' ∈ Icc a b, ‖K t' s'‖ ≤ M :=
    fun t' ht' s' hs' ↦ hM (t', s') ⟨ht', hs'⟩
  have hrem_zero : Tendsto (fun N ↦ iteratedVolterraOp K a N u t) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun N : ℕ ↦ Cu * ((M * (t - a)) ^ N / (N ! : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ((Real.summable_pow_div_factorial (M * (t - a))).tendsto_atTop_zero.const_mul Cu)
    exact squeeze_zero_norm
      (fun N ↦ (norm_iteratedVolterraOp_le hab hKM hCu N ht).trans_eq (mul_div_assoc _ _ _)) hmaj
  have hlim : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, iteratedVolterraOp K a n f t) +
      iteratedVolterraOp K a N u t) atTop (𝓝 (volterraNeumannSolution K a f t + 0)) :=
    (summable_iteratedVolterraOp hab hK hf ht).hasSum.tendsto_sum_nat.add hrem_zero
  rw [add_zero] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds
    (hlim.congr' (Eventually.of_forall fun N ↦ (hiter N t ht).symm))

/-- **Uniqueness of continuous second-kind Volterra solutions on `[a, b]`.** Any two continuous
solutions `u₁` and `u₂` of `u - volterraOp K a u = f` on `[a, b]` agree throughout `[a, b]`. -/
theorem IsVolterraSecondKindSolutionOn.eqOn {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) {f u₁ u₂ : ℝ → E}
    (hu₁ : IsVolterraSecondKindSolutionOn K a b f u₁)
    (hu₂ : IsVolterraSecondKindSolutionOn K a b f u₂) :
    EqOn u₁ u₂ (Icc a b) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hf : ContinuousOn f (Icc a b) :=
    (hu₁.1.sub (continuousOn_volterraOp hab hK hu₁.1)).congr fun s hs ↦ (hu₁.2 s hs).symm
  rw [hu₁.eq_volterraNeumannSolution hab hK hf ht, hu₂.eq_volterraNeumannSolution hab hK hf ht]

/-- **Global existence and uniqueness for Volterra equations of the second kind on `[a, b]`.** -/
theorem exists_isVolterraSecondKindSolutionOn_and_eqOn {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    ∃ u : ℝ → E, IsVolterraSecondKindSolutionOn K a b f u ∧
      ∀ v : ℝ → E, IsVolterraSecondKindSolutionOn K a b f v → EqOn v u (Icc a b) :=
  ⟨volterraNeumannSolution K a f,
    isVolterraSecondKindSolutionOn_volterraNeumannSolution hab hK hf,
    fun _ hv ↦ hv.eqOn hK (isVolterraSecondKindSolutionOn_volterraNeumannSolution hab hK hf)⟩

/-- **Grönwall–Volterra a priori estimate.** If `K` is jointly continuous and bounded by `M` on
`[a, b] × [a, b]`, `f` is continuous on `[a, b]` with `‖f s‖ ≤ C` on `[a, t]` (for `t ∈ [a, b]`),
and `u` is a continuous solution of `u - volterraOp K a u = f` on `[a, b]`, then
`‖u t‖ ≤ C * Real.exp (M * (t - a))`. -/
theorem IsVolterraSecondKindSolutionOn.norm_le_exp {K : ℝ → ℝ → E →L[𝕜] E} {a b M C : ℝ}
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ t' ∈ Icc a b, ∀ s' ∈ Icc a b, ‖K t' s'‖ ≤ M)
    {f u : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (hu : IsVolterraSecondKindSolutionOn K a b f u)
    {t : ℝ} (ht : t ∈ Icc a b) (hfC : ∀ s ∈ Icc a t, ‖f s‖ ≤ C) :
    ‖u t‖ ≤ C * Real.exp (M * (t - a)) := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hKt : ContinuousOn K.uncurry (Icc a t ×ˢ Icc a t) := hK.mono (Set.prod_mono hsub hsub)
  have hKMt : ∀ t' ∈ Icc a t, ∀ s' ∈ Icc a t, ‖K t' s'‖ ≤ M :=
    fun t' ht' s' hs' ↦ hKM t' (hsub ht') s' (hsub hs')
  have hft : ContinuousOn f (Icc a t) := hf.mono hsub
  have ht_at : t ∈ Icc a t := ⟨ht.1, le_rfl⟩
  rw [(hu.mono_right ht.2).eq_volterraNeumannSolution ht.1 hKt hft ht_at,
    volterraNeumannSolution_apply]
  have hsum_norm := summable_norm_iteratedVolterraOp ht.1 hKt hft ht_at
  have hsum_maj := (Real.summable_pow_div_factorial (M * (t - a))).mul_left C
  calc ‖∑' n : ℕ, iteratedVolterraOp K a n f t‖
      ≤ ∑' n : ℕ, ‖iteratedVolterraOp K a n f t‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, C * ((M * (t - a)) ^ n / (n ! : ℝ)) :=
        hsum_norm.tsum_le_tsum
          (fun n ↦ (norm_iteratedVolterraOp_le ht.1 hKMt hfC n ht_at).trans_eq
            (mul_div_assoc _ _ _)) hsum_maj
    _ = C * ∑' n : ℕ, (M * (t - a)) ^ n / (n ! : ℝ) := tsum_mul_left
    _ = C * Real.exp (M * (t - a)) := by rw [tsum_pow_div_factorial_eq_exp]

end NeumannCompleteness

/-! ### 2. Volterra Resolvent Convergence, Two-Sided Equations, and Representation -/

section ResolventCompleteness

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
  [CompleteSpace E]

local instance : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E

/-- Summability of `iteratedVolterraKernel K n t s` in `E →L[𝕜] E` for `t, s ∈ [a, b]`. -/
theorem summable_iteratedVolterraKernel {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    Summable fun n ↦ iteratedVolterraKernel K n t s :=
  (summable_norm_iteratedVolterraKernel hab hK ht hs).of_norm

/-- Uniform convergence of the partial sums of `iteratedVolterraKernel K` to
`volterraResolventKernel K` on `[a, b] × [a, b]`. -/
theorem tendstoUniformlyOn_iteratedVolterraKernel {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ ∑ n ∈ Finset.range N, iteratedVolterraKernel K n p.1 p.2)
      (volterraResolventKernel K).uncurry atTop (Icc a b ×ˢ Icc a b) := by
  obtain ⟨M, hM0, hKM⟩ := exists_kernel_bound_Icc hab hK
  refine tendstoUniformlyOn_tsum_nat
    ((Real.summable_pow_div_factorial (M * (b - a))).mul_left M) fun n p hp ↦ ?_
  have habs : |p.1 - p.2| ≤ b - a :=
    abs_sub_le_iff.2 ⟨by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2],
      by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩
  calc ‖iteratedVolterraKernel K n p.1 p.2‖
      ≤ M ^ (n + 1) * |p.1 - p.2| ^ n / n ! :=
        norm_iteratedVolterraKernel_le hab hKM n hp.1 hp.2
    _ ≤ M ^ (n + 1) * (b - a) ^ n / n ! := by gcongr
    _ = M * ((M * (b - a)) ^ n / n !) := by rw [mul_pow, pow_succ']; ring

/-- Joint continuity of the Volterra resolvent kernel `volterraResolventKernel K` on
`[a, b] × [a, b]`. -/
theorem continuousOn_volterraResolventKernel {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (volterraResolventKernel K).uncurry (Icc a b ×ˢ Icc a b) :=
  (tendstoUniformlyOn_iteratedVolterraKernel hab hK).continuousOn
    (Frequently.of_forall fun _ ↦
      continuousOn_finsetSum _ fun n _ ↦ continuousOn_iteratedVolterraKernel hab hK n)

/-- **First Volterra resolvent equation** (`R_K - K = K ⋆ R_K`): for `a ≤ s ≤ t ≤ b`,
`volterraResolventKernel K t s - K t s = ∫ τ in s..t, K t τ ∘L volterraResolventKernel K τ s`. -/
theorem volterraResolventKernel_sub_eq_integral_comp_right {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    volterraResolventKernel K t s - K t s =
      ∫ τ in s..t, K t τ ∘L volterraResolventKernel K τ s := by
  have hab : a ≤ b := has.trans (hst.trans htb)
  have ht : t ∈ Icc a b := ⟨has.trans hst, htb⟩
  have hs : s ∈ Icc a b := ⟨has, hst.trans htb⟩
  obtain ⟨M, hM0, hKM⟩ := exists_kernel_bound_Icc hab hK
  have hsub : uIcc s t ⊆ Icc a b := uIcc_of_le hst ▸ Icc_subset_Icc has htb
  have hint_eq :
      (∫ τ in s..t, K t τ ∘L volterraResolventKernel K τ s) =
        ∫ τ in s..t, ∑' n : ℕ, K t τ ∘L iteratedVolterraKernel K n τ s :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [volterraResolventKernel_apply]
      exact (ContinuousLinearMap.compL 𝕜 E E E (K t τ)).map_tsum
        (summable_iteratedVolterraKernel hab hK (hsub hτ) hs)
  have hu := (Real.summable_pow_div_factorial (M * (b - a))).mul_left (M ^ 2)
  have hg_cont : ∀ n : ℕ,
      ContinuousOn (fun τ ↦ K t τ ∘L iteratedVolterraKernel K n τ s) (uIcc s t) := fun n ↦ by
    have h1 : ContinuousOn (K t) (Icc a b) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
    have h2 : ContinuousOn (fun τ ↦ iteratedVolterraKernel K n τ s) (Icc a b) :=
      (continuousOn_iteratedVolterraKernel hab hK n).comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
    exact (h1.clm_comp h2).mono hsub
  have hg_bound : ∀ (n : ℕ) τ, τ ∈ uIcc s t →
      ‖K t τ ∘L iteratedVolterraKernel K n τ s‖ ≤ M ^ 2 * ((M * (b - a)) ^ n / (n ! : ℝ)) := by
    intro n τ hτ
    have hτ_ab : τ ∈ Icc a b := hsub hτ
    have habs : |τ - s| ≤ b - a :=
      abs_sub_le_iff.2 ⟨by linarith [hτ_ab.1, hτ_ab.2, hs.1, hs.2],
        by linarith [hτ_ab.1, hτ_ab.2, hs.1, hs.2]⟩
    calc ‖K t τ ∘L iteratedVolterraKernel K n τ s‖
        ≤ ‖K t τ‖ * ‖iteratedVolterraKernel K n τ s‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (M ^ (n + 1) * |τ - s| ^ n / n !) :=
          mul_le_mul (hKM t ht τ hτ_ab) (norm_iteratedVolterraKernel_le hab hKM n hτ_ab hs)
            (norm_nonneg _) hM0
      _ ≤ M * (M ^ (n + 1) * (b - a) ^ n / n !) := by gcongr
      _ = M ^ 2 * ((M * (b - a)) ^ n / (n ! : ℝ)) := by rw [mul_pow, pow_succ']; ring
  rw [hint_eq, intervalIntegral_tsum_of_uniform_bound hg_cont hu hg_bound,
    volterraResolventKernel_apply, (summable_iteratedVolterraKernel hab hK ht hs).tsum_eq_zero_add,
    iteratedVolterraKernel_zero, add_sub_cancel_left]
  simp_rw [← iteratedVolterraKernel_succ]

/-- **Second Volterra resolvent equation** (`R_K - K = R_K ⋆ K`): for `a ≤ s ≤ t ≤ b`,
`volterraResolventKernel K t s - K t s = ∫ τ in s..t, volterraResolventKernel K t τ ∘L K τ s`. -/
theorem volterraResolventKernel_sub_eq_integral_comp_left {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    volterraResolventKernel K t s - K t s =
      ∫ τ in s..t, volterraResolventKernel K t τ ∘L K τ s := by
  have hab : a ≤ b := has.trans (hst.trans htb)
  have ht : t ∈ Icc a b := ⟨has.trans hst, htb⟩
  have hs : s ∈ Icc a b := ⟨has, hst.trans htb⟩
  obtain ⟨M, hM0, hKM⟩ := exists_kernel_bound_Icc hab hK
  have hsub : uIcc s t ⊆ Icc a b := uIcc_of_le hst ▸ Icc_subset_Icc has htb
  have hint_eq :
      (∫ τ in s..t, volterraResolventKernel K t τ ∘L K τ s) =
        ∫ τ in s..t, ∑' m : ℕ, iteratedVolterraKernel K m t τ ∘L K τ s :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [volterraResolventKernel_apply]
      exact ((ContinuousLinearMap.compL 𝕜 E E E).flip (K τ s)).map_tsum
        (summable_iteratedVolterraKernel hab hK ht (hsub hτ))
  have hu := (Real.summable_pow_div_factorial (M * (b - a))).mul_left (M ^ 2)
  have hg_cont : ∀ m : ℕ,
      ContinuousOn (fun τ ↦ iteratedVolterraKernel K m t τ ∘L K τ s) (uIcc s t) := fun m ↦ by
    have h1 : ContinuousOn (iteratedVolterraKernel K m t) (Icc a b) :=
      (continuousOn_iteratedVolterraKernel hab hK m).comp
        (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
    have h2 : ContinuousOn (fun τ ↦ K τ s) (Icc a b) :=
      hK.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
    exact (h1.clm_comp h2).mono hsub
  have hg_bound : ∀ (m : ℕ) τ, τ ∈ uIcc s t →
      ‖iteratedVolterraKernel K m t τ ∘L K τ s‖ ≤ M ^ 2 * ((M * (b - a)) ^ m / (m ! : ℝ)) := by
    intro m τ hτ
    have hτ_ab : τ ∈ Icc a b := hsub hτ
    have habs : |t - τ| ≤ b - a :=
      abs_sub_le_iff.2 ⟨by linarith [hτ_ab.1, hτ_ab.2, ht.1, ht.2],
        by linarith [hτ_ab.1, hτ_ab.2, ht.1, ht.2]⟩
    calc ‖iteratedVolterraKernel K m t τ ∘L K τ s‖
        ≤ ‖iteratedVolterraKernel K m t τ‖ * ‖K τ s‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (M ^ (m + 1) * |t - τ| ^ m / m !) * M :=
          mul_le_mul (norm_iteratedVolterraKernel_le hab hKM m ht hτ_ab)
            (hKM τ hτ_ab s hs) (norm_nonneg _) (by positivity)
      _ ≤ (M ^ (m + 1) * (b - a) ^ m / m !) * M := by gcongr
      _ = M ^ 2 * ((M * (b - a)) ^ m / (m ! : ℝ)) := by rw [mul_pow, pow_succ']; ring
  rw [hint_eq, intervalIntegral_tsum_of_uniform_bound hg_cont hu hg_bound]
  have hterm : ∀ m : ℕ,
      (∫ τ in s..t, iteratedVolterraKernel K m t τ ∘L K τ s) =
        iteratedVolterraKernel K (m + 1) t s := fun m ↦ by
    simpa using integral_iteratedVolterraKernel_comp hK m 0 has hst htb
  simp_rw [hterm]
  have hsplit := (summable_iteratedVolterraKernel hab hK ht hs).tsum_eq_zero_add
  rw [volterraResolventKernel_apply, hsplit, iteratedVolterraKernel_zero, add_sub_cancel_left]

/-- **Resolvent representation formula for the Volterra Neumann solution.** For `t ∈ [a, b]`,
`volterraNeumannSolution K a f t = f t + ∫ s in a..t, volterraResolventKernel K t s (f s)`. -/
theorem volterraNeumannSolution_eq_add_integral_volterraResolventKernel
    {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    volterraNeumannSolution K a f t =
      f t + ∫ s in a..t, volterraResolventKernel K t s (f s) := by
  obtain ⟨M, C, hM0, hC0, hKM, hC⟩ := exists_nonneg_bounds_Icc hab hK hf
  have hsub : uIcc a t ⊆ Icc a b := uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2
  have hint_eq :
      (∫ s in a..t, volterraResolventKernel K t s (f s)) =
        ∫ s in a..t, ∑' n : ℕ, iteratedVolterraKernel K n t s (f s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [volterraResolventKernel_apply]
      exact (ContinuousLinearMap.apply 𝕜 E (f s)).map_tsum
        (summable_iteratedVolterraKernel hab hK ht (hsub hs))
  have hu := (Real.summable_pow_div_factorial (M * (b - a))).mul_left (M * C)
  have hg_cont : ∀ n : ℕ,
      ContinuousOn (fun s ↦ iteratedVolterraKernel K n t s (f s)) (uIcc a t) := fun n ↦ by
    have h1 : ContinuousOn (iteratedVolterraKernel K n t) (Icc a b) :=
      (continuousOn_iteratedVolterraKernel hab hK n).comp
        (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
    exact (h1.clm_apply hf).mono hsub
  have hg_bound : ∀ (n : ℕ) s, s ∈ uIcc a t →
      ‖iteratedVolterraKernel K n t s (f s)‖ ≤ (M * C) * ((M * (b - a)) ^ n / (n ! : ℝ)) := by
    intro n s hs
    have hs_ab : s ∈ Icc a b := hsub hs
    have habs : |t - s| ≤ b - a :=
      abs_sub_le_iff.2 ⟨by linarith [hs_ab.1, hs_ab.2, ht.1, ht.2],
        by linarith [hs_ab.1, hs_ab.2, ht.1, ht.2]⟩
    calc ‖iteratedVolterraKernel K n t s (f s)‖
        ≤ ‖iteratedVolterraKernel K n t s‖ * ‖f s‖ :=
          (iteratedVolterraKernel K n t s).le_opNorm _
      _ ≤ (M ^ (n + 1) * |t - s| ^ n / n !) * C :=
          mul_le_mul (norm_iteratedVolterraKernel_le hab hKM n ht hs_ab) (hC s hs_ab)
            (norm_nonneg _) (by positivity)
      _ ≤ (M ^ (n + 1) * (b - a) ^ n / n !) * C := by gcongr
      _ = (M * C) * ((M * (b - a)) ^ n / (n ! : ℝ)) := by rw [mul_pow, pow_succ']; ring
  rw [hint_eq, intervalIntegral_tsum_of_uniform_bound hg_cont hu hg_bound]
  simp_rw [← iteratedVolterraOp_succ_eq_integral_iteratedVolterraKernel hab hK hf _ ht]
  rw [volterraNeumannSolution_apply, (summable_iteratedVolterraOp hab hK hf ht).tsum_eq_zero_add,
    iteratedVolterraOp_zero]

/-- **Resolvent representation formula for any continuous second-kind Volterra solution.** -/
theorem IsVolterraSecondKindSolutionOn.eq_add_integral_volterraResolventKernel
    {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {f u : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (hu : IsVolterraSecondKindSolutionOn K a b f u) {t : ℝ} (ht : t ∈ Icc a b) :
    u t = f t + ∫ s in a..t, volterraResolventKernel K t s (f s) := by
  have hab : a ≤ b := ht.1.trans ht.2
  rw [hu.eq_volterraNeumannSolution hab hK hf ht,
    volterraNeumannSolution_eq_add_integral_volterraResolventKernel hab hK hf ht]

end ResolventCompleteness

/-! ### 3. Constant Scalar Kernel Evaluations and Nontrivial Separation Witnesses -/

section ConstantKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Negative witness on a nontrivial normed space.** For any nontrivial real normed space `E`,
`a ≤ b`, and `c : ℝ`, there exist a forcing vector `v₀ ∈ E` and a continuous function `u : ℝ → E`
that is *not* a solution of the second-kind Volterra equation on `[a, b]`. -/
theorem exists_not_isVolterraSecondKindSolutionOn_const_smul_id [Nontrivial E]
    {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∃ (v₀ : E) (u : ℝ → E), ContinuousOn u (Icc a b) ∧
      ¬ IsVolterraSecondKindSolutionOn (fun _ _ : ℝ ↦ c • ContinuousLinearMap.id ℝ E) a b
        (fun _ ↦ v₀) u := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  refine ⟨v₀, 0, continuousOn_const, fun hsol ↦ hv₀ ?_⟩
  simpa using (hsol.eq_at_left hab).symm

variable [CompleteSpace E]

/-- Closed-form evaluation of the `n`-th iterated Volterra kernel for the constant scalar kernel
`K(t, s) = c • ContinuousLinearMap.id ℝ E`:
`K_n(t, s) = (c ^ (n + 1) * (t - s) ^ n / n!) • ContinuousLinearMap.id ℝ E`. -/
theorem iteratedVolterraKernel_const_smul_id (c : ℝ) (n : ℕ) (t s : ℝ) :
    iteratedVolterraKernel (fun _ _ : ℝ ↦ c • ContinuousLinearMap.id ℝ E) n t s =
      (c ^ (n + 1) * (t - s) ^ n / (n ! : ℝ)) • ContinuousLinearMap.id ℝ E := by
  induction n generalizing t s with
  | zero => simp
  | succ n ih =>
    rw [iteratedVolterraKernel_succ]
    have hcongr :
        (∫ τ in s..t,
          (c • ContinuousLinearMap.id ℝ E) ∘L
            iteratedVolterraKernel (fun _ _ : ℝ ↦ c • ContinuousLinearMap.id ℝ E) n τ s) =
        ∫ τ in s..t,
          ((c ^ (n + 2) / (n ! : ℝ)) * (τ - s) ^ n) • ContinuousLinearMap.id ℝ E := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [ih τ s]
      ext x
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_smul]
      congr 1
      rw [pow_succ']
      ring
    have hint : (∫ τ in s..t, (τ - s) ^ n) = (t - s) ^ (n + 1) / (n + 1 : ℝ) := by
      rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ n), sub_self, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero]
    rw [hcongr, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, hint,
      Nat.factorial_succ]
    congr 1
    push_cast
    field_simp

/-- Closed-form evaluation of the Volterra resolvent kernel for the constant scalar kernel
`K(t, s) = c • ContinuousLinearMap.id ℝ E`:
`R_K(t, s) = (c * Real.exp (c * (t - s))) • ContinuousLinearMap.id ℝ E`. -/
theorem volterraResolventKernel_const_smul_id (c t s : ℝ) :
    volterraResolventKernel (fun _ _ : ℝ ↦ c • ContinuousLinearMap.id ℝ E) t s =
      (c * Real.exp (c * (t - s))) • ContinuousLinearMap.id ℝ E := by
  rw [volterraResolventKernel_apply]
  simp_rw [iteratedVolterraKernel_const_smul_id]
  have hrew : (fun n : ℕ ↦ (c ^ (n + 1) * (t - s) ^ n / (n ! : ℝ)) • ContinuousLinearMap.id ℝ E) =
      fun n : ℕ ↦ (c * ((c * (t - s)) ^ n / (n ! : ℝ))) • ContinuousLinearMap.id ℝ E := by
    ext n x
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    congr 1
    rw [mul_pow, pow_succ']
    ring
  rw [hrew]
  have hsum : HasSum (fun n : ℕ ↦ c * ((c * (t - s)) ^ n / (n ! : ℝ)))
      (c * Real.exp (c * (t - s))) := by
    rw [← tsum_pow_div_factorial_eq_exp]
    exact ((Real.summable_pow_div_factorial (c * (t - s))).hasSum).mul_left c
  exact (hsum.smul_const (ContinuousLinearMap.id ℝ E)).tsum_eq

/-- Closed-form solution of the constant-kernel, constant-forcing Volterra equation of the second
kind: `t ↦ Real.exp (c * (t - a)) • v₀` solves `u - volterraOp (c • id) a u = fun _ ↦ v₀` on
`[a, b]`. -/
theorem isVolterraSecondKindSolutionOn_exp_smul_const (c a b : ℝ) (v₀ : E) :
    IsVolterraSecondKindSolutionOn (fun _ _ : ℝ ↦ c • ContinuousLinearMap.id ℝ E) a b
      (fun _ ↦ v₀) (fun t ↦ Real.exp (c * (t - a)) • v₀) := by
  refine ⟨by fun_prop, fun t _ ↦ ?_⟩
  dsimp only
  rw [volterraOp_apply]
  have hcongr :
      (∫ s in a..t,
        (c • ContinuousLinearMap.id ℝ E) (Real.exp (c * (s - a)) • v₀)) =
      ∫ s in a..t, (c * Real.exp (c * (s - a))) • v₀ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [smul_smul, mul_comm]
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ ↦ Real.exp (c * (x - a))) (c * Real.exp (c * (s - a))) s := by
    intro s
    have hd : HasDerivAt (fun x : ℝ ↦ c * (x - a)) (c * 1) s :=
      ((hasDerivAt_id s).sub_const a).const_mul c
    rw [mul_one] at hd
    have hexp := (Real.hasDerivAt_exp (c * (s - a))).comp s hd
    simpa [Function.comp_def, mul_comm] using hexp
  have hint : (∫ s in a..t, c * Real.exp (c * (s - a))) = Real.exp (c * (t - a)) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      ((by fun_prop : Continuous fun s : ℝ ↦ c * Real.exp (c * (s - a))).intervalIntegrable _ _)]
    simp
  rw [hcongr, intervalIntegral.integral_smul_const, hint, sub_smul, one_smul]
  abel

/-- Evaluation of `volterraNeumannSolution` for the constant scalar kernel `c • id` and constant
forcing `v₀` on `[a, b]`. -/
theorem volterraNeumannSolution_const_smul_id_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) (v₀ : E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    volterraNeumannSolution (fun _ _ : ℝ ↦ c • ContinuousLinearMap.id ℝ E) a (fun _ ↦ v₀) t =
      Real.exp (c * (t - a)) • v₀ :=
  ((isVolterraSecondKindSolutionOn_exp_smul_const c a b v₀).eq_volterraNeumannSolution
    hab continuousOn_const continuousOn_const ht).symm

/-- **Positive witness on a nontrivial Banach space.** For any nontrivial real Banach space `E`,
`a < b`, and `c ≠ 0`, there exist a nonzero forcing vector `v₀` and a genuinely nonconstant
continuous solution `u` of the second-kind Volterra equation with kernel `c • id` on `[a, b]`. -/
theorem exists_isVolterraSecondKindSolutionOn_const_smul_id [Nontrivial E]
    {a b c : ℝ} (hab : a < b) (hc : c ≠ 0) :
    ∃ (v₀ : E) (u : ℝ → E), v₀ ≠ 0 ∧ u a ≠ u b ∧
      IsVolterraSecondKindSolutionOn (fun _ _ : ℝ ↦ c • ContinuousLinearMap.id ℝ E) a b
        (fun _ ↦ v₀) u := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  refine ⟨v₀, fun t ↦ Real.exp (c * (t - a)) • v₀, hv₀, ?_,
    isVolterraSecondKindSolutionOn_exp_smul_const c a b v₀⟩
  intro heq
  simp only [sub_self, mul_zero, Real.exp_zero, one_smul] at heq
  have hdiff : (Real.exp (c * (b - a)) - 1) • v₀ = 0 := by
    rw [sub_smul, one_smul, ← heq, sub_self]
  rcases smul_eq_zero.1 hdiff with hexp | hv
  · exact mul_ne_zero hc (sub_ne_zero.2 hab.ne') ((Real.exp_eq_one_iff _).1 (sub_eq_zero.1 hexp))
  · exact hv₀ hv

end ConstantKernel

end MeasureTheory
