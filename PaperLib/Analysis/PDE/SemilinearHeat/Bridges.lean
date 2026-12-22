module

public import PaperLib.Analysis.PDE.SemilinearHeat.Existence

import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Classical/Mild/Weak Bridges and Spatial Limit Preservation for 1D Semilinear Heat Equations

Solution-concept bridges (global classical $\Rightarrow$ global mild/Duhamel $\Rightarrow$ weak
parabolic) and uniform spatial limit preservation on finite time slabs $[0, T]$ for the
one-dimensional semilinear heat equation $\partial_t u - \partial_{xx} u = F(t, x, u(t, x))$,
together with concrete positive and negative witnesses.
All declarations live in `TauCeti.PDE`.

## Main declarations

* `eq_heatCauchyPotential_add_heatDuhamelPotential_of_isGlobalClassicalSolution`,
  `isGlobalDuhamelSolution_of_isGlobalClassicalSolution`: classical-to-mild Duhamel bridge.
* `isWeakParabolicSolution_of_isGlobalDuhamelSolution`: mild-to-weak parabolic bridge.
* `tendsto_heatCauchyPotential_atBot_uniform`, `tendsto_heatCauchyPotential_atTop_uniform`:
  uniform spatial limit preservation at $\pm \infty$ on finite time slabs $[0, T]$.
* Concrete witnesses: `isGlobalDuhamelSolution_damped_heat`, `isWeakParabolicSolution_damped_heat`
  (linear damping $F = -u$), `isWeakParabolicSolution_fisherKPP` (Fisher--KPP $F = u(1 - u)$),
  and `exists_distinct_isGlobalDuhamelSolution_peano` (Peano non-uniqueness for $F = 2\sqrt{|u|}$).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Real Set Filter Topology
open scoped Convolution Interval

/-! ### Private Heat Potential Helpers -/

private lemma abs_heatCauchyPotential_le {g : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M) (t x : ℝ) :
    |TauCeti.heatCauchyPotential g t x| ≤ M :=
  (TauCeti.norm_heatCauchyPotential_le (E := ℝ) (F := ℝ) hM t x :)

private lemma heatCauchyPotential_const_mul (c : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    TauCeti.heatCauchyPotential (fun y ↦ c * g y) t x = c * TauCeti.heatCauchyPotential g t x :=
  TauCeti.heatCauchyPotential_smul c g t x

private lemma heatKernel_convolution_eq_integral_sub {τ : ℝ} {g : ℝ → ℝ} (x : ℝ) :
    (TauCeti.heatKernel τ ⋆ g) x = ∫ y : ℝ, TauCeti.heatKernel τ (x - y) * g y := by
  rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun z : ℝ ↦ TauCeti.heatKernel τ z * g (x - z)) volume x).symm

private lemma integrable_heatKernel_one_mul_of_bdd {g : ℝ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, |g y| ≤ M) (t x : ℝ) :
    Integrable (fun y : ℝ ↦ TauCeti.heatKernel 1 y * g (x - √t * y)) volume := by
  by_cases ht : √t = 0
  · simpa only [ht, zero_mul, sub_zero] using
      (TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const (g x)
  · have hmap : QuasiMeasurePreserving (fun y : ℝ ↦ x - √t * y) volume volume :=
      (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) x).comp
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ht)
    refine ((TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const M).mono'
      (((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.aestronglyMeasurable).mul
        (hg.comp_quasiMeasurePreserving hmap)) (hmap.ae hM |>.mono fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
    exact mul_le_mul_of_nonneg_left hy (TauCeti.heatKernel_pos one_pos y).le

private lemma heatCauchyPotential_sub_ae {g₁ g₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hg₁ : AEStronglyMeasurable g₁ volume) (hM₁ : ∀ᵐ y, |g₁ y| ≤ M₁)
    (hg₂ : AEStronglyMeasurable g₂ volume) (hM₂ : ∀ᵐ y, |g₂ y| ≤ M₂) (t x : ℝ) :
    TauCeti.heatCauchyPotential (fun y ↦ g₁ y - g₂ y) t x =
      TauCeti.heatCauchyPotential g₁ t x - TauCeti.heatCauchyPotential g₂ t x := by
  simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul, mul_sub]
  exact integral_sub (integrable_heatKernel_one_mul_of_bdd hg₁ hM₁ t x)
    (integrable_heatKernel_one_mul_of_bdd hg₂ hM₂ t x)

private lemma stronglyMeasurable_heatCauchyPotential_uncurry {u₀ : ℝ → ℝ}
    (hu₀_m : StronglyMeasurable u₀) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ p.1 p.2) :=
  (show (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ p.1 p.2) =
    fun p ↦ ∫ y : ℝ, TauCeti.heatKernel 1 y * u₀ (p.2 - √p.1 * y) from
    funext fun p ↦ TauCeti.heatCauchyPotential_def u₀ p.1 p.2) ▸
  ((((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.stronglyMeasurable
    ).comp_measurable measurable_snd).mul (hu₀_m.comp_measurable (measurable_fst.snd.sub
      ((Real.continuous_sqrt.measurable.comp measurable_fst.fst).mul measurable_snd)))
  ).integral_prod_right' (ν := volume)

private lemma heatDuhamelPotential_eq_integral_heatCauchyPotential {f : ℝ → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (x : ℝ) :
    TauCeti.heatDuhamelPotential f t x =
      ∫ s in (0 : ℝ)..t, TauCeti.heatCauchyPotential (f s) (t - s) x := by
  rw [TauCeti.heatDuhamelPotential_def]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
    (TauCeti.heatCauchyPotential_eq_convolution (f s) (sub_pos.mpr hs.2) x).symm

/-! ### Section 1: Classical-to-Mild and Mild-to-Weak Parabolic Bridges -/

section Bridges

open scoped ContDiff
open InnerProductSpace Laplacian

private def adjOp (φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -deriv (fun τ ↦ φ τ x) t - deriv (deriv (φ t)) x

private lemma measurable_heatKernel_uncurry :
    Measurable (fun q : ℝ × ℝ ↦ TauCeti.heatKernel q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ TauCeti.heatKernel q.1 q.2) =
      fun q : ℝ × ℝ ↦ (4 * π * q.1) ^ (-(1 : ℝ) / 2) * Real.exp (-q.2 ^ 2 / (4 * q.1)) :=
    funext fun q ↦ by
      rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  rw [heq]; fun_prop

private lemma abs_deriv_le_of_bdd_second_deriv {w : ℝ → ℝ} {M₀ M₂ : ℝ}
    (hw : ContDiff ℝ 2 w) (hM₀ : ∀ y, |w y| ≤ M₀) (hM₂ : ∀ y, |deriv (deriv w) y| ≤ M₂)
    (y : ℝ) : |deriv w y| ≤ 2 * max M₀ 0 + max M₂ 0 := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope w (deriv w) (by linarith : y < y + 1)
    hw.continuous.continuousOn fun z _ ↦ (hw.differentiable (by decide) z).hasDerivAt
  rw [add_sub_cancel_left, div_one] at hslope
  have hc_bd : |deriv w c| ≤ 2 * max M₀ 0 := by
    rw [hslope]; linarith [abs_sub (w (y + 1)) (w y), (hM₀ (y + 1)).trans (le_max_left M₀ 0),
      (hM₀ y).trans (le_max_left M₀ 0)]
  have hw' : ContDiff ℝ 1 (deriv w) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) w from hw)).2.2
  have hdiff : |deriv w c - deriv w y| ≤ max M₂ 0 := by
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc y c)
      (fun z _ ↦ hw'.differentiable one_ne_zero z)
      (fun z _ ↦ (hM₂ z).trans (le_max_left M₂ 0))
      (convex_Icc y c) ⟨le_rfl, hc.1.le⟩ ⟨hc.1.le, le_rfl⟩
    simp only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hc.1)] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left (by linarith [hc.2] : c - y ≤ 1)
      (le_max_right M₂ 0)).trans_eq (mul_one _))
  linarith [show |deriv w y| ≤ |deriv w c| + |deriv w c - deriv w y| by
    simpa [sub_sub_cancel] using abs_sub (deriv w c) (deriv w c - deriv w y)]

private lemma norm_fderiv_le_abs_deriv {g : ℝ → ℝ} (y : ℝ) : ‖fderiv ℝ g y‖ ≤ |deriv g y| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ by
    have hv : fderiv ℝ g y v = v * deriv g y := by
      conv_lhs => rw [show v = v • (1 : ℝ) by simp]
      rw [map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul]
    rw [hv, Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]

private lemma norm_fderiv_fderiv_le_abs_deriv_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (y : ℝ) :
    ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ |deriv (deriv g) y| := by
  set L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hL : ∀ a w : ℝ, L a w = w * a := fun a w ↦ by simp [L, smul_eq_mul]
  have heq : fderiv ℝ g = fun z ↦ L (deriv g z) := funext fun z ↦ ContinuousLinearMap.ext fun v ↦ by
    conv_lhs => rw [show v = v • (1 : ℝ) by simp]
    rw [map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul, hL]
  have hd : DifferentiableAt ℝ (deriv g) y :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g from hg)).2.2.differentiable
      one_ne_zero y)
  have hchain : fderiv ℝ (fun z ↦ L (deriv g z)) y = L.comp (fderiv ℝ (deriv g) y) :=
    (L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  rw [heq, hchain]
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hv : fderiv ℝ (deriv g) y v = v * deriv (deriv g) y := by
    conv_lhs => rw [show v = v • (1 : ℝ) by simp]
    rw [map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul]
  rw [ContinuousLinearMap.comp_apply, hv, hL, Real.norm_eq_abs, abs_mul, abs_mul,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [le_refl (|w| * (|v| * |deriv (deriv g) y|))]

private lemma tendsto_heatCauchyPotential_sub_cont {w : ℝ → ℝ → ℝ} {t M₀ s₀ x : ℝ}
    {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl_mem : ∀ᶠ s in l, s ∈ Icc 0 t) (hl_s : Tendsto (fun s ↦ s) l (𝓝 s₀))
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 t ×ˢ univ))
    (hw_bdd : ∀ s ∈ Icc 0 t, ∀ y, |w s y| ≤ M₀) (hs₀ : s₀ ∈ Icc 0 t) :
    Tendsto (fun s ↦ TauCeti.heatCauchyPotential (w s) (t - s) x) l
      (𝓝 (TauCeti.heatCauchyPotential (w s₀) (t - s₀) x)) := by
  simp_rw [TauCeti.heatCauchyPotential_def, smul_eq_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ TauCeti.heatKernel 1 y * max M₀ 0)
    (hl_mem.mono fun s hs ↦ ((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1
      ).continuous.aestronglyMeasurable.mul ((continuousOn_univ.mp (hw_cont.comp
        (continuous_const.prodMk (continuous_const.sub (continuous_const.mul
          continuous_id))).continuousOn fun _ _ ↦ ⟨hs, mem_univ _⟩)).aestronglyMeasurable)))
    (hl_mem.mono fun s hs ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
      exact mul_le_mul_of_nonneg_left ((hw_bdd s hs _).trans (le_max_left _ _))
        (TauCeti.heatKernel_pos one_pos y).le)
    ((TauCeti.integrable_heatKernel one_pos).mul_const _) (ae_of_all _ fun y ↦ ?_)
  have hp : Tendsto (fun s ↦ (s, x - √(t - s) * y)) l
      (𝓝[Icc 0 t ×ˢ univ] (s₀, x - √(t - s₀) * y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl_s.prodMk_nhds (tendsto_const_nhds.sub
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hl_s) |>.mul_const y)),
      hl_mem.mono fun s hs ↦ ⟨hs, mem_univ _⟩⟩
  exact ((hw_cont (s₀, x - √(t - s₀) * y) ⟨hs₀, mem_univ _⟩).tendsto.comp hp).const_mul _

private lemma hasDerivAt_heatCauchyPotential_sub_time {w : ℝ → ℝ → ℝ} {t s₀ δ M₀ M₁ M₂ Mt : ℝ}
    (hδ : 0 < δ) (hτ : 0 < t - s₀)
    (hw_cont : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), Continuous (w s))
    (hw_bdd : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y, |w s y| ≤ M₀)
    (hw_cd : ContDiff ℝ 2 (w s₀))
    (hM₁ : ∀ y, |deriv (w s₀) y| ≤ M₁) (hM₂ : ∀ y, |deriv (deriv (w s₀)) y| ≤ M₂)
    (hwt_m : AEStronglyMeasurable (fun y ↦ deriv (fun r ↦ w r y) s₀) volume)
    (hw_dt : ∀ y, ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
      DifferentiableAt ℝ (fun r ↦ w r y) s ∧ |deriv (fun r ↦ w r y) s| ≤ Mt) (x : ℝ) :
    HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential (w s) (t - s) x)
      (TauCeti.heatCauchyPotential (fun y ↦ deriv (fun r ↦ w r y) s₀ -
        deriv (deriv (w s₀)) y) (t - s₀) x) s₀ := by
  set τv : ℝ := t - s₀; set wt : ℝ → ℝ := fun y ↦ deriv (fun r ↦ w r y) s₀
  have hs₀_mem : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hterm2 : HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential (w s₀) (t - s) x)
      (-TauCeti.heatCauchyPotential (fun y ↦ deriv (deriv (w s₀)) y) τv x) s₀ := by
    have h1 := TauCeti.hasDerivAt_heatCauchyPotential hw_cd (hw_bdd s₀ hs₀_mem)
      (fun y ↦ (norm_fderiv_le_abs_deriv y).trans (hM₁ y))
      (fun y ↦ (norm_fderiv_fderiv_le_abs_deriv_deriv hw_cd y).trans (hM₂ y)) hτ x
    have hlap : Δ (w s₀) = fun y ↦ deriv (deriv (w s₀)) y := funext fun y ↦ by
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hlap] at h1
    simpa [Function.comp_def, mul_neg_one] using
      h1.comp s₀ (show HasDerivAt (fun s : ℝ ↦ t - s) (-1 : ℝ) s₀ by
        simpa using (hasDerivAt_id s₀).const_sub t)
  set δ' : ℝ := min δ (τv / 2); have hδ' : 0 < δ' := lt_min hδ (half_pos hτ)
  have hU_mem : Ioo (s₀ - δ') (s₀ + δ') ∈ 𝓝 s₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hτ_bd : ∀ s ∈ Ioo (s₀ - δ') (s₀ + δ'),
      s ∈ Ioo (s₀ - δ) (s₀ + δ) ∧ τv / 2 < t - s ∧ t - s ≤ 2 * τv := fun s hs ↦
    ⟨⟨by linarith [hs.1, min_le_left δ (τv / 2)], by linarith [hs.2, min_le_left δ (τv / 2)]⟩,
      by linarith [hs.2, min_le_right δ (τv / 2)], by linarith [hs.1, min_le_right δ (τv / 2)]⟩
  have hterm1 : Tendsto (fun s ↦ (s - s₀)⁻¹ * (TauCeti.heatCauchyPotential (w s) (t - s) x -
      TauCeti.heatCauchyPotential (w s₀) (t - s) x)) (𝓝[≠] s₀)
      (𝓝 (TauCeti.heatCauchyPotential wt τv x)) := by
    have heq_f : ∀ᶠ s in 𝓝[≠] s₀,
        (s - s₀)⁻¹ * (TauCeti.heatCauchyPotential (w s) (t - s) x -
          TauCeti.heatCauchyPotential (w s₀) (t - s) x) =
        ∫ y : ℝ, TauCeti.heatKernel (t - s) (x - y) * ((s - s₀)⁻¹ * (w s y - w s₀ y)) := by
      filter_upwards [nhdsWithin_le_nhds hU_mem, self_mem_nhdsWithin] with s hs _
      have hsb := hτ_bd s hs
      rw [← heatCauchyPotential_sub_ae (hw_cont s hsb.1).aestronglyMeasurable
          (ae_of_all _ (hw_bdd s hsb.1)) (hw_cont s₀ hs₀_mem).aestronglyMeasurable
          (ae_of_all _ (hw_bdd s₀ hs₀_mem)), ← heatCauchyPotential_const_mul,
        TauCeti.heatCauchyPotential_eq_convolution _ (by linarith [hsb.2.1]),
        heatKernel_convolution_eq_integral_sub]
    have hlim : Tendsto (fun s ↦ ∫ y : ℝ, TauCeti.heatKernel (t - s) (x - y) *
        ((s - s₀)⁻¹ * (w s y - w s₀ y))) (𝓝[≠] s₀)
        (𝓝 (∫ y : ℝ, TauCeti.heatKernel τv (x - y) * wt y)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ 2 * TauCeti.heatKernel (2 * τv) (x - y) * max Mt 0) ?_ ?_
        ((((TauCeti.integrable_heatKernel (by positivity : 0 < 2 * τv)).comp_sub_left
          x).const_mul 2).mul_const _) (ae_of_all _ fun y ↦ ?_)
      · filter_upwards [nhdsWithin_le_nhds hU_mem] with s hs
        exact (((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) (t - s)).continuous.comp
          (continuous_const.sub continuous_id)).mul (continuous_const.mul
            ((hw_cont s (hτ_bd s hs).1).sub (hw_cont s₀ hs₀_mem)))).aestronglyMeasurable
      · filter_upwards [nhdsWithin_le_nhds hU_mem, self_mem_nhdsWithin] with s hs hne
        have hsb := hτ_bd s hs; have hτpos : 0 < t - s := by linarith [hsb.2.1]
        refine ae_of_all _ fun y ↦ ?_
        have hK : TauCeti.heatKernel (t - s) (x - y) ≤ 2 * TauCeti.heatKernel (2 * τv) (x - y) := by
          have hk := TauCeti.heatKernel_le_mul_heatKernel hτpos hsb.2.2 (x - y)
          rw [Module.finrank_self, Nat.cast_one] at hk
          have hdiv : (2 * τv / (t - s)) ^ ((1 : ℝ) / 2) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
            rpow_le_rpow (by positivity) ((div_le_iff₀ hτpos).mpr (by linarith [hsb.2.1]))
              (by norm_num)
          have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          exact hk.trans (mul_le_mul_of_nonneg_right (hdiv.trans_eq h4)
            (TauCeti.heatKernel_pos (by positivity) _).le)
        have hdiff_y : |(s - s₀)⁻¹ * (w s y - w s₀ y)| ≤ max Mt 0 := by
          have hm := Convex.norm_image_sub_le_of_norm_deriv_le (s := Ioo (s₀ - δ) (s₀ + δ))
            (fun r hr ↦ (hw_dt y r hr).1) (fun r hr ↦ (hw_dt y r hr).2.trans (le_max_left Mt 0))
            (convex_Ioo _ _) hs₀_mem hsb.1
          simp only [Real.norm_eq_abs] at hm
          rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
          exact hm.trans_eq (mul_comm _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hτpos _)]
        exact mul_le_mul hK hdiff_y (abs_nonneg _)
          (mul_nonneg zero_le_two (TauCeti.heatKernel_pos (by positivity) _).le)
      · exact (((TauCeti.hasDerivAt_heatKernel hτ (x - y)).continuousAt.tendsto.comp
            (continuous_const.sub continuous_id).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds).mul
          ((hasDerivAt_iff_tendsto_slope.mp (hw_dt y s₀ hs₀_mem).1.hasDerivAt).congr fun r ↦ by
            simp [slope_def_field, div_eq_inv_mul])
    rw [TauCeti.heatCauchyPotential_eq_convolution wt hτ, heatKernel_convolution_eq_integral_sub]
    exact hlim.congr' (heq_f.mono fun _ h ↦ h.symm)
  rw [hasDerivAt_iff_tendsto_slope]
  have hcd1 : ContDiff ℝ 1 (deriv (w s₀)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (w s₀) from hw_cd)).2.2
  have hsplit : TauCeti.heatCauchyPotential (fun y ↦ wt y - deriv (deriv (w s₀)) y) τv x =
      TauCeti.heatCauchyPotential wt τv x +
        -TauCeti.heatCauchyPotential (fun y ↦ deriv (deriv (w s₀)) y) τv x := by
    rw [← sub_eq_add_neg]
    exact heatCauchyPotential_sub_ae hwt_m (ae_of_all _ fun y ↦ (hw_dt y s₀ hs₀_mem).2)
      (hcd1.continuous_deriv le_rfl).aestronglyMeasurable (ae_of_all _ hM₂) τv x
  rw [hsplit]
  exact (hterm1.add (hasDerivAt_iff_tendsto_slope.mp hterm2)).congr fun s ↦ by
    simp only [slope_def_field, div_eq_inv_mul]; ring

/-- **Classical-to-mild Duhamel identity.** Every bounded global classical solution $u$ with
locally-in-time bounded time derivative on compact intervals $[a, b] \subset (0, \infty)$ and
bounded jointly measurable reaction $F(t, x, u(t, x))$ satisfies the Duhamel integral equation
pointwise on $[0, \infty) \times \mathbb{R}$. -/
theorem eq_heatCauchyPotential_add_heatDuhamelPotential_of_isGlobalClassicalSolution
    {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalClassicalSolution F u₀ u)
    (hu_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u t x| ≤ M)
    (hF_m : StronglyMeasurable (Function.uncurry fun s y ↦ F s y (u s y)))
    (hF_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |F t x (u t x)| ≤ M)
    (hdt_bdd : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ y : ℝ, |deriv (fun r ↦ u r y) s| ≤ M) :
    ∀ t ≥ 0, ∀ x : ℝ, u t x = TauCeti.heatCauchyPotential u₀ t x +
      TauCeti.heatDuhamelPotential (fun s y ↦ F s y (u s y)) t x := by
  intro t ht x; rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hu.2.1 x]
  obtain ⟨Mu, hMu⟩ := hu_bdd t ht_pos; obtain ⟨MF, hMF⟩ := hF_bdd t ht_pos
  set Ψ : ℝ → ℝ := fun s ↦ TauCeti.heatCauchyPotential (u s) (t - s) x
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt Ψ
      (TauCeti.heatCauchyPotential (fun y ↦ F s y (u s y)) (t - s) x) s := fun s hs ↦ by
    set δ : ℝ := min (s / 2) ((t - s) / 2)
    have hδ : 0 < δ := lt_min (half_pos hs.1) (half_pos (sub_pos.mpr hs.2))
    have hδ_l : δ ≤ s / 2 := min_le_left _ _; have hδ_r : δ ≤ (t - s) / 2 := min_le_right _ _
    obtain ⟨Mt, hMt⟩ := hdt_bdd (s - δ) (s + δ) (by linarith [hs.1]) (by linarith)
    have hcd : ContDiff ℝ 2 (u s) := contDiff_iff_contDiffAt.mpr fun y ↦ (hu.2.2 s hs.1 y).2.1
    have hM₂ : ∀ y, |deriv (deriv (u s)) y| ≤ Mt + MF := fun y ↦ by
      have hpde := (hu.2.2 s hs.1 y).2.2
      rw [show deriv (deriv (u s)) y = deriv (fun r ↦ u r y) s - F s y (u s y) by linarith]
      exact (abs_sub _ _).trans (add_le_add (hMt s ⟨by linarith, by linarith⟩ y)
        (hMF s ⟨hs.1.le, hs.2.le⟩ y))
    have hdt_m : AEStronglyMeasurable (fun y ↦ deriv (fun r ↦ u r y) s) volume := by
      have hcd1 : ContDiff ℝ 1 (deriv (u s)) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (u s) from hcd)).2.2
      have heq_dt : (fun y ↦ deriv (fun r ↦ u r y) s) =
          fun y ↦ F s y (u s y) + deriv (deriv (u s)) y :=
        funext fun y ↦ by linarith [(hu.2.2 s hs.1 y).2.2]
      rw [heq_dt]
      exact (hF_m.comp_measurable measurable_prodMk_left).aestronglyMeasurable.add
        (hcd1.continuous_deriv le_rfl).aestronglyMeasurable
    have huc : ∀ r ∈ Ioo (s - δ) (s + δ), Continuous (u r) := fun r hr ↦
      continuousOn_univ.mp (hu.1.comp (f := fun y : ℝ ↦ (r, y))
        (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨show 0 ≤ r by linarith [hr.1, hs.1, hδ_l], mem_univ _⟩)
    have hda := hasDerivAt_heatCauchyPotential_sub_time (w := u) hδ (sub_pos.mpr hs.2) huc
      (fun r hr y ↦ hMu r ⟨by linarith [hr.1, hs.1, hδ_l], by linarith [hr.2, hs.2, hδ_r]⟩ y)
      hcd (abs_deriv_le_of_bdd_second_deriv hcd (hMu s ⟨hs.1.le, hs.2.le⟩) hM₂) hM₂ hdt_m
      (fun y r hr ↦ ⟨(hu.2.2 r (by linarith [hr.1, hs.1, hδ_l]) y).1,
        hMt r ⟨hr.1.le, hr.2.le⟩ y⟩) x
    have hsub_eq : (fun y ↦ deriv (fun r ↦ u r y) s - deriv (deriv (u s)) y) =
        fun y ↦ F s y (u s y) := funext fun y ↦ (hu.2.2 s hs.1 y).2.2
    rwa [hsub_eq] at hda
  have hint : IntervalIntegrable (fun s ↦
      TauCeti.heatCauchyPotential (fun y ↦ F s y (u s y)) (t - s) x) volume 0 t := by
    have hi := TauCeti.intervalIntegrable_heatKernel_convolution (E := ℝ) (F := ℝ) (M := MF)
      hF_m ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ae_of_all _ fun y ↦
        by simpa [Real.norm_eq_abs] using hMF s ⟨hs.1.le, hs.2.le⟩ y)) ht_pos x
    refine ⟨hi.1.congr ?_, by rw [Ioc_eq_empty (not_lt.mpr ht_pos.le)]; exact integrableOn_empty⟩
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      (TauCeti.heatCauchyPotential_eq_convolution (fun y ↦ F s y (u s y))
        (sub_pos.mpr hs.2) x).symm
  have h0 : Tendsto Ψ (𝓝[>] 0) (𝓝 (TauCeti.heatCauchyPotential u₀ t x)) := by
    simpa [Ψ, show u 0 = u₀ from funext hu.2.1] using tendsto_heatCauchyPotential_sub_cont
      (w := u) (t := t) (M₀ := Mu) (s₀ := 0) (x := x)
      (eventually_of_mem (Ioo_mem_nhdsGT ht_pos) fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hu.1.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl)) hMu ⟨le_rfl, ht_pos.le⟩
  have ht_lim : Tendsto Ψ (𝓝[<] t) (𝓝 (u t x)) := by
    simpa [Ψ, sub_self, TauCeti.heatCauchyPotential_zero] using tendsto_heatCauchyPotential_sub_cont
      (w := u) (t := t) (M₀ := Mu) (s₀ := t) (x := x)
      (eventually_of_mem (Ioo_mem_nhdsLT ht_pos) fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hu.1.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl)) hMu ⟨ht_pos.le, le_rfl⟩
  rw [heatDuhamelPotential_eq_integral_heatCauchyPotential ht_pos.le x,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos hderiv hint h0 ht_lim]; ring

/-- **Classical-to-mild bridge:** a jointly strongly measurable bounded global classical solution
with locally-in-time bounded $\partial_t u$ and bounded jointly measurable $F(t, x, u(t, x))$ is a
global Duhamel solution. -/
theorem isGlobalDuhamelSolution_of_isGlobalClassicalSolution
    {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalClassicalSolution F u₀ u)
    (hu_m : StronglyMeasurable (Function.uncurry u))
    (hu_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u t x| ≤ M)
    (hF_m : StronglyMeasurable (Function.uncurry fun s y ↦ F s y (u s y)))
    (hF_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |F t x (u t x)| ≤ M)
    (hdt_bdd : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ y : ℝ, |deriv (fun r ↦ u r y) s| ≤ M) :
    IsGlobalDuhamelSolution F u₀ u :=
  ⟨hu_m, hu_bdd, hF_m, hF_bdd,
    eq_heatCauchyPotential_add_heatDuhamelPotential_of_isGlobalClassicalSolution
      hu hu_bdd hF_m hF_bdd hdt_bdd⟩

private lemma exists_box_of_isCompact_subset_Ioo {T : ℝ} {K : Set (ℝ × ℝ)}
    (hKc : IsCompact K) (hne : K.Nonempty) (hK : K ⊆ Ioo 0 T ×ˢ univ) :
    ∃ a b R : ℝ, 0 < a ∧ a < b ∧ b < T ∧ 0 < R ∧ K ⊆ Ioo a b ×ˢ Ioo (-R) R := by
  obtain ⟨_, ⟨⟨t₁, x₁⟩, hp₁, rfl⟩, hmin⟩ :=
    (hKc.image continuous_fst).exists_isMinOn (hne.image Prod.fst) continuousOn_id
  obtain ⟨_, ⟨⟨t₂, x₂⟩, hp₂, rfl⟩, hmax⟩ :=
    (hKc.image continuous_fst).exists_isMaxOn (hne.image Prod.fst) continuousOn_id
  obtain ⟨M, hM⟩ := (hKc.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  have hle : t₁ ≤ t₂ := hmin ⟨(t₂, x₂), hp₂, rfl⟩
  refine ⟨t₁ / 2, (t₂ + T) / 2, max M 0 + 1, by linarith [(hK hp₁).1.1],
    by linarith [(hK hp₁).1.1, (hK hp₂).1.2], by linarith [(hK hp₂).1.2], by positivity,
    fun p hp ↦ ⟨⟨by linarith [show t₁ ≤ p.1 from hmin ⟨p, hp, rfl⟩, (hK hp₁).1.1],
      by linarith [show p.1 ≤ t₂ from hmax ⟨p, hp, rfl⟩, (hK hp₂).1.2]⟩, abs_lt.mp (by
        have hs : |p.2| ≤ M := by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨p, hp, rfl⟩
        linarith [le_max_left M 0])⟩⟩

private lemma eq_zero_of_notMem_tsupport_test {φ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hp : (t, x) ∉ tsupport (Function.uncurry φ)) :
    φ t x = 0 ∧ deriv (fun s ↦ φ s x) t = 0 ∧ deriv (deriv (φ t)) x = 0 := by
  have hopen : IsOpen (tsupport (Function.uncurry φ))ᶜ := (isClosed_tsupport _).isOpen_compl
  have hval : ∀ {a b : ℝ}, (a, b) ∉ tsupport (Function.uncurry φ) → φ a b = 0 :=
    fun {_ _} h ↦ show Function.uncurry φ (_, _) = 0 from image_eq_zero_of_notMem_tsupport h
  have hev_t : (fun s ↦ φ s x) =ᶠ[𝓝 t] 0 :=
    eventually_of_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hp)) fun _ hs ↦ hval hs
  have hdx_ev : deriv (φ t) =ᶠ[𝓝 x] 0 :=
    eventually_of_mem ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hp)) fun y hy ↦ by
        have hy_ev : φ t =ᶠ[𝓝 y] 0 := eventually_of_mem
          ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            (hopen.mem_nhds hy)) fun _ hz ↦ hval hz
        rw [hy_ev.deriv_eq]; simp
  exact ⟨hval hp, by rw [hev_t.deriv_eq]; simp, by rw [hdx_ev.deriv_eq]; simp⟩

private lemma continuous_adjoint_derivs {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ φ τ p.2) p.1) ∧
      Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) := by
  have hdx_cd : ContDiff ℝ ∞ (Function.uncurry fun t x ↦ deriv (φ t) x) := by
    rw [show Function.uncurry (fun t x ↦ deriv (φ t) x) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) from funext fun p ↦
          (TauCeti.hasDerivAt_timeSlice_uncurry (hφ.differentiable (by simp) p)).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp (hφ.fderiv_right (m := ∞) (by simp))
  refine ⟨?_, ?_⟩
  · rw [show (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ φ τ p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) from funext fun p ↦
          (TauCeti.hasDerivAt_parameterCurve_uncurry (hφ.differentiable (by simp) p)).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hφ.continuous_fderiv (by simp))
  · rw [show (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry fun t x ↦ deriv (φ t) x) p (0, 1) from funext fun p ↦
          (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun t x ↦ deriv (φ t) x)
            (hdx_cd.differentiable (by simp) p)).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
      (hdx_cd.continuous_fderiv (by simp))

private lemma heatKernel_adjoint_test_integral {φ : ℝ → ℝ → ℝ} {a b R s : ℝ}
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (hcs : HasCompactSupport (Function.uncurry φ))
    (hsupp : tsupport (Function.uncurry φ) ⊆ Ioo a b ×ˢ Ioo (-R) R) (hsb : s < b) (y : ℝ) :
    ∫ t in Ioc s b, ∫ x in Icc (-R) R, TauCeti.heatKernel (t - s) (x - y) * adjOp φ t x =
      φ s y := by
  obtain ⟨hdt_cont, hdxx_cont⟩ := continuous_adjoint_derivs hφ
  set ψ : ℝ → ℝ → ℝ := fun τ x ↦ φ (b - τ) x
  have hbdd_of : ∀ g : ℝ × ℝ → ℝ, (∀ p, p ∉ tsupport (Function.uncurry φ) → g p = 0) →
      Continuous g → ∃ M : ℝ, ∀ p, |g p| ≤ M := fun g hg hgc ↦ by
    obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuousOn hgc.continuousOn
    refine ⟨max M 0, fun p ↦ ?_⟩
    by_cases hp : p ∈ tsupport (Function.uncurry φ)
    · exact (hM p hp).trans (le_max_left _ _)
    · rw [hg p hp, abs_zero]; exact le_max_right _ _
  obtain ⟨M₀, hM₀⟩ := hbdd_of (Function.uncurry φ)
    (fun _ hp ↦ (eq_zero_of_notMem_tsupport_test hp).1) hφ.continuous
  obtain ⟨Mt, hMt⟩ := hbdd_of (fun p ↦ deriv (fun τ ↦ φ τ p.2) p.1)
    (fun _ hp ↦ (eq_zero_of_notMem_tsupport_test hp).2.1) hdt_cont
  obtain ⟨ML, hML⟩ := hbdd_of (Function.uncurry (adjOp φ)) (fun _ hp ↦ by
    obtain ⟨_, h1, h2⟩ := eq_zero_of_notMem_tsupport_test hp
    change -deriv (fun τ ↦ φ τ _) _ - deriv (deriv (φ _)) _ = 0; rw [h1, h2]; ring)
    (hdt_cont.neg.sub hdxx_cont)
  have hψ_dt : ∀ τ x, HasDerivAt (fun r ↦ ψ r x) (-deriv (fun r ↦ φ r x) (b - τ)) τ := fun τ x ↦ by
    have hd : HasDerivAt (fun s ↦ φ s x) (deriv (fun r ↦ φ r x) (b - τ)) (b - τ) :=
      (TauCeti.hasDerivAt_parameterCurve_uncurry
        (hφ.differentiable (by simp) (b - τ, x))).differentiableAt.hasDerivAt
    have hcomp := hd.comp τ ((hasDerivAt_id τ).const_sub b)
    simpa [ψ, Function.comp_def, mul_neg_one] using hcomp
  have hψ_sol : IsGlobalClassicalSolution (fun τ x _ ↦ adjOp φ (b - τ) x) (fun _ ↦ 0) ψ :=
    ⟨(hφ.continuous.comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)).continuousOn,
      fun _ ↦ (eq_zero_of_notMem_tsupport_test fun hm ↦ (hsupp hm).1.2.ne (by simp)).1,
      fun τ _ x ↦ ⟨(hψ_dt τ x).differentiableAt,
        ((hφ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffAt,
        by simp only [(hψ_dt τ x).deriv, ψ, adjOp]⟩⟩
  have hduh := eq_heatCauchyPotential_add_heatDuhamelPotential_of_isGlobalClassicalSolution hψ_sol
    (fun _ _ ↦ ⟨M₀, fun τ _ x ↦ hM₀ (b - τ, x)⟩)
    ((hdt_cont.neg.sub hdxx_cont).comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)).stronglyMeasurable
    (fun _ _ ↦ ⟨ML, fun τ _ x ↦ hML (b - τ, x)⟩)
    (fun _ _ _ _ ↦ ⟨Mt, fun τ _ x ↦ by rw [(hψ_dt τ x).deriv, abs_neg]; exact hMt (b - τ, x)⟩)
    (b - s) (sub_nonneg.mpr hsb.le) y
  rw [show ψ (b - s) y = φ s y by simp [ψ], heatCauchyPotential_const, zero_add,
    TauCeti.heatDuhamelPotential_def] at hduh
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun t ↦ (TauCeti.heatKernel (t - s) ⋆ adjOp φ t) y) (a := (0 : ℝ)) (b := b - s) b
  rw [sub_sub_cancel, sub_zero] at hsub
  rw [show (∫ r in (0 : ℝ)..(b - s), (TauCeti.heatKernel (b - s - r) ⋆ adjOp φ (b - r)) y) =
      ∫ r in (0 : ℝ)..(b - s), (TauCeti.heatKernel ((b - r) - s) ⋆ adjOp φ (b - r)) y from
      intervalIntegral.integral_congr fun _ _ ↦ by congr 2; ring,
    hsub, intervalIntegral.integral_of_le hsb.le] at hduh
  rw [hduh]; refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  rw [heatKernel_convolution_eq_integral_sub]
  have hsup : ∀ x ∉ Icc (-R) R, TauCeti.heatKernel (t - s) (x - y) * adjOp φ t x = 0 :=
    fun x hx ↦ by
      obtain ⟨_, h1, h2⟩ := eq_zero_of_notMem_tsupport_test (t := t) (x := x)
        (fun hm ↦ hx ⟨(hsupp hm).2.1.le, (hsupp hm).2.2.le⟩)
      simp only [adjOp, h1, h2, neg_zero, sub_self, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsup]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [show y - x = -(x - y) by ring, TauCeti.heatKernel_neg])

private lemma locallyIntegrableOn_of_slab_bdd {g : ℝ → ℝ → ℝ} {T : ℝ}
    (hg_m : StronglyMeasurable (Function.uncurry g))
    (hg_bdd : ∀ T' > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T', ∀ x : ℝ, |g t x| ≤ M) :
    LocallyIntegrableOn (Function.uncurry g) (Ioo 0 T ×ˢ univ) (volume.prod volume) := by
  by_cases hT : 0 < T
  · obtain ⟨M, hM⟩ := hg_bdd T hT; intro ⟨t₀, x₀⟩ hp
    refine ⟨Ioo 0 T ×ˢ Ioo (x₀ - 1) (x₀ + 1), nhdsWithin_le_nhds
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hp.1, by linarith, by linarith⟩), ?_⟩
    have hμ : (volume.prod volume) (Ioo 0 T ×ˢ Ioo (x₀ - 1) (x₀ + 1)) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    exact (integrableOn_const (C := max M 0) hμ.ne).mono' hg_m.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun p hpm ↦
        (hM p.1 ⟨hpm.1.1.le, hpm.1.2.le⟩ p.2).trans (le_max_left _ _))
  · rw [Ioo_eq_empty (by linarith : ¬0 < T), empty_prod]; exact fun _ h ↦ False.elim h

private lemma integral_norm_le_of_heatKernel_bound {f : ℝ → ℝ} {τ x C : ℝ} (hτ : 0 < τ)
    (hbd : ∀ y, ‖f y‖ ≤ TauCeti.heatKernel τ (x - y) * C) : ∫ y : ℝ, ‖f y‖ ≤ C :=
  (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (((TauCeti.integrable_heatKernel hτ).comp_sub_left x).mul_const C) (ae_of_all _ hbd)).trans_eq
    (by rw [integral_mul_const, integral_sub_left_eq_self (TauCeti.heatKernel τ),
      TauCeti.integral_heatKernel hτ, one_mul])

private lemma weak_hom_eq_zero {u₀ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {a b R M₀ ML : ℝ}
    (ha : 0 < a) (hab : a < b) (hφ : ContDiff ℝ ∞ (Function.uncurry φ))
    (hcs : HasCompactSupport (Function.uncurry φ))
    (hbox : tsupport (Function.uncurry φ) ⊆ Ioo a b ×ˢ Ioo (-R) R)
    (hu₀_m : StronglyMeasurable u₀) (hM₀ : ∀ y, |u₀ y| ≤ M₀)
    (hLφ_cont : Continuous (Function.uncurry (adjOp φ)))
    (hML : ∀ p ∈ Ioc 0 b ×ˢ Icc (-R) R, |adjOp φ p.1 p.2| ≤ ML) :
    ∫ p : ℝ × ℝ, TauCeti.heatCauchyPotential u₀ p.1 p.2 * adjOp φ p.1 p.2
      ∂((volume.restrict (Ioc 0 b)).prod (volume.restrict (Icc (-R) R))) = 0 := by
  set B : Set (ℝ × ℝ) := Ioc 0 b ×ˢ Icc (-R) R
  set μB : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 b)).prod (volume.restrict (Icc (-R) R))
  have hBm : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Icc
  have hμB_eq : (volume.prod volume).restrict B = μB := by rw [← Measure.prod_restrict]
  have haeB : ∀ᵐ p : ℝ × ℝ ∂μB, p ∈ B := by rw [← hμB_eq]; exact ae_restrict_mem hBm
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) b)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := ⟨by simp⟩
  set Ψ₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    TauCeti.heatKernel q.1.1 (q.1.2 - q.2) * u₀ q.2 * adjOp φ q.1.1 q.1.2
  have hΨ₁_sm : StronglyMeasurable Ψ₁ :=
    ((measurable_heatKernel_uncurry.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.sub measurable_snd))).stronglyMeasurable.mul
      (hu₀_m.comp_measurable measurable_snd)).mul
      (hLφ_cont.stronglyMeasurable.comp_measurable measurable_fst)
  have hΨ₁_bd : ∀ p ∈ B, ∀ y, ‖Ψ₁ (p, y)‖ ≤ TauCeti.heatKernel p.1 (p.2 - y) * (max M₀ 0 * ML) :=
    fun p hp y ↦ by
      simp only [Ψ₁, Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hp.1.1 _)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((hM₀ y).trans (le_max_left _ _)) (hML p hp)
        (abs_nonneg _) (le_max_right _ _)) (TauCeti.heatKernel_pos hp.1.1 _).le
  have hΨ₁_int : Integrable Ψ₁ (μB.prod volume) := by
    rw [integrable_prod_iff hΨ₁_sm.aestronglyMeasurable]
    exact ⟨haeB.mono fun p hp ↦ (((TauCeti.integrable_heatKernel hp.1.1).comp_sub_left
        p.2).mul_const (max M₀ 0 * ML)).mono'
        (hΨ₁_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ (hΨ₁_bd p hp)),
      (integrable_const (max M₀ 0 * ML)).mono'
        (hΨ₁_sm.norm.integral_prod_right' (ν := volume)).aestronglyMeasurable
        (haeB.mono fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact integral_norm_le_of_heatKernel_bound hp.1.1 (hΨ₁_bd p hp))⟩
  have hL1 : ∫ p : ℝ × ℝ, TauCeti.heatCauchyPotential u₀ p.1 p.2 * adjOp φ p.1 p.2 ∂μB =
      ∫ q : (ℝ × ℝ) × ℝ, Ψ₁ q ∂(μB.prod volume) := by
    rw [integral_prod Ψ₁ hΨ₁_int, ← hμB_eq]
    exact setIntegral_congr_fun hBm fun p hp ↦ by
      rw [TauCeti.heatCauchyPotential_eq_convolution u₀ hp.1.1,
        heatKernel_convolution_eq_integral_sub, ← integral_mul_const]
  rw [hL1, integral_prod_symm Ψ₁ hΨ₁_int]
  refine integral_eq_zero_of_ae (((integrable_prod_iff'
    hΨ₁_sm.aestronglyMeasurable).mp hΨ₁_int).1.mono fun y hy ↦ ?_)
  change ∫ p : ℝ × ℝ, Ψ₁ (p, y) ∂((volume.restrict (Ioc 0 b)).prod
    (volume.restrict (Icc (-R) R))) = 0
  rw [integral_prod _ hy]
  have hpull : ∫ t in Ioc 0 b, ∫ x in Icc (-R) R, Ψ₁ ((t, x), y) = u₀ y *
      ∫ t in Ioc 0 b, ∫ x in Icc (-R) R, TauCeti.heatKernel (t - 0) (x - y) * adjOp φ t x := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by simp only [Ψ₁, sub_zero]; ring
  rw [hpull, heatKernel_adjoint_test_integral hφ hcs hbox (ha.trans hab) y,
    (eq_zero_of_notMem_tsupport_test fun hm ↦ (ha.trans (hbox hm).1.1).ne' rfl).1, mul_zero]

private lemma weak_duhamel_eq_rhs {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {a b R MF ML : ℝ}
    (ha : 0 < a) (hab : a < b) (hML_nn : 0 ≤ ML) (hφ : ContDiff ℝ ∞ (Function.uncurry φ))
    (hcs : HasCompactSupport (Function.uncurry φ))
    (hbox : tsupport (Function.uncurry φ) ⊆ Ioo a b ×ˢ Ioo (-R) R)
    (hg_m : StronglyMeasurable (Function.uncurry g)) (hMF : ∀ t ∈ Icc 0 b, ∀ x, |g t x| ≤ MF)
    (hLφ_cont : Continuous (Function.uncurry (adjOp φ)))
    (hML : ∀ p ∈ Ioc 0 b ×ˢ Icc (-R) R, |adjOp φ p.1 p.2| ≤ ML) :
    ∫ p : ℝ × ℝ, TauCeti.heatDuhamelPotential g p.1 p.2 * adjOp φ p.1 p.2
      ∂((volume.restrict (Ioc 0 b)).prod (volume.restrict (Icc (-R) R))) =
      ∫ p in Ioc 0 b ×ˢ Icc (-R) R, g p.1 p.2 * φ p.1 p.2 ∂(volume.prod volume) := by
  have hb_pos : 0 < b := ha.trans hab
  set B : Set (ℝ × ℝ) := Ioc 0 b ×ˢ Icc (-R) R
  have hBm : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Icc
  have hsupp_B : tsupport (Function.uncurry φ) ⊆ B := fun _ hp ↦
    ⟨⟨ha.trans (hbox hp).1.1, (hbox hp).1.2.le⟩, ⟨(hbox hp).2.1.le, (hbox hp).2.2.le⟩⟩
  set μB : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 b)).prod (volume.restrict (Icc (-R) R))
  set νS : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 b)).prod volume
  have hμB_eq : (volume.prod volume).restrict B = μB := by rw [← Measure.prod_restrict]
  have haeB : ∀ᵐ p : ℝ × ℝ ∂μB, p ∈ B := by rw [← hμB_eq]; exact ae_restrict_mem hBm
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) b)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := ⟨by simp⟩
  set Ψ₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ if q.2.1 < q.1.1 then
    TauCeti.heatKernel (q.1.1 - q.2.1) (q.1.2 - q.2.2) * g q.2.1 q.2.2 * adjOp φ q.1.1 q.1.2 else 0
  have hΨ₂_sm : StronglyMeasurable Ψ₂ :=
    ((((measurable_heatKernel_uncurry.comp ((measurable_fst.fst.sub measurable_snd.fst).prodMk
      (measurable_fst.snd.sub measurable_snd.snd))).stronglyMeasurable.mul
      (hg_m.comp_measurable measurable_snd)).mul
      (hLφ_cont.stronglyMeasurable.comp_measurable measurable_fst))).piecewise
      (measurableSet_lt measurable_snd.fst measurable_fst.fst) stronglyMeasurable_const
  have hΨ₂_bd : ∀ p ∈ B, ∀ s ∈ Ioc 0 b, ∀ y, ‖Ψ₂ (p, (s, y))‖ ≤
      if s < p.1 then TauCeti.heatKernel (p.1 - s) (p.2 - y) * (max MF 0 * ML) else 0 :=
    fun p hp s hs y ↦ by
      simp only [Ψ₂]; split_ifs with hlt
      · rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (TauCeti.heatKernel_pos (sub_pos.mpr hlt) _), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          ((hMF s ⟨hs.1.le, hs.2⟩ y).trans (le_max_left _ _)) (hML p hp)
          (abs_nonneg _) (le_max_right _ _)) (TauCeti.heatKernel_pos (sub_pos.mpr hlt) _).le
      · simp
  have hslice_le : ∀ p ∈ B, ∀ s ∈ Ioc 0 b, ∫ y : ℝ, ‖Ψ₂ (p, (s, y))‖ ≤ max MF 0 * ML :=
    fun p hp s hs ↦ by
      by_cases hlt : s < p.1
      · exact integral_norm_le_of_heatKernel_bound (sub_pos.mpr hlt)
          fun y ↦ by simpa [hlt] using hΨ₂_bd p hp s hs y
      · simp only [Ψ₂, hlt, ↓reduceIte, norm_zero, integral_zero]; positivity
  have hΨ₂_int_p : ∀ p ∈ B, Integrable (fun r : ℝ × ℝ ↦ Ψ₂ (p, r)) νS := fun p hp ↦ by
    have hsm_p : StronglyMeasurable (fun r : ℝ × ℝ ↦ Ψ₂ (p, r)) :=
      hΨ₂_sm.comp_measurable measurable_prodMk_left
    change Integrable (fun r : ℝ × ℝ ↦ Ψ₂ (p, r)) ((volume.restrict (Ioc 0 b)).prod volume)
    rw [integrable_prod_iff hsm_p.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_,
      (integrableOn_const (C := max MF 0 * ML) (by simp)).mono'
        (hsm_p.norm.integral_prod_right' (ν := volume)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact hslice_le p hp s hs)⟩
    by_cases hlt : s < p.1
    · exact (((TauCeti.integrable_heatKernel (sub_pos.mpr hlt)).comp_sub_left p.2).mul_const
        (max MF 0 * ML)).mono' (hsm_p.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by simpa [hlt] using hΨ₂_bd p hp s hs y)
    · exact (integrable_zero _ _ _).congr (ae_of_all _ fun y ↦ by simp [Ψ₂, hlt])
  have hΨ₂_int : Integrable Ψ₂ (μB.prod νS) := by
    rw [integrable_prod_iff hΨ₂_sm.aestronglyMeasurable]
    refine ⟨haeB.mono hΨ₂_int_p, (integrable_const (b * (max MF 0 * ML))).mono'
      (hΨ₂_sm.norm.integral_prod_right' (ν := νS)).aestronglyMeasurable (haeB.mono fun p hp ↦ ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_prod _ (hΨ₂_int_p p hp).norm]
    exact (setIntegral_mono_on (hΨ₂_int_p p hp).norm.integral_prod_left
      (integrableOn_const (by simp)) measurableSet_Ioc (hslice_le p hp)).trans_eq (by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hb_pos.le, smul_eq_mul])
  have hL2 : ∫ p : ℝ × ℝ, TauCeti.heatDuhamelPotential g p.1 p.2 * adjOp φ p.1 p.2 ∂μB =
      ∫ q : (ℝ × ℝ) × (ℝ × ℝ), Ψ₂ q ∂(μB.prod νS) := by
    rw [integral_prod Ψ₂ hΨ₂_int, ← hμB_eq]
    refine setIntegral_congr_fun hBm fun p hp ↦ ?_
    rw [integral_prod _ (hΨ₂_int_p p hp), TauCeti.heatDuhamelPotential_def,
      intervalIntegral.integral_of_le hp.1.1.le, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
    have hset : Ioc 0 b ∩ Iio p.1 = Ioo 0 p.1 := Set.ext fun s ↦
      ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hp.1.2⟩, h2⟩⟩
    rw [← hset, ← setIntegral_indicator measurableSet_Iio]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      by_cases hlt : s < p.1
      · simp only [hlt, indicator_of_mem, mem_Iio, ↓reduceIte, Ψ₂]
        rw [heatKernel_convolution_eq_integral_sub, ← integral_mul_const]
      · simp [hlt, Ψ₂]
  have hae_r : ∀ᵐ r : ℝ × ℝ ∂νS, r.1 ∈ Ioo 0 b := by
    have hν' : νS = (volume.prod volume).restrict (Ioo 0 b ×ˢ (univ : Set ℝ)) := by
      calc νS = (volume.restrict (Ioc 0 b)).prod (volume.restrict univ) := by
              rw [Measure.restrict_univ]
        _ = (volume.restrict (Ioo 0 b)).prod (volume.restrict univ) := by
              rw [restrict_Ioo_eq_restrict_Ioc]
        _ = (volume.prod volume).restrict (Ioo 0 b ×ˢ univ) := by rw [Measure.prod_restrict]
    rw [hν']
    exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun r hr ↦ hr.1
  rw [hL2, integral_prod_symm Ψ₂ hΨ₂_int]
  have hR2 : ∫ r : ℝ × ℝ, (∫ p : ℝ × ℝ, Ψ₂ (p, r) ∂μB) ∂νS =
      ∫ r : ℝ × ℝ, g r.1 r.2 * φ r.1 r.2 ∂νS := by
    refine integral_congr_ae (((integrable_prod_iff'
      hΨ₂_sm.aestronglyMeasurable).mp hΨ₂_int).1.and hae_r |>.mono fun r ⟨hr_int, hr_lt⟩ ↦ ?_)
    change ∫ p : ℝ × ℝ, Ψ₂ (p, r) ∂((volume.restrict (Ioc 0 b)).prod
      (volume.restrict (Icc (-R) R))) = g r.1 r.2 * φ r.1 r.2
    rw [integral_prod _ hr_int]
    have hpull : ∫ t in Ioc 0 b, ∫ x in Icc (-R) R, Ψ₂ ((t, x), r) =
        g r.1 r.2 * ∫ t in Ioc r.1 b, ∫ x in Icc (-R) R,
          TauCeti.heatKernel (t - r.1) (x - r.2) * adjOp φ t x := by
      have hset : Ioc 0 b ∩ Ioi r.1 = Ioc r.1 b := Set.ext fun t ↦
        ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hr_lt.1.trans h1, h2⟩, h1⟩⟩
      rw [← hset, ← integral_const_mul, ← setIntegral_indicator measurableSet_Ioi]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
        by_cases hlt : r.1 < t
        · simp only [hlt, indicator_of_mem, mem_Ioi, ↓reduceIte, Ψ₂]; rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
        · simp [hlt, Ψ₂]
    rw [hpull, heatKernel_adjoint_test_integral hφ hcs hbox hr_lt.2 r.2]
  have hνS_eq : νS = (volume.prod volume).restrict (Ioc 0 b ×ˢ (univ : Set ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hR2, hνS_eq]
  exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet
    (Set.prod_mono Subset.rfl (subset_univ _)) (ae_of_all _ fun p hp ↦ by
      rw [(eq_zero_of_notMem_tsupport_test fun hm ↦ hp.2 (hsupp_B hm)).1, mul_zero])

/-- **Mild-to-weak parabolic bridge.** Every global Duhamel solution $u$ of
$\partial_t u - \partial_{xx} u = F(t, x, u)$ is a weak (distributional) parabolic solution on
$(0, T) \times \mathbb{R}$ for every $T \in \mathbb{R}$. -/
theorem isWeakParabolicSolution_of_isGlobalDuhamelSolution {T : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsGlobalDuhamelSolution F u₀ u) :
    IsWeakParabolicSolution T F u := by
  refine ⟨locallyIntegrableOn_of_slab_bdd hu.1 hu.2.1,
    locallyIntegrableOn_of_slab_bdd hu.2.2.1 hu.2.2.2.1, fun φ hφ hcs hsupp ↦ ?_⟩
  by_cases hne : (tsupport (Function.uncurry φ)).Nonempty
  · obtain ⟨a, b, R, ha, hab, hbT, _, hbox⟩ := exists_box_of_isCompact_subset_Ioo hcs hne hsupp
    have hLφ_cont : Continuous (Function.uncurry (adjOp φ)) :=
      (continuous_adjoint_derivs hφ).1.neg.sub (continuous_adjoint_derivs hφ).2
    set B : Set (ℝ × ℝ) := Ioc 0 b ×ˢ Icc (-R) R
    have hBm : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Icc
    have hBsub : B ⊆ Ioo 0 T ×ˢ univ := fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans_lt hbT⟩, mem_univ _⟩
    have hsupp_B : tsupport (Function.uncurry φ) ⊆ B := fun _ hp ↦
      ⟨⟨ha.trans (hbox hp).1.1, (hbox hp).1.2.le⟩, ⟨(hbox hp).2.1.le, (hbox hp).2.2.le⟩⟩
    have hdom_m : NullMeasurableSet (Ioo 0 T ×ˢ (univ : Set ℝ)) (volume.prod volume) :=
      (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hdom_m hBsub (ae_of_all _ fun p hp ↦ by
        obtain ⟨_, h1, h2⟩ := eq_zero_of_notMem_tsupport_test fun hm ↦ hp.2 (hsupp_B hm)
        simp [h1, h2]),
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hdom_m hBsub (ae_of_all _ fun p hp ↦ by
        rw [(eq_zero_of_notMem_tsupport_test fun hm ↦ hp.2 (hsupp_B hm)).1, mul_zero])]
    have hb_pos : 0 < b := ha.trans hab
    obtain ⟨M₀, hM₀⟩ := hu.bdd_initial; obtain ⟨MF, hMF⟩ := hu.2.2.2.1 b hb_pos
    obtain ⟨ML₀, hML₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 b ×ˢ Icc (-R) R) hLφ_cont.continuousOn
    set ML : ℝ := max ML₀ 0
    have hML : ∀ p ∈ B, |adjOp φ p.1 p.2| ≤ ML := fun p hp ↦
      (hML₀ p ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩).trans (le_max_left _ _)
    set μB : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 b)).prod (volume.restrict (Icc (-R) R))
    have hμB_eq : (volume.prod volume).restrict B = μB := by rw [← Measure.prod_restrict]
    have haeB : ∀ᵐ p : ℝ × ℝ ∂μB, p ∈ B := by rw [← hμB_eq]; exact ae_restrict_mem hBm
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) b)) := ⟨by simp⟩
    have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := ⟨by simp⟩
    set F_u : ℝ → ℝ → ℝ := fun s y ↦ F s y (u s y)
    have hS_int : Integrable (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ p.1 p.2 *
        adjOp φ p.1 p.2) μB :=
      (integrable_const (max M₀ 0 * ML)).mono'
        ((stronglyMeasurable_heatCauchyPotential_uncurry hu.stronglyMeasurable_initial).mul
          hLφ_cont.stronglyMeasurable).aestronglyMeasurable
        (haeB.mono fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((abs_heatCauchyPotential_le hM₀ p.1 p.2).trans (le_max_left _ _))
            (hML p hp) (abs_nonneg _) (le_max_right _ _))
    have hD_int : Integrable (fun p : ℝ × ℝ ↦
        TauCeti.heatDuhamelPotential F_u p.1 p.2 * adjOp φ p.1 p.2) μB := by
      have hae_eq : (fun p : ℝ × ℝ ↦ TauCeti.heatDuhamelPotential F_u p.1 p.2) =ᵐ[μB]
          fun p ↦ u p.1 p.2 - TauCeti.heatCauchyPotential u₀ p.1 p.2 :=
        haeB.mono fun p hp ↦ by linarith [hu.2.2.2.2 p.1 hp.1.1.le p.2]
      refine (integrable_const (max MF 0 * b * ML)).mono'
        ((hu.1.sub (stronglyMeasurable_heatCauchyPotential_uncurry
          hu.stronglyMeasurable_initial)).aestronglyMeasurable.congr hae_eq.symm |>.mul
          hLφ_cont.aestronglyMeasurable) (haeB.mono fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hDb : |TauCeti.heatDuhamelPotential F_u p.1 p.2| ≤ max MF 0 * b := by
            rw [← Real.norm_eq_abs]
            exact (TauCeti.norm_heatDuhamelPotential_le (f := F_u) (M := max MF 0) hp.1.1.le
              ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ae_of_all _ fun y ↦
                (hMF s ⟨hs.1.le, hs.2.le.trans hp.1.2⟩ y).trans (le_max_left _ _))) p.2).trans
              (mul_le_mul_of_nonneg_left hp.1.2 (le_max_right _ _))
          exact mul_le_mul hDb (hML p hp) (abs_nonneg _) (by positivity))
    change ∫ p in B, u p.1 p.2 * adjOp φ p.1 p.2 ∂(volume.prod volume) = _
    rw [show ∫ p in B, u p.1 p.2 * adjOp φ p.1 p.2 ∂(volume.prod volume) =
        (∫ p : ℝ × ℝ, TauCeti.heatCauchyPotential u₀ p.1 p.2 * adjOp φ p.1 p.2 ∂μB) +
        (∫ p : ℝ × ℝ, TauCeti.heatDuhamelPotential F_u p.1 p.2 * adjOp φ p.1 p.2 ∂μB) by
      rw [← integral_add hS_int hD_int, ← hμB_eq]
      exact setIntegral_congr_fun hBm fun p hp ↦ by rw [hu.2.2.2.2 p.1 hp.1.1.le p.2, add_mul],
      weak_hom_eq_zero ha hab hφ hcs hbox hu.stronglyMeasurable_initial hM₀ hLφ_cont hML, zero_add,
      weak_duhamel_eq_rhs ha hab (le_max_right _ _) hφ hcs hbox hu.2.2.1 hMF hLφ_cont hML]
  · rw [not_nonempty_iff_eq_empty] at hne
    have h0 : ∀ p : ℝ × ℝ, φ p.1 p.2 = 0 ∧ deriv (fun s ↦ φ s p.2) p.1 = 0 ∧
        deriv (deriv (φ p.1)) p.2 = 0 := fun p ↦
      eq_zero_of_notMem_tsupport_test (by rw [hne]; exact notMem_empty p)
    simp [fun p ↦ (h0 p).1, fun p ↦ (h0 p).2.1, fun p ↦ (h0 p).2.2]

end Bridges

/-! ### Section 2: Spatial Limit Preservation and Concrete Witnesses -/

section SpatialLimits

/-- **Uniform spatial limit preservation at $-\infty$.** If $u_0 : \mathbb{R} \to \mathbb{R}$ is
bounded, almost everywhere strongly measurable, and satisfies $u_0(x) \to \ell$ as
$x \to -\infty$, then $(\mathcal{S} u_0)(t, x) \to \ell$ as $x \to -\infty$ uniformly for
$t \in [0, T]$. -/
theorem tendsto_heatCauchyPotential_atBot_uniform {u₀ : ℝ → ℝ} {M T ℓ : ℝ}
    (hu₀_m : AEStronglyMeasurable u₀ volume) (hM : ∀ y, |u₀ y| ≤ M)
    (hlim : Tendsto u₀ atBot (𝓝 ℓ)) :
    ∀ ε > 0, ∃ X : ℝ, ∀ t ∈ Icc 0 T, ∀ x ≤ X, |TauCeti.heatCauchyPotential u₀ t x - ℓ| < ε := by
  intro ε hε; set C : ℝ := max M 0 + |ℓ| + 1; have hC : 0 < C := by positivity
  have hdiff_bd : ∀ z, |u₀ z - ℓ| ≤ C := fun z ↦ (abs_sub _ _).trans (by
    linarith [(hM z).trans (le_max_left M 0)])
  have htail : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, if |y| ≤ (n : ℝ) then 0 else TauCeti.heatKernel 1 y)
      atTop (𝓝 0) := by
    rw [← integral_zero (μ := (volume : Measure ℝ)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (TauCeti.heatKernel 1)
      (fun n ↦ (stronglyMeasurable_const.piecewise
        (measurableSet_le continuous_abs.measurable measurable_const)
        (TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.stronglyMeasurable
        ).aestronglyMeasurable)
      (TauCeti.integrable_heatKernel one_pos)
      (fun n ↦ ae_of_all _ fun y ↦ by
        split_ifs
        · simp [(TauCeti.heatKernel_pos one_pos y).le]
        · rw [Real.norm_eq_abs, abs_of_pos (TauCeti.heatKernel_pos one_pos y)])
      (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈|y|⌉₊).mono
        fun n hn ↦ by
          have hy : |y| ≤ (n : ℝ) := (Nat.le_ceil |y|).trans (by exact_mod_cast hn)
          simp [hy]))
  obtain ⟨N, hN⟩ :=
    ((tendsto_order.mp htail).2 (ε / (2 * C)) (by positivity)).exists_forall_of_atTop
  obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp
    (hlim.eventually (Metric.ball_mem_nhds ℓ (half_pos hε)))
  refine ⟨A - √T * N, fun t ht x hx ↦ ?_⟩
  rw [← heatCauchyPotential_const ℓ t x, ← heatCauchyPotential_sub_ae hu₀_m (ae_of_all _ hM)
    aestronglyMeasurable_const (ae_of_all _ fun _ ↦ le_rfl), TauCeti.heatCauchyPotential_def]
  simp only [smul_eq_mul]
  set g : ℝ → ℝ := fun y ↦ TauCeti.heatKernel 1 y * (ε / 2) +
    (if |y| ≤ (N : ℝ) then 0 else TauCeti.heatKernel 1 y) * C
  have htail_int : Integrable (fun y : ℝ ↦ if |y| ≤ (N : ℝ) then 0 else TauCeti.heatKernel 1 y)
      volume := (TauCeti.integrable_heatKernel one_pos).mono'
    (stronglyMeasurable_const.piecewise
      (measurableSet_le continuous_abs.measurable measurable_const)
      (TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.stronglyMeasurable
      ).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      split_ifs
      · simp [(TauCeti.heatKernel_pos one_pos y).le]
      · rw [Real.norm_eq_abs, abs_of_pos (TauCeti.heatKernel_pos one_pos y)])
  have hg_int : Integrable g volume :=
    ((TauCeti.integrable_heatKernel one_pos).mul_const _).add (htail_int.mul_const C)
  have hle : |∫ y : ℝ, TauCeti.heatKernel 1 y * (u₀ (x - √t * y) - ℓ)| ≤ ∫ y : ℝ, g y := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun y ↦ norm_nonneg (TauCeti.heatKernel 1 y * (u₀ (x - √t * y) - ℓ)))
      hg_int (ae_of_all _ fun y ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos one_pos y)]
    by_cases hy : |y| ≤ (N : ℝ)
    · have hz : x - √t * y ≤ A := by
        have h1 : √t * (-y) ≤ √T * N :=
          (mul_le_mul_of_nonneg_left (neg_le_abs y) (Real.sqrt_nonneg t)).trans
            (mul_le_mul (Real.sqrt_le_sqrt ht.2) hy (abs_nonneg y) (Real.sqrt_nonneg T))
        linarith
      have h2 : |u₀ (x - √t * y) - ℓ| ≤ ε / 2 := (by simpa [Real.dist_eq] using hA _ hz : _ < _).le
      simp only [g, hy, ↓reduceIte, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left h2 (TauCeti.heatKernel_pos one_pos y).le
    · simp only [g, hy, ↓reduceIte]
      have h1 := mul_le_mul_of_nonneg_left (hdiff_bd (x - √t * y))
        (TauCeti.heatKernel_pos one_pos y).le
      have h2 : 0 ≤ TauCeti.heatKernel 1 y * (ε / 2) :=
        mul_nonneg (TauCeti.heatKernel_pos one_pos y).le (half_pos hε).le
      linarith
  have hg_val : ∫ y : ℝ, g y < ε := by
    rw [integral_add ((TauCeti.integrable_heatKernel one_pos).mul_const _) (htail_int.mul_const C),
      integral_mul_const, integral_mul_const, TauCeti.integral_heatKernel one_pos, one_mul]
    have hN0 := mul_lt_mul_of_pos_right (hN N le_rfl) hC
    have hCeq : ε / (2 * C) * C = ε / 2 := by field_simp [hC.ne']
    linarith
  exact hle.trans_lt hg_val

/-- **Uniform spatial limit preservation at $+\infty$.** If $u_0 : \mathbb{R} \to \mathbb{R}$ is
bounded, almost everywhere strongly measurable, and satisfies $u_0(x) \to \ell$ as
$x \to +\infty$, then $(\mathcal{S} u_0)(t, x) \to \ell$ as $x \to +\infty$ uniformly for
$t \in [0, T]$. -/
theorem tendsto_heatCauchyPotential_atTop_uniform {u₀ : ℝ → ℝ} {M T ℓ : ℝ}
    (hu₀_m : AEStronglyMeasurable u₀ volume) (hM : ∀ y, |u₀ y| ≤ M)
    (hlim : Tendsto u₀ atTop (𝓝 ℓ)) :
    ∀ ε > 0, ∃ X : ℝ, ∀ t ∈ Icc 0 T, ∀ x ≥ X, |TauCeti.heatCauchyPotential u₀ t x - ℓ| < ε := by
  intro ε hε
  obtain ⟨X, hX⟩ := tendsto_heatCauchyPotential_atBot_uniform (T := T) (u₀ := fun y ↦ u₀ (-y))
    (hu₀_m.comp_measurePreserving (Measure.measurePreserving_neg volume)) (fun y ↦ hM (-y))
    (hlim.comp tendsto_neg_atBot_atTop) ε hε
  refine ⟨-X, fun t ht x hx ↦ ?_⟩
  have heq : TauCeti.heatCauchyPotential (fun y ↦ u₀ (-y)) t (-x) =
      TauCeti.heatCauchyPotential u₀ t x := by
    simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul]
    rw [← integral_neg_eq_self (fun y : ℝ ↦ TauCeti.heatKernel 1 y * u₀ (-(-x - √t * y)))]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only
      rw [TauCeti.heatKernel_neg]; congr 2; ring)
  rw [← heq]; exact hX t ht (-x) (by linarith)

end SpatialLimits

section Witnesses

/-- **Linear damping positive witness.** For any bounded strongly measurable $u_0$, the function
$u(t, x) = e^{-t} (\mathcal{S} u_0)(t, x)$ is a global mild (Duhamel) solution of
$\partial_t u - \partial_{xx} u = -u$ with initial datum $u_0$. -/
theorem isGlobalDuhamelSolution_damped_heat {u₀ : ℝ → ℝ} {M : ℝ}
    (hu₀_m : StronglyMeasurable u₀) (hM : ∀ y, |u₀ y| ≤ M) :
    IsGlobalDuhamelSolution (fun _ _ z ↦ -z) u₀
      (fun t x ↦ Real.exp (-t) * TauCeti.heatCauchyPotential u₀ t x) := by
  set u : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t) * TauCeti.heatCauchyPotential u₀ t x
  have hu_m : StronglyMeasurable (Function.uncurry u) :=
    (Real.continuous_exp.comp continuous_fst.neg).stronglyMeasurable.mul
      (stronglyMeasurable_heatCauchyPotential_uncurry hu₀_m)
  have hu_b : ∀ T > 0, ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ B := fun _ _ ↦
    ⟨max M 0, fun t ht x ↦ by
      have hu_abs : |u t x| = Real.exp (-t) * |TauCeti.heatCauchyPotential u₀ t x| := by
        simp [u, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [hu_abs]
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
        ((abs_heatCauchyPotential_le hM t x).trans (le_max_left _ _)) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)⟩
  have hFu_m : StronglyMeasurable (Function.uncurry fun s y ↦ -u s y) := hu_m.neg
  rw [isGlobalDuhamelSolution_iff_shiftedDuhamel (F := fun _ _ z ↦ -z) (K := 1)
    hu₀_m ⟨M, hM⟩ hu_m hu_b hFu_m
    (fun T hT ↦ let ⟨B, hB⟩ := hu_b T hT; ⟨B, fun t ht x ↦ by rw [abs_neg]; exact hB t ht x⟩)]
  intro t _ x
  simp [u, shiftedDuhamelOp_def, neg_add_cancel, heatCauchyPotential_const]

/-- **Linear damping weak parabolic witness.** The exponentially damped heat flow
$u(t, x) = e^{-t} (\mathcal{S} u_0)(t, x)$ is a weak parabolic solution of
$\partial_t u - \partial_{xx} u = -u$ on $(0, T) \times \mathbb{R}$ for every $T \in \mathbb{R}$. -/
theorem isWeakParabolicSolution_damped_heat {T M : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_m : StronglyMeasurable u₀) (hM : ∀ y, |u₀ y| ≤ M) :
    IsWeakParabolicSolution T (fun _ _ z ↦ -z)
      (fun t x ↦ Real.exp (-t) * TauCeti.heatCauchyPotential u₀ t x) :=
  isWeakParabolicSolution_of_isGlobalDuhamelSolution (isGlobalDuhamelSolution_damped_heat hu₀_m hM)

/-- **Fisher--KPP weak parabolic witness.** For any strongly measurable initial datum
$u_0 : \mathbb{R} \to [0, 1]$, the unique $[0, 1]$-valued global mild solution of
$\partial_t u - \partial_{xx} u = u(1 - u)$ is a weak parabolic solution on $(0, T) \times
\mathbb{R}$ for every $T \in \mathbb{R}$. -/
theorem isWeakParabolicSolution_fisherKPP {u₀ : ℝ → ℝ}
    (hu₀_m : StronglyMeasurable u₀) (hu₀_mem : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) :
    ∃ u : ℝ → ℝ → ℝ, IsGlobalDuhamelSolution (fun _ _ z ↦ z * (1 - z)) u₀ u ∧
      (∀ t ≥ 0, ∀ x, u t x ∈ Icc (0 : ℝ) 1) ∧ ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) ∧
      (∀ T : ℝ, IsWeakParabolicSolution T (fun _ _ z ↦ z * (1 - z)) u) ∧
      ∀ v : ℝ → ℝ → ℝ, IsGlobalDuhamelSolution (fun _ _ z ↦ z * (1 - z)) u₀ v →
        (∀ s ≥ 0, ∀ y, v s y ∈ Icc (0 : ℝ) 1) → ∀ t ≥ 0, ∀ x, v t x = u t x := by
  obtain ⟨u, hsol, hmem, hcont, huniq⟩ := exists_isGlobalDuhamelSolution_fisherKPP hu₀_m hu₀_mem
  exact ⟨u, hsol, hmem, hcont, fun _ ↦ isWeakParabolicSolution_of_isGlobalDuhamelSolution hsol,
    huniq⟩

/-- **Peano non-uniqueness negative witness.** Without a Lipschitz hypothesis on $F$, global mild
uniqueness fails: for $F(t, x, z) = 2 \sqrt{|z|}$ and $u_0 \equiv 0$, both $u \equiv 0$ and
$v(t, x) = (\max(t, 0))^2$ are global Duhamel solutions with $u(1, 0) = 0 \ne 1 = v(1, 0)$. -/
theorem exists_distinct_isGlobalDuhamelSolution_peano :
    ∃ u v : ℝ → ℝ → ℝ,
      IsGlobalDuhamelSolution (fun _ _ z ↦ 2 * √|z|) (fun _ ↦ 0) u ∧
      IsGlobalDuhamelSolution (fun _ _ z ↦ 2 * √|z|) (fun _ ↦ 0) v ∧ u 1 0 ≠ v 1 0 := by
  have hv_sol : IsGlobalDuhamelSolution (fun _ _ z ↦ 2 * √|z|) (fun _ ↦ 0)
      (fun t _ ↦ (max t 0) ^ 2) := by
    refine ⟨((continuous_fst.max (continuous_const (y := (0 : ℝ)))).pow 2).stronglyMeasurable,
      fun T _ ↦ ⟨T ^ 2, fun t ht _ ↦ ?_⟩,
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp
        ((continuous_fst.max (continuous_const (y := (0 : ℝ)))).pow 2)))).stronglyMeasurable,
      fun T _ ↦ ⟨2 * T, fun t ht _ ↦ ?_⟩, fun t ht x ↦ ?_⟩
    · dsimp only
      rw [max_eq_left ht.1, abs_of_nonneg (sq_nonneg t)]
      exact sq_le_sq' (by linarith [ht.1, ht.2]) ht.2
    · dsimp only
      rw [max_eq_left ht.1, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1,
        abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    · dsimp only
      rw [heatCauchyPotential_const, zero_add, max_eq_left ht,
        heatDuhamelPotential_eq_integral_heatCauchyPotential ht x]
      have hcongr : ∫ s in (0 : ℝ)..t,
          TauCeti.heatCauchyPotential (fun _ ↦ 2 * √|(max s 0) ^ 2|) (t - s) x =
          ∫ s in (0 : ℝ)..t, 2 * s := intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs
        rw [heatCauchyPotential_const, max_eq_left hs.1, abs_of_nonneg (sq_nonneg s),
          Real.sqrt_sq hs.1]
      rw [hcongr]
      have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s := fun s _ ↦ by
        simpa using hasDerivAt_pow 2 s
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul continuous_id).intervalIntegrable 0 t)).symm
  refine ⟨fun _ _ ↦ 0, fun t _ ↦ (max t 0) ^ 2,
    ⟨stronglyMeasurable_const, fun _ _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩,
      stronglyMeasurable_const, fun _ _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩,
      fun t ht x ↦ by
        rw [heatCauchyPotential_const, zero_add,
          heatDuhamelPotential_eq_integral_heatCauchyPotential ht x]
        simp [heatCauchyPotential_const]⟩,
    hv_sol, by norm_num⟩

end Witnesses

end TauCeti.PDE
