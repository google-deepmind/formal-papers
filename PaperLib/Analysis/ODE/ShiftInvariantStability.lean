/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local Asymptotic Stability of Translation-Invariant Equilibrium Manifolds

This module develops local asymptotic stability, finite-horizon Lyapunov stability, global forward
solution existence, and pointwise exponential convergence to translation-invariant equilibrium
manifolds for finite-dimensional autonomous ODEs `x'(t) = f(x(t))`, reusing
`PaperLib.Analysis.ODE.LocalStability`, `PaperLib.Analysis.ODE.PlanarEquilibrium`, and
`PaperLib.Analysis.ODE.CompactExit`.

The main components are:

1. **Exponentially-bounded-derivative convergence (`ODE`)**:
   finite-horizon increment bounds on `[s, t]` and global `[0, ∞)` Cauchy convergence for curves
   into a real normed space whose right-hand derivative satisfies `‖y' u‖ ≤ M * Real.exp (-α * u)`,
   without requiring continuity or Bochner integrability of `y'`.
2. **Product-space decoupled center-stable convergence (`ODE`)**:
   for autonomous systems `(y', z') = (g₁(z), g₂(z))` on `C × W` with `g₁ 0 = 0`, `g₂ 0 = 0`,
   Fréchet derivatives `A₁` and `B` at `0`, and `B.IsHurwitzStable`, finite-horizon `[0, T]`
   trapping/decay bounds and global `[0, ∞)` exponential convergence to a trajectory-dependent
   equilibrium `(y_inf, 0)` on `C × {0}`.
3. **General invariant-set stability predicates (`ODE`)**:
   nonempty-guarded `ODE.IsLyapunovStableSet` (over finite-horizon local forward solutions
   `ODE.IsLocalForwardODESol`), `ODE.IsLocallyAsymptoticallyStableSet`, and
   `ODE.HasLocalPointwiseAttractionToSet` (requiring global forward solution existence
   `ODE.IsGlobalForwardODESol` on the open attraction neighborhood `Ξ`), together with definitional
   APIs, empty-set non-vacuity guards, and the implication from pointwise attraction to
   `Metric.infDist (x t) S → 0`.
4. **Coordinate-free translation-invariant 1D equilibrium manifold stability (`ODE`)**:
   for a translation-invariant vector field `f (x + c • v₀) = f x` with `f x₀ = 0`, a splitting
   functional `ℓ : E →L[ℝ] ℝ` with `ℓ v₀ = 1`, and Fréchet derivative `A` at `x₀` whose restriction
   to `LinearMap.ker ℓ` is Hurwitz stable, we construct the continuous linear equivalence
   `E ≃L[ℝ] ℝ × LinearMap.ker ℓ`, prove finite-horizon `ODE.IsLyapunovStableSet f M` and canonical
   point stability `ODE.IsLyapunovStable f x_star` for every `x_star ∈ M`, and—under local
   Lipschitz regularity around `x₀`—prove global forward solution existence on an open tube `Ξ ⊇ M`
   via compact trapping (`ODE.exists_globalForwardODESol_of_compact_trap`), pointwise exponential
   convergence to `x_dag ∈ M`, `ODE.HasLocalPointwiseAttractionToSet f M`, and
   `ODE.IsLocallyAsymptoticallyStableSet f M`.
5. **Nontrivial positive and sharpness witnesses on `ℝ × ℝ`**:
   nonlinear shift-invariant stability for `f (y, z) = (z + z ^ 2, -z + z ^ 2)` and failure of
   Lyapunov set stability for the unstable shift-invariant system `f (y, z) = (z, z)`.

## Main declarations

* `ODE.norm_sub_le_of_norm_hasDerivWithinAt_le_exp_Icc`,
  `ODE.norm_sub_le_of_norm_hasDerivWithinAt_le_exp`,
  `ODE.exists_tendsto_of_norm_hasDerivWithinAt_le_exp`.
* `ODE.exists_manifold_localExpConv_prod`.
* `ODE.IsLyapunovStableSet`, `ODE.IsLocallyAsymptoticallyStableSet`,
  `ODE.HasLocalPointwiseAttractionToSet`,
  `ODE.not_isLyapunovStableSet_empty`,
  `ODE.not_isLocallyAsymptoticallyStableSet_empty`,
  `ODE.not_hasLocalPointwiseAttractionToSet_empty`,
  `ODE.HasLocalPointwiseAttractionToSet.exists_open_tendsto_infDist`,
  `ODE.isLocallyAsymptoticallyStableSet_of_isLyapunovStableSet_of_pointwiseAttraction`.
* `ODE.shiftSplittingEquiv`,
  `ODE.infDist_affineLine_le_norm_transverse`,
  `ODE.norm_transverse_le_mul_infDist_affineLine`,
  `ODE.isLyapunovStableSet_of_shiftInvariant_isHurwitzStable`,
  `ODE.lyapunovStable_point_of_shiftInvariant_isHurwitzStable`,
  `ODE.exists_nhd_pointwiseExpConv_of_shiftInvariant_isHurwitzStable`,
  `ODE.isLocallyAsymptoticallyStableSet_of_shiftInvariant_isHurwitzStable`,
  `ODE.hasLocalPointwiseAttractionToSet_of_shiftInvariant_isHurwitzStable`.
* `ODE.shiftInvariant_nonlinear_planar_witness`,
  `ODE.not_isLyapunovStableSet_unstable_planar_witness`.

## References

* Yemi Ojo, Khaled Laib, Ioannis Lestas, *On the synchronization of the Kuramoto-type model of
  oscillators with lossy couplings*, arXiv:2212.09634 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Exponentially-Bounded-Derivative Convergence -/

section ExpDerivConvergence

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- **Finite-horizon exponential derivative increment bound**: if `y : ℝ → C` is continuous on
`[s, t]` (`s ≤ t`) and has right-hand derivative `y' u` satisfying
`‖y' u‖ ≤ M * Real.exp (-α * u)` for all `u ∈ [s, t)` (with `M ≥ 0` and `α > 0`), then
`‖y t - y s‖ ≤ (M / α) * (Real.exp (-α * s) - Real.exp (-α * t))`. -/
theorem norm_sub_le_of_norm_hasDerivWithinAt_le_exp_Icc
    {y y' : ℝ → C} {M α s t : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hst : s ≤ t)
    (hy_cont : ContinuousOn y (Set.Icc s t))
    (hy_deriv : ∀ u ∈ Set.Ico s t, HasDerivWithinAt y (y' u) (Set.Ici u) u)
    (hbound : ∀ u ∈ Set.Ico s t, ‖y' u‖ ≤ M * Real.exp (-α * u)) :
    ‖y t - y s‖ ≤ (M / α) * (Real.exp (-α * s) - Real.exp (-α * t)) := by
  have hle_eps : ∀ ε > (0 : ℝ),
      ‖y t - y s‖ ≤ ((M + ε) / α) * (Real.exp (-α * s) - Real.exp (-α * t)) := by
    intro ε hε
    let g : ℝ → C := fun u ↦ y u - y s
    let B : ℝ → ℝ := fun u ↦ ((M + ε) / α) * (Real.exp (-α * s) - Real.exp (-α * u))
    let B' : ℝ → ℝ := fun u ↦ (M + ε) * Real.exp (-α * u)
    have hg_cont : ContinuousOn g (Set.Icc s t) := hy_cont.sub continuousOn_const
    have hg_deriv : ∀ u ∈ Set.Ico s t, HasDerivWithinAt g (y' u) (Set.Ici u) u := fun u hu ↦ by
      simpa only [g, sub_zero] using
        (hy_deriv u hu).fun_sub (hasDerivWithinAt_const u (Set.Ici u) (y s))
    have hB_deriv : ∀ u : ℝ, HasDerivAt B (B' u) u := by
      intro u
      have h1 : HasDerivAt (fun v : ℝ ↦ -α * v) (-α) u := by
        simpa using (hasDerivAt_id u).const_mul (-α)
      have h3 : HasDerivAt (fun v : ℝ ↦ Real.exp (-α * s) - Real.exp (-α * v))
          (-(Real.exp (-α * u) * (-α))) u := by
        simpa using (hasDerivAt_const u (Real.exp (-α * s))).fun_sub h1.exp
      refine (h3.const_mul ((M + ε) / α)).congr_deriv ?_
      dsimp only [B']; field_simp [hα.ne']
    have hinit : ‖g s‖ ≤ B s := by simp [g, B]
    have hstrict : ∀ u ∈ Set.Ico s t, ‖g u‖ = B u → ‖y' u‖ < B' u := fun u hu _ ↦
      (hbound u hu).trans_lt (mul_lt_mul_of_pos_right (lt_add_of_pos_right M hε) (Real.exp_pos _))
    exact image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      hg_cont hg_deriv hinit hB_deriv hstrict ⟨hst, le_rfl⟩
  have hdiff_nonneg : 0 ≤ Real.exp (-α * s) - Real.exp (-α * t) := by
    linarith [Real.exp_le_exp.mpr (show -α * t ≤ -α * s by nlinarith)]
  by_contra hnot
  push Not at hnot
  rcases hdiff_nonneg.eq_or_lt with hzero | hpos
  · have h1 := hle_eps 1 one_pos
    rw [← hzero, mul_zero] at h1 hnot; linarith
  · let δ : ℝ := ‖y t - y s‖ - (M / α) * (Real.exp (-α * s) - Real.exp (-α * t))
    have hδ : 0 < δ := sub_pos.mpr hnot
    let ε : ℝ := (δ * α) / (2 * (Real.exp (-α * s) - Real.exp (-α * t)))
    have hbound_ε := hle_eps ε (div_pos (mul_pos hδ hα) (mul_pos two_pos hpos))
    have hexpand : ((M + ε) / α) * (Real.exp (-α * s) - Real.exp (-α * t)) =
        (M / α) * (Real.exp (-α * s) - Real.exp (-α * t)) + δ / 2 := by
      have hterm : (ε / α) * (Real.exp (-α * s) - Real.exp (-α * t)) = δ / 2 := by
        dsimp only [ε]
        have hpos_ne' : Real.exp (-(α * s)) - Real.exp (-(α * t)) ≠ 0 := by
          simpa [neg_mul] using hpos.ne'
        field_simp [hpos_ne', hα.ne']
      rw [add_div, add_mul, hterm]
    linarith

/-- **Exponential derivative increment bound on `[0, ∞)`**: if `y : ℝ → C` is continuous on
`[0, ∞)` and has right-hand (within `[0, ∞)`) derivative `y' t` satisfying
`‖y' t‖ ≤ M * Real.exp (-α * t)` for all `t ≥ 0` (with `M ≥ 0` and `α > 0`), then for all
`0 ≤ s ≤ t`, `‖y t - y s‖ ≤ (M / α) * (Real.exp (-α * s) - Real.exp (-α * t))`. -/
theorem norm_sub_le_of_norm_hasDerivWithinAt_le_exp
    {y y' : ℝ → C} {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hy_cont : ContinuousOn y (Set.Ici 0))
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (y' t) (Set.Ici 0) t)
    (hbound : ∀ t ≥ (0 : ℝ), ‖y' t‖ ≤ M * Real.exp (-α * t))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖y t - y s‖ ≤ (M / α) * (Real.exp (-α * s) - Real.exp (-α * t)) :=
  norm_sub_le_of_norm_hasDerivWithinAt_le_exp_Icc hM hα hst
    (hy_cont.mono fun _ hu ↦ hs.trans hu.1)
    (fun u hu ↦ (hy_deriv u (hs.trans hu.1)).mono (Set.Ici_subset_Ici.mpr (hs.trans hu.1)))
    (fun u hu ↦ hbound u (hs.trans hu.1))

/-- **Exponentially-bounded-derivative convergence**: in a complete real normed space `C`, any
curve `y : ℝ → C` continuous on `[0, ∞)` with right-hand derivative `y'` satisfying
`‖y' t‖ ≤ M * Real.exp (-α * t)` (`M ≥ 0`, `α > 0`) converges as `t → ∞` to a limit `y_inf : C`
with quantitative tail and total-excursion bounds:
- `Filter.Tendsto y Filter.atTop (𝓝 y_inf)`,
- `∀ t ≥ 0, ‖y t - y_inf‖ ≤ (M / α) * Real.exp (-α * t)`,
- `∀ t ≥ 0, ‖y t - y 0‖ ≤ (M / α) * (1 - Real.exp (-α * t))`. -/
theorem exists_tendsto_of_norm_hasDerivWithinAt_le_exp
    [CompleteSpace C] {y y' : ℝ → C} {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hy_cont : ContinuousOn y (Set.Ici 0))
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (y' t) (Set.Ici 0) t)
    (hbound : ∀ t ≥ (0 : ℝ), ‖y' t‖ ≤ M * Real.exp (-α * t)) :
    ∃ y_inf : C,
      Filter.Tendsto y Filter.atTop (𝓝 y_inf) ∧
      (∀ t ≥ (0 : ℝ), ‖y t - y_inf‖ ≤ (M / α) * Real.exp (-α * t)) ∧
      (∀ t ≥ (0 : ℝ), ‖y t - y 0‖ ≤ (M / α) * (1 - Real.exp (-α * t))) := by
  have hinc : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      ‖y t - y s‖ ≤ (M / α) * (Real.exp (-α * s) - Real.exp (-α * t)) :=
    fun s t hs hst ↦
      norm_sub_le_of_norm_hasDerivWithinAt_le_exp hM hα hy_cont hy_deriv hbound hs hst
  have hinc_le : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ‖y t - y s‖ ≤ (M / α) * Real.exp (-α * s) := by
    intro s t hs hst
    have h1 := hinc hs hst
    have hpos : 0 ≤ (M / α) * Real.exp (-α * t) := by positivity
    linarith [show (M / α) * (Real.exp (-α * s) - Real.exp (-α * t)) =
      (M / α) * Real.exp (-α * s) - (M / α) * Real.exp (-α * t) by ring]
  have hcauchy : Cauchy (Filter.map y Filter.atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    have hexp_lim :
        Filter.Tendsto (fun s : ℝ ↦ (M / α) * Real.exp (-α * s)) Filter.atTop (𝓝 0) := by
      have hlin : Filter.Tendsto (fun s : ℝ ↦ -α * s) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun s : ℝ ↦ -(α * s)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id)
        exact h1.congr fun s ↦ by ring
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hlin).const_mul (M / α)
    have hev : ∀ᶠ s : ℝ in Filter.atTop, (M / α) * Real.exp (-α * s) < ε :=
      hexp_lim.eventually (Iio_mem_nhds hε)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨S₀, hS₀⟩ := hev
    let S : ℝ := max 0 S₀
    refine ⟨y '' Set.Ici S, Filter.image_mem_map (Filter.Ici_mem_atTop S), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    rcases le_total s t with hst | hts
    · rw [norm_sub_rev]
      have hS0 : 0 ≤ s := (le_max_left 0 S₀).trans hs
      have hSS₀ : S₀ ≤ s := (le_max_right 0 S₀).trans hs
      exact (hinc_le hS0 hst).trans_lt (hS₀ s hSS₀)
    · have hT0 : 0 ≤ t := (le_max_left 0 S₀).trans ht
      have hTS₀ : S₀ ≤ t := (le_max_right 0 S₀).trans ht
      exact (hinc_le hT0 hts).trans_lt (hS₀ t hTS₀)
  obtain ⟨y_inf, hy_lim⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  refine ⟨y_inf, hy_lim, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hnorm_lim : Filter.Tendsto (fun u : ℝ ↦ ‖y u - y t‖) Filter.atTop (𝓝 ‖y_inf - y t‖) :=
      (hy_lim.sub_const (y t)).norm
    have hev_le : ∀ᶠ u : ℝ in Filter.atTop, ‖y u - y t‖ ≤ (M / α) * Real.exp (-α * t) := by
      filter_upwards [Filter.Ici_mem_atTop t] with u hu
      exact hinc_le ht hu
    have hle : ‖y_inf - y t‖ ≤ (M / α) * Real.exp (-α * t) :=
      le_of_tendsto hnorm_lim hev_le
    rwa [norm_sub_rev] at hle
  · simpa only [mul_zero, Real.exp_zero] using hinc le_rfl ht

end ExpDerivConvergence

/-! ### 2. Product-Space Decoupled Center-Stable Convergence -/

section ProductCenterStable

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T Bbar : ℝ}
    (hV : ContinuousOn V (Set.Icc 0 T))
    (hVd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hV0 : V 0 < Bbar) (hdec : ∀ s ∈ Set.Ico 0 T, V s ≤ Bbar → V' s ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, V t < Bbar := fun t ht ↦ by
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | Bbar ≤ V s}
  have hV_sub : ContinuousOn V (Set.Icc 0 t) := hV.mono (Set.Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Set.Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < Bbar := by
        by_contra hge
        push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
    ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  linarith [hmem.2]

private lemma exists_ball_localExpDecay_innerProductSpace_Icc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → H} {B : H →L[ℝ] H}
    {r : ℝ} (hr : 0 < r) (hf0 : f 0 = 0) (hfderiv : HasFDerivAt f B 0) (hB : B.IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ T ≥ (0 : ℝ), ∀ z : ℝ → H, ContinuousOn z (Set.Icc 0 T) →
        (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z (f (z t)) (Set.Ici t) t) →
        ‖z 0‖ < δ →
        ∀ t ∈ Set.Icc 0 T, ‖z t‖ < r ∧ ‖z t‖ ≤ K * Real.exp (-α * t) * ‖z 0‖ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  let ρ : ℝ := min r ρ₁
  have hρ : 0 < ρ := lt_min hr hρ₁
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2
  have hBbar : 0 < Bbar := by positivity
  let μ : ℝ := 1 / (2 * c₂)
  have hμ : 0 < μ := by positivity
  let α : ℝ := μ / 2
  have hα : 0 < α := by positivity
  let K : ℝ := max 1 (Real.sqrt (c₂ / c₁))
  let δ : ℝ := min (r / 2) (Real.sqrt (Bbar / c₂))
  refine ⟨δ, ⟨lt_min (half_pos hr) (Real.sqrt_pos.mpr (div_pos hBbar hc₂)),
    (min_le_left _ _).trans_lt (half_lt_self hr)⟩, K, le_max_left _ _, α, hα,
    fun T _ z hz_cont hz_deriv hz0 ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (z s)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (z s) (f (z s))
  have hV_cont : ContinuousOn V (Set.Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn hz_cont
  have hV_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp (hz_deriv s hs)
  have hV0_lt : V 0 < Bbar := by
    by_cases hz0_eq : z 0 = 0
    · simpa [V, hz0_eq, ContinuousLinearMap.lyapunovQuadratic_zero] using hBbar
    · have hz0_pos : 0 < ‖z 0‖ := norm_pos_iff.mpr hz0_eq
      have hlt_sqrt : ‖z 0‖ < Real.sqrt (Bbar / c₂) := hz0.trans_le (min_le_right _ _)
      have hsq : ‖z 0‖ ^ 2 < Bbar / c₂ := by
        have h1 : ‖z 0‖ ^ 2 < (Real.sqrt (Bbar / c₂)) ^ 2 :=
          pow_lt_pow_left₀ hlt_sqrt hz0_pos.le two_ne_zero
        rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at h1
      calc V 0 ≤ c₂ * ‖z 0‖ ^ 2 := hup _
        _ < c₂ * (Bbar / c₂) := mul_lt_mul_of_pos_left hsq hc₂
        _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
  have hbelow_norm : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
  have hV_dec : ∀ s ∈ Set.Ico 0 T, V s ≤ Bbar → V' s ≤ -μ * V s := fun s _ hVs ↦ by
    set u : H := z s
    have hu_lt : dist (z s) 0 < ρ₁ := by
      rw [dist_zero_right]
      exact (hbelow_norm u hVs).trans_lt ((half_lt_self hρ).trans_le (min_le_right r ρ₁))
    have hrem_s : ‖f (z s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hf0, sub_zero, u] using hrem hu_lt
    set w : H := f (z s) - B u
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']
      rw [show f (z s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    have hdiv : V s / c₂ ≤ ‖u‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup u)
    calc V' s ≤ -(1 / 2 : ℝ) * ‖u‖ ^ 2 := by linarith
      _ ≤ -(1 / 2 : ℝ) * (V s / c₂) := mul_le_mul_of_nonpos_left hdiv (by norm_num)
      _ = -μ * V s := by dsimp [μ]; ring
  have hVt_lt : ∀ t ∈ Set.Icc 0 T, V t < Bbar :=
    lt_barrier_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV0_lt fun s hs hVs ↦
      (hV_dec s hs hVs).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le)
        (ContinuousLinearMap.lyapunovQuadratic_nonneg B (z s)))
  intro t ht
  have hVt_exp : V t ≤ V 0 * Real.exp (-μ * t) := by
    simpa only [sub_zero, neg_mul] using
      le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv
        (fun s hs ↦ hV_dec s hs (hVt_lt s ⟨hs.1, hs.2.le⟩).le) ht
  refine ⟨(hbelow_norm (z t) (hVt_lt t ht).le).trans_lt
      ((half_lt_self hρ).trans_le (min_le_left r ρ₁)),
    le_of_sq_le_sq ?_ (by positivity)⟩
  have h1 : c₁ * ‖z t‖ ^ 2 ≤ c₂ * ‖z 0‖ ^ 2 * Real.exp (-μ * t) :=
    (hlow _).trans (hVt_exp.trans (mul_le_mul_of_nonneg_right (hup _) (Real.exp_pos _).le))
  have h2 : ‖z t‖ ^ 2 ≤ (c₂ / c₁) * ‖z 0‖ ^ 2 * Real.exp (-μ * t) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
    linarith
  have hsq_exp : (Real.exp (-α * t)) ^ 2 = Real.exp (-μ * t) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    dsimp [α]
    ring
  have hKsq : c₂ / c₁ ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (c₂ / c₁))) 2
    rwa [Real.sq_sqrt (div_pos hc₂ hc₁).le] at this
  calc ‖z t‖ ^ 2 ≤ (c₂ / c₁) * ‖z 0‖ ^ 2 * Real.exp (-μ * t) := h2
    _ ≤ K ^ 2 * ‖z 0‖ ^ 2 * Real.exp (-μ * t) := by gcongr
    _ = (K * Real.exp (-α * t) * ‖z 0‖) ^ 2 := by rw [mul_pow, mul_pow, hsq_exp]; ring

private lemma exists_ball_localExpDecay_Icc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {g₂ : W → W} {B : W →L[ℝ] W} {r : ℝ} (hr : 0 < r)
    (hg₂0 : g₂ 0 = 0) (hg₂deriv : HasFDerivAt g₂ B 0) (hB : B.IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ T ≥ (0 : ℝ), ∀ z : ℝ → W, ContinuousOn z (Set.Icc 0 T) →
        (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z (g₂ (z t)) (Set.Ici t) t) →
        ‖z 0‖ < δ →
        ∀ t ∈ Set.Icc 0 T, ‖z t‖ < r ∧ ‖z t‖ ≤ K * Real.exp (-α * t) * ‖z 0‖ := by
  rcases subsingleton_or_nontrivial W with hsub | hnt
  · refine ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, 1, le_rfl, 1, one_pos,
      fun _ _ z _ _ _ t _ ↦ ?_⟩
    simp [Subsingleton.elim (z t) 0, Subsingleton.elim (z 0) 0, hr]
  · let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
    let eqv : W ≃L[ℝ] H := ((Module.finBasis ℝ W).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ W) → ℝ)).symm).toContinuousLinearEquiv
    let BH : H →L[ℝ] H := (eqv : W →L[ℝ] H).comp (B.comp (eqv.symm : H →L[ℝ] W))
    have hBH : BH.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff eqv B).mpr hB
    let gH : H → H := fun y ↦ eqv (g₂ (eqv.symm y))
    have hgH0 : gH 0 = 0 := by simp [gH, hg₂0]
    have hgHderiv : HasFDerivAt gH BH 0 := by
      have hg' : HasFDerivAt g₂ B (eqv.symm 0) := by simpa using hg₂deriv
      exact (eqv : W →L[ℝ] H).hasFDerivAt.comp 0
        (hg'.comp 0 (eqv.symm : H →L[ℝ] W).hasFDerivAt)
    have hC₁ : 0 < ‖(eqv : W →L[ℝ] H)‖ := norm_pos_iff.mpr fun h ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      have hev : eqv v = 0 := by simpa using DFunLike.congr_fun h v
      exact hv (eqv.injective (hev.trans (map_zero eqv).symm))
    have hC₂ : 0 < ‖(eqv.symm : H →L[ℝ] W)‖ := norm_pos_iff.mpr fun h ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      exact hv (by simpa using DFunLike.congr_fun h (eqv v))
    let C₁ : ℝ := ‖(eqv : W →L[ℝ] H)‖
    let C₂ : ℝ := ‖(eqv.symm : H →L[ℝ] W)‖
    obtain ⟨δH, ⟨hδH_pos, _⟩, KH, hKH, α, hα, hdecayH⟩ :=
      exists_ball_localExpDecay_innerProductSpace_Icc (r := r / C₂) (div_pos hr hC₂)
        hgH0 hgHderiv hBH
    let δ : ℝ := min (r / 2) (δH / C₁)
    let K : ℝ := max 1 (C₂ * KH * C₁)
    refine ⟨δ, ⟨lt_min (half_pos hr) (div_pos hδH_pos hC₁),
      (min_le_left _ _).trans_lt (half_lt_self hr)⟩, K, le_max_left _ _, α, hα,
      fun T hT z hz_cont hz_deriv hz0 t ht ↦ ?_⟩
    let y : ℝ → H := fun s ↦ eqv (z s)
    have hy_cont : ContinuousOn y (Set.Icc 0 T) := eqv.continuous.comp_continuousOn hz_cont
    have hy_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt y (gH (y s)) (Set.Ici s) s :=
      fun s hs ↦ by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, y, gH,
          ContinuousLinearEquiv.symm_apply_apply] using
          (eqv : W →L[ℝ] H).hasFDerivAt.comp_hasDerivWithinAt s (hz_deriv s hs)
    have h0le : ‖y 0‖ ≤ C₁ * ‖z 0‖ := ContinuousLinearMap.le_opNorm (eqv : W →L[ℝ] H) (z 0)
    have hy0 : ‖y 0‖ < δH :=
      h0le.trans_lt ((mul_lt_mul_of_pos_left (hz0.trans_le (min_le_right _ _)) hC₁).trans_eq
        (mul_div_cancel₀ δH hC₁.ne'))
    obtain ⟨hballH, hdecH⟩ := hdecayH T hT y hy_cont hy_deriv hy0 t ht
    have hback : ‖z t‖ ≤ C₂ * ‖y t‖ := by
      rw [show z t = (eqv.symm : H →L[ℝ] W) (y t) by simp [y]]
      exact ContinuousLinearMap.le_opNorm (eqv.symm : H →L[ℝ] W) (y t)
    refine ⟨hback.trans_lt ((mul_lt_mul_of_pos_left hballH hC₂).trans_eq
      (mul_div_cancel₀ r hC₂.ne')), ?_⟩
    calc ‖z t‖ ≤ C₂ * ‖y t‖ := hback
      _ ≤ C₂ * (KH * Real.exp (-α * t) * ‖y 0‖) := mul_le_mul_of_nonneg_left hdecH hC₂.le
      _ ≤ C₂ * (KH * Real.exp (-α * t) * (C₁ * ‖z 0‖)) := by gcongr
      _ = (C₂ * KH * C₁) * Real.exp (-α * t) * ‖z 0‖ := by ring
      _ ≤ K * Real.exp (-α * t) * ‖z 0‖ := by gcongr; exact le_max_right _ _

variable {C W : Type*}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ C] [FiniteDimensional ℝ W] in
private lemma exists_linear_bound_of_hasFDerivAt_zero
    {g : W → C} {A : W →L[ℝ] C} (hg0 : g 0 = 0) (hgderiv : HasFDerivAt g A 0) :
    ∃ r > (0 : ℝ), ∀ z : W, ‖z‖ < r → ‖g z‖ ≤ (‖A‖ + 1) * ‖z‖ := by
  have ho := hgderiv.isLittleO
  have hev := ho.bound (show (0 : ℝ) < 1 by norm_num)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hbound⟩ := hev
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  have hrem : ‖g z - A z‖ ≤ 1 * ‖z‖ := by
    have := hbound (y := z) (by simpa [dist_eq_norm] using hz)
    simpa [hg0] using this
  calc ‖g z‖ = ‖(g z - A z) + A z‖ := by abel_nf
    _ ≤ ‖g z - A z‖ + ‖A z‖ := norm_add_le _ _
    _ ≤ 1 * ‖z‖ + ‖A‖ * ‖z‖ := add_le_add hrem (A.le_opNorm z)
    _ = (‖A‖ + 1) * ‖z‖ := by ring

private lemma exists_manifold_localExpConv_prod_with_radius
    {g₁ : W → C} {g₂ : W → W} {A₁ : W →L[ℝ] C} {B : W →L[ℝ] W} {r_out : ℝ}
    (hr_out : 0 < r_out) (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    (hg₁deriv : HasFDerivAt g₁ A₁ 0) (hg₂deriv : HasFDerivAt g₂ B 0)
    (hB : B.IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r_out, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      (∀ T ≥ (0 : ℝ), ∀ x : ℝ → C × W, ContinuousOn x (Set.Icc 0 T) →
        (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (g₁ (x t).2, g₂ (x t).2) (Set.Ici t) t) →
        ‖(x 0).2‖ < δ →
        ∀ t ∈ Set.Icc 0 T,
          ‖(x t).2‖ < r_out ∧
          ‖(x t).2‖ ≤ K * Real.exp (-α * t) * ‖(x 0).2‖ ∧
          ‖(x t).1 - (x 0).1‖ ≤ K * ‖(x 0).2‖) ∧
      (∀ x : ℝ → C × W, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (g₁ (x t).2, g₂ (x t).2) (Set.Ici 0) t) →
        ‖(x 0).2‖ < δ →
        ∃ y_inf : C,
          (∀ t ≥ (0 : ℝ), ‖(x t).2‖ ≤ K * Real.exp (-α * t) * ‖(x 0).2‖) ∧
          (∀ t ≥ (0 : ℝ), ‖(x t).1 - y_inf‖ ≤ K * Real.exp (-α * t) * ‖(x 0).2‖) ∧
          (∀ t ≥ (0 : ℝ), ‖(x t).1 - (x 0).1‖ ≤ K * ‖(x 0).2‖) ∧
          (∀ t ≥ (0 : ℝ), ‖x t - (y_inf, (0 : W))‖ ≤ K * Real.exp (-α * t) * ‖(x 0).2‖) ∧
          Filter.Tendsto x Filter.atTop (𝓝 (y_inf, (0 : W)))) := by
  obtain ⟨r₁, hr₁, hg₁_bound⟩ := exists_linear_bound_of_hasFDerivAt_zero hg₁0 hg₁deriv
  let r_min : ℝ := min r₁ r_out
  have hr_min : 0 < r_min := lt_min hr₁ hr_out
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, K₂, hK₂, α, hα, hdecay_Icc⟩ :=
    exists_ball_localExpDecay_Icc hr_min hg₂0 hg₂deriv hB
  let L : ℝ := ‖A₁‖ + 1
  have hL_pos : 0 < L := by positivity
  let K : ℝ := max K₂ ((L * K₂) / α)
  have hK_ge_one : 1 ≤ K := hK₂.trans (le_max_left _ _)
  have hK₂_le : K₂ ≤ K := le_max_left _ _
  have hLK₂_le : (L * K₂) / α ≤ K := le_max_right _ _
  have hIcc_part :
      ∀ T ≥ (0 : ℝ), ∀ x : ℝ → C × W, ContinuousOn x (Set.Icc 0 T) →
        (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (g₁ (x t).2, g₂ (x t).2) (Set.Ici t) t) →
        ‖(x 0).2‖ < δ →
        ∀ t ∈ Set.Icc 0 T,
          ‖(x t).2‖ < r_out ∧
          ‖(x t).2‖ ≤ K * Real.exp (-α * t) * ‖(x 0).2‖ ∧
          ‖(x t).1 - (x 0).1‖ ≤ K * ‖(x 0).2‖ := by
    intro T hT x hx_cont hx_deriv hx0 t ht
    let y : ℝ → C := fun s ↦ (x s).1
    let z : ℝ → W := fun s ↦ (x s).2
    have hy_cont : ContinuousOn y (Set.Icc 0 t) :=
      (continuous_fst.comp_continuousOn hx_cont).mono (Set.Icc_subset_Icc_right ht.2)
    have hz_cont : ContinuousOn z (Set.Icc 0 T) := continuous_snd.comp_continuousOn hx_cont
    have hy_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt y (g₁ (z s)) (Set.Ici s) s :=
      fun s hs ↦ (hx_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩).fst
    have hz_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt z (g₂ (z s)) (Set.Ici s) s :=
      fun s hs ↦ (hx_deriv s hs).snd
    have hz_all := hdecay_Icc T hT z hz_cont hz_deriv hx0
    obtain ⟨hzt_lt, hzt_exp⟩ := hz_all t ht
    have hM_nonneg : 0 ≤ L * K₂ * ‖z 0‖ := by
      have : 0 ≤ K₂ := by linarith
      positivity
    have hy_bound : ∀ s ∈ Set.Ico 0 t, ‖g₁ (z s)‖ ≤ (L * K₂ * ‖z 0‖) * Real.exp (-α * s) := by
      intro s hs
      obtain ⟨hzs_lt, hzs_exp⟩ := hz_all s ⟨hs.1, hs.2.le.trans ht.2⟩
      calc ‖g₁ (z s)‖ ≤ L * ‖z s‖ := hg₁_bound (z s) (hzs_lt.trans_le (min_le_left _ _))
        _ ≤ L * (K₂ * Real.exp (-α * s) * ‖z 0‖) := mul_le_mul_of_nonneg_left hzs_exp hL_pos.le
        _ = (L * K₂ * ‖z 0‖) * Real.exp (-α * s) := by ring
    have hy_inc := norm_sub_le_of_norm_hasDerivWithinAt_le_exp_Icc
      hM_nonneg hα ht.1 hy_cont hy_deriv hy_bound
    simp only [mul_zero, Real.exp_zero] at hy_inc
    have h1 : 1 - Real.exp (-α * t) ≤ 1 := by linarith [Real.exp_pos (-α * t)]
    refine ⟨hzt_lt.trans_le (min_le_right _ _), hzt_exp.trans (by gcongr), ?_⟩
    calc ‖y t - y 0‖ ≤ ((L * K₂ * ‖z 0‖) / α) * (1 - Real.exp (-α * t)) := hy_inc
      _ ≤ ((L * K₂ * ‖z 0‖) / α) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((L * K₂) / α) * ‖z 0‖ := by ring
      _ ≤ K * ‖z 0‖ := by gcongr
  refine ⟨δ, ⟨hδ_pos, hδ_lt.trans_le (min_le_right _ _)⟩, K, hK_ge_one, α, hα, hIcc_part,
    fun x hx_cont hx_deriv hx0 ↦ ?_⟩
  let y : ℝ → C := fun t ↦ (x t).1
  let z : ℝ → W := fun t ↦ (x t).2
  have hy_cont : ContinuousOn y (Set.Ici 0) := continuous_fst.comp_continuousOn hx_cont
  have hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (g₁ (z t)) (Set.Ici 0) t :=
    fun t ht ↦ (hx_deriv t ht).fst
  have hz_all : ∀ t ≥ (0 : ℝ), ‖z t‖ < r₁ ∧ ‖z t‖ ≤ K₂ * Real.exp (-α * t) * ‖z 0‖ := by
    intro t ht
    have hz_cont_t : ContinuousOn z (Set.Icc 0 t) :=
      (continuous_snd.comp_continuousOn hx_cont).mono fun _ hs ↦ hs.1
    have hz_deriv_t : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt z (g₂ (z s)) (Set.Ici s) s :=
      fun s hs ↦ HasDerivWithinAt.mono (hx_deriv s hs.1).snd (Set.Ici_subset_Ici.mpr hs.1)
    obtain ⟨h1, h2⟩ := hdecay_Icc t ht z hz_cont_t hz_deriv_t hx0 t ⟨ht, le_rfl⟩
    exact ⟨h1.trans_le (min_le_left _ _), h2⟩
  have hy_bound : ∀ t ≥ (0 : ℝ), ‖g₁ (z t)‖ ≤ (L * K₂ * ‖z 0‖) * Real.exp (-α * t) := by
    intro t ht
    obtain ⟨hz_ball, hz_exp⟩ := hz_all t ht
    calc ‖g₁ (z t)‖ ≤ L * ‖z t‖ := hg₁_bound (z t) hz_ball
      _ ≤ L * (K₂ * Real.exp (-α * t) * ‖z 0‖) := mul_le_mul_of_nonneg_left hz_exp hL_pos.le
      _ = (L * K₂ * ‖z 0‖) * Real.exp (-α * t) := by ring
  have hM_nonneg : 0 ≤ L * K₂ * ‖z 0‖ := by
    have : 0 ≤ K₂ := by linarith
    positivity
  obtain ⟨y_inf, hy_lim, hy_tail, hy_drift⟩ :=
    exists_tendsto_of_norm_hasDerivWithinAt_le_exp hM_nonneg hα hy_cont hy_deriv hy_bound
  have hz_K : ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ K * Real.exp (-α * t) * ‖z 0‖ :=
    fun t ht ↦ (hz_all t ht).2.trans (by gcongr)
  have hy_tail_K : ∀ t ≥ (0 : ℝ), ‖y t - y_inf‖ ≤ K * Real.exp (-α * t) * ‖z 0‖ := by
    intro t ht
    calc ‖y t - y_inf‖ ≤ ((L * K₂ * ‖z 0‖) / α) * Real.exp (-α * t) := hy_tail t ht
      _ = ((L * K₂) / α) * Real.exp (-α * t) * ‖z 0‖ := by ring
      _ ≤ K * Real.exp (-α * t) * ‖z 0‖ := by gcongr
  have hy_drift_K : ∀ t ≥ (0 : ℝ), ‖y t - y 0‖ ≤ K * ‖z 0‖ := by
    intro t ht
    have h1 : 1 - Real.exp (-α * t) ≤ 1 := by linarith [Real.exp_pos (-α * t)]
    calc ‖y t - y 0‖ ≤ ((L * K₂ * ‖z 0‖) / α) * (1 - Real.exp (-α * t)) := hy_drift t ht
      _ ≤ ((L * K₂ * ‖z 0‖) / α) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((L * K₂) / α) * ‖z 0‖ := by ring
      _ ≤ K * ‖z 0‖ := by gcongr
  have hx_K : ∀ t ≥ (0 : ℝ), ‖x t - (y_inf, (0 : W))‖ ≤ K * Real.exp (-α * t) * ‖z 0‖ := by
    intro t ht
    rw [Prod.norm_def]
    exact max_le (hy_tail_K t ht) (by simpa [z] using hz_K t ht)
  have hz_lim : Filter.Tendsto z Filter.atTop (𝓝 (0 : W)) := by
    have hupper : Filter.Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖z 0‖)
        Filter.atTop (𝓝 0) := by
      have hlin : Filter.Tendsto (fun t : ℝ ↦ -α * t) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun t : ℝ ↦ -(α * t)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id)
        exact h1.congr fun t ↦ by ring
      have hexp := (Real.tendsto_exp_atBot.comp hlin).const_mul K
      simpa only [Function.comp_def, mul_zero, zero_mul] using hexp.mul_const ‖z 0‖
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg (z t))
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hz_K t ht⟩) hupper
  have hx_lim : Filter.Tendsto x Filter.atTop (𝓝 (y_inf, (0 : W))) := by
    have : x = fun t ↦ (y t, z t) := rfl
    rw [this, nhds_prod_eq]
    exact hy_lim.prodMk hz_lim
  exact ⟨y_inf, hz_K, hy_tail_K, hy_drift_K, hx_K, hx_lim⟩

/-- **Product-space decoupled center-stable theorem**: consider an autonomous system
`(y', z') = (g₁ z, g₂ z)` on `C × W`, where `C` and `W` are finite-dimensional real normed spaces,
`g₁ 0 = 0`, `g₂ 0 = 0`, `g₁` and `g₂` have Fréchet derivatives `A₁` and `B` at `0`, and `B` is
Hurwitz stable. Then there exist `δ > 0`, `K ≥ 1`, and `α > 0` such that every forward solution
`x : ℝ → C × W` on `[0, ∞)` with `‖(x 0).2‖ < δ` converges exponentially to a trajectory-dependent
equilibrium `(y_inf, 0)` on `C × {0}`, with uniform exponential bounds on `(x t).2`,
`(x t).1 - y_inf`, `(x t).1 - (x 0).1`, and `x t - (y_inf, 0)`. -/
theorem exists_manifold_localExpConv_prod
    {g₁ : W → C} {g₂ : W → W} {A₁ : W →L[ℝ] C} {B : W →L[ℝ] W}
    (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    (hg₁deriv : HasFDerivAt g₁ A₁ 0) (hg₂deriv : HasFDerivAt g₂ B 0)
    (hB : B.IsHurwitzStable) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → C × W, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (g₁ (x t).2, g₂ (x t).2) (Set.Ici 0) t) →
        ‖(x 0).2‖ < δ →
        ∃ y_inf : C,
          (∀ t ≥ (0 : ℝ), ‖(x t).2‖ ≤ K * Real.exp (-α * t) * ‖(x 0).2‖) ∧
          (∀ t ≥ (0 : ℝ), ‖(x t).1 - y_inf‖ ≤ K * Real.exp (-α * t) * ‖(x 0).2‖) ∧
          (∀ t ≥ (0 : ℝ), ‖(x t).1 - (x 0).1‖ ≤ K * ‖(x 0).2‖) ∧
          (∀ t ≥ (0 : ℝ), ‖x t - (y_inf, (0 : W))‖ ≤ K * Real.exp (-α * t) * ‖(x 0).2‖) ∧
          Filter.Tendsto x Filter.atTop (𝓝 (y_inf, (0 : W))) := by
  obtain ⟨δ, hδ, K, hK, α, hα, _, hglob⟩ :=
    exists_manifold_localExpConv_prod_with_radius one_pos hg₁0 hg₂0 hg₁deriv hg₂deriv hB
  exact ⟨δ, hδ.1, K, hK, α, hα, hglob⟩

end ProductCenterStable

/-! ### 3. General Invariant-Set Stability Predicates -/

section SetStabilityPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lyapunov stability of a nonempty set `S`** for an autonomous ODE `x' = f x`: `S` is nonempty,
and for every `ε > 0` there exists `η > 0` such that every local forward ODE solution `x : ℝ → E`
on `[0, T]` (`T ≥ 0`) starting with `Metric.infDist (x 0) S < η` satisfies
`Metric.infDist (x t) S < ε` for all `t ∈ [0, T]`. -/
def IsLyapunovStableSet (f : E → E) (S : Set E) : Prop :=
  S.Nonempty ∧
    ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E,
      IsLocalForwardODESol f Set.univ (x 0) T x →
      Metric.infDist (x 0) S < η → ∀ t ∈ Set.Icc 0 T, Metric.infDist (x t) S < ε

/-- Definitional unfolding of `ODE.IsLyapunovStableSet`. -/
theorem isLyapunovStableSet_def (f : E → E) (S : Set E) :
    IsLyapunovStableSet f S =
      (S.Nonempty ∧
        ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E,
          IsLocalForwardODESol f Set.univ (x 0) T x →
          Metric.infDist (x 0) S < η → ∀ t ∈ Set.Icc 0 T, Metric.infDist (x t) S < ε) := rfl

/-- Characterization of `ODE.IsLyapunovStableSet`. -/
@[grind =] theorem isLyapunovStableSet_iff {f : E → E} {S : Set E} :
    IsLyapunovStableSet f S ↔
      S.Nonempty ∧
        ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E,
          IsLocalForwardODESol f Set.univ (x 0) T x →
          Metric.infDist (x 0) S < η → ∀ t ∈ Set.Icc 0 T, Metric.infDist (x t) S < ε := Iff.rfl

/-- A Lyapunov-stable set is nonempty. -/
theorem IsLyapunovStableSet.nonempty {f : E → E} {S : Set E} (h : IsLyapunovStableSet f S) :
    S.Nonempty := h.1

/-- The empty set is never Lyapunov stable. -/
@[simp] theorem not_isLyapunovStableSet_empty (f : E → E) : ¬ IsLyapunovStableSet f ∅ :=
  fun h ↦ Set.not_nonempty_empty h.1

/-- **Local asymptotic stability of a nonempty set `S`** for an autonomous ODE `x' = f x`: `S` is
Lyapunov stable (`ODE.IsLyapunovStableSet f S`), and there exists an open neighborhood `Ξ` of `S`
(`IsOpen Ξ ∧ S ⊆ Ξ`) such that every initial state `x₀ ∈ Ξ` admits a global forward ODE solution on
`[0, ∞)` and every global forward ODE solution starting in `Ξ` satisfies
`Metric.infDist (x t) S → 0` as `t → ∞`. -/
def IsLocallyAsymptoticallyStableSet (f : E → E) (S : Set E) : Prop :=
  IsLyapunovStableSet f S ∧
    ∃ Ξ : Set E, IsOpen Ξ ∧ S ⊆ Ξ ∧
      (∀ x₀ ∈ Ξ, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ x) ∧
      ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
        x 0 ∈ Ξ → Filter.Tendsto (fun t ↦ Metric.infDist (x t) S) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `ODE.IsLocallyAsymptoticallyStableSet`. -/
theorem isLocallyAsymptoticallyStableSet_def (f : E → E) (S : Set E) :
    IsLocallyAsymptoticallyStableSet f S =
      (IsLyapunovStableSet f S ∧
        ∃ Ξ : Set E, IsOpen Ξ ∧ S ⊆ Ξ ∧
          (∀ x₀ ∈ Ξ, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ x) ∧
          ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
            x 0 ∈ Ξ → Filter.Tendsto (fun t ↦ Metric.infDist (x t) S) Filter.atTop (𝓝 0)) := rfl

/-- Characterization of `ODE.IsLocallyAsymptoticallyStableSet`. -/
@[grind =] theorem isLocallyAsymptoticallyStableSet_iff {f : E → E} {S : Set E} :
    IsLocallyAsymptoticallyStableSet f S ↔
      IsLyapunovStableSet f S ∧
        ∃ Ξ : Set E, IsOpen Ξ ∧ S ⊆ Ξ ∧
          (∀ x₀ ∈ Ξ, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ x) ∧
          ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
            x 0 ∈ Ξ → Filter.Tendsto (fun t ↦ Metric.infDist (x t) S) Filter.atTop (𝓝 0) := Iff.rfl

/-- The empty set is never locally asymptotically stable. -/
@[simp] theorem not_isLocallyAsymptoticallyStableSet_empty (f : E → E) :
    ¬ IsLocallyAsymptoticallyStableSet f ∅ :=
  fun h ↦ not_isLyapunovStableSet_empty f h.1

/-- **Local pointwise attraction to a nonempty set `S`**: `S` is nonempty, and there exists an open
neighborhood `Ξ` of `S` such that every initial state `x₀ ∈ Ξ` admits a global forward ODE solution
on `[0, ∞)` and every global forward ODE solution starting in `Ξ` converges to some point
`x_dag ∈ S` as `t → ∞`. -/
def HasLocalPointwiseAttractionToSet (f : E → E) (S : Set E) : Prop :=
  S.Nonempty ∧
    ∃ Ξ : Set E, IsOpen Ξ ∧ S ⊆ Ξ ∧
      (∀ x₀ ∈ Ξ, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ x) ∧
      ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
        x 0 ∈ Ξ → ∃ x_dag ∈ S, Filter.Tendsto x Filter.atTop (𝓝 x_dag)

/-- Definitional unfolding of `ODE.HasLocalPointwiseAttractionToSet`. -/
theorem hasLocalPointwiseAttractionToSet_def (f : E → E) (S : Set E) :
    HasLocalPointwiseAttractionToSet f S =
      (S.Nonempty ∧
        ∃ Ξ : Set E, IsOpen Ξ ∧ S ⊆ Ξ ∧
          (∀ x₀ ∈ Ξ, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ x) ∧
          ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
            x 0 ∈ Ξ → ∃ x_dag ∈ S, Filter.Tendsto x Filter.atTop (𝓝 x_dag)) := rfl

/-- Characterization of `ODE.HasLocalPointwiseAttractionToSet`. -/
@[grind =] theorem hasLocalPointwiseAttractionToSet_iff {f : E → E} {S : Set E} :
    HasLocalPointwiseAttractionToSet f S ↔
      S.Nonempty ∧
        ∃ Ξ : Set E, IsOpen Ξ ∧ S ⊆ Ξ ∧
          (∀ x₀ ∈ Ξ, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ x) ∧
          ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
            x 0 ∈ Ξ → ∃ x_dag ∈ S, Filter.Tendsto x Filter.atTop (𝓝 x_dag) := Iff.rfl

/-- A set with local pointwise attraction is nonempty. -/
theorem HasLocalPointwiseAttractionToSet.nonempty {f : E → E} {S : Set E}
    (h : HasLocalPointwiseAttractionToSet f S) : S.Nonempty := h.1

/-- The empty set never has local pointwise attraction. -/
@[simp] theorem not_hasLocalPointwiseAttractionToSet_empty (f : E → E) :
    ¬ HasLocalPointwiseAttractionToSet f ∅ :=
  fun h ↦ Set.not_nonempty_empty h.1

/-- Local pointwise attraction to `S` implies global forward solution existence and distance
attraction `Metric.infDist (x t) S → 0` on the same open neighborhood `Ξ` of `S`. -/
theorem HasLocalPointwiseAttractionToSet.exists_open_tendsto_infDist {f : E → E} {S : Set E}
    (h : HasLocalPointwiseAttractionToSet f S) :
    ∃ Ξ : Set E, IsOpen Ξ ∧ S ⊆ Ξ ∧
      (∀ x₀ ∈ Ξ, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ x) ∧
      ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
        x 0 ∈ Ξ → Filter.Tendsto (fun t ↦ Metric.infDist (x t) S) Filter.atTop (𝓝 0) := by
  obtain ⟨_, Ξ, hΞ_open, hSΞ, hexist, hattr⟩ := h
  refine ⟨Ξ, hΞ_open, hSΞ, hexist, fun x hx hx0 ↦ ?_⟩
  obtain ⟨x_dag, hx_dag, hlim⟩ := hattr x hx hx0
  have hdist_lim : Filter.Tendsto (fun t ↦ dist (x t) x_dag) Filter.atTop (𝓝 0) := by
    simpa only [dist_self] using hlim.dist (tendsto_const_nhds (x := x_dag))
  exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun _ ↦ Metric.infDist_le_dist_of_mem hx_dag) hdist_lim

/-- Lyapunov set stability together with local pointwise attraction implies local asymptotic
stability of the set `S`. -/
theorem isLocallyAsymptoticallyStableSet_of_isLyapunovStableSet_of_pointwiseAttraction
    {f : E → E} {S : Set E}
    (hlyap : IsLyapunovStableSet f S) (hattr : HasLocalPointwiseAttractionToSet f S) :
    IsLocallyAsymptoticallyStableSet f S :=
  ⟨hlyap, hattr.exists_open_tendsto_infDist⟩

end SetStabilityPredicates

/-! ### 4. Coordinate-Free Translation-Invariant 1D Equilibrium Manifold Stability -/

section ShiftInvariantManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Splitting continuous linear equivalence** `E ≃L[ℝ] ℝ × LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)`
associated with a continuous linear functional `ℓ : E →L[ℝ] ℝ` and a vector `v₀ : E` satisfying
`ℓ v₀ = 1`: `u ↦ (ℓ u, u - ℓ u • v₀)` with inverse `(c, w) ↦ c • v₀ + w`. -/
def shiftSplittingEquiv (ℓ : E →L[ℝ] ℝ) {v₀ : E} (hℓv : ℓ v₀ = 1) :
    E ≃L[ℝ] ℝ × LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) where
  toFun u := (ℓ u, ⟨u - ℓ u • v₀, by
    change ℓ (u - ℓ u • v₀) = 0
    simp [map_sub, map_smul, hℓv]⟩)
  map_add' u₁ u₂ := by
    ext
    · simp
    · change (u₁ + u₂) - ℓ (u₁ + u₂) • v₀ = (u₁ - ℓ u₁ • v₀) + (u₂ - ℓ u₂ • v₀)
      rw [map_add, add_smul]
      abel
  map_smul' r u := by
    ext
    · simp
    · change r • u - ℓ (r • u) • v₀ = r • (u - ℓ u • v₀)
      rw [map_smul, smul_eq_mul, mul_smul, smul_sub]
  invFun p := p.1 • v₀ + p.2.val
  left_inv u := by simp
  right_inv p := by
    ext
    · have hp : ℓ p.2.val = 0 := p.2.property
      simp [map_add, map_smul, hℓv, hp]
    · have hp : ℓ p.2.val = 0 := p.2.property
      change p.1 • v₀ + p.2.val - ℓ (p.1 • v₀ + p.2.val) • v₀ = p.2.val
      simp [map_add, map_smul, hℓv, hp]
  continuous_toFun := by
    refine ℓ.continuous.prodMk ?_
    exact (continuous_id.sub (ℓ.continuous.smul continuous_const)).subtype_mk _
  continuous_invFun :=
    (continuous_fst.smul continuous_const).add (continuous_subtypeVal.comp continuous_snd)

/-- Forward evaluation of `ODE.shiftSplittingEquiv`. -/
@[simp, grind =] theorem shiftSplittingEquiv_apply (ℓ : E →L[ℝ] ℝ) {v₀ : E} (hℓv : ℓ v₀ = 1)
    (u : E) :
    shiftSplittingEquiv ℓ hℓv u =
      (ℓ u, ⟨u - ℓ u • v₀, by
        change ℓ (u - ℓ u • v₀) = 0
        simp [map_sub, map_smul, hℓv]⟩) := rfl

/-- Inverse evaluation of `ODE.shiftSplittingEquiv`. -/
@[simp, grind =] theorem shiftSplittingEquiv_symm_apply (ℓ : E →L[ℝ] ℝ) {v₀ : E} (hℓv : ℓ v₀ = 1)
    (p : ℝ × LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    (shiftSplittingEquiv ℓ hℓv).symm p = p.1 • v₀ + p.2.val := rfl

/-- Upper metric bound for the affine line `M = {x | ∃ c : ℝ, x = x₀ + c • v₀}`: the distance from
`x` to `M` is bounded above by the norm of its transverse projection
`(x - x₀) - ℓ (x - x₀) • v₀`. -/
theorem infDist_affineLine_le_norm_transverse (ℓ : E →L[ℝ] ℝ) (x₀ v₀ x : E) :
    Metric.infDist x {y : E | ∃ c : ℝ, y = x₀ + c • v₀} ≤
      ‖(x - x₀) - ℓ (x - x₀) • v₀‖ := by
  have hmem : x₀ + ℓ (x - x₀) • v₀ ∈ {y : E | ∃ c : ℝ, y = x₀ + c • v₀} :=
    ⟨ℓ (x - x₀), rfl⟩
  have hle := Metric.infDist_le_dist_of_mem (x := x) hmem
  rw [dist_eq_norm, sub_add_eq_sub_sub] at hle
  exact hle

/-- Lower metric bound for the affine line `M = {x | ∃ c : ℝ, x = x₀ + c • v₀}`: when `ℓ v₀ = 1`,
the norm of the transverse projection `(x - x₀) - ℓ (x - x₀) • v₀` is bounded above by
`(1 + ‖ℓ‖ * ‖v₀‖) * Metric.infDist x M`. -/
theorem norm_transverse_le_mul_infDist_affineLine (ℓ : E →L[ℝ] ℝ) {v₀ : E} (hℓv : ℓ v₀ = 1)
    (x₀ x : E) :
    ‖(x - x₀) - ℓ (x - x₀) • v₀‖ ≤
      (1 + ‖ℓ‖ * ‖v₀‖) * Metric.infDist x {y : E | ∃ c : ℝ, y = x₀ + c • v₀} := by
  let M : Set E := {y : E | ∃ c : ℝ, y = x₀ + c • v₀}
  have hM_ne : M.Nonempty := ⟨x₀, 0, by simp⟩
  have hC_pos : 0 < 1 + ‖ℓ‖ * ‖v₀‖ := by positivity
  rw [← div_le_iff₀' hC_pos, Metric.le_infDist hM_ne]
  rintro y ⟨c, rfl⟩
  rw [div_le_iff₀' hC_pos, dist_eq_norm]
  have htrans : (x - x₀) - ℓ (x - x₀) • v₀ =
      (x - (x₀ + c • v₀)) - ℓ (x - (x₀ + c • v₀)) • v₀ := by
    have h1 : x - x₀ = (x - (x₀ + c • v₀)) + c • v₀ := by abel
    rw [h1, map_add, map_smul, smul_eq_mul, hℓv, mul_one, add_smul]
    abel
  rw [htrans]
  calc ‖(x - (x₀ + c • v₀)) - ℓ (x - (x₀ + c • v₀)) • v₀‖
      ≤ ‖x - (x₀ + c • v₀)‖ + ‖ℓ (x - (x₀ + c • v₀)) • v₀‖ := norm_sub_le _ _
    _ = ‖x - (x₀ + c • v₀)‖ + ‖ℓ (x - (x₀ + c • v₀))‖ * ‖v₀‖ := by rw [norm_smul]
    _ ≤ ‖x - (x₀ + c • v₀)‖ + (‖ℓ‖ * ‖x - (x₀ + c • v₀)‖) * ‖v₀‖ := by
        gcongr; exact ℓ.le_opNorm _
    _ = (1 + ‖ℓ‖ * ‖v₀‖) * ‖x - (x₀ + c • v₀)‖ := by ring

section FiniteDimShiftInvariant

variable [FiniteDimensional ℝ E]

private lemma exists_nhd_finiteHorizon_and_global_bounds
    {f : E → E} {x₀ v₀ : E} {ℓ : E →L[ℝ] ℝ} {A : E →L[ℝ] E} {r_out : ℝ}
    (hr_out : 0 < r_out)
    (hf0 : f x₀ = 0)
    (hshift : ∀ (x : E) (c : ℝ), f (x + c • v₀) = f x)
    (hℓv : ℓ v₀ = 1)
    (hfderiv : HasFDerivAt f A x₀)
    (hinv : ∀ w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), A w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (hB : (A.restrict hinv).IsHurwitzStable) :
    let M : Set E := {x : E | ∃ c : ℝ, x = x₀ + c • v₀}
    let e := shiftSplittingEquiv ℓ hℓv
    ∃ δW ∈ Set.Ioo (0 : ℝ) r_out,
      let Ξ : Set E := {x : E | ‖(e (x - x₀)).2‖ < δW}
      IsOpen Ξ ∧ M ⊆ Ξ ∧
      ∃ δ > (0 : ℝ), {x : E | Metric.infDist x M < δ} ⊆ Ξ ∧
      ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        (∀ T ≥ (0 : ℝ), ∀ x : ℝ → E, IsLocalForwardODESol f Set.univ (x 0) T x →
          x 0 ∈ Ξ →
          ∀ t ∈ Set.Icc 0 T,
            ‖(e (x t - x₀)).2‖ < r_out ∧
            Metric.infDist (x t) M ≤ K * Real.exp (-α * t) * Metric.infDist (x 0) M ∧
            ‖x t - x 0‖ ≤ K * Metric.infDist (x 0) M) ∧
        (∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
          x 0 ∈ Ξ →
          ∃ x_dag ∈ M,
            (∀ t ≥ (0 : ℝ), ‖x t - x_dag‖ ≤ K * Real.exp (-α * t) * Metric.infDist (x 0) M) ∧
            (∀ t ≥ (0 : ℝ), Metric.infDist (x t) M ≤
              K * Real.exp (-α * t) * Metric.infDist (x 0) M) ∧
            (∀ t ≥ (0 : ℝ), ‖x t - x 0‖ ≤ K * Metric.infDist (x 0) M) ∧
            Filter.Tendsto x Filter.atTop (𝓝 x_dag) ∧
            Filter.Tendsto (fun t ↦ ‖x t - x_dag‖) Filter.atTop (𝓝 0)) := by
  intro M e
  let W := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
  let g₁ : W → ℝ := fun w ↦ ℓ (f (x₀ + w.val))
  let g₂ : W → W := fun w ↦ (e (f (x₀ + w.val))).2
  let A₁ : W →L[ℝ] ℝ := ℓ.comp (A.domRestrict W)
  let B : W →L[ℝ] W := A.restrict hinv
  have hg₁0 : g₁ 0 = 0 := by simp [g₁, hf0]
  have hg₂0 : g₂ 0 = 0 := by simp [g₂, hf0]
  have hfw_deriv : HasFDerivAt (fun w : W ↦ f (x₀ + w.val)) (A.domRestrict W) 0 := by
    have hadd : HasFDerivAt (fun w : W ↦ x₀ + w.val) W.subtypeL 0 := by
      simpa using (hasFDerivAt_const x₀ (0 : W)).fun_add W.subtypeL.hasFDerivAt
    have hf' : HasFDerivAt f A (x₀ + (0 : W).val) := by simpa using hfderiv
    exact hf'.comp (0 : W) hadd
  have hg₁deriv : HasFDerivAt g₁ A₁ 0 := ℓ.hasFDerivAt.comp 0 hfw_deriv
  have hproj_eq :
      (ContinuousLinearMap.snd ℝ ℝ W).comp ((e : E →L[ℝ] ℝ × W).comp (A.domRestrict W)) = B := by
    ext w
    change (A w.val - ℓ (A w.val) • v₀) = A w.val
    have hAw : ℓ (A w.val) = 0 := hinv w.val w.property
    simp [hAw]
  have hg₂deriv : HasFDerivAt g₂ B 0 := by
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ W).hasFDerivAt.comp 0
      ((e : E →L[ℝ] ℝ × W).hasFDerivAt.comp 0 hfw_deriv)
    simpa only [g₂, hproj_eq, Function.comp_def, ContinuousLinearMap.coe_snd',
      ContinuousLinearEquiv.coe_coe] using hcomp
  obtain ⟨δW, hδW_mem, KW, hKW, α, hα, hprod_Icc, hprod_glob⟩ :=
    exists_manifold_localExpConv_prod_with_radius hr_out hg₁0 hg₂0 hg₁deriv hg₂deriv hB
  let C_trans : ℝ := 1 + ‖ℓ‖ * ‖v₀‖
  have hC_trans_pos : 0 < C_trans := by positivity
  let Ξ : Set E := {x : E | ‖(e (x - x₀)).2‖ < δW}
  have hΞ_open : IsOpen Ξ := by
    have hcont : Continuous (fun x : E ↦ ‖(e (x - x₀)).2‖) :=
      continuous_norm.comp
        (continuous_snd.comp (e.continuous.comp (continuous_id.sub continuous_const)))
    exact isOpen_lt hcont continuous_const
  have hMΞ : M ⊆ Ξ := by
    rintro x ⟨c, rfl⟩
    change ‖(e (x₀ + c • v₀ - x₀)).2‖ < δW
    have hzero : (e (x₀ + c • v₀ - x₀)).2 = 0 := by
      ext
      change (x₀ + c • v₀ - x₀) - ℓ (x₀ + c • v₀ - x₀) • v₀ = 0
      simp [add_sub_cancel_left, map_smul, hℓv]
    rw [hzero, norm_zero]
    exact hδW_mem.1
  let δ : ℝ := δW / C_trans
  have hδ_pos : 0 < δ := div_pos hδW_mem.1 hC_trans_pos
  have hδ_sub : {x : E | Metric.infDist x M < δ} ⊆ Ξ := by
    intro x hx
    change ‖(e (x - x₀)).2‖ < δW
    have hle : ‖(e (x - x₀)).2‖ ≤ C_trans * Metric.infDist x M :=
      norm_transverse_le_mul_infDist_affineLine ℓ hℓv x₀ x
    exact hle.trans_lt ((mul_lt_mul_of_pos_left hx hC_trans_pos).trans_eq
      (mul_div_cancel₀ δW hC_trans_pos.ne'))
  let C_symm : ℝ := ‖(e.symm : ℝ × W →L[ℝ] E)‖
  let K : ℝ := max 1 (max (max (KW * C_trans) (C_symm * KW * C_trans))
    (2 * C_symm * KW * C_trans))
  have hK_ge_one : 1 ≤ K := le_max_left _ _
  have hK_b0 : KW * C_trans ≤ K :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_b1 : C_symm * KW * C_trans ≤ K :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_b2 : 2 * C_symm * KW * C_trans ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hpair_eq : ∀ y : E, e (f y) = (g₁ (e (y - x₀)).2, g₂ (e (y - x₀)).2) := fun y ↦ by
    have hdecomp : y = (x₀ + (e (y - x₀)).2.val) + (e (y - x₀)).1 • v₀ := by
      have hback : (e (y - x₀)).1 • v₀ + (e (y - x₀)).2.val = y - x₀ :=
        e.symm_apply_apply (y - x₀)
      calc y = x₀ + (y - x₀) := by abel
        _ = x₀ + ((e (y - x₀)).1 • v₀ + (e (y - x₀)).2.val) := congrArg (x₀ + ·) hback.symm
        _ = (x₀ + (e (y - x₀)).2.val) + (e (y - x₀)).1 • v₀ := by abel
    have hfy : f y = f (x₀ + (e (y - x₀)).2.val) := by
      conv_lhs => rw [hdecomp]
      exact hshift _ _
    rw [hfy]
    exact Prod.ext rfl rfl
  have hIcc_main :
      ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E, IsLocalForwardODESol f Set.univ (x 0) T x →
        x 0 ∈ Ξ →
        ∀ t ∈ Set.Icc 0 T,
          ‖(e (x t - x₀)).2‖ < r_out ∧
          Metric.infDist (x t) M ≤ K * Real.exp (-α * t) * Metric.infDist (x 0) M ∧
          ‖x t - x 0‖ ≤ K * Metric.infDist (x 0) M := by
    intro T hT x hx_loc hx0 t ht
    let u : ℝ → ℝ × W := fun s ↦ e (x s - x₀)
    have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
      e.continuous.comp_continuousOn (hx_loc.continuousOn.sub continuousOn_const)
    have hu_deriv : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt u (g₁ (u s).2, g₂ (u s).2) (Set.Ici s) s := by
      intro s hs
      have hsub_d : HasDerivWithinAt (fun τ ↦ x τ - x₀) (f (x s)) (Set.Ici s) s := by
        simpa only [sub_zero] using
          (hx_loc.hasDerivWithinAt_Ici hs).fun_sub (hasDerivWithinAt_const s (Set.Ici s) x₀)
      have he_d : HasDerivWithinAt u (e (f (x s))) (Set.Ici s) s := by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, u] using
          (e : E →L[ℝ] ℝ × W).hasFDerivAt.comp_hasDerivWithinAt s hsub_d
      rwa [hpair_eq (x s)] at he_d
    obtain ⟨hu2_lt, hu2_exp, hu1_drift⟩ := hprod_Icc T hT u hu_cont hu_deriv hx0 t ht
    have hu0_le : ‖(u 0).2‖ ≤ C_trans * Metric.infDist (x 0) M :=
      norm_transverse_le_mul_infDist_affineLine ℓ hℓv x₀ (x 0)
    have hinf_t : Metric.infDist (x t) M ≤ K * Real.exp (-α * t) * Metric.infDist (x 0) M := by
      have hle_tr : Metric.infDist (x t) M ≤ ‖(u t).2‖ :=
        infDist_affineLine_le_norm_transverse ℓ x₀ v₀ (x t)
      calc Metric.infDist (x t) M ≤ ‖(u t).2‖ := hle_tr
        _ ≤ KW * Real.exp (-α * t) * ‖(u 0).2‖ := hu2_exp
        _ ≤ KW * Real.exp (-α * t) * (C_trans * Metric.infDist (x 0) M) := by
            have : 0 ≤ KW := by linarith
            gcongr
        _ = (KW * C_trans) * Real.exp (-α * t) * Metric.infDist (x 0) M := by ring
        _ ≤ K * Real.exp (-α * t) * Metric.infDist (x 0) M := by
            have := Metric.infDist_nonneg (x := x 0) (s := M)
            gcongr
    have hdrift_t : ‖x t - x 0‖ ≤ K * Metric.infDist (x 0) M := by
      have hsub : x t - x 0 = e.symm (u t - u 0) := by
        rw [map_sub, e.symm_apply_apply, e.symm_apply_apply]; abel
      have hu_diff : ‖u t - u 0‖ ≤ 2 * KW * ‖(u 0).2‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · change ‖(u t).1 - (u 0).1‖ ≤ 2 * KW * ‖(u 0).2‖
          have hKW_nonneg : 0 ≤ KW := by linarith
          nlinarith [norm_nonneg (u 0).2]
        · change ‖(u t).2 - (u 0).2‖ ≤ 2 * KW * ‖(u 0).2‖
          have h2 : ‖(u t).2 - (u 0).2‖ ≤ ‖(u t).2‖ + ‖(u 0).2‖ := norm_sub_le _ _
          have h3 : ‖(u t).2‖ ≤ KW * ‖(u 0).2‖ := by
            have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
            have hKW_nonneg : 0 ≤ KW := by linarith
            calc ‖(u t).2‖ ≤ KW * Real.exp (-α * t) * ‖(u 0).2‖ := hu2_exp
              _ ≤ KW * 1 * ‖(u 0).2‖ := by gcongr
              _ = KW * ‖(u 0).2‖ := by ring
          have h4 : ‖(u 0).2‖ ≤ KW * ‖(u 0).2‖ := by
            simpa using mul_le_mul_of_nonneg_right hKW (norm_nonneg (u 0).2)
          linarith
      calc ‖x t - x 0‖ ≤ C_symm * ‖u t - u 0‖ := by
            rw [hsub]; exact (e.symm : ℝ × W →L[ℝ] E).le_opNorm _
        _ ≤ C_symm * (2 * KW * ‖(u 0).2‖) := by gcongr
        _ ≤ C_symm * (2 * KW * (C_trans * Metric.infDist (x 0) M)) := by
            have : 0 ≤ KW := by linarith
            gcongr
        _ = (2 * C_symm * KW * C_trans) * Metric.infDist (x 0) M := by ring
        _ ≤ K * Metric.infDist (x 0) M := by
            have := Metric.infDist_nonneg (x := x 0) (s := M)
            gcongr
    exact ⟨hu2_lt, hinf_t, hdrift_t⟩
  refine ⟨δW, hδW_mem, hΞ_open, hMΞ, δ, hδ_pos, hδ_sub, K, hK_ge_one, α, hα, hIcc_main, ?_⟩
  intro x hx_glob hx0
  let u : ℝ → ℝ × W := fun t ↦ e (x t - x₀)
  have hu_cont : ContinuousOn u (Set.Ici 0) :=
    e.continuous.comp_continuousOn (hx_glob.continuousOn.sub continuousOn_const)
  have hu_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt u (g₁ (u t).2, g₂ (u t).2) (Set.Ici 0) t := by
    intro t ht
    have hsub_d : HasDerivWithinAt (fun s ↦ x s - x₀) (f (x t)) (Set.Ici 0) t := by
      simpa only [sub_zero] using
        (hx_glob.hasDerivWithinAt ht).fun_sub (hasDerivWithinAt_const t (Set.Ici 0) x₀)
    have he_d : HasDerivWithinAt u (e (f (x t))) (Set.Ici 0) t := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, u] using
        (e : E →L[ℝ] ℝ × W).hasFDerivAt.comp_hasDerivWithinAt t hsub_d
    rwa [hpair_eq (x t)] at he_d
  obtain ⟨c_inf, _, _, _, hu_exp, hu_lim⟩ := hprod_glob u hu_cont hu_deriv hx0
  let x_dag : E := x₀ + c_inf • v₀
  have hx_dag_mem : x_dag ∈ M := ⟨c_inf, rfl⟩
  have hu0_le : ‖(u 0).2‖ ≤ C_trans * Metric.infDist (x 0) M :=
    norm_transverse_le_mul_infDist_affineLine ℓ hℓv x₀ (x 0)
  have hxt_sub_dag : ∀ t : ℝ, x t - x_dag = e.symm (u t - (c_inf, (0 : W))) := by
    intro t
    have hback : e.symm (u t) = x t - x₀ := e.symm_apply_apply (x t - x₀)
    have hdag : e.symm (c_inf, (0 : W)) = c_inf • v₀ := by
      change c_inf • v₀ + (0 : W).val = c_inf • v₀
      simp
    rw [map_sub, hback, hdag]
    dsimp only [x_dag]
    abel
  have hinf0_nonneg : 0 ≤ Metric.infDist (x 0) M := Metric.infDist_nonneg
  have hnorm_dag : ∀ t ≥ (0 : ℝ),
      ‖x t - x_dag‖ ≤ K * Real.exp (-α * t) * Metric.infDist (x 0) M := by
    intro t ht
    have hback : ‖x t - x_dag‖ ≤ C_symm * ‖u t - (c_inf, (0 : W))‖ := by
      rw [hxt_sub_dag t]
      exact (e.symm : ℝ × W →L[ℝ] E).le_opNorm _
    calc ‖x t - x_dag‖ ≤ C_symm * ‖u t - (c_inf, (0 : W))‖ := hback
      _ ≤ C_symm * (KW * Real.exp (-α * t) * ‖(u 0).2‖) := by gcongr; exact hu_exp t ht
      _ ≤ C_symm * (KW * Real.exp (-α * t) * (C_trans * Metric.infDist (x 0) M)) := by
          have : 0 ≤ KW := by linarith
          gcongr
      _ = (C_symm * KW * C_trans) * Real.exp (-α * t) * Metric.infDist (x 0) M := by ring
      _ ≤ K * Real.exp (-α * t) * Metric.infDist (x 0) M := by gcongr
  have hinfDist_bound : ∀ t ≥ (0 : ℝ),
      Metric.infDist (x t) M ≤ K * Real.exp (-α * t) * Metric.infDist (x 0) M := by
    intro t ht
    have hle : Metric.infDist (x t) M ≤ ‖x t - x_dag‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x t) hx_dag_mem
    exact hle.trans (hnorm_dag t ht)
  have hdrift_bound : ∀ t ≥ (0 : ℝ), ‖x t - x 0‖ ≤ K * Metric.infDist (x 0) M := fun t ht ↦
    (hIcc_main t ht x (hx_glob.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩).2.2
  have hx_lim : Filter.Tendsto x Filter.atTop (𝓝 x_dag) := by
    have hmap := (e.symm.continuous.tendsto (c_inf, (0 : W))).comp hu_lim
    have hadd := hmap.const_add x₀
    have hfun : (fun t ↦ x₀ + e.symm (u t)) = x := by funext t; simp [u]
    have hval : x₀ + e.symm (c_inf, (0 : W)) = x_dag := by
      change x₀ + (c_inf • v₀ + (0 : W).val) = x₀ + c_inf • v₀
      simp
    rwa [Function.comp_def, hfun, hval] at hadd
  have hnorm_lim : Filter.Tendsto (fun t ↦ ‖x t - x_dag‖) Filter.atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hx_lim.sub_const x_dag).norm
  exact ⟨x_dag, hx_dag_mem, hnorm_dag, hinfDist_bound, hdrift_bound, hx_lim, hnorm_lim⟩

/-- **Lyapunov set stability of a translation-invariant 1D equilibrium manifold**: if `f x₀ = 0`,
`f (x + c • v₀) = f x`, `ℓ v₀ = 1`, `HasFDerivAt f A x₀` leaves `LinearMap.ker ℓ` invariant, and
`A.restrict hinv` is Hurwitz stable, then the affine line `M = {x | ∃ c : ℝ, x = x₀ + c • v₀}` is
Lyapunov stable (`ODE.IsLyapunovStableSet f M`) over all finite-horizon local forward ODE
solutions. -/
theorem isLyapunovStableSet_of_shiftInvariant_isHurwitzStable
    {f : E → E} {x₀ v₀ : E} {ℓ : E →L[ℝ] ℝ} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0)
    (hshift : ∀ (x : E) (c : ℝ), f (x + c • v₀) = f x)
    (hℓv : ℓ v₀ = 1)
    (hfderiv : HasFDerivAt f A x₀)
    (hinv : ∀ w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), A w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (hB : (A.restrict hinv).IsHurwitzStable) :
    IsLyapunovStableSet f {x : E | ∃ c : ℝ, x = x₀ + c • v₀} := by
  let M : Set E := {x : E | ∃ c : ℝ, x = x₀ + c • v₀}
  obtain ⟨_, _, _, _, δ, hδ_pos, hδ_sub, K, hK, α, hα, hIcc, _⟩ :=
    exists_nhd_finiteHorizon_and_global_bounds one_pos hf0 hshift hℓv hfderiv hinv hB
  have hK_pos : 0 < K := by linarith
  refine ⟨⟨x₀, 0, by simp⟩, fun ε hε ↦ ⟨min δ (ε / K), lt_min hδ_pos (div_pos hε hK_pos),
    fun T hT x hx_loc hx0 t ht ↦ ?_⟩⟩
  have hx0_mem := hδ_sub (hx0.trans_le (min_le_left _ _))
  obtain ⟨_, hinf_t, _⟩ := hIcc T hT x hx_loc hx0_mem t ht
  have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hlt : Metric.infDist (x 0) M < ε / K := hx0.trans_le (min_le_right _ _)
  calc Metric.infDist (x t) M
      ≤ K * Real.exp (-α * t) * Metric.infDist (x 0) M := hinf_t
    _ ≤ K * 1 * Metric.infDist (x 0) M := by gcongr; exact Metric.infDist_nonneg
    _ = K * Metric.infDist (x 0) M := by ring
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hlt hK_pos
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- **Lyapunov stability of every individual point on the translation-invariant equilibrium
manifold**: under the hypotheses of `ODE.isLyapunovStableSet_of_shiftInvariant_isHurwitzStable`,
every point `x_star ∈ M` satisfies canonical `ODE.IsLyapunovStable f x_star`. -/
theorem lyapunovStable_point_of_shiftInvariant_isHurwitzStable
    {f : E → E} {x₀ v₀ : E} {ℓ : E →L[ℝ] ℝ} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0)
    (hshift : ∀ (x : E) (c : ℝ), f (x + c • v₀) = f x)
    (hℓv : ℓ v₀ = 1)
    (hfderiv : HasFDerivAt f A x₀)
    (hinv : ∀ w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), A w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (hB : (A.restrict hinv).IsHurwitzStable)
    {x_star : E} (hx_star : x_star ∈ {x : E | ∃ c : ℝ, x = x₀ + c • v₀}) :
    IsLyapunovStable f x_star := by
  let M : Set E := {x : E | ∃ c : ℝ, x = x₀ + c • v₀}
  have hf_star : f x_star = 0 := by
    obtain ⟨c, rfl⟩ := hx_star
    rw [hshift, hf0]
  obtain ⟨_, _, _, _, δ, hδ_pos, hδ_sub, K, hK, _, _, hIcc, _⟩ :=
    exists_nhd_finiteHorizon_and_global_bounds one_pos hf0 hshift hℓv hfderiv hinv hB
  have hK1_pos : 0 < K + 1 := by linarith
  refine ⟨hf_star, fun ε hε ↦ ⟨min δ (ε / (K + 1)), lt_min hδ_pos (div_pos hε hK1_pos),
    fun T hT x hx_loc hx0 t ht ↦ ?_⟩⟩
  have hinf_le : Metric.infDist (x 0) M ≤ ‖x 0 - x_star‖ := by
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x 0) hx_star
  have hx0_mem := hδ_sub (hinf_le.trans_lt (hx0.trans_le (min_le_left _ _)))
  obtain ⟨_, _, hdrift⟩ := hIcc T hT x hx_loc hx0_mem t ht
  have hlt : ‖x 0 - x_star‖ < ε / (K + 1) := hx0.trans_le (min_le_right _ _)
  calc ‖x t - x_star‖ = ‖(x t - x 0) + (x 0 - x_star)‖ := by abel_nf
    _ ≤ ‖x t - x 0‖ + ‖x 0 - x_star‖ := norm_add_le _ _
    _ ≤ K * Metric.infDist (x 0) M + ‖x 0 - x_star‖ := add_le_add_left hdrift _
    _ ≤ K * ‖x 0 - x_star‖ + ‖x 0 - x_star‖ := by
        have : 0 ≤ K := by linarith
        gcongr
    _ = (K + 1) * ‖x 0 - x_star‖ := by ring
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hlt hK1_pos
    _ = ε := mul_div_cancel₀ ε hK1_pos.ne'

/-- **Coordinate-free translation-invariant 1D equilibrium manifold global existence and
exponential convergence**: let `f : E → E` on a finite-dimensional real normed space vanish at `x₀`
(`f x₀ = 0`), be translation-invariant along `v₀` (`f (x + c • v₀) = f x`), and be locally Lipschitz
in a neighborhood of `x₀` (`∃ U ∈ 𝓝 x₀, ∃ L_f : ℝ≥0, LipschitzOnWith L_f f U`). Suppose
`ℓ : E →L[ℝ] ℝ` satisfies `ℓ v₀ = 1`, `f` has Fréchet derivative `A` at `x₀` leaving
`W = LinearMap.ker ℓ` invariant, and `A.restrict hinv : W →L[ℝ] W` is Hurwitz stable.

Let `M = {x : E | ∃ c : ℝ, x = x₀ + c • v₀}` be the affine line of equilibria through `x₀`.
Then there exist an open neighborhood `Ξ` of `M` (`IsOpen Ξ ∧ M ⊆ Ξ`) and constants `δ > 0`
(`{x | Metric.infDist x M < δ} ⊆ Ξ`), `K ≥ 1`, and `α > 0` such that:
- every initial state `x_init ∈ Ξ` admits a global forward ODE solution
  `ODE.IsGlobalForwardODESol f Set.univ x_init x`;
- every global forward ODE solution `x` starting in `Ξ` converges exponentially to a point
  `x_dag ∈ M` with uniform bounds on `‖x t - x_dag‖`, `Metric.infDist (x t) M`, and
  `‖x t - x 0‖`. -/
theorem exists_nhd_pointwiseExpConv_of_shiftInvariant_isHurwitzStable
    {f : E → E} {x₀ v₀ : E} {ℓ : E →L[ℝ] ℝ} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0)
    (hshift : ∀ (x : E) (c : ℝ), f (x + c • v₀) = f x)
    (hℓv : ℓ v₀ = 1)
    (hfderiv : HasFDerivAt f A x₀)
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ L_f : ℝ≥0, LipschitzOnWith L_f f U)
    (hinv : ∀ w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), A w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (hB : (A.restrict hinv).IsHurwitzStable) :
    let M : Set E := {x : E | ∃ c : ℝ, x = x₀ + c • v₀}
    ∃ Ξ : Set E, IsOpen Ξ ∧ M ⊆ Ξ ∧
      ∃ δ > (0 : ℝ), {x : E | Metric.infDist x M < δ} ⊆ Ξ ∧
      (∀ x_init ∈ Ξ, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x_init x) ∧
      ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
          x 0 ∈ Ξ →
          ∃ x_dag ∈ M,
            (∀ t ≥ (0 : ℝ), ‖x t - x_dag‖ ≤ K * Real.exp (-α * t) * Metric.infDist (x 0) M) ∧
            (∀ t ≥ (0 : ℝ), Metric.infDist (x t) M ≤
              K * Real.exp (-α * t) * Metric.infDist (x 0) M) ∧
            (∀ t ≥ (0 : ℝ), ‖x t - x 0‖ ≤ K * Metric.infDist (x 0) M) ∧
            Filter.Tendsto x Filter.atTop (𝓝 x_dag) ∧
            Filter.Tendsto (fun t ↦ ‖x t - x_dag‖) Filter.atTop (𝓝 0) := by
  intro M
  obtain ⟨U, hU_nhds, L_f, hlip_U⟩ := hlip
  obtain ⟨r_lip, hr_lip_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hlip_ball : LipschitzOnWith L_f f (Metric.ball x₀ r_lip) := hlip_U.mono hball_sub
  let e := shiftSplittingEquiv ℓ hℓv
  let W := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
  obtain ⟨δW, hδW_mem, hΞ_open, hMΞ, δ, hδ_pos, hδ_sub, K, hK_ge_one, α, hα, hIcc, hGlob⟩ :=
    exists_nhd_finiteHorizon_and_global_bounds (half_pos hr_lip_pos) hf0 hshift hℓv hfderiv hinv hB
  let Ξ : Set E := {x : E | ‖(e (x - x₀)).2‖ < δW}
  let Ω_lip : Set E := {x : E | ‖(e (x - x₀)).2‖ < r_lip}
  have hΩ_lip_open : IsOpen Ω_lip := by
    have hcont : Continuous (fun x : E ↦ ‖(e (x - x₀)).2‖) :=
      continuous_norm.comp
        (continuous_snd.comp (e.continuous.comp (continuous_id.sub continuous_const)))
    exact isOpen_lt hcont continuous_const
  have hLocLip : LocallyLipschitzOn Ω_lip f := by
    let P : E →L[ℝ] E :=
      W.subtypeL.comp ((ContinuousLinearMap.snd ℝ ℝ W).comp (e : E →L[ℝ] ℝ × W))
    have hproj_eq : ∀ y : E, f y = f (x₀ + P (y - x₀)) := fun y ↦ by
      have hdecomp : y = (x₀ + P (y - x₀)) + (e (y - x₀)).1 • v₀ := by
        have hback : (e (y - x₀)).1 • v₀ + P (y - x₀) = y - x₀ :=
          e.symm_apply_apply (y - x₀)
        calc y = x₀ + (y - x₀) := by abel
          _ = x₀ + ((e (y - x₀)).1 • v₀ + P (y - x₀)) := congrArg (x₀ + ·) hback.symm
          _ = (x₀ + P (y - x₀)) + (e (y - x₀)).1 • v₀ := by abel
      conv_lhs => rw [hdecomp]
      exact hshift _ _
    have hLip_tube : LipschitzOnWith (L_f * ‖P‖₊) f Ω_lip := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro y₁ hy₁ y₂ hy₂
      have hm₁ : x₀ + P (y₁ - x₀) ∈ Metric.ball x₀ r_lip := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hy₁
      have hm₂ : x₀ + P (y₂ - x₀) ∈ Metric.ball x₀ r_lip := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hy₂
      have hd₁ := (lipschitzOnWith_iff_dist_le_mul.mp hlip_ball) _ hm₁ _ hm₂
      rw [← hproj_eq y₁, ← hproj_eq y₂] at hd₁
      have hdP : dist (x₀ + P (y₁ - x₀)) (x₀ + P (y₂ - x₀)) ≤ ‖P‖ * dist y₁ y₂ := by
        have hsubP : (x₀ + P (y₁ - x₀)) - (x₀ + P (y₂ - x₀)) = P (y₁ - y₂) := by
          have h1 : (x₀ + P (y₁ - x₀)) - (x₀ + P (y₂ - x₀)) = P (y₁ - x₀) - P (y₂ - x₀) := by abel
          rw [h1, ← map_sub]
          congr 1
          abel
        rw [dist_eq_norm, dist_eq_norm, hsubP]
        exact P.le_opNorm (y₁ - y₂)
      calc dist (f y₁) (f y₂) ≤ (L_f : ℝ) * dist (x₀ + P (y₁ - x₀)) (x₀ + P (y₂ - x₀)) := hd₁
        _ ≤ (L_f : ℝ) * (‖P‖ * dist y₁ y₂) :=
            mul_le_mul_of_nonneg_left hdP (NNReal.coe_nonneg L_f)
        _ = ((L_f * ‖P‖₊ : ℝ≥0) : ℝ) * dist y₁ y₂ := by
            simp [NNReal.coe_mul, coe_nnNorm, mul_assoc]
    intro _ _
    exact ⟨L_f * ‖P‖₊, Ω_lip, self_mem_nhdsWithin, hLip_tube⟩
  have hexist : ∀ x_init ∈ Ξ, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x_init x := by
    intro x_init hx_init
    let R_ball : ℝ := K * Metric.infDist x_init M
    let K_trap : Set E :=
      Metric.closedBall x_init R_ball ∩ {x : E | ‖(e (x - x₀)).2‖ ≤ r_lip / 2}
    have hclosed_tube : IsClosed {x : E | ‖(e (x - x₀)).2‖ ≤ r_lip / 2} :=
      isClosed_le (continuous_norm.comp
        (continuous_snd.comp (e.continuous.comp (continuous_id.sub continuous_const))))
        continuous_const
    have hK_compact : IsCompact K_trap :=
      (isCompact_closedBall x_init R_ball).inter_right hclosed_tube
    have hK_sub : K_trap ⊆ Ω_lip := fun y hy ↦ hy.2.trans_lt (half_lt_self hr_lip_pos)
    have hx_init_K : x_init ∈ K_trap := by
      refine ⟨Metric.mem_closedBall_self ?_, hx_init.le.trans hδW_mem.2.le⟩
      have : 0 ≤ K := by linarith
      exact mul_nonneg this Metric.infDist_nonneg
    have htrap : ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol f Ω_lip x_init T x →
        ∀ t ∈ Set.Icc 0 T, x t ∈ K_trap := by
      intro T hT x hx_loc t ht
      have hx_univ : IsLocalForwardODESol f Set.univ (x 0) T x := by
        rw [hx_loc.apply_zero]
        exact hx_loc.mono_domain (Set.subset_univ _)
      have hx0_mem : x 0 ∈ Ξ := by rwa [hx_loc.apply_zero]
      obtain ⟨h1, _, h3⟩ := hIcc T hT x hx_univ hx0_mem t ht
      rw [hx_loc.apply_zero] at h3
      exact ⟨by rwa [Metric.mem_closedBall, dist_eq_norm], h1.le⟩
    obtain ⟨x, hx_glob, _⟩ :=
      exists_globalForwardODESol_of_compact_trap hΩ_lip_open hLocLip hK_compact hK_sub
        hx_init_K htrap
    exact ⟨x, hx_glob.mono_domain (Set.subset_univ _)⟩
  exact ⟨Ξ, hΞ_open, hMΞ, δ, hδ_pos, hδ_sub, hexist, K, hK_ge_one, α, hα, hGlob⟩

/-- **Local pointwise attraction to a translation-invariant 1D equilibrium manifold**: under the
hypotheses of `ODE.exists_nhd_pointwiseExpConv_of_shiftInvariant_isHurwitzStable`, the affine line
`M = {x | ∃ c : ℝ, x = x₀ + c • v₀}` satisfies `ODE.HasLocalPointwiseAttractionToSet f M`. -/
theorem hasLocalPointwiseAttractionToSet_of_shiftInvariant_isHurwitzStable
    {f : E → E} {x₀ v₀ : E} {ℓ : E →L[ℝ] ℝ} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0)
    (hshift : ∀ (x : E) (c : ℝ), f (x + c • v₀) = f x)
    (hℓv : ℓ v₀ = 1)
    (hfderiv : HasFDerivAt f A x₀)
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ L_f : ℝ≥0, LipschitzOnWith L_f f U)
    (hinv : ∀ w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), A w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (hB : (A.restrict hinv).IsHurwitzStable) :
    HasLocalPointwiseAttractionToSet f {x : E | ∃ c : ℝ, x = x₀ + c • v₀} := by
  obtain ⟨Ξ, hΞ_open, hMΞ, _, _, _, hexist, _, _, _, _, hconv⟩ :=
    exists_nhd_pointwiseExpConv_of_shiftInvariant_isHurwitzStable
      hf0 hshift hℓv hfderiv hlip hinv hB
  refine ⟨⟨x₀, 0, by simp⟩, Ξ, hΞ_open, hMΞ, hexist, fun x hx_glob hx0 ↦ ?_⟩
  obtain ⟨x_dag, hx_dag, _, _, _, hlim, _⟩ := hconv x hx_glob hx0
  exact ⟨x_dag, hx_dag, hlim⟩

/-- **Local asymptotic stability of a translation-invariant 1D equilibrium manifold**: under the
hypotheses of `ODE.exists_nhd_pointwiseExpConv_of_shiftInvariant_isHurwitzStable`, the affine line
`M = {x | ∃ c : ℝ, x = x₀ + c • v₀}` is locally asymptotically stable
(`ODE.IsLocallyAsymptoticallyStableSet f M`). -/
theorem isLocallyAsymptoticallyStableSet_of_shiftInvariant_isHurwitzStable
    {f : E → E} {x₀ v₀ : E} {ℓ : E →L[ℝ] ℝ} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0)
    (hshift : ∀ (x : E) (c : ℝ), f (x + c • v₀) = f x)
    (hℓv : ℓ v₀ = 1)
    (hfderiv : HasFDerivAt f A x₀)
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ L_f : ℝ≥0, LipschitzOnWith L_f f U)
    (hinv : ∀ w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), A w ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (hB : (A.restrict hinv).IsHurwitzStable) :
    IsLocallyAsymptoticallyStableSet f {x : E | ∃ c : ℝ, x = x₀ + c • v₀} :=
  isLocallyAsymptoticallyStableSet_of_isLyapunovStableSet_of_pointwiseAttraction
    (isLyapunovStableSet_of_shiftInvariant_isHurwitzStable hf0 hshift hℓv hfderiv hinv hB)
    (hasLocalPointwiseAttractionToSet_of_shiftInvariant_isHurwitzStable
      hf0 hshift hℓv hfderiv hlip hinv hB)

end FiniteDimShiftInvariant

end ShiftInvariantManifold

/-! ### 5. Nontrivial Positive and Sharpness Witnesses on `ℝ × ℝ` -/

section Witnesses

/-- **Positive planar nonlinear shift-invariant witness**: the smooth ODE
`(y', z') = (z + z ^ 2, -z + z ^ 2)` on `ℝ × ℝ` is translation-invariant along `(1, 0)`, leaves
the kernel of `ℓ = fst + snd` invariant under its linearization `A (y, z) = (z, -z)` with
transverse restriction `-id`, and therefore satisfies `ODE.IsLocallyAsymptoticallyStableSet`,
`ODE.HasLocalPointwiseAttractionToSet`, and point stability `ODE.IsLyapunovStable` for the
equilibrium line `M = {p : ℝ × ℝ | ∃ c : ℝ, p = (0, 0) + c • (1, 0)}`. -/
theorem shiftInvariant_nonlinear_planar_witness :
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2 + p.2 ^ 2, -p.2 + p.2 ^ 2)
    let M : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ c : ℝ, p = (0, 0) + c • (1, 0)}
    IsLocallyAsymptoticallyStableSet f M ∧
      HasLocalPointwiseAttractionToSet f M ∧
      IsLyapunovStable f (0, 0) := by
  dsimp only
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2 + p.2 ^ 2, -p.2 + p.2 ^ 2)
  let ℓ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hf0 : f (0, 0) = 0 := by simp [f]
  have hshift : ∀ (p : ℝ × ℝ) (c : ℝ), f (p + c • ((1 : ℝ), (0 : ℝ))) = f p := by
    intro p c; simp [f]
  have hℓv : ℓ (1, 0) = 1 := by simp [ℓ]
  have hf_c1 : ContDiff ℝ 1 f := by
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_snd.add (contDiff_snd.pow 2)
    · exact contDiff_snd.neg.add (contDiff_snd.pow 2)
  have hlip : ∃ U ∈ 𝓝 ((0 : ℝ), (0 : ℝ)), ∃ L_f : ℝ≥0, LipschitzOnWith L_f f U := by
    obtain ⟨L_f, U, hU, hL⟩ := hf_c1.contDiffAt.exists_lipschitzOnWith
    exact ⟨U, hU, L_f, hL⟩
  have hfderiv : HasFDerivAt f A (0, 0) := by
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
      have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 2) (0 : ℝ) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa [Function.comp_def] using hpow.comp_hasFDerivAt (0, 0) hsnd
    have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 + p.2 ^ 2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      simpa using hsnd.fun_add hsq
    have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2 + p.2 ^ 2)
        (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
      simpa using hsnd.fun_neg.fun_add hsq
    exact hf1.prodMk hf2
  have hinv : ∀ w ∈ LinearMap.ker (ℓ : ℝ × ℝ →ₗ[ℝ] ℝ),
      A w ∈ LinearMap.ker (ℓ : ℝ × ℝ →ₗ[ℝ] ℝ) := by
    intro w _
    change ℓ (A w) = 0
    simp [ℓ, A]
  have hB_eq :
      A.restrict hinv = -(ContinuousLinearMap.id ℝ (LinearMap.ker (ℓ : ℝ × ℝ →ₗ[ℝ] ℝ))) := by
    ext w
    · have hw : w.val.1 + w.val.2 = 0 := w.property
      change w.val.2 = -w.val.1
      linarith
    · change -w.val.2 = -w.val.2
      rfl
  have hB : (A.restrict hinv).IsHurwitzStable := by
    rw [hB_eq]
    exact ContinuousLinearMap.isHurwitzStable_neg_id
  exact ⟨isLocallyAsymptoticallyStableSet_of_shiftInvariant_isHurwitzStable
      hf0 hshift hℓv hfderiv hlip hinv hB,
    hasLocalPointwiseAttractionToSet_of_shiftInvariant_isHurwitzStable
      hf0 hshift hℓv hfderiv hlip hinv hB,
    lyapunovStable_point_of_shiftInvariant_isHurwitzStable
      hf0 hshift hℓv hfderiv hinv hB ⟨0, by simp⟩⟩

/-- **Negative planar unstable shift-invariant witness**: the ODE `(y', z') = (z, z)` on `ℝ × ℝ`
is translation-invariant along `(1, 0)` with unstable transverse eigenvalue `+1`, and fails
`ODE.IsLyapunovStableSet` for the equilibrium line
`M = {p : ℝ × ℝ | ∃ c : ℝ, p = (0, 0) + c • (1, 0)}`. -/
theorem not_isLyapunovStableSet_unstable_planar_witness :
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, p.2)
    let M : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ c : ℝ, p = (0, 0) + c • (1, 0)}
    ¬ IsLyapunovStableSet f M := by
  dsimp only
  rintro ⟨_, hlyap⟩
  obtain ⟨η, hη, hstab⟩ := hlyap 1 one_pos
  let x : ℝ → ℝ × ℝ := fun t ↦ ((η / 2) * Real.exp t, (η / 2) * Real.exp t)
  let T : ℝ := max 0 (Real.log (2 / η) + 1)
  have hT : 0 ≤ T := le_max_left _ _
  have hx_loc : IsLocalForwardODESol (fun p : ℝ × ℝ ↦ (p.2, p.2)) Set.univ (x 0) T x := by
    refine ⟨hT, rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩
    have hd : HasDerivWithinAt (fun s : ℝ ↦ (η / 2) * Real.exp s)
        ((η / 2) * Real.exp t) (Set.Icc 0 T) t :=
      ((Real.hasDerivAt_exp t).const_mul (η / 2)).hasDerivWithinAt
    exact hd.prodMk hd
  have hx0 : Metric.infDist (x 0) {p : ℝ × ℝ | ∃ c : ℝ, p = (0, 0) + c • (1, 0)} < η := by
    have hmem : (η / 2, (0 : ℝ)) ∈ {p : ℝ × ℝ | ∃ c : ℝ, p = (0, 0) + c • (1, 0)} :=
      ⟨η / 2, by ext <;> simp⟩
    have hle := Metric.infDist_le_dist_of_mem (x := x 0) hmem
    have hdist : dist (x 0) (η / 2, (0 : ℝ)) = η / 2 := by
      rw [dist_eq_norm, Prod.norm_def]
      simp [x, Real.norm_eq_abs, abs_of_pos hη, (half_pos hη).le]
    linarith
  have hlt := hstab T hT x hx_loc hx0 T ⟨hT, le_rfl⟩
  have hge : 1 ≤ Metric.infDist (x T) {p : ℝ × ℝ | ∃ c : ℝ, p = (0, 0) + c • (1, 0)} := by
    have hM_ne : ({p : ℝ × ℝ | ∃ c : ℝ, p = (0, 0) + c • (1, 0)} : Set (ℝ × ℝ)).Nonempty :=
      ⟨(0, 0), 0, by simp⟩
    rw [Metric.le_infDist hM_ne]
    rintro p ⟨c, rfl⟩
    rw [dist_eq_norm, Prod.norm_def]
    refine le_trans ?_ (le_max_right _ _)
    have hpos_t : 2 / η < Real.exp T := by
      have hlog : Real.log (2 / η) < T :=
        (lt_add_one _).trans_le (le_max_right _ _)
      have hexp := Real.exp_lt_exp.mpr hlog
      rwa [Real.exp_log (div_pos two_pos hη)] at hexp
    have hval : 1 < (η / 2) * Real.exp T := by
      have := mul_lt_mul_of_pos_left hpos_t (half_pos hη)
      have hcancel : (η / 2) * (2 / η) = 1 := by field_simp [hη.ne']
      linarith
    have hsub : ((x T) - ((0, 0) + c • (1, 0))).2 = (η / 2) * Real.exp T := by simp [x]
    rw [hsub, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact hval.le
  linarith

end Witnesses

end ODE
