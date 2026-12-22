module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Rockafellar Lower Subderivatives, Directional Derivatives, and Clarke Regularity

This module develops Rockafellar's lower subderivative, one-sided directional derivatives,
Clarke regularity, convex Clarke regularity, and the Rockafellar–Wets regularity criterion for
functions on real topological, seminormed, and finite-dimensional normed vector spaces:

1. **Rockafellar's lower subderivative (`VariationalAnalysis.rockafellarSubderiv`)**: domain-guarded
   lower subderivative `df(x₀; h)` in `EReal`, real-valued specialization, positive homogeneity,
   vanishing at zero when finite, lower semicontinuity in direction, and the lower-Lipschitz bound
   from finiteness at `0`.
2. **One-sided directional derivatives (`VariationalAnalysis.HasDirDerivAt`,
   `VariationalAnalysis.dirDeriv`)**: filter limit predicate and `limUnder` value along
   `𝓝[>] (0 : ℝ)`, uniqueness, positive homogeneity, and the chain
   `rockafellarSubderiv ≤ dirDeriv ≤ clarkeDirDeriv`.
3. **Clarke regularity characterizations** (extending `VariationalAnalysis.IsClarkeRegularAt`
   from `PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity`): characterizations in terms
   of finite directional derivatives
   (`VariationalAnalysis.isClarkeRegularAt_of_forall_hasDirDerivAt_eq`,
   `VariationalAnalysis.isClarkeRegularAt_iff_of_isLocallyLipschitzAt`,
   `VariationalAnalysis.IsClarkeRegularAt.hasDirDerivAt`), together with regularity of globally
   convex locally Lipschitz functions.
4. **Rockafellar–Wets regularity criterion (`VariationalAnalysis.rockafellarWets_regularity_iff`)**:
   characterization on open subsets of finite-dimensional real normed spaces via existence and upper
   semicontinuity of directional derivatives, joint upper semicontinuity on `O ×ˢ Set.univ`, and
   agreement of the joint limit, Rockafellar subderivative, directional derivative, and Clarke
   directional derivative.
5. **Non-vacuity and sharpness witnesses**: exact computation for `t ↦ |t|` at `0`, smooth
   quadratic `t ↦ t ^ 2`, and non-regularity of `t ↦ -|t|` at `0`.

## Main declarations

- `VariationalAnalysis.rockafellarSubderiv`, `VariationalAnalysis.rockafellarSubderiv_def`,
  `VariationalAnalysis.rockafellarSubderiv_coe`,
  `VariationalAnalysis.rockafellarSubderiv_zero_right`,
  `VariationalAnalysis.rockafellarSubderiv_smul_of_pos`,
  `VariationalAnalysis.lowerSemicontinuous_rockafellarSubderiv`,
  `VariationalAnalysis.exists_pos_lowerBound_rockafellarSubderiv`.
- `VariationalAnalysis.HasDirDerivAt`, `VariationalAnalysis.dirDeriv`,
  `VariationalAnalysis.hasDirDerivAt_def`, `VariationalAnalysis.hasDirDerivAt_iff`,
  `VariationalAnalysis.HasDirDerivAt.dirDeriv_eq`, `VariationalAnalysis.HasDirDerivAt.unique`,
  `VariationalAnalysis.HasDirDerivAt.smul_right_of_pos`,
  `VariationalAnalysis.HasDirDerivAt.rockafellarSubderiv_le`,
  `VariationalAnalysis.HasDirDerivAt.le_clarkeDirDeriv`.
- `VariationalAnalysis.isClarkeRegularAt_of_forall_hasDirDerivAt_eq`,
  `VariationalAnalysis.isClarkeRegularAt_iff_of_isLocallyLipschitzAt`,
  `VariationalAnalysis.IsClarkeRegularAt.hasDirDerivAt`,
  `VariationalAnalysis.isClarkeRegularAt_of_hasStrictFDerivAt`,
  `VariationalAnalysis.isClarkeRegularAt_of_convexOn_of_isLocallyLipschitzAt`.
- `VariationalAnalysis.rockafellarWets_regularity_iff`,
  `VariationalAnalysis.upperSemicontinuousOn_toReal_clarkeDirDeriv`,
  `VariationalAnalysis.upperSemicontinuousOn_dirDeriv_prod_of_isClarkeRegularAt`,
  `VariationalAnalysis.tendsto_dirDeriv_prod_of_hasDirDerivAt_of_isLocallyLipschitzAt`,
  `VariationalAnalysis.rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt`,
  `VariationalAnalysis.clarkeDirDeriv_eq_dirDeriv_of_isClarkeRegularAt`,
  `VariationalAnalysis.rockafellarWets_regularity_moreover`,
  `VariationalAnalysis.rockafellarWets_regularity_moreover_of_upperSemicontinuousOn`.
- `VariationalAnalysis.isClarkeRegularAt_norm_real_zero`,
  `VariationalAnalysis.isClarkeRegularAt_sq`,
  `VariationalAnalysis.not_isClarkeRegularAt_neg_abs_zero_rw`,
  `VariationalAnalysis.not_upperSemicontinuousAt_dirDeriv_neg_abs_zero`.

## References

* Gulcin Dinc Yalcin, Refail Kasimbeyli, *On radially epidifferentiable functions and regularity
  conditions in nonconvex optimization*, arXiv:2209.02118 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace VariationalAnalysis

private lemma liminf_le_liminf_comp_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.liminf g l' ≤ Filter.liminf (fun x ↦ g (Φ x)) l := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ hΦ.eventually ha

private lemma limsup_comp_le_limsup_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma tendsto_mul_const_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa [mul_zero] using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_pos hc ht

/-! ### Rockafellar's Lower Subderivative -/

section RockafellarSubderiv

section Topological

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Rockafellar's (lower) subderivative `df(x₀; h) ∈ EReal` of `f : E → EReal` at `x₀` in
direction `h`, defined whenever `f x₀` is finite as the lower limit of
`(f (x₀ + t • u) - f x₀) / t` along `𝓝 h ×ˢ 𝓝[>] (0 : ℝ)`, and guarded by `⊤` outside the
finite domain of `f`. -/
noncomputable def rockafellarSubderiv (f : E → EReal) (x₀ h : E) : EReal :=
  if f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ then
    Filter.liminf
      (fun p : E × ℝ ↦
        match f (x₀ + p.2 • p.1) with
        | ⊥ => ⊥
        | ⊤ => ⊤
        | (r : ℝ) => (((r - (f x₀).toReal) / p.2 : ℝ) : EReal))
      (𝓝 h ×ˢ 𝓝[>] (0 : ℝ))
  else ⊤

/-- Definitional unfolding of `VariationalAnalysis.rockafellarSubderiv`. -/
theorem rockafellarSubderiv_def (f : E → EReal) (x₀ h : E) :
    rockafellarSubderiv f x₀ h =
      if f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ then
        Filter.liminf
          (fun p : E × ℝ ↦
            match f (x₀ + p.2 • p.1) with
            | ⊥ => ⊥
            | ⊤ => ⊤
            | (r : ℝ) => (((r - (f x₀).toReal) / p.2 : ℝ) : EReal))
          (𝓝 h ×ˢ 𝓝[>] (0 : ℝ))
      else ⊤ := rfl

/-- When `f x₀ = ⊥`, `VariationalAnalysis.rockafellarSubderiv f x₀ h` defaults to `⊤`. -/
@[simp] theorem rockafellarSubderiv_of_eq_bot {f : E → EReal} {x₀ h : E} (hx : f x₀ = ⊥) :
    rockafellarSubderiv f x₀ h = ⊤ := by
  simp [rockafellarSubderiv_def, hx]

/-- When `f x₀ = ⊤`, `VariationalAnalysis.rockafellarSubderiv f x₀ h` defaults to `⊤`. -/
@[simp] theorem rockafellarSubderiv_of_eq_top {f : E → EReal} {x₀ h : E} (hx : f x₀ = ⊤) :
    rockafellarSubderiv f x₀ h = ⊤ := by
  simp [rockafellarSubderiv_def, hx]

/-- Formula for `VariationalAnalysis.rockafellarSubderiv` on a real-valued function coerced to
`EReal`. -/
@[simp] theorem rockafellarSubderiv_coe (f : E → ℝ) (x₀ h : E) :
    rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h =
      Filter.liminf (fun p : E × ℝ ↦ (((f (x₀ + p.2 • p.1) - f x₀) / p.2 : ℝ) : EReal))
        (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) := by
  simp only [rockafellarSubderiv_def, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, and_self, ite_true, EReal.toReal_coe]
  rfl

/-- In the direction variable `h`, `VariationalAnalysis.rockafellarSubderiv f x₀` is lower
semicontinuous on `E`. -/
theorem lowerSemicontinuous_rockafellarSubderiv (f : E → EReal) (x₀ : E) :
    LowerSemicontinuous (rockafellarSubderiv f x₀) := by
  rw [lowerSemicontinuous_iff]
  intro h a ha
  by_cases hfin : f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤
  · rw [rockafellarSubderiv_def, ite_eq_left hfin] at ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    have hev := Filter.eventually_lt_of_lt_liminf hb
    rw [Filter.eventually_prod_iff] at hev
    rcases hev with ⟨U, hU, Q, hQ, hUQ⟩
    obtain ⟨V, hVU, hV_open, hhV⟩ := mem_nhds_iff.1 hU
    filter_upwards [hV_open.mem_nhds hhV] with h' hh'
    rw [rockafellarSubderiv_def, ite_eq_left hfin]
    refine hab.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    rw [Filter.eventually_prod_iff]
    exact ⟨fun u ↦ u ∈ V, hV_open.mem_nhds hh', Q, hQ,
      fun {u} hu {t} ht ↦ (hUQ (hVU hu) ht).le⟩
  · have hconst : ∀ h', rockafellarSubderiv f x₀ h' = ⊤ := fun h' ↦ by
      rw [rockafellarSubderiv_def, ite_eq_right hfin]
    simpa [hconst] using ha

end Topological

section ContinuousSMul

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [ContinuousSMul ℝ E]

private lemma tendsto_scale_nhds_nhdsGT (h : E) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : E × ℝ ↦ (c⁻¹ • p.1, c * p.2))
      (𝓝 (c • h) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) := by
  refine Tendsto.prodMk ?_ ((tendsto_mul_const_nhdsGT hc).comp tendsto_snd)
  have hcont : Continuous (fun u : E ↦ c⁻¹ • u) := continuous_const.smul continuous_id
  have hlim : Tendsto (fun u : E ↦ c⁻¹ • u) (𝓝 (c • h)) (𝓝 h) := by
    simpa [inv_smul_smul₀ hc.ne'] using hcont.tendsto (c • h)
  exact hlim.comp tendsto_fst

private lemma map_scale_nhds_nhdsGT (h : E) {c : ℝ} (hc : 0 < c) :
    Filter.map (fun p : E × ℝ ↦ (c⁻¹ • p.1, c * p.2)) (𝓝 (c • h) ×ˢ 𝓝[>] (0 : ℝ)) =
      𝓝 h ×ˢ 𝓝[>] (0 : ℝ) := by
  refine le_antisymm (tendsto_scale_nhds_nhdsGT h hc) ?_
  calc 𝓝 h ×ˢ 𝓝[>] (0 : ℝ)
      = Filter.map id (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) := Filter.map_id.symm
    _ = Filter.map (fun p : E × ℝ ↦ (c⁻¹ • p.1, c * p.2))
          (Filter.map (fun p : E × ℝ ↦ (c • p.1, c⁻¹ * p.2)) (𝓝 h ×ˢ 𝓝[>] (0 : ℝ))) := by
        rw [Filter.map_map]
        congr 1
        ext p
        · simp [inv_smul_smul₀ hc.ne']
        · simp [hc.ne']
    _ ≤ Filter.map (fun p : E × ℝ ↦ (c⁻¹ • p.1, c * p.2))
          (𝓝 (c • h) ×ˢ 𝓝[>] (0 : ℝ)) := by
        refine Filter.map_mono ?_
        have ht := tendsto_scale_nhds_nhdsGT (c • h) (inv_pos.2 hc)
        rwa [inv_inv, inv_smul_smul₀ hc.ne'] at ht

/-- Positive homogeneity of `VariationalAnalysis.rockafellarSubderiv` in the direction argument:
for `0 < c`, `rockafellarSubderiv f x₀ (c • h) = (c : EReal) * rockafellarSubderiv f x₀ h`. -/
theorem rockafellarSubderiv_smul_of_pos (f : E → EReal) (x₀ h : E) {c : ℝ} (hc : 0 < c) :
    rockafellarSubderiv f x₀ (c • h) = (c : EReal) * rockafellarSubderiv f x₀ h := by
  by_cases hfin : f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤
  · let q : E × ℝ → EReal := fun p ↦
      match f (x₀ + p.2 • p.1) with
      | ⊥ => ⊥
      | ⊤ => ⊤
      | (r : ℝ) => (((r - (f x₀).toReal) / p.2 : ℝ) : EReal)
    have hq_eq : q = fun p : E × ℝ ↦ (c : EReal) * q (c⁻¹ • p.1, c * p.2) := by
      ext p
      dsimp only [q]
      have harg : x₀ + (c * p.2) • (c⁻¹ • p.1) = x₀ + p.2 • p.1 := by
        rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hc.ne', one_mul]
      rw [harg]
      cases hfarg : f (x₀ + p.2 • p.1) with
      | bot => exact (EReal.mul_bot_of_pos (EReal.coe_pos.2 hc)).symm
      | top => exact (EReal.mul_top_of_pos (EReal.coe_pos.2 hc)).symm
      | coe r =>
        change (((r - (f x₀).toReal) / p.2 : ℝ) : EReal) =
          (c : EReal) * (((r - (f x₀).toReal) / (c * p.2) : ℝ) : EReal)
        rw [← EReal.coe_mul]
        congr 1
        by_cases hp2 : p.2 = 0
        · simp [hp2]
        · field_simp [hc.ne', hp2]
    rw [rockafellarSubderiv_def, ite_eq_left hfin, rockafellarSubderiv_def, ite_eq_left hfin]
    calc Filter.liminf q (𝓝 (c • h) ×ˢ 𝓝[>] (0 : ℝ))
        = Filter.liminf (fun p : E × ℝ ↦ (c : EReal) * q (c⁻¹ • p.1, c * p.2))
            (𝓝 (c • h) ×ˢ 𝓝[>] (0 : ℝ)) := by simp_rw [← hq_eq]
      _ = (c : EReal) * Filter.liminf (fun p : E × ℝ ↦ q (c⁻¹ • p.1, c * p.2))
            (𝓝 (c • h) ×ˢ 𝓝[>] (0 : ℝ)) :=
          EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c)
      _ = (c : EReal) * Filter.liminf q (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) := by
          congr 1
          change Filter.limsInf (Filter.map q (Filter.map (fun p : E × ℝ ↦ (c⁻¹ • p.1, c * p.2))
            (𝓝 (c • h) ×ˢ 𝓝[>] (0 : ℝ)))) =
            Filter.limsInf (Filter.map q (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)))
          rw [map_scale_nhds_nhdsGT h hc]
  · rw [rockafellarSubderiv_def, ite_eq_right hfin, rockafellarSubderiv_def, ite_eq_right hfin,
      EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]

/-- When `f x₀` and `rockafellarSubderiv f x₀ 0` are finite, `rockafellarSubderiv f x₀ 0 = 0`. -/
theorem rockafellarSubderiv_zero_right {f : E → EReal} {x₀ : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤)
    (hzbot : rockafellarSubderiv f x₀ 0 ≠ ⊥) (hztop : rockafellarSubderiv f x₀ 0 ≠ ⊤) :
    rockafellarSubderiv f x₀ 0 = 0 := by
  have hfin : f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ := ⟨hbot, htop⟩
  have hscale : rockafellarSubderiv f x₀ ((2 : ℝ) • (0 : E)) =
      (2 : EReal) * rockafellarSubderiv f x₀ 0 :=
    rockafellarSubderiv_smul_of_pos f x₀ 0 zero_lt_two
  rw [smul_zero] at hscale
  let L : EReal :=
    Filter.liminf
      (fun p : E × ℝ ↦
        match f (x₀ + p.2 • p.1) with
        | ⊥ => ⊥
        | ⊤ => ⊤
        | (r : ℝ) => (((r - (f x₀).toReal) / p.2 : ℝ) : EReal))
      (𝓝 0 ×ˢ 𝓝[>] (0 : ℝ))
  have hiff : rockafellarSubderiv f x₀ 0 = L := by
    rw [rockafellarSubderiv_def, ite_eq_left hfin]
  have hcoez : ((L.toReal : ℝ) : EReal) = L :=
    EReal.coe_toReal (hiff ▸ hztop) (hiff ▸ hzbot)
  rw [hiff, ← hcoez] at hscale
  change ((L.toReal : ℝ) : EReal) = ((2 : ℝ) : EReal) * ((L.toReal : ℝ) : EReal) at hscale
  rw [← EReal.coe_mul, EReal.coe_eq_coe_iff] at hscale
  have hr : L.toReal = 0 := by linarith
  rw [hiff, ← hcoez, hr, EReal.coe_zero]

end ContinuousSMul

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lower-Lipschitz bound for Rockafellar's subderivative: if `⊥ < rockafellarSubderiv f x₀ 0`,
then there exists `L > 0` such that `-(L * ‖h‖) ≤ rockafellarSubderiv f x₀ h` for all
`h : E`. -/
theorem exists_pos_lowerBound_rockafellarSubderiv {f : E → EReal} {x₀ : E}
    (hgt : ⊥ < rockafellarSubderiv f x₀ 0) :
    ∃ L > (0 : ℝ), ∀ h : E, ((-(L * ‖h‖) : ℝ) : EReal) ≤ rockafellarSubderiv f x₀ h := by
  have ha : ∃ a : ℝ, a < 0 ∧ (a : EReal) < rockafellarSubderiv f x₀ 0 := by
    cases hz : rockafellarSubderiv f x₀ 0 with
    | bot => exact absurd hz hgt.ne'
    | top => exact ⟨-1, by norm_num, EReal.coe_lt_top _⟩
    | coe r =>
      refine ⟨min (-1) (r - 1), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
      exact EReal.coe_lt_coe_iff.2 ((min_le_right _ _).trans_lt (sub_one_lt r))
  obtain ⟨a, ha_neg, ha_lt⟩ := ha
  have hev := lowerSemicontinuous_rockafellarSubderiv f x₀ 0 (a : EReal) ha_lt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
  let L : ℝ := max 1 (-2 * a / δ)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨L, hL, fun h ↦ ?_⟩
  by_cases hh : 0 < ‖h‖
  · let c : ℝ := δ / (2 * ‖h‖)
    have hc : 0 < c := div_pos hδ (by positivity)
    have hch : c • h ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
      dsimp [c]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hh.ne']
      exact half_lt_self hδ
    have hsub : (a : EReal) < (c : EReal) * rockafellarSubderiv f x₀ h := by
      rw [← rockafellarSubderiv_smul_of_pos f x₀ h hc]
      exact hball hch
    have hc_inv : 0 < c⁻¹ := inv_pos.2 hc
    have hmul := mul_le_mul_of_nonneg_left hsub.le (EReal.coe_nonneg.2 hc_inv.le)
    rw [← EReal.coe_mul, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne',
      EReal.coe_one, one_mul] at hmul
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hmul
    have h2 : -2 * a / δ ≤ L := le_max_right _ _
    have hc_eq : c⁻¹ * a = -((-2 * a / δ) * ‖h‖) := by
      dsimp [c]; field_simp [hδ.ne', hh.ne']
    rw [hc_eq]
    nlinarith [norm_nonneg h]
  · have hh0 : ‖h‖ = 0 := le_antisymm (not_lt.1 hh) (norm_nonneg h)
    have hnonneg : (0 : EReal) ≤ rockafellarSubderiv f x₀ h := by
      by_contra! hlt_zero
      have hbd : ∀ r : ℝ, 0 < r → (a : EReal) < (r : EReal) * rockafellarSubderiv f x₀ h := by
        intro r hr
        rw [← rockafellarSubderiv_smul_of_pos f x₀ h hr]
        refine hball ?_
        rw [Metric.mem_ball, dist_zero_right, norm_smul, hh0, mul_zero]
        exact hδ
      cases hz : rockafellarSubderiv f x₀ h with
      | bot =>
        have h1 := hbd 1 zero_lt_one
        rw [hz, EReal.coe_one, one_mul] at h1
        exact not_lt_of_ge bot_le h1
      | top =>
        rw [hz] at hlt_zero
        exact not_lt_of_ge le_top hlt_zero
      | coe y =>
        have hy_lt : y < 0 := by
          have hlt' : (y : EReal) < (0 : ℝ) := by simpa [hz] using hlt_zero
          exact EReal.coe_lt_coe_iff.1 hlt'
        have hy_neg : 0 < -y := neg_pos.2 hy_lt
        let r : ℝ := (|a| + 1) / (-y)
        have hr : 0 < r := div_pos (by positivity) hy_neg
        have hbad := hbd r hr
        rw [hz, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hbad
        have hr_mul : r * y = -(|a| + 1) := by
          dsimp [r]; field_simp [hy_lt.ne]
        linarith [neg_abs_le a]
    simpa [hh0] using hnonneg

end Seminormed

end RockafellarSubderiv

/-! ### One-Sided Directional Derivatives and Clarke Regularity -/

section DirDerivAndRegularity

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `HasDirDerivAt f d x₀ h` states that `f : E → ℝ` has one-sided directional derivative
`d : ℝ` at `x₀` in direction `h`: `(f (x₀ + t • h) - f x₀) / t → d` along `𝓝[>] (0 : ℝ)`. -/
def HasDirDerivAt (f : E → ℝ) (d : ℝ) (x₀ h : E) : Prop :=
  Filter.Tendsto (fun t : ℝ ↦ (f (x₀ + t • h) - f x₀) / t) (𝓝[>] (0 : ℝ)) (𝓝 d)

/-- Definitional unfolding of `VariationalAnalysis.HasDirDerivAt`. -/
theorem hasDirDerivAt_def (f : E → ℝ) (d : ℝ) (x₀ h : E) :
    HasDirDerivAt f d x₀ h ↔
      Filter.Tendsto (fun t : ℝ ↦ (f (x₀ + t • h) - f x₀) / t) (𝓝[>] (0 : ℝ)) (𝓝 d) := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.HasDirDerivAt`. -/
@[simp, grind =] theorem hasDirDerivAt_iff {f : E → ℝ} {d : ℝ} {x₀ h : E} :
    HasDirDerivAt f d x₀ h ↔
      Filter.Tendsto (fun t : ℝ ↦ (f (x₀ + t • h) - f x₀) / t) (𝓝[>] (0 : ℝ)) (𝓝 d) := Iff.rfl

/-- The one-sided directional derivative `dirDeriv f x₀ h : ℝ` of `f : E → ℝ` at `x₀` in
direction `h`, defined as `Filter.limUnder (𝓝[>] 0)` of `(f (x₀ + t • h) - f x₀) / t`. -/
noncomputable def dirDeriv (f : E → ℝ) (x₀ h : E) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ (f (x₀ + t • h) - f x₀) / t)

/-- Definitional unfolding of `VariationalAnalysis.dirDeriv`. -/
theorem dirDeriv_def (f : E → ℝ) (x₀ h : E) :
    dirDeriv f x₀ h =
      Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ (f (x₀ + t • h) - f x₀) / t) := rfl

/-- If `HasDirDerivAt f d x₀ h`, then `dirDeriv f x₀ h = d`. -/
theorem HasDirDerivAt.dirDeriv_eq {f : E → ℝ} {d : ℝ} {x₀ h : E} (hf : HasDirDerivAt f d x₀ h) :
    dirDeriv f x₀ h = d :=
  hf.limUnder_eq

/-- Uniqueness of the one-sided directional derivative. -/
theorem HasDirDerivAt.unique {f : E → ℝ} {d₁ d₂ : ℝ} {x₀ h : E}
    (hf₁ : HasDirDerivAt f d₁ x₀ h) (hf₂ : HasDirDerivAt f d₂ x₀ h) : d₁ = d₂ :=
  tendsto_nhds_unique hf₁ hf₂

/-- Positive homogeneity of `HasDirDerivAt` in the direction argument for `0 < c`. -/
theorem HasDirDerivAt.smul_right_of_pos {f : E → ℝ} {d : ℝ} {x₀ h : E}
    (hf : HasDirDerivAt f d x₀ h) {c : ℝ} (hc : 0 < c) :
    HasDirDerivAt f (c * d) x₀ (c • h) := by
  rw [hasDirDerivAt_iff]
  have hfun : (fun t : ℝ ↦ (f (x₀ + t • (c • h)) - f x₀) / t) =
      fun t : ℝ ↦ c * ((f (x₀ + (c * t) • h) - f x₀) / (c * t)) := by
    ext t
    rw [smul_smul, mul_comm t c]
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [hc.ne', ht]
  rw [hfun]
  exact tendsto_const_nhds.mul (hf.comp (tendsto_mul_const_nhdsGT hc))

/-- Every function has directional derivative `0` in direction `0`. -/
theorem hasDirDerivAt_zero_right (f : E → ℝ) (x₀ : E) : HasDirDerivAt f 0 x₀ 0 := by
  rw [hasDirDerivAt_iff]
  simp only [smul_zero, add_zero, sub_self, zero_div]
  exact tendsto_const_nhds

end VectorSpace

section TopologicalDirDeriv

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Any existing finite directional derivative bounds `rockafellarSubderiv` from above. -/
theorem HasDirDerivAt.rockafellarSubderiv_le {f : E → ℝ} {d : ℝ} {x₀ h : E}
    (hf : HasDirDerivAt f d x₀ h) :
    rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ≤ (d : EReal) := by
  rw [rockafellarSubderiv_coe]
  have htend : Tendsto (fun t : ℝ ↦ (((f (x₀ + t • h) - f x₀) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (d : EReal)) :=
    (continuous_coe_real_ereal.tendsto d).comp hf
  have hcomp :
      Filter.liminf (fun p : E × ℝ ↦ (((f (x₀ + p.2 • p.1) - f x₀) / p.2 : ℝ) : EReal))
          (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) ≤
        Filter.liminf (fun t : ℝ ↦ (((f (x₀ + t • h) - f x₀) / t : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) :=
    liminf_le_liminf_comp_of_tendsto (tendsto_const_nhds.prodMk tendsto_id) _
  exact hcomp.trans_eq htend.liminf_eq

end TopologicalDirDeriv

section SeminormedDirDeriv

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `HasDirDerivAt f d x₀ h` is definitionally equivalent to
`VariationalAnalysis.HasRightDirDerivAt f x₀ h d`. -/
theorem hasDirDerivAt_iff_hasRightDirDerivAt {f : E → ℝ} {d : ℝ} {x₀ h : E} :
    HasDirDerivAt f d x₀ h ↔ HasRightDirDerivAt f x₀ h d := Iff.rfl

/-- Any existing finite directional derivative is at most `clarkeDirDeriv`. -/
theorem HasDirDerivAt.le_clarkeDirDeriv {f : E → ℝ} {d : ℝ} {x₀ h : E}
    (hf : HasDirDerivAt f d x₀ h) : (d : EReal) ≤ clarkeDirDeriv f x₀ h := by
  rw [clarkeDirDeriv_def]
  have htend : Tendsto (fun t : ℝ ↦ (((f (x₀ + t • h) - f x₀) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (d : EReal)) :=
    (continuous_coe_real_ereal.tendsto d).comp hf
  have hcomp :
      Filter.limsup (fun t : ℝ ↦ (((f (x₀ + t • h) - f x₀) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
        Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • h) - f p.1) / p.2 : ℝ) : EReal))
          (𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ)) :=
    limsup_comp_le_limsup_of_tendsto
      ((tendsto_const_nhds (x := x₀)).prodMk (tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) _))
      (fun p : E × ℝ ↦ (((f (p.1 + p.2 • h) - f p.1) / p.2 : ℝ) : EReal))
  exact htend.limsup_eq.symm.trans_le hcomp

/-- If `f` has finite directional derivative `d` at `x₀` in every direction `h` and
`clarkeDirDeriv f x₀ h = (d : EReal)`, then `IsClarkeRegularAt f x₀`. -/
theorem isClarkeRegularAt_of_forall_hasDirDerivAt_eq {f : E → ℝ} {x₀ : E}
    (hf : ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x₀ h ∧ clarkeDirDeriv f x₀ h = (d : EReal)) :
    IsClarkeRegularAt f x₀ := fun h ↦ by
  obtain ⟨d, hd, hcl⟩ := hf h
  rw [hcl]
  exact (continuous_coe_real_ereal.tendsto d).comp hd

/-- Under `IsLocallyLipschitzAt f x₀`, `IsClarkeRegularAt f x₀` holds iff in every direction `h`
there is a finite directional derivative `d : ℝ` with `clarkeDirDeriv f x₀ h = (d : EReal)`. -/
theorem isClarkeRegularAt_iff_of_isLocallyLipschitzAt {f : E → ℝ} {x₀ : E}
    (hlip : IsLocallyLipschitzAt f x₀) :
    IsClarkeRegularAt f x₀ ↔
      ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x₀ h ∧ clarkeDirDeriv f x₀ h = (d : EReal) := by
  obtain ⟨K, hK⟩ := hlip
  rw [isClarkeRegularAt_iff_hasRightDirDerivAt ⟨K, hK⟩]
  constructor
  · intro hreg h
    exact ⟨(clarkeDirDeriv f x₀ h).toReal, hreg h, (hK.coe_toReal_clarkeDirDeriv h).symm⟩
  · rintro hreg h
    obtain ⟨d, hd, hcl⟩ := hreg h
    rwa [hcl, EReal.toReal_coe]

/-- Under `IsClarkeRegularAt f x₀` and `IsLocallyLipschitzAt f x₀`, `f` has directional derivative
`dirDeriv f x₀ h` in every direction `h`. -/
theorem IsClarkeRegularAt.hasDirDerivAt {f : E → ℝ} {x₀ : E}
    (hf : IsClarkeRegularAt f x₀) (hlip : IsLocallyLipschitzAt f x₀) (h : E) :
    HasDirDerivAt f (dirDeriv f x₀ h) x₀ h := by
  obtain ⟨d, hd, _⟩ := (isClarkeRegularAt_iff_of_isLocallyLipschitzAt hlip).1 hf h
  rwa [hd.dirDeriv_eq]

/-- Under `IsClarkeRegularAt f x₀` and `IsLocallyLipschitzAt f x₀`,
`clarkeDirDeriv f x₀ h = (dirDeriv f x₀ h : EReal)` for every direction `h`. -/
theorem clarkeDirDeriv_eq_dirDeriv_of_isClarkeRegularAt {f : E → ℝ} {x₀ : E}
    (hf : IsClarkeRegularAt f x₀) (hlip : IsLocallyLipschitzAt f x₀) (h : E) :
    clarkeDirDeriv f x₀ h = (dirDeriv f x₀ h : EReal) := by
  obtain ⟨d, hd, heq⟩ := (isClarkeRegularAt_iff_of_isLocallyLipschitzAt hlip).1 hf h
  rwa [hd.dirDeriv_eq]

/-- A function with a Fréchet derivative `f'` at `x₀` has directional derivative `f' h` in
every direction `h`. -/
theorem hasDirDerivAt_of_hasFDerivAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E}
    (hf : HasFDerivAt f f' x₀) (h : E) : HasDirDerivAt f (f' h) x₀ h := by
  rw [hasDirDerivAt_iff, Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := δ / (‖h‖ + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hline : Tendsto (fun t : ℝ ↦ x₀ + t • h) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t • h) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hline.eventually (hf.isLittleO.bound hε),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hbd (ht : 0 < t)
  change ‖f (x₀ + t • h) - f x₀ - f' (x₀ + t • h - x₀)‖ ≤ ε * ‖x₀ + t • h - x₀‖ at hbd
  rw [add_sub_cancel_left, f'.map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg ht.le] at hbd
  rw [Real.dist_eq, show (f (x₀ + t • h) - f x₀) / t - f' h =
    (f (x₀ + t • h) - f x₀ - t * f' h) / t by field_simp [ht.ne'], abs_div, abs_of_pos ht]
  have hdiv : |f (x₀ + t • h) - f x₀ - t * f' h| / t ≤ ε * ‖h‖ :=
    (div_le_div_of_nonneg_right hbd ht.le).trans_eq (by field_simp [ht.ne'])
  refine hdiv.trans_lt ?_
  calc ε * ‖h‖ < ε * (‖h‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖h‖) hε
    _ = δ := by dsimp [ε]; field_simp

/-- Any function admitting a strict Fréchet derivative at `x₀` is Clarke regular at `x₀`. -/
theorem isClarkeRegularAt_of_hasStrictFDerivAt_seminormed {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E}
    (hf : HasStrictFDerivAt f f' x₀) : IsClarkeRegularAt f x₀ :=
  (hasStrongDerivAt_of_hasStrictFDerivAt hf).isClarkeRegularAt

end SeminormedDirDeriv

section ConvexRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Convex Clarke regularity**: a convex function `f : E → ℝ` on `E` that is locally Lipschitz
at `x₀` is Clarke regular at `x₀`. -/
theorem isClarkeRegularAt_of_convexOn_of_isLocallyLipschitzAt {f : E → ℝ} {x₀ : E}
    (hf : ConvexOn ℝ Set.univ f) (hlip : IsLocallyLipschitzAt f x₀) :
    IsClarkeRegularAt f x₀ :=
  isClarkeRegularAt_of_convexOn isOpen_univ (Set.mem_univ x₀) hf hlip

end ConvexRegularity

end DirDerivAndRegularity

/-! ### Joint Limit, Upper Semicontinuity, and the Rockafellar–Wets Regularity Criterion -/

section RockafellarWets

section SeminormedRW

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma isLocallyLipschitzAt_of_locallyLipschitzOn {O : Set E} {f : E → ℝ}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) {x : E} (hx : x ∈ O) :
    IsLocallyLipschitzAt f x := by
  obtain ⟨K, U, hU, hlip⟩ := hf hx
  rw [hO.nhdsWithin_eq hx] at hU
  exact ⟨(K : ℝ), isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨U, hU, hlip⟩⟩

omit [NormedSpace ℝ E] in
private lemma exists_lipschitzWithAt_ball_of_locallyLipschitzOn {O : Set E} {f : E → ℝ}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) {x : E} (hx : x ∈ O) :
    ∃ K : ℝ, ∃ R > (0 : ℝ), Metric.ball x R ⊆ O ∧
      IsLocallyLipschitzWithAt K f x ∧ ∀ y ∈ Metric.ball x R, ∀ z ∈ Metric.ball x R,
        |f y - f z| ≤ K * ‖y - z‖ := by
  obtain ⟨K, U, hU, hlip⟩ := hf hx
  rw [hO.nhdsWithin_eq hx] at hU
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hO.mem_nhds hx))
  have hK : ∀ y ∈ Metric.ball x R, ∀ z ∈ Metric.ball x R, |f y - f z| ≤ (K : ℝ) * ‖y - z‖ :=
    fun y hy z hz ↦ by
      have hdist := hlip.dist_le_mul y (hball hy).1 z (hball hz).1
      rwa [Real.dist_eq, dist_eq_norm] at hdist
  exact ⟨K, R, hR, hball.trans Set.inter_subset_right,
    ⟨K.coe_nonneg, Metric.ball x R, Metric.ball_mem_nhds x hR, hK⟩, hK⟩

/-- Joint upper semicontinuity of `(x, u) ↦ (clarkeDirDeriv f x u).toReal` on `O ×ˢ Set.univ` when
`O` is open and `f` is locally Lipschitz on `O`. -/
theorem upperSemicontinuousOn_toReal_clarkeDirDeriv {O : Set E} {f : E → ℝ}
    (hO : IsOpen O) (hLip : LocallyLipschitzOn O f) :
    UpperSemicontinuousOn (fun p : E × E ↦ (clarkeDirDeriv f p.1 p.2).toReal)
      (O ×ˢ Set.univ) := by
  intro p hp r hr
  rcases p with ⟨x, u⟩
  have hx : x ∈ O := hp.1
  obtain ⟨K, R, hR, hballO, hKx, hball_lip⟩ :=
    exists_lipschitzWithAt_ball_of_locallyLipschitzOn hO hLip hx
  have hK0 : 0 ≤ K := hKx.nonneg
  let r' : ℝ := ((clarkeDirDeriv f x u).toReal + r) / 2
  have hlt1 : (clarkeDirDeriv f x u).toReal < r' := by dsimp [r']; linarith
  have hlt2 : r' < r := by dsimp [r']; linarith
  have hcl_lt : clarkeDirDeriv f x u < (r' : EReal) := by
    rw [← hKx.coe_toReal_clarkeDirDeriv u, EReal.coe_lt_coe_iff]; exact hlt1
  rw [clarkeDirDeriv_def] at hcl_lt
  have hev := Filter.eventually_lt_of_limsup_lt hcl_lt
  rw [Filter.eventually_prod_iff] at hev
  rcases hev with ⟨P, hP, Q, hQ, hPQ⟩
  obtain ⟨δ, hδ, hPball⟩ := Metric.mem_nhds_iff.1 hP
  obtain ⟨η, hη, hQball⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1 hQ
  let δ₀ : ℝ := min δ (R / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (half_pos hR)
  let ε : ℝ := (r - r') / (2 * (K + 1))
  have hε : 0 < ε := div_pos (sub_pos.2 hlt2) (by positivity)
  have hKε : r' + K * ε < r := by
    have hmul : K * ε ≤ (r - r') / 2 := by
      dsimp [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hK0, sub_pos.2 hlt2]
    linarith
  refine nhdsWithin_le_nhds ?_
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hδ₀))
    (Metric.ball_mem_nhds u hε)] with q ⟨hw, hv⟩
  have hw_ball : q.1 ∈ Metric.ball x R :=
    Metric.ball_subset_ball (by dsimp [δ₀]; linarith [min_le_right δ (R / 2)]) hw
  have hwO : q.1 ∈ O := hballO hw_ball
  have hloc_w : IsLocallyLipschitzAt f q.1 := isLocallyLipschitzAt_of_locallyLipschitzOn hO hLip hwO
  obtain ⟨Kw, hKw⟩ := hloc_w
  have hquot_le : ∀ᶠ s : E × ℝ in 𝓝 q.1 ×ˢ 𝓝[>] (0 : ℝ),
      (((f (s.1 + s.2 • q.2) - f s.1) / s.2 : ℝ) : EReal) ≤ ((r' + K * ε : ℝ) : EReal) := by
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds q.1 (half_pos hδ₀))
      (Ioo_mem_nhdsGT (lt_min hη (div_pos hR (by positivity : 0 < 4 * (‖q.2‖ + ‖u‖ + 1)))))]
      with s ⟨hyw, ht₀, ht₁⟩
    have hy_δ₀ : s.1 ∈ Metric.ball x δ₀ := Metric.mem_ball.2 <| by
      linarith [dist_triangle s.1 q.1 x, Metric.mem_ball.1 hyw, Metric.mem_ball.1 hw]
    have ht_step : ∀ v : E, ‖v‖ ≤ ‖q.2‖ + ‖u‖ → s.1 + s.2 • v ∈ Metric.ball x R := fun v hv_le ↦ by
      rw [Metric.mem_ball, dist_eq_norm, show s.1 + s.2 • v - x = (s.1 - x) + s.2 • v by abel]
      have h1 : ‖s.1 - x‖ < R / 2 := by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy_δ₀).trans_le (min_le_right δ (R / 2))
      have h2 : ‖s.2 • v‖ < R / 4 := by
        rw [norm_smul, Real.norm_of_nonneg ht₀.le]
        have ht_bd : s.2 < R / (4 * (‖q.2‖ + ‖u‖ + 1)) := ht₁.trans_le (min_le_right _ _)
        calc s.2 * ‖v‖ ≤ s.2 * (‖q.2‖ + ‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
          _ < (R / (4 * (‖q.2‖ + ‖u‖ + 1))) * (‖q.2‖ + ‖u‖ + 1) :=
              mul_lt_mul_of_pos_right ht_bd (by positivity)
          _ = R / 4 := by field_simp
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hfirst : (f (s.1 + s.2 • u) - f s.1) / s.2 < r' := by
      have hsub_lt := hPQ (hPball (Metric.ball_subset_ball (min_le_left δ (R / 2)) hy_δ₀))
        (hQball ⟨ht₀, ht₁.trans_le (min_le_left _ _)⟩)
      exact EReal.coe_lt_coe_iff.1 hsub_lt
    have hsecond : |f (s.1 + s.2 • q.2) - f (s.1 + s.2 • u)| / s.2 ≤ K * ε := by
      have hdist := hball_lip _ (ht_step q.2 (by linarith [norm_nonneg u]))
        _ (ht_step u (by linarith [norm_nonneg q.2]))
      rw [show (s.1 + s.2 • q.2) - (s.1 + s.2 • u) = s.2 • (q.2 - u) by rw [smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg ht₀.le] at hdist
      have hv_norm : ‖q.2 - u‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      rw [div_le_iff₀ ht₀]
      calc |f (s.1 + s.2 • q.2) - f (s.1 + s.2 • u)| ≤ K * (s.2 * ‖q.2 - u‖) := hdist
        _ ≤ K * (s.2 * ε) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_norm.le ht₀.le) hKx.nonneg
        _ = K * ε * s.2 := by ring
    rw [EReal.coe_le_coe_iff]
    have hsplit : (f (s.1 + s.2 • q.2) - f s.1) / s.2 = (f (s.1 + s.2 • u) - f s.1) / s.2 +
        (f (s.1 + s.2 • q.2) - f (s.1 + s.2 • u)) / s.2 := by ring
    rw [hsplit]
    linarith [(div_le_div_of_nonneg_right (le_abs_self _) ht₀.le).trans hsecond]
  have hlimsup : clarkeDirDeriv f q.1 q.2 ≤ ((r' + K * ε : ℝ) : EReal) := by
    rw [clarkeDirDeriv_def]
    exact Filter.limsup_le_of_le (by isBoundedDefault) hquot_le
  rw [← hKw.coe_toReal_clarkeDirDeriv q.2, EReal.coe_le_coe_iff] at hlimsup
  exact hlimsup.trans_lt hKε

/-- Joint difference-quotient convergence under local Lipschitz continuity and directional
differentiability: if `IsLocallyLipschitzAt f x` and `HasDirDerivAt f d x h`, then
`(f (x + t • u) - f x) / t → d` along `𝓝 h ×ˢ 𝓝[>] (0 : ℝ)`. -/
theorem tendsto_dirDeriv_prod_of_hasDirDerivAt_of_isLocallyLipschitzAt
    {f : E → ℝ} {x h : E} {d : ℝ} (hlip : IsLocallyLipschitzAt f x)
    (hd : HasDirDerivAt f d x h) :
    Tendsto (fun p : E × ℝ ↦ (f (x + p.2 • p.1) - f x) / p.2)
      (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 d) := by
  obtain ⟨K, hK_nn, U, hU, hK⟩ := hlip
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min 1 (ε / (2 * (K + 1)))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  let t₀ : ℝ := r / (2 * (‖h‖ + 2))
  have ht₀ : 0 < t₀ := div_pos hr (by positivity)
  have hev_h : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |(f (x + t • h) - f x) / t - d| < ε / 2 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.1 hd (ε / 2) (half_pos hε))
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds h hη)
    (Filter.inter_mem (Ioo_mem_nhdsGT ht₀) hev_h)] with p ⟨hu, ⟨ht_pos, ht_lt⟩, hdt⟩
  have hu_norm : ‖p.1 - h‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have htu_mem : x + p.2 • p.1 ∈ U := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hnorm_u : ‖p.1‖ ≤ ‖h‖ + 1 := by
      have htri : ‖p.1‖ ≤ ‖p.1 - h‖ + ‖h‖ := by simpa using norm_add_le (p.1 - h) h
      linarith [hu_norm.trans_le (min_le_left _ _)]
    calc p.2 * ‖p.1‖ ≤ p.2 * (‖h‖ + 1) := mul_le_mul_of_nonneg_left hnorm_u ht_pos.le
      _ ≤ p.2 * (‖h‖ + 2) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      _ < t₀ * (‖h‖ + 2) := mul_lt_mul_of_pos_right ht_lt (by positivity)
      _ = r / 2 := by dsimp [t₀]; field_simp
      _ < r := half_lt_self hr
  have hth_mem : x + p.2 • h ∈ U := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    calc p.2 * ‖h‖ ≤ p.2 * (‖h‖ + 2) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      _ < t₀ * (‖h‖ + 2) := mul_lt_mul_of_pos_right ht_lt (by positivity)
      _ = r / 2 := by dsimp [t₀]; field_simp
      _ < r := half_lt_self hr
  have hdiff : |(f (x + p.2 • p.1) - f x) / p.2 - (f (x + p.2 • h) - f x) / p.2| < ε / 2 := by
    rw [show (f (x + p.2 • p.1) - f x) / p.2 - (f (x + p.2 • h) - f x) / p.2 =
        (f (x + p.2 • p.1) - f (x + p.2 • h)) / p.2 by ring,
      abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
    have hlip_bd := hK (x + p.2 • p.1) htu_mem (x + p.2 • h) hth_mem
    rw [show (x + p.2 • p.1) - (x + p.2 • h) = p.2 • (p.1 - h) by rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip_bd
    have hKη : K * ‖p.1 - h‖ < ε / 2 := by
      have h1 : K * ‖p.1 - h‖ ≤ K * η := mul_le_mul_of_nonneg_left hu_norm.le hK_nn
      have h2 : K * η ≤ K * (ε / (2 * (K + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hK_nn
      have h3 : K * (ε / (2 * (K + 1))) < ε / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [hε, hK_nn]
      exact (h1.trans h2).trans_lt h3
    calc |f (x + p.2 • p.1) - f (x + p.2 • h)| ≤ K * (p.2 * ‖p.1 - h‖) := hlip_bd
      _ = (K * ‖p.1 - h‖) * p.2 := by ring
      _ < (ε / 2) * p.2 := mul_lt_mul_of_pos_right hKη ht_pos
  rw [Real.dist_eq]
  calc |(f (x + p.2 • p.1) - f x) / p.2 - d|
      = |((f (x + p.2 • p.1) - f x) / p.2 - (f (x + p.2 • h) - f x) / p.2) +
          ((f (x + p.2 • h) - f x) / p.2 - d)| := by ring_nf
    _ ≤ |(f (x + p.2 • p.1) - f x) / p.2 - (f (x + p.2 • h) - f x) / p.2| +
          |(f (x + p.2 • h) - f x) / p.2 - d| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff hdt
    _ = ε := add_halves ε

/-- Under local Lipschitz continuity at `x` and existence of the directional derivative `d` in
direction `h`, `rockafellarSubderiv (fun z ↦ (f z : EReal)) x h = (d : EReal)`. -/
theorem rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt
    {f : E → ℝ} {x h : E} {d : ℝ} (hlip : IsLocallyLipschitzAt f x)
    (hd : HasDirDerivAt f d x h) :
    rockafellarSubderiv (fun z ↦ (f z : EReal)) x h = (dirDeriv f x h : EReal) := by
  rw [hd.dirDeriv_eq, rockafellarSubderiv_coe]
  exact ((continuous_coe_real_ereal.tendsto d).comp
    (tendsto_dirDeriv_prod_of_hasDirDerivAt_of_isLocallyLipschitzAt hlip hd)).liminf_eq

/-- Joint upper semicontinuity of `(x, h) ↦ dirDeriv f x h` on `O ×ˢ Set.univ` when `O` is open,
`f` is locally Lipschitz on `O`, and `f` is Clarke regular at every `x ∈ O`. -/
theorem upperSemicontinuousOn_dirDeriv_prod_of_isClarkeRegularAt {O : Set E} {f : E → ℝ}
    (hO : IsOpen O) (hLip : LocallyLipschitzOn O f) (hReg : ∀ x ∈ O, IsClarkeRegularAt f x) :
    UpperSemicontinuousOn (fun p : E × E ↦ dirDeriv f p.1 p.2) (O ×ˢ Set.univ) := by
  have husc := upperSemicontinuousOn_toReal_clarkeDirDeriv hO hLip
  intro p hp y hy
  have hEq : ∀ q : E × E, q ∈ O ×ˢ Set.univ →
      dirDeriv f q.1 q.2 = (clarkeDirDeriv f q.1 q.2).toReal := fun q hq ↦ by
    have hloc := isLocallyLipschitzAt_of_locallyLipschitzOn hO hLip hq.1
    rw [clarkeDirDeriv_eq_dirDeriv_of_isClarkeRegularAt (hReg q.1 hq.1) hloc q.2, EReal.toReal_coe]
  have hy' : (clarkeDirDeriv f p.1 p.2).toReal < y := by rwa [← hEq p hp]
  filter_upwards [husc p hp y hy', self_mem_nhdsWithin] with q hq1 hq2
  rwa [hEq q hq2]

/-- Bundled regularity consequences when `O` is open, `f` is locally Lipschitz on `O`, and `f` is
Clarke regular at every `x ∈ O`: joint upper semicontinuity of `dirDeriv`, joint difference-quotient
convergence, and equality `df(x; h) = f'(x; h) = f°(x; h)`. -/
theorem rockafellarWets_regularity_moreover {O : Set E} {f : E → ℝ}
    (hO : IsOpen O) (hLip : LocallyLipschitzOn O f) (hReg : ∀ x ∈ O, IsClarkeRegularAt f x) :
    UpperSemicontinuousOn (fun p : E × E ↦ dirDeriv f p.1 p.2) (O ×ˢ Set.univ) ∧
      ∀ x ∈ O, ∀ h : E,
        Tendsto (fun p : E × ℝ ↦ (f (x + p.2 • p.1) - f x) / p.2)
          (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (dirDeriv f x h)) ∧
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x h = (dirDeriv f x h : EReal) ∧
          clarkeDirDeriv f x h = (dirDeriv f x h : EReal) := by
  refine ⟨upperSemicontinuousOn_dirDeriv_prod_of_isClarkeRegularAt hO hLip hReg, fun x hx h ↦ ?_⟩
  have hloc : IsLocallyLipschitzAt f x := isLocallyLipschitzAt_of_locallyLipschitzOn hO hLip hx
  have hd : HasDirDerivAt f (dirDeriv f x h) x h := (hReg x hx).hasDirDerivAt hloc h
  exact ⟨tendsto_dirDeriv_prod_of_hasDirDerivAt_of_isLocallyLipschitzAt hloc hd,
    rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt hloc hd,
    clarkeDirDeriv_eq_dirDeriv_of_isClarkeRegularAt (hReg x hx) hloc h⟩

end SeminormedRW

section FiniteDimRW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivWithinAt_Ioi_of_hasDirDerivAt {f : E → ℝ} {x h : E} {s d : ℝ}
    (hd : HasDirDerivAt f d (x + s • h) h) :
    HasDerivWithinAt (fun t : ℝ ↦ f (x + t • h)) d (Set.Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (fun hmem : s ∈ Set.Ioi s ↦ lt_irrefl s hmem)]
  have hshift : Tendsto (fun y : ℝ ↦ y - s) (𝓝[>] s) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun y : ℝ ↦ y - s) s := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : s < y)
      exact sub_pos.2 hy
  refine (hd.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : s < y)
  dsimp only [Function.comp_apply]
  rw [slope_def_field, add_assoc, ← add_smul, add_sub_cancel]

private lemma continuousWithinAt_Iic_of_hasDirDerivAt_neg {f : E → ℝ} {x h : E} {s d : ℝ}
    (hd : HasDirDerivAt f d (x + s • h) (-h)) :
    ContinuousWithinAt (fun t : ℝ ↦ f (x + t • h)) (Set.Iic s) s := by
  have hzero : Tendsto (fun t : ℝ ↦ t * ((f ((x + s • h) + t • (-h)) - f (x + s • h)) / t))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 * d)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul hd
  rw [zero_mul] at hzero
  have hval : Tendsto (fun t : ℝ ↦ f (x + (s - t) • h)) (𝓝[>] (0 : ℝ)) (𝓝 (f (x + s • h))) := by
    have hadd := hzero.add_const (f (x + s • h))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [add_assoc, smul_neg, ← neg_smul, ← add_smul, ← sub_eq_add_neg,
      mul_div_cancel₀ _ ht.ne', sub_add_cancel]
  have hshift : Tendsto (fun y : ℝ ↦ s - y) (𝓝[<] s) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun y : ℝ ↦ s - y) s := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y < s)
      exact sub_pos.2 hy
  have hIio : ContinuousWithinAt (fun t : ℝ ↦ f (x + t • h)) (Set.Iio s) s := by
    rw [ContinuousWithinAt]
    refine (hval.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    dsimp only [Function.comp_apply]
    rw [sub_sub_cancel]
  exact continuousWithinAt_Iio_iff_Iic.1 hIio

private lemma continuousOn_line_of_forall_hasDirDerivAt {O : Set E} {f : E → ℝ}
    (hEx : ∀ x ∈ O, ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x h)
    {x h : E} {a b : ℝ} (hseg : ∀ s ∈ Set.Icc a b, x + s • h ∈ O) :
    ContinuousOn (fun t : ℝ ↦ f (x + t • h)) (Set.Icc a b) := by
  intro s hs
  obtain ⟨dp, hdp⟩ := hEx (x + s • h) (hseg s hs) h
  obtain ⟨dn, hdn⟩ := hEx (x + s • h) (hseg s hs) (-h)
  have hIoi : ContinuousWithinAt (fun t : ℝ ↦ f (x + t • h)) (Set.Ioi s) s :=
    (hasDerivWithinAt_Ioi_of_hasDirDerivAt hdp).continuousWithinAt
  have hIci : ContinuousWithinAt (fun t : ℝ ↦ f (x + t • h)) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 hIoi
  have hIic : ContinuousWithinAt (fun t : ℝ ↦ f (x + t • h)) (Set.Iic s) s :=
    continuousWithinAt_Iic_of_hasDirDerivAt_neg hdn
  have hAt : ContinuousAt (fun t : ℝ ↦ f (x + t • h)) s := by
    rw [← continuousWithinAt_univ]
    have hU := hIic.union hIci
    rwa [Set.Iic_union_Ici] at hU
  exact hAt.continuousWithinAt

private lemma le_of_continuousOn_of_hasDerivWithinAt_Ioi_nonpos {φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hφ : ContinuousOn φ (Set.Icc a b))
    (hd : ∀ s ∈ Set.Icc a b, ∃ d : ℝ, d ≤ 0 ∧ HasDerivWithinAt φ d (Set.Ioi s) s) :
    φ b ≤ φ a := by
  by_contra! hlt
  have hab_lt : a < b := lt_of_le_of_ne hab fun h ↦ by subst h; linarith
  let ε : ℝ := (φ b - φ a) / (2 * (b - a))
  have hε : 0 < ε := div_pos (sub_pos.2 hlt) (mul_pos zero_lt_two (sub_pos.2 hab_lt))
  let ψ : ℝ → ℝ := fun t ↦ φ t - ε * (t - a)
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) :=
    hφ.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hψa : ψ a = φ a := by simp [ψ]
  have hψb : ψ a < ψ b := by
    have hmul : ε * (b - a) = (φ b - φ a) / 2 := by
      have hsub : b - a ≠ 0 := sub_ne_zero.2 hab_lt.ne'
      dsimp [ε]; field_simp [hsub]
    dsimp only [ψ]
    linarith
  let S : Set ℝ := Set.Icc a b ∩ ψ ⁻¹' Set.Iic (ψ a)
  have haS : a ∈ S := ⟨Set.left_mem_Icc.2 hab, le_rfl⟩
  have hbdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  have hclosed : IsClosed S := hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let c : ℝ := sSup S
  have hcS : c ∈ S := hclosed.csSup_mem ⟨a, haS⟩ hbdd
  have hcb : c < b := lt_of_le_of_ne hcS.1.2 fun heq ↦ not_le_of_gt hψb (heq ▸ hcS.2)
  have hgt : ∀ t ∈ Set.Ioc c b, ψ a < ψ t := fun t ⟨hct, htb⟩ ↦ by
    by_contra! hle
    exact not_le_of_gt hct (le_csSup hbdd ⟨⟨hcS.1.1.trans hct.le, htb⟩, hle⟩)
  obtain ⟨d, hd_le, hφd⟩ := hd c hcS.1
  have hlin : HasDerivWithinAt (fun t : ℝ ↦ ε * (t - a)) ε (Set.Ioi c) c := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) * ε) (1 * ε) c :=
      ((hasDerivAt_id c).sub_const a).mul_const ε
    simpa only [mul_comm, one_mul] using h1.hasDerivWithinAt
  have hψd : HasDerivWithinAt ψ (d - ε) (Set.Ioi c) c := HasDerivWithinAt.sub hφd hlin
  have hslope_tend := (hasDerivWithinAt_iff_tendsto_slope'
    (fun hmem : c ∈ Set.Ioi c ↦ lt_irrefl c hmem)).1 hψd
  have hslope_nonneg : ∀ᶠ t in 𝓝[>] c, 0 ≤ slope ψ c t := by
    filter_upwards [Ioc_mem_nhdsGT hcb] with t ht
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hcS.2.trans (hgt t ht).le)) (sub_nonneg.2 ht.1.le)
  have hnonneg : 0 ≤ d - ε := ge_of_tendsto hslope_tend hslope_nonneg
  linarith

private lemma line_sub_le_mul_of_dirDeriv_le {O : Set E} {f : E → ℝ}
    (hEx : ∀ x ∈ O, ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x h)
    {x h : E} {a b M : ℝ} (hab : a ≤ b)
    (hseg : ∀ s ∈ Set.Icc a b, x + s • h ∈ O)
    (hbd : ∀ s ∈ Set.Icc a b, dirDeriv f (x + s • h) h ≤ M) :
    f (x + b • h) - f (x + a • h) ≤ M * (b - a) := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • h)
  let φ : ℝ → ℝ := fun t ↦ g t - M * t
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    (continuousOn_line_of_forall_hasDirDerivAt hEx hseg).sub
      (continuousOn_const.mul continuousOn_id)
  have hφ_le := le_of_continuousOn_of_hasDerivWithinAt_Ioi_nonpos hab hφ_cont fun s hs ↦ by
    obtain ⟨d, hd⟩ := hEx (x + s • h) (hseg s hs) h
    have hg_deriv : HasDerivWithinAt g d (Set.Ioi s) s := hasDerivWithinAt_Ioi_of_hasDirDerivAt hd
    have hM_deriv : HasDerivWithinAt (fun t : ℝ ↦ M * t) M (Set.Ioi s) s :=
      (hasDerivAt_const_mul M).hasDerivWithinAt
    refine ⟨d - M, ?_, HasDerivWithinAt.sub hg_deriv hM_deriv⟩
    have hd_eq : d = dirDeriv f (x + s • h) h := hd.dirDeriv_eq.symm
    linarith [hbd s hs]
  dsimp only [φ, g] at hφ_le
  linarith

private lemma abs_line_sub_le_of_compact_cube {O Q : Set E} {f : E → ℝ}
    (hEx : ∀ x ∈ O, ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x h)
    (hQO : Q ⊆ O) (hQ_conv : Convex ℝ Q)
    {v : E} {M : ℝ}
    (hbd_pos : ∀ y ∈ Q, dirDeriv f y v ≤ M)
    (hbd_neg : ∀ y ∈ Q, dirDeriv f y (-v) ≤ M)
    {y : E} {c : ℝ} (hy : y ∈ Q) (hyc : y + c • v ∈ Q) :
    |f (y + c • v) - f y| ≤ M * |c| := by
  have hseg_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + (t * c) • v ∈ Q := fun t ht ↦ by
    have hcomb : (1 - t) • y + t • (y + c • v) = y + (t * c) • v := by
      rw [smul_add, sub_smul, one_smul, smul_smul]; abel
    exact hcomb ▸ hQ_conv hy hyc (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    have hQ_pos : ∀ s ∈ Set.Icc (0 : ℝ) c, y + s • v ∈ Q := fun s hs ↦ by
      rcases hc.eq_or_lt with rfl | hc_pos
      · have hs0 : s = 0 := le_antisymm hs.2 hs.1
        simpa [hs0] using hy
      · have ht : s / c ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hs.1 hc_pos.le, (div_le_one hc_pos).2 hs.2⟩
        simpa [div_mul_cancel₀ s hc_pos.ne'] using hseg_unit (s / c) ht
    have h1 := line_sub_le_mul_of_dirDeriv_le hEx hc (fun s hs ↦ hQO (hQ_pos s hs))
      (fun s hs ↦ hbd_pos _ (hQ_pos s hs))
    have hQ_rev : ∀ s ∈ Set.Icc (0 : ℝ) c, (y + c • v) + s • (-v) ∈ Q := fun s hs ↦ by
      rw [show (y + c • v) + s • (-v) = y + (c - s) • v by
        rw [add_assoc, smul_neg, sub_smul]; abel]
      exact hQ_pos (c - s) ⟨sub_nonneg.2 hs.2, sub_le_self c hs.1⟩
    have h2 := line_sub_le_mul_of_dirDeriv_le hEx hc (fun s hs ↦ hQO (hQ_rev s hs))
      (fun s hs ↦ hbd_neg _ (hQ_rev s hs))
    rw [zero_smul, add_zero] at h1
    rw [zero_smul, add_zero, show (y + c • v) + c • (-v) = y by
      rw [add_assoc, smul_neg, add_neg_cancel, add_zero]] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hnc : 0 ≤ -c := neg_nonneg.2 hc
    rw [abs_of_nonpos hc]
    have hQ_neg : ∀ s ∈ Set.Icc (0 : ℝ) (-c), y + s • (-v) ∈ Q := fun s hs ↦ by
      rcases hnc.eq_or_lt with h0 | hnc_pos
      · have hcz : c = 0 := neg_eq_zero.1 h0.symm
        subst hcz
        simp only [neg_zero] at hs
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        simpa [hs0] using hy
      · have ht : s / (-c) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hs.1 hnc_pos.le, (div_le_one hnc_pos).2 hs.2⟩
        have hmem := hseg_unit (s / (-c)) ht
        have hc_ne : c ≠ 0 := neg_ne_zero.1 hnc_pos.ne'
        have hsc : (s / -c) * c = -s := by field_simp [hc_ne]
        rwa [hsc, neg_smul, ← smul_neg] at hmem
    have hQ_pos2 : ∀ s ∈ Set.Icc (0 : ℝ) (-c), (y + c • v) + s • v ∈ Q := fun s hs ↦ by
      have hmem := hQ_neg (-c - s) ⟨sub_nonneg.2 hs.2, sub_le_self (-c) hs.1⟩
      rwa [show y + (-c - s) • (-v) = (y + c • v) + s • v by
        rw [smul_neg, sub_smul, neg_smul, neg_sub, add_assoc]; abel] at hmem
    have h1 := line_sub_le_mul_of_dirDeriv_le hEx hnc (fun s hs ↦ hQO (hQ_neg s hs))
      (fun s hs ↦ hbd_neg _ (hQ_neg s hs))
    have h2 := line_sub_le_mul_of_dirDeriv_le hEx hnc (fun s hs ↦ hQO (hQ_pos2 s hs))
      (fun s hs ↦ hbd_pos _ (hQ_pos2 s hs))
    rw [zero_smul, add_zero, smul_neg, neg_smul, neg_neg] at h1
    rw [zero_smul, add_zero, show (y + c • v) + (-c) • v = y by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma locallyLipschitzOn_of_dirDeriv_usc [FiniteDimensional ℝ E]
    {O : Set E} {f : E → ℝ} (hO : IsOpen O)
    (hEx : ∀ x ∈ O, ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x h)
    (hUsc : ∀ h : E, UpperSemicontinuousOn (fun x ↦ dirDeriv f x h) O) :
    LocallyLipschitzOn O f := by
  intro x₀ hx₀
  let d : ℕ := Module.finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := b.equivFunL
  let u₀ : Fin d → ℝ := e x₀
  have hpre : e.symm ⁻¹' O ∈ 𝓝 u₀ := by
    have hcont : ContinuousAt e.symm u₀ := e.symm.continuous.continuousAt
    refine hcont.preimage_mem_nhds ?_
    simpa [u₀] using hO.mem_nhds hx₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hpre
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  let B : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (u₀ i - δ) (u₀ i + δ)
  let Q : Set E := e.symm '' B
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQ_compact : IsCompact Q := hB_compact.image e.symm.continuous
  have hB_conv : Convex ℝ B := convex_pi fun _ _ ↦ convex_Icc _ _
  have hQ_conv : Convex ℝ Q := hB_conv.linear_image (e.symm : (Fin d → ℝ) →ₗ[ℝ] E)
  have hu₀_B : u₀ ∈ B := fun i _ ↦ ⟨sub_le_self _ hδ.le, le_add_of_nonneg_right hδ.le⟩
  have hx₀_Q : x₀ ∈ Q := ⟨u₀, hu₀_B, e.symm_apply_apply x₀⟩
  have hQO : Q ⊆ O := by
    rintro y ⟨u, huB, rfl⟩
    refine hball (Metric.mem_ball.2 ?_)
    have hle : dist u u₀ ≤ δ := (dist_pi_le_iff hδ.le).2 fun i ↦ by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(huB i (Set.mem_univ i)).1], by linarith [(huB i (Set.mem_univ i)).2]⟩
    exact hle.trans_lt (half_lt_self hr)
  have hQ_nhds : Q ∈ 𝓝 x₀ := by
    have hsub : e ⁻¹' Metric.ball u₀ δ ⊆ Q := fun y hy ↦ by
      refine ⟨e y, fun i _ ↦ ?_, e.symm_apply_apply y⟩
      have hdist : dist (e y i) (u₀ i) < δ :=
        (dist_le_pi_dist (e y) u₀ i).trans_lt (Metric.mem_ball.1 hy)
      rw [Real.dist_eq, abs_lt] at hdist
      exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
    exact Filter.mem_of_superset
      (e.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds u₀ hδ)) hsub
  have hM_exists : ∀ i : Fin d, ∃ M : ℝ, 0 ≤ M ∧
      (∀ y ∈ Q, dirDeriv f y (b i) ≤ M) ∧ (∀ y ∈ Q, dirDeriv f y (-b i) ≤ M) := fun i ↦ by
    obtain ⟨p, -, hp⟩ := ((hUsc (b i)).mono hQO).exists_isMaxOn ⟨x₀, hx₀_Q⟩ hQ_compact
    obtain ⟨q, -, hq⟩ := ((hUsc (-b i)).mono hQO).exists_isMaxOn ⟨x₀, hx₀_Q⟩ hQ_compact
    refine ⟨max 0 (max (dirDeriv f p (b i)) (dirDeriv f q (-b i))), le_max_left _ _,
      fun y hy ↦ (hp hy).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun y hy ↦ (hq hy).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  choose M hM_nonneg hM_pos hM_neg using hM_exists
  let Kreal : ℝ := (∑ i : Fin d, M i) * ‖(e : E →L[ℝ] (Fin d → ℝ))‖
  have hK_nonneg : 0 ≤ Kreal :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ hM_nonneg i) (norm_nonneg _)
  refine ⟨Kreal.toNNReal, Q, nhdsWithin_le_nhds hQ_nhds, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z hz y hy
  rw [Real.coe_toNNReal Kreal hK_nonneg, Real.dist_eq, dist_eq_norm]
  obtain ⟨u, huB, rfl⟩ := hy
  obtain ⟨v, hvB, rfl⟩ := hz
  let w : ℕ → Fin d → ℝ := fun k j ↦ if j.val < k then v j else u j
  have hwB : ∀ k, w k ∈ B := fun k j hj ↦ by
    dsimp only [w]
    split_ifs
    · exact hvB j hj
    · exact huB j hj
  have hw0 : w 0 = u := by ext j; simp [w]
  have hwd : w d = v := by ext j; simp [w, j.isLt]
  have hw_step : ∀ (k : ℕ) (hk : k < d),
      e.symm (w (k + 1)) = e.symm (w k) + (v ⟨k, hk⟩ - u ⟨k, hk⟩) • b ⟨k, hk⟩ := by
    intro k hk
    let k' : Fin d := ⟨k, hk⟩
    have hw_diff : w (k + 1) = w k + (v k' - u k') • Pi.single k' (1 : ℝ) := by
      ext j
      dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = k'
      · subst hj
        have hlt1 : k'.val < k + 1 := Nat.lt_succ_self _
        have hlt0 : ¬ k'.val < k := lt_irrefl _
        rw [ite_eq_left hlt1, ite_eq_right hlt0, Pi.single_eq_same, mul_one]; ring
      · have hne_val : j.val ≠ k := fun heq ↦ hj (Fin.ext heq)
        have hiff : j.val < k + 1 ↔ j.val < k := by omega
        simp [hj, hiff]
    have hb_single : e.symm (Pi.single k' (1 : ℝ)) = b k' := by
      apply e.injective
      rw [e.apply_symm_apply]
      ext j
      change (Pi.single k' (1 : ℝ) : Fin d → ℝ) j = b.equivFun (b k') j
      rw [Module.Basis.equivFun_self, Pi.single_apply]
      simp [eq_comm]
    rw [hw_diff, map_add, map_smul, hb_single]
  have htel : f (e.symm v) - f (e.symm u) =
      ∑ k ∈ Finset.range d, (f (e.symm (w (k + 1))) - f (e.symm (w k))) := by
    have hsum := Finset.sum_range_sub (fun k ↦ f (e.symm (w k))) d
    rw [hw0, hwd] at hsum
    exact hsum.symm
  have hstep_bd : ∀ (k : ℕ) (hk : k < d),
      |f (e.symm (w (k + 1))) - f (e.symm (w k))| ≤
        M ⟨k, hk⟩ * |v ⟨k, hk⟩ - u ⟨k, hk⟩| := fun k hk ↦ by
    rw [hw_step k hk]
    refine abs_line_sub_le_of_compact_cube hEx hQO hQ_conv
      (hM_pos _) (hM_neg _) ⟨w k, hwB k, rfl⟩ ?_
    rw [← hw_step k hk]
    exact ⟨w (k + 1), hwB (k + 1), rfl⟩
  calc |f (e.symm v) - f (e.symm u)|
      = |∑ k ∈ Finset.range d, (f (e.symm (w (k + 1))) - f (e.symm (w k)))| := by rw [htel]
    _ ≤ ∑ k ∈ Finset.range d, |f (e.symm (w (k + 1))) - f (e.symm (w k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range d,
          (if hk : k < d then M ⟨k, hk⟩ * |v ⟨k, hk⟩ - u ⟨k, hk⟩| else 0) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' : k < d := Finset.mem_range.1 hk
        simpa [hk'] using hstep_bd k hk'
    _ = ∑ i : Fin d, M i * |v i - u i| := by
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt]
    _ ≤ ∑ i : Fin d, M i * ‖v - u‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hM_nonneg i)
        simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - u) i
    _ = (∑ i : Fin d, M i) * ‖e (e.symm v - e.symm u)‖ := by
        rw [← Finset.sum_mul, map_sub, e.apply_symm_apply, e.apply_symm_apply]
    _ ≤ Kreal * ‖e.symm v - e.symm u‖ := by
        dsimp [Kreal]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((e : E →L[ℝ] (Fin d → ℝ)).le_opNorm _)
          (Finset.sum_nonneg fun i _ ↦ hM_nonneg i)

/-- **Rockafellar–Wets regularity criterion**: on an open subset `O` of a finite-dimensional real
normed space `E`, `f : E → ℝ` is locally Lipschitz on `O` and Clarke regular at every `x ∈ O` if
and only if for every `x ∈ O` and `h : E`, the directional derivative exists as a finite real number
and `x ↦ dirDeriv f x h` is upper semicontinuous on `O` for each fixed `h : E`. -/
theorem rockafellarWets_regularity_iff [FiniteDimensional ℝ E] {O : Set E} {f : E → ℝ}
    (hO : IsOpen O) :
    (LocallyLipschitzOn O f ∧ ∀ x ∈ O, IsClarkeRegularAt f x) ↔
      (∀ x ∈ O, ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x h) ∧
        (∀ h : E, UpperSemicontinuousOn (fun x ↦ dirDeriv f x h) O) := by
  constructor
  · rintro ⟨hLip, hReg⟩
    refine ⟨fun x hx h ↦ ⟨dirDeriv f x h,
      (hReg x hx).hasDirDerivAt (isLocallyLipschitzAt_of_locallyLipschitzOn hO hLip hx) h⟩,
      fun h ↦ ?_⟩
    have husc := upperSemicontinuousOn_dirDeriv_prod_of_isClarkeRegularAt hO hLip hReg
    intro x hx y hy
    have hcont : ContinuousWithinAt (fun z : E ↦ (z, h)) O x :=
      (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
    exact (husc (x, h) ⟨hx, Set.mem_univ h⟩ y hy).filter_mono
      (hcont.tendsto_nhdsWithin (t := O ×ˢ Set.univ) fun z hz ↦ ⟨hz, Set.mem_univ h⟩)
  · rintro ⟨hEx, hUsc⟩
    have hLip : LocallyLipschitzOn O f := locallyLipschitzOn_of_dirDeriv_usc hO hEx hUsc
    refine ⟨hLip, fun x hx h ↦ ?_⟩
    obtain ⟨d, hd⟩ := hEx x hx h
    have hcl_eq : clarkeDirDeriv f x h = (d : EReal) := by
      refine le_antisymm ?_ hd.le_clarkeDirDeriv
      have hloc : IsLocallyLipschitzAt f x := isLocallyLipschitzAt_of_locallyLipschitzOn hO hLip hx
      obtain ⟨K, hK⟩ := hloc
      rw [← hK.coe_toReal_clarkeDirDeriv h, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev_usc : ∀ᶠ y in 𝓝[O] x, dirDeriv f y h < dirDeriv f x h + ε :=
        (hUsc h x hx) (dirDeriv f x h + ε) (lt_add_of_pos_right _ hε)
      rw [hO.nhdsWithin_eq hx] at hev_usc
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hO.mem_nhds hx) hev_usc)
      have hle_quot : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
          ((f (p.1 + p.2 • h) - f p.1) / p.2 : ℝ) ≤ dirDeriv f x h + ε := by
        filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hδ))
          (Ioo_mem_nhdsGT (div_pos hδ (by positivity : 0 < 2 * (‖h‖ + 1))))] with p ⟨hy, ht₀, ht₁⟩
        have hseg : ∀ s ∈ Set.Icc (0 : ℝ) p.2, p.1 + s • h ∈ Metric.ball x δ := fun s hs ↦ by
          rw [Metric.mem_ball, dist_eq_norm, show p.1 + s • h - x = (p.1 - x) + s • h by abel]
          have hy' : ‖p.1 - x‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          have hsh : ‖s • h‖ < δ / 2 := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]
            calc s * ‖h‖ ≤ p.2 * ‖h‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg h)
              _ ≤ p.2 * (‖h‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
              _ < (δ / (2 * (‖h‖ + 1))) * (‖h‖ + 1) := mul_lt_mul_of_pos_right ht₁ (by positivity)
              _ = δ / 2 := by field_simp
          exact (norm_add_le _ _).trans_lt ((add_lt_add hy' hsh).trans_eq (add_halves δ))
        have hline := line_sub_le_mul_of_dirDeriv_le hEx ht₀.le
          (fun s hs ↦ (hball (hseg s hs)).1)
          (fun s hs ↦ (hball (hseg s hs)).2.le)
        rw [zero_smul, add_zero, sub_zero] at hline
        exact (div_le_iff₀ ht₀).2 hline
      have hcl_le : clarkeDirDeriv f x h ≤ ((dirDeriv f x h + ε : ℝ) : EReal) := by
        rw [clarkeDirDeriv_def]
        refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
        exact hle_quot.mono fun _ hp ↦ EReal.coe_le_coe_iff.2 hp
      rw [← hK.coe_toReal_clarkeDirDeriv h, EReal.coe_le_coe_iff, hd.dirDeriv_eq] at hcl_le
      exact hcl_le
    rw [hcl_eq]
    exact (continuous_coe_real_ereal.tendsto d).comp hd

/-- Full Rockafellar–Wets consequences derived directly from the upper-semicontinuous directional
derivative hypothesis on an open set `O` in a finite-dimensional real normed space. -/
theorem rockafellarWets_regularity_moreover_of_upperSemicontinuousOn [FiniteDimensional ℝ E]
    {O : Set E} {f : E → ℝ} (hO : IsOpen O)
    (hEx : ∀ x ∈ O, ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x h)
    (hUsc : ∀ h : E, UpperSemicontinuousOn (fun x ↦ dirDeriv f x h) O) :
    UpperSemicontinuousOn (fun p : E × E ↦ dirDeriv f p.1 p.2) (O ×ˢ Set.univ) ∧
      ∀ x ∈ O, ∀ h : E,
        Tendsto (fun p : E × ℝ ↦ (f (x + p.2 • p.1) - f x) / p.2)
          (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (dirDeriv f x h)) ∧
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x h = (dirDeriv f x h : EReal) ∧
          clarkeDirDeriv f x h = (dirDeriv f x h : EReal) := by
  have hLHS := (rockafellarWets_regularity_iff hO).2 ⟨hEx, hUsc⟩
  exact rockafellarWets_regularity_moreover hO hLHS.1 hLHS.2

end FiniteDimRW

end RockafellarWets

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- At `0`, `t ↦ |t|` has directional derivative `|h|` in every direction `h : ℝ`. -/
theorem hasDirDerivAt_abs_zero (h : ℝ) : HasDirDerivAt abs |h| 0 h := by
  rw [hasDirDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, abs_zero, sub_zero, smul_eq_mul, abs_mul, abs_of_pos ht,
    mul_div_cancel_left₀ _ ht.ne']

/-- Exact directional derivative of `t ↦ |t|` at `0`: `dirDeriv abs 0 h = |h|`. -/
theorem dirDeriv_abs_zero (h : ℝ) : dirDeriv abs 0 h = |h| :=
  (hasDirDerivAt_abs_zero h).dirDeriv_eq

/-- Exact Rockafellar subderivative of `t ↦ |t|` at `0`: `rockafellarSubderiv = |h|`. -/
theorem rockafellarSubderiv_abs_zero (h : ℝ) :
    rockafellarSubderiv (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) 0 h = ((|h| : ℝ) : EReal) := by
  have hlip : IsLocallyLipschitzAt (abs : ℝ → ℝ) 0 := by
    simpa [Real.norm_eq_abs] using (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt
  exact (rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt hlip
    (hasDirDerivAt_abs_zero h)).trans (by rw [dirDeriv_abs_zero])

/-- `t ↦ |t|` is Clarke regular at `0` (via convexity and local Lipschitz continuity). -/
theorem isClarkeRegularAt_norm_real_zero : IsClarkeRegularAt abs (0 : ℝ) := by
  have hconv : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
  have hlip : IsLocallyLipschitzAt (abs : ℝ → ℝ) 0 := by
    simpa [Real.norm_eq_abs] using (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt
  exact isClarkeRegularAt_of_convexOn_of_isLocallyLipschitzAt hconv hlip

/-- Smooth witness: `t ↦ t ^ 2` has directional derivative `2 * x * h` everywhere on `ℝ`. -/
theorem hasDirDerivAt_sq (x h : ℝ) : HasDirDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x * h) x h := by
  have hd := (hasDerivAt_pow 2 x).hasFDerivAt
  simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc, mul_comm] using
    hasDirDerivAt_of_hasFDerivAt hd h

/-- Exact directional derivative of `t ↦ t ^ 2`: `dirDeriv (· ^ 2) x h = 2 * x * h`. -/
theorem dirDeriv_sq (x h : ℝ) : dirDeriv (fun t : ℝ ↦ t ^ 2) x h = 2 * x * h :=
  (hasDirDerivAt_sq x h).dirDeriv_eq

/-- Exact Rockafellar subderivative of `t ↦ t ^ 2`: `rockafellarSubderiv = 2 * x * h`. -/
theorem rockafellarSubderiv_sq (x h : ℝ) :
    rockafellarSubderiv (fun t : ℝ ↦ ((t ^ 2 : ℝ) : EReal)) x h = ((2 * x * h : ℝ) : EReal) := by
  have hd := (hasStrictDerivAt_pow 2 x).hasStrictFDerivAt
  have hlip : IsLocallyLipschitzAt (fun t : ℝ ↦ t ^ 2) x := by
    obtain ⟨U, hU, hlip⟩ := hd.exists_lipschitzOnWith_of_nnNorm_lt
      (K := ‖fderiv ℝ (fun t : ℝ ↦ t ^ 2) x‖₊ + 1) (by
        rw [hd.hasFDerivAt.fderiv]
        exact lt_add_one _)
    exact ⟨_, isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨U, hU, hlip⟩⟩
  exact (rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt hlip
    (hasDirDerivAt_sq x h)).trans (by rw [dirDeriv_sq])

/-- `t ↦ t ^ 2` is Clarke regular at every `x : ℝ`. -/
theorem isClarkeRegularAt_sq (x : ℝ) : IsClarkeRegularAt (fun t : ℝ ↦ t ^ 2) x :=
  isClarkeRegularAt_of_hasStrictFDerivAt_seminormed (hasStrictDerivAt_pow 2 x).hasStrictFDerivAt

/-- At `0`, the concave cusp `t ↦ -|t|` has directional derivative `-|h|` in direction `h`. -/
theorem hasDirDerivAt_neg_abs_zero (h : ℝ) : HasDirDerivAt (fun t : ℝ ↦ -|t|) (-|h|) 0 h := by
  rw [hasDirDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, abs_zero, neg_zero, sub_zero, smul_eq_mul, abs_mul, abs_of_pos ht]
  field_simp [ht.ne']

/-- Exact directional derivative of `t ↦ -|t|` at `0`: `dirDeriv (fun t ↦ -|t|) 0 h = -|h|`. -/
theorem dirDeriv_neg_abs_zero (h : ℝ) : dirDeriv (fun t : ℝ ↦ -|t|) 0 h = -|h| :=
  (hasDirDerivAt_neg_abs_zero h).dirDeriv_eq

/-- Exact Rockafellar subderivative of `t ↦ -|t|` at `0`: `rockafellarSubderiv = -|h|`. -/
theorem rockafellarSubderiv_neg_abs_zero (h : ℝ) :
    rockafellarSubderiv (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 h = ((-|h| : ℝ) : EReal) := by
  have hlip : IsLocallyLipschitzAt (fun t : ℝ ↦ -|t|) 0 := by
    simpa [Real.norm_eq_abs] using
      (isLocallyLipschitzWithAt_norm (0 : ℝ)).neg.isLocallyLipschitzAt
  exact (rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt hlip
    (hasDirDerivAt_neg_abs_zero h)).trans (by rw [dirDeriv_neg_abs_zero])

/-- The concave cusp `t ↦ -|t|` is NOT Clarke regular at `0`: its directional derivative in
direction `1` is `-1`, whereas its Clarke directional derivative is `1`. -/
theorem not_isClarkeRegularAt_neg_abs_zero_rw : ¬ IsClarkeRegularAt (fun t : ℝ ↦ -|t|) (0 : ℝ) := by
  intro hreg
  have hlip : IsLocallyLipschitzAt (fun t : ℝ ↦ -|t|) 0 := by
    simpa [Real.norm_eq_abs] using
      (isLocallyLipschitzWithAt_norm (0 : ℝ)).neg.isLocallyLipschitzAt
  have hcl := clarkeDirDeriv_eq_dirDeriv_of_isClarkeRegularAt hreg hlip 1
  rw [clarkeDirDeriv_neg_abs_zero, dirDeriv_neg_abs_zero, abs_one, EReal.coe_one,
    EReal.coe_neg, EReal.coe_one] at hcl
  exact (one_ne_zero (α := ℝ)) (by
    have h1 : (1 : ℝ) = -1 := EReal.coe_eq_coe_iff.mp hcl
    linarith)

/-- Sharpness witness for `rockafellarWets_regularity_iff`: `t ↦ -|t|` admits finite directional
derivatives everywhere, yet `x ↦ dirDeriv (fun t ↦ -|t|) x 1` fails to be upper semicontinuous
at `0` (jumping up from `-1` at `0` to `1` on `(-∞, 0)`). -/
theorem not_upperSemicontinuousAt_dirDeriv_neg_abs_zero :
    ¬ UpperSemicontinuousAt (fun x : ℝ ↦ dirDeriv (fun t : ℝ ↦ -|t|) x 1) 0 := by
  intro husc
  have hlt : dirDeriv (fun t : ℝ ↦ -|t|) 0 1 < (0 : ℝ) := by
    rw [dirDeriv_neg_abs_zero, abs_one]
    norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (husc (0 : ℝ) hlt)
  let x : ℝ := -(δ / 2)
  have hx_neg : x < 0 := neg_lt_zero.2 (half_pos hδ)
  have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hd_x : HasDirDerivAt (fun t : ℝ ↦ -|t|) 1 x 1 := by
    rw [hasDirDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hx_neg)] with t ⟨ht₀, ht₁⟩
    have hxt : x + t < 0 := by linarith
    rw [smul_eq_mul, mul_one, abs_of_neg hx_neg, abs_of_neg hxt]
    field_simp [ht₀.ne']
    ring
  have hval : dirDeriv (fun t : ℝ ↦ -|t|) x 1 < (0 : ℝ) := hball hx_ball
  rw [hd_x.dirDeriv_eq] at hval
  norm_num at hval

end Witnesses

end VariationalAnalysis
