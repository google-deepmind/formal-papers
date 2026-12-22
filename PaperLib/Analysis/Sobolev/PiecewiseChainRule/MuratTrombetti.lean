module

public import PaperLib.Analysis.Sobolev.PiecewiseChainRule.LipschitzSobolev

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-!
# Murat–Trombetti Piecewise-$C^1$ Chain Rule

This module establishes the Murat–Trombetti piecewise-$C^1$ chain rule for Lipschitz maps on
open subsets of finite-dimensional real inner product spaces into finite-dimensional real normed
spaces, together with its $W^{1,p}$ gradient formulas (`1 ≤ p ≤ ∞`) and active positive and
negative witnesses on the unit ball of `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `TauCeti.W1p.ae_norm_gradient_comp_le`, `TauCeti.W1p.norm_gradient_comp_top_le`,
  `TauCeti.W1p.exists_value_gradient_ae_eq_comp`: Sobolev membership and $L^\infty$ gradient
  bound for Lipschitz compositions $G \circ u$.
* `Sobolev.ae_fderiv_eq_of_piecewise_contDiffOn`,
  `TauCeti.W1p.gradient_ae_eq_of_piecewise_contDiffOn`,
  `TauCeti.W1p.gradient_ae_eq_of_piecewise_contDiffOn_of_value_ae_eq`:
  Murat–Trombetti piecewise-$C^1$ chain rule via a countable ball cover of `Ω ∩ u⁻¹(W)`.
* `Sobolev.ae_fderiv_eq_sum_of_piecewise_contDiffOn`,
  `TauCeti.W1p.gradient_ae_eq_sum_of_piecewise_contDiffOn`,
  `TauCeti.W1p.gradient_ae_eq_sum_of_piecewise_contDiffOn_of_value_ae_eq`:
  disjoint finite-partition sum formula for `fderiv ℝ (G ∘ u)` and `TauCeti.W1p.gradient`.
* `Sobolev.gradient_w1pHingeFin2_ae_eq`: positive scalar hinge witness on `ball 0 1 ⊂ ℝ²`.
* `Sobolev.seamMapFin2`, `Sobolev.seamMapFin2_def`, `Sobolev.lipschitzOnWith_seamMapFin2`,
  `Sobolev.lipschitzOnWith_maxCoordFin2`, `Sobolev.w1pSeamFin2`, `Sobolev.w1pSeamFin2_def`,
  `Sobolev.measure_seamPreimage_pos`, `Sobolev.gradient_w1pSeamFin2_ae_eq`: positive 2D
  vector-valued seam witness with positive-measure seam `u⁻¹({y₀ = y₁})`.
* `Sobolev.not_exists_w1p_stepFin2`, `Sobolev.not_exists_w12_sqrtAbsFin2`,
  `Sobolev.not_exists_w1infty_sqrtAbsFin2`: negative witnesses for discontinuous and continuous
  non-Lipschitz outer nonlinearities.

## References

* Charles Pierre, Guy Vallet, *A mathematical model of marine mucilage, the case of the liga on
  the Basque coast*, arXiv:2301.03476 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

/-! ### Lipschitz composition in `W^{1,p}(Ω, μ)` -/

namespace TauCeti.W1p

section CompW1p

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [PseudoEMetricSpace F] {Ω : Opens E}

/-- For every `1 ≤ p ≤ ∞`, the weak gradient of `ofLipschitzOnWith` applied to `G ∘ u`
has pointwise norm bounded almost everywhere on `Ω` by `LG * Ku`. -/
theorem ae_norm_gradient_comp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : Bornology.IsBounded (Ω : Set E)) {Ku LG : ℝ≥0} {s : Set F}
    {u : E → F} {G : F → ℝ} (hu : LipschitzOnWith Ku u Ω) (hG : LipschitzOnWith LG G s)
    (hmaps : MapsTo u Ω s) :
    ∀ᵐ x ∂μ.restrict Ω, ‖gradient (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ
      (hG.comp hu hmaps)) x‖ ≤ LG * Ku := by
  simpa only [NNReal.coe_mul] using ae_norm_gradient_ofLipschitzOnWith_le (μ := μ)
    (Ω := Ω) (p := p) hΩ (hG.comp hu hmaps)

/-- At `p = ∞`, the `L^∞` weak-gradient norm of `G ∘ u` is bounded by `LG * Ku`. -/
theorem norm_gradient_comp_top_le (hΩ : Bornology.IsBounded (Ω : Set E)) {Ku LG : ℝ≥0}
    {s : Set F} {u : E → F} {G : F → ℝ} (hu : LipschitzOnWith Ku u Ω)
    (hG : LipschitzOnWith LG G s) (hmaps : MapsTo u Ω s) :
    ‖gradient (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := ⊤) hΩ
      (hG.comp hu hmaps))‖ ≤ LG * Ku := by
  simpa only [NNReal.coe_mul] using norm_gradient_ofLipschitzOnWith_top_le (μ := μ)
    (Ω := Ω) hΩ (hG.comp hu hmaps)

/-- Every Lipschitz composition `G ∘ u` on a bounded open set `Ω` admits a representative in
`W^{1,p}(Ω, μ)` for all `1 ≤ p ≤ ∞` with weak gradient `(toDual ℝ E).symm (fderiv ℝ (G ∘ u) ·)`
and norm bounded a.e. by `LG * Ku`. -/
theorem exists_value_gradient_ae_eq_comp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : Bornology.IsBounded (Ω : Set E)) {Ku LG : ℝ≥0} {s : Set F}
    {u : E → F} {G : F → ℝ} (hu : LipschitzOnWith Ku u Ω) (hG : LipschitzOnWith LG G s)
    (hmaps : MapsTo u Ω s) :
    ∃ U : W1p μ Ω p, value U =ᵐ[μ.restrict Ω] (G ∘ u) ∧
      gradient U =ᵐ[μ.restrict Ω]
        (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (G ∘ u) x)) ∧
      ∀ᵐ x ∂μ.restrict Ω, ‖gradient U x‖ ≤ LG * Ku := by
  exact ⟨ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ (hG.comp hu hmaps),
    value_ofLipschitzOnWith_ae hΩ (hG.comp hu hmaps),
    gradient_ofLipschitzOnWith_ae hΩ (hG.comp hu hmaps),
    ae_norm_gradient_comp_le hΩ hu hG hmaps⟩

end CompW1p

end TauCeti.W1p

/-! ### Murat–Trombetti piecewise-$C^1$ chain rule -/

namespace Sobolev

section PiecewiseChainRule

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens E}

private lemma ae_fderiv_eq_on_ball_of_piecewise_contDiffOn
    {Ku KGu : ℝ≥0} {u : E → F} {G G_tilde : F → ℝ} {P W : Set F}
    (hu : LipschitzOnWith Ku u Ω) (hGu : LipschitzOnWith KGu (G ∘ u) Ω)
    (hW : IsOpen W) (hG_tilde : ContDiffOn ℝ 1 G_tilde W)
    (h_eq : ∀ y ∈ P, G y = G_tilde y) {c : E} {r : ℝ} (hr : 0 < r)
    (hK_sub : Metric.closedBall c r ⊆ (Ω : Set E) ∩ u ⁻¹' W) :
    ∀ᵐ x ∂μ.restrict (Metric.ball c r), u x ∈ P →
      fderiv ℝ (G ∘ u) x = (fderiv ℝ G_tilde (u x)).comp (fderiv ℝ u x) := by
  let B : Opens E := ⟨Metric.ball c r, Metric.isOpen_ball⟩
  have hK_sub_Ω : Metric.closedBall c r ⊆ (Ω : Set E) := hK_sub.trans inter_subset_left
  have hB_le_Ω : B ≤ Ω := Metric.ball_subset_closedBall.trans hK_sub_Ω
  have huB : LipschitzOnWith Ku u B := hu.mono hB_le_Ω
  have hK_W : MapsTo u (Metric.closedBall c r) W := fun _ hx ↦ (hK_sub hx).2
  have hGt_weak : HasWeakFDerivOn μ B (fun x ↦ G_tilde (u x))
      (fun x ↦ (fderiv ℝ G_tilde (u x)).comp (fderiv ℝ u x)) :=
    (huB.hasWeakFDerivOn_fderiv (μ := μ)).1.contDiffOn_comp huB.continuousOn
      hW hG_tilde (hK_W.mono_left Metric.ball_subset_closedBall)
  have hu_contK : ContinuousOn u (Metric.closedBall c r) := hu.continuousOn.mono hK_sub_Ω
  have hmem_val : MemLp (fun x ↦ G_tilde (u x)) 2 (μ.restrict B) :=
    (hG_tilde.continuousOn.comp hu_contK hK_W).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall c r) B.isOpen.measurableSet Metric.ball_subset_closedBall 2
  obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    ((hG_tilde.continuousOn_fderiv_of_isOpen hW le_rfl).comp hu_contK hK_W)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC c (Metric.mem_closedBall_self hr.le))
  have hfinB : IsFiniteMeasure (μ.restrict (B : Set E)) :=
    isFiniteMeasure_restrict.2 Metric.isBounded_ball.measure_lt_top.ne
  have htop_deriv : MemLp (fun x ↦ (fderiv ℝ G_tilde (u x)).comp (fderiv ℝ u x)) ⊤
      (μ.restrict B) := by
    refine memLp_top_of_bound hGt_weak.locallyIntegrableOn_deriv.aestronglyMeasurable
      (C * Ku) ?_
    filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with x hx
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (hC x (Metric.ball_subset_closedBall hx))
      ((huB.hasWeakFDerivOn_fderiv (μ := μ)).2 x hx) (norm_nonneg _) hC0)
  obtain ⟨U_tilde, hUt_val, hUt_grad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hmem_val (htop_deriv.mono_exponent le_top) hGt_weak
  let U_B : W1p μ B 2 := W1p.ofLipschitzOnWith (μ := μ) (Ω := B) (p := 2)
    Metric.isBounded_ball (hGu.mono hB_le_Ω)
  filter_upwards [W1p.value_ofLipschitzOnWith_ae (μ := μ) (Ω := B) (p := 2)
      Metric.isBounded_ball (hGu.mono hB_le_Ω),
    W1p.gradient_ofLipschitzOnWith_ae (μ := μ) (Ω := B) (p := 2)
      Metric.isBounded_ball (hGu.mono hB_le_Ω), hUt_val, hUt_grad,
    W1p.gradient_ae_eq_on_eq (mu := μ) (Omega := B) (p := 2) ENNReal.ofNat_ne_top U_B U_tilde]
    with x hxBv hxBg hxTv hxTg hxlev huxP
  exact (InnerProductSpace.toDual ℝ E).symm.injective (by
    rw [← hxBg, ← hxTg]; exact hxlev (by rw [hxBv, hxTv]; exact h_eq (u x) huxP))

/-- **Murat–Trombetti piecewise-$C^1$ chain rule (classical `fderiv` form).** If `u : E → F` and
`G ∘ u : E → ℝ` are Lipschitz on an open set `Ω`, and `G` agrees on `P ⊆ W` with a `C¹` function
`G_tilde` on an open set `W`, then
`fderiv ℝ (G ∘ u) x = (fderiv ℝ G_tilde (u x)).comp (fderiv ℝ u x)` for `μ`-almost every `x ∈ Ω`
with `u x ∈ P`. -/
theorem ae_fderiv_eq_of_piecewise_contDiffOn
    {Ku KGu : ℝ≥0} {u : E → F} {G G_tilde : F → ℝ} {P W : Set F}
    (hu : LipschitzOnWith Ku u Ω) (hGu : LipschitzOnWith KGu (G ∘ u) Ω)
    (hPW : P ⊆ W) (hW : IsOpen W) (hG_tilde : ContDiffOn ℝ 1 G_tilde W)
    (h_eq : ∀ y ∈ P, G y = G_tilde y) :
    ∀ᵐ x ∂μ.restrict Ω, u x ∈ P →
      fderiv ℝ (G ∘ u) x = (fderiv ℝ G_tilde (u x)).comp (fderiv ℝ u x) := by
  let V : Set E := (Ω : Set E) ∩ u ⁻¹' W
  have hball : ∀ x ∈ V, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ V := fun x hx ↦ by
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1
      (hu.continuousOn.isOpen_inter_preimage Ω.isOpen hW) x hx
    exact ⟨δ / 2, half_pos hδ, (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδV⟩
  let r : V → ℝ := fun x ↦ (hball x.val x.property).choose
  have hr_pos : ∀ x : V, 0 < r x := fun x ↦ (hball x.val x.property).choose_spec.1
  have hr_sub : ∀ x : V, Metric.closedBall x.val (r x) ⊆ V :=
      fun x ↦ (hball x.val x.property).choose_spec.2
  have hV_eq : (⋃ x : V, Metric.ball x.val (r x)) = V :=
    Subset.antisymm (iUnion_subset fun x ↦ Metric.ball_subset_closedBall.trans (hr_sub x))
      fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨T, hTc, hT_eq⟩ := isOpen_iUnion_countable
    (fun x : V ↦ Metric.ball x.val (r x)) (fun _ ↦ Metric.isOpen_ball)
  rw [hV_eq] at hT_eq
  have hcov_ae : ∀ᵐ y ∂μ, ∀ x ∈ T, y ∈ Metric.ball x.val (r x) → u y ∈ P →
      fderiv ℝ (G ∘ u) y = (fderiv ℝ G_tilde (u y)).comp (fderiv ℝ u y) :=
    (ae_ball_iff hTc).2 fun x _ ↦ (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1
      (ae_fderiv_eq_on_ball_of_piecewise_contDiffOn hu hGu hW hG_tilde h_eq (hr_pos x) (hr_sub x))
  filter_upwards [ae_restrict_of_ae hcov_ae, ae_restrict_mem Ω.isOpen.measurableSet]
    with y hy_cov hyΩ huyP
  obtain ⟨x, hxT, hyB⟩ := mem_iUnion₂.1 (by rw [hT_eq]; exact ⟨hyΩ, hPW huyP⟩)
  exact hy_cov x hxT hyB huyP

/-- **Disjoint finite-partition sum formula (classical `fderiv` form).** If `(P i)` is a finite
pairwise-disjoint family covering `u '' Ω`, with open neighborhoods `W i ⊇ P i` and `C¹`
extensions `G_tilde i` of `G|_{P i}` on `W i`, then `fderiv ℝ (G ∘ u)` equals the indicator sum
`∑ i, (u ⁻¹' P i).indicator (fun x ↦ (fderiv ℝ (G_tilde i) (u x)).comp (fderiv ℝ u x))` a.e.
on `Ω`. -/
theorem ae_fderiv_eq_sum_of_piecewise_contDiffOn {ι : Type*} [Fintype ι]
    {Ku KGu : ℝ≥0} {u : E → F} {G : F → ℝ} {P W : ι → Set F} {G_tilde : ι → F → ℝ}
    (hu : LipschitzOnWith Ku u Ω) (hGu : LipschitzOnWith KGu (G ∘ u) Ω)
    (hcover : ∀ x ∈ (Ω : Set E), ∃ i, u x ∈ P i) (hdisj : Pairwise (Disjoint on P))
    (hPW : ∀ i, P i ⊆ W i) (hW : ∀ i, IsOpen (W i))
    (hG_tilde : ∀ i, ContDiffOn ℝ 1 (G_tilde i) (W i))
    (h_eq : ∀ i, ∀ y ∈ P i, G y = G_tilde i y) :
    ∀ᵐ x ∂μ.restrict Ω,
      fderiv ℝ (G ∘ u) x = ∑ i : ι, (u ⁻¹' P i).indicator
        (fun x ↦ (fderiv ℝ (G_tilde i) (u x)).comp (fderiv ℝ u x)) x := by
  have hpiece : ∀ i : ι, ∀ᵐ x ∂μ.restrict Ω, u x ∈ P i →
      fderiv ℝ (G ∘ u) x = (fderiv ℝ (G_tilde i) (u x)).comp (fderiv ℝ u x) := fun i ↦
    ae_fderiv_eq_of_piecewise_contDiffOn (μ := μ) (Ω := Ω) hu hGu (hPW i) (hW i)
      (hG_tilde i) (h_eq i)
  filter_upwards [ae_all_iff.mpr hpiece, ae_restrict_mem Ω.isOpen.measurableSet]
    with x hx_all hxΩ
  obtain ⟨i₀, hi₀⟩ := hcover x hxΩ
  rw [Finset.sum_eq_single i₀
    (fun i _ hi_ne ↦ indicator_of_notMem
      (show x ∉ u ⁻¹' P i from fun hxi ↦ (hdisj hi_ne).notMem_of_mem_left hxi hi₀) _)
    (fun hi₀_mem ↦ (hi₀_mem (Finset.mem_univ i₀)).elim),
    indicator_of_mem (show x ∈ u ⁻¹' P i₀ from hi₀)]
  exact hx_all i₀ hi₀

end PiecewiseChainRule

end Sobolev

namespace TauCeti.W1p

section PiecewiseW1p

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens E}

/-- **Murat–Trombetti piecewise-$C^1$ chain rule in `W^{1,p}(Ω, μ)` (`1 ≤ p ≤ ∞`).** For bounded
open `Ω`, Lipschitz `u : E → F` on `Ω`, Lipschitz `G` on a set `s` with `MapsTo u Ω s`, and a
`C¹` extension `G_tilde` of `G|_P` to an open neighborhood `W ⊇ P`, the weak gradient of `G ∘ u`
equals `(toDual ℝ E).symm ((fderiv ℝ G_tilde (u x)).comp (fderiv ℝ u x))` for `μ`-a.e. `x ∈ Ω`
with `u x ∈ P`. -/
theorem gradient_ae_eq_of_piecewise_contDiffOn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : Bornology.IsBounded (Ω : Set E)) {Ku LG : ℝ≥0} {s : Set F}
    {u : E → F} {G G_tilde : F → ℝ} {P W : Set F}
    (hu : LipschitzOnWith Ku u Ω) (hG : LipschitzOnWith LG G s) (hmaps : MapsTo u Ω s)
    (hPW : P ⊆ W) (hW : IsOpen W) (hG_tilde : ContDiffOn ℝ 1 G_tilde W)
    (h_eq : ∀ y ∈ P, G y = G_tilde y) :
    ∀ᵐ x ∂μ.restrict Ω, u x ∈ P →
      gradient (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ
        (hG.comp hu hmaps)) x =
        (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ G_tilde (u x)).comp (fderiv ℝ u x)) := by
  have hGu := hG.comp hu hmaps
  filter_upwards [gradient_ofLipschitzOnWith_ae (μ := μ) (Ω := Ω) (p := p) hΩ hGu,
    Sobolev.ae_fderiv_eq_of_piecewise_contDiffOn (μ := μ) (Ω := Ω) hu hGu hPW hW hG_tilde h_eq]
    with x hgrad hfd hxP
  rw [hgrad, hfd hxP]

/-- Variant of `TauCeti.W1p.gradient_ae_eq_of_piecewise_contDiffOn` for any Sobolev element `U`
with `TauCeti.W1p.value U =ᵐ[μ.restrict Ω] G ∘ u`. -/
theorem gradient_ae_eq_of_piecewise_contDiffOn_of_value_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : Bornology.IsBounded (Ω : Set E)) {Ku LG : ℝ≥0} {s : Set F} {u : E → F}
    {G G_tilde : F → ℝ} {P W : Set F} (hu : LipschitzOnWith Ku u Ω)
    (hG : LipschitzOnWith LG G s) (hmaps : MapsTo u Ω s) (hPW : P ⊆ W) (hW : IsOpen W)
    (hG_tilde : ContDiffOn ℝ 1 G_tilde W) (h_eq : ∀ y ∈ P, G y = G_tilde y) {U : W1p μ Ω p}
    (hU : value U =ᵐ[μ.restrict Ω] (G ∘ u)) :
    ∀ᵐ x ∂μ.restrict Ω, u x ∈ P → gradient U x =
      (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ G_tilde (u x)).comp (fderiv ℝ u x)) := by
  rw [ofLipschitzOnWith_eq_of_value_ae_eq hΩ (hG.comp hu hmaps) hU]
  exact gradient_ae_eq_of_piecewise_contDiffOn hΩ hu hG hmaps hPW hW hG_tilde h_eq

/-- **Disjoint finite-partition sum formula in `W^{1,p}(Ω, μ)` (`1 ≤ p ≤ ∞`).** Under the
hypotheses of `TauCeti.W1p.gradient_ae_eq_of_piecewise_contDiffOn` for a finite pairwise-disjoint
cover `(P i)` of `u '' Ω`, the weak gradient of `G ∘ u` equals the indicator sum of the dualized
piecewise chain-rule derivatives `μ`-almost everywhere on `Ω`. -/
theorem gradient_ae_eq_sum_of_piecewise_contDiffOn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} [Fintype ι] (hΩ : Bornology.IsBounded (Ω : Set E)) {Ku LG : ℝ≥0} {s : Set F}
    {u : E → F} {G : F → ℝ} {P W : ι → Set F} {G_tilde : ι → F → ℝ}
    (hu : LipschitzOnWith Ku u Ω) (hG : LipschitzOnWith LG G s) (hmaps : MapsTo u Ω s)
    (hcover : ∀ x ∈ (Ω : Set E), ∃ i, u x ∈ P i) (hdisj : Pairwise (Disjoint on P))
    (hPW : ∀ i, P i ⊆ W i) (hW : ∀ i, IsOpen (W i))
    (hG_tilde : ∀ i, ContDiffOn ℝ 1 (G_tilde i) (W i))
    (h_eq : ∀ i, ∀ y ∈ P i, G y = G_tilde i y) :
    ∀ᵐ x ∂μ.restrict Ω,
      gradient (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ
        (hG.comp hu hmaps)) x =
        ∑ i : ι, (u ⁻¹' P i).indicator (fun x ↦ (InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ (G_tilde i) (u x)).comp (fderiv ℝ u x))) x := by
  have hGu := hG.comp hu hmaps
  filter_upwards [gradient_ofLipschitzOnWith_ae (μ := μ) (Ω := Ω) (p := p) hΩ hGu,
    Sobolev.ae_fderiv_eq_sum_of_piecewise_contDiffOn (μ := μ) (Ω := Ω) hu hGu hcover hdisj hPW hW
      hG_tilde h_eq] with x hgrad hfd
  rw [hgrad, hfd, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : u x ∈ P i
  · simp [indicator_of_mem, hi]
  · simp [indicator_of_notMem, hi]

/-- Variant of `TauCeti.W1p.gradient_ae_eq_sum_of_piecewise_contDiffOn` for any Sobolev element `U`
with `TauCeti.W1p.value U =ᵐ[μ.restrict Ω] G ∘ u`. -/
theorem gradient_ae_eq_sum_of_piecewise_contDiffOn_of_value_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} [Fintype ι] (hΩ : Bornology.IsBounded (Ω : Set E)) {Ku LG : ℝ≥0} {s : Set F}
    {u : E → F} {G : F → ℝ} {P W : ι → Set F} {G_tilde : ι → F → ℝ}
    (hu : LipschitzOnWith Ku u Ω) (hG : LipschitzOnWith LG G s) (hmaps : MapsTo u Ω s)
    (hcover : ∀ x ∈ (Ω : Set E), ∃ i, u x ∈ P i) (hdisj : Pairwise (Disjoint on P))
    (hPW : ∀ i, P i ⊆ W i) (hW : ∀ i, IsOpen (W i))
    (hG_tilde : ∀ i, ContDiffOn ℝ 1 (G_tilde i) (W i)) (h_eq : ∀ i, ∀ y ∈ P i, G y = G_tilde i y)
    {U : W1p μ Ω p} (hU : value U =ᵐ[μ.restrict Ω] (G ∘ u)) :
    ∀ᵐ x ∂μ.restrict Ω, gradient U x = ∑ i : ι, (u ⁻¹' P i).indicator
      (fun x ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (G_tilde i) (u x)).comp (fderiv ℝ u x))) x := by
  rw [ofLipschitzOnWith_eq_of_value_ae_eq hΩ (hG.comp hu hmaps) hU]
  exact gradient_ae_eq_sum_of_piecewise_contDiffOn hΩ hu hG hmaps hcover hdisj hPW hW
    hG_tilde h_eq

end PiecewiseW1p

end TauCeti.W1p

/-! ### Active positive and negative witnesses on `ball 0 1 ⊂ EuclideanSpace ℝ (Fin 2)` -/

namespace Sobolev

section Witnesses

private lemma toDual_symm_euclidean_proj {m : ℕ} (i : Fin m) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      (EuclideanSpace.proj (𝕜 := ℝ) i) = EuclideanSpace.single i (1 : ℝ) := by
  rw [LinearIsometryEquiv.symm_apply_eq]; ext y
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]

private lemma norm_euclidean_proj_zero : ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [EuclideanSpace.proj] using PiLp.norm_apply_le z 0) ?_
  simpa [PiLp.norm_single] using
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma volume_setOf_euclidean_proj_eq_zero {m : ℕ} (i : Fin m) :
    (volume : Measure (EuclideanSpace ℝ (Fin m))) {x | x i = 0} = 0 := by
  refine ContDiff.measure_setOf_eq_eq_zero_of_fderiv_ne_zero
    (w := (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin m) → ℝ))
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff fun x _ hzero ↦ ?_
  have h1 : (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i :
      EuclideanSpace ℝ (Fin m) → ℝ) x) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
    rw [(EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]; simp
  rw [hzero] at h1; simp at h1

private def finTwoMeasurableEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_finTwoMeasurableEquiv :
    MeasurePreserving finTwoMeasurableEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private def fin3Fun {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a | 1 => b | 2 => c

private lemma pairwise_disjoint_fin3 {α : Type*} {A B C : Set α}
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    Pairwise (Disjoint on fin3Fun A B C) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim | exact hab | exact hab.symm | exact hac | exact hac.symm
    | exact hbc | exact hbc.symm

/-- Positive scalar hinge witness: applying `TauCeti.W1p.gradient_ae_eq_sum_of_piecewise_contDiffOn`
to `u x = x 0` and `G t = max t 0` on `ball 0 1 ⊂ EuclideanSpace ℝ (Fin 2)` yields
`∇(w1pHingeFin2)(x) = 1_{x 0 > 0}(x) e₀` almost everywhere. -/
theorem gradient_w1pHingeFin2_ae_eq :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.ball 0 1),
      W1p.gradient w1pHingeFin2 x =
        {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}.indicator
          (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let G : ℝ → ℝ := fun t ↦ max t 0
  have hu : LipschitzOnWith 1 u Ω := LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
    simpa [u, Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) 0
  have hG : LipschitzOnWith 1 G univ := LipschitzOnWith.of_dist_le_mul fun s _ t _ ↦ by
    simpa [G, Real.dist_eq] using abs_max_sub_max_le_abs s t 0
  let P : Fin 3 → Set ℝ := fin3Fun (Ioi 0) {0} (Iio 0)
  let W : Fin 3 → Set ℝ := fin3Fun (Ioi 0) univ (Iio 0)
  let G_tilde : Fin 3 → ℝ → ℝ := fin3Fun (fun t ↦ t) (fun _ ↦ 0) (fun _ ↦ 0)
  have hcover : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), ∃ i : Fin 3, u x ∈ P i := fun x _ ↦
    match lt_trichotomy (u x) 0 with
    | Or.inl hlt => ⟨2, hlt⟩
    | Or.inr (Or.inl heq) => ⟨1, heq⟩
    | Or.inr (Or.inr hgt) => ⟨0, hgt⟩
  have hdisj : Pairwise (Disjoint on P) := pairwise_disjoint_fin3
    (Set.disjoint_left.2 fun t h1 h2 ↦ absurd (mem_singleton_iff.mp h2) (mem_Ioi.mp h1).ne')
    (Set.disjoint_left.2 fun t h1 h2 ↦ lt_asymm (mem_Ioi.mp h1) (mem_Iio.mp h2))
    (Set.disjoint_left.2 fun t h1 h2 ↦ absurd (mem_singleton_iff.mp h1) (mem_Iio.mp h2).ne)
  have hPW : ∀ i : Fin 3, P i ⊆ W i := fun i ↦ by fin_cases i <;> simp [P, W, fin3Fun]
  have hW : ∀ i : Fin 3, IsOpen (W i) := fun i ↦ by
    fin_cases i <;> [exact isOpen_Ioi; exact isOpen_univ; exact isOpen_Iio]
  have hG_tilde : ∀ i : Fin 3, ContDiffOn ℝ 1 (G_tilde i) (W i) := fun i ↦ by
    fin_cases i <;> [exact contDiff_id.contDiffOn; exact contDiff_const.contDiffOn;
      exact contDiff_const.contDiffOn]
  have h_eq : ∀ i : Fin 3, ∀ y ∈ P i, G y = G_tilde i y := fun i y hy ↦ by
    fin_cases i <;> dsimp only [P, G, G_tilde, fin3Fun] at hy ⊢
    · exact max_eq_left (mem_Ioi.mp hy).le
    · rw [mem_singleton_iff.mp hy, max_self]
    · exact max_eq_right (mem_Iio.mp hy).le
  have hUeq : w1pHingeFin2 = W1p.ofLipschitzOnWith (μ := volume) (Ω := Ω) (p := ⊤)
      Metric.isBounded_ball (hG.comp hu (mapsTo_univ _ _)) :=
    w1pHingeFin2_def ▸ W1p.ofLipschitzOnWith_eq_of_value_ae_eq Metric.isBounded_ball _
      (W1p.value_ofLipschitzOnWith_ae Metric.isBounded_ball lipschitzOnWith_hingeFin2)
  have hsum := W1p.gradient_ae_eq_sum_of_piecewise_contDiffOn (μ := volume) (Ω := Ω) (p := ⊤)
    Metric.isBounded_ball hu hG (mapsTo_univ _ _) hcover hdisj hPW hW hG_tilde h_eq
  rw [← hUeq] at hsum; filter_upwards [hsum] with x hx; rw [hx, Fin.sum_univ_three]
  simp_rw [show ∀ y, fderiv ℝ (G_tilde 0) y = ContinuousLinearMap.id ℝ ℝ from
      fun y ↦ by simp [G_tilde, fin3Fun],
    show ∀ y, fderiv ℝ (G_tilde 1) y = 0 from fun y ↦ by simp [G_tilde, fin3Fun],
    show ∀ y, fderiv ℝ (G_tilde 2) y = 0 from fun y ↦ by simp [G_tilde, fin3Fun],
    show ∀ y, fderiv ℝ u y = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) from
      fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv]
  simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.zero_comp, map_zero,
    toDual_symm_euclidean_proj]
  by_cases h : 0 < x 0 <;> simp [P, fin3Fun, u, h]

/-- Vector-valued seam map `u(x) = (x₀, x₀ + max(x₁, 0))` on `EuclideanSpace ℝ (Fin 2)`. -/
def seamMapFin2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (x 0 + max (x 1) 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional formula for `Sobolev.seamMapFin2`. -/
theorem seamMapFin2_def (x : EuclideanSpace ℝ (Fin 2)) :
    seamMapFin2 x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (x 0 + max (x 1) 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

@[simp] theorem seamMapFin2_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    seamMapFin2 x 0 = x 0 := by simp [seamMapFin2_def]

@[simp] theorem seamMapFin2_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    seamMapFin2 x 1 = x 0 + max (x 1) 0 := by simp [seamMapFin2_def]

/-- `seamMapFin2` is `2`-Lipschitz on `ball 0 1`. -/
theorem lipschitzOnWith_seamMapFin2 :
    LipschitzOnWith 2 seamMapFin2 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  refine (Real.le_sqrt_of_sq_le ?_).trans_eq
    (Real.sqrt_sq (mul_nonneg zero_le_two (norm_nonneg _)))
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, seamMapFin2_apply_zero, seamMapFin2_apply_one, Real.norm_eq_abs,
    sq_abs]
  have h1 : |x 0 + max (x 1) 0 - (y 0 + max (y 1) 0)| ≤ |x 0 - y 0| + |x 1 - y 1| :=
    calc |x 0 + max (x 1) 0 - (y 0 + max (y 1) 0)|
        = |(x 0 - y 0) + (max (x 1) 0 - max (y 1) 0)| := by ring_nf
      _ ≤ |x 0 - y 0| + |max (x 1) 0 - max (y 1) 0| := abs_add_le _ _
      _ ≤ |x 0 - y 0| + |x 1 - y 1| := add_le_add le_rfl (abs_max_sub_max_le_abs _ _ 0)
  have h2 : (x 0 + max (x 1) 0 - (y 0 + max (y 1) 0)) ^ 2 ≤ (|x 0 - y 0| + |x 1 - y 1|) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [sq_nonneg (|x 0 - y 0| - |x 1 - y 1|), sq_abs (x 0 - y 0), sq_abs (x 1 - y 1)]

/-- `y ↦ max (y 0) (y 1)` on `EuclideanSpace ℝ (Fin 2)` is `1`-Lipschitz everywhere. -/
theorem lipschitzOnWith_maxCoordFin2 :
    LipschitzOnWith 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ max (y 0) (y 1)) univ := by
  refine LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact (abs_max_sub_max_le_max (y 0) (y 1) (z 0) (z 1)).trans (max_le
    (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - z) 0)
    (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - z) 1))

/-- Canonical `W^{1,p}(ball 0 1)` class of `y ↦ max (y 0) (y 1)` composed with `seamMapFin2`. -/
def w1pSeamFin2 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p :=
  W1p.ofLipschitzOnWith (Ω := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) Metric.isBounded_ball
    (lipschitzOnWith_maxCoordFin2.comp (s := Metric.ball 0 1) lipschitzOnWith_seamMapFin2
      (mapsTo_univ _ _))

/-- Definitional formula for `Sobolev.w1pSeamFin2`. -/
theorem w1pSeamFin2_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    w1pSeamFin2 p = W1p.ofLipschitzOnWith (Ω := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩)
      Metric.isBounded_ball (lipschitzOnWith_maxCoordFin2.comp (s := Metric.ball 0 1)
        lipschitzOnWith_seamMapFin2 (mapsTo_univ _ _)) := by rfl

/-- The seam preimage `ball 0 1 ∩ seamMapFin2⁻¹({y | y 0 = y 1})` has positive Lebesgue
measure. -/
theorem measure_seamPreimage_pos :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ seamMapFin2 ⁻¹' {y | y 0 = y 1}) := by
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | x 1 < 0}
  have hV_open : IsOpen V := Metric.isOpen_ball.inter
    (isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hpt : ((-1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈ V := ⟨by
    simp [Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]; norm_num,
    by simp [PiLp.smul_apply, EuclideanSpace.single]; norm_num⟩
  have hV_sub : V ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ seamMapFin2 ⁻¹' {y | y 0 = y 1} := by
    intro x hx; refine ⟨hx.1, ?_⟩
    simp only [Fin.isValue, preimage_ofPred_eq, seamMapFin2_apply_zero, seamMapFin2_apply_one,
      left_eq_add, sup_eq_right, mem_ofPred_eq]
    exact (hx.2 : x 1 < 0).le
  exact (hV_open.measure_pos volume ⟨_, hpt⟩).trans_le (measure_mono hV_sub)

/-- Positive 2D vector-valued seam witness: for `w1pSeamFin2 p ∈ W^{1,p}(ball 0 1)`
representing `y ↦ max (y 0) (y 1)` composed with `seamMapFin2`, `∇(w1pSeamFin2 p) = (1, 0)` a.e.
on `{x 1 ≤ 0}` and `∇(w1pSeamFin2 p) = (1, 1)` a.e. on `{0 < x 1}`. -/
theorem gradient_w1pSeamFin2_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.ball 0 1),
      x 1 ≤ 0 → W1p.gradient (w1pSeamFin2 p) x = EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
    (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.ball 0 1),
      0 < x 1 → W1p.gradient (w1pSeamFin2 p) x =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ max (y 0) (y 1)
  let P : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fin3Fun {y | y 1 < y 0} {y | y 0 = y 1} {y | y 0 < y 1}
  let W : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fin3Fun {y | y 1 < y 0} univ {y | y 0 < y 1}
  let G_tilde : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fin3Fun (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hcover : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), ∃ i : Fin 3,
      seamMapFin2 x ∈ P i := fun x _ ↦
    match lt_trichotomy (seamMapFin2 x 0) (seamMapFin2 x 1) with
    | Or.inl hlt => ⟨2, hlt⟩
    | Or.inr (Or.inl heq) => ⟨1, heq⟩
    | Or.inr (Or.inr hgt) => ⟨0, hgt⟩
  have hdisj : Pairwise (Disjoint on P) := pairwise_disjoint_fin3
    (Set.disjoint_left.2 fun y h1 h2 ↦ by change y 1 < y 0 at h1; change y 0 = y 1 at h2; linarith)
    (Set.disjoint_left.2 fun y h1 h2 ↦ by change y 1 < y 0 at h1; change y 0 < y 1 at h2; linarith)
    (Set.disjoint_left.2 fun y h1 h2 ↦ by change y 0 = y 1 at h1; change y 0 < y 1 at h2; linarith)
  have hPW : ∀ i : Fin 3, P i ⊆ W i := fun i ↦ by fin_cases i <;> simp [P, W, fin3Fun]
  have hW : ∀ i : Fin 3, IsOpen (W i) := fun i ↦ by
    fin_cases i
    · exact isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact isOpen_univ
    · exact isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hG_tilde : ∀ i : Fin 3, ContDiffOn ℝ 1 (G_tilde i) (W i) := fun i ↦ by
    fin_cases i <;> exact (ContinuousLinearMap.contDiff _).contDiffOn
  have h_eq : ∀ i : Fin 3, ∀ y ∈ P i, G y = G_tilde i y := fun i y hy ↦ by
    fin_cases i <;> dsimp only [P, G, G_tilde, fin3Fun] at hy ⊢
    · exact max_eq_left (by change y 1 < y 0 at hy; exact hy.le)
    · exact max_eq_left (by change y 0 = y 1 at hy; exact hy.symm.le)
    · exact max_eq_right (by change y 0 < y 1 at hy; exact hy.le)
  have hsum := W1p.gradient_ae_eq_sum_of_piecewise_contDiffOn (μ := volume) (Ω := Ω) (p := p)
    Metric.isBounded_ball lipschitzOnWith_seamMapFin2 lipschitzOnWith_maxCoordFin2
    (mapsTo_univ _ _) hcover hdisj hPW hW hG_tilde h_eq
  rw [← w1pSeamFin2_def p] at hsum
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e₀ + e₁)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₀ +
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e₁
  have hnull : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω, x 1 ≠ 0 :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_setOf_euclidean_proj_eq_zero 1))
  refine ⟨?_, ?_⟩
  · filter_upwards [hsum, hnull] with x hx hx0 hle
    have hev : seamMapFin2 =ᶠ[𝓝 x] L₀ := by
      filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        continuous_const).mem_nhds (lt_of_le_of_ne hle hx0)] with y hy
      have hy1 : y 1 < 0 := hy
      simp [seamMapFin2_def, max_eq_right hy1.le, L₀, e₀, e₁, smul_add]
    have hcomp1 : (fderiv ℝ (G_tilde 1) (seamMapFin2 x)).comp (fderiv ℝ seamMapFin2 x) =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
      dsimp only [G_tilde, fin3Fun]
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv, hev.fderiv_eq.trans L₀.fderiv]
      ext v; simp [L₀, e₀, e₁]
    rw [hx, Fin.sum_univ_three,
      indicator_of_notMem (show x ∉ seamMapFin2 ⁻¹' P 0 from
        show ¬ (seamMapFin2 x 1 < seamMapFin2 x 0) by
          rw [seamMapFin2_apply_zero, seamMapFin2_apply_one]; linarith [le_max_right (x 1) 0]),
      indicator_of_mem (show x ∈ seamMapFin2 ⁻¹' P 1 from
        show seamMapFin2 x 0 = seamMapFin2 x 1 by
          rw [seamMapFin2_apply_zero, seamMapFin2_apply_one, max_eq_right hle, add_zero]),
      indicator_of_notMem (show x ∉ seamMapFin2 ⁻¹' P 2 from
        show ¬ (seamMapFin2 x 0 < seamMapFin2 x 1) by
          rw [seamMapFin2_apply_zero, seamMapFin2_apply_one, max_eq_right hle, add_zero]
          exact lt_irrefl _),
      zero_add, add_zero, hcomp1, toDual_symm_euclidean_proj]
  · filter_upwards [hsum] with x hx hgt
    have hev : seamMapFin2 =ᶠ[𝓝 x] L₁ := by
      filter_upwards [(isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hgt] with y hy
      have hy1 : 0 < y 1 := hy; simp [seamMapFin2_def, max_eq_left hy1.le, L₁, e₀, e₁]
    have hcomp2 : (fderiv ℝ (G_tilde 2) (seamMapFin2 x)).comp (fderiv ℝ seamMapFin2 x) =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      dsimp only [G_tilde, fin3Fun]
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).fderiv, hev.fderiv_eq.trans L₁.fderiv]
      ext v; simp [L₁, e₀, e₁]
    rw [hx, Fin.sum_univ_three,
      indicator_of_notMem (show x ∉ seamMapFin2 ⁻¹' P 0 from
        show ¬ (seamMapFin2 x 1 < seamMapFin2 x 0) by
          rw [seamMapFin2_apply_zero, seamMapFin2_apply_one]; linarith [le_max_right (x 1) 0]),
      indicator_of_notMem (show x ∉ seamMapFin2 ⁻¹' P 1 from
        show seamMapFin2 x 0 ≠ seamMapFin2 x 1 by
          rw [seamMapFin2_apply_zero, seamMapFin2_apply_one, max_eq_left hgt.le]; linarith),
      indicator_of_mem (show x ∈ seamMapFin2 ⁻¹' P 2 from
        show seamMapFin2 x 0 < seamMapFin2 x 1 by
          rw [seamMapFin2_apply_zero, seamMapFin2_apply_one, max_eq_left hgt.le]; linarith),
      zero_add, zero_add, hcomp2, map_add,
      toDual_symm_euclidean_proj, toDual_symm_euclidean_proj]

/-- Negative witness: `x ↦ if 0 ≤ x 0 then 1 else 0` fails to admit any `W^{1,p}(ball 0 1)`
representative for every `1 ≤ p ≤ ∞`. -/
theorem not_exists_w1p_stepFin2 {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ ∃ U : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p,
      W1p.value U =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.ball 0 1)]
        fun x ↦ if 0 ≤ x 0 then (1 : ℝ) else 0 := by
  rintro ⟨U, hU⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if 0 ≤ x 0 then 1 else 0
  have hweak : HasWeakFDerivOn volume Ω w (fun x ↦ innerSL ℝ (W1p.gradient U x)) :=
    (W1p.hasWeakFDerivOn U).congr_ae hU
  let Ωp : Opens (EuclideanSpace ℝ (Fin 2)) := Ω ⊓ ⟨{x | 0 < x 0},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous⟩
  let Ωn : Opens (EuclideanSpace ℝ (Fin 2)) := Ω ⊓ ⟨{x | x 0 < 0},
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const⟩
  have hp : HasWeakFDerivOn volume Ωp w 0 := (hasWeakFDerivOn_iff.2 fun _ ↦
    hasWeakLineDerivOn_const (1 : ℝ)).congr_ae <| (ae_restrict_iff' Ωp.isOpen.measurableSet).2 <|
      Eventually.of_forall fun x hx ↦ by have hx0 : 0 < x 0 := hx.2; simp [w, hx0.le]
  have hn : HasWeakFDerivOn volume Ωn w 0 := (hasWeakFDerivOn_zero (μ := volume)).congr_ae <|
    (ae_restrict_iff' Ωn.isOpen.measurableSet).2 <| Eventually.of_forall fun x hx ↦ by
      have hx0 : x 0 < 0 := hx.2; simp [w, not_le.2 hx0]
  have hD0 : (fun x ↦ innerSL ℝ (W1p.gradient U x)) =ᵐ[volume.restrict Ω] 0 := by
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
    filter_upwards [(ae_restrict_iff' Ωp.isOpen.measurableSet).1
        ((hweak.mono inf_le_left).ae_eq hp),
      (ae_restrict_iff' Ωn.isOpen.measurableSet).1 ((hweak.mono inf_le_left).ae_eq hn),
      measure_eq_zero_iff_ae_notMem.1 (volume_setOf_euclidean_proj_eq_zero (m := 2) 0)]
      with x hxp hxn hx0 hxΩ
    exact (lt_or_gt_of_ne hx0).elim (fun h ↦ hxn ⟨hxΩ, h⟩) (fun h ↦ hxp ⟨hxΩ, h⟩)
  have hline := (hweak.congr_ae_deriv hD0).hasWeakLineDerivOn (EuclideanSpace.single (0 : Fin 2) 1)
  let a : ContDiffBump (0 : ℝ) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ a (x 0) * b (x 1)
  have hfs : tsupport f ⊆ Metric.closedBall 0 (2 / 3) := fun x hx ↦ by
    have hx0 := tsupport_comp_subset_preimage (a : ℝ → ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous (tsupport_mul_subset_left hx)
    have hx1 := tsupport_comp_subset_preimage (b : ℝ → ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous (tsupport_mul_subset_right hx)
    rw [mem_preimage, a.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx0
    rw [mem_preimage, b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx1
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_le.mp (show |x 0| ≤ 1 / 3 from hx0), abs_le.mp (show |x 1| ≤ 1 / 3 from hx1)]
  let φ : 𝓓(Ω, ℝ) := ⟨f, (a.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      (b.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff),
    (isCompact_closedBall 0 (2 / 3)).of_isClosed_subset (isClosed_tsupport f) hfs,
    hfs.trans (Metric.closedBall_subset_ball (by norm_num))⟩
  have hkey := hline.integral_lineDeriv_smul_eq_neg_integral_smul φ
  simp only [Pi.zero_apply, zero_apply, smul_zero, integral_zero, neg_zero] at hkey
  have hda : ∀ t, HasDerivAt a (deriv a t) t :=
    fun t ↦ ((a.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hld : ∀ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
      (EuclideanSpace.single (0 : Fin 2) 1) = deriv a (x 0) * b (x 1) := fun x ↦ by
    refine HasLineDerivAt.lineDeriv (?_ : HasDerivAt (fun t : ℝ ↦ (φ :
      EuclideanSpace ℝ (Fin 2) → ℝ) (x + t • EuclideanSpace.single (0 : Fin 2) 1)) _ 0)
    have h := ((hda (x 0 + 0)).comp_const_add (x 0) 0).mul_const (b (x 1))
    simp only [add_zero] at h; convert h using 1
    funext t; change f (x + t • EuclideanSpace.single (0 : Fin 2) 1) = a (x 0 + t) * b (x 1)
    simp [f, EuclideanSpace.single]
  have hint : ∫ x : EuclideanSpace ℝ (Fin 2), lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
      (EuclideanSpace.single (0 : Fin 2) 1) • w x =
      ∫ q : ℝ × ℝ, (deriv a q.1 * (Ioi (0 : ℝ)).indicator 1 q.1) * b q.2 := by
    rw [← measurePreserving_finTwoMeasurableEquiv.integral_comp
      finTwoMeasurableEquiv.measurableEmbedding]
    have hq0 : ∀ᵐ q : ℝ × ℝ ∂volume, q.1 ≠ 0 := by
      have hs : ({q : ℝ × ℝ | q.1 = 0} : Set (ℝ × ℝ)) = {0} ×ˢ univ := by ext q; simp
      rw [ae_iff]; simp only [ne_eq, not_not]
      rw [Measure.volume_eq_prod, hs, Measure.prod_prod, Real.volume_singleton, zero_mul]
    refine integral_congr_ae ?_; filter_upwards [hq0] with q hq0
    simp only [hld, smul_eq_mul, w, show finTwoMeasurableEquiv q 0 = q.1 from rfl,
      show finTwoMeasurableEquiv q 1 = q.2 from rfl]
    by_cases hpos : 0 < q.1
    · rw [indicator_of_mem (show q.1 ∈ Ioi 0 from hpos), Pi.one_apply, mul_one,
        ite_eq_left_iff.2 fun h ↦ absurd hpos.le h, mul_one]
    · rw [indicator_of_notMem (show q.1 ∉ Ioi 0 from hpos), mul_zero, zero_mul,
        ite_eq_right_iff.2 fun h ↦ absurd h (not_le.mpr (lt_of_le_of_ne (not_lt.mp hpos) hq0)),
        mul_zero]
  rw [hint, Measure.volume_eq_prod, integral_prod_mul
    (f := fun t ↦ deriv a t * (Ioi (0 : ℝ)).indicator 1 t) (g := fun y ↦ b y)] at hkey
  have hIoi : ∫ t : ℝ, deriv a t * (Ioi (0 : ℝ)).indicator 1 t = -1 := by
    rw [show (fun t : ℝ ↦ deriv a t * (Ioi (0 : ℝ)).indicator 1 t) =
      (Ioi (0 : ℝ)).indicator (deriv a) from funext fun t ↦ by by_cases ht : 0 < t <;> simp [ht],
      integral_indicator measurableSet_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto (m := 0)
        a.continuous.continuousWithinAt (fun t _ ↦ hda t) ((a.contDiff
          (n := 1)).continuous_deriv le_rfl |>.integrable_of_hasCompactSupport
          a.hasCompactSupport.deriv).integrableOn ?_,
      a.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]
    · simp
    · refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop (1 / 3 : ℝ)]
        with t ht
      refine (a.zero_of_le_dist ?_).symm; rw [Real.dist_eq, sub_zero]
      exact (show (a.rOut : ℝ) ≤ t from ht).trans (le_abs_self t)
  rw [hIoi] at hkey; have hb := b.integral_pos (μ := volume); linarith

/-- Negative witness: `x ↦ √|x 0|` fails to admit a `W^{1,2}(ball 0 1)` representative (and hence
also fails to belong to `W^{1,∞}(ball 0 1)`). -/
theorem not_exists_w12_sqrtAbsFin2 :
    ¬ ∃ U : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ 2,
      W1p.value U =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.ball 0 1)]
        fun x ↦ √|x 0| := by
  rintro ⟨U, hU⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let Ωp : Opens (EuclideanSpace ℝ (Fin 2)) := Ω ⊓ ⟨{x | 0 < x 0},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous⟩
  let D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun x ↦ (1 / (2 * √(x 0))) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hD_cont : ContinuousOn D Ωp := by
    refine ContinuousOn.smul (continuousOn_const.div (continuousOn_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn.sqrt))
      fun x hx ↦ ?_) continuousOn_const
    exact mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (hx.2 : 0 < x 0)).ne'
  have hdiff : ∀ x ∈ (Ωp : Set (EuclideanSpace ℝ (Fin 2))),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ √|y 0|) (D x) x := fun x hx ↦ by
    have hx0 : 0 < x 0 := hx.2
    have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ √|y 0|) =ᶠ[𝓝 x] fun y ↦ √(y 0) := by
      filter_upwards [(isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hx0] with y hy
      have hy0 : 0 < y 0 := hy; rw [abs_of_pos hy0]
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sqrt
      hx0.ne').congr_of_eventuallyEq hev |>.congr_fderiv (by simp [D, one_div])
  have hweak_c : HasWeakFDerivOn volume Ωp (fun x ↦ √|x 0|) D :=
    (hasWeakFDerivOn_of_differentiableOn ((hD_cont.congr fun x hx ↦
      (hdiff x hx).fderiv).locallyIntegrableOn Ωp.isOpen.measurableSet) fun x hx ↦
      (hdiff x hx).differentiableAt).congr_ae_deriv
      (ae_restrict_of_forall_mem Ωp.isOpen.measurableSet fun x hx ↦ (hdiff x hx).fderiv)
  have hae := (((W1p.hasWeakFDerivOn U).mono inf_le_left).congr_ae
    (ae_restrict_of_ae_restrict_of_subset inf_le_left hU)).ae_eq hweak_c
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧ x 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
  have hK_sub : K ⊆ (Ωp : Set (EuclideanSpace ℝ (Fin 2))) := fun x ⟨hx0, hx1⟩ ↦ ⟨by
    rw [Opens.coe_mk, Metric.mem_ball, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
    refine (Real.sqrt_lt' one_pos).2 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx0.1, hx0.2, hx1.1, hx1.2], hx0.1⟩
  have hint_sq : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 * x 0)⁻¹) K := by
    refine (((Lp.memLp (W1p.gradient U)).norm.integrable_sq).mono_measure
      (Measure.restrict_mono (hK_sub.trans inf_le_left) le_rfl)).congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hK_sub hae, ae_restrict_mem
      ((measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable).inter
        (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable))]
      with x hx hxK
    rw [show ‖W1p.gradient U x‖ = ‖D x‖ by rw [← innerSL_apply_norm (𝕜 := ℝ), hx], norm_smul,
      norm_euclidean_proj_zero, mul_one, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
      mul_pow, Real.sq_sqrt hxK.1.1.le, one_div]
    ring
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦ (4 * q.1)⁻¹)
      ((volume.restrict (Ioo (0 : ℝ) (1 / 2))).prod
        (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2)))) := by
    have hpre : finTwoMeasurableEquiv ⁻¹' K = Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := by
      ext q; simp [finTwoMeasurableEquiv, K, mem_prod]
    have hcomp := (measurePreserving_finTwoMeasurableEquiv.integrableOn_comp_preimage
      finTwoMeasurableEquiv.measurableEmbedding).2 hint_sq
    rwa [hpre, IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hcomp
  have hneBot : (ae (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2)))).NeBot :=
    ae_restrict_neBot.mpr (isOpen_Ioo.measure_pos _ ⟨0, by norm_num, by norm_num⟩).ne'
  obtain ⟨_, h1d⟩ := hprod_int.prod_left_ae.exists
  have hinv : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / 2)) volume :=
    (h1d.const_mul 4).congr ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall
      fun t ht ↦ by have ht0 : 0 < t := ht.1; dsimp only; rw [Real.rpow_neg_one]; field_simp))
  have hbad := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 hinv
  linarith

/-- Negative witness at `p = ∞`: `x ↦ √|x 0|` fails to admit a `W^{1,∞}(ball 0 1)`
representative. -/
theorem not_exists_w1infty_sqrtAbsFin2 : ¬ ∃ U : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ ⊤,
    W1p.value U =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.ball 0 1)]
      fun x ↦ √|x 0| := by
  rintro ⟨U, hU⟩
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 Metric.isBounded_ball.measure_lt_top.ne
  exact not_exists_w12_sqrtAbsFin2 ⟨W1p.ofExponentLE le_top U,
    (W1p.coeFn_value_ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) U).eventuallyEq.trans hU⟩

end Witnesses

end Sobolev

end
