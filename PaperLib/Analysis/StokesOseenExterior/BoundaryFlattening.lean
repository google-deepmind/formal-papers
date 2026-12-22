module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.GraphFlattening.Basic
import TauCeti.Analysis.Calculus.GraphFlattening.Direction
import TauCeti.Analysis.Calculus.GraphFlattening.Extension
import TauCeti.Analysis.Calculus.GraphFlattening.Mollification
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Orthogonal-at-Origin Measure-Preserving Boundary Flattening and Half-Space Pullback

This module constructs orthogonal-at-origin measure-preserving $C^1$ boundary flattening charts
around boundary points of uniformly $C^{1,1}$ exterior domains $\Omega \subset \mathbb{R}^3$,
together with the $C_c^1$ mollification upgrade of global weak Neumann identities and the
half-space pullback, reflection, and symmetric localization utilities needed by
`HelmholtzTriviality` and `HalfSpaceStokes`.

## Main declarations

* `TauCeti.PDE.Euclid2`, `TauCeti.PDE.Half3`, `TauCeti.PDE.splitEquiv`: split normal-tangential
  model space $\mathbb{R} \times \mathbb{R}^2$ and its isometric identification with $\mathbb{R}^3$.
* `TauCeti.PDE.FlatBoundaryChart`, `TauCeti.PDE.exists_flatBoundaryChart`: measure-preserving
  $C^1$ flattening chart $\Psi$ with $D\Psi(0) \in \mathrm{O}(3)$ and continuous elliptic tensor
  $A(w) = (D\Psi(w)^{-1})(D\Psi(w)^{-1})^\dagger$ satisfying $A(0) = I$.
* `TauCeti.PDE.integral_inner_grad_eq_zero_of_contDiff_one`: mollification upgrade of a global
  weak Neumann identity from $\mathcal{D}(\mathbb{R}^3)$ to $C_c^1(\mathbb{R}^3)$.
* `TauCeti.PDE.pullback_neumann_on_halfBall`,
  `TauCeti.PDE.integral_half3_eq_setIntegral_halfSpace_add_reflect`,
  `TauCeti.PDE.exists_symmetric_cutoff_half3`,
  `TauCeti.PDE.hasWeakFDerivOn_halfSpace_of_ball_cutoff`: half-space pullback, reflection
  folding, symmetric cutoffs, and localized weak-derivative extension to the half-space.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### Section 1: $C_c^1$ Upgrade of the Global Weak Neumann Identity -/

section MollificationUpgrade

/-- Upgrade a global weak Neumann identity from smooth test functions $\mathcal{D}(\mathbb{R}^3)$
to arbitrary compactly supported $C^1$ functions $\psi \in C_c^1(\mathbb{R}^3; \mathbb{R})$. -/
theorem integral_inner_grad_eq_zero_of_contDiff_one
    {Ω : Set Euclid3} {q : ℝ} (hq1 : 1 < q)
    {g : Euclid3 → Euclid3} (hg : MemLp g (ENNReal.ofReal q) (volume.restrict Ω))
    (hneum : ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
      ∫ x in Ω, ⟪g x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ = 0)
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x in Ω, ⟪g x, ∇ ψ x⟫_ℝ = 0 := by
  have hq_ge1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq1.le
  -- Compact ball containing `tsupport ψ` with a margin of `1`.
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : Euclid3)
  let R₁ : ℝ := max R 0 + 1
  have hR₁_pos : 0 < R₁ := by positivity
  -- Continuous compactly supported `∇ ψ` is bounded by some `M ≥ 0`.
  have hgrad_cont : Continuous (∇ ψ) := by
    have hfd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
    exact (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp hfd
  have hgrad_cs : HasCompactSupport (∇ ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact hψc.isCompact fun x hx ↦ ?_
    by_contra hnot
    have hev : ψ =ᶠ[𝓝 x] 0 := by
      rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
      exact ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot,
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
    exact hx (hev.gradient_eq.trans (gradient_fun_const x (0 : ℝ)))
  obtain ⟨M, hM⟩ := hgrad_cont.bounded_above_of_compact_support hgrad_cs
  have hM0 : 0 ≤ M := (norm_nonneg (∇ ψ 0)).trans (hM 0)
  -- Sequence of normalized bumps with `rOut ≤ 1/2` and `rOut → 0`.
  let ρ : ℕ → ContDiffBump (0 : Euclid3) := fun n ↦
    ⟨(1 / ((n : ℝ) + 2)) / 2, 1 / ((n : ℝ) + 2), by positivity, half_lt_self (by positivity)⟩
  have hρ_le : ∀ n, (ρ n).rOut ≤ 1 := fun n ↦ by
    change 1 / ((n : ℝ) + 2) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hρ_lim : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Convolved smooth compactly supported test functions `ψ_n = (ρ n).normed ⋆ ψ`.
  let ψn : ℕ → Euclid3 → ℝ := fun n ↦
    ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hψn_cd : ∀ n, ContDiff ℝ ∞ (ψn n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρ n).contDiff_normed (n := (⊤ : ℕ∞))) hψ.continuous.locallyIntegrable
  have hψn_cs : ∀ n, HasCompactSupport (ψn n) := fun n ↦
    (ρ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hψc
  have hψn_neum : ∀ n, ∫ x in Ω, ⟪g x, ∇ (ψn n) x⟫_ℝ = 0 := fun n ↦ by
    let φn : 𝓓((⊤ : Opens Euclid3), ℝ) :=
      TestFunction.mk (ψn n) (hψn_cd n) (hψn_cs n) (subset_univ _)
    exact hneum φn
  -- Formula `∇ (ψn n) x = ((ρ n).normed volume) ⋆ (∇ ψ) x`.
  have hgrad_ψn : ∀ n x, ∇ (ψn n) x =
      (((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (∇ ψ)) x := fun n x ↦ by
    have hfderiv : HasFDerivAt (ψn n)
        ((((ρ n).normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR Euclid3, volume]
          fderiv ℝ ψ) x) x :=
      hψc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (ρ n).continuous_normed.locallyIntegrable hψ x
    have hfd_eq := hfderiv.fderiv
    have hint_fd : Integrable (fun t ↦ (ρ n).normed volume t • fderiv ℝ ψ (x - t)) volume := by
      have hcont : Continuous fun t ↦ (ρ n).normed volume t • fderiv ℝ ψ (x - t) :=
        (ρ n).continuous_normed.smul
          ((hψ.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
      exact hcont.integrable_of_hasCompactSupport ((ρ n).hasCompactSupport_normed.smul_right)
    change (InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ (ψn n) x) = _
    rw [hfd_eq]
    change ((InnerProductSpace.toDual ℝ Euclid3).symm.toContinuousLinearMap)
        (∫ t, (ρ n).normed volume t • fderiv ℝ ψ (x - t)) =
      ∫ t, (ρ n).normed volume t • (InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ ψ (x - t))
    rw [← ContinuousLinearMap.integral_comp_comm _ hint_fd]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp
  -- Uniform norm bound `‖∇ (ψn n) x‖ ≤ M * 1_{closedBall 0 R₁} x`.
  have hgrad_bd : ∀ n x, ‖∇ (ψn n) x‖ ≤
      (closedBall (0 : Euclid3) R₁).indicator (fun _ ↦ M) x := fun n x ↦ by
    rw [hgrad_ψn n x]
    by_cases hx : x ∈ closedBall (0 : Euclid3) R₁
    · rw [indicator_of_mem hx]
      have hconv_le :
          ‖∫ t, (ρ n).normed volume t • ∇ ψ (x - t)‖ ≤
            ∫ t, (ρ n).normed volume t * M := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((ρ n).integrable_normed.mul_const M) (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg ((ρ n).nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hM (x - t)) ((ρ n).nonneg_normed t)
      calc ‖(((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (∇ ψ)) x‖
          ≤ ∫ t, (ρ n).normed volume t * M := hconv_le
        _ = (∫ t, (ρ n).normed volume t) * M := integral_mul_const _ _
        _ = M := by rw [(ρ n).integral_normed, one_mul]
    · rw [indicator_of_notMem hx]
      have hzero : ∫ t, (ρ n).normed volume t • ∇ ψ (x - t) = 0 := by
        refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        by_cases ht : t ∈ tsupport ((ρ n).normed volume)
        · have ht_norm : ‖t‖ ≤ 1 := by
            have hmem : t ∈ closedBall (0 : Euclid3) (ρ n).rOut := by
              rwa [← (ρ n).tsupport_normed_eq (μ := volume)]
            rw [mem_closedBall_zero_iff] at hmem
            exact hmem.trans (hρ_le n)
          have hxt : x - t ∉ tsupport ψ := fun hmem ↦ by
            have hx_gt : R₁ < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
            have hxt_le : ‖x - t‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hmem
            have : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by simpa using norm_add_le (x - t) t
            linarith [le_max_left R 0]
          have hgrad0 : ∇ ψ (x - t) = 0 := by
            have hev : ψ =ᶠ[𝓝 (x - t)] 0 := by
              rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
              exact ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl.mem_nhds hxt,
                fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
            exact hev.gradient_eq.trans (gradient_fun_const (x - t) (0 : ℝ))
          simp [hgrad0]
        · simp [image_eq_zero_of_notMem_tsupport ht]
      change ‖∫ t, (ρ n).normed volume t • ∇ ψ (x - t)‖ ≤ 0
      rw [hzero, norm_zero]
  -- Pointwise convergence `∇ (ψn n) x → ∇ ψ x`.
  have hgrad_lim : ∀ x, Tendsto (fun n ↦ ∇ (ψn n) x) atTop (𝓝 (∇ ψ x)) := fun x ↦ by
    simp_rw [hgrad_ψn]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hρ_lim hgrad_cont x
  -- Dominated convergence on `Ω`.
  let bound : Euclid3 → ℝ :=
    fun x ↦ ‖g x‖ * (closedBall (0 : Euclid3) R₁).indicator (fun _ ↦ M) x
  have hbound_int : Integrable bound (volume.restrict Ω) := by
    have hrest : (volume.restrict Ω).restrict (closedBall (0 : Euclid3) R₁) =
        volume.restrict (Ω ∩ closedBall (0 : Euclid3) R₁) := by
      rw [Measure.restrict_restrict isClosed_closedBall.measurableSet, inter_comm]
    have hg_loc : IntegrableOn g (Ω ∩ closedBall (0 : Euclid3) R₁) volume := by
      have hfin : IsFiniteMeasure (volume.restrict (Ω ∩ closedBall (0 : Euclid3) R₁)) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top⟩
      have hg_sub : MemLp g (ENNReal.ofReal q)
          (volume.restrict (Ω ∩ closedBall (0 : Euclid3) R₁)) := by
        rw [← hrest]
        exact hg.restrict (closedBall (0 : Euclid3) R₁)
      exact hg_sub.integrable hq_ge1
    have hnorm_ind : Integrable
        ((closedBall (0 : Euclid3) R₁).indicator (fun x ↦ ‖g x‖ * M)) (volume.restrict Ω) := by
      rw [integrable_indicator_iff isClosed_closedBall.measurableSet, IntegrableOn, hrest]
      exact hg_loc.norm.mul_const M
    refine hnorm_ind.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ closedBall (0 : Euclid3) R₁ <;> simp [bound, hx]
  have hlim_int : Tendsto (fun n ↦ ∫ x in Ω, ⟪g x, ∇ (ψn n) x⟫_ℝ) atTop
      (𝓝 (∫ x in Ω, ⟪g x, ∇ ψ x⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun n ↦ hg.aestronglyMeasurable.inner
        ((InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp
          ((hψn_cd n).continuous_fderiv (by simp))).aestronglyMeasurable)
      hbound_int
      (fun n ↦ ae_of_all _ fun x ↦ (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hgrad_bd n x) (norm_nonneg _)))
      (ae_of_all _ fun x ↦ tendsto_const_nhds.inner (hgrad_lim x))
  have hconst : (fun n ↦ ∫ x in Ω, ⟪g x, ∇ (ψn n) x⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
    funext hψn_neum
  rw [hconst] at hlim_int
  exact tendsto_nhds_unique hlim_int tendsto_const_nhds

end MollificationUpgrade

/-! ### Section 2: Coordinate Split and Orthogonal-at-Origin Boundary Flattening -/

section BoundaryFlattening

/-- Two-dimensional tangential Euclidean space $\mathbb{R}^2$. -/
abbrev Euclid2 := EuclideanSpace ℝ (Fin 2)

/-- Split normal-tangential three-dimensional Euclidean space $\mathbb{R} \times \mathbb{R}^2$
with the $\ell^2$ norm. -/
abbrev Half3 := WithLp 2 (ℝ × Euclid2)

/-- Linear isometry equivalence identifying `(t, y') ∈ WithLp 2 (ℝ × Euclid2)` with
`![y' 0, y' 1, t] ∈ Euclid3`. -/
def splitEquiv : Half3 ≃ₗᵢ[ℝ] Euclid3 where
  toFun p := WithLp.toLp 2 ![p.snd 0, p.snd 1, p.fst]
  invFun y := WithLp.toLp 2 (y 2, WithLp.toLp 2 ![y 0, y 1])
  left_inv p := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> rfl
  right_inv y := by
    ext i; fin_cases i <;> rfl
  map_add' p q := by
    ext i; fin_cases i <;> rfl
  map_smul' c p := by
    ext i; fin_cases i <;> rfl
  norm_map' p := by
    change ‖WithLp.toLp 2 ![p.snd 0, p.snd 1, p.fst]‖ = ‖p‖
    have h1 : ‖WithLp.toLp 2 ![p.snd 0, p.snd 1, p.fst]‖ ^ 2 =
        ‖p.snd 0‖ ^ 2 + ‖p.snd 1‖ ^ 2 + ‖p.fst‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three]
    have h2 : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + (‖p.snd 0‖ ^ 2 + ‖p.snd 1‖ ^ 2) := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two]
    have hsq : ‖WithLp.toLp 2 ![p.snd 0, p.snd 1, p.fst]‖ ^ 2 = ‖p‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![p.snd 0, p.snd 1, p.fst]), norm_nonneg p]

/-- Evaluation formula for `splitEquiv`. -/
@[simp]
theorem splitEquiv_apply (p : Half3) :
    splitEquiv p = WithLp.toLp 2 ![p.snd 0, p.snd 1, p.fst] := by rfl

/-- Evaluation formula for `splitEquiv.symm`. -/
@[simp]
theorem splitEquiv_symm_apply (y : Euclid3) :
    splitEquiv.symm y = WithLp.toLp 2 (y 2, WithLp.toLp 2 ![y 0, y 1]) := by rfl

private lemma tangentialCoord_splitEquiv (p : Half3) :
    tangentialCoord (splitEquiv p) = p.snd := by
  ext i; fin_cases i <;> simp [splitEquiv, tangentialCoord_apply]

private lemma verticalCoord_splitEquiv (p : Half3) :
    verticalCoord (splitEquiv p) = p.fst := by
  simp [splitEquiv, verticalCoord_apply_of_pos]

/-- Explicit linear shear `S(t, h) = (α t, h - ((α(α+1))⁻¹ ⟪v, h⟫ + α⁻¹ t) • v)` chosen so that
`(graphFlatteningL (innerSL ℝ v)).symm ∘ S` is an orthogonal isometry of `Half3`. -/
private def orthoShear (v : Euclid2) : Half3 ≃L[ℝ] Half3 :=
  let α : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
  have hα_ge1 : 1 ≤ α := by
    have : (1 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    simp [α]
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
  have hα1_pos : 0 < α + 1 := by linarith
  have hv_sq : ‖v‖ ^ 2 = α ^ 2 - 1 := by
    have hsq : α ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
    linarith
  have hlin : Half3 ≃ₗ[ℝ] Half3 :=
    { toFun := fun p ↦ WithLp.toLp 2
        (α * p.fst, p.snd - ((α * (α + 1))⁻¹ * ⟪v, p.snd⟫_ℝ + α⁻¹ * p.fst) • v)
      invFun := fun q ↦ WithLp.toLp 2
        (α⁻¹ * q.fst, q.snd + ((α + 1)⁻¹ * ⟪v, q.snd⟫_ℝ + α⁻¹ * q.fst) • v)
      map_add' := fun p₁ p₂ ↦ by
        apply (WithLp.ext_iff 2).2
        apply Prod.ext
        · change α * (p₁.fst + p₂.fst) = α * p₁.fst + α * p₂.fst; ring
        · change (p₁.snd + p₂.snd) -
              ((α * (α + 1))⁻¹ * ⟪v, p₁.snd + p₂.snd⟫_ℝ + α⁻¹ * (p₁.fst + p₂.fst)) • v =
            (p₁.snd - ((α * (α + 1))⁻¹ * ⟪v, p₁.snd⟫_ℝ + α⁻¹ * p₁.fst) • v) +
            (p₂.snd - ((α * (α + 1))⁻¹ * ⟪v, p₂.snd⟫_ℝ + α⁻¹ * p₂.fst) • v)
          rw [inner_add_right]
          module
      map_smul' := fun c p ↦ by
        apply (WithLp.ext_iff 2).2
        apply Prod.ext
        · change α * (c * p.fst) = c * (α * p.fst); ring
        · change c • p.snd - ((α * (α + 1))⁻¹ * ⟪v, c • p.snd⟫_ℝ + α⁻¹ * (c * p.fst)) • v =
            c • (p.snd - ((α * (α + 1))⁻¹ * ⟪v, p.snd⟫_ℝ + α⁻¹ * p.fst) • v)
          rw [real_inner_smul_right]
          module
      left_inv := fun p ↦ by
        apply (WithLp.ext_iff 2).2
        apply Prod.ext
        · change α⁻¹ * (α * p.fst) = p.fst; field_simp [hα_pos.ne']
        · change (p.snd - ((α * (α + 1))⁻¹ * ⟪v, p.snd⟫_ℝ + α⁻¹ * p.fst) • v) +
              ((α + 1)⁻¹ * ⟪v, p.snd - ((α * (α + 1))⁻¹ * ⟪v, p.snd⟫_ℝ + α⁻¹ * p.fst) • v⟫_ℝ +
                α⁻¹ * (α * p.fst)) • v = p.snd
          have hinner : ⟪v, p.snd - ((α * (α + 1))⁻¹ * ⟪v, p.snd⟫_ℝ + α⁻¹ * p.fst) • v⟫_ℝ =
              α⁻¹ * ⟪v, p.snd⟫_ℝ - (α - α⁻¹) * p.fst := by
            rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_sq]
            field_simp [hα_pos.ne', hα1_pos.ne']
            ring
          rw [hinner, sub_add_eq_add_sub, add_sub_assoc]
          have hcoeff : ((α + 1)⁻¹ * (α⁻¹ * ⟪v, p.snd⟫_ℝ - (α - α⁻¹) * p.fst) +
              α⁻¹ * (α * p.fst)) = (α * (α + 1))⁻¹ * ⟪v, p.snd⟫_ℝ + α⁻¹ * p.fst := by
            field_simp [hα_pos.ne', hα1_pos.ne']
            ring
          rw [hcoeff, sub_self, add_zero]
      right_inv := fun q ↦ by
        apply (WithLp.ext_iff 2).2
        apply Prod.ext
        · change α * (α⁻¹ * q.fst) = q.fst; field_simp [hα_pos.ne']
        · change (q.snd + ((α + 1)⁻¹ * ⟪v, q.snd⟫_ℝ + α⁻¹ * q.fst) • v) -
              ((α * (α + 1))⁻¹ * ⟪v, q.snd + ((α + 1)⁻¹ * ⟪v, q.snd⟫_ℝ + α⁻¹ * q.fst) • v⟫_ℝ +
                α⁻¹ * (α⁻¹ * q.fst)) • v = q.snd
          have hinner : ⟪v, q.snd + ((α + 1)⁻¹ * ⟪v, q.snd⟫_ℝ + α⁻¹ * q.fst) • v⟫_ℝ =
              α * ⟪v, q.snd⟫_ℝ + (α - α⁻¹) * q.fst := by
            rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_sq]
            field_simp [hα_pos.ne', hα1_pos.ne']
            ring
          rw [hinner, add_sub_assoc]
          have hcoeff : (α * (α + 1))⁻¹ * (α * ⟪v, q.snd⟫_ℝ + (α - α⁻¹) * q.fst) +
              α⁻¹ * (α⁻¹ * q.fst) = (α + 1)⁻¹ * ⟪v, q.snd⟫_ℝ + α⁻¹ * q.fst := by
            field_simp [hα_pos.ne', hα1_pos.ne']
            ring
          rw [hcoeff, sub_self, add_zero] }
  hlin.toContinuousLinearEquiv

private lemma orthoShear_fst (v : Euclid2) (p : Half3) :
    (orthoShear v p).fst = Real.sqrt (1 + ‖v‖ ^ 2) * p.fst := rfl

private lemma orthoShear_snd (v : Euclid2) (p : Half3) :
    (orthoShear v p).snd =
      let α := Real.sqrt (1 + ‖v‖ ^ 2)
      p.snd - ((α * (α + 1))⁻¹ * ⟪v, p.snd⟫_ℝ + α⁻¹ * p.fst) • v := rfl

/-- The linear composition `(graphFlatteningL (innerSL ℝ v)).symm ∘ orthoShear v` is an exact
linear isometry equivalence on `Half3`. -/
private def orthoShearCompIso (v : Euclid2) : Half3 ≃ₗᵢ[ℝ] Half3 :=
  let L : Half3 ≃L[ℝ] Half3 := (orthoShear v).trans (graphFlatteningL (innerSL ℝ v)).symm
  { toLinearEquiv := L.toLinearEquiv
    norm_map' := fun p ↦ by
      let α : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
      have hα_ge1 : 1 ≤ α := by simp [α]
      have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
      have hα1_pos : 0 < α + 1 := by linarith
      have hv_sq : ‖v‖ ^ 2 = α ^ 2 - 1 := by
        have hsq : α ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
        linarith
      let c : ℝ := (α * (α + 1))⁻¹ * ⟪v, p.snd⟫_ℝ + α⁻¹ * p.fst
      have hL_apply : L p = WithLp.toLp 2
          ((orthoShear v p).fst + ⟪v, (orthoShear v p).snd⟫_ℝ, (orthoShear v p).snd) := by
        simp [L, sub_eq_add_neg, innerSL_apply_apply]
      have hfst : (L p).fst = α⁻¹ * (p.fst + ⟪v, p.snd⟫_ℝ) := by
        rw [hL_apply, WithLp.toLp_fst, orthoShear_fst, orthoShear_snd]
        dsimp only
        have hα_def : Real.sqrt (1 + ‖v‖ ^ 2) = α := rfl
        rw [hα_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_sq]
        field_simp [hα_pos.ne', hα1_pos.ne']
        ring
      have hsnd : (L p).snd = p.snd - c • v := by
        rw [hL_apply, WithLp.toLp_snd, orthoShear_snd]
      have hsq_snd :
          ‖p.snd - c • v‖ ^ 2 =
            ‖p.snd‖ ^ 2 - 2 * c * ⟪v, p.snd⟫_ℝ + c ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm]
        ring
      have hsq : ‖L p‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd, hsq_snd,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hv_sq]
        dsimp only [c]
        field_simp [hα_pos.ne', hα1_pos.ne']
        ring
      change ‖L p‖ = ‖p‖
      nlinarith [norm_nonneg (L p), norm_nonneg p] }

private lemma measurePreserving_orthoShear (v : Euclid2) :
    MeasurePreserving (orthoShear v) volume volume := by
  have hfl : MeasurePreserving (graphFlatteningL (innerSL ℝ v)) volume volume := by
    have hfun : (graphFlatteningL (innerSL ℝ v) : Half3 → Half3) =
        graphFlattening (fun y' : Euclid2 ↦ innerSL ℝ v y') (innerSL ℝ v).continuous := by
      ext p; simp
    rw [hfun]
    exact measurePreserving_graphFlattening _ (innerSL ℝ v).continuous
  have hcomp : (orthoShear v : Half3 → Half3) =
      (graphFlatteningL (innerSL ℝ v)) ∘ (orthoShearCompIso v) := by
    funext p
    change orthoShear v p = (graphFlatteningL (innerSL ℝ v))
      ((graphFlatteningL (innerSL ℝ v)).symm (orthoShear v p))
    rw [(graphFlatteningL (innerSL ℝ v)).apply_symm_apply]
  rw [hcomp]
  exact hfl.comp (orthoShearCompIso v).measurePreserving

private lemma norm_graphFlatteningL_sub_le (L₁ L₂ : Euclid2 →L[ℝ] ℝ) :
    ‖(graphFlatteningL L₁ : Half3 →L[ℝ] Half3) - (graphFlatteningL L₂ : Half3 →L[ℝ] Half3)‖ ≤
      ‖L₁ - L₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q ↦ ?_
  have hfst : ((graphFlatteningL L₁ : Half3 →L[ℝ] Half3) q -
      (graphFlatteningL L₂ : Half3 →L[ℝ] Half3) q).fst = -(L₁ - L₂) q.snd := by
    change (graphFlatteningL L₁ q).fst - (graphFlatteningL L₂ q).fst = -(L₁ q.snd - L₂ q.snd)
    simp [graphFlatteningL_apply]
  have hsnd : ((graphFlatteningL L₁ : Half3 →L[ℝ] Half3) q -
      (graphFlatteningL L₂ : Half3 →L[ℝ] Half3) q).snd = 0 := by
    change (graphFlatteningL L₁ q).snd - (graphFlatteningL L₂ q).snd = 0
    simp [graphFlatteningL_apply]
  have hsq : ‖((graphFlatteningL L₁ : Half3 →L[ℝ] Half3) -
      (graphFlatteningL L₂ : Half3 →L[ℝ] Half3)) q‖ ^ 2 = |(L₁ - L₂) q.snd| ^ 2 := by
    change ‖(graphFlatteningL L₁ : Half3 →L[ℝ] Half3) q -
      (graphFlatteningL L₂ : Half3 →L[ℝ] Half3) q‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd, norm_zero, zero_pow two_ne_zero, add_zero,
      Real.norm_eq_abs, abs_neg]
  have hnorm_eq : ‖((graphFlatteningL L₁ : Half3 →L[ℝ] Half3) -
      (graphFlatteningL L₂ : Half3 →L[ℝ] Half3)) q‖ = |(L₁ - L₂) q.snd| := by
    nlinarith [norm_nonneg (((graphFlatteningL L₁ : Half3 →L[ℝ] Half3) -
      (graphFlatteningL L₂ : Half3 →L[ℝ] Half3)) q), abs_nonneg ((L₁ - L₂) q.snd)]
  have hqsnd : ‖q.snd‖ ≤ ‖q‖ := by
    have hqsq : ‖q.snd‖ ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖q.fst‖]
    nlinarith [norm_nonneg q.snd, norm_nonneg q]
  rw [hnorm_eq]
  exact ((L₁ - L₂).le_opNorm q.snd).trans
    (mul_le_mul_of_nonneg_left hqsnd (norm_nonneg _))

/-- Package for an orthogonal-at-origin measure-preserving $C^1$ boundary flattening around
a frontier point $z_0 \in \partial\Omega$ of a $C^{1,1}$ domain. -/
structure FlatBoundaryChart (Ω : Set Euclid3) (z₀ : Euclid3) where
  /-- Global measure-preserving $C^1$ homeomorphism $\Psi : \mathbb{R}\times\mathbb{R}^2 \simeq
  \mathbb{R}^3$. -/
  map : Half3 ≃ₜ Euclid3
  /-- Fréchet derivative $D\Psi(w)$ as a continuous linear equivalence. -/
  deriv : Half3 → (Half3 ≃L[ℝ] Euclid3)
  /-- Pulled-back elliptic tensor $A(w) = (D\Psi(w)^{-1})(D\Psi(w)^{-1})^\dagger$. -/
  tensor : Half3 → (Half3 →L[ℝ] Half3)
  /-- Positive ball radius on which $\Psi$ flattens $\Omega$ to the upper half-space. -/
  radius : ℝ
  /-- Positivity of `radius`. -/
  radius_pos : 0 < radius
  /-- Centering condition $\Psi(0) = z_0$. -/
  map_zero : map 0 = z₀
  /-- Lebesgue measure preservation of $\Psi$. -/
  mp : MeasurePreserving map volume volume
  /-- Global $C^1$ regularity of $\Psi$. -/
  contDiff_map : ContDiff ℝ 1 map
  /-- Global $C^1$ regularity of $\Psi^{-1}$. -/
  contDiff_symm : ContDiff ℝ 1 map.symm
  /-- Derivative identification `HasFDerivAt map (deriv w) w`. -/
  hasFDerivAt_map : ∀ w, HasFDerivAt map (deriv w : Half3 →L[ℝ] Euclid3) w
  /-- Formula for the pulled-back elliptic tensor. -/
  tensor_eq : ∀ w, tensor w =
    (deriv w).symm.toContinuousLinearMap.comp (deriv w).symm.toContinuousLinearMap.adjoint
  /-- Normalization $A(0) = I$ at the origin. -/
  tensor_zero : tensor 0 = ContinuousLinearMap.id ℝ Half3
  /-- Global continuity of $w \mapsto A(w)$. -/
  continuous_tensor : Continuous tensor
  /-- Uniform global operator-norm bound on $D\Psi$ and $(D\Psi)^{-1}$. -/
  derivBound : ℝ
  /-- Nonnegativity of `derivBound`. -/
  derivBound_nonneg : 0 ≤ derivBound
  /-- Uniform operator-norm bound on $D\Psi(w)$. -/
  norm_deriv_le : ∀ w, ‖(deriv w : Half3 →L[ℝ] Euclid3)‖ ≤ derivBound
  /-- Uniform operator-norm bound on $(D\Psi(w))^{-1}$. -/
  norm_deriv_symm_le : ∀ w, ‖((deriv w).symm : Euclid3 →L[ℝ] Half3)‖ ≤ derivBound
  /-- Local flattening equivalence $\Psi(w) \in \Omega \iff w_1 > 0$ on $B(0, \mathrm{radius})$. -/
  mem_iff : ∀ w ∈ ball (0 : Half3) radius, map w ∈ Ω ↔ 0 < w.fst

/-- Construct an orthogonal-at-origin measure-preserving $C^{1,1}$ boundary flattening chart at
any boundary point $z_0 \in \partial\Omega$ of a uniformly $C^{1,1}$ exterior domain, together
with the linear isometry $Q = D\Psi(0)$ and a global Lipschitz constant $L$ for both
$w \mapsto D\Psi(w)$ and $w \mapsto D\Psi(w)^{-1}$. -/
theorem exists_flatBoundaryChart_c11 {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    {z₀ : Euclid3} (hz₀ : z₀ ∈ frontier Ω) :
    ∃ (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (L : ℝ≥0),
      (fc.deriv 0 : Half3 →L[ℝ] Euclid3) = Q.toContinuousLinearMap ∧
      LipschitzWith L (fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3)) ∧
      LipschitzWith L (fun w ↦ ((fc.deriv w).symm : Euclid3 →L[ℝ] Half3)) := by
  obtain ⟨r₀, M, hck⟩ := hΩ.hasCkHolderBoundary
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, hψ0, hψ1, hbd, hhold, hmatch⟩ := hcharts z₀ hz₀
  let ψ : Euclid2 → ℝ := C.profile
  have hψ_cd1 : ContDiff ℝ 1 ψ := hψ1
  have hψ_cont : Continuous ψ := hψ_cd1.continuous
  have hψ_fd_bd : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ M := fun y' ↦ by
    rw [← norm_iteratedFDeriv_one]; exact hbd 1 le_rfl y'
  have hψ_fd_lip : LipschitzWith M.toNNReal (fderiv ℝ ψ) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM.le]
    have hcur : ∀ x, continuousMultilinearCurryFin1 ℝ Euclid2 ℝ (iteratedFDeriv ℝ 1 ψ x) =
        fderiv ℝ ψ x := fun x ↦ by
      ext h
      simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rw [← hcur a, ← hcur b, ← map_sub, LinearIsometryEquiv.norm_map]
    simpa only [Real.rpow_one] using hhold zero_lt_one a b
  let v : Euclid2 := (InnerProductSpace.toDual ℝ Euclid2).symm (fderiv ℝ ψ 0)
  have hv_eq : innerSL ℝ v = fderiv ℝ ψ 0 := by
    ext h; simp [v, innerSL_apply_apply]
  let S : Half3 ≃L[ℝ] Half3 := orthoShear v
  let Φ : Half3 ≃ₜ Half3 := (graphFlattening ψ hψ_cont).symm
  let fromCoordHomeo : Euclid3 ≃ₜ Euclid3 :=
    C.rotation.symm.toHomeomorph.trans (Homeomorph.addLeft C.center)
  let Ψ : Half3 ≃ₜ Euclid3 :=
    ((S.toHomeomorph.trans Φ).trans splitEquiv.toHomeomorph).trans fromCoordHomeo
  have hΨ_apply : ∀ w, Ψ w = C.fromCoord (splitEquiv (Φ (S w))) := fun w ↦ by
    simp [Ψ, fromCoordHomeo, BoundaryGraphChart.fromCoord_apply]
  have hΨ_zero : Ψ 0 = z₀ := by
    rw [hΨ_apply, map_zero]
    have hΦ0 : Φ 0 = 0 := by
      simp [Φ, graphFlattening_symm_apply, ψ, hψ0]
    rw [hΦ0, map_zero, BoundaryGraphChart.fromCoord_apply, map_zero, add_zero, hcent]
  have hΨ_mp : MeasurePreserving Ψ volume volume := by
    have hfrom_mp : MeasurePreserving fromCoordHomeo volume volume :=
      (measurePreserving_add_left volume C.center).comp C.rotation.symm.measurePreserving
    have hcomp : (Ψ : Half3 → Euclid3) =
        fromCoordHomeo ∘ splitEquiv ∘ Φ ∘ S := rfl
    rw [hcomp]
    exact hfrom_mp.comp (splitEquiv.measurePreserving.comp
      ((measurePreserving_graphFlattening_symm ψ hψ_cont).comp (measurePreserving_orthoShear v)))
  have hΨ_cd : ContDiff ℝ 1 Ψ := by
    have h1 : ContDiff ℝ 1 (fun w : Half3 ↦ Φ (S w)) :=
      (contDiff_graphFlattening_symm hψ_cd1).comp S.contDiff
    have h2 : ContDiff ℝ 1 (fun w : Half3 ↦ splitEquiv (Φ (S w))) :=
      splitEquiv.toContinuousLinearEquiv.contDiff.comp h1
    exact contDiff_const.add (C.rotation.symm.toContinuousLinearEquiv.contDiff.comp h2)
  have hΨ_symm_cd : ContDiff ℝ 1 Ψ.symm := by
    have hsymm_eq : (Ψ.symm : Euclid3 → Half3) =
        fun x ↦ S.symm (graphFlattening ψ hψ_cont (splitEquiv.symm (C.toCoord x))) := by
      ext x
      apply Ψ.injective
      rw [Ψ.apply_symm_apply, hΨ_apply, S.apply_symm_apply]
      change x = C.fromCoord (splitEquiv ((graphFlattening ψ hψ_cont).symm
        (graphFlattening ψ hψ_cont (splitEquiv.symm (C.toCoord x)))))
      rw [(graphFlattening ψ hψ_cont).symm_apply_apply, splitEquiv.apply_symm_apply,
        C.fromCoord_toCoord]
    rw [hsymm_eq]
    have htoCoord : ContDiff ℝ 1 C.toCoord := by
      have hfn : C.toCoord = fun x ↦ C.rotation (x - C.center) := funext C.toCoord_apply
      rw [hfn]
      exact C.rotation.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)
    exact S.symm.contDiff.comp ((contDiff_graphFlattening hψ_cd1).comp
      (splitEquiv.symm.toContinuousLinearEquiv.contDiff.comp htoCoord))
  let DΨ : Half3 → (Half3 ≃L[ℝ] Euclid3) := fun w ↦
    S.trans ((graphFlatteningL (fderiv ℝ ψ (S w).snd)).symm.trans
      (splitEquiv.toContinuousLinearEquiv.trans C.rotation.symm.toContinuousLinearEquiv))
  have hDΨ_hasFDeriv : ∀ w, HasFDerivAt Ψ (DΨ w : Half3 →L[ℝ] Euclid3) w := fun w ↦ by
    have hΦ_fd : HasFDerivAt Φ
        ((graphFlatteningL (fderiv ℝ ψ (S w).snd)).symm : Half3 →L[ℝ] Half3) (S w) := by
      have hneg : HasFDerivAt (-ψ) (-fderiv ℝ ψ (S w).snd) (S w).snd :=
        ((hψ_cd1.differentiable one_ne_zero) (S w).snd).hasFDerivAt.neg
      have hgf := hasFDerivAt_graphFlattening hψ_cont.neg hneg
      simpa only [Φ, graphFlattening_symm, graphFlatteningL_symm] using hgf
    have h1 := hΦ_fd.comp w (S.hasFDerivAt (x := w))
    have h2 := (splitEquiv.toContinuousLinearEquiv.hasFDerivAt (x := Φ (S w))).comp w h1
    have h3 := (C.rotation.symm.toContinuousLinearEquiv.hasFDerivAt
      (x := splitEquiv (Φ (S w)))).comp w h2
    have hfn : (Ψ : Half3 → Euclid3) =
        (fun _ ↦ C.center) + (C.rotation.symm ∘ splitEquiv ∘ Φ ∘ S) := by
      funext p
      simp [hΨ_apply, BoundaryGraphChart.fromCoord_apply]
    have hlin : (DΨ w : Half3 →L[ℝ] Euclid3) =
        0 + (C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).comp
          ((splitEquiv.toContinuousLinearEquiv : Half3 →L[ℝ] Euclid3).comp
            (((graphFlatteningL (fderiv ℝ ψ (S w).snd)).symm : Half3 →L[ℝ] Half3).comp
              (S : Half3 →L[ℝ] Half3))) := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp [DΨ]
    rw [hfn, hlin]
    exact (hasFDerivAt_const C.center w).add h3
  have hD0_iso : ∀ p : Half3, ‖DΨ 0 p‖ = ‖p‖ := fun p ↦ by
    change ‖C.rotation.symm (splitEquiv ((graphFlatteningL (fderiv ℝ ψ (S 0).snd)).symm (S p)))‖
      = ‖p‖
    rw [C.rotation.symm.norm_map, splitEquiv.norm_map, map_zero]
    change ‖(graphFlatteningL (fderiv ℝ ψ 0)).symm (orthoShear v p)‖ = ‖p‖
    rw [← hv_eq]
    exact (orthoShearCompIso v).norm_map p
  let e0 : Half3 ≃ₗᵢ[ℝ] Euclid3 :=
    { toLinearEquiv := (DΨ 0).toLinearEquiv
      norm_map' := hD0_iso }
  let A : Half3 → (Half3 →L[ℝ] Half3) := fun w ↦
    (DΨ w).symm.toContinuousLinearMap.comp (DΨ w).symm.toContinuousLinearMap.adjoint
  have hA0 : A 0 = ContinuousLinearMap.id ℝ Half3 := by
    have he0_symm : (DΨ 0).symm.toContinuousLinearMap = e0.symm.toContinuousLinearMap := rfl
    have hadj : e0.symm.toContinuousLinearMap.adjoint = e0.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun p ↦ ext_inner_right ℝ fun q ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (e0.inner_map_eq_flip p q).symm
    change (DΨ 0).symm.toContinuousLinearMap.comp (DΨ 0).symm.toContinuousLinearMap.adjoint = _
    rw [he0_symm, hadj]
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp
  -- Continuity and Lipschitz bounds for `DΨ` and `(DΨ)⁻¹`.
  have hcomp_lip : ∀ a b : Half3,
      ‖fderiv ℝ ψ (S a).snd - fderiv ℝ ψ (S b).snd‖ ≤
        (M * ‖(S : Half3 →L[ℝ] Half3)‖) * ‖a - b‖ := fun a b ↦ by
    have h1 : ‖fderiv ℝ ψ (S a).snd - fderiv ℝ ψ (S b).snd‖ ≤
        M * ‖(S a).snd - (S b).snd‖ := by
      simpa only [dist_eq_norm, Real.coe_toNNReal M hM.le] using
        hψ_fd_lip.dist_le_mul (S a).snd (S b).snd
    have h2 : ‖(S a).snd - (S b).snd‖ ≤ ‖S a - S b‖ := by
      have hsq : ‖(S a - S b).snd‖ ^ 2 ≤ ‖S a - S b‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖(S a - S b).fst‖]
      have hsub : (S a - S b).snd = (S a).snd - (S b).snd := rfl
      rw [← hsub]
      nlinarith [norm_nonneg (S a - S b).snd, norm_nonneg (S a - S b)]
    have h3 : ‖S a - S b‖ ≤ ‖(S : Half3 →L[ℝ] Half3)‖ * ‖a - b‖ := by
      rw [← map_sub]; exact (S : Half3 →L[ℝ] Half3).le_opNorm (a - b)
    calc ‖fderiv ℝ ψ (S a).snd - fderiv ℝ ψ (S b).snd‖
        ≤ M * ‖(S a).snd - (S b).snd‖ := h1
      _ ≤ M * (‖(S : Half3 →L[ℝ] Half3)‖ * ‖a - b‖) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) hM.le
      _ = (M * ‖(S : Half3 →L[ℝ] Half3)‖) * ‖a - b‖ := by ring
  let cBase : ℝ := M * ‖(S : Half3 →L[ℝ] Half3)‖
  let L : ℝ≥0 :=
    (max (cBase * ‖(S : Half3 →L[ℝ] Half3)‖) (‖(S.symm : Half3 →L[ℝ] Half3)‖ * cBase)).toNNReal
  have hL_fwd : cBase * ‖(S : Half3 →L[ℝ] Half3)‖ ≤ (L : ℝ) := by
    rw [Real.coe_toNNReal _ (le_trans (by positivity) (le_max_left _ _))]
    exact le_max_left _ _
  have hL_symm : ‖(S.symm : Half3 →L[ℝ] Half3)‖ * cBase ≤ (L : ℝ) := by
    rw [Real.coe_toNNReal _ (le_trans (by positivity) (le_max_left _ _))]
    exact le_max_right _ _
  have hDΨ_lip : LipschitzWith L (fun w ↦ (DΨ w : Half3 →L[ℝ] Euclid3)) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
    have hdiff : ((DΨ a : Half3 →L[ℝ] Euclid3) - (DΨ b : Half3 →L[ℝ] Euclid3)) p =
        C.rotation.symm (splitEquiv
          (((graphFlatteningL (-fderiv ℝ ψ (S a).snd) : Half3 →L[ℝ] Half3) -
            (graphFlatteningL (-fderiv ℝ ψ (S b).snd) : Half3 →L[ℝ] Half3)) (S p))) := by
      change DΨ a p - DΨ b p = _
      simp only [DΨ, ContinuousLinearEquiv.trans_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, graphFlatteningL_symm,
        sub_apply, map_sub]
      rfl
    rw [hdiff, C.rotation.symm.norm_map, splitEquiv.norm_map]
    have h1 := ((graphFlatteningL (-fderiv ℝ ψ (S a).snd) : Half3 →L[ℝ] Half3) -
      (graphFlatteningL (-fderiv ℝ ψ (S b).snd) : Half3 →L[ℝ] Half3)).le_opNorm (S p)
    have h2 : ‖(graphFlatteningL (-fderiv ℝ ψ (S a).snd) : Half3 →L[ℝ] Half3) -
        (graphFlatteningL (-fderiv ℝ ψ (S b).snd) : Half3 →L[ℝ] Half3)‖ ≤
        ‖fderiv ℝ ψ (S a).snd - fderiv ℝ ψ (S b).snd‖ :=
      (norm_graphFlatteningL_sub_le _ _).trans_eq (by rw [neg_sub_neg, norm_sub_rev])
    have h3 : ‖S p‖ ≤ ‖(S : Half3 →L[ℝ] Half3)‖ * ‖p‖ := (S : Half3 →L[ℝ] Half3).le_opNorm p
    calc _ ≤ ‖fderiv ℝ ψ (S a).snd - fderiv ℝ ψ (S b).snd‖ * ‖S p‖ :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ (cBase * ‖a - b‖) * (‖(S : Half3 →L[ℝ] Half3)‖ * ‖p‖) :=
          mul_le_mul (hcomp_lip a b) h3 (norm_nonneg _) (by positivity)
      _ = (cBase * ‖(S : Half3 →L[ℝ] Half3)‖) * ‖a - b‖ * ‖p‖ := by ring
      _ ≤ (L : ℝ) * ‖a - b‖ * ‖p‖ := by gcongr
  have hDΨ_symm_lip : LipschitzWith L (fun w ↦ ((DΨ w).symm : Euclid3 →L[ℝ] Half3)) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hdiff : (((DΨ a).symm : Euclid3 →L[ℝ] Half3) - ((DΨ b).symm : Euclid3 →L[ℝ] Half3)) x =
        S.symm (((graphFlatteningL (fderiv ℝ ψ (S a).snd) : Half3 →L[ℝ] Half3) -
          (graphFlatteningL (fderiv ℝ ψ (S b).snd) : Half3 →L[ℝ] Half3))
          (splitEquiv.symm (C.rotation x))) := by
      change (DΨ a).symm x - (DΨ b).symm x = _
      simp only [DΨ, ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
        sub_apply, map_sub]
      rfl
    rw [hdiff]
    let dG : Half3 →L[ℝ] Half3 :=
      (graphFlatteningL (fderiv ℝ ψ (S a).snd) : Half3 →L[ℝ] Half3) -
        (graphFlatteningL (fderiv ℝ ψ (S b).snd) : Half3 →L[ℝ] Half3)
    have h1 := (S.symm : Half3 →L[ℝ] Half3).le_opNorm (dG (splitEquiv.symm (C.rotation x)))
    have h2 := dG.le_opNorm (splitEquiv.symm (C.rotation x))
    have h3 : ‖dG‖ ≤ ‖fderiv ℝ ψ (S a).snd - fderiv ℝ ψ (S b).snd‖ :=
      norm_graphFlatteningL_sub_le (fderiv ℝ ψ (S a).snd) (fderiv ℝ ψ (S b).snd)
    have hn : ‖splitEquiv.symm (C.rotation x)‖ = ‖x‖ := by
      rw [splitEquiv.symm.norm_map, C.rotation.norm_map]
    calc _ ≤ ‖(S.symm : Half3 →L[ℝ] Half3)‖ *
          (‖fderiv ℝ ψ (S a).snd - fderiv ℝ ψ (S b).snd‖ * ‖x‖) := by
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [← hn]
          exact h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      _ ≤ ‖(S.symm : Half3 →L[ℝ] Half3)‖ * ((cBase * ‖a - b‖) * ‖x‖) := by
          gcongr; exact hcomp_lip a b
      _ = (‖(S.symm : Half3 →L[ℝ] Half3)‖ * cBase) * ‖a - b‖ * ‖x‖ := by ring
      _ ≤ (L : ℝ) * ‖a - b‖ * ‖x‖ := by gcongr
  have hDΨ_symm_cont : Continuous fun w ↦ ((DΨ w).symm : Euclid3 →L[ℝ] Half3) :=
    hDΨ_symm_lip.continuous
  have hA_cont : Continuous A := by
    have hadj_cont : Continuous fun w ↦ ((DΨ w).symm : Euclid3 →L[ℝ] Half3).adjoint :=
      ContinuousLinearMap.adjoint.continuous.comp hDΨ_symm_cont
    exact (ContinuousLinearMap.compL ℝ Half3 Euclid3 Half3).continuous₂.comp
      (hDΨ_symm_cont.prodMk hadj_cont)
  -- Uniform global bounds on `DΨ w` and `(DΨ w).symm`.
  let B : ℝ := max (‖(S : Half3 →L[ℝ] Half3)‖ * (1 + M)) (‖(S.symm : Half3 →L[ℝ] Half3)‖ * (1 + M))
  have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have hnorm_DΨ : ∀ w, ‖(DΨ w : Half3 →L[ℝ] Euclid3)‖ ≤ B := fun w ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun p ↦ ?_
    change ‖C.rotation.symm (splitEquiv ((graphFlatteningL (fderiv ℝ ψ (S w).snd)).symm (S p)))‖ ≤
      B * ‖p‖
    rw [C.rotation.symm.norm_map, splitEquiv.norm_map, graphFlatteningL_symm]
    have h1 := norm_graphFlatteningL_le (-fderiv ℝ ψ (S w).snd)
    rw [norm_neg] at h1
    have h2 : ‖(graphFlatteningL (-fderiv ℝ ψ (S w).snd) : Half3 →L[ℝ] Half3) (S p)‖ ≤
        (1 + M) * ‖S p‖ :=
      ((graphFlatteningL (-fderiv ℝ ψ (S w).snd) : Half3 →L[ℝ] Half3).le_opNorm (S p)).trans
        (mul_le_mul_of_nonneg_right (h1.trans (by linarith [hψ_fd_bd (S w).snd])) (norm_nonneg _))
    have h3 : ‖S p‖ ≤ ‖(S : Half3 →L[ℝ] Half3)‖ * ‖p‖ := (S : Half3 →L[ℝ] Half3).le_opNorm p
    calc ‖(graphFlatteningL (-fderiv ℝ ψ (S w).snd) : Half3 →L[ℝ] Half3) (S p)‖
        ≤ (1 + M) * (‖(S : Half3 →L[ℝ] Half3)‖ * ‖p‖) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = (‖(S : Half3 →L[ℝ] Half3)‖ * (1 + M)) * ‖p‖ := by ring
      _ ≤ B * ‖p‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hnorm_DΨ_symm : ∀ w, ‖((DΨ w).symm : Euclid3 →L[ℝ] Half3)‖ ≤ B := fun w ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun x ↦ ?_
    change ‖S.symm (graphFlatteningL (fderiv ℝ ψ (S w).snd) (splitEquiv.symm (C.rotation x)))‖ ≤
      B * ‖x‖
    have h1 := norm_graphFlatteningL_le (fderiv ℝ ψ (S w).snd)
    have h2 : ‖S.symm (graphFlatteningL (fderiv ℝ ψ (S w).snd) (splitEquiv.symm (C.rotation x)))‖ ≤
        ‖(S.symm : Half3 →L[ℝ] Half3)‖ *
          ‖graphFlatteningL (fderiv ℝ ψ (S w).snd) (splitEquiv.symm (C.rotation x))‖ :=
      (S.symm : Half3 →L[ℝ] Half3).le_opNorm _
    have h3 : ‖graphFlatteningL (fderiv ℝ ψ (S w).snd) (splitEquiv.symm (C.rotation x))‖ ≤
        (1 + M) * ‖x‖ := by
      have hn : ‖splitEquiv.symm (C.rotation x)‖ = ‖x‖ := by
        rw [splitEquiv.symm.norm_map, C.rotation.norm_map]
      calc ‖(graphFlatteningL (fderiv ℝ ψ (S w).snd) : Half3 →L[ℝ] Half3)
              (splitEquiv.symm (C.rotation x))‖
          ≤ ‖(graphFlatteningL (fderiv ℝ ψ (S w).snd) : Half3 →L[ℝ] Half3)‖ *
              ‖splitEquiv.symm (C.rotation x)‖ :=
            (graphFlatteningL (fderiv ℝ ψ (S w).snd) : Half3 →L[ℝ] Half3).le_opNorm _
        _ ≤ (1 + M) * ‖x‖ := by
            rw [hn]; exact mul_le_mul_of_nonneg_right (h1.trans (by linarith [hψ_fd_bd (S w).snd]))
              (norm_nonneg _)
    calc ‖S.symm (graphFlatteningL (fderiv ℝ ψ (S w).snd) (splitEquiv.symm (C.rotation x)))‖
        ≤ ‖(S.symm : Half3 →L[ℝ] Half3)‖ * ((1 + M) * ‖x‖) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      _ = (‖(S.symm : Half3 →L[ℝ] Half3)‖ * (1 + M)) * ‖x‖ := by ring
      _ ≤ B * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  -- Radius `r₁ > 0` so `ball 0 r₁` maps into `boundaryCylinder 3 r₀ M`.
  have htang_cont : Continuous (@tangentialCoord 3) := by
    have hfn : (@tangentialCoord 3) = fun y ↦ (splitEquiv.symm y).snd := by
      funext y
      have := tangentialCoord_splitEquiv (splitEquiv.symm y)
      rwa [splitEquiv.apply_symm_apply] at this
    rw [hfn]
    exact (WithLp.sndL 2 ℝ ℝ Euclid2).continuous.comp splitEquiv.symm.continuous
  have hcyl_open : IsOpen (boundaryCylinder 3 r₀ M) := by
    have h1 : IsOpen {y : Euclid3 | ‖tangentialCoord y‖ < r₀} :=
      isOpen_lt (continuous_norm.comp htang_cont) continuous_const
    have h2 : IsOpen {y : Euclid3 | |verticalCoord y| < (2 * M + 2) * r₀} :=
      isOpen_lt (continuous_abs.comp (continuous_verticalCoord 3)) continuous_const
    have hEq : boundaryCylinder 3 r₀ M =
        {y : Euclid3 | ‖tangentialCoord y‖ < r₀} ∩
          {y : Euclid3 | |verticalCoord y| < (2 * M + 2) * r₀} := by
      ext y; simp [mem_boundaryCylinder]
    rw [hEq]
    exact h1.inter h2
  have h0_in_cyl : splitEquiv (Φ (S 0)) ∈ boundaryCylinder 3 r₀ M := by
    have hΦ0 : Φ (S 0) = 0 := by
      rw [map_zero]
      simp [Φ, graphFlattening_symm_apply, ψ, hψ0]
    have ht0 : tangentialCoord (0 : Euclid3) = 0 := by
      ext i; simp [tangentialCoord_apply]
    rw [hΦ0, map_zero, mem_boundaryCylinder, ht0]
    refine ⟨by simpa using hr₀, ?_⟩
    simp; nlinarith
  have hpre_open : IsOpen ((fun w : Half3 ↦ splitEquiv (Φ (S w))) ⁻¹' boundaryCylinder 3 r₀ M) :=
    hcyl_open.preimage (splitEquiv.continuous.comp (Φ.continuous.comp S.continuous))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_in_cyl
  have hmem_iff : ∀ w ∈ ball (0 : Half3) r₁, Ψ w ∈ Ω ↔ 0 < w.fst := fun w hw ↦ by
    have hcyl : splitEquiv (Φ (S w)) ∈ boundaryCylinder 3 r₀ M := hr₁_sub hw
    have hto : C.toCoord (Ψ w) = splitEquiv (Φ (S w)) := by
      rw [hΨ_apply, C.toCoord_fromCoord]
    have hiff1 : Ψ w ∈ Ω ↔ C.toCoord (Ψ w) ∈ C.toCoord '' Ω ∩ boundaryCylinder 3 r₀ M := by
      rw [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, hto]
      exact ⟨fun h ↦ ⟨h, hcyl⟩, fun h ↦ h.1⟩
    rw [BoundaryGraphChart.matchesCylinder_iff] at hmatch
    rw [hiff1, hmatch.1, mem_ofPred_eq, hto, tangentialCoord_splitEquiv, verticalCoord_splitEquiv]
    have hS_fst : (S w).fst = Real.sqrt (1 + ‖v‖ ^ 2) * w.fst := orthoShear_fst v w
    have hΦ_fst : (Φ (S w)).fst = (S w).fst + ψ (S w).snd := by
      simp [Φ, graphFlattening_symm_apply]
    have hΦ_snd : (Φ (S w)).snd = (S w).snd := by
      simp [Φ, graphFlattening_symm_apply]
    rw [hΦ_fst, hΦ_snd]
    have hα_pos : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    exact ⟨fun ⟨_, hlt⟩ ↦ by
      have h1 : 0 < (S w).fst := by linarith
      rw [hS_fst] at h1
      exact pos_of_mul_pos_right h1 hα_pos.le,
      fun hwpos ↦ ⟨hcyl, by rw [hS_fst]; nlinarith⟩⟩
  refine ⟨⟨Ψ, DΨ, A, r₁, hr₁_pos, hΨ_zero, hΨ_mp, hΨ_cd, hΨ_symm_cd, hDΨ_hasFDeriv,
    fun _ ↦ rfl, hA0, hA_cont, B, hB0, hnorm_DΨ, hnorm_DΨ_symm, hmem_iff⟩,
    e0, L, rfl, hDΨ_lip, hDΨ_symm_lip⟩

/-- Construct an orthogonal-at-origin measure-preserving boundary flattening chart at any
boundary point $z_0 \in \partial\Omega$ of a uniformly $C^{1,1}$ domain. -/
theorem exists_flatBoundaryChart {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    {z₀ : Euclid3} (hz₀ : z₀ ∈ frontier Ω) :
    Nonempty (FlatBoundaryChart Ω z₀) := by
  obtain ⟨fc, _, _, _, _, _⟩ := exists_flatBoundaryChart_c11 hΩ hz₀
  exact ⟨fc⟩

end BoundaryFlattening

/-! ### Section 3: Pullback, Even Reflection, and One-Step Local Boundary Bootstrap -/

section LocalBoundaryBootstrap

/-- Weak gradient pullback and pulled-back Neumann identity on the flattened half-ball. -/
theorem pullback_neumann_on_halfBall {Ω : Set Euclid3} (hΩ : IsOpen Ω) {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) {q : ℝ}
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : HasWeakFDerivOn volume ⟨Ω, hΩ⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict Ω))
    (hneum : ∀ ψ : Euclid3 → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x in Ω, ⟪g x, ∇ ψ x⟫_ℝ = 0) :
    let Bpos : Opens Half3 :=
      ⟨ball (0 : Half3) fc.radius ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
        isOpen_ball.inter (normalHalfSpace (E := Euclid2) 0).isOpen⟩
    let uFlat : Half3 → ℝ := u ∘ fc.map
    let gFlat : Half3 → Half3 := fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3).adjoint (g (fc.map w))
    HasWeakFDerivOn volume Bpos uFlat (fun w ↦ innerSL ℝ (gFlat w)) ∧
    MemLp gFlat (ENNReal.ofReal q) (volume.restrict (Bpos : Set Half3)) ∧
    (∀ φ : Half3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : Half3) fc.radius →
      ∫ w in (normalHalfSpace (E := Euclid2) 0 : Set Half3),
        ⟪fc.tensor w (gFlat w), ∇ φ w⟫_ℝ = 0) := by
  intro Bpos uFlat gFlat
  have hmaps : MapsTo fc.map (Bpos : Set Half3) Ω := fun w ⟨hwB, hwH⟩ ↦
    (fc.mem_iff w hwB).2 ((mem_normalHalfSpace (E := Euclid2) 0 w).1 hwH)
  have hloclip : LocallyLipschitzOn (Bpos : Set Half3) fc.map :=
    fc.contDiff_map.locallyLipschitz.locallyLipschitzOn
  have hwfd_raw := hu.comp_measurePreserving fc.mp hloclip hmaps
  have hwfd : HasWeakFDerivOn volume Bpos uFlat (fun w ↦ innerSL ℝ (gFlat w)) := by
    refine hwfd_raw.congr_ae_deriv (ae_of_all _ fun w ↦ ?_)
    ext h
    rw [ContinuousLinearMap.comp_apply, (fc.hasFDerivAt_map w).fderiv, innerSL_apply_apply,
      innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  -- `gFlat ∈ L^q(Bpos)`.
  have hBpos_pre : (Bpos : Set Half3) ⊆ fc.map ⁻¹' Ω := hmaps
  have hg_comp : MemLp (g ∘ fc.map) (ENNReal.ofReal q) (volume.restrict (Bpos : Set Half3)) := by
    have hmp_sub : MeasurePreserving fc.map
        (volume.restrict (fc.map ⁻¹' Ω)) (volume.restrict Ω) :=
      fc.mp.restrict_preimage hΩ.measurableSet
    have hpre := hg.comp_measurePreserving hmp_sub
    exact hpre.mono_measure (Measure.restrict_mono hBpos_pre le_rfl)
  have hD_adj_cont : Continuous fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3).adjoint := by
    have hfd_cont : Continuous fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3) := by
      have : (fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3)) = fderiv ℝ fc.map :=
        funext fun w ↦ (fc.hasFDerivAt_map w).fderiv.symm
      rw [this]
      exact fc.contDiff_map.continuous_fderiv one_ne_zero
    exact ContinuousLinearMap.adjoint.continuous.comp hfd_cont
  have hgFlat_mem : MemLp gFlat (ENNReal.ofReal q) (volume.restrict (Bpos : Set Half3)) := by
    refine (hg_comp.norm.const_mul fc.derivBound).mono' ?_ (ae_of_all _ fun w ↦ ?_)
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hD_adj_cont.aestronglyMeasurable.prodMk hg_comp.aestronglyMeasurable)
    · calc ‖(fc.deriv w : Half3 →L[ℝ] Euclid3).adjoint (g (fc.map w))‖
          ≤ ‖(fc.deriv w : Half3 →L[ℝ] Euclid3).adjoint‖ * ‖g (fc.map w)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖(fc.deriv w : Half3 →L[ℝ] Euclid3)‖ * ‖g (fc.map w)‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ fc.derivBound * ‖g (fc.map w)‖ :=
            mul_le_mul_of_nonneg_right (fc.norm_deriv_le w) (norm_nonneg _)
  -- Pulled-back Neumann identity for `φ ∈ C_c¹(ball 0 fc.radius)`.
  refine ⟨hwfd, hgFlat_mem, fun φ hφ hφc hφsupp ↦ ?_⟩
  let ψ : Euclid3 → ℝ := φ ∘ fc.map.symm
  have hψ_cd : ContDiff ℝ 1 ψ := hφ.comp fc.contDiff_symm
  have hψ_cs : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (hφc.isCompact.image fc.map.continuous) ?_
    intro x hx
    have hne : φ (fc.map.symm x) ≠ 0 := hx
    exact ⟨fc.map.symm x, subset_tsupport φ hne, fc.map.apply_symm_apply x⟩
  have h0 : ∫ x in Ω, ⟪g x, ∇ ψ x⟫_ℝ = 0 := hneum ψ hψ_cd hψ_cs
  -- Change of variables `x = fc.map w`.
  have hcov : ∫ x in Ω, ⟪g x, ∇ ψ x⟫_ℝ =
      ∫ w in fc.map ⁻¹' Ω, ⟪g (fc.map w), ∇ ψ (fc.map w)⟫_ℝ := by
    have hme := fc.map.toMeasurableEquiv.measurableEmbedding
    have hmp := fc.mp.setIntegral_preimage_emb hme (fun x ↦ ⟪g x, ∇ ψ x⟫_ℝ) Ω
    exact hmp.symm
  rw [hcov] at h0
  -- Pointwise identity `⟪g (fc.map w), ∇ ψ (fc.map w)⟫ = ⟪fc.tensor w (gFlat w), ∇ φ w⟫`.
  have hpt : ∀ w, ⟪g (fc.map w), ∇ ψ (fc.map w)⟫_ℝ = ⟪fc.tensor w (gFlat w), ∇ φ w⟫_ℝ := fun w ↦ by
    have hψ_fd : HasFDerivAt ψ (fderiv ℝ ψ (fc.map w)) (fc.map w) :=
      ((hψ_cd.differentiable one_ne_zero) (fc.map w)).hasFDerivAt
    have hcomp_fd : HasFDerivAt (ψ ∘ fc.map)
        ((fderiv ℝ ψ (fc.map w)).comp (fc.deriv w : Half3 →L[ℝ] Euclid3)) w :=
      hψ_fd.comp w (fc.hasFDerivAt_map w)
    have hcomp_eq : ψ ∘ fc.map = φ := by
      ext y; simp [ψ]
    rw [hcomp_eq] at hcomp_fd
    have hfd_rel : fderiv ℝ φ w =
        (fderiv ℝ ψ (fc.map w)).comp (fc.deriv w : Half3 →L[ℝ] Euclid3) :=
      hcomp_fd.fderiv
    have hinv_adj : (fc.deriv w).symm.toContinuousLinearMap.adjoint (gFlat w) = g (fc.map w) := by
      apply ext_inner_right ℝ; intro y
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      simp
    have hLHS : ⟪g (fc.map w), ∇ ψ (fc.map w)⟫_ℝ = fderiv ℝ ψ (fc.map w) (g (fc.map w)) := by
      rw [real_inner_comm, inner_gradient_left]
    have hRHS : ⟪fc.tensor w (gFlat w), ∇ φ w⟫_ℝ = fderiv ℝ φ w (fc.tensor w (gFlat w)) := by
      rw [real_inner_comm, inner_gradient_left]
    rw [hLHS, hRHS, hfd_rel, ContinuousLinearMap.comp_apply, fc.tensor_eq w,
      ContinuousLinearMap.comp_apply, hinv_adj]
    simp
  -- Compare integration domains: integrand vanishes off `ball 0 fc.radius`.
  have hvanish : ∀ w ∉ ball (0 : Half3) fc.radius, ∇ φ w = 0 := fun w hw ↦ by
    have hnot : w ∉ tsupport φ := fun hmem ↦ hw (hφsupp hmem)
    have hev : φ =ᶠ[𝓝 w] 0 := by
      rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
      exact ⟨(tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot,
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
    have hfd0 : fderiv ℝ φ w = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    simp [gradient, hfd0]
  have hind_eq : (fc.map ⁻¹' Ω).indicator (fun w ↦ ⟪g (fc.map w), ∇ ψ (fc.map w)⟫_ℝ) =
      (normalHalfSpace (E := Euclid2) 0 : Set Half3).indicator
        (fun w ↦ ⟪fc.tensor w (gFlat w), ∇ φ w⟫_ℝ) := by
    funext w
    by_cases hw : w ∈ ball (0 : Half3) fc.radius
    · have hiff : w ∈ fc.map ⁻¹' Ω ↔ w ∈ (normalHalfSpace (E := Euclid2) 0 : Set Half3) :=
        (fc.mem_iff w hw).trans (mem_normalHalfSpace (E := Euclid2) 0 w).symm
      by_cases hH : w ∈ (normalHalfSpace (E := Euclid2) 0 : Set Half3)
      · rw [indicator_of_mem (hiff.2 hH), indicator_of_mem hH, hpt w]
      · rw [indicator_of_notMem (mt hiff.1 hH), indicator_of_notMem hH]
    · have h0φ : ∇ φ w = 0 := hvanish w hw
      have h1 : ⟪fc.tensor w (gFlat w), ∇ φ w⟫_ℝ = 0 := by rw [h0φ, inner_zero_right]
      have h2 : ⟪g (fc.map w), ∇ ψ (fc.map w)⟫_ℝ = 0 := by rw [hpt w, h1]
      by_cases h1m : w ∈ fc.map ⁻¹' Ω
      · by_cases h2m : w ∈ (normalHalfSpace (E := Euclid2) 0 : Set Half3)
        · rw [indicator_of_mem h1m, indicator_of_mem h2m, h1, h2]
        · rw [indicator_of_mem h1m, indicator_of_notMem h2m, h2]
      · by_cases h2m : w ∈ (normalHalfSpace (E := Euclid2) 0 : Set Half3)
        · rw [indicator_of_notMem h1m, indicator_of_mem h2m, h1]
        · rw [indicator_of_notMem h1m, indicator_of_notMem h2m]
  rw [← integral_indicator (hΩ.preimage fc.map.continuous).measurableSet] at h0
  rw [← integral_indicator (normalHalfSpace (E := Euclid2) 0).isOpen.measurableSet, ← hind_eq]
  exact h0

/-- Fold a whole-space integral over `Half3` into a half-space integral via the normal reflection
`R = normalLinearReflection Euclid2`. -/
theorem integral_half3_eq_setIntegral_halfSpace_add_reflect {f : Half3 → ℝ}
    (hf : Integrable f volume) :
    ∫ w : Half3, f w =
      ∫ w in (normalHalfSpace (E := Euclid2) 0 : Set Half3),
        (f w + f (normalLinearReflection Euclid2 w)) := by
  let H : Set Half3 := (normalHalfSpace (E := Euclid2) 0 : Set Half3)
  let R : Half3 ≃ₗᵢ[ℝ] Half3 := normalLinearReflection Euclid2
  let Hneg : Set Half3 := {w : Half3 | w.fst < 0}
  have hH_meas : MeasurableSet H := (normalHalfSpace (E := Euclid2) 0).isOpen.measurableSet
  have hHneg_meas : MeasurableSet Hneg :=
    (isOpen_lt (WithLp.fstL 2 ℝ ℝ Euclid2).continuous continuous_const).measurableSet
  have hdisj : Disjoint H Hneg := disjoint_left.2 fun w hw1 hw2 ↦ by
    have h1 : 0 < w.fst := (mem_normalHalfSpace (E := Euclid2) 0 w).1 hw1
    have h2 : w.fst < 0 := hw2
    linarith
  have hcompl_null : volume ((H ∪ Hneg)ᶜ) = 0 := by
    have hsub : (H ∪ Hneg)ᶜ ⊆ {w : Half3 | w.fst = 0} := fun w hw ↦ by
      have h1 : ¬ (0 < w.fst) := fun hlt ↦
        hw (Or.inl ((mem_normalHalfSpace (E := Euclid2) 0 w).2 hlt))
      have h2 : ¬ (w.fst < 0) := fun hlt ↦ hw (Or.inr hlt)
      change w.fst = 0
      linarith
    exact measure_mono_null hsub (Measure.addHaar_setOf_fst_eq (E := Euclid2) volume 0)
  have hunion : ∫ w : Half3, f w = ∫ w in H ∪ Hneg, f w := by
    rw [← setIntegral_univ]
    exact setIntegral_congr_set (MeasureTheory.ae_eq_univ.2 hcompl_null).symm
  have hsplit : ∫ w in H ∪ Hneg, f w = (∫ w in H, f w) + ∫ w in Hneg, f w :=
    setIntegral_union hdisj hHneg_meas hf.integrableOn hf.integrableOn
  have hR_pre : R ⁻¹' Hneg = H := by
    ext w
    rw [mem_preimage]
    change (R w).fst < 0 ↔ w ∈ (normalHalfSpace (E := Euclid2) 0 : Set Half3)
    rw [SetLike.mem_coe, mem_normalHalfSpace (E := Euclid2) 0 w]
    simp [R]
  have hneg_eq : ∫ w in Hneg, f w = ∫ w in H, f (R w) := by
    have hmp := R.measurePreserving.setIntegral_preimage_emb
      R.toHomeomorph.toMeasurableEquiv.measurableEmbedding f Hneg
    rw [hR_pre] at hmp
    exact hmp.symm
  have hfR_int : Integrable (fun w ↦ f (R w)) volume :=
    (R.measurePreserving.integrable_comp_emb
      R.toHomeomorph.toMeasurableEquiv.measurableEmbedding).2 hf
  rw [hunion, hsplit, hneg_eq, ← integral_add hf.integrableOn hfR_int.integrableOn]

/-- Build a reflection-symmetric smooth radial cutoff `η : Half3 → ℝ` equal to `1` on
`closedBall 0 r` with `tsupport η ⊆ ball 0 (2 * r)` and `η (R w) = η w`. -/
theorem exists_symmetric_cutoff_half3 {r : ℝ} (hr : 0 < r) :
    ∃ η : Half3 → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ ball (0 : Half3) (2 * r) ∧
      EqOn η 1 (closedBall (0 : Half3) r) ∧
      (∀ w, η (normalLinearReflection Euclid2 w) = η w) := by
  let R : Half3 ≃ₗᵢ[ℝ] Half3 := normalLinearReflection Euclid2
  let b : ContDiffBump (0 : Half3) := ⟨r, (3 / 2 : ℝ) * r, hr, by linarith⟩
  let η : Half3 → ℝ := fun w ↦ (b w + b (R w)) / 2
  have hcd : ContDiff ℝ ∞ η :=
    (b.contDiff.add (b.contDiff.comp R.toContinuousLinearEquiv.contDiff)).div_const 2
  have hsupp_sub : tsupport η ⊆ closedBall (0 : Half3) ((3 / 2 : ℝ) * r) := by
    refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
    by_contra hnot
    have hb1 : b w = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right]; exact le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hnot))
    have hb2 : b (R w) = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right, R.norm_map]
      exact le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hnot))
    exact hw (by simp [η, hb1, hb2])
  have hcs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Half3) ((3 / 2 : ℝ) * r))
      ((subset_tsupport η).trans hsupp_sub)
  have htsupp_ball : tsupport η ⊆ ball (0 : Half3) (2 * r) :=
    hsupp_sub.trans (closedBall_subset_ball (by linarith))
  have heq1 : EqOn η 1 (closedBall (0 : Half3) r) := fun w hw ↦ by
    have hRw : R w ∈ closedBall (0 : Half3) r := by
      simpa [mem_closedBall_zero_iff, R.norm_map] using hw
    have h1 : b w = 1 := b.one_of_mem_closedBall hw
    have h2 : b (R w) = 1 := b.one_of_mem_closedBall hRw
    simp [η, h1, h2]
  have hsymm : ∀ w, η (R w) = η w := fun w ↦ by
    simp only [η]
    rw [show R (R w) = w from normalLinearReflection_normalLinearReflection w]
    ring
  exact ⟨η, hcd, hcs, htsupp_ball, heq1, hsymm⟩

/-- Extend a compactly supported weak derivative from `ball 0 (2r) ∩ H₊` to all of `H₊`. -/
theorem hasWeakFDerivOn_halfSpace_of_ball_cutoff {r : ℝ} (hr : 0 < r)
    {uFlat : Half3 → ℝ} {gFlat : Half3 → Half3} {η : Half3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : tsupport η ⊆ ball (0 : Half3) (2 * r))
    (hwfd : HasWeakFDerivOn volume
      ⟨ball (0 : Half3) (2 * r) ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
        isOpen_ball.inter (normalHalfSpace (E := Euclid2) 0).isOpen⟩
      uFlat (fun w ↦ innerSL ℝ (gFlat w)))
    (hv_loc : LocallyIntegrable (fun w ↦ if 0 < w.fst then η w * uFlat w else 0) volume)
    (hG_loc : LocallyIntegrable
      (fun w ↦ if 0 < w.fst then η w • gFlat w + uFlat w • ∇ η w else 0) volume) :
    HasWeakFDerivOn volume (normalHalfSpace (E := Euclid2) 0)
      (fun w ↦ if 0 < w.fst then η w * uFlat w else 0)
      (fun w ↦ innerSL ℝ (if 0 < w.fst then η w • gFlat w + uFlat w • ∇ η w else 0)) := by
  let H : Opens Half3 := normalHalfSpace (E := Euclid2) 0
  let Bpos : Opens Half3 := ⟨ball (0 : Half3) (2 * r) ∩ (H : Set Half3), isOpen_ball.inter H.isOpen⟩
  let vPos : Half3 → ℝ := fun w ↦ if 0 < w.fst then η w * uFlat w else 0
  let GPos : Half3 → Half3 := fun w ↦ if 0 < w.fst then η w • gFlat w + uFlat w • ∇ η w else 0
  have hprod : HasWeakFDerivOn volume Bpos (fun w ↦ η w * uFlat w)
      (fun w ↦ innerSL ℝ (η w • gFlat w + uFlat w • ∇ η w)) := by
    simpa only [smul_eq_mul] using hwfd.contDiff_smul_gradient hη_cd
  -- Find `ρ < 2 * r` such that `tsupport η ⊆ closedBall 0 ρ`.
  have htsupp_comp : IsCompact (tsupport η) :=
    (isCompact_closedBall (0 : Half3) (2 * r)).of_isClosed_subset
      (isClosed_tsupport η) (hη_supp.trans ball_subset_closedBall)
  obtain ⟨ρ, hρ_pos, hρ_lt, hρ_sub⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 * r ∧ tsupport η ⊆ closedBall (0 : Half3) ρ := by
    by_cases hne : (tsupport η).Nonempty
    · obtain ⟨w₀, hw₀, hmax⟩ := htsupp_comp.exists_isMaxOn hne continuous_norm.continuousOn
      have hw₀_lt : ‖w₀‖ < 2 * r := by simpa [mem_ball_zero_iff] using hη_supp hw₀
      refine ⟨(‖w₀‖ + 2 * r) / 2, by linarith [norm_nonneg w₀], by linarith, fun w hw ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      have : ‖w‖ ≤ ‖w₀‖ := hmax hw
      linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨r, hr, by linarith, by simp [hne]⟩
  -- Cutoff `χ` equal to `1` on `closedBall 0 ((ρ + 2*r)/2)` and supported in `ball 0 (2*r)`.
  let ρ₁ : ℝ := (ρ + 2 * r) / 2
  let ρ₂ : ℝ := (ρ + 6 * r) / 4
  let χ : ContDiffBump (0 : Half3) := ⟨ρ₁, ρ₂, by dsimp [ρ₁]; linarith, by dsimp [ρ₁, ρ₂]; linarith⟩
  have hχ_one : ∀ w ∈ tsupport η, χ w = 1 := fun w hw ↦
    χ.one_of_mem_closedBall
      (closedBall_subset_closedBall (by change ρ ≤ ρ₁; dsimp [ρ₁]; linarith) (hρ_sub hw))
  have hχ_fd0 : ∀ w ∈ tsupport η, fderiv ℝ χ w = 0 := fun w hw ↦ by
    have hmem : w ∈ ball (0 : Half3) ρ₁ :=
      (closedBall_subset_ball (by dsimp [ρ₁]; linarith : ρ < ρ₁)) (hρ_sub hw)
    have hev : (χ : Half3 → ℝ) =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := by
      rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
      exact ⟨ball (0 : Half3) ρ₁, isOpen_ball.mem_nhds hmem,
        fun y hy ↦ χ.one_of_mem_closedBall (ball_subset_closedBall hy)⟩
    exact hev.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
  have hχ_supp : tsupport χ ⊆ ball (0 : Half3) (2 * r) :=
    χ.tsupport_eq.subset.trans (closedBall_subset_ball (by change ρ₂ < 2 * r; dsimp [ρ₂]; linarith))
  have hη_grad0 : ∀ w ∉ tsupport η, ∇ η w = 0 := fun w hw ↦ by
    have hev : η =ᶠ[𝓝 w] 0 := by
      rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
      exact ⟨(tsupport η)ᶜ, (isClosed_tsupport η).isOpen_compl.mem_nhds hw,
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
    have hfd0 : fderiv ℝ η w = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    simp [gradient, hfd0]
  rw [hasWeakFDerivOn_iff]
  intro d
  have hGd_loc : LocallyIntegrableOn (fun w ↦ innerSL ℝ (GPos w) d) (H : Set Half3) volume := by
    simpa only [innerSL_apply_apply] using
      (LocallyIntegrable.inner_const hG_loc d).locallyIntegrableOn (H : Set Half3)
  rw [hasWeakLineDerivOn_iff (hv_loc.locallyIntegrableOn _) hGd_loc]
  intro φ hφ hφc hφs
  let ψ : Half3 → ℝ := fun w ↦ χ w * φ w
  have hψ_cd : ContDiff ℝ ∞ ψ := χ.contDiff.mul hφ
  have hψ_cs : HasCompactSupport ψ := hφc.mul_left
  have hψ_supp : tsupport ψ ⊆ (Bpos : Set Half3) := fun w hw ↦ by
    have h1 : w ∈ tsupport (χ : Half3 → ℝ) :=
      tsupport_mul_subset_left (f := (χ : Half3 → ℝ)) (g := φ) hw
    have h2 : w ∈ tsupport φ :=
      tsupport_mul_subset_right (f := (χ : Half3 → ℝ)) (g := φ) hw
    exact ⟨hχ_supp h1, hφs h2⟩
  have hprod_d := hprod.hasWeakLineDerivOn d
  obtain ⟨_, hprod_u_loc, hprod_u'_loc, _⟩ := hasWeakLineDerivOn_iff_testFunction.1 hprod_d
  have hweak_ψ :=
    (hasWeakLineDerivOn_iff hprod_u_loc hprod_u'_loc).1 hprod_d ψ hψ_cd hψ_cs hψ_supp
  have hlhs : ∫ w, lineDeriv ℝ φ w d • vPos w = ∫ w, lineDeriv ℝ ψ w d • (η w * uFlat w) := by
    congr 1; funext w
    by_cases hwH : 0 < w.fst
    · by_cases hwη : w ∈ tsupport η
      · have hψ_ld : lineDeriv ℝ ψ w d = lineDeriv ℝ φ w d := by
          have hdχ : HasFDerivAt (χ : Half3 → ℝ) (fderiv ℝ (χ : Half3 → ℝ) w) w :=
            ((χ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) w).hasFDerivAt
          have hdφ : HasFDerivAt φ (fderiv ℝ φ w) w :=
            (hφ.differentiable (by simp) w).hasFDerivAt
          have hdψ : HasFDerivAt ψ
              (χ w • fderiv ℝ φ w + φ w • fderiv ℝ (χ : Half3 → ℝ) w) w := hdχ.mul hdφ
          rw [hdψ.differentiableAt.lineDeriv_eq_fderiv, hdψ.fderiv,
            hdφ.differentiableAt.lineDeriv_eq_fderiv]
          simp only [hχ_one w hwη, hχ_fd0 w hwη, smul_zero, add_zero, one_smul]
        simp [vPos, hwH, hψ_ld]
      · have hη0 : η w = 0 := image_eq_zero_of_notMem_tsupport hwη
        simp [vPos, hwH, hη0]
    · have hnotH : w ∉ tsupport φ := fun hmem ↦
        hwH ((mem_normalHalfSpace (E := Euclid2) 0 w).1 (hφs hmem))
      have hevφ : φ =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
        rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨(tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl.mem_nhds hnotH,
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
      have hevψ : ψ =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := hevφ.mono fun y hy ↦ by simp [ψ, hy]
      have hldψ : lineDeriv ℝ ψ w d = 0 := by
        rw [(hψ_cd.differentiable (by simp) w).lineDeriv_eq_fderiv, hevψ.fderiv_eq,
          fderiv_const_apply (0 : ℝ), zero_apply]
      simp [vPos, hwH, hldψ]
  have hrhs : ∫ w, φ w • innerSL ℝ (GPos w) d =
      ∫ w, ψ w • innerSL ℝ (η w • gFlat w + uFlat w • ∇ η w) d := by
    congr 1; funext w
    by_cases hwH : 0 < w.fst
    · by_cases hwη : w ∈ tsupport η
      · simp [GPos, ψ, hwH, hχ_one w hwη]
      · have hη0 : η w = 0 := image_eq_zero_of_notMem_tsupport hwη
        have hgrad0 : ∇ η w = 0 := hη_grad0 w hwη
        simp [GPos, hwH, hη0, hgrad0]
    · have hnotH : w ∉ tsupport φ := fun hmem ↦
        hwH ((mem_normalHalfSpace (E := Euclid2) 0 w).1 (hφs hmem))
      have hφ0 : φ w = 0 := image_eq_zero_of_notMem_tsupport hnotH
      simp [GPos, ψ, hwH, hφ0]
  rw [hlhs, hrhs]
  exact hweak_ψ

end LocalBoundaryBootstrap

end TauCeti.PDE
