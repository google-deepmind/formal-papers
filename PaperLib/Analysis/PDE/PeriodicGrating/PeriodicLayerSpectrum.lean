module

public import PaperLib.Analysis.PDE.PeriodicGrating.PeriodicLayerEnergy

import PaperLib.Analysis.Fredholm.AnalyticResolvent
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Quasi-Periodic Dirichlet Spectrum of Periodic Grating Layers

Spectral discreteness for the planar Helmholtz operator `-Δ` with homogeneous Dirichlet boundary
conditions on a `Λ`-periodic layer strip `layerStrip f g = {(x, y) : f(x) < y < g(x)}` under the
quasi-periodic condition `v(x + Λ, y) = exp(i κ sin θ Λ) v(x, y)`:

- `PeriodicGrating.finite_isLayerDirichletEigenvalue_on_Icc`: the set of quasi-periodic Dirichlet
  eigenvalues `IsLayerDirichletEigenvalue f g Λ θ κ` has finite intersection with every compact
  interval `[a, b]`.
- `PeriodicGrating.discreteTopology_isLayerDirichletEigenvalue`: the quasi-periodic Dirichlet
  spectrum of `layerStrip f g` carries the discrete subspace topology.
- `PeriodicGrating.exists_not_isLayerDirichletEigenvalue_mem_Icc`: every nondegenerate compact
  interval `[a, b]` (`a < b`) contains a non-eigenvalue wavenumber.

The proof gauges each eigenfunction `v` to a `Λ`-periodic function `w = layerPeriodicGauge θ κ v`,
lifts `w` to a nonzero element `u ∈ LayerPeriodicH10` via
`PeriodicGrating.exists_layerPeriodicH10_eigenfunction_limit`, integrates the gauged Helmholtz
equation by parts against smooth periodic collar-vanishing test functions via
`PeriodicGrating.integral_layerPeriodic_div_eq_zero`, and applies
`PaperLib.ContinuousLinearMap.analytic_fredholm_one_sub_compact` to a quadratic compact operator
pencil `K(z)` that is invertible (`1 - K(0)` coercive) at `z = 0`.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Real Topology

private def planarCoordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma layerPhase_contDiff_and_partials (α : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-Complex.I * ((α * p 0 : ℝ) : ℂ))) ∧
      ∀ p : EuclideanSpace ℝ (Fin 2),
        Elasticity.planarPartial 0
          (fun q ↦ Complex.exp (-Complex.I * ((α * q 0 : ℝ) : ℂ))) p =
          -Complex.I * (α : ℂ) * Complex.exp (-Complex.I * ((α * p 0 : ℝ) : ℂ)) ∧
        Elasticity.planarPartial 1
          (fun q ↦ Complex.exp (-Complex.I * ((α * q 0 : ℝ) : ℂ))) p = 0 := by
  let e : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun q ↦ Complex.exp (-Complex.I * ((α * q 0 : ℝ) : ℂ))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    ((ContinuousLinearMap.lsmul ℂ ℂ (-Complex.I * (α : ℂ))).restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp (planarCoordCLM 0))
  have hL_eq : ∀ q : EuclideanSpace ℝ (Fin 2), L q = -Complex.I * ((α * q 0 : ℝ) : ℂ) :=
    fun q ↦ by
      dsimp only [L, planarCoordCLM]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.lsmul_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        ContinuousLinearMap.proj_apply]
      change -Complex.I * (α : ℂ) * (q 0 : ℂ) = _
      push_cast; ring
  have he_fun : e = fun q ↦ Complex.exp (L q) := funext fun q ↦ by simp only [e, hL_eq q]
  have he_sm : ContDiff ℝ (⊤ : ℕ∞) e := by
    rw [he_fun]
    exact (L.contDiff (n := (⊤ : ℕ∞))).cexp
  refine ⟨he_sm, fun p ↦ ?_⟩
  have hfd_arg : HasFDerivAt (fun q ↦ -Complex.I * ((α * q 0 : ℝ) : ℂ)) L p :=
    L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ (hL_eq q).symm)
  have hfd_e : HasFDerivAt e (Complex.exp (-Complex.I * ((α * p 0 : ℝ) : ℂ)) • L) p :=
    hfd_arg.cexp
  have hL0 : L (Elasticity.planarBasis 0) = -Complex.I * (α : ℂ) := by
    rw [hL_eq]; simp [Elasticity.planarBasis_apply]
  have hL1 : L (Elasticity.planarBasis 1) = 0 := by
    rw [hL_eq]; simp [Elasticity.planarBasis_apply]
  rw [hfd_e.planarPartial 0, hfd_e.planarPartial 1]
  simp only [smul_apply, smul_eq_mul, hL0, hL1]
  exact ⟨by ring, mul_zero _⟩

private lemma planarScalarLaplacian_layerPeriodicGauge {θ κ : ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℂ} {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : IsOpen s)
    (hv : ContDiffOn ℝ 2 v s)
    (hv_pde : ∀ p ∈ s, Elasticity.planarScalarLaplacian v p + ((κ ^ 2 : ℝ) : ℂ) * v p = 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ s) :
    Elasticity.planarScalarLaplacian (layerPeriodicGauge θ κ v) p =
      -2 * Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) *
        Elasticity.planarPartial 0 (layerPeriodicGauge θ κ v) p -
      ((κ ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) * layerPeriodicGauge θ κ v p := by
  let α : ℝ := κ * Real.sin θ
  let e : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun q ↦ Complex.exp (-Complex.I * ((α * q 0 : ℝ) : ℂ))
  let w := layerPeriodicGauge θ κ v
  obtain ⟨he_sm, he_part⟩ := layerPhase_contDiff_and_partials α
  have he_d : DifferentiableAt ℝ e p := he_sm.differentiable (by simp) p
  obtain ⟨_, hw_part⟩ := planarPartial_layerPeriodicGauge hs hv
  have hnh : s ∈ 𝓝 p := hs.mem_nhds hp
  have hv_at : ContDiffAt ℝ 2 v p := hv.contDiffAt hnh
  have hv_d : DifferentiableAt ℝ v p := hv_at.differentiableAt two_ne_zero
  have hdv0_d : DifferentiableAt ℝ (Elasticity.planarPartial 0 v) p :=
    hv_at.differentiableAt_planarPartial 0
  have hdv1_d : DifferentiableAt ℝ (Elasticity.planarPartial 1 v) p :=
    hv_at.differentiableAt_planarPartial 1
  let c : ℂ := Complex.I * (α : ℂ)
  have hev0 : Elasticity.planarPartial 0 w =ᶠ[𝓝 p]
      fun q ↦ e q * (Elasticity.planarPartial 0 v q - c * v q) :=
    Filter.eventually_of_mem hnh fun q hq ↦ (hw_part q hq).1
  have hev1 : Elasticity.planarPartial 1 w =ᶠ[𝓝 p]
      fun q ↦ e q * Elasticity.planarPartial 1 v q :=
    Filter.eventually_of_mem hnh fun q hq ↦ (hw_part q hq).2
  have hsub_d : DifferentiableAt ℝ (fun q ↦ Elasticity.planarPartial 0 v q - c * v q) p :=
    hdv0_d.sub (hv_d.const_mul c)
  have hd00 : Elasticity.planarPartial 0 (Elasticity.planarPartial 0 w) p =
      e p * (Elasticity.planarPartial 0 (Elasticity.planarPartial 0 v) p -
        c * Elasticity.planarPartial 0 v p) +
      (-c * e p) * (Elasticity.planarPartial 0 v p - c * v p) := by
    rw [Elasticity.planarPartial_congr_nhds 0 hev0,
      Elasticity.planarPartial_mul 0 he_d hsub_d,
      Elasticity.planarPartial_sub 0 hdv0_d (hv_d.const_mul c),
      Elasticity.planarPartial_const_mul 0 c v p, (he_part p).1]
    ring
  have hd11 : Elasticity.planarPartial 1 (Elasticity.planarPartial 1 w) p =
      e p * Elasticity.planarPartial 1 (Elasticity.planarPartial 1 v) p := by
    rw [Elasticity.planarPartial_congr_nhds 1 hev1,
      Elasticity.planarPartial_mul 1 he_d hdv1_d, (he_part p).2, zero_mul, add_zero]
  have hlap_v := hv_pde p hp
  rw [Elasticity.planarScalarLaplacian_def, Complex.ofReal_pow] at hlap_v
  have hw0 : Elasticity.planarPartial 0 w p = e p * (Elasticity.planarPartial 0 v p - c * v p) :=
    (hw_part p hp).1
  have hw_val : w p = e p * v p := by simp [w, e, α, layerPeriodicGauge_apply]
  have hc2 : (κ : ℂ) ^ 2 + c ^ 2 = ((κ ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) := by
    have htrig : κ ^ 2 - (κ * Real.sin θ) ^ 2 = κ ^ 2 * Real.cos θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [← htrig, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_mul]
    dsimp only [c, α]
    rw [mul_pow, mul_pow, Complex.I_sq, Complex.ofReal_mul]
    ring
  rw [Elasticity.planarScalarLaplacian_def, hd00, hd11]
  linear_combination (e p) * hlap_v + (2 * c) * hw0 - (v p * e p) * hc2 +
    ((κ ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) * hw_val

private lemma cutoff_collar_open {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {Λ : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ) :
    ∃ Uφ : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen Uφ ∧ (layerStrip f g)ᶜ ⊆ Uφ ∧ ∀ q ∈ Uφ, φ =ᶠ[𝓝 q] 0 := by
  obtain ⟨_, _, δφ, _, hφ_zero⟩ := isLayerPeriodicSmoothCutoff_iff.mp hφ
  let Uφ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | q 1 < f (q 0) + δφ ∨ g (q 0) - δφ < q 1}
  have hUφ_open : IsOpen Uφ :=
    (isOpen_lt (planarCoordCLM 1).continuous
      ((hf.comp (planarCoordCLM 0).continuous).add continuous_const)).union
      (isOpen_lt ((hg.comp (planarCoordCLM 0).continuous).sub continuous_const)
        (planarCoordCLM 1).continuous)
  refine ⟨Uφ, hUφ_open, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [mem_compl_iff, mem_layerStrip_iff, not_and, not_lt] at hp
    by_cases h1 : p 1 ≤ f (p 0)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith [hp (lt_of_not_ge h1)])
  · exact Filter.eventually_of_mem (hUφ_open.mem_nhds hq) fun r hr ↦
      hφ_zero r (hr.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))

private lemma contDiff_one_if_layerStrip_cutoff {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) [DecidablePred (· ∈ layerStrip f g)] {Λ : ℝ}
    {φ A : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ)
    (hA_c1 : ContDiffOn ℝ 1 A (layerStrip f g))
    (hA_zero : ∀ {q : EuclideanSpace ℝ (Fin 2)}, φ =ᶠ[𝓝 q] 0 → A q = 0) :
    ContDiff ℝ 1 (fun p ↦ if p ∈ layerStrip f g then A p else 0) := by
  obtain ⟨Uφ, hUφ_open, hcompl, hφ_ev⟩ := cutoff_collar_open hf hg hφ
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ layerStrip f g
  · have hev : (fun q ↦ if q ∈ layerStrip f g then A q else 0) =ᶠ[𝓝 p] A :=
      Filter.eventually_of_mem ((isOpen_layerStrip hf hg).mem_nhds hp) fun q hq ↦ by
        simp only [hq, ↓reduceIte]
    exact (hA_c1.contDiffAt ((isOpen_layerStrip hf hg).mem_nhds hp)).congr_of_eventuallyEq hev
  · have hev : (fun q ↦ if q ∈ layerStrip f g then A q else 0) =ᶠ[𝓝 p] 0 :=
      Filter.eventually_of_mem (hUφ_open.mem_nhds (hcompl hp)) fun q hq ↦ by
        by_cases hqs : q ∈ layerStrip f g
        · simp only [hqs, ↓reduceIte]; exact hA_zero (hφ_ev q hq)
        · simp only [hqs, ↓reduceIte]; rfl
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma integrableOn_layerCell_of_cutoff {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {Λ : ℝ} {φ B : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ)
    (hB_cont : ContinuousOn B (layerStrip f g))
    (hB_zero : ∀ {q : EuclideanSpace ℝ (Fin 2)}, φ =ᶠ[𝓝 q] 0 → B q = 0) :
    IntegrableOn B (layerCell f g Λ) volume := by
  classical
  obtain ⟨Uφ, hUφ_open, hcompl, hφ_ev⟩ := cutoff_collar_open hf hg hφ
  let B_ext : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ if p ∈ layerStrip f g then B p else 0
  have hB_ext_cont : Continuous B_ext := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ layerStrip f g
    · have hev : B_ext =ᶠ[𝓝 p] B :=
        Filter.eventually_of_mem ((isOpen_layerStrip hf hg).mem_nhds hp) fun q hq ↦ by
          simp only [B_ext, hq, ↓reduceIte]
      exact (hB_cont.continuousAt ((isOpen_layerStrip hf hg).mem_nhds hp)).congr_of_eventuallyEq hev
    · have hev : B_ext =ᶠ[𝓝 p] 0 :=
        Filter.eventually_of_mem (hUφ_open.mem_nhds (hcompl hp)) fun q hq ↦ by
          dsimp only [B_ext]
          by_cases hqs : q ∈ layerStrip f g
          · simp only [hqs, ↓reduceIte]; exact hB_zero (hφ_ev q hq)
          · simp only [hqs, ↓reduceIte]; rfl
      exact continuousAt_const.congr_of_eventuallyEq hev
  have hint_ext : IntegrableOn B_ext (layerCell f g Λ) volume :=
    hB_ext_cont.continuousOn.integrableOn_compact
      (isBounded_layerCell hf hg Λ).isCompact_closure |>.mono_set subset_closure
  refine hint_ext.congr_fun (fun p hp ↦ ?_) (isOpen_layerCell hf hg Λ).measurableSet
  rw [mem_layerCell_iff] at hp
  simp only [B_ext, (mem_layerStrip_iff f g p).mpr ⟨hp.2.2.1, hp.2.2.2⟩, ↓reduceIte]

private lemma planarPartial_contDiffOn_of_contDiffOn {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : IsOpen s) {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiffOn ℝ 2 u s) (j : Fin 2) :
    ContDiffOn ℝ 1 (Elasticity.planarPartial j u) s := fun p hp ↦
  (((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.contDiffAt).comp p
    ((hu.contDiffAt (hs.mem_nhds hp)).fderiv_right (m := 1) (by norm_num))).contDiffWithinAt

private lemma planarPartial_periodic {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {Λ : ℝ}
    (hφ : ∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = φ p)
    (j : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Elasticity.planarPartial j φ p := by
  let shift : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk Λ 0
  have hsh : ∀ q : EuclideanSpace ℝ (Fin 2),
      Elasticity.planarRealVecMk (q 0 + Λ) (q 1) = q + shift := fun q ↦ by
    apply Elasticity.euclideanRealFinTwo_ext <;> simp [shift]
  have hfun : (fun q ↦ φ (q + shift)) = φ := funext fun q ↦ by rw [← hsh q, hφ q]
  rw [hsh p, Elasticity.planarPartial_def, Elasticity.planarPartial_def]
  have hf : fderiv ℝ (fun q ↦ φ (q + shift)) p = fderiv ℝ φ (p + shift) :=
    fderiv_comp_add_right shift
  rw [← hf, hfun]

private lemma layerGauge_weak_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ θ κ : ℝ} (hΛ : 0 < Λ) (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ)
    (hfg : ∀ x, f x < g x) (hκ : 0 < κ) {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hv_c2 : ContDiffOn ℝ 2 v (layerStrip f g))
    (hv_cont : ContinuousOn v (closure (layerStrip f g)))
    (hv_bdry : ∀ p ∈ frontier (layerStrip f g), v p = 0)
    (hv_qper : ∀ p : EuclideanSpace ℝ (Fin 2),
      v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * (κ * Real.sin θ * Λ : ℝ)) * v p)
    (hv_pde : ∀ p ∈ layerStrip f g,
      Elasticity.planarScalarLaplacian v p + ((κ ^ 2 : ℝ) : ℂ) * v p = 0)
    (hv_ne : ∃ p ∈ layerStrip f g, v p ≠ 0) :
    ∃ u : LayerPeriodicH10 hf hg Λ, u ≠ 0 ∧
      ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ),
        let ψ := ofLayerPeriodicSmoothCutoff hf hg Λ hφ
        ⟪u, ψ⟫_ℂ =
          ((1 + κ ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) *
            ⟪layerPeriodicValL hf hg Λ u, layerPeriodicValL hf hg Λ ψ⟫_ℂ +
          (2 * Complex.I * ((κ * Real.sin θ : ℝ) : ℂ)) *
            ⟪layerPeriodicValL hf hg Λ u, layerPeriodicPartialL hf hg Λ 0 ψ⟫_ℂ := by
  classical
  let w := layerPeriodicGauge θ κ v
  obtain ⟨u, hu_ne, hu_ae, hu_ibp⟩ := exists_layerPeriodicH10_eigenfunction_limit hf hg hΛ hf_per
    hg_per hfg hκ hv_c2 hv_cont hv_bdry hv_qper hv_pde hv_ne
  obtain ⟨hw_c2, _⟩ := planarPartial_layerPeriodicGauge (isOpen_layerStrip hf hg) hv_c2
  have hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p :=
    layerPeriodicGauge_periodic hv_qper
  refine ⟨u, hu_ne, fun φ hφ ↦ ?_⟩
  dsimp only
  let ψ := ofLayerPeriodicSmoothCutoff hf hg Λ hφ
  obtain ⟨hφ_sm, hφ_per, _⟩ := isLayerPeriodicSmoothCutoff_iff.mp hφ
  have hφ_c2 : ContDiff ℝ 2 φ := hφ_sm.of_le (by simp)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_sm.of_le (by simp)
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ := fun j p ↦
    if p ∈ layerStrip f g then
      star (w p) * Elasticity.planarPartial j φ p - star (Elasticity.planarPartial j w p) * φ p
    else 0
  let H₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
    if p ∈ layerStrip f g then star (w p) * φ p else 0
  have hdw_c1 : ∀ j : Fin 2, ContDiffOn ℝ 1 (Elasticity.planarPartial j w) (layerStrip f g) :=
    fun j ↦ planarPartial_contDiffOn_of_contDiffOn (isOpen_layerStrip hf hg) hw_c2 j
  have hdφ_c1 : ∀ j : Fin 2, ContDiff ℝ 1 (Elasticity.planarPartial j φ) := fun j ↦
    (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.comp
      (hφ_c2.fderiv_right (m := 1) (by norm_num))
  have hF_c1 : ∀ j : Fin 2, ContDiff ℝ 1 (F j) := fun j ↦ by
    have hA : ContDiffOn ℝ 1 (fun p ↦ star (w p) * Elasticity.planarPartial j φ p -
        star (Elasticity.planarPartial j w p) * φ p) (layerStrip f g) :=
      ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
        (hw_c2.of_le one_le_two)).mul (hdφ_c1 j).contDiffOn).sub
        ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hdw_c1 j)).mul
          hφ_c1.contDiffOn)
    refine contDiff_one_if_layerStrip_cutoff hf hg hφ hA fun {q} hq ↦ ?_
    have hd0 : Elasticity.planarPartial j φ q = 0 := by
      rw [Elasticity.planarPartial_congr_nhds j hq, Elasticity.planarPartial_zero]
    simp [hq.eq_of_nhds, hd0]
  have hH₀_c1 : ContDiff ℝ 1 H₀ := by
    have hA : ContDiffOn ℝ 1 (fun p ↦ star (w p) * φ p) (layerStrip f g) :=
      (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
        (hw_c2.of_le one_le_two)).mul hφ_c1.contDiffOn
    refine contDiff_one_if_layerStrip_cutoff hf hg hφ hA fun {q} hq ↦ ?_
    simp [hq.eq_of_nhds]
  have hstrip_shift : ∀ p : EuclideanSpace ℝ (Fin 2),
      Elasticity.planarRealVecMk (p 0 + Λ) (p 1) ∈ layerStrip f g ↔ p ∈ layerStrip f g := fun p ↦ by
    simp only [mem_layerStrip_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply, hf_per (p 0), hg_per (p 0)]
  have hF0_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      F 0 (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = F 0 p := fun p ↦ by
    dsimp only [F]
    by_cases hp : p ∈ layerStrip f g
    · simp only [(hstrip_shift p).mpr hp, hp, ↓reduceIte, hw_per p, hφ_per p,
        planarPartial_periodic hw_per 0 p, planarPartial_periodic hφ_per 0 p]
    · simp only [mt (hstrip_shift p).mp hp, hp, ↓reduceIte]
  have hH₀_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      H₀ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = H₀ p := fun p ↦ by
    dsimp only [H₀]
    by_cases hp : p ∈ layerStrip f g
    · simp only [(hstrip_shift p).mpr hp, hp, ↓reduceIte, hw_per p, hφ_per p]
    · simp only [mt (hstrip_shift p).mp hp, hp, ↓reduceIte]
  have hdiv_F := integral_layerPeriodic_div_eq_zero hf hg hΛ (hF_c1 0) (hF_c1 1) hF0_per
    fun p hp ↦ ⟨by simp only [F, hp, ↓reduceIte], by simp only [F, hp, ↓reduceIte]⟩
  have hdiv_H := integral_layerPeriodic_div_eq_zero hf hg hΛ hH₀_c1 contDiff_const hH₀_per
    fun p hp ↦ ⟨by simp only [H₀, hp, ↓reduceIte], rfl⟩
  have hdiv_F_cell : ∫ p in layerCell f g Λ,
      (star (w p) * Elasticity.planarScalarLaplacian φ p -
        star (Elasticity.planarScalarLaplacian w p) * φ p) = 0 := by
    rw [← hdiv_F]
    refine setIntegral_congr_fun (isOpen_layerCell hf hg Λ).measurableSet fun p hp ↦ ?_
    have hp_st : p ∈ layerStrip f g := by
      rw [mem_layerCell_iff] at hp; exact (mem_layerStrip_iff f g p).mpr ⟨hp.2.2.1, hp.2.2.2⟩
    have hnh : layerStrip f g ∈ 𝓝 p := (isOpen_layerStrip hf hg).mem_nhds hp_st
    have hw_at : ContDiffAt ℝ 2 w p := hw_c2.contDiffAt hnh
    have hw_d : DifferentiableAt ℝ w p := hw_at.differentiableAt two_ne_zero
    have hφ_d : DifferentiableAt ℝ φ p := hφ_c1.differentiable one_ne_zero p
    have hφ_at : ContDiffAt ℝ 2 φ p := hφ_c2.contDiffAt
    have hstep : ∀ j : Fin 2, Elasticity.planarPartial j (F j) p =
        star (w p) * Elasticity.planarPartial j (Elasticity.planarPartial j φ) p -
        star (Elasticity.planarPartial j (Elasticity.planarPartial j w) p) * φ p := fun j ↦ by
      have hev : F j =ᶠ[𝓝 p] fun q ↦
          star (w q) * Elasticity.planarPartial j φ q -
            star (Elasticity.planarPartial j w q) * φ q :=
        Filter.eventually_of_mem hnh fun q hq ↦ by simp only [F, hq, ↓reduceIte]
      have hstar_w : DifferentiableAt ℝ (fun q ↦ star (w q)) p :=
        Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp p hw_d
      have hstar_dw : DifferentiableAt ℝ (fun q ↦ star (Elasticity.planarPartial j w q)) p :=
        Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp p
          (hw_at.differentiableAt_planarPartial j)
      have h1 : DifferentiableAt ℝ (fun q ↦ star (w q) * Elasticity.planarPartial j φ q) p :=
        hstar_w.mul (hφ_at.differentiableAt_planarPartial j)
      have h2 : DifferentiableAt ℝ (fun q ↦ star (Elasticity.planarPartial j w q) * φ q) p :=
        hstar_dw.mul hφ_d
      rw [Elasticity.planarPartial_congr_nhds j hev, Elasticity.planarPartial_sub j h1 h2,
        Elasticity.planarPartial_mul j hstar_w (hφ_at.differentiableAt_planarPartial j),
        Elasticity.planarPartial_mul j hstar_dw hφ_d,
        Elasticity.planarPartial_star j w p,
        Elasticity.planarPartial_star j (Elasticity.planarPartial j w) p]
      ring
    rw [hstep 0, hstep 1, Elasticity.planarScalarLaplacian_def,
      Elasticity.planarScalarLaplacian_def, star_add]
    ring
  have hdiv_H_cell : ∫ p in layerCell f g Λ,
      (star (Elasticity.planarPartial 0 w p) * φ p +
        star (w p) * Elasticity.planarPartial 0 φ p) = 0 := by
    rw [← hdiv_H]
    refine setIntegral_congr_fun (isOpen_layerCell hf hg Λ).measurableSet fun p hp ↦ ?_
    have hp_st : p ∈ layerStrip f g := by
      rw [mem_layerCell_iff] at hp; exact (mem_layerStrip_iff f g p).mpr ⟨hp.2.2.1, hp.2.2.2⟩
    have hnh : layerStrip f g ∈ 𝓝 p := (isOpen_layerStrip hf hg).mem_nhds hp_st
    have hw_d : DifferentiableAt ℝ w p := (hw_c2.contDiffAt hnh).differentiableAt two_ne_zero
    have hφ_d : DifferentiableAt ℝ φ p := hφ_c1.differentiable one_ne_zero p
    have hev : H₀ =ᶠ[𝓝 p] fun q ↦ star (w q) * φ q :=
      Filter.eventually_of_mem hnh fun q hq ↦ by simp only [H₀, hq, ↓reduceIte]
    have hstar_w : DifferentiableAt ℝ (fun q ↦ star (w q)) p :=
      Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp p hw_d
    have hz1 : Elasticity.planarPartial 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) p = 0 :=
      Elasticity.planarPartial_zero 1 p
    rw [Elasticity.planarPartial_congr_nhds 0 hev,
      Elasticity.planarPartial_mul 0 hstar_w hφ_d,
      Elasticity.planarPartial_star 0 w p, hz1, add_zero]
    ring
  have hlap_φ_c : Continuous (Elasticity.planarScalarLaplacian φ) := by
    have heq : Elasticity.planarScalarLaplacian φ = fun p ↦
        Elasticity.planarPartial 0 (Elasticity.planarPartial 0 φ) p +
          Elasticity.planarPartial 1 (Elasticity.planarPartial 1 φ) p :=
      funext fun p ↦ Elasticity.planarScalarLaplacian_def φ p
    rw [heq]
    have hc : ∀ j : Fin 2, Continuous
        (Elasticity.planarPartial j (Elasticity.planarPartial j φ)) := fun j ↦
      (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp
        ((hdφ_c1 j).continuous_fderiv one_ne_zero)
    exact (hc 0).add (hc 1)
  have hlap_w_c : ContinuousOn (Elasticity.planarScalarLaplacian w) (layerStrip f g) := by
    have heq : Elasticity.planarScalarLaplacian w = fun p ↦
        Elasticity.planarPartial 0 (Elasticity.planarPartial 0 w) p +
          Elasticity.planarPartial 1 (Elasticity.planarPartial 1 w) p :=
      funext fun p ↦ Elasticity.planarScalarLaplacian_def w p
    rw [heq]
    have hc : ∀ j : Fin 2, ContinuousOn
        (Elasticity.planarPartial j (Elasticity.planarPartial j w)) (layerStrip f g) := fun j ↦
      (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp_continuousOn
        ((hdw_c1 j).continuousOn_fderiv_of_isOpen (isOpen_layerStrip hf hg) le_rfl)
    exact (hc 0).add (hc 1)
  have hw_c : ContinuousOn (fun p ↦ star (w p)) (layerStrip f g) :=
    Complex.conjCLE.continuous.comp_continuousOn hw_c2.continuousOn
  have hi_w_lapφ : IntegrableOn (fun p ↦ star (w p) * Elasticity.planarScalarLaplacian φ p)
      (layerCell f g Λ) volume := by
    refine integrableOn_layerCell_of_cutoff hf hg hφ (hw_c.mul hlap_φ_c.continuousOn)
      fun {q} hq ↦ ?_
    have hev0 : Elasticity.planarPartial 0 φ =ᶠ[𝓝 q] 0 :=
      hq.eventually_nhds.mono fun r hr ↦ by
        rw [Elasticity.planarPartial_congr_nhds 0 hr, Elasticity.planarPartial_zero]; rfl
    have hev1 : Elasticity.planarPartial 1 φ =ᶠ[𝓝 q] 0 :=
      hq.eventually_nhds.mono fun r hr ↦ by
        rw [Elasticity.planarPartial_congr_nhds 1 hr, Elasticity.planarPartial_zero]; rfl
    have hl0 : Elasticity.planarScalarLaplacian φ q = 0 := by
      rw [Elasticity.planarScalarLaplacian_def,
        Elasticity.planarPartial_congr_nhds 0 hev0,
        Elasticity.planarPartial_congr_nhds 1 hev1,
        Elasticity.planarPartial_zero, Elasticity.planarPartial_zero, add_zero]
    simp [hl0]
  have hi_lapw_φ : IntegrableOn (fun p ↦ star (Elasticity.planarScalarLaplacian w p) * φ p)
      (layerCell f g Λ) volume :=
    integrableOn_layerCell_of_cutoff hf hg hφ
      ((Complex.conjCLE.continuous.comp_continuousOn hlap_w_c).mul hφ_c1.continuous.continuousOn)
      fun {q} hq ↦ by simp [hq.eq_of_nhds]
  have hi_dw0_φ : IntegrableOn (fun p ↦ star (Elasticity.planarPartial 0 w p) * φ p)
      (layerCell f g Λ) volume :=
    integrableOn_layerCell_of_cutoff hf hg hφ
      ((Complex.conjCLE.continuous.comp_continuousOn (hdw_c1 0).continuousOn).mul
        hφ_c1.continuous.continuousOn)
      fun {q} hq ↦ by simp [hq.eq_of_nhds]
  have hi_w_dφ0 : IntegrableOn (fun p ↦ star (w p) * Elasticity.planarPartial 0 φ p)
      (layerCell f g Λ) volume :=
    integrableOn_layerCell_of_cutoff hf hg hφ
      (hw_c.mul (hdφ_c1 0).continuous.continuousOn) fun {q} hq ↦ by
        have hd0 : Elasticity.planarPartial 0 φ q = 0 := by
          rw [Elasticity.planarPartial_congr_nhds 0 hq, Elasticity.planarPartial_zero]
        simp [hd0]
  have hi_w_φ : IntegrableOn (fun p ↦ star (w p) * φ p) (layerCell f g Λ) volume :=
    integrableOn_layerCell_of_cutoff hf hg hφ (hw_c.mul hφ_c1.continuous.continuousOn)
      fun {q} hq ↦ by simp [hq.eq_of_nhds]
  rw [integral_sub hi_w_lapφ hi_lapw_φ, sub_eq_zero] at hdiv_F_cell
  rw [integral_add hi_dw0_φ hi_w_dφ0, add_eq_zero_iff_eq_neg] at hdiv_H_cell
  have hlapw_eq : ∫ p in layerCell f g Λ, star (Elasticity.planarScalarLaplacian w p) * φ p =
      (2 * Complex.I * ((κ * Real.sin θ : ℝ) : ℂ)) *
        (∫ p in layerCell f g Λ, star (Elasticity.planarPartial 0 w p) * φ p) -
      ((κ ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) * ∫ p in layerCell f g Λ, star (w p) * φ p := by
    have hcongr : ∫ p in layerCell f g Λ, star (Elasticity.planarScalarLaplacian w p) * φ p =
        ∫ p in layerCell f g Λ,
          ((2 * Complex.I * ((κ * Real.sin θ : ℝ) : ℂ)) *
            (star (Elasticity.planarPartial 0 w p) * φ p) -
          ((κ ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) * (star (w p) * φ p)) := by
      refine setIntegral_congr_fun (isOpen_layerCell hf hg Λ).measurableSet fun p hp ↦ ?_
      have hp_st : p ∈ layerStrip f g := by
        rw [mem_layerCell_iff] at hp; exact (mem_layerStrip_iff f g p).mpr ⟨hp.2.2.1, hp.2.2.2⟩
      rw [planarScalarLaplacian_layerPeriodicGauge (isOpen_layerStrip hf hg) hv_c2 hv_pde hp_st,
        star_sub, star_mul', star_mul']
      simp only [star_neg, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofNat]
      ring
    rw [hcongr, integral_sub (hi_dw0_φ.const_mul _) (hi_w_φ.const_mul _),
      integral_const_mul, integral_const_mul]
  have hinner_val : ⟪layerPeriodicValL hf hg Λ u, layerPeriodicValL hf hg Λ ψ⟫_ℂ =
      ∫ p in layerCell f g Λ, star (w p) * φ p := by
    rw [L2.inner_def]
    have hcongr : ∫ p, ⟪(layerPeriodicValL hf hg Λ u : EuclideanSpace ℝ (Fin 2) → ℂ) p,
          (layerPeriodicValL hf hg Λ ψ : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ
          ∂volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2))) =
        ∫ p, star (w p) * φ p
          ∂volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, layerPeriodicValL_ofLayerPeriodicSmoothCutoff_ae hf hg Λ hφ]
        with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply, mul_comm]; rfl
    rw [hcongr, coe_layerCellOpens]
  have hinner_d0 : ⟪layerPeriodicValL hf hg Λ u, layerPeriodicPartialL hf hg Λ 0 ψ⟫_ℂ =
      ∫ p in layerCell f g Λ, star (w p) * Elasticity.planarPartial 0 φ p := by
    rw [L2.inner_def]
    have hcongr : ∫ p, ⟪(layerPeriodicValL hf hg Λ u : EuclideanSpace ℝ (Fin 2) → ℂ) p,
          (layerPeriodicPartialL hf hg Λ 0 ψ : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ
          ∂volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2))) =
        ∫ p, star (w p) * Elasticity.planarPartial 0 φ p
          ∂volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, layerPeriodicPartialL_ofLayerPeriodicSmoothCutoff_ae hf hg Λ 0 hφ]
        with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply, mul_comm]; rfl
    rw [hcongr, coe_layerCellOpens]
  have hibp_grad := hu_ibp φ hφ
  rw [inner_layerPeriodicH10_eq hf hg Λ u ψ, add_assoc, hibp_grad, hdiv_F_cell, hlapw_eq,
    hdiv_H_cell, hinner_val, hinner_d0]
  push_cast
  ring

private noncomputable def genericLayerPencil {H L : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (J D₀ : H →L[ℂ] L) (θ : ℝ) (z : ℂ) : H →L[ℂ] H :=
  (1 + z ^ 2 * ((Real.cos θ ^ 2 : ℝ) : ℂ)) • (J.adjoint.comp J) +
    (-2 * Complex.I * z * (Real.sin θ : ℂ)) • (D₀.adjoint.comp J)

private lemma differentiableOn_genericLayerPencil {H L : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (J D₀ : H →L[ℂ] L) (θ : ℝ) :
    DifferentiableOn ℂ (genericLayerPencil J D₀ θ) univ := by
  let K₁ := J.adjoint.comp J
  let K₂ := D₀.adjoint.comp J
  have hf₁ : Differentiable ℂ (fun z : ℂ ↦ (1 : ℂ) + z ^ 2 * ((Real.cos θ ^ 2 : ℝ) : ℂ)) :=
    (differentiable_const (1 : ℂ)).add ((differentiable_id.pow 2).mul_const _)
  have hf₂ : Differentiable ℂ (fun z : ℂ ↦ -2 * Complex.I * z * (Real.sin θ : ℂ)) :=
    ((differentiable_const (-2 * Complex.I)).mul differentiable_id).mul_const _
  exact ((hf₁.smul_const K₁).add (hf₂.smul_const K₂)).differentiableOn

private lemma isCompactOperator_genericLayerPencil {H L : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {J : H →L[ℂ] L} (hJ : IsCompactOperator J) (D₀ : H →L[ℂ] L) (θ : ℝ)
    (z : ℂ) :
    IsCompactOperator (genericLayerPencil J D₀ θ z) := by
  have hK₁ : IsCompactOperator (J.adjoint.comp J) := hJ.clm_comp J.adjoint
  have hK₂ : IsCompactOperator (D₀.adjoint.comp J) := hJ.clm_comp D₀.adjoint
  exact (hK₁.smul _).add (hK₂.smul _)

private lemma genericLayerPencil_zero {H L : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (J D₀ : H →L[ℂ] L) (θ : ℝ) :
    genericLayerPencil J D₀ θ 0 = J.adjoint.comp J := by
  simp [genericLayerPencil]

private lemma genericLayerPencil_apply_inner {H L : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (J D₀ : H →L[ℂ] L) (θ κ : ℝ) (u ψ : H) :
    ⟪(1 - genericLayerPencil J D₀ θ (κ : ℂ)) u, ψ⟫_ℂ =
      ⟪u, ψ⟫_ℂ - (((1 + κ ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) * ⟪J u, J ψ⟫_ℂ +
        (2 * Complex.I * ((κ * Real.sin θ : ℝ) : ℂ)) * ⟪J u, D₀ ψ⟫_ℂ) := by
  rw [sub_apply, one_apply_eq_self, inner_sub_left]
  dsimp only [genericLayerPencil]
  rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, inner_smul_left, inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have hstar1 : starRingEnd ℂ (1 + (κ : ℂ) ^ 2 * ((Real.cos θ ^ 2 : ℝ) : ℂ)) =
      ((1 + κ ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) := by
    rw [show (1 + (κ : ℂ) ^ 2 * ((Real.cos θ ^ 2 : ℝ) : ℂ)) =
        ((1 + κ ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.conj_ofReal]
  have hstar2 : starRingEnd ℂ (-2 * Complex.I * (κ : ℂ) * (Real.sin θ : ℂ)) =
      2 * Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) := by
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  rw [hstar1, hstar2]

private lemma isUnit_one_sub_layerSpectrumPencil_zero {f g : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfg : ∀ x, f x < g x) (θ : ℝ) :
    IsUnit (1 - genericLayerPencil (layerPeriodicValL hf.continuous hg.continuous Λ)
      (layerPeriodicPartialL hf.continuous hg.continuous Λ 0) θ 0) := by
  obtain ⟨c_P, hc_P, hpoinc⟩ := exists_layerPeriodicH10_poincare hΛ hf_per hg_per hf hg hfg
  let J := layerPeriodicValL hf.continuous hg.continuous Λ
  let D₀ := layerPeriodicPartialL hf.continuous hg.continuous Λ 0
  refine ContinuousLinearMap.isUnit_of_coercive (1 - genericLayerPencil J D₀ θ 0) hc_P fun u ↦ ?_
  have hinner : ⟪(1 - genericLayerPencil J D₀ θ 0) u, u⟫_ℂ =
      ((‖u‖ ^ 2 - ‖J u‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left, genericLayerPencil_zero J D₀ θ,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp
  have hgrad : ‖u‖ ^ 2 - ‖J u‖ ^ 2 =
      ‖MagneticSchrodinger.ComplexW12.reGrad (u : MagneticSchrodinger.ComplexW12 volume
        (layerCellOpens hf.continuous hg.continuous Λ))‖ ^ 2 +
      ‖MagneticSchrodinger.ComplexW12.imGrad (u : MagneticSchrodinger.ComplexW12 volume
        (layerCellOpens hf.continuous hg.continuous Λ))‖ ^ 2 := by
    have hnorm : ‖u‖ ^ 2 = ‖J u‖ ^ 2 +
        ‖MagneticSchrodinger.ComplexW12.reGrad (u : MagneticSchrodinger.ComplexW12 volume
          (layerCellOpens hf.continuous hg.continuous Λ))‖ ^ 2 +
        ‖MagneticSchrodinger.ComplexW12.imGrad (u : MagneticSchrodinger.ComplexW12 volume
          (layerCellOpens hf.continuous hg.continuous Λ))‖ ^ 2 := by
      change ‖u.val‖ ^ 2 = _
      rw [show J u = MagneticSchrodinger.ComplexW12.toLp u.val from
          layerPeriodicValL_apply hf.continuous hg.continuous Λ u,
        MagneticSchrodinger.ComplexW12.norm_toLp_sq, MagneticSchrodinger.ComplexW12.norm_sq_eq,
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val.re,
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val.im,
        ← MagneticSchrodinger.ComplexW12.reGrad_apply,
        ← MagneticSchrodinger.ComplexW12.imGrad_apply]
      ring
    linarith
  rw [hinner, RCLike.re_to_complex, Complex.ofReal_re, hgrad]
  exact (hpoinc u).trans_eq (by ring)

private lemma not_isUnit_one_sub_layerSpectrumPencil_of_eigenvalue {f g : ℝ → ℝ} {Λ : ℝ}
    (hΛ : 0 < Λ) (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hfg : ∀ x, f x < g x) {θ κ : ℝ}
    (hκ : IsLayerDirichletEigenvalue f g Λ θ κ) :
    ¬ IsUnit (1 - genericLayerPencil (layerPeriodicValL hf.continuous hg.continuous Λ)
      (layerPeriodicPartialL hf.continuous hg.continuous Λ 0) θ (κ : ℂ)) := by
  obtain ⟨hκ_pos, v, hv_c2, hv_cont, hv_bdry, hv_qper, hv_pde, hv_ne⟩ :=
    isLayerDirichletEigenvalue_iff.mp hκ
  obtain ⟨u, hu_ne, hu_weak⟩ := layerGauge_weak_eq hf.continuous hg.continuous hΛ hf_per hg_per
    hfg hκ_pos hv_c2 hv_cont hv_bdry hv_qper hv_pde hv_ne
  let J := layerPeriodicValL hf.continuous hg.continuous Λ
  let D₀ := layerPeriodicPartialL hf.continuous hg.continuous Λ 0
  let T := 1 - genericLayerPencil J D₀ θ (κ : ℂ)
  have hzero_cut : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
      (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ),
      ⟪T u, ofLayerPeriodicSmoothCutoff hf.continuous hg.continuous Λ hφ⟫_ℂ = 0 := fun φ hφ ↦ by
    dsimp only [T]
    rw [genericLayerPencil_apply_inner J D₀ θ κ u
      (ofLayerPeriodicSmoothCutoff hf.continuous hg.continuous Λ hφ), ← hu_weak φ hφ, sub_self]
  have hclosed : IsClosed {w : LayerPeriodicH10 hf.continuous hg.continuous Λ | ⟪T u, w⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hzero_all : ∀ w : LayerPeriodicH10 hf.continuous hg.continuous Λ, ⟪T u, w⟫_ℂ = 0 :=
    LayerPeriodicH10.forall_of_smoothCutoff hf.continuous hg.continuous Λ hclosed hzero_cut
  have hTu : T u = 0 := inner_self_eq_zero.mp (hzero_all (T u))
  intro hunit
  exact hu_ne ((ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1 (hTu.trans (map_zero T).symm))

/-- **Finiteness of quasi-periodic layer Dirichlet eigenvalues on compact intervals**: for a
`Λ`-periodic layer strip between `C²` `Λ`-periodic profiles `f < g` and any fixed incidence angle
`θ`, the set of quasi-periodic Dirichlet eigenvalues `IsLayerDirichletEigenvalue f g Λ θ κ` has
finite intersection with every compact interval `[a, b]`. -/
theorem finite_isLayerDirichletEigenvalue_on_Icc {f g : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfg : ∀ x, f x < g x) (θ a b : ℝ) :
    ({κ : ℝ | IsLayerDirichletEigenvalue f g Λ θ κ} ∩ Icc a b).Finite := by
  let J := layerPeriodicValL hf.continuous hg.continuous Λ
  let D₀ := layerPeriodicPartialL hf.continuous hg.continuous Λ 0
  let K := genericLayerPencil J D₀ θ
  have hunit0 : IsUnit (1 - K 0) :=
    isUnit_one_sub_layerSpectrumPencil_zero hΛ hf_per hg_per hf hg hfg θ
  have hdich := PaperLib.ContinuousLinearMap.analytic_fredholm_one_sub_compact
    isOpen_univ isConnected_univ (differentiableOn_genericLayerPencil J D₀ θ)
    fun z _ ↦ isCompactOperator_genericLayerPencil
      (isCompactOperator_layerPeriodicValL hΛ hf_per hg_per hf hg hfg) D₀ θ z
  have hnot_all : ¬ ∀ z ∈ (univ : Set ℂ),
      Module.End.HasEigenvalue
        (K z : Module.End ℂ (LayerPeriodicH10 hf.continuous hg.continuous Λ)) 1 := fun hall ↦ by
    obtain ⟨v, hv_eig⟩ := (hall 0 (mem_univ 0)).exists_hasEigenvector
    have hv0 : (1 - K 0) v = 0 := by
      have h1 : (K 0) v = v := by simpa using hv_eig.1
      rw [sub_apply, one_apply_eq_self, h1, sub_self]
    exact hv_eig.2 ((ContinuousLinearMap.isUnit_iff_bijective.mp hunit0).1
      (hv0.trans (map_zero (1 - K 0)).symm))
  have hfin_c : ({z ∈ (univ : Set ℂ) | ¬ IsUnit (1 - K z)} ∩ (Complex.ofReal '' Icc a b)).Finite :=
    (hdich.resolve_left hnot_all).2.2.2.1 (Complex.ofReal '' Icc a b)
      (isCompact_Icc.image Complex.continuous_ofReal) (subset_univ _)
  refine Set.Finite.of_finite_image (f := Complex.ofReal) (hfin_c.subset ?_)
    Complex.ofReal_injective.injOn
  rintro _ ⟨κ, ⟨hκ, hab⟩, rfl⟩
  exact ⟨⟨mem_univ _, not_isUnit_one_sub_layerSpectrumPencil_of_eigenvalue hΛ hf_per hg_per hf hg
    hfg hκ⟩, κ, hab, rfl⟩

/-- **Discreteness of the quasi-periodic layer Dirichlet spectrum**: for a `Λ`-periodic layer
strip between `C²` `Λ`-periodic profiles `f < g` and any fixed incidence angle `θ`, the set of
quasi-periodic Dirichlet eigenvalues carries the discrete subspace topology. -/
theorem discreteTopology_isLayerDirichletEigenvalue {f g : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfg : ∀ x, f x < g x) (θ : ℝ) :
    DiscreteTopology {κ : ℝ | IsLayerDirichletEigenvalue f g Λ θ κ} := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨κ₀, hκ₀⟩
  let bad : Set ℝ :=
    ({κ : ℝ | IsLayerDirichletEigenvalue f g Λ θ κ} ∩ Icc (κ₀ - 1) (κ₀ + 1)) \ {κ₀}
  have hbad_closed : IsClosed bad :=
    (finite_isLayerDirichletEigenvalue_on_Icc hΛ hf_per hg_per hf hg hfg θ (κ₀ - 1)
      (κ₀ + 1)).sdiff.isClosed
  have hopen_U : IsOpen (Ioo (κ₀ - 1) (κ₀ + 1) \ bad) := isOpen_Ioo.sdiff hbad_closed
  have hpre : ((↑) : {κ : ℝ | IsLayerDirichletEigenvalue f g Λ θ κ} → ℝ) ⁻¹'
      (Ioo (κ₀ - 1) (κ₀ + 1) \ bad) = {⟨κ₀, hκ₀⟩} := by
    ext ⟨κ, hκ⟩
    simp only [mem_preimage, Set.mem_sdiff, mem_Ioo, mem_singleton_iff, Subtype.mk.injEq, bad]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hnot⟩
      by_contra hne
      exact hnot ⟨⟨hκ, ⟨hlo.le, hhi.le⟩⟩, hne⟩
    · intro h
      subst h
      exact ⟨⟨by linarith, by linarith⟩, fun hbad ↦ hbad.2 rfl⟩
  rw [← hpre]
  exact hopen_U.preimage continuous_subtypeVal

/-- Every nondegenerate compact interval `[a, b]` (`a < b`) contains a wavenumber avoiding the
quasi-periodic Dirichlet spectrum of the periodic layer strip `layerStrip f g`. -/
theorem exists_not_isLayerDirichletEigenvalue_mem_Icc {f g : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfg : ∀ x, f x < g x) (θ : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ κ ∈ Icc a b, ¬ IsLayerDirichletEigenvalue f g Λ θ κ := by
  by_contra h_all
  push Not at h_all
  have hsub : Icc a b ⊆ {κ : ℝ | IsLayerDirichletEigenvalue f g Λ θ κ} ∩ Icc a b :=
    fun κ hκ ↦ ⟨h_all κ hκ, hκ⟩
  have hinf : (Icc a b).Infinite := Set.Icc_infinite hab
  exact hinf
    ((finite_isLayerDirichletEigenvalue_on_Icc hΛ hf_per hg_per hf hg hfg θ a b).subset hsub)

end PeriodicGrating

end
