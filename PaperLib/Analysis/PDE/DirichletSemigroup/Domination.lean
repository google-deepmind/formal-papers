module

public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
import PaperLib.Analysis.Semigroups.Approximation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.Generator
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Heat-Kernel Domination and $L^1$-Ultracontractivity for the Dirichlet Laplacian Semigroup

Identifies the whole-space Dirichlet Laplacian semigroup on $\Omega = \top$ with the Euclidean heat
semigroup `TauCeti.heatSemigroup`, proves resolvent and semigroup domination by the Euclidean heat
kernel on arbitrary open domains $\Omega \subseteq E$, and extrapolates `dirichletSemigroupL2` on
bounded open domains to a positive, $L^1$/$L^\infty$-contractive, ultracontractive $C_0$-semigroup
`dirichletSemigroupL1` on $L^1(\Omega)$.

## Main declarations

* `TauCeti.PDE.LpToLpRestrictCLM_mono`, `TauCeti.PDE.extendByZeroRestrict_mono`
* `TauCeti.PDE.dirichletResolventL2_top_eq_heatSemigroup_resolvent`,
  `TauCeti.PDE.dirichletSemigroupL2_top_eq_heatSemigroup`
* `TauCeti.PDE.dirichletResolventL2_le_heatSemigroup_resolvent`,
  `TauCeti.PDE.dirichletSemigroupL2_le_heatSemigroup`,
  `TauCeti.PDE.abs_dirichletSemigroupL2_le_heatKernel_integral`
* `TauCeti.PDE.eLpNorm_one_dirichletSemigroupL2_le`, `TauCeti.PDE.dirichletSemigroupL1`,
  `TauCeti.PDE.dirichletSemigroupL1_apply_of_memLp_two`,
  `TauCeti.PDE.dirichletSemigroupL1_nonneg`, `TauCeti.PDE.dirichletSemigroupL1_mono`,
  `TauCeti.PDE.abs_dirichletSemigroupL1_le_heatKernel_integral`,
  `TauCeti.PDE.eLpNorm_top_dirichletSemigroupL1_le_top`,
  `TauCeti.PDE.eLpNorm_top_dirichletSemigroupL1_le_one`
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter _root_.MeasureTheory NormedSpace Set TopologicalSpace TauCeti.Semigroups
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace Laplacian NNReal Real
  Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Section 1: Whole-space heat semigroup identification and Euclidean heat-kernel domination -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem castLpₗᵢ_nonneg_iff {μ ν : Measure E} (h : μ = ν) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p μ) :
    0 ≤ castLpₗᵢ (𝕜 := ℝ) h f ↔ 0 ≤ f := by
  subst h
  rw [← Lp.coeFn_nonneg, ← Lp.coeFn_nonneg]
  constructor <;> intro hf <;> filter_upwards [hf] with x hx
  · rw [Pi.zero_apply, ← coeFn_castLpₗᵢ (𝕜 := ℝ) rfl f x]; exact hx
  · rw [Pi.zero_apply, coeFn_castLpₗᵢ (𝕜 := ℝ) rfl f x]; exact hx

/-- `MeasureTheory.LpToLpRestrictCLM` is monotone on real `L^p`. -/
theorem LpToLpRestrictCLM_mono (s : Set E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f g : Lp ℝ p (volume : Measure E)} (hfg : f ≤ g) :
    LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) p s f ≤
      LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) p s g := by
  rw [← Lp.coeFn_le] at hfg ⊢
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ s f, LpToLpRestrictCLM_coeFn ℝ s g,
    hfg.filter_mono (ae_mono Measure.restrict_le_self)] with x h1 h2 h3; rwa [h1, h2]

/-- `TauCeti.extendByZeroRestrict` is monotone on real `L^p`. -/
theorem extendByZeroRestrict_mono {s : Set E} (hs : NullMeasurableSet s (volume : Measure E))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f g : Lp ℝ p (volume.restrict s)} (hfg : f ≤ g) :
    extendByZeroRestrict ℝ (volume : Measure E) hs f ≤
      extendByZeroRestrict ℝ (volume : Measure E) hs g := by
  rw [← Lp.coeFn_le] at hfg ⊢
  have hfg' : ∀ᵐ x ∂volume, x ∈ s → f x ≤ g x := (ae_restrict_iff'₀ hs).mp hfg
  filter_upwards [coeFn_extendByZeroRestrict ℝ hs f, coeFn_extendByZeroRestrict ℝ hs g, hfg']
    with x h1 h2 h3
  rw [h1, h2]; by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx, h3 hx]
  · simp [Set.indicator_of_notMem hx]

private theorem castLp_top_value_ofTestFunctionₗ (phi : 𝓓((⊤ : Opens E), ℝ)) :
    castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) Measure.restrict_univ
        (W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 phi)) =
      (phi.contDiff.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport).toLp
        (phi : E → ℝ) := by
  have h1 : (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) Measure.restrict_univ
      (W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 phi)) : E → ℝ) =ᵐ[volume] (phi : E → ℝ) :=
    (W1p.value_ofTestFunctionₗ_top_ae phi).mono fun x hx ↦ (coeFn_castLpₗᵢ _ _ x).trans hx
  exact Lp.ext (h1.trans (phi.contDiff.continuous.memLp_of_hasCompactSupport
    phi.hasCompactSupport).coeFn_toLp.symm)

private theorem dirichletResolventL2_top_testFunction {lam : ℝ} (hlam : 0 < lam)
    (phi : 𝓓((⊤ : Opens E), ℝ)) :
    let hφ2 : MemLp (phi : E → ℝ) 2 volume :=
      phi.contDiff.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport
    let hΔ2 : MemLp (Δ (phi : E → ℝ)) 2 volume :=
      (phi.contDiff.of_le (by simp)).continuous_laplacian.memLp_of_hasCompactSupport
        phi.hasCompactSupport.laplacian
    let c := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (Measure.restrict_univ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)
    dirichletResolventL2 (⊤ : Opens E) hlam
      (c.symm (lam • hφ2.toLp (phi : E → ℝ) - hΔ2.toLp (Δ (phi : E → ℝ)))) =
      c.symm (hφ2.toLp (phi : E → ℝ)) := by
  intro hφ2 hΔ2 c
  set u0 : W1p0 volume (⊤ : Opens E) 2 :=
    ⟨W1p.ofTestFunctionₗ volume ⊤ 2 phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have hu0_cast : c (W1p.value (u0 : W1p volume ⊤ 2)) = hφ2.toLp (phi : E → ℝ) :=
    castLp_top_value_ofTestFunctionₗ phi
  have hW : u0 = dirichletResolventW1p0 ⊤ hlam
      (c.symm (lam • hφ2.toLp (phi : E → ℝ) - hΔ2.toLp (Δ (phi : E → ℝ)))) := by
    refine eq_dirichletResolventW1p0 ⊤ hlam fun v ↦ ?_
    have hclosed : IsClosed {w : W1p volume ⊤ 2 |
        ⟪W1p.gradient (u0 : W1p volume ⊤ 2), W1p.gradient w⟫_ℝ +
          lam * ⟪W1p.value (u0 : W1p volume ⊤ 2), W1p.value w⟫_ℝ =
          ⟪c.symm (lam • hφ2.toLp (phi : E → ℝ) - hΔ2.toLp (Δ (phi : E → ℝ))),
            W1p.value w⟫_ℝ} :=
      isClosed_eq ((continuous_const.inner W1p.gradient.continuous).add
        (continuous_const.mul (continuous_const.inner W1p.value.continuous)))
        (continuous_const.inner W1p.value.continuous)
    have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun psi ↦ ?_) v.property
    · simpa only [Set.mem_ofPred_eq, dirichletForm_apply] using hmem
    · simp only [Set.mem_ofPred_eq]
      have hψ2 : MemLp (psi : E → ℝ) 2 volume :=
        psi.contDiff.continuous.memLp_of_hasCompactSupport psi.hasCompactSupport
      have hψ_cast : c (W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 psi)) =
          hψ2.toLp (psi : E → ℝ) := castLp_top_value_ofTestFunctionₗ psi
      rw [← c.inner_map_map (c.symm _), LinearIsometryEquiv.apply_symm_apply, hψ_cast,
        inner_sub_left, inner_smul_left]; simp only [conj_trivial]
      have hval_eq : ⟪W1p.value (u0 : W1p volume ⊤ 2),
          W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 psi)⟫_ℝ =
          ⟪hφ2.toLp (phi : E → ℝ), hψ2.toLp (psi : E → ℝ)⟫_ℝ := by
        rw [← c.inner_map_map, hu0_cast, hψ_cast]
      have hgrad_eq : ⟪W1p.gradient (u0 : W1p volume ⊤ 2),
          W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 psi)⟫_ℝ =
          -⟪hΔ2.toLp (Δ (phi : E → ℝ)), hψ2.toLp (psi : E → ℝ)⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]; simp only [Opens.coe_top, Measure.restrict_univ]
        have hL : ∫ x, ⟪W1p.gradient (u0 : W1p volume ⊤ 2) x,
            W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 psi) x⟫_ℝ =
            ∫ x, ⟪_root_.gradient (phi : E → ℝ) x, _root_.gradient (psi : E → ℝ) x⟫_ℝ :=
          integral_congr_ae (by
            filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) phi,
              W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) psi] with x h1 h2
            rw [h1, h2])
        have hR : ∫ x, ⟪(hΔ2.toLp (Δ (phi : E → ℝ))) x, (hψ2.toLp (psi : E → ℝ)) x⟫_ℝ =
            ∫ x, (psi : E → ℝ) x * Δ (phi : E → ℝ) x :=
          integral_congr_ae (by
            filter_upwards [hΔ2.coeFn_toLp, hψ2.coeFn_toLp] with x h1 h2
            simp [RCLike.inner_apply, h1, h2])
        rw [hL, hR]
        exact integral_inner_gradient_eq_neg_integral_mul_laplacian
          (fun _ _ ↦ (phi.contDiff.of_le (by simp)).contDiffAt)
          (psi.contDiff.of_le (by simp)) psi.hasCompactSupport
      rw [hval_eq, hgrad_eq]; ring
  rw [dirichletResolventL2_apply, ← hW, ← hu0_cast, LinearIsometryEquiv.symm_apply_apply]

private theorem dirichletResolventL2_top_translate {lam : ℝ} (hlam : 0 < lam)
    (y : E) (g : Lp ℝ 2 (volume : Measure E)) :
    let c := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (Measure.restrict_univ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)
    c (dirichletResolventL2 (⊤ : Opens E) hlam (c.symm (volume.translateLp 2 y g))) =
      volume.translateLp 2 y (c (dirichletResolventL2 (⊤ : Opens E) hlam (c.symm g))) := by
  intro c
  set u := dirichletResolventW1p0 (⊤ : Opens E) hlam (c.symm g)
  have hmaps : ∀ a : E, MapsTo (· + a) ((⊤ : Opens E) : Set E) ((⊤ : Opens E) : Set E) :=
    fun _ _ _ ↦ trivial
  let uTy : W1p0 volume (⊤ : Opens E) 2 :=
    ⟨W1p.translate (hmaps y) (u : W1p volume ⊤ 2),
      W1p.translate_mem_w1p0Submodule (hmaps y) (fun _ _ ↦ trivial) u.property⟩
  have huTy : uTy = dirichletResolventW1p0 ⊤ hlam (c.symm (volume.translateLp 2 y g)) := by
    refine eq_dirichletResolventW1p0 ⊤ hlam fun v ↦ ?_
    let vTy : W1p0 volume (⊤ : Opens E) 2 :=
      ⟨W1p.translate (hmaps (-y)) (v : W1p volume ⊤ 2),
        W1p.translate_mem_w1p0Submodule (hmaps (-y)) (fun _ _ ↦ trivial) v.property⟩
    have hv_eq := dirichletForm_dirichletResolventW1p0 ⊤ hlam (c.symm g) vTy
    rw [dirichletForm_apply] at hv_eq ⊢
    have h1 : ⟪W1p.gradient (uTy.val : W1p volume ⊤ 2), W1p.gradient (v.val : W1p volume ⊤ 2)⟫_ℝ =
        ⟪W1p.gradient (u.val : W1p volume ⊤ 2), W1p.gradient (vTy.val : W1p volume ⊤ 2)⟫_ℝ := by
      have hgu := W1p.gradient_translate_ae (hmaps y) (u.val : W1p volume ⊤ 2)
      have hgv := W1p.gradient_translate_ae (hmaps (-y)) (v.val : W1p volume ⊤ 2)
      simp only [Opens.coe_top, Measure.restrict_univ] at hgu hgv
      rw [L2.inner_def, L2.inner_def]; simp only [Opens.coe_top, Measure.restrict_univ]
      rw [integral_congr_ae (hgu.mono fun x hx ↦ show ⟪W1p.gradient uTy.val x, _⟫_ℝ = _ by rw [hx]),
        integral_congr_ae (hgv.mono fun x hx ↦ show ⟪_, W1p.gradient vTy.val x⟫_ℝ = _ by rw [hx]),
        ← integral_add_right_eq_self _ (-y)]
      simp
    have h2 : ⟪W1p.value (uTy.val : W1p volume ⊤ 2), W1p.value (v.val : W1p volume ⊤ 2)⟫_ℝ =
        ⟪W1p.value (u.val : W1p volume ⊤ 2), W1p.value (vTy.val : W1p volume ⊤ 2)⟫_ℝ := by
      have hvu := W1p.value_translate_ae (hmaps y) (u.val : W1p volume ⊤ 2)
      have hvv := W1p.value_translate_ae (hmaps (-y)) (v.val : W1p volume ⊤ 2)
      simp only [Opens.coe_top, Measure.restrict_univ] at hvu hvv
      rw [L2.inner_def, L2.inner_def]; simp only [Opens.coe_top, Measure.restrict_univ]
      rw [integral_congr_ae (hvu.mono fun x hx ↦ show ⟪W1p.value uTy.val x, _⟫_ℝ = _ by rw [hx]),
        integral_congr_ae (hvv.mono fun x hx ↦ show ⟪_, W1p.value vTy.val x⟫_ℝ = _ by rw [hx]),
        ← integral_add_right_eq_self _ (-y)]
      simp
    have h3 : ⟪c.symm (volume.translateLp 2 y g), W1p.value (v.val : W1p volume ⊤ 2)⟫_ℝ =
        ⟪c.symm g, W1p.value (vTy.val : W1p volume ⊤ 2)⟫_ℝ := by
      have hvv := W1p.value_translate_ae (hmaps (-y)) (v.val : W1p volume ⊤ 2)
      simp only [Opens.coe_top, Measure.restrict_univ] at hvv
      rw [L2.inner_def, L2.inner_def]; simp only [Opens.coe_top, Measure.restrict_univ]
      have hL : (fun x ↦ ⟪(c.symm (volume.translateLp 2 y g) : E → ℝ) x,
          W1p.value (v.val : W1p volume ⊤ 2) x⟫_ℝ) =ᵐ[volume]
          fun x ↦ ⟪g (x + y), W1p.value (v.val : W1p volume ⊤ 2) x⟫_ℝ :=
        (Measure.coeFn_translateLp (mu := volume) y g).mono fun x hx ↦ by
          dsimp only [c]; rw [castLpₗᵢ_symm, coeFn_castLpₗᵢ, hx]; rfl
      have hR : (fun x ↦ ⟪(c.symm g : E →
          ℝ) x, W1p.value (vTy.val : W1p volume ⊤ 2) x⟫_ℝ) =ᵐ[volume]
          fun x ↦ ⟪g x, W1p.value (v.val : W1p volume ⊤ 2) (x + -y)⟫_ℝ :=
        hvv.mono fun x hx ↦ by dsimp only [c]; rw [castLpₗᵢ_symm, coeFn_castLpₗᵢ, hx]
      rw [integral_congr_ae hL, integral_congr_ae hR, ← integral_add_right_eq_self _ (-y)]; simp
    rw [h1, h2, h3]; exact hv_eq
  rw [dirichletResolventL2_apply, ← huTy, dirichletResolventL2_apply]
  refine Lp.ext ?_
  have h1 := W1p.value_translate_ae (hmaps y) (u : W1p volume ⊤ 2)
  simp only [Opens.coe_top, Measure.restrict_univ] at h1
  filter_upwards [h1,
    Measure.coeFn_translateLp (mu := volume) y (c (W1p.value (u : W1p volume ⊤ 2)))]
    with x hx1 hx2
  rw [coeFn_castLpₗᵢ, hx1, hx2]; exact (coeFn_castLpₗᵢ _ _ _).symm

private theorem dirichletResolventL2_top_comm_heatSemigroup {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ≥0) (g : Lp ℝ 2 (volume : Measure E)) :
    let c := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (Measure.restrict_univ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)
    c (dirichletResolventL2 (⊤ : Opens E) hlam
      (c.symm (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2)
        ENNReal.ofNat_ne_top t g))) =
      TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top t
        (c (dirichletResolventL2 (⊤ : Opens E) hlam (c.symm g))) := by
  intro c
  set R : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    c.toLinearIsometry.toContinuousLinearMap.comp
      ((dirichletResolventL2 ⊤ hlam).comp c.symm.toLinearIsometry.toContinuousLinearMap)
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [TauCeti.heatSemigroup_zero]
  have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  change R (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top t g) =
    TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top t (R g)
  rw [TauCeti.heatSemigroup_apply_apply (p := 2) ENNReal.ofNat_ne_top ht0 g,
    TauCeti.heatSemigroup_apply_apply (p := 2) ENNReal.ofNat_ne_top ht0 (R g)]
  have hint : Integrable (fun y : E ↦
      TauCeti.heatKernel (t : ℝ) y • volume.translateLp 2 (-y) g) :=
    ((TauCeti.integrable_heatKernel ht).norm.mul_const ‖g‖).mono'
      (((TauCeti.contDiff_heatKernel (E := E) (t : ℝ) (k := 0)).continuous.aestronglyMeasurable)
        |>.smul ((Measure.continuous_translateLp ENNReal.ofNat_ne_top g).comp
          continuous_neg).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by rw [norm_smul, LinearIsometryEquiv.norm_map])
  rw [← R.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [map_smul]; congr 1; exact dirichletResolventL2_top_translate hlam (-y) g

private theorem dirichletResolventL2_top_eq_heatSemigroup_resolvent_testFunction {lam : ℝ}
    (hlam : 0 < lam) (phi : 𝓓((⊤ : Opens E), ℝ)) :
    let hφ2 : MemLp (phi : E → ℝ) 2 volume :=
      phi.contDiff.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport
    let c := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (Measure.restrict_univ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)
    c (dirichletResolventL2 (⊤ : Opens E) hlam (c.symm (hφ2.toLp (phi : E → ℝ)))) =
      (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).resolvent lam hlam
        (hφ2.toLp (phi : E → ℝ)) := by
  intro hφ2 c
  set H : ContractionSemigroup (Lp ℝ 2 (volume : Measure E)) :=
    TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top
  set R : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    c.toLinearIsometry.toContinuousLinearMap.comp
      ((dirichletResolventL2 ⊤ hlam).comp c.symm.toLinearIsometry.toContinuousLinearMap)
  have hΔ2 : MemLp (Δ (phi : E → ℝ)) 2 volume :=
    (phi.contDiff.of_le (by simp)).continuous_laplacian.memLp_of_hasCompactSupport
      phi.hasCompactSupport.laplacian
  set fφ := hφ2.toLp (phi : E → ℝ); set gφ := hΔ2.toLp (Δ (phi : E → ℝ))
  have hmem : fφ ∈ H.domain := TauCeti.mem_domain_heatSemigroup (p := 2) ENNReal.ofNat_ne_top
    (phi.contDiff.of_le (by simp)) phi.hasCompactSupport hφ2.coeFn_toLp
  have hgen : H.generator ⟨fφ, by rw [StronglyContinuousSemigroup.generator_domain]; exact hmem⟩ =
      gφ := TauCeti.generator_heatSemigroup (p := 2) ENNReal.ofNat_ne_top
    (phi.contDiff.of_le (by simp)) phi.hasCompactSupport hφ2.coeFn_toLp hΔ2.coeFn_toLp
  have hR_comm_res : ∀ g : Lp ℝ 2 (volume : Measure E),
      R (H.resolvent lam hlam g) = H.resolvent lam hlam (R g) := fun g ↦ by
    rw [H.resolvent_apply, H.resolvent_apply,
      ← R.integral_comp_comm (H.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
        H.hasGrowthBound lam hlam g)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [map_smul, H.toStronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    congr 1; exact dirichletResolventL2_top_comm_heatSemigroup hlam s.toNNReal g
  have hR_img : R (lam • fφ - gφ) = fφ := by
    change c (dirichletResolventL2 ⊤ hlam (c.symm (lam • fφ - gφ))) = fφ
    rw [dirichletResolventL2_top_testFunction hlam phi, LinearIsometryEquiv.apply_symm_apply]
  have hleft : H.resolvent lam hlam (lam • fφ - gφ) = fφ := by
    simpa only [hgen] using H.resolventLeftInv lam hlam ⟨fφ, hmem⟩
  change R fφ = H.resolvent lam hlam fφ
  calc R fφ = R (H.resolvent lam hlam (lam • fφ - gφ)) := by rw [hleft]
    _ = H.resolvent lam hlam (R (lam • fφ - gφ)) := hR_comm_res _
    _ = H.resolvent lam hlam fφ := by rw [hR_img]

private theorem dirichletResolventL2_top_eq_heatSemigroup_resolvent_w1p0 {lam : ℝ} (hlam : 0 < lam)
    (w : W1p0 volume (⊤ : Opens E) 2) :
    castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) Measure.restrict_univ
        (dirichletResolventL2 (⊤ : Opens E) hlam (W1p.value (w : W1p volume ⊤ 2))) =
      (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).resolvent lam hlam
        (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) Measure.restrict_univ
          (W1p.value (w : W1p volume ⊤ 2))) := by
  set c := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (Measure.restrict_univ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)
  let S : Set (W1p volume (⊤ : Opens E) 2) := {z |
    c (dirichletResolventL2 ⊤ hlam (W1p.value z)) =
      (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).resolvent lam hlam
        (c (W1p.value z))}
  have hclW : IsClosed S :=
    isClosed_eq
      ((c.continuous.comp (dirichletResolventL2 ⊤ hlam).continuous).comp W1p.value.continuous)
      ((((TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).resolvent
        lam hlam).continuous.comp c.continuous).comp W1p.value.continuous)
  have hmem := w1p0Submodule_subset_of_isClosed (s := S) hclW (fun phi ↦ by
    simp only [S, Set.mem_ofPred_eq]
    have hcast := castLp_top_value_ofTestFunctionₗ phi
    have hval : W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 phi) = c.symm _ :=
      (LinearIsometryEquiv.eq_symm_apply c).mpr hcast
    rw [hcast, hval]
    exact dirichletResolventL2_top_eq_heatSemigroup_resolvent_testFunction hlam phi) w.property
  simpa only [S, Set.mem_ofPred_eq] using hmem

/-- On the whole space `Ω = ⊤`, `dirichletResolventL2 ⊤` agrees with the resolvent of
`TauCeti.heatSemigroup ENNReal.ofNat_ne_top` under `TauCeti.castLpₗᵢ`. -/
theorem dirichletResolventL2_top_eq_heatSemigroup_resolvent {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) Measure.restrict_univ
        (dirichletResolventL2 (⊤ : Opens E) hlam f) =
      (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).resolvent lam hlam
        (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) Measure.restrict_univ f) := by
  set c := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (Measure.restrict_univ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)
  have hcl : IsClosed {y : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) |
      c (dirichletResolventL2 ⊤ hlam y) =
        (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).resolvent lam hlam
          (c y)} :=
    isClosed_eq (c.continuous.comp (dirichletResolventL2 ⊤ hlam).continuous)
      (((TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).resolvent
        lam hlam).continuous.comp c.continuous)
  exact hcl.closure_subset_iff.mpr
    (by
      rintro _ ⟨w, rfl⟩
      rw [Set.mem_ofPred_eq, W1p0.valueL_apply]
      exact dirichletResolventL2_top_eq_heatSemigroup_resolvent_w1p0 hlam w)
    (W1p0.denseRange_valueL_two (mu := volume) (Omega := (⊤ : Opens E)) f)

/-- Identification of the whole-space Dirichlet semigroup `dirichletSemigroupL2 ⊤` with
`TauCeti.heatSemigroup ENNReal.ofNat_ne_top` under `TauCeti.castLpₗᵢ`. -/
theorem dirichletSemigroupL2_top_eq_heatSemigroup (t : ℝ≥0)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) Measure.restrict_univ
        (dirichletSemigroupL2 (⊤ : Opens E) t f) =
      TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top t
        (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) Measure.restrict_univ f) := by
  set H : ContractionSemigroup (Lp ℝ 2 (volume : Measure E)) :=
    TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top
  set c := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (Measure.restrict_univ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)
  have hlim1 : Tendsto (fun lam : ℝ ↦
      c (exp ((t : ℝ) • LinearPMap.yosidaApproximation (dirichletLaplacianL2 ⊤) lam) f))
      atTop (𝓝 (c (dirichletSemigroupL2 (⊤ : Opens E) t f))) :=
    (c.continuous.tendsto _).comp
      (tendsto_exp_yosidaApproximation_dirichletSemigroupL2 ⊤ t f)
  have hlim2 : Tendsto (fun lam : ℝ ↦
      exp ((t : ℝ) • LinearPMap.yosidaApproximation H.toStronglyContinuousSemigroup.generator lam)
        (c f)) atTop (𝓝 (H t (c f))) := by
    have h := (H.toStronglyContinuousSemigroup.tendstoUniformlyOn_exp_yosidaApproximation_generator
      (c f) (t : ℝ)).tendsto_at (right_mem_Icc.mpr t.coe_nonneg)
    simpa [H.toStronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using h
  refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hR_conj : ∀ g : Lp ℝ 2 (volume : Measure E),
      LinearPMap.resolvent H.toStronglyContinuousSemigroup.generator lam g =
        c (LinearPMap.resolvent (dirichletLaplacianL2 ⊤) lam (c.symm g)) := fun g ↦ by
    rw [H.generator_resolvent_eq hlam, resolvent_eq_dirichletResolventL2 ⊤ hlam]
    have h := dirichletResolventL2_top_eq_heatSemigroup_resolvent hlam (c.symm g)
    rw [LinearIsometryEquiv.apply_symm_apply] at h; exact h.symm
  have hpow : ∀ k : ℕ, ((lam • LinearPMap.resolvent H.toStronglyContinuousSemigroup.generator lam) ^
      k) (c f) = c (((lam • LinearPMap.resolvent (dirichletLaplacianL2 ⊤) lam) ^ k) f) := fun k ↦ by
    induction k with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, smul_apply, smul_apply,
        hR_conj, LinearIsometryEquiv.symm_apply_apply, map_smul]
  have hsum1 : HasSum (fun k : ℕ ↦ (Real.exp (-((t : ℝ) * lam)) * ((t : ℝ) * lam) ^ k /
      (k.factorial : ℝ)) • c (((lam • LinearPMap.resolvent (dirichletLaplacianL2 ⊤) lam) ^ k) f))
      (c (exp ((t : ℝ) • LinearPMap.yosidaApproximation (dirichletLaplacianL2 ⊤) lam) f)) :=
    ((hasSum_exp_yosida (dirichletLaplacianL2 ⊤) lam t f).map
      c.toLinearEquiv.toAddMonoidHom c.continuous).congr_fun fun k ↦ (map_smul c _ _).symm
  exact ((hasSum_exp_yosida H.toStronglyContinuousSemigroup.generator lam t (c f)).congr_fun
    fun k ↦ by rw [hpow k]).unique hsum1

private theorem posPart_sub_mem_w1p0Submodule_of_nonneg (Ω : Opens E)
    {u : W1p0 volume Ω 2} {v : W1p volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ W1p.value v x) :
    W1p.posPart ENNReal.ofNat_ne_top ((u : W1p volume Ω 2) - v) ∈
      w1p0Submodule (volume : Measure E) Ω 2 := by
  have hclosed : IsClosed {w : W1p volume Ω 2 |
      W1p.posPart ENNReal.ofNat_ne_top (w - v) ∈ w1p0Submodule (volume : Measure E) Ω 2} :=
    (w1p0Submodule (volume : Measure E) Ω 2).isClosed.preimage
      ((W1p.continuous_posPart (p := 2) ENNReal.ofNat_ne_top).comp
        (continuous_id.sub continuous_const))
  refine w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ ?_) u.property
  change W1p.posPart ENNReal.ofNat_ne_top (W1p.ofTestFunctionₗ volume Ω 2 phi - v) ∈
    w1p0Submodule (volume : Measure E) Ω 2
  refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top phi.hasCompactSupport
    phi.tsupport_subset ?_
  filter_upwards [Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 phi - v)),
    W1p.value_sub_ae (W1p.ofTestFunctionₗ volume Ω 2 phi) v,
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) phi, hv] with x hpos hsub hphi hvx hxK
  rw [W1p.value_posPart, hpos, hsub, Pi.sub_apply, hphi, image_eq_zero_of_notMem_tsupport hxK,
    zero_sub, max_eq_right (neg_nonpos.mpr hvx)]

private theorem inner_extendByZero_eq_restrict {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (Ω : Opens E)
    (a : Lp F 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (aΩ : Lp F 2 (volume.restrict (Ω : Set E)))
    (ha : (aΩ : E → F) =ᵐ[volume.restrict (Ω : Set E)] (a : E → F))
    (b : Lp F 2 (volume.restrict (Ω : Set E))) :
    ⟪a, extendByZeroLpₗᵢ ℝ (volume : Measure E) Ω.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) b⟫_ℝ = ⟪aΩ, b⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; simp only [Opens.coe_top, Measure.restrict_univ]
  have hext := coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) b
  simp only [Opens.coe_top, Measure.restrict_univ] at hext
  have hcong : (fun x ↦ ⟪a x, extendByZeroLpₗᵢ ℝ (volume : Measure E) Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) b x⟫_ℝ) =ᵐ[volume]
      (Ω : Set E).indicator (fun x ↦ ⟪a x, b x⟫_ℝ) := by
    filter_upwards [hext] with x h
    rw [h]; by_cases hx : x ∈ (Ω : Set E)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [integral_congr_ae hcong, integral_indicator Ω.isOpen.measurableSet]
  exact integral_congr_ae (ha.mono fun x hx ↦ by dsimp only; rw [hx])

private theorem dirichletForm_top_extendByZero (Ω : Opens E) (lam : ℝ)
    (V : W1p0 volume (⊤ : Opens E) 2) (w : W1p0 volume Ω 2) :
    dirichletForm (⊤ : Opens E) lam V (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) w) =
      ∫ x in (Ω : Set E),
        (⟪W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) (V : W1p volume ⊤ 2)) x,
          W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ +
          lam * (W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) (V : W1p volume ⊤ 2)) x *
            W1p.value (w : W1p volume Ω 2) x)) := by
  have h2 : Integrable (fun x ↦ lam *
      (W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) (V : W1p volume ⊤ 2)) x *
        W1p.value (w : W1p volume Ω 2) x)) (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (W1p.value _)).integrable_mul (Lp.memLp (W1p.value _))).const_mul lam
  rw [dirichletForm_apply, W1p0.gradient_extendByZeroL, W1p0.value_extendByZeroL,
    inner_extendByZero_eq_restrict Ω _ _ (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _),
    inner_extendByZero_eq_restrict Ω _ _ (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) _),
    L2.inner_def, W1p.inner_value_eq_setIntegral, ← integral_const_mul,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) h2]

private theorem inner_top_extendByZero (Ω : Opens E)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (w : W1p0 volume Ω 2) :
    ⟪(castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
        (Measure.restrict_univ :
          (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)).symm
        (extendByZeroRestrict ℝ (volume : Measure E) Ω.isOpen.nullMeasurableSet f),
        W1p.value ((W1p0.extendByZeroL (le_top : Ω ≤ ⊤) w : W1p0 volume ⊤ 2) : W1p volume ⊤ 2)⟫_ℝ =
      ⟪f, W1p.value (w : W1p volume Ω 2)⟫_ℝ := by
  rw [W1p0.value_extendByZeroL]
  refine inner_extendByZero_eq_restrict Ω _ f ?_ _
  have h1 := ((coeFn_extendByZeroRestrict ℝ Ω.isOpen.nullMeasurableSet f).filter_mono
    (ae_mono (Measure.restrict_le_self : volume.restrict (Ω : Set E) ≤ volume))).trans
    (indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet)
  exact h1.symm.mono fun x hx ↦ hx.trans (by rw [castLpₗᵢ_symm, coeFn_castLpₗᵢ])

private theorem posPart_sub_eq_zero_of_dirichletForm_eq (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (u : W1p0 volume Ω 2) (v : W1p volume Ω 2)
    (heq : (∫ x in (Ω : Set E),
        (⟪W1p.gradient (u : W1p volume Ω 2) x,
            W1p.gradient (W1p.posPart ENNReal.ofNat_ne_top ((u : W1p volume Ω 2) - v)) x⟫_ℝ +
          lam * (W1p.value (u : W1p volume Ω 2) x *
            W1p.value (W1p.posPart ENNReal.ofNat_ne_top ((u : W1p volume Ω 2) - v)) x))) -
      (∫ x in (Ω : Set E),
        (⟪W1p.gradient v x,
            W1p.gradient (W1p.posPart ENNReal.ofNat_ne_top ((u : W1p volume Ω 2) - v)) x⟫_ℝ +
          lam * (W1p.value v x *
            W1p.value (W1p.posPart ENNReal.ofNat_ne_top ((u : W1p volume Ω 2) - v)) x))) = 0) :
    W1p.value (W1p.posPart ENNReal.ofNat_ne_top ((u : W1p volume Ω 2) - v)) = 0 := by
  let μ := volume.restrict (Ω : Set E)
  set wW : W1p volume Ω 2 := W1p.posPart ENNReal.ofNat_ne_top ((u : W1p volume Ω 2) - v)
  have hint_u : Integrable (fun x ↦ ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient wW x⟫_ℝ +
      lam * (W1p.value (u : W1p volume Ω 2) x * W1p.value wW x)) μ :=
    (L2.integrable_inner (𝕜 := ℝ) _ _).add (((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _)
  have hint_v : Integrable (fun x ↦ ⟪W1p.gradient v x, W1p.gradient wW x⟫_ℝ +
      lam * (W1p.value v x * W1p.value wW x)) μ :=
    (L2.integrable_inner (𝕜 := ℝ) _ _).add (((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _)
  rw [← integral_sub hint_u hint_v] at heq
  have hnorm0 : ∫ x, (‖W1p.gradient wW x‖ ^ 2 + lam * W1p.value wW x ^ 2) ∂μ = 0 := by
    rw [← heq]; refine integral_congr_ae ?_
    have hsubg : (W1p.gradient ((u : W1p volume Ω 2) - v) : E → E) =ᵐ[μ]
        fun x ↦ W1p.gradient (u : W1p volume Ω 2) x - W1p.gradient v x := by
      rw [map_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [Lp.coeFn_posPart (W1p.value ((u : W1p volume Ω 2) - v)),
      W1p.gradient_posPart_ae ENNReal.ofNat_ne_top ((u : W1p volume Ω 2) - v),
      W1p.value_sub_ae (u : W1p volume Ω 2) v, hsubg] with x hvp hgp hsv hsg
    rw [W1p.value_posPart, hvp, hgp]
    by_cases hx : 0 < W1p.value ((u : W1p volume Ω 2) - v) x
    · rw [Set.indicator_of_mem (show x ∈ {y | 0 < W1p.value ((u : W1p volume Ω 2) - v) y} from hx),
        max_eq_left hx.le, hsv, Pi.sub_apply, hsg, norm_sub_sq_real]
      simp only [inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm (W1p.gradient v x)]
      ring
    · rw [Set.indicator_of_notMem
        (show x ∉ {y | 0 < W1p.value ((u : W1p volume Ω 2) - v) y} from hx),
        max_eq_right (not_lt.mp hx)]; simp
  rw [integral_add (Lp.memLp (W1p.gradient wW)).norm.integrable_sq
      (((Lp.memLp (W1p.value wW)).integrable_sq).const_mul lam), integral_const_mul,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    W1p.integral_value_sq_eq_norm_value_sq] at hnorm0
  exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖W1p.gradient wW‖, sq_nonneg ‖W1p.value wW‖]

/-- **Resolvent domination by the Euclidean heat resolvent.** For `λ > 0` and `0 ≤ f` in `L²(Ω)`,
`R₂(λ) f` is bounded above by the restriction to `Ω` of `heatSemigroup.resolvent λ` applied to the
zero-extension of `f`. -/
theorem dirichletResolventL2_le_heatSemigroup_resolvent (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} (hf : 0 ≤ f) :
    dirichletResolventL2 Ω hlam f ≤
      LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) 2 (Ω : Set E)
        ((TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).resolvent
          lam hlam (extendByZeroRestrict ℝ (volume : Measure E) Ω.isOpen.nullMeasurableSet f)) := by
  let c := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (Measure.restrict_univ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)
  let ef := extendByZeroRestrict ℝ (volume : Measure E) Ω.isOpen.nullMeasurableSet f
  let F_top : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := c.symm ef
  let u : W1p0 volume Ω 2 := dirichletResolventW1p0 Ω hlam f
  let V : W1p0 volume (⊤ : Opens E) 2 := dirichletResolventW1p0 ⊤ hlam F_top
  let vΩ : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (V : W1p volume ⊤ 2)
  have hF_nn : 0 ≤ F_top := (castLpₗᵢ_nonneg_iff Measure.restrict_univ 2 F_top).mp (by
    change 0 ≤ c (c.symm ef)
    rw [LinearIsometryEquiv.apply_symm_apply]
    simpa only [map_zero] using extendByZeroRestrict_mono Ω.isOpen.nullMeasurableSet 2 hf)
  have hV_nn : 0 ≤ dirichletResolventL2 ⊤ hlam F_top := dirichletResolventL2_nonneg ⊤ hlam hF_nn
  have hvΩ_nn : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ W1p.value vΩ x := by
    have hV_ae : ∀ᵐ x ∂volume.restrict ((⊤ : Opens E) : Set E),
        0 ≤ W1p.value (V : W1p volume ⊤ 2) x :=
      ((Lp.coeFn_nonneg _).2 hV_nn).mono fun x hx ↦ by
        rw [dirichletResolventL2_apply] at hx; exact hx
    filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (V : W1p volume ⊤ 2),
      hV_ae.filter_mono (ae_mono (Measure.restrict_mono
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) le_rfl))] with x h1 h2; rwa [h1]
  let w : W1p0 volume Ω 2 := ⟨W1p.posPart ENNReal.ofNat_ne_top ((u : W1p volume Ω 2) - vΩ),
    posPart_sub_mem_w1p0Submodule_of_nonneg Ω hvΩ_nn⟩
  have hdiff0 : (∫ x in (Ω : Set E),
      (⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ +
        lam * (W1p.value (u : W1p volume Ω 2) x * W1p.value (w : W1p volume Ω 2) x))) -
    (∫ x in (Ω : Set E),
      (⟪W1p.gradient vΩ x, W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ +
        lam * (W1p.value vΩ x * W1p.value (w : W1p volume Ω 2) x))) = 0 := by
    rw [← dirichletForm_eq_setIntegral Ω lam u w, ← dirichletForm_top_extendByZero Ω lam V w,
      dirichletForm_dirichletResolventW1p0 Ω hlam f w,
      dirichletForm_dirichletResolventW1p0 ⊤ hlam F_top _, inner_top_extendByZero Ω f w, sub_self]
  have hw0 : W1p.value (W1p.posPart ENNReal.ofNat_ne_top ((u : W1p volume Ω 2) - vΩ)) = 0 :=
    posPart_sub_eq_zero_of_dirichletForm_eq Ω hlam u vΩ hdiff0
  have hu_le_v : W1p.value (u : W1p volume Ω 2) ≤ W1p.value vΩ := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_posPart (W1p.value ((u : W1p volume Ω 2) - vΩ)),
      W1p.value_sub_ae (u : W1p volume Ω 2) vΩ,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))] with x hvp hsv hz
    rw [← W1p.value_posPart ENNReal.ofNat_ne_top (p := 2), hw0, hz, Pi.zero_apply] at hvp
    have := le_max_left (W1p.value ((u : W1p volume Ω 2) - vΩ) x) 0
    rw [← hvp] at this
    rw [hsv, Pi.sub_apply] at this; linarith
  have hres_eq : (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).resolvent
      lam hlam ef = c (dirichletResolventL2 ⊤ hlam F_top) := by
    rw [dirichletResolventL2_top_eq_heatSemigroup_resolvent hlam F_top]
    exact congrArg _ (LinearIsometryEquiv.apply_symm_apply c _).symm
  have hv_eq : W1p.value vΩ =
      LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) 2 (Ω : Set E)
        (c (dirichletResolventL2 ⊤ hlam F_top)) :=
    Lp.ext <| by
      filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (V : W1p volume ⊤ 2),
        LpToLpRestrictCLM_coeFn ℝ (Ω : Set E) (c (dirichletResolventL2 ⊤ hlam F_top))]
        with x hvres hrest
      rw [hvres, hrest, coeFn_castLpₗᵢ, dirichletResolventL2_apply]
  rw [hres_eq, dirichletResolventL2_apply, ← hv_eq]
  exact hu_le_v

private theorem clm_pow_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] {T : X →L[ℝ] X} (hT : ∀ x, 0 ≤ x → 0 ≤ T x) (k : ℕ) {x : X} (hx : 0 ≤ x) :
    0 ≤ (T ^ k) x :=
  Nat.rec (by simpa [ContinuousLinearMap.one_def] using hx)
    (fun _ ih ↦ by rw [pow_succ', mul_apply_eq_comp]; exact hT _ ih) k

/-- **Semigroup domination by the Euclidean heat semigroup.** For `0 ≤ f` in `L²(Ω)` and `t ≥ 0`,
`dirichletSemigroupL2 Ω t f` is bounded above by the restriction to `Ω` of
`heatSemigroup ENNReal.ofNat_ne_top t` applied to the zero-extension of `f`. -/
theorem dirichletSemigroupL2_le_heatSemigroup (Ω : Opens E) (t : ℝ≥0)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} (hf : 0 ≤ f) :
    dirichletSemigroupL2 Ω t f ≤
      LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) 2 (Ω : Set E)
        (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top t
          (extendByZeroRestrict ℝ (volume : Measure E) Ω.isOpen.nullMeasurableSet f)) := by
  set H : ContractionSemigroup (Lp ℝ 2 (volume : Measure E)) :=
    TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top
  let μ := volume.restrict (Ω : Set E)
  let c := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (Measure.restrict_univ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)
  let ext : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure E) :=
    extendByZeroRestrict ℝ (volume : Measure E) Ω.isOpen.nullMeasurableSet
  let rest : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 μ :=
    LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) 2 (Ω : Set E)
  have hlim1 := tendsto_exp_yosidaApproximation_dirichletSemigroupL2 Ω t f
  have hlim2 : Tendsto (fun lam : ℝ ↦
      rest (exp ((t : ℝ) •
        LinearPMap.yosidaApproximation H.toStronglyContinuousSemigroup.generator lam)
        (ext f)))
      atTop (𝓝 (rest (H t (ext f)))) := by
    have h := (H.toStronglyContinuousSemigroup.tendstoUniformlyOn_exp_yosidaApproximation_generator
      (ext f) (t : ℝ)).tendsto_at (right_mem_Icc.mpr t.coe_nonneg)
    rw [H.toStronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply, Real.toNNReal_coe] at h
    exact (rest.continuous.tendsto _).comp h
  rw [← sub_nonneg]
  refine (isClosed_nonneg_Lp (p := 2) (μ := μ)).mem_of_tendsto (hlim2.sub hlim1) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  set S_D := lam • LinearPMap.resolvent (dirichletLaplacianL2 Ω) lam
  set S_H := lam • LinearPMap.resolvent H.toStronglyContinuousSemigroup.generator lam
  have hSD_eq : S_D = lam • dirichletResolventL2 Ω hlam := by
    simp [S_D, resolvent_eq_dirichletResolventL2 Ω hlam]
  have hSH_res : LinearPMap.resolvent H.toStronglyContinuousSemigroup.generator lam =
      H.resolvent lam hlam := H.generator_resolvent_eq hlam
  have hSH_nonneg : ∀ g : Lp ℝ 2 (volume : Measure E), 0 ≤ g → 0 ≤ S_H g := fun g hg ↦ by
    have hg_top : 0 ≤ c.symm g := (castLpₗᵢ_nonneg_iff Measure.restrict_univ 2 _).mp (by
      rwa [LinearIsometryEquiv.apply_symm_apply])
    have hres_nn := dirichletResolventL2_nonneg ⊤ hlam hg_top
    rw [show S_H g = lam • H.resolvent lam hlam g by rw [← hSH_res]; rfl,
      show H.resolvent lam hlam g = c (dirichletResolventL2 ⊤ hlam (c.symm g))
        by rw [dirichletResolventL2_top_eq_heatSemigroup_resolvent hlam,
          LinearIsometryEquiv.apply_symm_apply]]
    exact smul_nonneg hlam.le ((castLpₗᵢ_nonneg_iff Measure.restrict_univ 2 _).mpr hres_nn)
  have hSH_mono : ∀ a b : Lp ℝ 2 (volume : Measure E), a ≤ b → S_H a ≤ S_H b := fun a b hab ↦ by
    have := hSH_nonneg (b - a) (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at this
  have hstep : ∀ g : Lp ℝ 2 μ, 0 ≤ g → S_D g ≤ rest (S_H (ext g)) := by
    intro g hg; have h1 := dirichletResolventL2_le_heatSemigroup_resolvent Ω hlam hg
    rw [← hSH_res] at h1; rw [hSD_eq]
    change lam • dirichletResolventL2 Ω hlam g ≤ rest (lam • _)
    rw [map_smul]; exact smul_le_smul_of_nonneg_left h1 hlam.le
  have hpow : ∀ k : ℕ, 0 ≤ (S_D ^ k) f ∧ (S_D ^ k) f ≤ rest ((S_H ^ k) (ext f)) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨by simpa [ContinuousLinearMap.one_def] using hf, ?_⟩
      simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      exact (show rest (ext f) = f by
        dsimp only [rest, ext]
        rw [extendByZeroRestrict_apply, LpToLpRestrictCLM_castLpₗᵢ_extendByZeroLpₗᵢ]).symm.le
    | succ k ih =>
      have hnn : 0 ≤ (S_D ^ (k + 1)) f := by
        rw [pow_succ', mul_apply_eq_comp, show S_D ((S_D ^ k) f) =
          lam • dirichletResolventL2 Ω hlam ((S_D ^ k) f) by rw [hSD_eq]; rfl]
        exact smul_nonneg hlam.le (dirichletResolventL2_nonneg Ω hlam ih.1)
      refine ⟨hnn, ?_⟩
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      have h2 : ext ((S_D ^ k) f) ≤ (S_H ^ k) (ext f) := by
        have hpos_H : 0 ≤ (S_H ^ k) (ext f) := clm_pow_nonneg hSH_nonneg k (by
          simpa only [map_zero] using extendByZeroRestrict_mono Ω.isOpen.nullMeasurableSet 2 hf)
        rw [← Lp.coeFn_le]
        have hle_Ω : ∀ᵐ x ∂volume, x ∈ (Ω : Set E) →
            ((S_D ^ k) f : E → ℝ) x ≤ ((S_H ^ k) (ext f) : E → ℝ) x := by
          rw [← ae_restrict_iff' Ω.isOpen.measurableSet]
          filter_upwards [(Lp.coeFn_le _ _).2 ih.2,
            LpToLpRestrictCLM_coeFn ℝ (Ω : Set E) ((S_H ^ k) (ext f))] with x h1x h2x
          rwa [← h2x]
        filter_upwards [coeFn_extendByZeroRestrict ℝ Ω.isOpen.nullMeasurableSet ((S_D ^ k) f),
          hle_Ω, (Lp.coeFn_nonneg _).2 hpos_H] with x hext hΩ hnnx
        rw [hext]; by_cases hx : x ∈ (Ω : Set E)
        · rw [Set.indicator_of_mem hx]; exact hΩ hx
        · rw [Set.indicator_of_notMem hx]; exact hnnx
      exact (hstep ((S_D ^ k) f) ih.1).trans
        (LpToLpRestrictCLM_mono (Ω : Set E) 2 (hSH_mono _ _ h2))
  have hsum_D := hasSum_exp_yosida (dirichletLaplacianL2 Ω) lam t f
  have hsum_H : HasSum (fun k : ℕ ↦ (Real.exp (-((t : ℝ) * lam)) * ((t : ℝ) * lam) ^ k /
      (k.factorial : ℝ)) • rest ((S_H ^ k) (ext f)))
      (rest (exp ((t : ℝ) •
        LinearPMap.yosidaApproximation H.toStronglyContinuousSemigroup.generator lam)
        (ext f))) := by
    simpa only [map_smul] using
      rest.hasSum (hasSum_exp_yosida H.toStronglyContinuousSemigroup.generator lam t _)
  refine (isClosed_nonneg_Lp (p := 2) (μ := μ)).mem_of_tendsto
    (hsum_H.tendsto_sum_nat.sub hsum_D.tendsto_sum_nat) (Eventually.of_forall fun N ↦ ?_)
  exact sub_nonneg.mpr (Finset.sum_le_sum fun k _ ↦
    smul_le_smul_of_nonneg_left (hpow k).2 (by positivity))

/-- **Pointwise Euclidean heat-kernel domination on `L²(Ω)`.** For `0 < t` and any `f ∈ L²(Ω)`,
`|(T₂(t) f)(x)| ≤ ∫_{y ∈ Ω} K_t(x - y) |f(y)| dy` a.e. on `Ω`. -/
theorem abs_dirichletSemigroupL2_le_heatKernel_integral (Ω : Opens E) {t : ℝ≥0} (ht : 0 < (t : ℝ))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      |dirichletSemigroupL2 Ω t f x| ≤
        ∫ y in (Ω : Set E), TauCeti.heatKernel (t : ℝ) (x - y) * |f y| := by
  let μ := volume.restrict (Ω : Set E)
  have habs_m : MemLp (fun x ↦ |f x|) 2 μ := (Lp.memLp f).abs
  set absf : Lp ℝ 2 μ := habs_m.toLp _
  let ext_absf : Lp ℝ 2 (volume : Measure E) :=
    extendByZeroRestrict ℝ (volume : Measure E) Ω.isOpen.nullMeasurableSet absf
  have habsf_nn : 0 ≤ absf := (Lp.coeFn_nonneg absf).1
    (habs_m.coeFn_toLp.mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact abs_nonneg _)
  have hf_le : f ≤ absf :=
    (Lp.coeFn_le _ _).1 (habs_m.coeFn_toLp.mono fun _ hx ↦ hx ▸ le_abs_self _)
  have hnf_le : -f ≤ absf := (Lp.coeFn_le _ _).1 <| by
    filter_upwards [Lp.coeFn_neg f, habs_m.coeFn_toLp] with x hn hx
    rw [hn, Pi.neg_apply, hx]; exact neg_le_abs _
  have h1 := (Lp.coeFn_le _ _).2 (dirichletSemigroupL2_mono Ω t hf_le)
  have h2 := (Lp.coeFn_le _ _).2 (dirichletSemigroupL2_mono Ω t hnf_le)
  have hdom := (Lp.coeFn_le _ _).2 (dirichletSemigroupL2_le_heatSemigroup Ω t habsf_nn)
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht
  have hconv : ((TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top t
      ext_absf : Lp ℝ 2 volume) : E → ℝ) =ᵐ[μ]
      TauCeti.heatKernel (t : ℝ) ⋆ (ext_absf : E → ℝ) :=
    (TauCeti.heatSemigroup_ae_eq_convolution_coeFn (E := E) (F := ℝ) (p := 2)
      ENNReal.ofNat_ne_top ht0 ext_absf).filter_mono
        (ae_mono (Measure.restrict_le_self : μ ≤ volume))
  have hconv_eq : ∀ x : E,
      (TauCeti.heatKernel (t : ℝ) ⋆ (ext_absf : E → ℝ)) x =
        ∫ y in (Ω : Set E), TauCeti.heatKernel (t : ℝ) (x - y) * |f y| := fun x ↦ by
    rw [convolution_lsmul_swap]
    have hae : (fun y ↦ TauCeti.heatKernel (t : ℝ) (x - y) • (ext_absf : E → ℝ) y)
        =ᵐ[volume] (Ω : Set E).indicator (fun y ↦ TauCeti.heatKernel (t : ℝ) (x - y) * |f y|) := by
      have h1 : (ext_absf : E → ℝ) =ᵐ[volume] (Ω : Set E).indicator (fun y ↦ |f y|) :=
        (coeFn_extendByZeroRestrict ℝ Ω.isOpen.nullMeasurableSet absf).trans <| by
          have habs_ae : ∀ᵐ y ∂volume, y ∈ (Ω : Set E) → (absf : E → ℝ) y = |f y| :=
            (ae_restrict_iff' Ω.isOpen.measurableSet).mp habs_m.coeFn_toLp
          filter_upwards [habs_ae] with y hy
          by_cases hmem : y ∈ (Ω : Set E)
          · simp [Set.indicator_of_mem hmem, hy hmem]
          · simp [Set.indicator_of_notMem hmem]
      filter_upwards [h1] with y hy
      rw [hy, smul_eq_mul]; by_cases hmem : y ∈ (Ω : Set E)
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    rw [integral_congr_ae hae, integral_indicator Ω.isOpen.measurableSet]
  filter_upwards [h1, h2, Lp.coeFn_neg (dirichletSemigroupL2 Ω t f), hdom,
    LpToLpRestrictCLM_coeFn ℝ (Ω : Set E)
      (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top t ext_absf),
    hconv] with x h1x h2x hnx hdx hrx hcx
  rw [map_neg, hnx, Pi.neg_apply] at h2x
  exact (abs_le.mpr ⟨by linarith, h1x⟩).trans (hdx.trans_eq (hrx.trans (hcx.trans (hconv_eq x))))

/-! ### Section 2: The $L^1$-semigroup on bounded domains and ultracontractivity -/

/-- Strong-type $L^1$-contraction bound for `dirichletSemigroupL2 Ω t` on any bounded open `Ω`. -/
theorem eLpNorm_one_dirichletSemigroupL2_le {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (t : ℝ≥0) (f : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (hf : MemLp f 1 (volume.restrict (Ω : Set E))) :
    eLpNorm (dirichletSemigroupL2 Ω t f) 1 (volume.restrict (Ω : Set E)) ≤
      1 * eLpNorm f 1 (volume.restrict (Ω : Set E)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  rw [one_mul]
  exact eLpNorm_apply_le_of_pos_symm_subMarkov (dirichletSemigroupL2 Ω t)
    (fun _ hg ↦ dirichletSemigroupL2_nonneg Ω t hg) (dirichletSemigroupL2_symm Ω t)
    (fun c hc _ hg ↦ dirichletSemigroupL2_le_const Ω t hc hg) le_rfl ENNReal.one_ne_top f hf

private def dirichletSemigroupL1Op {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (t : ℝ≥0) :
    Lp ℝ 1 (volume.restrict (Ω : Set E)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ω : Set E)) :=
  LinearMap.strongTypeExtension (dirichletSemigroupL2 Ω t).toLinearMap 1
    (eLpNorm_one_dirichletSemigroupL2_le hΩ t)

private theorem dirichletSemigroupL1Op_zero {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) :
    dirichletSemigroupL1Op hΩ 0 = ContinuousLinearMap.id ℝ _ := by
  symm
  refine LinearMap.strongTypeExtension_unique_of_ae _ _ _ ENNReal.one_ne_top _ fun f hf ↦ ?_
  rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_coe,
    ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.map_zero, ContinuousLinearMap.id_apply]
  exact hf.coeFn_toLp

/-- **The Dirichlet Laplacian contraction semigroup on `L¹(Ω)`** for any bounded open set `Ω`. -/
def dirichletSemigroupL1 {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) :
    ContractionSemigroup (Lp ℝ 1 (volume.restrict (Ω : Set E))) where
  toFun := dirichletSemigroupL1Op hΩ
  map_zero' := dirichletSemigroupL1Op_zero hΩ
  map_add' s t := by
    symm
    refine LinearMap.strongTypeExtension_unique_of_ae _ _ _ ENNReal.one_ne_top _ fun f hf ↦ ?_
    have hTf : MemLp (dirichletSemigroupL2 Ω t f) 1 (volume.restrict (Ω : Set E)) :=
      (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr <|
        (eLpNorm_one_dirichletSemigroupL2_le hΩ t f hf).trans_lt
          (ENNReal.mul_lt_top ENNReal.one_ne_top.lt_top hf.eLpNorm_lt_top)
    have h1 := LinearMap.strongTypeExtension_apply_of_memLp
      (dirichletSemigroupL2 Ω t).toLinearMap 1
      (eLpNorm_one_dirichletSemigroupL2_le hΩ t) ENNReal.one_ne_top f hf
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      show dirichletSemigroupL1Op hΩ t (hf.toLp f) = hTf.toLp (dirichletSemigroupL2 Ω t f) from
        Lp.ext (h1.trans hTf.coeFn_toLp.symm),
      show dirichletSemigroupL2 Ω (s + t) f =
          dirichletSemigroupL2 Ω s (dirichletSemigroupL2 Ω t f) from by
        rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
          (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.map_add,
          ContinuousLinearMap.comp_apply]; rfl]
    exact LinearMap.strongTypeExtension_apply_of_memLp
      (dirichletSemigroupL2 Ω s).toLinearMap 1 (eLpNorm_one_dirichletSemigroupL2_le hΩ s)
      ENNReal.one_ne_top _ hTf
  continuousAt_zero' x := by
    let μ := volume.restrict (Ω : Set E)
    have hfin : volume (Ω : Set E) ≠ ∞ := hΩ.measure_lt_top.ne
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
    rw [ContinuousAt, dirichletSemigroupL1Op_zero, ContinuousLinearMap.id_apply,
      Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g, hg2, hgx⟩ := Metric.mem_closure_iff.mp
      (Lp.dense_setOf_memLp (E := ℝ) (p := 1) (μ := μ) ENNReal.one_ne_top 2 x)
      (ε / 3) (by positivity)
    have hg2' : MemLp (g : E → ℝ) 2 μ := hg2
    set g2 : Lp ℝ 2 μ := hg2'.toLp g
    have hg21 : MemLp g2 1 μ := (Lp.memLp g).ae_eq hg2'.coeFn_toLp.symm
    have hg_eq : hg21.toLp g2 = g := Lp.ext (hg21.coeFn_toLp.trans hg2'.coeFn_toLp)
    have ht2 : Tendsto (fun t : ℝ≥0 ↦ ‖dirichletSemigroupL2 Ω t g2 - g2‖) (𝓝 0) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        ((dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.continuousAt_zero_tendsto g2)
    have ht1 : Tendsto (fun t : ℝ≥0 ↦ dirichletSemigroupL1Op hΩ t g) (𝓝 0) (𝓝 g) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (by
        simpa only [mul_zero] using ht2.const_mul ((volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2)))
      have hdiff_ae : ((dirichletSemigroupL1Op hΩ t g - g : Lp ℝ 1 μ) : E → ℝ) =ᵐ[μ]
          (dirichletSemigroupL2 Ω t g2 - g2 : Lp ℝ 2 μ) := by
        have hst : (dirichletSemigroupL1Op hΩ t g : E → ℝ) =ᵐ[μ] dirichletSemigroupL2 Ω t g2 := by
          have h := LinearMap.strongTypeExtension_apply_of_memLp
            (dirichletSemigroupL2 Ω t).toLinearMap 1 (eLpNorm_one_dirichletSemigroupL2_le hΩ t)
            ENNReal.one_ne_top g2 hg21
          rwa [hg_eq] at h
        filter_upwards [Lp.coeFn_sub (dirichletSemigroupL1Op hΩ t g) g, hst, hg2'.coeFn_toLp,
          Lp.coeFn_sub (dirichletSemigroupL2 Ω t g2) g2] with y h1 h2 h3 h4
        rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
        (Lp.aestronglyMeasurable (dirichletSemigroupL2 Ω t g2 - g2))
      rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae, Lp.norm_def]
      have hfin' : eLpNorm (dirichletSemigroupL2 Ω t g2 - g2) 2 μ *
          μ univ ^ ((1 : ℝ) - (2 : ℝ)⁻¹) ≠ ∞ := ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) (by
        rw [Measure.restrict_apply_univ]
        exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
      have hto := ENNReal.toReal_mono hfin'
        (by simpa only [one_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, inv_one] using h1)
      rw [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, mul_comm] at hto
      simpa only [show (1 : ℝ) - (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num] using hto
    filter_upwards [Metric.tendsto_nhds.mp ht1 (ε / 3) (by positivity)] with t ht
    rw [dist_eq_norm] at hgx ht ⊢
    have hnorm : ‖dirichletSemigroupL1Op hΩ t‖ ≤ 1 := by
      simpa [dirichletSemigroupL1Op] using LinearMap.norm_strongTypeExtension_le
        (dirichletSemigroupL2 Ω t).toLinearMap 1 (eLpNorm_one_dirichletSemigroupL2_le hΩ t)
    have hT_le : ‖dirichletSemigroupL1Op hΩ t (x - g)‖ ≤ ‖x - g‖ := by
      simpa only [one_mul] using ((dirichletSemigroupL1Op hΩ t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    have htri := (norm_add_le (dirichletSemigroupL1Op hΩ t (x - g) +
      (dirichletSemigroupL1Op hΩ t g - g)) (g - x)).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [show dirichletSemigroupL1Op hΩ t x - x = dirichletSemigroupL1Op hΩ t (x - g) +
      (dirichletSemigroupL1Op hΩ t g - g) + (g - x) by rw [map_sub]; abel_nf]
    rw [norm_sub_rev g x] at htri; linarith
  contracting t := by
    simpa [dirichletSemigroupL1Op] using LinearMap.norm_strongTypeExtension_le
      (dirichletSemigroupL2 Ω t).toLinearMap 1 (eLpNorm_one_dirichletSemigroupL2_le hΩ t)

/-- Definitional expansion of `dirichletSemigroupL1 hΩ t` as the strong-type `L¹` extension of
`dirichletSemigroupL2 Ω t`. -/
theorem dirichletSemigroupL1_def {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (t : ℝ≥0) :
    dirichletSemigroupL1 hΩ t =
      LinearMap.strongTypeExtension (dirichletSemigroupL2 Ω t).toLinearMap 1
        (eLpNorm_one_dirichletSemigroupL2_le hΩ t) := by
  rfl

/-- Consistency of `dirichletSemigroupL1` with `dirichletSemigroupL2` on `L²(Ω)`. -/
theorem dirichletSemigroupL1_apply_of_memLp_two {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (t : ℝ≥0)
    (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) (hf2 : MemLp f 2 (volume.restrict (Ω : Set E))) :
    (dirichletSemigroupL1 hΩ t f : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      dirichletSemigroupL2 Ω t (hf2.toLp f) := by
  have hf21 : MemLp (hf2.toLp f) 1 (volume.restrict (Ω : Set E)) :=
    (Lp.memLp f).ae_eq hf2.coeFn_toLp.symm
  have hst := LinearMap.strongTypeExtension_apply_of_memLp
    (dirichletSemigroupL2 Ω t).toLinearMap 1 (eLpNorm_one_dirichletSemigroupL2_le hΩ t)
    ENNReal.one_ne_top (hf2.toLp f) hf21
  rwa [show hf21.toLp (hf2.toLp f) = f from Lp.ext (hf21.coeFn_toLp.trans hf2.coeFn_toLp)] at hst

/-- **Positivity of `dirichletSemigroupL1`.** -/
theorem dirichletSemigroupL1_nonneg {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (t : ℝ≥0) {f : Lp ℝ 1 (volume.restrict (Ω : Set E))} (hf : 0 ≤ f) :
    0 ≤ dirichletSemigroupL1 hΩ t f := by
  let μ := volume.restrict (Ω : Set E)
  rw [← sup_eq_left.mpr hf]
  refine ((isClosed_nonneg_Lp (p := 1) (μ := μ)).preimage
    ((dirichletSemigroupL1 hΩ t).continuous.comp
      (continuous_id.sup continuous_const))).closure_subset_iff.mpr (fun g hg2 ↦ ?_)
    (Lp.dense_setOf_memLp (E := ℝ) (p := 1) (μ := μ) ENNReal.one_ne_top 2 f)
  change 0 ≤ dirichletSemigroupL1 hΩ t (g ⊔ 0)
  have hsup2 : MemLp ((g ⊔ 0 : Lp ℝ 1 μ) : E → ℝ) 2 μ :=
    (hg2.sup MemLp.zero).ae_eq (by
      filter_upwards [Lp.coeFn_sup g 0, Lp.coeFn_zero ℝ 1 μ] with x h1 h2
      simp only [h1, h2, Pi.sup_apply, Pi.zero_apply])
  have hg2_nn : 0 ≤ hsup2.toLp (g ⊔ 0 : Lp ℝ 1 μ) := (Lp.coeFn_nonneg _).1 (by
    filter_upwards [hsup2.coeFn_toLp, Lp.coeFn_sup g 0, Lp.coeFn_zero ℝ 1 μ] with x h1 h2 h3
    rw [Pi.zero_apply, h1, h2, Pi.sup_apply, h3, Pi.zero_apply]; exact le_sup_right)
  rw [← Lp.coeFn_nonneg]
  filter_upwards [dirichletSemigroupL1_apply_of_memLp_two hΩ t (g ⊔ 0) hsup2,
    (Lp.coeFn_nonneg _).2 (dirichletSemigroupL2_nonneg Ω t hg2_nn)] with x h1 h2
  rwa [Pi.zero_apply, h1]

/-- **Monotonicity of `dirichletSemigroupL1`.** -/
theorem dirichletSemigroupL1_mono {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (t : ℝ≥0) {f g : Lp ℝ 1 (volume.restrict (Ω : Set E))} (hfg : f ≤ g) :
    dirichletSemigroupL1 hΩ t f ≤ dirichletSemigroupL1 hΩ t g := by
  have := dirichletSemigroupL1_nonneg hΩ t (sub_nonneg.mpr hfg)
  rwa [map_sub, sub_nonneg] at this

private theorem integrable_heatKernel_mul_abs_domination {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {t : ℝ≥0} (ht : 0 < (t : ℝ))
    (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) (x : E) :
    Integrable (fun y ↦ TauCeti.heatKernel (t : ℝ) (x - y) * |f y|)
      (volume.restrict (Ω : Set E)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  exact ((Lp.memLp f).abs.integrable le_rfl).const_mul
    ((4 * π * (t : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2)) |>.mono'
    (((TauCeti.contDiff_heatKernel (E := E) (t : ℝ) (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)))
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht _), abs_abs]
      exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le ht _) (abs_nonneg _))

/-- **Pointwise Euclidean heat-kernel domination on `L¹(Ω)`.** For bounded `Ω`, `0 < t`, and any
`f ∈ L¹(Ω)`, `|(T₁(t) f)(x)| ≤ ∫_{y ∈ Ω} K_t(x - y) |f(y)| dy` a.e. on `Ω`. -/
theorem abs_dirichletSemigroupL1_le_heatKernel_integral {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {t : ℝ≥0} (ht : 0 < (t : ℝ))
    (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      |dirichletSemigroupL1 hΩ t f x| ≤
        ∫ y in (Ω : Set E), TauCeti.heatKernel (t : ℝ) (x - y) * |f y| := by
  let μ := volume.restrict (Ω : Set E)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨g, hg_mem, hg_lim⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_setOf_memLp (E := ℝ) (p := 1) (μ := μ) ENNReal.one_ne_top 2 f)
  have hTg_lim : Tendsto (fun n ↦ dirichletSemigroupL1 hΩ t (g n)) atTop
      (𝓝 (dirichletSemigroupL1 hΩ t f)) :=
    ((dirichletSemigroupL1 hΩ t).continuous.tendsto f).comp hg_lim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hTg_lim).exists_seq_tendsto_ae
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂μ,
      |dirichletSemigroupL1 hΩ t (g n) x| ≤
        ∫ y in (Ω : Set E), TauCeti.heatKernel (t : ℝ) (x - y) * |g n y| := fun n ↦ by
    have hg2 : MemLp (g n : E → ℝ) 2 μ := hg_mem n
    filter_upwards [dirichletSemigroupL1_apply_of_memLp_two hΩ t (g n) hg2,
      abs_dirichletSemigroupL2_le_heatKernel_integral Ω ht (hg2.toLp (g n))] with x h1 h2
    rw [h1]
    refine h2.trans_eq (integral_congr_ae (hg2.coeFn_toLp.mono fun y hy ↦ ?_))
    dsimp only; rw [hy]
  have hrhs_lim : ∀ x : E, Tendsto
      (fun k : ℕ ↦ ∫ y in (Ω : Set E), TauCeti.heatKernel (t : ℝ) (x - y) * |g (ns k) y|)
      atTop (𝓝 (∫ y in (Ω : Set E), TauCeti.heatKernel (t : ℝ) (x - y) * |f y|)) := fun x ↦ by
    set C_t : ℝ := (4 * π * (t : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hCt : 0 ≤ C_t := by positivity
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp (hg_lim.comp hns.tendsto_atTop)).const_mul C_t))
    rw [← integral_sub (integrable_heatKernel_mul_abs_domination hΩ ht (g (ns k)) x)
      (integrable_heatKernel_mul_abs_domination hΩ ht f x)]
    calc ‖∫ y in (Ω : Set E), (TauCeti.heatKernel (t : ℝ) (x - y) * |g (ns k) y| -
            TauCeti.heatKernel (t : ℝ) (x - y) * |f y|)‖
        ≤ ∫ y in (Ω : Set E), C_t * |(g (ns k) - f : Lp ℝ 1 μ) y| := by
          refine norm_integral_le_of_norm_le (((Lp.memLp _).abs.integrable le_rfl).const_mul C_t) ?_
          filter_upwards [Lp.coeFn_sub (g (ns k)) f] with y hsub
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht _),
            hsub, Pi.sub_apply]
          exact mul_le_mul (TauCeti.heatKernel_le ht _) (abs_abs_sub_abs_le _ _) (abs_nonneg _) hCt
      _ = C_t * ‖g (ns k) - f‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]; rfl
  filter_upwards [hae, ae_all_iff.mpr fun k ↦ hbound (ns k)] with x hx hle
  exact le_of_tendsto_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hx) (hrhs_lim x) hle

/-- **$L^\infty$-contraction of `dirichletSemigroupL1`.** For bounded `Ω`, `t ≥ 0`, and
`f ∈ L¹(Ω)`, `eLpNorm (T₁(t) f) ∞ ≤ eLpNorm f ∞`. -/
theorem eLpNorm_top_dirichletSemigroupL1_le_top {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (t : ℝ≥0)
    (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) :
    eLpNorm (dirichletSemigroupL1 hΩ t f) ∞ (volume.restrict (Ω : Set E)) ≤
      eLpNorm f ∞ (volume.restrict (Ω : Set E)) := by
  let μ := volume.restrict (Ω : Set E)
  rcases eq_or_ne (eLpNorm (f : E → ℝ) ∞ μ) ∞ with htop | hfin
  · rw [htop]; exact le_top
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      (dirichletSemigroupL1 hΩ).toStronglyContinuousSemigroup.map_zero,
      ContinuousLinearMap.id_apply]
  have ht : 0 < (t : ℝ) := by positivity
  set M : ℝ := (eLpNorm (f : E → ℝ) ∞ μ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_ae : ∀ᵐ y ∂μ, |f y| ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := (f : E → ℝ)) (μ := μ)
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at h1
    exact h1.mono fun y hy ↦ by simpa [M, Real.norm_eq_abs] using ENNReal.toReal_mono hfin hy
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine (eLpNormEssSup_le_of_ae_bound (C := M) ?_).trans_eq (ENNReal.ofReal_toReal hfin)
  filter_upwards [abs_dirichletSemigroupL1_le_heatKernel_integral hΩ ht f] with x hx
  rw [Real.norm_eq_abs]; refine hx.trans ?_
  calc ∫ y in (Ω : Set E), TauCeti.heatKernel (t : ℝ) (x - y) * |f y|
      ≤ ∫ y in (Ω : Set E), TauCeti.heatKernel (t : ℝ) (x - y) * M :=
        integral_mono_ae (integrable_heatKernel_mul_abs_domination hΩ ht f x)
          (((TauCeti.integrable_heatKernel ht).comp_sub_left x).integrableOn.mul_const M)
          (hM_ae.mono fun y hy ↦ mul_le_mul_of_nonneg_left hy (TauCeti.heatKernel_pos ht _).le)
    _ ≤ ∫ y : E, TauCeti.heatKernel (t : ℝ) (x - y) * M :=
        setIntegral_le_integral (((TauCeti.integrable_heatKernel ht).comp_sub_left x).mul_const M)
          (ae_of_all _ fun y ↦ mul_nonneg (TauCeti.heatKernel_pos ht _).le hM_nn)
    _ = M := by
        rw [integral_mul_const, integral_sub_left_eq_self (TauCeti.heatKernel (t : ℝ)) volume x,
          TauCeti.integral_heatKernel ht, one_mul]

/-- **Ultracontractivity of `dirichletSemigroupL1`.** For bounded `Ω`, `0 < t`, and `f ∈ L¹(Ω)`,
`‖T₁(t) f‖_∞ ≤ (4 π t)^{-N/2} ‖f‖₁`. -/
theorem eLpNorm_top_dirichletSemigroupL1_le_one {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {t : ℝ≥0} (ht : 0 < (t : ℝ))
    (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) :
    eLpNorm (dirichletSemigroupL1 hΩ t f) ∞ (volume.restrict (Ω : Set E)) ≤
      ENNReal.ofReal ((4 * π * (t : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖f‖) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  set C_t : ℝ := (4 * π * (t : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [abs_dirichletSemigroupL1_le_heatKernel_integral hΩ ht f] with x hx
  rw [Real.norm_eq_abs]; refine hx.trans ?_
  calc ∫ y in (Ω : Set E), TauCeti.heatKernel (t : ℝ) (x - y) * |f y|
      ≤ ∫ y in (Ω : Set E), C_t * |f y| :=
        integral_mono_ae (integrable_heatKernel_mul_abs_domination hΩ ht f x)
          (((Lp.memLp f).abs.integrable le_rfl).const_mul C_t)
          (ae_of_all _ fun y ↦ mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le ht _)
            (abs_nonneg _))
    _ = C_t * ‖f‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]; rfl

end TauCeti.PDE
end
