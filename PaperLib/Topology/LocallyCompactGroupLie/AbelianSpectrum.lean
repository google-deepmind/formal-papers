module

public import PaperLib.Topology.LocallyCompactGroupLie.CoordinateBundle
public import PaperLib.Topology.LocallyCompactGroupLie.MaximalAbelian
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Closed

/-!
# Spectral Direct-Integral Diagonalization of Abelian von Neumann Algebras

This module proves that every commutative von Neumann algebra $A \subseteq \mathcal{B}(V)$ on a
separable nontrivial complete complex Hilbert space $V$ is unitarily equivalent to an algebra of
diagonal multiplication operators on a coordinate Hilbert bundle `FiberSpace E` over a standard
Borel finite measure space $(X, \nu)$ with $\nu$-almost everywhere nontrivial fibers.

## Main declarations

- `VonNeumannAlgebra.exists_spectral_directIntegral`: spectral direct-integral diagonalization of a
  commutative von Neumann algebra on a separable Hilbert space.
-/

public section

open Filter Set TopologicalSpace MeasureTheory WeakDual
open scoped Topology InnerProductSpace ComplexConjugate ENNReal IsMulCommutative

universe u v

namespace VonNeumannAlgebra

section SpectralDiagonalization

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private lemma starProjection_eq_zero_of_mem_orthogonal {K : Submodule ℂ V}
    [K.HasOrthogonalProjection] {w : V} (hw : w ∈ Kᗮ) :
    K.starProjection w = 0 := by
  have hsub : (K.starProjection w : V) = w - (w - K.starProjection w) :=
    (sub_sub_cancel _ _).symm
  have hmem : K.starProjection w ∈ Kᗮ :=
    hsub ▸ Kᗮ.sub_mem hw (Submodule.sub_starProjection_mem_orthogonal w)
  exact inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal' K _).mp hmem _ (Submodule.starProjection_apply_mem K w))

omit [CompleteSpace V] in
private lemma norm_sum_sq_eq_sum_norm_sq {ι : Type*} (s : Finset ι) (u : ι → V)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i, u j⟫_ℂ = 0) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hinner : ⟪u a, ∑ i ∈ t, u i⟫_ℂ = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a t) i
          (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
      rw [sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner, ← sq, ← sq,
        ih fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij]

private lemma exists_characterMeasure_pushforward {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (C : StarSubalgebra ℂ (V →L[ℂ] V)) [IsClosed (C : Set (V →L[ℂ] V))] [IsMulCommutative C]
    [mC : MeasurableSpace (characterSpace ℂ C)] [hBC : BorelSpace (characterSpace ℂ C)]
    (eX : characterSpace ℂ C ≃ₜ X) (Γ : C(X, ℂ) ≃⋆ₐ[ℂ] C)
    (hΓ : ∀ (f : C(X, ℂ)) (ω : characterSpace ℂ C), ω (Γ f) = f (eX ω)) (ξ : V) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧
      ∀ f : C(X, ℂ), ⟪ξ, ((Γ f : C) : V →L[ℂ] V) ξ⟫_ℂ = ∫ x, f x ∂μ := by
  obtain ⟨μ', hfin, _, hint⟩ :=
    StarSubalgebra.exists_isFiniteMeasure_integral_characterSpace_eq_inner C ξ
  refine ⟨μ'.map eX, Measure.isFiniteMeasure_map μ' eX, fun f ↦ ?_⟩
  rw [hint (Γ f),
    integral_map eX.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ hΓ f ω)

/-- Closed $L^2$ subspace supported on a measurable set $S \subseteq X$. -/
private def l2SupportSubmodule {X : Type u} [MeasurableSpace X] (ν : Measure X) (S : Set X) :
    Submodule ℂ (Lp ℂ 2 ν) where
  carrier := { ψ | ∀ᵐ x ∂ν, x ∉ S → ψ x = 0 }
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, Lp.coeFn_add a b] with x hax hbx hadd hx
    change ((a + b : Lp ℂ 2 ν) : X → ℂ) x = 0
    rw [hadd, Pi.add_apply, hax hx, hbx hx, add_zero]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x hx _; exact hx
  smul_mem' c a ha := by
    filter_upwards [ha, Lp.coeFn_smul c a] with x hax hsmul hx
    change ((c • a : Lp ℂ 2 ν) : X → ℂ) x = 0
    rw [hsmul, Pi.smul_apply, hax hx, smul_zero]

private lemma exists_cyclic_equiv_l2 {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    [ν.WeaklyRegular] {C : StarSubalgebra ℂ (V →L[ℂ] V)} (Γ : C(X, ℂ) ≃⋆ₐ[ℂ] C)
    (η : V) {g : X → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_le_one : ∀ᵐ x ∂ν, g x ≤ 1)
    (hnorm_sq : ∀ f : C(X, ℂ),
      ∫ x, g x * ‖f x‖ ^ 2 ∂ν = ‖((Γ f : C) : V →L[ℂ] V) η‖ ^ 2) :
    ∃ Φ : cyclicSubmodule C η ≃ₗᵢ[ℂ] l2SupportSubmodule ν { x | 0 < g x },
      ∀ f : C(X, ℂ),
        ((Φ ⟨((Γ f : C) : V →L[ℂ] V) η, mem_cyclicSubmodule_apply C η (Γ f)⟩).val : X → ℂ) =ᵐ[ν]
          fun x ↦ (Real.sqrt (g x) : ℂ) * f x := by
  let S : Set X := { x | 0 < g x }
  have : CompleteSpace (cyclicSubmodule C η) := (isClosed_cyclicSubmodule C η).completeSpace_coe
  have : CompleteSpace (l2SupportSubmodule ν S) :=
    (TauCeti.isClosed_setOf_ae_imp_eq_zero 2 (· ∉ S)).completeSpace_coe
  have hmem (f : C(X, ℂ)) : MemLp (fun x : X ↦ (Real.sqrt (g x) : ℂ) * f x) 2 ν := by
    have hm : Measurable fun x : X ↦ (Real.sqrt (g x) : ℂ) * f x :=
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp hg_meas)).mul f.continuous.measurable
    refine MemLp.of_bound hm.aestronglyMeasurable ‖f‖ ?_
    filter_upwards [hg_le_one] with x hxg
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (g x) * ‖f x‖ ≤ 1 * ‖f‖ :=
          mul_le_mul (Real.sqrt_le_one.mpr hxg) (ContinuousMap.norm_coe_le_norm f x)
            (norm_nonneg _) zero_le_one
      _ = ‖f‖ := one_mul _
  have hnorm (f : C(X, ℂ)) :
      ‖(hmem f).toLp (fun x ↦ (Real.sqrt (g x) : ℂ) * f x)‖ =
        ‖((Γ f : C) : V →L[ℂ] V) η‖ := by
    have hsq : ‖(hmem f).toLp (fun x ↦ (Real.sqrt (g x) : ℂ) * f x)‖ ^ 2 =
        ‖((Γ f : C) : V →L[ℂ] V) η‖ ^ 2 := by
      have hinner : ‖(hmem f).toLp (fun x ↦ (Real.sqrt (g x) : ℂ) * f x)‖ ^ 2 =
          ∫ x, ‖(Real.sqrt (g x) : ℂ) * f x‖ ^ 2 ∂ν := by
        let ψ := (hmem f).toLp (fun x ↦ (Real.sqrt (g x) : ℂ) * f x)
        have hc : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, ψ⟫_ℂ := by
          rw [Complex.ofReal_pow]
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm
        rw [L2.inner_def] at hc
        have hre := congrArg Complex.re hc
        rw [Complex.ofReal_re] at hre
        change ‖ψ‖ ^ 2 = _
        rw [hre]
        change Complex.reCLM (∫ x, ⟪(ψ : X → ℂ) x, (ψ : X → ℂ) x⟫_ℂ ∂ν) = _
        rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner ψ ψ)]
        refine integral_congr_ae ?_
        filter_upwards [(hmem f).coeFn_toLp] with x hx
        change (⟪(ψ : X → ℂ) x, (ψ : X → ℂ) x⟫_ℂ).re = _
        rw [hx, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hinner, ← hnorm_sq f]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hg_nonneg x)]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let F : C(X, ℂ) →ₗ[ℂ] cyclicSubmodule C η :=
    { toFun := fun f ↦
        ⟨((Γ f : C) : V →L[ℂ] V) η, mem_cyclicSubmodule_apply C η (Γ f)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  let D0 : Submodule ℂ (cyclicSubmodule C η) := LinearMap.range F
  have hD0_dense : Dense (D0 : Set (cyclicSubmodule C η)) := by
    have hEq : (D0 : Set (cyclicSubmodule C η)) = Set.range (fun a : C ↦
        (⟨(a : V →L[ℂ] V) η, mem_cyclicSubmodule_apply C η a⟩ : cyclicSubmodule C η)) := by
      ext z; constructor
      · rintro ⟨f, rfl⟩; exact ⟨Γ f, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨Γ.symm a, Subtype.ext (by simp [F])⟩
    rw [hEq]
    exact denseRange_apply_cyclicSubmodule C η
  let toVal (f : C(X, ℂ)) : l2SupportSubmodule ν S :=
    ⟨(hmem f).toLp (fun x ↦ (Real.sqrt (g x) : ℂ) * f x), by
      filter_upwards [(hmem f).coeFn_toLp] with x hx hxnot
      have hg0 : g x = 0 := le_antisymm (not_lt.mp hxnot) (hg_nonneg x)
      simp [hx, hg0]⟩
  have hwell : ∀ f₁ f₂ : C(X, ℂ),
      ((Γ f₁ : C) : V →L[ℂ] V) η = ((Γ f₂ : C) : V →L[ℂ] V) η → toVal f₁ = toVal f₂ := by
    intro f₁ f₂ heq
    have hdiff : ‖toVal (f₁ - f₂)‖ = 0 := by
      change ‖(hmem (f₁ - f₂)).toLp _‖ = 0
      rw [hnorm (f₁ - f₂), map_sub, Subalgebra.coe_sub, sub_apply, heq, sub_self, norm_zero]
    have hsub : toVal f₁ - toVal f₂ = toVal (f₁ - f₂) := by
      refine Subtype.ext ?_
      change (hmem f₁).toLp _ - (hmem f₂).toLp _ = (hmem (f₁ - f₂)).toLp _
      rw [← MemLp.toLp_sub]
      exact MemLp.toLp_congr ((hmem f₁).sub (hmem f₂)) (hmem (f₁ - f₂))
        (Eventually.of_forall fun x ↦ by
          change (Real.sqrt (g x) : ℂ) * f₁ x - (Real.sqrt (g x) : ℂ) * f₂ x =
            (Real.sqrt (g x) : ℂ) * (f₁ x - f₂ x)
          rw [mul_sub])
    exact sub_eq_zero.mp (hsub.trans (norm_eq_zero.mp hdiff))
  let Φ0 : D0 →ₗᵢ[ℂ] l2SupportSubmodule ν S :=
    { toFun := fun u ↦ toVal (Classical.choose u.property)
      map_add' := fun u₁ u₂ ↦ by
        let f₁ := Classical.choose u₁.property
        let f₂ := Classical.choose u₂.property
        let f₁₂ := Classical.choose (u₁ + u₂).property
        have h1 : ((Γ f₁ : C) : V →L[ℂ] V) η = (u₁.val : V) :=
          congrArg Subtype.val (Classical.choose_spec u₁.property)
        have h2 : ((Γ f₂ : C) : V →L[ℂ] V) η = (u₂.val : V) :=
          congrArg Subtype.val (Classical.choose_spec u₂.property)
        have h12 : ((Γ f₁₂ : C) : V →L[ℂ] V) η = ((u₁ + u₂).val : V) :=
          congrArg Subtype.val (Classical.choose_spec (u₁ + u₂).property)
        have heq : ((Γ f₁₂ : C) : V →L[ℂ] V) η = ((Γ (f₁ + f₂) : C) : V →L[ℂ] V) η := by
          simp only [map_add, AddMemClass.coe_add, add_apply]
          exact h12.trans (congrArg₂ (· + ·) h1.symm h2.symm)
        change toVal f₁₂ = toVal f₁ + toVal f₂
        rw [hwell f₁₂ (f₁ + f₂) heq]
        refine Subtype.ext ?_
        change (hmem (f₁ + f₂)).toLp _ = (hmem f₁).toLp _ + (hmem f₂).toLp _
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr (hmem (f₁ + f₂)) ((hmem f₁).add (hmem f₂))
          (Eventually.of_forall fun x ↦ by
            change (Real.sqrt (g x) : ℂ) * (f₁ x + f₂ x) =
              (Real.sqrt (g x) : ℂ) * f₁ x + (Real.sqrt (g x) : ℂ) * f₂ x
            rw [mul_add])
      map_smul' := fun c u ↦ by
        let f₁ := Classical.choose u.property
        let fc := Classical.choose (c • u).property
        have h1 : ((Γ f₁ : C) : V →L[ℂ] V) η = (u.val : V) :=
          congrArg Subtype.val (Classical.choose_spec u.property)
        have hc : ((Γ fc : C) : V →L[ℂ] V) η = ((c • u).val : V) :=
          congrArg Subtype.val (Classical.choose_spec (c • u).property)
        have heq : ((Γ fc : C) : V →L[ℂ] V) η = ((Γ (c • f₁) : C) : V →L[ℂ] V) η := by
          simp only [map_smul, SetLike.val_smul, _root_.smul_apply]
          exact hc.trans (congrArg (c • ·) h1.symm)
        change toVal fc = c • toVal f₁
        rw [hwell fc (c • f₁) heq]
        refine Subtype.ext ?_
        change (hmem (c • f₁)).toLp _ = c • (hmem f₁).toLp _
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr (hmem (c • f₁)) ((hmem f₁).const_smul c)
          (Eventually.of_forall fun x ↦ by
            change (Real.sqrt (g x) : ℂ) * (c * f₁ x) = c * ((Real.sqrt (g x) : ℂ) * f₁ x)
            rw [mul_left_comm])
      norm_map' := fun u ↦ by
        have hu : ((Γ (Classical.choose u.property) : C) : V →L[ℂ] V) η = (u.val : V) :=
          congrArg Subtype.val (Classical.choose_spec u.property)
        change ‖(hmem _).toLp _‖ = ‖(u.val : V)‖
        rw [hnorm, hu] }
  have hD0_dr : DenseRange (D0.subtypeL : D0 → cyclicSubmodule C η) := by
    change Dense (Set.range (Subtype.val : D0 → cyclicSubmodule C η))
    rw [Subtype.range_coe]
    exact hD0_dense
  have hD0_ui : IsUniformInducing (D0.subtypeL : D0 → cyclicSubmodule C η) :=
    Isometry.isUniformInducing (f := (D0.subtypeL : D0 → cyclicSubmodule C η)) fun _ _ ↦ rfl
  let Φ_clm : cyclicSubmodule C η →L[ℂ] l2SupportSubmodule ν S :=
    (Φ0.toContinuousLinearMap).extend D0.subtypeL
  have hΦ_ext (u : D0) : Φ_clm u.val = Φ0 u :=
    ContinuousLinearMap.extend_eq Φ0.toContinuousLinearMap hD0_dr hD0_ui u
  let Φ_li : cyclicSubmodule C η →ₗᵢ[ℂ] l2SupportSubmodule ν S :=
    { toLinearMap := Φ_clm.toLinearMap
      norm_map' := fun u ↦ congrFun (hD0_dr.equalizer
        (continuous_norm.comp Φ_clm.continuous) continuous_norm
        (funext fun x ↦ by
          change ‖Φ_clm x.val‖ = ‖x.val‖
          rw [hΦ_ext x]
          exact Φ0.norm_map x)) u }
  have hΦ_apply (f : C(X, ℂ)) :
      Φ_li ⟨((Γ f : C) : V →L[ℂ] V) η, mem_cyclicSubmodule_apply C η (Γ f)⟩ = toVal f := by
    let u : D0 := ⟨F f, ⟨f, rfl⟩⟩
    change Φ_clm u.val = toVal f
    rw [hΦ_ext u]
    exact hwell _ _ (congrArg Subtype.val (Classical.choose_spec u.property))
  have hΦ_surj : Function.Surjective Φ_li := by
    have hcl : IsClosed (LinearMap.range Φ_li.toLinearMap : Set (l2SupportSubmodule ν S)) :=
      ((completeSpace_iff_isComplete_range
        (Isometry.isUniformInducing Φ_li.isometry)).mp inferInstance).isClosed
    have : CompleteSpace (LinearMap.range Φ_li.toLinearMap) := hcl.completeSpace_coe
    have horth_bot : (LinearMap.range Φ_li.toLinearMap)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro ψ hψ
      have hmem_h : MemLp (fun x : X ↦ (Real.sqrt (g x) : ℂ) * (ψ.val x)) 2 ν := by
        have hm : AEStronglyMeasurable (fun x : X ↦ (Real.sqrt (g x) : ℂ) * (ψ.val x)) ν :=
          (Complex.continuous_ofReal.measurable.comp
            (Real.continuous_sqrt.measurable.comp hg_meas)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable ψ.val)
        refine (Lp.memLp ψ.val).norm.mono' hm ?_
        filter_upwards [hg_le_one] with x hxg
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hxg)
      let h : Lp ℂ 2 ν := hmem_h.toLp _
      have hinner0 (f : C(X, ℂ)) : ⟪ContinuousMap.toLp 2 ν ℂ f, h⟫_ℂ = 0 := by
        have h0' := (Submodule.mem_orthogonal' _ _).mp hψ (toVal f)
          ⟨⟨((Γ f : C) : V →L[ℂ] V) η, mem_cyclicSubmodule_apply C η (Γ f)⟩, hΦ_apply f⟩
        have h0 : ⟪(toVal f).val, ψ.val⟫_ℂ = 0 := by
          have h1 : ⟪ψ.val, (toVal f).val⟫_ℂ = 0 := h0'
          rw [← inner_conj_symm, h1, map_zero]
        rw [L2.inner_def] at h0 ⊢
        rw [← h0]
        refine integral_congr_ae ?_
        filter_upwards [(hmem f).coeFn_toLp, hmem_h.coeFn_toLp,
          ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) f] with x hx1 hx2 hxf
        rw [hx1, hx2, hxf]
        simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
      have hh0 : h = 0 := by
        have hdense := ContinuousMap.toLp_denseRange ℂ ν ℂ (p := 2) ENNReal.ofNat_ne_top
        exact inner_self_eq_zero.mp (congrFun (hdense.equalizer
          (continuous_id.inner continuous_const) continuous_const (funext hinner0)) h)
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [hmem_h.coeFn_toLp, Lp.coeFn_zero ℂ 2 ν, ψ.property,
        show (h : X → ℂ) =ᵐ[ν] (0 : Lp ℂ 2 ν) from by rw [hh0]] with x hxh hx0 hxnot hxeq
      change (ψ.val : X → ℂ) x = ((0 : Lp ℂ 2 ν) : X → ℂ) x
      rw [hx0, Pi.zero_apply]
      by_cases hxS : x ∈ S
      · have hmul0 : (Real.sqrt (g x) : ℂ) * ψ.val x = 0 := by rw [← hxh, hxeq, hx0, Pi.zero_apply]
        exact (mul_eq_zero.mp hmul0).resolve_left
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hxS))
      · exact hxnot hxS
    have hrng_top : LinearMap.range Φ_li.toLinearMap = ⊤ :=
      (Submodule.orthogonal_eq_bot_iff).mp horth_bot
    intro ψ
    exact (hrng_top ▸ Submodule.mem_top : ψ ∈ LinearMap.range Φ_li.toLinearMap)
  refine ⟨LinearIsometryEquiv.ofSurjective Φ_li hΦ_surj, fun f ↦ ?_⟩
  have hcoe : (LinearIsometryEquiv.ofSurjective Φ_li hΦ_surj)
      ⟨((Γ f : C) : V →L[ℂ] V) η, mem_cyclicSubmodule_apply C η (Γ f)⟩ = toVal f := by
    simpa only [LinearIsometryEquiv.coe_ofSurjective] using hΦ_apply f
  rw [hcoe]
  exact (hmem f).coeFn_toLp

private lemma hasSum_orthogonal_starProjection {Vn : ℕ → Submodule ℂ V}
    (hclosed : ∀ n, IsClosed (Vn n : Set V))
    (horth : ∀ {m n}, m ≠ n → ∀ {u v}, u ∈ Vn m → v ∈ Vn n → ⟪u, v⟫_ℂ = 0)
    (hdense : (⨆ n : ℕ, Vn n).topologicalClosure = ⊤) (v : V) :
    HasSum (fun n : ℕ ↦
      @Submodule.starProjection ℂ V _ _ _ (Vn n)
        (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ V _ _ _ (Vn n)
          (hclosed n).completeSpace_coe) v) v := by
  let P (n : ℕ) : V →L[ℂ] V :=
    @Submodule.starProjection ℂ V _ _ _ (Vn n)
      (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ V _ _ _ (Vn n)
        (hclosed n).completeSpace_coe)
  let Q (N : ℕ) : V := ∑ n ∈ Finset.range N, P n v
  have hPmem (n : ℕ) (x : V) : P n x ∈ Vn n := by
    have : CompleteSpace (Vn n) := (hclosed n).completeSpace_coe
    exact Submodule.starProjection_apply_mem (Vn n) x
  have hres_orth (N k : ℕ) (hk : k < N) {u : V} (hu : u ∈ Vn k) : ⟪v - Q N, u⟫_ℂ = 0 := by
    have : CompleteSpace (Vn k) := (hclosed k).completeSpace_coe
    rw [inner_sub_left, sum_inner]
    have hsum : (∑ n ∈ Finset.range N, ⟪P n v, u⟫_ℂ) = ⟪P k v, u⟫_ℂ := by
      rw [Finset.sum_eq_single k]
      · intro n _ hnk; exact horth hnk (hPmem n v) hu
      · intro hkmem; exact absurd (Finset.mem_range.mpr hk) hkmem
    rw [hsum, ← inner_sub_left]
    exact (Submodule.mem_orthogonal' (Vn k) _).mp
      (Submodule.sub_starProjection_mem_orthogonal v) u hu
  have hbest (N : ℕ) {z : V} (hz : z ∈ ⨆ k < N, Vn k) : ‖v - Q N‖ ≤ ‖v - z‖ := by
    have hQz : Q N - z ∈ ⨆ k < N, Vn k := Submodule.sub_mem _
      (Submodule.sum_mem _ fun k hk ↦
        Submodule.mem_iSup_of_mem k
          (Submodule.mem_iSup_of_mem (Finset.mem_range.mp hk) (hPmem k v)))
      hz
    have hle : (⨆ k < N, Vn k) ≤ (Submodule.span ℂ {v - Q N})ᗮ := by
      refine iSup₂_le fun k hk u hu ↦ ?_
      rw [Submodule.mem_orthogonal']
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [inner_smul_right, ← inner_conj_symm, hres_orth N k hk hu, map_zero, mul_zero]
    have hpyth : ‖v - z‖ ^ 2 = ‖v - Q N‖ ^ 2 + ‖Q N - z‖ ^ 2 := by
      rw [show v - z = (Q N - z) + (v - Q N) by abel,
        sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
          ((Submodule.mem_orthogonal' _ _).mp (hle hQz) (v - Q N) (Submodule.subset_span rfl)),
        add_comm]
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖Q N - z‖]) (norm_nonneg _)
  have htend : Tendsto Q atTop (𝓝 v) := by
    have hdir : Directed (· ≤ ·) (fun N : ℕ ↦ ⨆ k < N, Vn k) := fun i j ↦
      ⟨max i j, iSup₂_mono' fun k hk ↦ ⟨k, lt_of_lt_of_le hk (le_max_left i j), le_rfl⟩,
        iSup₂_mono' fun k hk ↦ ⟨k, lt_of_lt_of_le hk (le_max_right i j), le_rfl⟩⟩
    have hsup_eq : (⨆ n : ℕ, Vn n) = ⨆ N : ℕ, ⨆ k < N, Vn k :=
      le_antisymm
        (iSup_le fun k ↦ le_iSup_of_le (k + 1) (le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl))
        (iSup_le fun _ ↦ iSup₂_le fun k _ ↦ le_iSup Vn k)
    have hdense_sup : Dense ((⨆ n : ℕ, Vn n : Submodule ℂ V) : Set V) := by
      rw [dense_iff_closure_eq]; exact congrArg SetLike.coe hdense
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨z, hz_ball, hz_sup⟩ := Metric.dense_iff.mp hdense_sup v ε hε
    obtain ⟨N₀, hzN₀⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp (hsup_eq ▸ hz_sup)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz_ball
    rw [dist_comm, dist_eq_norm]
    have hsub : (⨆ k < N₀, Vn k) ≤ ⨆ k < N, Vn k :=
      iSup₂_le fun k hk ↦ le_iSup₂_of_le k (lt_of_lt_of_le hk hN) le_rfl
    exact (hbest N (hsub hzN₀)).trans_lt hz_ball
  have hnorm_sum_sq (s : Finset ℕ) : ‖∑ n ∈ s, P n v‖ ^ 2 = ∑ n ∈ s, ‖P n v‖ ^ 2 :=
    norm_sum_sq_eq_sum_norm_sq s (fun n ↦ P n v)
      fun i _ j _ hij ↦ horth hij (hPmem i v) (hPmem j v)
  have hsumm_sq : Summable fun n : ℕ ↦ ‖P n v‖ ^ 2 := by
    refine summable_of_sum_range_le (c := ‖v‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    rw [← hnorm_sum_sq (Finset.range N)]
    have hpyth : ‖v‖ ^ 2 = ‖v - Q N‖ ^ 2 + ‖Q N‖ ^ 2 := by
      conv_lhs => rw [show v = (v - Q N) + Q N from (sub_add_cancel v (Q N)).symm]
      rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
        (by rw [inner_sum]; exact Finset.sum_eq_zero fun k hk ↦
          hres_orth N k (Finset.mem_range.mp hk) (hPmem k v))]
    linarith [sq_nonneg ‖v - Q N‖]
  change Tendsto (fun s : Finset ℕ ↦ ∑ b ∈ s, P b v) atTop (𝓝 v)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsumm_sq.hasSum.tendsto_sum_nat ((ε / 2) ^ 2)
    (by positivity)
  let N := max N₁ N₂
  refine ⟨Finset.range N, fun s hs ↦ ?_⟩
  have hdiff : ∑ n ∈ s, P n v - Q N = ∑ n ∈ s \ Finset.range N, P n v := by
    rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  have htail_sq : ‖∑ n ∈ s \ Finset.range N, P n v‖ ^ 2 < (ε / 2) ^ 2 := by
    rw [hnorm_sum_sq]
    have hsum_union := hsumm_sq.sum_le_tsum ((s \ Finset.range N) ∪ Finset.range N)
      fun _ _ ↦ sq_nonneg _
    rw [Finset.sum_union Finset.sdiff_disjoint] at hsum_union
    have hN₂' := hN₂ N (le_max_right N₁ N₂)
    rw [Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (hsumm_sq.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)),
      neg_sub] at hN₂'
    linarith
  have htail : ‖∑ n ∈ s, P n v - Q N‖ < ε / 2 := by
    rw [hdiff]; exact lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le htail_sq
  have hQ : ‖Q N - v‖ < ε / 2 := by simpa only [dist_eq_norm] using hN₁ N (le_max_left N₁ N₂)
  rw [dist_eq_norm]
  calc ‖∑ n ∈ s, P n v - v‖
      = ‖(∑ n ∈ s, P n v - Q N) + (Q N - v)‖ := by abel_nf
    _ ≤ ‖∑ n ∈ s, P n v - Q N‖ + ‖Q N - v‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add htail hQ
    _ = ε := add_halves ε

private lemma exists_directSum_equiv_fiberLp {X : Type u} [MeasurableSpace X] {ν : Measure X}
    {E : ℕ → Set X} {Vn : ℕ → Submodule ℂ V}
    (hclosed : ∀ n, IsClosed (Vn n : Set V))
    (horth : ∀ {m n}, m ≠ n → ∀ {u v}, u ∈ Vn m → v ∈ Vn n → ⟪u, v⟫_ℂ = 0)
    (hdense : (⨆ n : ℕ, Vn n).topologicalClosure = ⊤)
    (Φ : ∀ n : ℕ, Vn n ≃ₗᵢ[ℂ] l2SupportSubmodule ν (E n)) :
    ∃ U_lp : V ≃ₗᵢ[ℂ] fiberLpSubspace E ν,
      ∀ (v : V) (n : ℕ),
        (U_lp v).val n =
          (Φ n ⟨@Submodule.starProjection ℂ V _ _ _ (Vn n)
              (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ V _ _ _ (Vn n)
                (hclosed n).completeSpace_coe) v,
            by
              have : CompleteSpace (Vn n) := (hclosed n).completeSpace_coe
              exact Submodule.starProjection_apply_mem (Vn n) v⟩).val := by
  let P (n : ℕ) : V →L[ℂ] V :=
    @Submodule.starProjection ℂ V _ _ _ (Vn n)
      (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ V _ _ _ (Vn n)
        (hclosed n).completeSpace_coe)
  have hPmem (n : ℕ) (x : V) : P n x ∈ Vn n := by
    have : CompleteSpace (Vn n) := (hclosed n).completeSpace_coe
    exact Submodule.starProjection_apply_mem (Vn n) x
  let Pn (n : ℕ) (v : V) : Vn n := ⟨P n v, hPmem n v⟩
  have hP_hasSum_sq (v : V) : HasSum (fun n : ℕ ↦ ‖Pn n v‖ ^ 2) (‖v‖ ^ 2) := by
    have hnorm_sum (N : ℕ) :
        ‖∑ n ∈ Finset.range N, P n v‖ ^ 2 = ∑ n ∈ Finset.range N, ‖Pn n v‖ ^ 2 :=
      norm_sum_sq_eq_sum_norm_sq (Finset.range N) (fun n ↦ P n v)
        fun i _ j _ hij ↦ horth hij (hPmem i v) (hPmem j v)
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _)]
    exact (((continuous_norm.pow 2).tendsto v).comp
      (hasSum_orthogonal_starProjection hclosed horth hdense v).tendsto_sum_nat).congr hnorm_sum
  have hmem_ell2 (v : V) : Memℓp (fun n ↦ (Φ n (Pn n v)).val) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine (hP_hasSum_sq v).summable.congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact congrArg (· ^ 2) ((Φ n).norm_map (Pn n v)).symm
  let U_li : V →ₗᵢ[ℂ] fiberLpSubspace E ν :=
    { toFun := fun v ↦ ⟨⟨fun n ↦ (Φ n (Pn n v)).val, hmem_ell2 v⟩, fun n ↦ (Φ n (Pn n v)).property⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (lp.ext (funext fun n ↦ by
        have h : Pn n (v₁ + v₂) = Pn n v₁ + Pn n v₂ := Subtype.ext (map_add (P n) v₁ v₂)
        change (Φ n (Pn n (v₁ + v₂))).val = (Φ n (Pn n v₁)).val + (Φ n (Pn n v₂)).val
        rw [h, map_add]; rfl))
      map_smul' := fun c v ↦ Subtype.ext (lp.ext (funext fun n ↦ by
        have h : Pn n (c • v) = c • Pn n v := Subtype.ext (map_smul (P n) c v)
        change (Φ n (Pn n (c • v))).val = c • (Φ n (Pn n v)).val
        rw [h, map_smul]; rfl))
      norm_map' := fun v ↦ by
        let x : lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2 := ⟨fun n ↦ (Φ n (Pn n v)).val, hmem_ell2 v⟩
        change ‖x‖ = ‖v‖
        have hsq : ‖x‖ ^ 2 = ‖v‖ ^ 2 := by
          have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) x
          simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
          have h1 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖Pn n v‖ ^ 2 := by
            rw [← h.tsum_eq]
            refine tsum_congr fun n ↦ ?_
            exact congrArg (· ^ 2) ((Φ n).norm_map (Pn n v))
          rw [h1, (hP_hasSum_sq v).tsum_eq]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hsurj : Function.Surjective U_li := by
    intro α
    let u (n : ℕ) : V := ((Φ n).symm ⟨α.val n, α.property n⟩ : V)
    have hu_mem (n : ℕ) : u n ∈ Vn n := ((Φ n).symm ⟨α.val n, α.property n⟩).property
    have hsumm : Summable fun n : ℕ ↦ ‖u n‖ ^ 2 :=
      (lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) α.val).summable.congr fun n ↦ by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        exact congrArg (· ^ 2) ((Φ n).symm.norm_map ⟨α.val n, α.property n⟩).symm
    let S (N : ℕ) : V := ∑ n ∈ Finset.range N, u n
    have hS_cauchy : CauchySeq S := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsumm.hasSum.tendsto_sum_nat (ε ^ 2)
        (by positivity)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      have hdiff_S : S n - S m = ∑ k ∈ Finset.Ico m n, u k := by
        rw [show S n = S m + ∑ k ∈ Finset.Ico m n, u k from
          (Finset.sum_range_add_sum_Ico u hmn).symm, add_sub_cancel_left]
      rw [dist_eq_norm, norm_sub_rev, hdiff_S]
      have hsq : ‖∑ k ∈ Finset.Ico m n, u k‖ ^ 2 = ∑ k ∈ Finset.Ico m n, ‖u k‖ ^ 2 :=
        norm_sum_sq_eq_sum_norm_sq (Finset.Ico m n) u
          fun i _ j _ hij ↦ horth hij (hu_mem i) (hu_mem j)
      have hle : ∑ k ∈ Finset.Ico m n, ‖u k‖ ^ 2 ≤
          (∑' k : ℕ, ‖u k‖ ^ 2) - ∑ k ∈ Finset.range N₀, ‖u k‖ ^ 2 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ ‖u k‖ ^ 2)
          (Finset.range_mono hm) fun _ _ _ ↦ sq_nonneg _
        have h2 := hsumm.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _
        rw [← Finset.sum_range_add_sum_Ico _ hmn] at h2
        linarith
      have hN₀' := hN₀ N₀ le_rfl
      rw [Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (hsumm.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)),
        neg_sub] at hN₀'
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [hsq]; exact lt_of_le_of_lt hle hN₀')
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hS_cauchy
    refine ⟨v, Subtype.ext (lp.ext (funext fun k ↦ ?_))⟩
    have : CompleteSpace (Vn k) := (hclosed k).completeSpace_coe
    have hPkv : P k v = u k := by
      have htend_Pk : Tendsto (fun N ↦ P k (S N)) atTop (𝓝 (P k v)) :=
        ((P k).continuous.tendsto v).comp hv
      have hev : ∀ᶠ N in atTop, P k (S N) = u k := by
        filter_upwards [Filter.eventually_gt_atTop k] with N hN
        simp only [S, map_sum]
        rw [Finset.sum_eq_single k]
        · exact Submodule.starProjection_eq_self_iff.mpr (hu_mem k)
        · intro j _ hjk
          exact starProjection_eq_zero_of_mem_orthogonal
            ((Submodule.mem_orthogonal' _ _).mpr fun z hz ↦ horth hjk (hu_mem j) hz)
        · intro hk; exact absurd (Finset.mem_range.mpr hN) hk
      exact tendsto_nhds_unique htend_Pk
        (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have hPnk : Pn k v = (Φ k).symm ⟨α.val k, α.property k⟩ := Subtype.ext hPkv
    change (Φ k (Pn k v)).val = α.val k
    rw [hPnk, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨LinearIsometryEquiv.ofSurjective U_li hsurj, fun v n ↦ ?_⟩
  exact congrArg (fun α : fiberLpSubspace E ν ↦ α.val n)
    (congrFun (LinearIsometryEquiv.coe_ofSurjective U_li hsurj) v)

private lemma diagMulOp_mem_of_continuous_intertwine {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] [ν.WeaklyRegular] {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n))
    {A : VonNeumannAlgebra V} {C : StarSubalgebra ℂ (V →L[ℂ] V)}
    (hC_sub : (C : Set (V →L[ℂ] V)) ⊆ A) (Γ : C(X, ℂ) ≃⋆ₐ[ℂ] C)
    (U : V ≃ₗᵢ[ℂ] DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν)
    (hinter : ∀ (f : C(X, ℂ)) (v : V),
      U (((Γ f : C) : V →L[ℂ] V) v) =
        diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν f f.continuous.measurable
          ⟨‖f‖, norm_nonneg f, Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x⟩
          (U v))
    (φ : X → ℂ) (hφ : Measurable φ) (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R) :
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap ∈ A := by
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  obtain ⟨R, hR0, hR⟩ := hbd
  have hmemφ : MemLp φ 2 ν := MemLp.of_bound hφ.aestronglyMeasurable R hR
  let φLp : Lp ℂ 2 ν := hmemφ.toLp φ
  have hdense := ContinuousMap.toLp_denseRange ℂ ν ℂ (p := 2) ENNReal.ofNat_ne_top
  have happrox (k : ℕ) : ∃ f : C(X, ℂ),
      ‖ContinuousMap.toLp 2 ν ℂ f - φLp‖ < (1 : ℝ) / (k + 1) := by
    obtain ⟨_, hlt, ⟨f, rfl⟩⟩ :=
      Metric.dense_iff.mp hdense φLp ((1 : ℝ) / (k + 1)) (by positivity)
    rw [Metric.mem_ball, dist_eq_norm] at hlt
    exact ⟨f, hlt⟩
  choose f hf using happrox
  let gseq : ℕ → C(X, ℂ) := fun k ↦
    ⟨fun x ↦ radialClamp R (f k x), (continuous_radialClamp hR0).comp (f k).continuous⟩
  have hgseq_tend_in_meas : TendstoInMeasure ν (fun k x ↦ gseq k x) atTop φ := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num) ?_
    have hle_eLp (k : ℕ) : eLpNorm (fun x ↦ gseq k x - φ x) 2 ν ≤
        ENNReal.ofReal (2 / (k + 1 : ℝ)) := by
      have hpt : ∀ᵐ x ∂ν, ‖gseq k x - φ x‖ ≤ 2 * ‖f k x - φ x‖ :=
        hR.mono fun x hx ↦ norm_radialClamp_sub_le hR0 hx (f k x)
      calc eLpNorm (fun x ↦ gseq k x - φ x) 2 ν
          ≤ eLpNorm ((2 : ℝ) • fun x ↦ ‖f k x - φ x‖) 2 ν :=
            eLpNorm_mono_ae ((gseq k).continuous.aestronglyMeasurable.sub hφ.aestronglyMeasurable)
              (hpt.mono fun x hx ↦ by
                simpa only [Pi.smul_apply, smul_eq_mul,
                  Real.norm_of_nonneg (mul_nonneg zero_le_two (norm_nonneg _))] using hx)
        _ = ENNReal.ofReal 2 * eLpNorm (fun x ↦ ‖f k x - φ x‖) 2 ν := by
            simpa only [smul_eq_mul, ← ofReal_norm, Real.norm_of_nonneg zero_le_two] using
              eLpNorm_const_smul (2 : ℝ) (fun x ↦ ‖f k x - φ x‖) (p := 2) (μ := ν)
        _ = ENNReal.ofReal 2 * eLpNorm (fun x ↦ f k x - φ x) 2 ν := by
            rw [eLpNorm_norm (fun x ↦ f k x - φ x)
              ((f k).continuous.aestronglyMeasurable.sub hφ.aestronglyMeasurable)]
        _ = ENNReal.ofReal 2 * ENNReal.ofReal ‖ContinuousMap.toLp 2 ν ℂ (f k) - φLp‖ := by
            congr 1
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
            refine eLpNorm_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 ν ℂ (f k)) φLp,
              ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) (f k),
              hmemφ.coeFn_toLp] with x hsub hfk hφx
            rw [hsub, Pi.sub_apply, hfk, hφx]
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((1 : ℝ) / (k + 1)) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hf k).le) bot_le
        _ = ENNReal.ofReal (2 / (k + 1 : ℝ)) := by
            rw [← ENNReal.ofReal_mul zero_le_two]; ring_nf
    have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 / (k + 1 : ℝ))) atTop (𝓝 0) := by
      have hr : Tendsto (fun k : ℕ ↦ 2 / (k + 1 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le) hle_eLp
  obtain ⟨ns, -, hns_ae⟩ := hgseq_tend_in_meas.exists_seq_tendsto_ae
  let T_lim : V →L[ℂ] V :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      diagMulOp he ν φ hφ ⟨R, hR0, hR⟩ ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap
  let T_seq (j : ℕ) : V →L[ℂ] V := ((Γ (gseq (ns j)) : C) : V →L[ℂ] V)
  have hT_tend (v : V) : Tendsto (fun j ↦ T_seq j v) atTop (𝓝 (T_lim v)) := by
    rw [Metric.tendsto_atTop]
    obtain ⟨s, hs, hs_eq⟩ := DirectIntegralL2.exists_mk (U v)
    have hsq_tend : Tendsto (fun j ↦ ∫ x, ‖gseq (ns j) x - φ x‖ ^ 2 * ‖s x‖ ^ 2 ∂ν)
        atTop (𝓝 0) := by
      have hzero : (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂ν := by simp
      rw [hzero]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (2 * R) ^ 2 * ‖s x‖ ^ 2)
        (fun j ↦ ((((gseq (ns j)).continuous.measurable.sub hφ).norm.pow_const 2).mul
          ((he.measurable_norm hs.1).pow_const 2)).aestronglyMeasurable)
        (hs.2.const_mul ((2 * R) ^ 2)) (fun j ↦ hR.mono fun x hx ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hbd2 : ‖gseq (ns j) x - φ x‖ ≤ 2 * R := by
          calc ‖gseq (ns j) x - φ x‖ ≤ ‖gseq (ns j) x‖ + ‖φ x‖ := norm_sub_le _ _
            _ ≤ R + R := add_le_add (norm_radialClamp_le hR0 (f (ns j) x)) hx
            _ = 2 * R := by ring
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hbd2 2) (sq_nonneg _)
      · filter_upwards [hns_ae] with x hx
        have hsub : Tendsto (fun j ↦ ‖gseq (ns j) x - φ x‖ ^ 2 * ‖s x‖ ^ 2) atTop
            (𝓝 (‖φ x - φ x‖ ^ 2 * ‖s x‖ ^ 2)) :=
          ((((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).mul
            continuous_const).tendsto (φ x)).comp hx
        simpa using hsub
    intro ε hε
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hsq_tend (ε ^ 2) (by positivity)
    refine ⟨J, fun j hj ↦ ?_⟩
    rw [dist_eq_norm]
    have hnorm_eq : ‖T_seq j v - T_lim v‖ ^ 2 =
        ∫ x, ‖gseq (ns j) x - φ x‖ ^ 2 * ‖s x‖ ^ 2 ∂ν := by
      have h1 : ‖T_seq j v - T_lim v‖ = ‖U (T_seq j v) - U (T_lim v)‖ := by
        rw [← map_sub, U.norm_map]
      rw [h1, hinter (gseq (ns j)) v]
      have h3 : U (T_lim v) = diagMulOp he ν φ hφ ⟨R, hR0, hR⟩ (U v) := by simp [T_lim]
      rw [h3, hs_eq, diagMulOp_mk, diagMulOp_mk, DirectIntegralL2.mk_sub,
        norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply, ← sub_smul, norm_smul, mul_pow]
    have hJj := hJ j hj
    rw [dist_zero_right, Real.norm_of_nonneg
      (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hJj
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [hnorm_eq]; exact hJj)
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) V V
  have hq_tend : Tendsto (fun j ↦ q (T_seq j)) atTop (𝓝 (q T_lim)) :=
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr hT_tend
  have hq_mem : q T_lim ∈ q '' (A : Set (V →L[ℂ] V)) :=
    A.isClosed_image_toPointwiseConvergenceCLM.mem_of_tendsto hq_tend
      (Eventually.of_forall fun j ↦ ⟨T_seq j, hC_sub (Γ (gseq (ns j))).property, rfl⟩)
  exact (ContinuousLinearMap.toPointwiseConvergenceCLM_injective.mem_set_image).mp hq_mem

/-- **Spectral Direct-Integral Diagonalization**: every commutative von Neumann algebra $A$ on a
separable nontrivial complete complex Hilbert space $V$ is unitarily equivalent to an algebra of
diagonal multiplication operators on a coordinate Hilbert bundle `FiberSpace E` over a standard
Borel finite measure space $(X, \nu)$ whose fibers are $\nu$-almost everywhere nontrivial,
containing all bounded measurable diagonal multiplication operators and generated by a
$C^*$-subalgebra acting diagonally. -/
theorem exists_spectral_directIntegral [SeparableSpace V] [Nontrivial V]
    {A : VonNeumannAlgebra V} (hA : A ≤ A.commutant) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : PolishSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : StandardBorelSpace X)
      (ν : Measure X) (_ : IsFiniteMeasure ν)
      (E : ℕ → Set X) (hE : ∀ n : ℕ, MeasurableSet (E n))
      (U : V ≃ₗᵢ[ℂ] DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν),
      (∀ᵐ x ∂ν, ∃ n : ℕ, x ∈ E n) ∧
      (∀ (φ : X → ℂ) (hφ : Measurable φ) (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd ∘L
          U.toContinuousLinearEquiv.toContinuousLinearMap ∈ A) ∧
      ∃ C : StarSubalgebra ℂ (V →L[ℂ] V),
        adjoin (C : Set (V →L[ℂ] V)) = A ∧
        ∀ a ∈ C, ∃ (φ : X → ℂ) (hφ : Measurable φ)
          (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
          ∀ v : V, U (a v) =
            diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd (U v) := by
  obtain ⟨C, hC_sub_A, hC_closed, hC_comm, hC_sep, hC_adjoin⟩ :=
    exists_separable_starSubalgebra_adjoin_eq hA
  have : IsClosed (C : Set (V →L[ℂ] V)) := hC_closed
  have : IsMulCommutative C := hC_comm
  have : SeparableSpace C := hC_sep
  obtain ⟨X, htopX, hcpctX, hpolX, hmeasX, hborelX, hstdX, eX, Γ, hΓ⟩ :=
    exists_spectrum_homeomorph.{u, v} C
  have : Nonempty V := inferInstance
  obtain ⟨w, hw⟩ := TopologicalSpace.exists_dense_seq V
  let η : ℕ → V := cyclicVec C w
  let Vn : ℕ → Submodule ℂ V := fun n ↦ cyclicSubmodule C (η n)
  have hVn_closed (n : ℕ) : IsClosed (Vn n : Set V) := isClosed_cyclicSubmodule C (η n)
  have hmeas_char (n : ℕ) : ∃ μn : Measure X, IsFiniteMeasure μn ∧
      ∀ f : C(X, ℂ), ⟪η n, ((Γ f : C) : V →L[ℂ] V) (η n)⟫_ℂ = ∫ x, f x ∂μn :=
    exists_characterMeasure_pushforward (mC := borel (characterSpace ℂ C))
      (hBC := @BorelSpace.mk _ _ (borel (characterSpace ℂ C)) rfl) C eX Γ hΓ (η n)
  choose μ hμ_fin hμ_int using hmeas_char
  have hμ_norm_sq (n : ℕ) (f : C(X, ℂ)) :
      ∫ x, ‖f x‖ ^ 2 ∂(μ n) = ‖((Γ f : C) : V →L[ℂ] V) (η n)‖ ^ 2 := by
    have hstar := hμ_int n (star f * f)
    have hlhs : ⟪η n, ((Γ (star f * f) : C) : V →L[ℂ] V) (η n)⟫_ℂ =
        ((‖((Γ f : C) : V →L[ℂ] V) (η n)‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_star, MulMemClass.coe_mul, StarMemClass.coe_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    have hrhs : ∫ x, (star f * f) x ∂(μ n) = ((∫ x, ‖f x‖ ^ 2 ∂(μ n) : ℝ) : ℂ) := by
      have hpt : (fun x : X ↦ (star f * f) x) = fun x : X ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
        ext x
        simp only [mul_apply, ContinuousMap.star_apply, Complex.star_def,
          Complex.conj_mul', Complex.ofReal_pow]
      rw [hpt, integral_complex_ofReal]
    rw [hlhs, hrhs] at hstar
    exact_mod_cast hstar.symm
  have hμ_univ (n : ℕ) : μ n Set.univ = ENNReal.ofReal (‖η n‖ ^ 2) := by
    have h1 := hμ_norm_sq n 1
    simp only [one_apply, norm_one, one_pow, integral_const, smul_eq_mul, mul_one,
      map_one, OneMemClass.coe_one, one_apply_eq_self] at h1
    rw [← ENNReal.ofReal_toReal (hμ_fin n).measure_univ_lt_top.ne]
    exact congrArg ENNReal.ofReal h1
  let ν : Measure X := Measure.sum μ
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.sum_apply_of_countable]
    have hle : ∑' n : ℕ, μ n Set.univ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
      refine tsum_le_tsum fun n ↦ ?_
      rw [hμ_univ n]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc ‖η n‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_cyclicVec_le C w n) 2
        _ = (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) := sq _
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) := mul_one _
    refine hle.trans_lt ?_
    have hsum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      summable_geometric_two.comp_injective Nat.succ_injective
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have : ν.WeaklyRegular := Measure.Regular.weaklyRegular
  let g : ℕ → X → ℝ := fun n x ↦ ((μ n).rnDeriv ν x).toReal
  have hg_meas (n : ℕ) : Measurable (g n) := (Measure.measurable_rnDeriv (μ n) ν).ennreal_toReal
  have hg_nonneg (n : ℕ) (x : X) : 0 ≤ g n x := ENNReal.toReal_nonneg
  have hμ_ac_ν (n : ℕ) : μ n ≪ ν := Measure.absolutelyContinuous_of_le (Measure.le_sum μ n)
  have hg_le_one (n : ℕ) : ∀ᵐ x ∂ν, g n x ≤ 1 :=
    (Measure.rnDeriv_le_one_of_le (Measure.le_sum μ n)).mono fun _ hx ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
  let E : ℕ → Set X := fun n ↦ { x : X | 0 < g n x }
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const (hg_meas n)
  have hE_ae : ∀ᵐ x ∂ν, ∃ n : ℕ, x ∈ E n := by
    let Z : Set X := ⋂ n : ℕ, (E n)ᶜ
    have hZ_meas : MeasurableSet Z := MeasurableSet.iInter fun n ↦ (hE n).compl
    have hνZ : ν Z = 0 := by
      rw [Measure.sum_apply _ hZ_meas]
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      rw [← Measure.withDensity_rnDeriv_eq (μ n) ν (hμ_ac_ν n), withDensity_apply _ hZ_meas,
        setLIntegral_eq_zero_iff hZ_meas (Measure.measurable_rnDeriv (μ n) ν)]
      filter_upwards [Measure.rnDeriv_lt_top (μ n) ν] with x hlt hxZ
      have hg0 : g n x = 0 :=
        le_antisymm (not_lt.mp (Set.mem_iInter.mp hxZ n)) (hg_nonneg n x)
      exact ((ENNReal.toReal_eq_zero_iff _).mp hg0).resolve_right hlt.ne
    have hcompl : ∀ᵐ x ∂ν, x ∉ Z := by
      rw [ae_iff]
      simpa only [Classical.not_not] using (show ν {a | a ∈ Z} = 0 from hνZ)
    refine hcompl.mono fun x hx ↦ ?_
    by_contra hnone; push Not at hnone; exact hx (Set.mem_iInter.mpr hnone)
  have hPhi_ex (n : ℕ) :=
    exists_cyclic_equiv_l2 Γ (η n) (hg_meas n) (hg_nonneg n) (hg_le_one n)
      fun f ↦ by
        simpa only [smul_eq_mul] using
          (MeasureTheory.integral_rnDeriv_smul (hμ_ac_ν n) (f := fun x ↦ ‖f x‖ ^ 2)).trans
            (hμ_norm_sq n f)
  choose Φ hΦ using hPhi_ex
  obtain ⟨U_lp, hU_lp⟩ := exists_directSum_equiv_fiberLp hVn_closed
    (fun hmn _ _ hu hv ↦ cyclicSubmodule_pairwise_orth C w hmn hu hv)
    (dense_iSup_cyclicSubmodule C hw) Φ
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  let U : V ≃ₗᵢ[ℂ] DirectIntegralL2 he ν :=
    U_lp.trans (directIntegralFiberEquivLp.{u, v} hE ν).symm
  have hGamma_inter (f : C(X, ℂ)) (v : V) :
      U (((Γ f : C) : V →L[ℂ] V) v) =
        diagMulOp he ν f f.continuous.measurable
          ⟨‖f‖, norm_nonneg f, Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x⟩
          (U v) := by
    apply (directIntegralFiberEquivLp.{u, v} hE ν).injective
    have hcomm_P (n : ℕ) :
        @Submodule.starProjection ℂ V _ _ _ (Vn n)
          (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ V _ _ _ (Vn n)
            (hVn_closed n).completeSpace_coe) (((Γ f : C) : V →L[ℂ] V) v) =
        ((Γ f : C) : V →L[ℂ] V) (@Submodule.starProjection ℂ V _ _ _ (Vn n)
          (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ V _ _ _ (Vn n)
            (hVn_closed n).completeSpace_coe) v) := by
      have : CompleteSpace (Vn n) := (hVn_closed n).completeSpace_coe
      have hdecomp : v = (Vn n).starProjection v + (v - (Vn n).starProjection v) :=
        (add_sub_cancel _ _).symm
      have h1 : ((Γ f : C) : V →L[ℂ] V) ((Vn n).starProjection v) ∈ Vn n :=
        invariant_cyclicSubmodule C (η n) (Γ f) (Submodule.starProjection_apply_mem _ v)
      have h2 : ((Γ f : C) : V →L[ℂ] V) (v - (Vn n).starProjection v) ∈ (Vn n)ᗮ :=
        invariant_orthogonal C (fun a _ hu ↦ invariant_cyclicSubmodule C (η n) a hu) (Γ f)
          (Submodule.sub_starProjection_mem_orthogonal v)
      conv_lhs => rw [hdecomp, map_add, map_add]
      rw [Submodule.starProjection_eq_self_iff.mpr h1,
        starProjection_eq_zero_of_mem_orthogonal h2, add_zero]
    have hPhi_mul (n : ℕ) (u : Vn n) :
        (Φ n ⟨((Γ f : C) : V →L[ℂ] V) u.val,
          invariant_cyclicSubmodule C (η n) (Γ f) u.property⟩).val =ᵐ[ν]
          fun x ↦ f x * (Φ n u).val x := by
      let Tf : Vn n →L[ℂ] Vn n := LinearMap.mkContinuous
        { toFun := fun y ↦ ⟨((Γ f : C) : V →L[ℂ] V) y.val,
            invariant_cyclicSubmodule C (η n) (Γ f) y.property⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        ‖((Γ f : C) : V →L[ℂ] V)‖ fun y ↦ ((Γ f : C) : V →L[ℂ] V).le_opNorm y.val
      have hmem_mul (ψ : Lp ℂ 2 ν) : MemLp (fun x : X ↦ f x * ψ x) 2 ν :=
        ((Lp.memLp ψ).norm.const_mul ‖f‖).mono'
          (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _))
      let Mf : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := LinearMap.mkContinuous
        { toFun := fun ψ ↦ (hmem_mul ψ).toLp _
          map_add' := fun ψ₁ ψ₂ ↦ Lp.ext (by
            filter_upwards [(hmem_mul (ψ₁ + ψ₂)).coeFn_toLp, (hmem_mul ψ₁).coeFn_toLp,
              (hmem_mul ψ₂).coeFn_toLp, Lp.coeFn_add ψ₁ ψ₂,
              Lp.coeFn_add ((hmem_mul ψ₁).toLp _) ((hmem_mul ψ₂).toLp _)] with
              x hx1 hx2 hx3 hadd1 hadd2
            rw [hx1, hadd2, Pi.add_apply, hx2, hx3, hadd1, Pi.add_apply, mul_add])
          map_smul' := fun c ψ ↦ Lp.ext (by
            filter_upwards [(hmem_mul (c • ψ)).coeFn_toLp, (hmem_mul ψ).coeFn_toLp,
              Lp.coeFn_smul c ψ, Lp.coeFn_smul c ((hmem_mul ψ).toLp _)] with x hx1 hx2 hs1 hs2
            rw [hx1, RingHom.id_apply, hs2, Pi.smul_apply, hx2, hs1, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul, mul_left_comm]) }
        ‖f‖ fun ψ ↦ by
          have hle :
              eLpNorm (fun x : X ↦ f x * ψ x) 2 ν ≤ ENNReal.ofReal ‖f‖ * eLpNorm ψ 2 ν := by
            calc eLpNorm (fun x : X ↦ f x * ψ x) 2 ν
                ≤ eLpNorm (‖f‖ • fun x : X ↦ ‖ψ x‖) 2 ν :=
                  eLpNorm_mono_ae
                    (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
                    (Eventually.of_forall fun x ↦ by
                      simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
                        Real.norm_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg _))]
                      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x)
                        (norm_nonneg _))
              _ = ENNReal.ofReal ‖f‖ * eLpNorm (fun x : X ↦ ‖ψ x‖) 2 ν := by
                  simpa only [smul_eq_mul, ← ofReal_norm,
                    Real.norm_of_nonneg (norm_nonneg f)] using
                    eLpNorm_const_smul ‖f‖ (fun x : X ↦ ‖ψ x‖) (p := 2) (μ := ν)
              _ = ENNReal.ofReal ‖f‖ * eLpNorm ψ 2 ν := by
                  rw [eLpNorm_norm (ψ : X → ℂ) (Lp.aestronglyMeasurable ψ)]
          change ‖(hmem_mul ψ).toLp _‖ ≤ ‖f‖ * ‖ψ‖
          rw [Lp.norm_toLp, Lp.norm_def]
          have hmul := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top ψ)) hle
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg f)] at hmul
      have hdense : DenseRange (fun g0 : C(X, ℂ) ↦
          (⟨((Γ g0 : C) : V →L[ℂ] V) (η n),
            mem_cyclicSubmodule_apply C (η n) (Γ g0)⟩ : Vn n)) := by
        change Dense (Set.range _)
        have hEq : Set.range (fun g0 : C(X, ℂ) ↦
            (⟨((Γ g0 : C) : V →L[ℂ] V) (η n),
              mem_cyclicSubmodule_apply C (η n) (Γ g0)⟩ : Vn n)) =
            Set.range (fun a : C ↦
              (⟨(a : V →L[ℂ] V) (η n), mem_cyclicSubmodule_apply C (η n) a⟩ : Vn n)) := by
          ext z; constructor
          · rintro ⟨g0, rfl⟩; exact ⟨Γ g0, rfl⟩
          · rintro ⟨a, rfl⟩; exact ⟨Γ.symm a, Subtype.ext (by simp)⟩
        rw [hEq]
        exact denseRange_apply_cyclicSubmodule C (η n)
      have hEq_all : (fun y : Vn n ↦ (Φ n (Tf y)).val) = fun y : Vn n ↦ Mf (Φ n y).val := by
        refine hdense.equalizer
          (continuous_subtypeVal.comp ((Φ n).continuous.comp Tf.continuous))
          (Mf.continuous.comp (continuous_subtypeVal.comp (Φ n).continuous))
          (funext fun g0 ↦ ?_)
        let y0 : Vn n := ⟨((Γ g0 : C) : V →L[ℂ] V) (η n),
          mem_cyclicSubmodule_apply C (η n) (Γ g0)⟩
        have hTf : Tf y0 =
            ⟨((Γ (f * g0) : C) : V →L[ℂ] V) (η n),
              mem_cyclicSubmodule_apply C (η n) (Γ (f * g0))⟩ := by
          refine Subtype.ext ?_
          change ((Γ f : C) : V →L[ℂ] V) (((Γ g0 : C) : V →L[ℂ] V) (η n)) =
            ((Γ (f * g0) : C) : V →L[ℂ] V) (η n)
          rw [map_mul, MulMemClass.coe_mul, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply]
        dsimp only [Function.comp_def]
        change (Φ n (Tf y0)).val = Mf (Φ n y0).val
        rw [hTf]
        refine Lp.ext ?_
        filter_upwards [hΦ n (f * g0), hΦ n g0, (hmem_mul (Φ n y0).val).coeFn_toLp] with
          x hx1 hx2 hx3
        change _ = ((hmem_mul (Φ n y0).val).toLp _ : X → ℂ) x
        rw [hx1, hx3, hx2]
        simp only [mul_apply]; ring
      filter_upwards [(hmem_mul (Φ n u).val).coeFn_toLp] with x hx
      change (Φ n (Tf u)).val x = f x * (Φ n u).val x
      rw [congrFun hEq_all u]
      exact hx
    obtain ⟨s, hs, hs_eq⟩ := DirectIntegralL2.exists_mk (U v)
    have hUV : directIntegralFiberEquivLp.{u, v} hE ν (U v) = U_lp v :=
      (directIntegralFiberEquivLp.{u, v} hE ν).apply_symm_apply (U_lp v)
    rw [show directIntegralFiberEquivLp.{u, v} hE ν (U (((Γ f : C) : V →L[ℂ] V) v)) =
        U_lp (((Γ f : C) : V →L[ℂ] V) v) from
      (directIntegralFiberEquivLp.{u, v} hE ν).apply_symm_apply _, hs_eq, diagMulOp_mk]
    refine Subtype.ext (lp.ext (funext fun n ↦ ?_))
    rw [directIntegralFiberEquivLp_mk_apply, hU_lp]
    have hcoord_s : (U_lp v).val n = (memLp_coord_of_sqInt hs n).toLp (fun x ↦ (s x).val n) := by
      have := congrArg (fun α : fiberLpSubspace E ν ↦ α.val n) (hUV.symm.trans (congrArg _ hs_eq))
      simpa only [directIntegralFiberEquivLp_mk_apply] using this
    let pv : Vn n := ⟨@Submodule.starProjection ℂ V _ _ _ (Vn n)
      (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ V _ _ _ (Vn n)
        (hVn_closed n).completeSpace_coe) v,
      by
        have : CompleteSpace (Vn n) := (hVn_closed n).completeSpace_coe
        exact Submodule.starProjection_apply_mem (Vn n) v⟩
    have hSub : (⟨@Submodule.starProjection ℂ V _ _ _ (Vn n)
          (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ V _ _ _ (Vn n)
            (hVn_closed n).completeSpace_coe) (((Γ f : C) : V →L[ℂ] V) v),
          by
            have : CompleteSpace (Vn n) := (hVn_closed n).completeSpace_coe
            exact Submodule.starProjection_apply_mem (Vn n) _⟩ : Vn n) =
        ⟨((Γ f : C) : V →L[ℂ] V) pv.val, invariant_cyclicSubmodule C (η n) (Γ f) pv.property⟩ :=
      Subtype.ext (hcomm_P n)
    rw [hSub]
    refine Lp.ext ?_
    filter_upwards [hPhi_mul n pv,
      (memLp_coord_of_sqInt
        (hs.smul_bounded he f.continuous.measurable
          ⟨‖f‖, norm_nonneg f, Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x⟩)
        n).coeFn_toLp,
      (memLp_coord_of_sqInt hs n).coeFn_toLp,
      show ((Φ n pv).val : X → ℂ) =ᵐ[ν]
          ((memLp_coord_of_sqInt hs n).toLp (fun x ↦ (s x).val n) : X → ℂ) from by
        rw [← hU_lp v n, hcoord_s]] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx4, hx3]; simp
  refine ⟨X, htopX, hpolX, hmeasX, hborelX, hstdX, ν, hν_fin, E, hE, U, hE_ae,
    diagMulOp_mem_of_continuous_intertwine hE hC_sub_A Γ U hGamma_inter, C, hC_adjoin,
    fun a ha ↦ ?_⟩
  let f : C(X, ℂ) := Γ.symm ⟨a, ha⟩
  refine ⟨f, f.continuous.measurable,
    ⟨‖f‖, norm_nonneg f, Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x⟩,
    fun v ↦ ?_⟩
  simpa only [f, StarAlgEquiv.apply_symm_apply] using hGamma_inter f v

end SpectralDiagonalization

end VonNeumannAlgebra
