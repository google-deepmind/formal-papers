module

public import PaperLib.Geometry.Manifold.PoissonManifold.BivectorKoszul

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Smooth Cotangent-Bundle Endomorphisms and Constant-Rank Two-Form Extension

This module develops two foundational tools for twisted Poisson geometry and Lie algebroid
isomorphisms on a Hausdorff boundaryless `C^∞` real manifold `M` modeled on a finite-dimensional
real normed space `E`:

1. **`C^∞(M)`-linear endomorphisms vs. smooth cotangent-bundle endomorphisms**:
   `LinearMap.oneFormBundleEndo`, `LinearMap.oneFormEndoOfBundleHom`, and
   `LinearMap.oneFormEndoEquiv`, identifying `SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯]
   SmoothForm I M ℝ 1` with smooth sections of `End(T^* M)`, together with the fiberwise
   invertibility criteria `LinearMap.oneFormEndoEquiv_bijective_iff` and
   `LinearMap.oneFormEndoEquiv_bijective_iff_forall_injective`.
2. **Constant-rank smooth two-form extension**:
   `LinearMap.IsAlternatingBiderivation.HasConstantRank` and
   `LinearMap.IsAlternatingBiderivation.exists_smoothTwoForm_eq_of_constantRank`, proving that
   on a `σ`-compact manifold every alternating `C^∞(M)`-bilinear pairing on `Ω¹(M)` vanishing
   on `ker Λ♯` descends to `im Λ♯` and extends to a global smooth two-form `B ∈ Ω²(M)`.

## Main declarations

- `LinearMap.oneFormBundleEndo`, `LinearMap.oneFormBundleEndo_apply_degreeOneEquiv`,
  `LinearMap.oneFormEndoOfBundleHom`, `LinearMap.degreeOneEquiv_oneFormEndoOfBundleHom`,
  `LinearMap.oneFormEndoEquiv`, `LinearMap.oneFormEndoEquiv_bijective_iff`,
  `LinearMap.oneFormEndoEquiv_bijective_iff_forall_injective`.
- `LinearMap.IsAlternatingBiderivation.HasConstantRank`,
  `LinearMap.IsAlternatingBiderivation.exists_smoothTwoForm_eq_of_constantRank`.

## References

* Nasser Saipele nansidi, Bertuel Tangue Ndawa, Luc Emery Diekouam Fotso, Emmanuel Fouotsa,
  Joseph Dongho, *Factorization of Isomorphisms of $(H,θ)$-twisted Lie algebroids*,
  arXiv:2608.09306 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold Module VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace LinearMap

/-! ### `C^∞(M)`-linear endomorphisms of `Ω¹(M)` and smooth cotangent-bundle endomorphisms -/

section BundleHomOfEndo

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- `C^∞⟮I, M; ℝ⟯`-linear endomorphism of `Ω¹(M)` induced by a smooth cotangent-bundle
endomorphism `A`. -/
def oneFormEndoOfBundleHom
    (A : Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 where
  toFun α := SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ A x (SmoothForm.degreeOneEquiv α x),
      A.contMDiff.clm_bundle_apply (SmoothForm.degreeOneEquiv α).contMDiff⟩
  map_add' α₁ α₂ := by
    apply SmoothForm.degreeOneEquiv.injective
    ext x v
    simp only [LinearEquiv.apply_symm_apply, map_add, ContMDiffSection.coe_add, Pi.add_apply]
    rfl
  map_smul' f α := by
    apply SmoothForm.degreeOneEquiv.injective
    ext x v
    simp only [LinearEquiv.apply_symm_apply, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      ContMDiffSection.smul_apply, map_smul, RingHom.id_apply]
    rfl

/-- Pointwise evaluation `(oneFormEndoOfBundleHom A α)_x = A x (α_x)`. -/
@[simp, grind =] theorem degreeOneEquiv_oneFormEndoOfBundleHom
    (A : Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯)
    (α : SmoothForm I M ℝ 1) (x : M) :
    SmoothForm.degreeOneEquiv (oneFormEndoOfBundleHom A α) x =
      A x (SmoothForm.degreeOneEquiv α x) := by
  change SmoothForm.degreeOneEquiv (SmoothForm.degreeOneEquiv.symm _) x = _
  rw [LinearEquiv.apply_symm_apply]; rfl

end BundleHomOfEndo

section CotangentEndo

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private lemma exists_local_coframe_expansion_at (α : SmoothForm I M ℝ 1) (x₀ : M) :
    ∃ (u c : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯),
      (α.val x₀ = 0 → ∀ i, u i x₀ = 0) ∧
      ∀ᶠ y in 𝓝 x₀, α.val y =
        (∑ i, u i • mextDerivₗ I 0 (SmoothForm.ofFunction (c i))).val y := by
  obtain ⟨F, hF⟩ := exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
  let b := Module.finBasis ℝ E
  let φ (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let c (i : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y ↦ φ i (F y), (φ i).contMDiff.comp F.contMDiff⟩
  let e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨V, hV_smooth, hV_eq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl
    (mem_baseSet_trivializationAt _ _ x₀)
  let s := SmoothForm.degreeOneEquiv α
  let u (i : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ s y (V i y), fun z ↦ by
      have hz := (s.contMDiff z).clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) (hV_smooth i z)
      rw [contMDiffAt_section_iff] at hz
      simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply] using hz⟩
  refine ⟨u, c, fun hα0 i ↦ ?_, ?_⟩
  · have hs0 : s x₀ = 0 := by
      ext v; rw [SmoothForm.degreeOneEquiv_apply_apply_vec, hα0]; rfl
    change s x₀ (V i x₀) = 0
    rw [hs0]; rfl
  · filter_upwards [hF.eventuallyEq_nhds,
      (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
      e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀),
      hV_eq] with y hFy hy hye hVy
    have hs_eq : s y = ∑ i, u i y • mvfderiv I (c i) y := by
      ext w; rw [sum_apply]
      have hFd : MDiffAt F y := F.contMDiff.mdifferentiable (by simp) y
      have hci (i : Fin (Module.finrank ℝ E)) (v : TangentSpace I y) :
          mvfderiv I (c i) y v = b.repr (e.continuousLinearMapAt ℝ y v) i := by
        have hci' : mvfderiv I (φ i ∘ F) y v = b.coord i (mvfderiv I (extChartAt I x₀) y v) := by
          rw [← hFy.mvfderiv_eq, mvfderiv_comp y (φ i).mdifferentiableAt hFd,
            ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, (φ i).fderiv,
            ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ← _root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
            LinearMap.coe_toContinuousLinearMap']
        have ht := e.continuousLinearMapAt_apply_of_mem (R := ℝ) (b := y) hye v
        have ht' := ht; rw [TangentBundle.continuousLinearMapAt_trivializationAt hy] at ht'
        have htriv : e.continuousLinearMapAt ℝ y v = mvfderiv I (extChartAt I x₀) y v := by
          rw [_root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
            NormedSpace.fromTangentSpace_apply]
          exact ht.trans ht'.symm
        rw [show (c i : M → ℝ) = φ i ∘ F from rfl, hci', ← htriv, b.coord_apply]
      conv_lhs => rw [b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hye w, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have huy : u i y = s y (e.localFrame b i y) := congrArg (s y) (hVy i)
      rw [smul_apply, map_smul, hci, huy, smul_eq_mul, smul_eq_mul, mul_comm]
    ext vec
    have hvec : vec = ![vec 0] := funext fun j ↦ by fin_cases j; rfl
    rw [hvec, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      ← SmoothForm.degreeOneEquiv_apply_apply_vec, hs_eq, map_sum,
      ← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := I) (F := E →L[ℝ] ℝ) (n := ∞)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y, map_sum]
    simp only [ContMDiffSection.evalLinearMap_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

private lemma oneFormLinearMap_apply_eq_zero_of_at_eq_zero
    (F : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) (x₀ : M) (hα : α.val x₀ = 0) : F α x₀ = 0 := by
  have hzero_nbhd : ∀ (β : SmoothForm I M ℝ 1),
      (∀ᶠ y in 𝓝 x₀, β.val y = 0) → F β x₀ = 0 := by
    intro β hβ
    obtain ⟨U, hU_mem, hU_open, hxU⟩ := eventually_nhds_iff.mp hβ
    obtain ⟨b, hb_supp⟩ := (SmoothBumpFunction.nhds_basis_support (I := I)
      (hU_open.mem_nhds hxU)).mem_iff.mp (hU_open.mem_nhds hxU)
    let χ : C^∞⟮I, M; ℝ⟯ := ⟨b, b.contMDiff⟩
    have hβ_eq : (1 - χ) • β = β := by
      ext y v
      by_cases hy : y ∈ U
      · rw [SmoothForm.smul_contMDiffMap_apply, hU_mem y hy, FunLike.coe_zero,
          Pi.zero_apply, smul_zero]
      · have hb0 : b y = 0 := Function.notMem_support.mp fun hm ↦ hy (hb_supp.2 hm)
        rw [SmoothForm.smul_contMDiffMap_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
          ContMDiffMap.coe_one, Pi.one_apply]
        change (1 - b y) • β.val y v = β.val y v
        rw [hb0, sub_zero, one_smul]
    have hF := congrArg (· x₀) (congrArg F hβ_eq)
    rw [F.map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_sub,
      Pi.sub_apply, ContMDiffMap.coe_one, Pi.one_apply] at hF
    have hb1 : χ x₀ = 1 := b.eq_one
    rw [hb1, sub_self, zero_mul] at hF
    exact hF.symm
  obtain ⟨u, c, hu0, huc⟩ := exists_local_coframe_expansion_at α x₀
  let sumForm : SmoothForm I M ℝ 1 := ∑ i, u i • mextDerivₗ I 0 (SmoothForm.ofFunction (c i))
  have hβ_nhds : ∀ᶠ y in 𝓝 x₀, (α - sumForm).val y = 0 := by
    filter_upwards [huc] with y hy
    simp only [sumForm, Submodule.coe_sub, Pi.sub_apply, hy, sub_self]
  have hsub := hzero_nbhd (α - sumForm) hβ_nhds
  rw [F.map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
  rw [hsub]
  simp only [sumForm, map_sum, LinearMap.map_smul, smul_eq_mul, Finset.sum_apply,
    ContMDiffMap.coe_sum, ContMDiffMap.coe_mul, Pi.mul_apply, hu0 hα, zero_mul,
    Finset.sum_const_zero]

private lemma oneFormEndo_apply_eq_zero_of_at_eq_zero
    (Φ : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1)
    {α : SmoothForm I M ℝ 1} {x : M} (hα : SmoothForm.degreeOneEquiv α x = 0) :
    SmoothForm.degreeOneEquiv (Φ α) x = 0 := by
  have hα0 : α.val x = 0 := by
    ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, ← SmoothForm.degreeOneEquiv_apply_apply_vec, hα]; rfl
  ext v
  obtain ⟨X, hX⟩ := ContMDiffSection.evalLinearMap_surjective
    (I := I) (F := E) (V := (TangentSpace I : M → Type _)) ∞ x v
  rw [ContMDiffSection.evalLinearMap_apply] at hX
  let F : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
    { toFun := fun γ ↦ SmoothForm.evalVectorField (Φ γ) X
      map_add' := fun _ _ ↦ by simp only [map_add, SmoothForm.evalVectorField_add_left]
      map_smul' := fun f γ ↦ by
        simp only [LinearMap.map_smul, SmoothForm.evalVectorField_smul_contMDiffMap_left,
          RingHom.id_apply, smul_eq_mul] }
  have hF0 := oneFormLinearMap_apply_eq_zero_of_at_eq_zero F α x hα0
  change SmoothForm.evalVectorField (Φ α) X x = 0 at hF0
  rw [SmoothForm.evalVectorField_apply, hX] at hF0
  exact hF0

private def liftCotangentAt (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) : SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x ξ).choose

private lemma degreeOneEquiv_liftCotangentAt (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    SmoothForm.degreeOneEquiv (liftCotangentAt x ξ) x = ξ := by
  dsimp only [liftCotangentAt]
  rw [LinearEquiv.apply_symm_apply]
  have hs := (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x ξ).choose_spec
  rwa [ContMDiffSection.evalLinearMap_apply] at hs

private def oneFormBundleEndoFiber
    (Φ : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ SmoothForm.degreeOneEquiv (Φ (liftCotangentAt x ξ)) x
      map_add' := fun ξ₁ ξ₂ ↦ by
        have hdiff : SmoothForm.degreeOneEquiv
            (liftCotangentAt x (ξ₁ + ξ₂) - (liftCotangentAt x ξ₁ + liftCotangentAt x ξ₂)) x =
            0 := by
          simp only [map_sub, map_add, ContMDiffSection.coe_sub, ContMDiffSection.coe_add,
            Pi.sub_apply, Pi.add_apply, degreeOneEquiv_liftCotangentAt, sub_self]
        have hΦ := oneFormEndo_apply_eq_zero_of_at_eq_zero Φ hdiff
        simp only [map_sub, map_add, ContMDiffSection.coe_sub, ContMDiffSection.coe_add,
          Pi.sub_apply, Pi.add_apply, sub_eq_zero] at hΦ
        exact hΦ
      map_smul' := fun c ξ ↦ by
        have hdiff : SmoothForm.degreeOneEquiv
            (liftCotangentAt x (c • ξ) - c • liftCotangentAt x ξ) x = 0 := by
          simp only [map_sub, LinearEquiv.map_smul, ContMDiffSection.coe_sub,
            ContMDiffSection.coe_smul, Pi.sub_apply, Pi.smul_apply,
            degreeOneEquiv_liftCotangentAt, sub_self]
        have hΦ := oneFormEndo_apply_eq_zero_of_at_eq_zero Φ hdiff
        rw [map_sub, LinearMapClass.map_smul_of_tower Φ c] at hΦ
        simp only [map_sub, LinearEquiv.map_smul, ContMDiffSection.coe_sub,
          ContMDiffSection.coe_smul, Pi.sub_apply, Pi.smul_apply, sub_eq_zero] at hΦ
        exact hΦ }

private lemma oneFormBundleEndoFiber_apply_degreeOneEquiv
    (Φ : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1)
    (α : SmoothForm I M ℝ 1) (x : M) :
    oneFormBundleEndoFiber Φ x (SmoothForm.degreeOneEquiv α x) =
      SmoothForm.degreeOneEquiv (Φ α) x := by
  have hdiff : SmoothForm.degreeOneEquiv
      (liftCotangentAt x (SmoothForm.degreeOneEquiv α x) - α) x = 0 := by
    simp only [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, degreeOneEquiv_liftCotangentAt,
      sub_self]
  have hΦ := oneFormEndo_apply_eq_zero_of_at_eq_zero Φ hdiff
  simp only [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at hΦ
  exact hΦ

/-- Smooth cotangent-bundle endomorphism induced by a `C^∞⟮I, M; ℝ⟯`-linear endomorphism
`Φ : Ω¹(M) → Ω¹(M)`. -/
def oneFormBundleEndo (Φ : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1) :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯ where
  toFun := oneFormBundleEndoFiber Φ
  contMDiff_toFun := by
    rw [TauCeti.Manifold.contMDiff_hom_iff]
    intro s hs
    let sSec : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ := ⟨s, hs⟩
    have heq :
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
          x (oneFormBundleEndoFiber Φ x (s x))) =
        fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (Φ (SmoothForm.degreeOneEquiv.symm sSec)) x) := by
      funext x
      have hs' : s x = SmoothForm.degreeOneEquiv (SmoothForm.degreeOneEquiv.symm sSec) x := by
        rw [LinearEquiv.apply_symm_apply]; rfl
      rw [hs', oneFormBundleEndoFiber_apply_degreeOneEquiv]
    rw [heq]
    exact (SmoothForm.degreeOneEquiv (Φ (SmoothForm.degreeOneEquiv.symm sSec))).contMDiff

/-- Pointwise evaluation `(oneFormBundleEndo Φ x) (α_x) = (Φ α)_x`. -/
@[simp, grind =] theorem oneFormBundleEndo_apply_degreeOneEquiv
    (Φ : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1)
    (α : SmoothForm I M ℝ 1) (x : M) :
    oneFormBundleEndo Φ x (SmoothForm.degreeOneEquiv α x) =
      SmoothForm.degreeOneEquiv (Φ α) x :=
  oneFormBundleEndoFiber_apply_degreeOneEquiv Φ α x

/-- `ℝ`-linear equivalence between `C^∞⟮I, M; ℝ⟯`-linear endomorphisms of `Ω¹(M)` and smooth
cotangent-bundle endomorphisms. -/
def oneFormEndoEquiv :
    (SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1) ≃ₗ[ℝ]
      Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
        fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯ where
  toFun := oneFormBundleEndo
  invFun := oneFormEndoOfBundleHom
  map_add' Φ₁ Φ₂ := by
    ext x ξ
    rw [← degreeOneEquiv_liftCotangentAt x ξ, oneFormBundleEndo_apply_degreeOneEquiv,
      LinearMap.add_apply, map_add]
    simp [ContMDiffSection.coe_add, Pi.add_apply]
  map_smul' c Φ := by
    ext x ξ
    rw [← degreeOneEquiv_liftCotangentAt x ξ, oneFormBundleEndo_apply_degreeOneEquiv,
      LinearMap.smul_apply, map_smul, RingHom.id_apply]
    simp [ContMDiffSection.coe_smul, Pi.smul_apply]
  left_inv Φ := by
    apply LinearMap.ext; intro α; apply SmoothForm.degreeOneEquiv.injective; ext x v
    rw [degreeOneEquiv_oneFormEndoOfBundleHom, oneFormBundleEndo_apply_degreeOneEquiv]
  right_inv A := by
    ext x ξ
    rw [← degreeOneEquiv_liftCotangentAt x ξ, oneFormBundleEndo_apply_degreeOneEquiv,
      degreeOneEquiv_oneFormEndoOfBundleHom]

/-- A `C^∞⟮I, M; ℝ⟯`-linear endomorphism `Φ` of `Ω¹(M)` is bijective iff every fiber map
`oneFormBundleEndo Φ x` is bijective. -/
theorem oneFormEndoEquiv_bijective_iff
    (Φ : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1) :
    Function.Bijective Φ ↔ ∀ x : M, Function.Bijective (oneFormBundleEndo Φ x) := by
  constructor
  · intro hΦ x
    let e := LinearEquiv.ofBijective Φ hΦ
    let Φinv : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 := e.symm.toLinearMap
    refine ⟨fun ξ₁ ξ₂ hξ ↦ ?_, fun η ↦ ?_⟩
    · rw [← degreeOneEquiv_liftCotangentAt x ξ₁, ← degreeOneEquiv_liftCotangentAt x ξ₂,
        oneFormBundleEndo_apply_degreeOneEquiv, oneFormBundleEndo_apply_degreeOneEquiv] at hξ
      have hinv := congrArg (oneFormBundleEndo Φinv x) hξ
      rw [oneFormBundleEndo_apply_degreeOneEquiv, oneFormBundleEndo_apply_degreeOneEquiv] at hinv
      have hl₁ : Φinv (Φ (liftCotangentAt x ξ₁)) = liftCotangentAt x ξ₁ := e.left_inv _
      have hl₂ : Φinv (Φ (liftCotangentAt x ξ₂)) = liftCotangentAt x ξ₂ := e.left_inv _
      rw [hl₁, hl₂, degreeOneEquiv_liftCotangentAt, degreeOneEquiv_liftCotangentAt] at hinv
      exact hinv
    · refine ⟨SmoothForm.degreeOneEquiv (Φinv (liftCotangentAt x η)) x, ?_⟩
      rw [oneFormBundleEndo_apply_degreeOneEquiv]
      change SmoothForm.degreeOneEquiv (e (e.symm (liftCotangentAt x η))) x = _
      rw [e.apply_symm_apply, degreeOneEquiv_liftCotangentAt]
  · intro hbij
    have hinv_ex : ∀ x : M, ∃ e : (TangentSpace I x →L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I x →L[ℝ] ℝ),
        (e : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) =
          oneFormBundleEndo Φ x := fun x ↦ by
      let := VectorBundle.finiteDimensional ℝ (E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
      let := FiberBundle.t2Space (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
      exact ⟨(LinearEquiv.ofBijective (oneFormBundleEndo Φ x).toLinearMap
        (hbij x)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩
    choose e he using hinv_ex
    have hinv : ∀ x : M, (oneFormBundleEndo Φ x).IsInvertible := fun x ↦ ⟨e x, he x⟩
    have hinv_left (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) :
        (oneFormBundleEndo Φ x).inverse (oneFormBundleEndo Φ x ξ) = ξ := by
      rw [← he x, ContinuousLinearMap.inverse_equiv]; exact (e x).left_inv ξ
    have hinv_right (x : M) (η : TangentSpace I x →L[ℝ] ℝ) :
        (oneFormBundleEndo Φ x) ((oneFormBundleEndo Φ x).inverse η) = η := by
      rw [← he x, ContinuousLinearMap.inverse_equiv]; exact (e x).right_inv η
    let Ainv : Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
        fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯ :=
      ⟨fun x ↦ (oneFormBundleEndo Φ x).inverse,
        (oneFormBundleEndo Φ).contMDiff.clm_bundle_inverse hinv⟩
    let Φinv := oneFormEndoOfBundleHom Ainv
    refine ⟨fun α₁ α₂ hα ↦ ?_, fun β ↦ ⟨Φinv β, ?_⟩⟩
    · apply SmoothForm.degreeOneEquiv.injective
      ext x v
      have h0 : SmoothForm.degreeOneEquiv (Φ α₁) x = SmoothForm.degreeOneEquiv (Φ α₂) x := by
        rw [hα]
      rw [← oneFormBundleEndo_apply_degreeOneEquiv, ← oneFormBundleEndo_apply_degreeOneEquiv] at h0
      have h0' := congrArg (oneFormBundleEndo Φ x).inverse h0
      rw [hinv_left, hinv_left] at h0'
      rw [h0']
    · apply SmoothForm.degreeOneEquiv.injective
      ext x v
      rw [← oneFormBundleEndo_apply_degreeOneEquiv, degreeOneEquiv_oneFormEndoOfBundleHom]
      change (oneFormBundleEndo Φ x) ((oneFormBundleEndo Φ x).inverse _) v = _
      rw [hinv_right]

/-- Because cotangent fibers are finite-dimensional, `Φ : Ω¹(M) → Ω¹(M)` is bijective iff every
fiber map `oneFormBundleEndo Φ x` is injective. -/
theorem oneFormEndoEquiv_bijective_iff_forall_injective
    (Φ : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1) :
    Function.Bijective Φ ↔ ∀ x : M, Function.Injective (oneFormBundleEndo Φ x) := by
  rw [oneFormEndoEquiv_bijective_iff]
  refine forall_congr' fun x ↦ ?_
  let := VectorBundle.finiteDimensional ℝ (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
  exact ⟨fun h ↦ h.injective, fun h ↦
    ⟨h, (LinearMap.injective_iff_surjective (f := (oneFormBundleEndo Φ x).toLinearMap)).mp h⟩⟩

end CotangentEndo

/-! ### Constant-rank characteristic distribution and smooth two-form extension -/

section ConstantRankExtension

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Constant-rank condition on an alternating biderivation `Λ`: the characteristic subspace
`hΛ.characteristicDist x = im(Λ♯_x)` has the same dimension at every point `x : M`. -/
@[expose] def IsAlternatingBiderivation.HasConstantRank (hΛ : Λ.IsAlternatingBiderivation) :
    Prop :=
  ∃ r : ℕ, ∀ x : M, Module.finrank ℝ (hΛ.characteristicDist x) = r

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma oneFormAltBilin_skew
    (T : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯]
      SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (hT_self : ∀ α : SmoothForm I M ℝ 1, T α α = 0)
    (α β : SmoothForm I M ℝ 1) : T β α = -T α β := by
  have h := hT_self (α + β)
  simp only [map_add, LinearMap.add_apply, hT_self α, hT_self β, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma contMDiffOn_trivializationAt_continuousLinearMapAt
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x₀ : M) :
    ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun y ↦ (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y (X y))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  let e := trivializationAt E (TangentSpace I) x₀
  intro y hy
  have hsec : ContMDiffWithinAt I 𝓘(ℝ, E) ∞ (fun z ↦ (e ⟨z, X z⟩).2) e.baseSet y :=
    ((e.contMDiffAt_section_iff hy).mp (X.contMDiff y)).contMDiffWithinAt
  refine hsec.congr_of_eventuallyEq ?_ (e.continuousLinearMapAt_apply_of_mem ℝ hy (X y))
  filter_upwards [nhdsWithin_le_nhds (e.open_baseSet.mem_nhds hy)] with z hz
  exact e.continuousLinearMapAt_apply_of_mem ℝ hz (X z)

/-- **Constant-rank smooth two-form extension**: if `Λ` has constant rank on a `σ`-compact
manifold `M`, any alternating `C^∞⟮I, M; ℝ⟯`-bilinear pairing `T` on one-forms that vanishes when
either input lies in `ker Λ♯` descends to `im Λ♯` and extends to a global smooth two-form `B`
with `B(Λ♯ α, Λ♯ β) = T(α, β)` everywhere. -/
theorem IsAlternatingBiderivation.exists_smoothTwoForm_eq_of_constantRank
    [SigmaCompactSpace M] (hΛ : Λ.IsAlternatingBiderivation) (hrk : hΛ.HasConstantRank)
    (T : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯]
      SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (hT_self : ∀ α : SmoothForm I M ℝ 1, T α α = 0)
    (hT_ker : ∀ (α β : SmoothForm I M ℝ 1) (x : M),
      hΛ.oneFormField α x = 0 → T α β x = 0) :
    ∃ B : SmoothForm I M ℝ 2, ∀ (α β : SmoothForm I M ℝ 1) (x : M),
      B.val x ![hΛ.oneFormField α x, hΛ.oneFormField β x] = T α β x := by
  obtain ⟨r, hr⟩ := hrk
  have hT_ker_right : ∀ (α β : SmoothForm I M ℝ 1) (x : M),
      hΛ.oneFormField β x = 0 → T α β x = 0 := by
    intro α β x hβ
    have hsk := congrArg (· x) (oneFormAltBilin_skew T hT_self α β)
    rw [ContMDiffMap.coe_neg, Pi.neg_apply, hT_ker β α x hβ] at hsk
    exact neg_eq_zero.mp hsk.symm
  let t (x : M) : Set (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    { B | ∀ α β : SmoothForm I M ℝ 1,
      B ![hΛ.oneFormField α x, hΛ.oneFormField β x] = T α β x }
  have ht_conv : ∀ x : M, Convex ℝ (t x) := by
    intro x B₁ hB₁ B₂ hB₂ a b _ _ hab α β
    simp only [add_apply, smul_apply,
      smul_eq_mul, hB₁ α β, hB₂ α β]
    calc
      a * T α β x + b * T α β x = (a + b) * T α β x := by ring
      _ = T α β x := by rw [hab, one_mul]
  have Hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s_loc : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x (s_loc x)) U ∧
      ∀ y ∈ U, s_loc y ∈ t y := by
    intro x₀
    let bD : Module.Basis (Fin r) ℝ (hΛ.characteristicDist x₀) :=
      Module.finBasisOfFinrankEq ℝ (hΛ.characteristicDist x₀) (hr x₀)
    have hη_ex : ∀ i : Fin r, ∃ η : SmoothForm I M ℝ 1,
        hΛ.oneFormField η x₀ = (bD i : TangentSpace I x₀) := by
      intro i
      obtain ⟨ξ, hξ⟩ := (hΛ.mem_characteristicDist_iff).mp (bD i).property
      refine ⟨liftCotangentAt x₀ ξ, ?_⟩
      rw [hΛ.oneFormField_apply, degreeOneEquiv_liftCotangentAt, hξ]
    choose η hη using hη_ex
    let e := trivializationAt E (TangentSpace I) x₀
    let A (x : M) : (Fin r → ℝ) →L[ℝ] TangentSpace I x :=
      ∑ i : Fin r, ContinuousLinearMap.smulRight (ContinuousLinearMap.proj i)
        (hΛ.oneFormField (η i) x)
    let A_triv (x : M) : (Fin r → ℝ) →L[ℝ] E := e.continuousLinearMapAt ℝ x ∘L A x
    have hA_triv : ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] E) ∞ A_triv e.baseSet := by
      intro y hy
      rw [TauCeti.contMDiffWithinAt_clm_apply]
      intro v
      have hsum : (fun z ↦ A_triv z v) = fun z ↦
          ∑ i : Fin r, v i • e.continuousLinearMapAt ℝ z (hΛ.oneFormField (η i) z) := by
        funext z
        simp only [A_triv, A, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
          Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
          map_sum, map_smul]
      rw [hsum]
      exact ContMDiffWithinAt.sum fun i _ ↦
        (contMDiffWithinAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := v i)).smul
          (contMDiffOn_trivializationAt_continuousLinearMapAt (hΛ.oneFormField (η i)) x₀ y hy)
    have hA_inj : Function.Injective (A x₀) := by
      intro v₁ v₂ hv
      have hlin : (∑ i : Fin r, (v₁ i - v₂ i) • (bD i : TangentSpace I x₀)) = 0 := by
        have hv' : A x₀ v₁ - A x₀ v₂ = 0 := sub_eq_zero.mpr hv
        simp only [A, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, hη] at hv'
        simpa only [← Finset.sum_sub_distrib, sub_smul] using hv'
      have hsum_zero : (∑ j : Fin r, (v₁ j - v₂ j) • bD j) = 0 := by
        apply Subtype.ext
        simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hlin
      ext i
      have hi := bD.equivFun.congr_arg hsum_zero
      have hi' := congrFun hi i
      rw [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply] at hi'
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, bD.equivFun_self, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi'
      exact sub_eq_zero.mp hi'
    have hAtriv_inj : Function.Injective (A_triv x₀) := by
      intro v₁ v₂ hv
      apply hA_inj
      have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
      have hsymm := congrArg (e.symmL ℝ x₀) hv
      simpa only [A_triv, ContinuousLinearMap.comp_apply,
        e.symmL_continuousLinearMapAt hx₀] using hsymm
    obtain ⟨P, hP⟩ := (A_triv x₀).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hAtriv_inj)
    let Pclm : E →L[ℝ] (Fin r → ℝ) := P.toContinuousLinearMap
    let Q (y : M) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := Pclm ∘L A_triv y
    have hQ_smooth : ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) ∞ Q e.baseSet :=
      contMDiffOn_const.clm_comp hA_triv
    have hQx₀ : Q x₀ = 1 := ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun hP v
    have hQunit : ∀ᶠ y in 𝓝 x₀, (Q y).IsInvertible := by
      have hi : (Q x₀).IsInvertible := by rw [hQx₀]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      exact (hQ_smooth.continuousOn.continuousAt
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀))).tendsto.eventually
        hi.eventually_nhds
    obtain ⟨W₀, hWQ, hW₀_open, hx₀W₀⟩ := eventually_nhds_iff.mp hQunit
    obtain ⟨F, hF⟩ := exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
    let bE := Module.finBasis ℝ E
    let φ (k : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (bE.coord k).toContinuousLinearMap
    let c (k : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun y ↦ φ k (F y), (φ k).contMDiff.comp F.contMDiff⟩
    obtain ⟨U_chart, hU_chart_mem, hU_chart_open, hx₀U_chart⟩ :=
      eventually_nhds_iff.mp hF.eventuallyEq_nhds
    let U := e.baseSet ∩ W₀ ∩ U_chart ∩ (chartAt H x₀).source
    have hU_open : IsOpen U :=
      ((e.open_baseSet.inter hW₀_open).inter hU_chart_open).inter (chartAt H x₀).open_source
    have hx₀U : x₀ ∈ U :=
      ⟨⟨⟨mem_baseSet_trivializationAt _ _ x₀, hx₀W₀⟩, hx₀U_chart⟩, mem_chart_source H x₀⟩
    have hU_nhds : U ∈ 𝓝 x₀ := hU_open.mem_nhds hx₀U
    let L_triv (y : M) : E →L[ℝ] (Fin r → ℝ) := (Q y).inverse ∘L Pclm
    have hL_triv : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] (Fin r → ℝ)) ∞ L_triv U := by
      refine ContMDiffOn.clm_comp ?_ contMDiffOn_const
      intro y hy
      have hQy : (Q y).IsInvertible := hWQ y hy.1.1.2
      exact hQy.contDiffAt_map_inverse.comp_contMDiffWithinAt
        ((hQ_smooth y hy.1.1.1).mono (Set.inter_subset_left.trans
          (Set.inter_subset_left.trans Set.inter_subset_left)))
    have hg_ex : ∀ (i : Fin r) (k : Fin (Module.finrank ℝ E)),
        ∃ G : C^∞⟮I, M; ℝ⟯, (G : M → ℝ) =ᶠ[𝓝 x₀] fun y ↦ L_triv y (bE k) i := by
      intro i k
      let piCLM : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
      have hloc : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ piCLM (L_triv y (bE k))) U := fun y hy ↦
        piCLM.contMDiff.contMDiffAt.comp_contMDiffWithinAt y
          ((hL_triv y hy).clm_apply (contMDiffWithinAt_const (I := I) (I' := 𝓘(ℝ, E)) (c := bE k)))
      exact hloc.exists_contMDiffMap_eventuallyEq hU_nhds
    choose g hg_eq using hg_ex
    let α_loc (i : Fin r) : SmoothForm I M ℝ 1 :=
      ∑ k : Fin (Module.finrank ℝ E), g i k • mextDerivₗ I 0 (SmoothForm.ofFunction (c k))
    let B_loc : SmoothForm I M ℝ 2 :=
      ∑ i : Fin r, ∑ j : Fin r, ((2⁻¹ : ℝ) • T (η i) (η j)) • (α_loc i).wedge (α_loc j)
    have hg_all : ∀ᶠ y in 𝓝 x₀, ∀ (i : Fin r) (k : Fin (Module.finrank ℝ E)),
        g i k y = L_triv y (bE k) i :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun k ↦ hg_eq i k
    obtain ⟨W_g, hWg_mem, hWg_open, hx₀Wg⟩ := eventually_nhds_iff.mp hg_all
    let W := U ∩ W_g
    have hW_nhds : W ∈ 𝓝 x₀ := (hU_open.inter hWg_open).mem_nhds ⟨hx₀U, hx₀Wg⟩
    refine ⟨W, hW_nhds, fun y ↦ SmoothBundleForm.toContMDiffSection B_loc y,
      (SmoothBundleForm.toContMDiffSection B_loc).contMDiff.contMDiffOn, fun y hy α β ↦ ?_⟩
    dsimp only
    rw [SmoothBundleForm.toContMDiffSection_apply]
    have hyU : y ∈ U := hy.1
    have hgy : ∀ (i : Fin r) (k : Fin (Module.finrank ℝ E)), g i k y = L_triv y (bE k) i :=
      hWg_mem y hy.2
    have hye : y ∈ e.baseSet := hyU.1.1.1
    have hyW₀ : y ∈ W₀ := hyU.1.1.2
    have hy_chart : y ∈ (chartAt H x₀).source := hyU.2
    have hFy_nhds : Filter.EventuallyEq (𝓝 y) (F : M → E) (extChartAt I x₀) :=
      hU_chart_mem y hyU.1.2
    have hci (k : Fin (Module.finrank ℝ E)) (v : TangentSpace I y) :
        mvfderiv I (c k) y v = bE.repr (e.continuousLinearMapAt ℝ y v) k := by
      have hFd : MDiffAt F y := F.contMDiff.mdifferentiable (by simp) y
      have hci' : mvfderiv I (φ k ∘ F) y v = bE.coord k (mvfderiv I (extChartAt I x₀) y v) := by
        rw [← hFy_nhds.mvfderiv_eq, mvfderiv_comp y (φ k).mdifferentiableAt hFd,
          ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, (φ k).fderiv,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ← _root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
          LinearMap.coe_toContinuousLinearMap']
      have ht := e.continuousLinearMapAt_apply_of_mem (R := ℝ) (b := y) hye v
      have ht' := ht; rw [TangentBundle.continuousLinearMapAt_trivializationAt hy_chart] at ht'
      have htriv : e.continuousLinearMapAt ℝ y v = mvfderiv I (extChartAt I x₀) y v := by
        rw [_root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
          NormedSpace.fromTangentSpace_apply]
        exact ht.trans ht'.symm
      rw [show (c k : M → ℝ) = φ k ∘ F from rfl, hci', ← htriv, bE.coord_apply]
    have hα_loc (i : Fin r) (v : TangentSpace I y) :
        (α_loc i).val y ![v] = L_triv y (e.continuousLinearMapAt ℝ y v) i := by
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec]
      change SmoothForm.degreeOneEquiv
          (∑ k, g i k • mextDerivₗ I 0 (SmoothForm.ofFunction (c k))) y v = _
      rw [map_sum, ← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := I) (F := E →L[ℝ] ℝ)
        (n := ∞) (V := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y, map_sum]
      simp only [ContMDiffSection.evalLinearMap_apply, sum_apply]
      have hterm (k : Fin (Module.finrank ℝ E)) :
          SmoothForm.degreeOneEquiv (g i k • mextDerivₗ I 0 (SmoothForm.ofFunction (c k))) y v =
            L_triv y (bE k) i * bE.repr (e.continuousLinearMapAt ℝ y v) k := by
        rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
          SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, smul_apply, smul_eq_mul, hci, hgy]
      simp_rw [hterm]
      have hsum : ∑ k : Fin (Module.finrank ℝ E),
          L_triv y (bE k) i * bE.repr (e.continuousLinearMapAt ℝ y v) k =
          L_triv y (∑ k, bE.repr (e.continuousLinearMapAt ℝ y v) k • bE k) i := by
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hsum, bE.sum_repr]
    have hQinv_left : ∀ w : Fin r → ℝ, L_triv y (A_triv y w) = w := by
      intro w
      obtain ⟨eqv, heqv⟩ := hWQ y hyW₀
      change (Q y).inverse (Q y w) = w
      rw [← heqv, ContinuousLinearMap.inverse_equiv]
      exact eqv.left_inv w
    have hrange : LinearMap.range (A y).toLinearMap = hΛ.characteristicDist y := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨v, rfl⟩
        have hAv : A y v = ∑ i, v i • hΛ.oneFormField (η i) y := by
          simp [A, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
        change A y v ∈ hΛ.characteristicDist y
        rw [hAv]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
        rw [hΛ.mem_characteristicDist_iff]
        exact ⟨SmoothForm.degreeOneEquiv (η i) y, (hΛ.oneFormField_apply (η i) y).symm⟩
      · have hAy_inj : Function.Injective (A y) := by
          intro v₁ v₂ hv
          have hL_inj : L_triv y (A_triv y v₁) = L_triv y (A_triv y v₂) := by
            simp only [A_triv, ContinuousLinearMap.comp_apply, hv]
          rw [hQinv_left, hQinv_left] at hL_inj
          exact hL_inj
        rw [LinearMap.finrank_range_of_inj hAy_inj, Module.finrank_fin_fun, hr y]
    have hrecon : ∀ (γ : SmoothForm I M ℝ 1),
        hΛ.oneFormField γ y = ∑ i : Fin r, (α_loc i).val y ![hΛ.oneFormField γ y] •
          hΛ.oneFormField (η i) y := by
      intro γ
      have hmem : hΛ.oneFormField γ y ∈ LinearMap.range (A y).toLinearMap := by
        rw [hrange, hΛ.mem_characteristicDist_iff]
        exact ⟨SmoothForm.degreeOneEquiv γ y, (hΛ.oneFormField_apply γ y).symm⟩
      obtain ⟨c_vec, hc_vec⟩ := hmem
      have hc_eq (i : Fin r) : (α_loc i).val y ![hΛ.oneFormField γ y] = c_vec i := by
        rw [hα_loc, ← hc_vec]
        exact congrFun (hQinv_left c_vec) i
      simp_rw [hc_eq]
      have hAc : A y c_vec = ∑ i, c_vec i • hΛ.oneFormField (η i) y := by
        simp [A, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
      exact hc_vec.symm.trans hAc
    have hsec_sum : ∀ (S : Fin r → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
        (∑ i : Fin r, S i) y = ∑ i : Fin r, S i y := by
      intro S
      rw [← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := I) (F := E) (n := ∞)
        (V := (TangentSpace I : M → Type _)) y, map_sum]
      simp only [ContMDiffSection.evalLinearMap_apply]
    have hT_expand : T α β y = ∑ i : Fin r, ∑ j : Fin r,
        (α_loc i).val y ![hΛ.oneFormField α y] * (α_loc j).val y ![hΛ.oneFormField β y] *
          T (η i) (η j) y := by
      let a (i : Fin r) : C^∞⟮I, M; ℝ⟯ :=
        ContMDiffMap.const ((α_loc i).val y ![hΛ.oneFormField α y])
      let b (j : Fin r) : C^∞⟮I, M; ℝ⟯ :=
        ContMDiffMap.const ((α_loc j).val y ![hΛ.oneFormField β y])
      have ha_app (i : Fin r) : a i y = (α_loc i).val y ![hΛ.oneFormField α y] := rfl
      have hb_app (j : Fin r) : b j y = (α_loc j).val y ![hΛ.oneFormField β y] := rfl
      have hα_diff : hΛ.oneFormField (α - ∑ i, a i • η i) y = 0 := by
        rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, map_sum, hsec_sum]
        simp only [map_smul, ContMDiffSection.smul_apply, ha_app]
        exact sub_eq_zero.mpr (hrecon α)
      have hβ_diff : hΛ.oneFormField (β - ∑ j, b j • η j) y = 0 := by
        rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, map_sum, hsec_sum]
        simp only [map_smul, ContMDiffSection.smul_apply, hb_app]
        exact sub_eq_zero.mpr (hrecon β)
      have h1 : T α β y = T (∑ i, a i • η i) β y := by
        have hk := hT_ker (α - ∑ i, a i • η i) β y hα_diff
        rw [map_sub, LinearMap.sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hk
        exact hk
      have h2 : T (∑ i, a i • η i) β y = T (∑ i, a i • η i) (∑ j, b j • η j) y := by
        have hk := hT_ker_right (∑ i, a i • η i) (β - ∑ j, b j • η j) y hβ_diff
        rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hk
        exact hk
      rw [h1, h2, map_sum]
      simp only [LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
        smul_eq_mul, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
        ha_app, hb_app]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hT_expand]
    change (∑ i : Fin r, ∑ j : Fin r,
        ((2⁻¹ : ℝ) • T (η i) (η j)) • (α_loc i).wedge (α_loc j)).val y
      ![hΛ.oneFormField α y, hΛ.oneFormField β y] = _
    simp only [Submodule.coe_sum, Finset.sum_apply, sum_apply,
      SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, SmoothForm.wedge_apply_one_one,
      ContMDiffMap.coe_smul, Pi.smul_apply]
    have hsplit : (∑ i : Fin r, ∑ j : Fin r, (2⁻¹ * T (η i) (η j) y) *
          ((α_loc i).val y ![hΛ.oneFormField α y] * (α_loc j).val y ![hΛ.oneFormField β y] -
            (α_loc i).val y ![hΛ.oneFormField β y] * (α_loc j).val y ![hΛ.oneFormField α y])) =
        (∑ i : Fin r, ∑ j : Fin r, 2⁻¹ * (T (η i) (η j) y *
          (α_loc i).val y ![hΛ.oneFormField α y] * (α_loc j).val y ![hΛ.oneFormField β y])) -
        (∑ i : Fin r, ∑ j : Fin r, 2⁻¹ * (T (η i) (η j) y *
          (α_loc i).val y ![hΛ.oneFormField β y] * (α_loc j).val y ![hΛ.oneFormField α y])) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : (∑ i : Fin r, ∑ j : Fin r, 2⁻¹ * (T (η i) (η j) y *
          (α_loc i).val y ![hΛ.oneFormField β y] * (α_loc j).val y ![hΛ.oneFormField α y])) =
        -(∑ i : Fin r, ∑ j : Fin r, 2⁻¹ * (T (η i) (η j) y *
          (α_loc i).val y ![hΛ.oneFormField α y] * (α_loc j).val y ![hΛ.oneFormField β y])) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsk := congrArg (· y) (oneFormAltBilin_skew T hT_self (η j) (η i))
      rw [ContMDiffMap.coe_neg, Pi.neg_apply] at hsk
      rw [hsk]; ring
    rw [hsplit, hswap, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I
    (F_fiber := E [⋀^Fin 2]→L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) t ht_conv Hloc
  refine ⟨SmoothBundleForm.ofContMDiffSection s, fun α β x ↦ ?_⟩
  rw [← SmoothBundleForm.toContMDiffSection_apply,
    SmoothBundleForm.toContMDiffSection_ofContMDiffSection]
  exact hs x α β

end ConstantRankExtension

end LinearMap
