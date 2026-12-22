module

public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.NilfactorGowers.HostKraSeminorm
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.MeasureTheory.Function.Lp.Product

import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Probability.Ergodic.BirkhoffLp

/-!
# The Kronecker Factor and Unconditional Dynamical $U^2$ Inverse Theorem
Kronecker subspace and orthogonal projection on `Lp ℂ 2 μ`, characteristic subspaces,
Hilbert–Schmidt integral operators, unconditional dynamical $U^2$ direct/inverse theorems on
arbitrary finite measure spaces, linear phase decay, and Furstenberg double-recurrence reduction.

## Main declarations
- `MeasureTheory.kroneckerSubspace`, `MeasureTheory.kroneckerProjection`,
  `MeasureTheory.IsCharacteristicSubspace`, `MeasureTheory.hilbertSchmidtKernelOp`.
- `MeasureTheory.compMeasurePreserving_comp_kroneckerProjection`,
  `MeasureTheory.hasDiscreteSpectrum_iff_kroneckerSubspace_eq_top`,
  `MeasureTheory.hasDiscreteSpectrum_iff_kroneckerSubspace_orthogonal_eq_bot`.
- `MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtKernelOp`,
  `MeasureTheory.isCompactOperator_hilbertSchmidtKernelOp`,
  `MeasureTheory.isSymmetric_hilbertSchmidtKernelOp_metProjection`,
  `MeasureTheory.compMeasurePreserving_comp_hilbertSchmidtKernelOp_metProjection`.
- `MeasureTheory.norm_eq_one_and_norm_inner_le_diagU2Seminorm`,
  `MeasureTheory.exists_koopmanEigenvector_of_diagU2Seminorm_pos`,
  `MeasureTheory.diagU2Seminorm_eq_zero_tfae`,
  `MeasureTheory.isCharacteristicSubspace_kroneckerSubspace_hostKraSeminorm_two`.
- `MeasureTheory.tendsto_cesaro_phase_smul_compMeasurePreserving_zero`,
  `MeasureTheory.tendsto_cesaro_double_recurrence_zero_of_hostKraSeminorm_two_eq_zero`.
-/

public section
open Filter Finset Function TauCeti.Probability
open scoped BigOperators ENNReal Topology InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. Kronecker subspace, Kronecker projection, and characteristic subspaces -/
section KroneckerDefs
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
/-- **Kronecker subspace** `𝒦(T, μ) ⊆ Lp ℂ 2 μ`: `L²` closure of the span of `U_T`-eigenvectors. -/
noncomputable def kroneckerSubspace (T : X → X) (μ : Measure X) (hT : MeasurePreserving T μ μ) :
    Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ
    {v : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure

/-- Definitional unfolding of `MeasureTheory.kroneckerSubspace`. -/
lemma kroneckerSubspace_def (T : X → X) (μ : Measure X) (hT : MeasurePreserving T μ μ) :
    kroneckerSubspace T μ hT = (Submodule.span ℂ
      {v : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure :=
  by rfl

/-- `kroneckerSubspace T μ hT` is closed and hence admits an orthogonal projection in `Lp ℂ 2 μ`. -/
instance instHasOrthogonalProjectionKroneckerSubspace (T : X → X) (μ : Measure X)
    (hT : MeasurePreserving T μ μ) : (kroneckerSubspace T μ hT).HasOrthogonalProjection := by
  rw [kroneckerSubspace_def]
  have : IsClosed (((Submodule.span ℂ {v : Lp ℂ 2 μ |
      ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure :
      Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  infer_instance

/-- Every `L²` eigenvector of `Lp.compMeasurePreservingₗᵢ ℂ T hT` belongs to `kroneckerSubspace`. -/
theorem subset_kroneckerSubspace (hT : MeasurePreserving T μ μ) :
    {v : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v} ⊆
      (kroneckerSubspace T μ hT : Set (Lp ℂ 2 μ)) :=
  fun _ hv ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span hv)

/-- Any `v : Lp ℂ 2 μ` satisfying `U_T v = c • v` belongs to `kroneckerSubspace T μ hT`. -/
theorem mem_kroneckerSubspace_of_compMeasurePreserving_smul (hT : MeasurePreserving T μ μ)
    {v : Lp ℂ 2 μ} {c : ℂ} (hv : Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v) :
    v ∈ kroneckerSubspace T μ hT := subset_kroneckerSubspace hT ⟨c, hv⟩

/-- The `T`-invariant `L²` fixed space is contained in `kroneckerSubspace T μ hT`. -/
theorem fixedSpace_le_kroneckerSubspace (hT : MeasurePreserving T μ μ) :
    fixedSpace (𝕜 := ℂ) (E := ℂ) (p := 2) T hT ≤ kroneckerSubspace T μ hT := fun v hv ↦ by
  refine mem_kroneckerSubspace_of_compMeasurePreserving_smul hT (c := 1) ?_
  rw [one_smul, Lp.compMeasurePreservingₗᵢ_apply]; exact (mem_fixedSpace_iff hT v).mp hv

/-- The orthogonal **Kronecker projection** `P_{𝒦(T, μ)} : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`. -/
noncomputable def kroneckerProjection (T : X → X) (μ : Measure X) (hT : MeasurePreserving T μ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (kroneckerSubspace T μ hT).starProjection

/-- Definitional unfolding of `MeasureTheory.kroneckerProjection`. -/
lemma kroneckerProjection_def (T : X → X) (μ : Measure X) (hT : MeasurePreserving T μ μ) :
    kroneckerProjection T μ hT = (kroneckerSubspace T μ hT).starProjection := by rfl

/-- The image of `MeasureTheory.kroneckerProjection` lies in `MeasureTheory.kroneckerSubspace`. -/
@[simp] lemma kroneckerProjection_mem (hT : MeasurePreserving T μ μ) (g : Lp ℂ 2 μ) :
    kroneckerProjection T μ hT g ∈ kroneckerSubspace T μ hT := by
  rw [kroneckerProjection_def]; exact Submodule.starProjection_apply_mem _ g

/-- `kroneckerProjection` fixes `g` iff `g` lies in `MeasureTheory.kroneckerSubspace`. -/
@[simp] lemma kroneckerProjection_eq_self_iff (hT : MeasurePreserving T μ μ) {g : Lp ℂ 2 μ} :
    kroneckerProjection T μ hT g = g ↔ g ∈ kroneckerSubspace T μ hT := by
  rw [kroneckerProjection_def]; exact Submodule.starProjection_eq_self_iff

/-- `kroneckerProjection` vanishes on `g` iff `g` is orthogonal to `kroneckerSubspace`. -/
@[simp, grind =] lemma kroneckerProjection_eq_zero_iff (hT : MeasurePreserving T μ μ)
    {g : Lp ℂ 2 μ} : kroneckerProjection T μ hT g = 0 ↔ g ∈ (kroneckerSubspace T μ hT)ᗮ := by
  rw [kroneckerProjection_def, ← Submodule.ker_starProjection (kroneckerSubspace T μ hT)]; rfl

/-- The residual `g - kroneckerProjection T μ hT g` is orthogonal to `kroneckerSubspace`. -/
@[simp] lemma sub_kroneckerProjection_mem_orthogonal (hT : MeasurePreserving T μ μ) (g : Lp ℂ 2 μ) :
    g - kroneckerProjection T μ hT g ∈ (kroneckerSubspace T μ hT)ᗮ := by
  rw [kroneckerProjection_def]; exact Submodule.sub_starProjection_mem_orthogonal g

/-- Orthogonality to `kroneckerSubspace` iff orthogonal to every `L²` Koopman eigenvector. -/
theorem mem_kroneckerSubspace_orthogonal_iff_forall_inner_eq_zero (hT : MeasurePreserving T μ μ)
    {g : Lp ℂ 2 μ} : g ∈ (kroneckerSubspace T μ hT)ᗮ ↔
      ∀ (c : ℂ) (φ : Lp ℂ 2 μ), Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ → ⟪φ, g⟫_ℂ = 0 := by
  rw [kroneckerSubspace_def, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  refine ⟨fun hg c φ hφ ↦ hg φ (Submodule.subset_span ⟨c, hφ⟩), fun hg u hu ↦ ?_⟩
  refine Submodule.span_induction (p := fun u _ ↦ ⟪u, g⟫_ℂ = 0)
    (fun φ (hφ : ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ) ↦
      let ⟨c, hc⟩ := hφ; hg c φ hc) (inner_zero_left g)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu

/-- `V ⊆ Lp ℂ 2 μ` is **characteristic** for `Φ` if `[f]_{L²} ∈ Vᗮ` implies `Φ f = 0` on `L^∞`. -/
def IsCharacteristicSubspace [IsFiniteMeasure μ] (Φ : (X → ℂ) → ℝ)
    (V : Submodule ℂ (Lp ℂ 2 μ)) : Prop :=
  ∀ ⦃f : X → ℂ⦄ (hf : MemLp f ⊤ μ), (hf.mono_exponent le_top).toLp f ∈ Vᗮ → Φ f = 0

/-- Definitional propositional equality unfolding `MeasureTheory.IsCharacteristicSubspace`. -/
lemma isCharacteristicSubspace_def [IsFiniteMeasure μ] (Φ : (X → ℂ) → ℝ)
    (V : Submodule ℂ (Lp ℂ 2 μ)) : IsCharacteristicSubspace Φ V =
      (∀ ⦃f : X → ℂ⦄ (hf : MemLp f ⊤ μ), (hf.mono_exponent le_top).toLp f ∈ Vᗮ → Φ f = 0) := by rfl

/-- Equivalence unfolding `MeasureTheory.IsCharacteristicSubspace`. -/
@[grind =] lemma isCharacteristicSubspace_iff [IsFiniteMeasure μ] {Φ : (X → ℂ) → ℝ}
    {V : Submodule ℂ (Lp ℂ 2 μ)} : IsCharacteristicSubspace Φ V ↔
      ∀ ⦃f : X → ℂ⦄ (hf : MemLp f ⊤ μ), (hf.mono_exponent le_top).toLp f ∈ Vᗮ → Φ f = 0 := by rfl
end KroneckerDefs
/-! ### 2. $U_T$-invariance of $\mathcal{K}(T, \mu)$ and discrete-spectrum characterization -/
section KroneckerInvariance
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
/-- `kroneckerSubspace T μ hT` is invariant under `Lp.compMeasurePreservingₗᵢ ℂ T hT`. -/
theorem compMeasurePreserving_mem_kroneckerSubspace (hT : MeasurePreserving T μ μ)
    {v : Lp ℂ 2 μ} (hv : v ∈ kroneckerSubspace T μ hT) :
    Lp.compMeasurePreservingₗᵢ ℂ T hT v ∈ kroneckerSubspace T μ hT := by
  let U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap
  have hspan : ∀ w ∈ Submodule.span ℂ
      {u : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT u = c • u},
      U w ∈ kroneckerSubspace T μ hT := fun w hw ↦
    Submodule.span_induction (p := fun w _ ↦ U w ∈ kroneckerSubspace T μ hT)
      (fun u (hu : ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT u = c • u) ↦ by
        rcases hu with ⟨c, hcu⟩
        change Lp.compMeasurePreservingₗᵢ ℂ T hT u ∈ kroneckerSubspace T μ hT; rw [hcu]
        exact (kroneckerSubspace T μ hT).smul_mem c
          (mem_kroneckerSubspace_of_compMeasurePreserving_smul hT hcu))
      (by rw [map_zero]; exact (kroneckerSubspace T μ hT).zero_mem)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact (kroneckerSubspace T μ hT).add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact (kroneckerSubspace T μ hT).smul_mem c hx) hw
  have hcl : IsClosed ((kroneckerSubspace T μ hT : Set (Lp ℂ 2 μ))) := by
    rw [kroneckerSubspace_def]; exact Submodule.isClosed_topologicalClosure _
  exact closure_minimal (fun w hw ↦ hspan w hw) (hcl.preimage U.continuous) hv

/-- `(kroneckerSubspace T μ hT)ᗮ` is invariant under `Lp.compMeasurePreservingₗᵢ ℂ T hT`. -/
theorem compMeasurePreserving_mem_kroneckerSubspace_orthogonal (hT : MeasurePreserving T μ μ)
    {w : Lp ℂ 2 μ} (hw : w ∈ (kroneckerSubspace T μ hT)ᗮ) :
    Lp.compMeasurePreservingₗᵢ ℂ T hT w ∈ (kroneckerSubspace T μ hT)ᗮ := by
  rw [mem_kroneckerSubspace_orthogonal_iff_forall_inner_eq_zero] at hw ⊢; intro c φ hφ
  rcases eq_or_ne φ 0 with rfl | hφ0; · exact inner_zero_left _
  set Uᵢ : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ T hT
  have hc1 : ‖c‖ = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hφ0) <| by
    have h1 := Uᵢ.norm_map φ; rw [hφ, norm_smul] at h1; exact h1.trans (one_mul ‖φ‖).symm
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc1.symm ▸ one_ne_zero)
  calc ⟪φ, Uᵢ w⟫_ℂ = ⟪Uᵢ (c⁻¹ • φ), Uᵢ w⟫_ℂ := by
        conv_lhs => rw [show φ = Uᵢ (c⁻¹ • φ) by rw [map_smul, hφ, inv_smul_smul₀ hc0]]
    _ = ⟪c⁻¹ • φ, w⟫_ℂ := Uᵢ.inner_map_map _ _
    _ = conj c⁻¹ * ⟪φ, w⟫_ℂ := inner_smul_left _ _ _
    _ = 0 := by rw [hw c φ hφ, mul_zero]

/-- Operator commutation `U_T ∘L kroneckerProjection T μ hT = kroneckerProjection T μ hT ∘L U_T`. -/
theorem compMeasurePreserving_comp_kroneckerProjection (hT : MeasurePreserving T μ μ) :
    (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap ∘L kroneckerProjection T μ hT =
      kroneckerProjection T μ hT ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    kroneckerProjection_def]
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (compMeasurePreserving_mem_kroneckerSubspace hT (Submodule.starProjection_apply_mem _ g))
      ?_).symm
  rw [← map_sub]; exact compMeasurePreserving_mem_kroneckerSubspace_orthogonal hT
    (Submodule.sub_starProjection_mem_orthogonal g)

/-- Pointwise commutation of Koopman composition with `MeasureTheory.kroneckerProjection`. -/
@[simp] theorem compMeasurePreserving_kroneckerProjection_apply (hT : MeasurePreserving T μ μ)
    (g : Lp ℂ 2 μ) : Lp.compMeasurePreserving T hT (kroneckerProjection T μ hT g) =
      kroneckerProjection T μ hT (Lp.compMeasurePreserving T hT g) := by
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    Lp.compMeasurePreservingₗᵢ_apply] using
    DFunLike.congr_fun (compMeasurePreserving_comp_kroneckerProjection hT) g

/-- On a finite measure space, `HasDiscreteSpectrum T μ ↔ kroneckerSubspace T μ hT = ⊤`. -/
theorem hasDiscreteSpectrum_iff_kroneckerSubspace_eq_top [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) : HasDiscreteSpectrum T μ ↔ kroneckerSubspace T μ hT = ⊤ := by
  rw [hasDiscreteSpectrum_iff_of_isFiniteMeasure, kroneckerSubspace_def]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hT, h⟩⟩

/-- On a finite measure space, `HasDiscreteSpectrum T μ ↔ (kroneckerSubspace T μ hT)ᗮ = ⊥`. -/
theorem hasDiscreteSpectrum_iff_kroneckerSubspace_orthogonal_eq_bot [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) : HasDiscreteSpectrum T μ ↔ (kroneckerSubspace T μ hT)ᗮ = ⊥ := by
  rw [hasDiscreteSpectrum_iff_kroneckerSubspace_eq_top hT, Submodule.orthogonal_eq_bot_iff]
end KroneckerInvariance
/-! ### 3. Hilbert–Schmidt integral kernel operators on `Lp ℂ 2 μ` -/
section HilbertSchmidtKernel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
private lemma inner_star_star_lp (u v : Lp ℂ 2 μ) : ⟪star u, star v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply]; simp [RCLike.inner_apply, map_mul]

private noncomputable def hilbertBasisStar {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    HilbertBasis ι ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun i ↦ star (b i))
    (by classical
        have hb := orthonormal_iff_ite.mp b.orthonormal
        refine orthonormal_iff_ite (v := fun i ↦ star (b i)).mpr fun i j ↦ ?_
        rw [inner_star_star_lp, hb i j]; split_ifs <;> simp)
    (by refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
        rw [Submodule.mem_orthogonal] at hv
        have hsv : star v ∈ (Submodule.span ℂ (Set.range b))ᗮ := by
          rw [Submodule.mem_orthogonal]; intro u hu
          refine Submodule.span_induction (p := fun u _ ↦ ⟪u, star v⟫_ℂ = 0) ?_ (by simp)
            (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
            (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
          rintro _ ⟨i, rfl⟩
          have h0 := hv (star (b i)) (Submodule.subset_span ⟨i, rfl⟩)
          have h1 : ⟪star (b i), v⟫_ℂ = conj ⟪b i, star v⟫_ℂ := by
            simpa [star_star] using inner_star_star_lp (b i) (star v)
          exact (map_eq_zero (starRingEnd ℂ)).mp (h1 ▸ h0)
        rw [← Submodule.orthogonal_closure, b.dense_span, Submodule.top_orthogonal_eq_bot,
          Submodule.mem_bot] at hsv
        simpa using congrArg star hsv)

private lemma hilbertBasisStar_apply {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (i : ι) :
    hilbertBasisStar b i = star (b i) := by
  rw [hilbertBasisStar, HilbertBasis.coe_mkOfOrthogonalEqBot]

private noncomputable def hilbertSchmidtKernelForm (K : Lp ℂ 2 (μ.prod μ)) :
    Lp ℂ 2 μ →L⋆[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun u :=
        { toFun v := ⟪Lp.prodMul u (star v), K⟫_ℂ
          map_add' v₁ v₂ := by rw [star_add, Lp.prodMul_add_right, inner_add_left]
          map_smul' c v := by rw [star_smul, Lp.prodMul_smul_right, inner_smul_left]; simp }
      map_add' u₁ u₂ := by ext v; simp [Lp.prodMul_add_left, inner_add_left]
      map_smul' c u := by ext v; simp [Lp.prodMul_smul_left, inner_smul_left] }
    ‖K‖ fun u v ↦ (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (Lp.norm_prodMul_le u (star v)) (norm_nonneg K)).trans_eq
        (by rw [norm_star]; ring)

/-- **Hilbert–Schmidt integral kernel operator** `A_K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` for `K`. -/
noncomputable def hilbertSchmidtKernelOp (K : Lp ℂ 2 (μ.prod μ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  InnerProductSpace.continuousLinearMapOfBilin (hilbertSchmidtKernelForm K)

/-- Defining identity `⟪hilbertSchmidtKernelOp K u, v⟫_ℂ = ⟪Lp.prodMul u (star v), K⟫_ℂ`. -/
@[simp, grind =] theorem inner_hilbertSchmidtKernelOp (K : Lp ℂ 2 (μ.prod μ)) (u v : Lp ℂ 2 μ) :
    ⟪hilbertSchmidtKernelOp K u, v⟫_ℂ = ⟪Lp.prodMul u (star v), K⟫_ℂ := by
  simp [hilbertSchmidtKernelOp, hilbertSchmidtKernelForm]

/-- Operator-norm bound `‖hilbertSchmidtKernelOp K‖ ≤ ‖K‖`. -/
theorem norm_hilbertSchmidtKernelOp_le (K : Lp ℂ 2 (μ.prod μ)) :
    ‖hilbertSchmidtKernelOp K‖ ≤ ‖K‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun u ↦ ?_
  rw [show ‖hilbertSchmidtKernelOp K u‖ = ‖hilbertSchmidtKernelForm K u‖ by
    simp [hilbertSchmidtKernelOp, InnerProductSpace.continuousLinearMapOfBilin]]
  exact (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous₂_norm_le _ (norm_nonneg K) _) (norm_nonneg u))

/-- **Exact Hilbert–Schmidt energy identity:** `E_b(A_K) = ‖K‖ₑ ^ 2` on `[SigmaFinite μ]`. -/
theorem hilbertSchmidtEnergy_hilbertSchmidtKernelOp [SigmaFinite μ] (K : Lp ℂ 2 (μ.prod μ))
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    (hilbertSchmidtKernelOp K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 := by
  rw [(hilbertSchmidtKernelOp K).hilbertSchmidtEnergy_eq_tsum_tsum b b,
    ← (HilbertBasis.prod b (hilbertBasisStar b)).tsum_eNorm_inner_sq K, tsum_prod']
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  rw [HilbertBasis.prod_apply, hilbertBasisStar_apply, ← inner_hilbertSchmidtKernelOp K (b i) (b j),
    ← ofReal_norm, ← ofReal_norm, norm_inner_symm]

/-- **Compactness of `hilbertSchmidtKernelOp`:** `A_K` is compact for every `K ∈ L²(μ × μ)`. -/
theorem isCompactOperator_hilbertSchmidtKernelOp [SigmaFinite μ] (K : Lp ℂ 2 (μ.prod μ)) :
    IsCompactOperator (hilbertSchmidtKernelOp K) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b) ?_
  rw [hilbertSchmidtEnergy_hilbertSchmidtKernelOp K b]
  exact ENNReal.pow_ne_top (eNorm_ne_top (x := K))

/-- Injectivity at zero: `hilbertSchmidtKernelOp K = 0 ↔ K = 0`. -/
@[simp, grind =] theorem hilbertSchmidtKernelOp_eq_zero_iff [SigmaFinite μ]
    (K : Lp ℂ 2 (μ.prod μ)) : hilbertSchmidtKernelOp K = 0 ↔ K = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
    have he := hilbertSchmidtEnergy_hilbertSchmidtKernelOp K b
    rw [h, ContinuousLinearMap.hilbertSchmidtEnergy_zero, sq] at he
    exact eNorm_eq_zero.mp ((mul_eq_zero.mp he.symm).elim id id)
  · subst h; exact ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ by simp

private lemma compMeasurePreserving_prod_prodMul [SigmaFinite μ] (hT : MeasurePreserving T μ μ)
    (u v : Lp ℂ 2 μ) : Lp.compMeasurePreserving (Prod.map T T) (hT.prod hT) (Lp.prodMul u v) =
      Lp.prodMul (Lp.compMeasurePreserving T hT u) (Lp.compMeasurePreserving T hT v) := by
  apply Lp.ext
  filter_upwards [(Lp.coeFn_compMeasurePreserving (Lp.prodMul u v) (hT.prod hT)).trans
      ((hT.prod hT).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul u v)),
    Lp.coeFn_prodMul (Lp.compMeasurePreserving T hT u) (Lp.compMeasurePreserving T hT v),
    Measure.quasiMeasurePreserving_fst.tendsto_ae (Lp.coeFn_compMeasurePreserving u hT),
    Measure.quasiMeasurePreserving_snd.tendsto_ae (Lp.coeFn_compMeasurePreserving v hT)] with
    z hz1 hz2 hzu hzv
  rw [hz1, hz2, hzu, hzv]; rfl

private lemma compMeasurePreserving_star (hT : MeasurePreserving T μ μ) (v : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving T hT (star v) = star (Lp.compMeasurePreserving T hT v) := by
  apply Lp.ext
  filter_upwards [(Lp.coeFn_compMeasurePreserving (star v) hT).trans
      (hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star v)),
    (Lp.coeFn_star (Lp.compMeasurePreserving T hT v)).trans
      ((Lp.coeFn_compMeasurePreserving v hT).mono fun _ hx ↦ congrArg star hx)] with x hx1 hx2
  rw [hx1, hx2]; rfl

private lemma iterate_compMeasurePreserving_prod_prodMul_star [SigmaFinite μ]
    (hT : MeasurePreserving T μ μ) (g : Lp ℂ 2 μ) (m : ℕ) :
    (Lp.compMeasurePreservingₗᵢ ℂ (Prod.map T T) (hT.prod hT))^[m] (Lp.prodMul g (star g)) =
      Lp.prodMul ((Lp.compMeasurePreservingₗᵢ ℂ T hT)^[m] g)
        (star ((Lp.compMeasurePreservingₗᵢ ℂ T hT)^[m] g)) :=
  Nat.rec rfl (fun k ih ↦ by
    rw [iterate_succ_apply', iterate_succ_apply', ih, Lp.compMeasurePreservingₗᵢ_apply,
      compMeasurePreserving_prod_prodMul hT, Lp.compMeasurePreservingₗᵢ_apply,
      compMeasurePreserving_star]) m

private lemma tendsto_cesaro_norm_sq_inner_iterate [SigmaFinite μ]
    (hT : MeasurePreserving T μ μ) (g u : Lp ℂ 2 μ) :
    Tendsto (fun H : ℕ ↦
      (H : ℝ)⁻¹ * ∑ h ∈ range H, ‖⟪u, (Lp.compMeasurePreservingₗᵢ ℂ T hT)^[h] g⟫_ℂ‖ ^ 2)
      atTop (𝓝 (Complex.re ⟪hilbertSchmidtKernelOp
        (metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) (Lp.prodMul g (star g))) u, u⟫_ℂ)) := by
  set K := metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) (Lp.prodMul g (star g))
  have hlim := ((innerSL ℂ (Lp.prodMul u (star u))).continuous.tendsto _).comp
    (birkhoffAverage_tendsto_metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT)
      (Lp.prodMul g (star g)))
  have hre : Tendsto (fun H : ℕ ↦ Complex.re (innerSL ℂ (Lp.prodMul u (star u)) (birkhoffAverage ℂ
      (Lp.compMeasurePreservingₗᵢ ℂ (Prod.map T T) (hT.prod hT)).toContinuousLinearMap id H
      (Lp.prodMul g (star g))))) atTop (𝓝 (Complex.re ⟪hilbertSchmidtKernelOp K u, u⟫_ℂ)) := by
    rw [inner_hilbertSchmidtKernelOp]; exact (Complex.continuous_re.tendsto _).comp hlim
  refine hre.congr fun H ↦ ?_
  simp only [innerSL_apply_apply, birkhoffAverage, birkhoffSum, inner_smul_right, inner_sum,
    LinearIsometry.coe_toContinuousLinearMap, Function.id_def,
    iterate_compMeasurePreserving_prod_prodMul_star hT g, Lp.inner_prodMul, inner_star_star_lp,
    Complex.mul_conj']
  simp_rw [← Complex.ofReal_pow]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- **Symmetry of `A_K`** for `K = P_{inv(T × T)}(g ⊗ conj g)` on `[SigmaFinite μ]`. -/
theorem isSymmetric_hilbertSchmidtKernelOp_metProjection [SigmaFinite μ]
    (hT : MeasurePreserving T μ μ) (g : Lp ℂ 2 μ) :
    (hilbertSchmidtKernelOp
      (metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) (Lp.prodMul g (star g)))
        : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]; intro u
  set K := metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) (Lp.prodMul g (star g))
  have hlim := ((innerSL ℂ (Lp.prodMul u (star u))).continuous.tendsto _).comp
    (birkhoffAverage_tendsto_metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT)
      (Lp.prodMul g (star g)))
  have heq : innerSL ℂ (Lp.prodMul u (star u)) K = conj (innerSL ℂ (Lp.prodMul u (star u)) K) :=
    tendsto_nhds_unique hlim (((Complex.continuous_conj.tendsto _).comp hlim).congr fun H ↦ by
      simp only [Function.comp_apply, innerSL_apply_apply, birkhoffAverage, birkhoffSum,
        inner_smul_right, inner_sum, LinearIsometry.coe_toContinuousLinearMap, Function.id_def,
        iterate_compMeasurePreserving_prod_prodMul_star hT g, Lp.inner_prodMul, inner_star_star_lp,
        Complex.mul_conj', map_mul, map_inv₀, map_natCast, map_sum]
      exact congrArg _ (sum_congr rfl fun _ _ ↦ by rw [← Complex.ofReal_pow, Complex.conj_ofReal]))
  change conj ⟪hilbertSchmidtKernelOp K u, u⟫_ℂ = ⟪hilbertSchmidtKernelOp K u, u⟫_ℂ
  rw [inner_hilbertSchmidtKernelOp]; exact heq.symm

/-- `IsSelfAdjoint` form of `isSymmetric_hilbertSchmidtKernelOp_metProjection`. -/
theorem isSelfAdjoint_hilbertSchmidtKernelOp_metProjection [SigmaFinite μ]
    (hT : MeasurePreserving T μ μ) (g : Lp ℂ 2 μ) :
    IsSelfAdjoint (hilbertSchmidtKernelOp
      (metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) (Lp.prodMul g (star g)))) :=
  (isSymmetric_hilbertSchmidtKernelOp_metProjection hT g).isSelfAdjoint

/-- **Koopman commutation `U_T ∘L A_K = A_K ∘L U_T`** for `K = P_{inv(T × T)}(g ⊗ conj g)`. -/
theorem compMeasurePreserving_comp_hilbertSchmidtKernelOp_metProjection [SigmaFinite μ]
    (hT : MeasurePreserving T μ μ) (g : Lp ℂ 2 μ) :
    (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap ∘L
      hilbertSchmidtKernelOp
        (metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) (Lp.prodMul g (star g))) =
    hilbertSchmidtKernelOp
      (metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) (Lp.prodMul g (star g))) ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap := by
  set Uᵢ : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ T hT
  set UT : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Uᵢ.toContinuousLinearMap
  set U₂ : Lp ℂ 2 (μ.prod μ) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod μ) :=
    Lp.compMeasurePreservingₗᵢ ℂ (Prod.map T T) (hT.prod hT)
  set K := metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) (Lp.prodMul g (star g))
  set AK := hilbertSchmidtKernelOp K
  have hK_inv : U₂ K = K := by
    rw [show U₂ K = Lp.compMeasurePreserving (Prod.map T T) (hT.prod hT) K from rfl]
    exact (mem_fixedSpace_iff _ K).mp (metProjection_mem_fixedSpace (Prod.map T T) (hT.prod hT) _)
  have hadj_comp (u : Lp ℂ 2 μ) : UT.adjoint (AK (UT u)) = AK u := ext_inner_right ℂ fun v ↦ by
    rw [UT.adjoint_inner_left, inner_hilbertSchmidtKernelOp, inner_hilbertSchmidtKernelOp]
    have hprod : Lp.prodMul (UT u) (star (UT v)) = U₂ (Lp.prodMul u (star v)) := by
      simp only [UT, Uᵢ, U₂, LinearIsometry.coe_toContinuousLinearMap,
        Lp.coe_compMeasurePreservingₗᵢ]
      rw [← compMeasurePreserving_star hT v, ← compMeasurePreserving_prod_prodMul hT]
    rw [hprod]; conv_lhs => rw [← hK_inv]
    exact U₂.inner_map_map _ _
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  let bProd := HilbertBasis.prod b (hilbertBasisStar b)
  have hker_zero (w : Lp ℂ 2 μ) (hw : UT.adjoint w = 0) : AK w = 0 := ext_inner_right ℂ fun v ↦ by
    rw [inner_zero_left, inner_hilbertSchmidtKernelOp, ← hK_inv]
    refine ((U₂.toContinuousLinearMap.hasSum (bProd.hasSum_repr K)).mapL
      (innerSL ℂ (Lp.prodMul w (star v)))).unique ?_
    convert hasSum_zero using 1; ext ij
    simp only [innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap, map_smul, bProd,
      HilbertBasis.prod_apply, hilbertBasisStar_apply, U₂, Lp.coe_compMeasurePreservingₗᵢ,
      compMeasurePreserving_prod_prodMul hT, Lp.inner_prodMul]
    have hw0 : ⟪w, UT (b ij.1)⟫_ℂ = 0 := by rw [← UT.adjoint_inner_left, hw, inner_zero_left]
    simp only [UT, Uᵢ, LinearIsometry.coe_toContinuousLinearMap,
      Lp.coe_compMeasurePreservingₗᵢ] at hw0
    simp [hw0]
  have hsymm := isSymmetric_hilbertSchmidtKernelOp_metProjection hT g
  have hrange (x : Lp ℂ 2 μ) : UT (UT.adjoint (AK x)) = AK x := by
    let R : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range Uᵢ.toLinearMap
    have : CompleteSpace (⊤ : Submodule ℂ (Lp ℂ 2 μ)) :=
      IsClosed.completeSpace_coe (hs := isClosed_univ)
    have : CompleteSpace R := by
      rw [show R = Submodule.map Uᵢ.toLinearMap ⊤ from LinearMap.range_eq_map Uᵢ.toLinearMap]
      exact Uᵢ.completeSpace_map ⊤
    have hmem : AK x ∈ Rᗮᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw
      have hw_adj : UT.adjoint w = 0 := ext_inner_right ℂ fun y ↦ by
        rw [inner_zero_left, UT.adjoint_inner_left, ← inner_eq_zero_symm]
        exact hw (Uᵢ y) ⟨y, rfl⟩
      have hsymm_wx : ⟪AK w, x⟫_ℂ = ⟪w, AK x⟫_ℂ := hsymm w x
      rw [← hsymm_wx, hker_zero w hw_adj, inner_zero_left]
    rw [Submodule.orthogonal_orthogonal] at hmem; rcases hmem with ⟨z, hz⟩; rw [← hz]
    change UT (UT.adjoint (UT z)) = UT z
    rw [show UT.adjoint (UT z) = z from ext_inner_right ℂ fun y ↦ by
      rw [UT.adjoint_inner_left]; exact Uᵢ.inner_map_map z y]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]; rw [← hadj_comp u, hrange (UT u)]
end HilbertSchmidtKernel
/-! ### 4. Unconditional dynamical $U^2$ direct & inverse theorems and Kronecker TFAE -/
section U2InverseAndCharacteristic
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
private lemma toLp_prodConjObs_eq_prodMul_star {f : X → ℂ} (hf : MemLp f 2 μ) :
    (memLp_two_prodConjObs hf hf).toLp (prodConjObs f f) =
      Lp.prodMul (hf.toLp f) (star (hf.toLp f)) := by
  apply Lp.ext
  filter_upwards [(memLp_two_prodConjObs hf hf).coeFn_toLp,
    Lp.coeFn_prodMul (hf.toLp f) (star (hf.toLp f)),
    Measure.quasiMeasurePreserving_fst.tendsto_ae hf.coeFn_toLp,
    Measure.quasiMeasurePreserving_snd.tendsto_ae
      ((Lp.coeFn_star (hf.toLp f)).trans (hf.coeFn_toLp.mono fun _ hx ↦ congrArg star hx))] with
    z hz1 hz2 hzf1 hzf2
  rw [hz1, hz2, hzf1, hzf2, prodConjObs_apply]; rfl

/-- **Direct bound (`L²` generality):** `‖c‖ = 1` and `‖⟪φ, [f]⟫_ℂ‖ ≤ diagU2Seminorm T μ hT f`. -/
theorem norm_eq_one_and_norm_inner_le_diagU2Seminorm_of_memLp_two [SigmaFinite μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f 2 μ) {c : ℂ} {φ : Lp ℂ 2 μ}
    (hφ_norm : ‖φ‖ = 1) (hφ_eig : Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ) :
    ‖c‖ = 1 ∧ ‖⟪φ, hf.toLp f⟫_ℂ‖ ≤ diagU2Seminorm T μ hT f := by
  have hc_norm : ‖c‖ = 1 := by
    have hn := (Lp.compMeasurePreservingₗᵢ ℂ T hT).norm_map φ
    rwa [hφ_eig, norm_smul, hφ_norm, mul_one] at hn
  refine ⟨hc_norm, ?_⟩
  let Φ : Lp ℂ 2 (μ.prod μ) := Lp.prodMul φ (star φ)
  have hΦ_norm : ‖Φ‖ = 1 := by rw [Lp.norm_prodMul, norm_star, hφ_norm, mul_one]
  have hΦ_fix : Φ ∈ fixedSpace (𝕜 := ℂ) (E := ℂ) (p := 2) (Prod.map T T) (hT.prod hT) := by
    rw [mem_fixedSpace_iff (𝕜 := ℂ)]; dsimp only [Φ]
    rw [compMeasurePreserving_prod_prodMul hT, compMeasurePreserving_star hT,
      ← Lp.compMeasurePreservingₗᵢ_apply ℂ, hφ_eig, star_smul, Lp.prodMul_smul_left,
      Lp.prodMul_smul_right, smul_smul, RCLike.star_def, Complex.mul_conj', hc_norm,
      Complex.ofReal_one, one_pow, one_smul]
  let F : Lp ℂ 2 (μ.prod μ) := (memLp_two_prodConjObs hf hf).toLp (prodConjObs f f)
  let PF : Lp ℂ 2 (μ.prod μ) := metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) F
  have horth : ⟪Φ, F - PF⟫_ℂ = 0 :=
    (sub_metProjection_mem_orthogonal (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) F) Φ hΦ_fix
  have hsq_le : ‖⟪φ, hf.toLp f⟫_ℂ‖ ^ 2 ≤ ‖PF‖ := by
    calc ‖⟪φ, hf.toLp f⟫_ℂ‖ ^ 2
        = ‖⟪φ, hf.toLp f⟫_ℂ * conj ⟪φ, hf.toLp f⟫_ℂ‖ := by rw [norm_mul, RCLike.norm_conj, sq]
      _ = ‖⟪Φ, F⟫_ℂ‖ := by
          dsimp only [Φ, F]
          rw [toLp_prodConjObs_eq_prodMul_star hf, Lp.inner_prodMul, inner_star_star_lp]
      _ = ‖⟪Φ, PF⟫_ℂ‖ := by
          rw [show ⟪Φ, F⟫_ℂ = ⟪Φ, PF⟫_ℂ by
            calc ⟪Φ, F⟫_ℂ = ⟪Φ, PF + (F - PF)⟫_ℂ := by rw [add_sub_cancel]
              _ = ⟪Φ, PF⟫_ℂ := by rw [inner_add_right, horth, add_zero]]
      _ ≤ ‖Φ‖ * ‖PF‖ := norm_inner_le_norm Φ PF
      _ = ‖PF‖ := by rw [hΦ_norm, one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (diagU2Seminorm_nonneg hT f) ?_
  rw [diagU2Seminorm_of_memLp hT hf]
  change ‖⟪φ, hf.toLp f⟫_ℂ‖ ^ 2 ≤ (‖PF‖ ^ (1 / 2 : ℝ)) ^ (2 : ℕ)
  rw [← Real.rpow_natCast (‖PF‖ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (norm_nonneg PF)]
  norm_num; exact hsq_le

/-- **Direct bound (`L^∞` specialization):** `‖c‖ = 1` and `‖⟪φ, [f]⟫_ℂ‖ ≤ diagU2Seminorm`. -/
theorem norm_eq_one_and_norm_inner_le_diagU2Seminorm [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f ⊤ μ) {c : ℂ} {φ : Lp ℂ 2 μ}
    (hφ_norm : ‖φ‖ = 1) (hφ_eig : Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ) :
    ‖c‖ = 1 ∧ ‖⟪φ, (hf.mono_exponent le_top).toLp f⟫_ℂ‖ ≤ diagU2Seminorm T μ hT f :=
  norm_eq_one_and_norm_inner_le_diagU2Seminorm_of_memLp_two hT
    (hf.mono_exponent le_top) hφ_norm hφ_eig

private lemma exists_eigenvector_of_metProjection_ne_zero [SigmaFinite μ]
    (hT : MeasurePreserving T μ μ) {g : Lp ℂ 2 μ}
    (hne : metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) (Lp.prodMul g (star g)) ≠ 0) :
    ∃ (c : ℂ) (φ : Lp ℂ 2 μ), ‖c‖ = 1 ∧ ‖φ‖ = 1 ∧
      Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ ∧ 0 < ‖⟪φ, g⟫_ℂ‖ := by
  set K := metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) (Lp.prodMul g (star g))
  set AK := hilbertSchmidtKernelOp K
  have hAK_ne : AK ≠ 0 := (hilbertSchmidtKernelOp_eq_zero_iff K).not.mpr hne
  have hcomp := isCompactOperator_hilbertSchmidtKernelOp K
  have hsymm := isSymmetric_hilbertSchmidtKernelOp_metProjection hT g
  have hex_ev : ¬ ∀ α : ℂ, Module.End.HasEigenvalue (AK : Module.End ℂ (Lp ℂ 2 μ)) α → α = 0 :=
    (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hcomp hsymm).not.mpr hAK_ne
  push Not at hex_ev; obtain ⟨α, hα_ev, hα_ne⟩ := hex_ev
  let Eα := Module.End.eigenspace (AK : Module.End ℂ (Lp ℂ 2 μ)) α
  have : FiniteDimensional ℂ Eα := ContinuousLinearMap.finite_dimensional_eigenspace hcomp α hα_ne
  have : Nontrivial Eα :=
    Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hα_ev)
  set Uᵢ : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ T hT
  have hcomm := compMeasurePreserving_comp_hilbertSchmidtKernelOp_metProjection hT g
  have hinv_Eα : ∀ v ∈ Eα, Uᵢ.toLinearMap v ∈ Eα := fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hcv : Uᵢ (AK v) = AK (Uᵢ v) := DFunLike.congr_fun hcomm v
    change AK (Uᵢ v) = α • Uᵢ v; rw [← hcv, show AK v = α • v from hv, map_smul]
  obtain ⟨c, hc_ev⟩ := Module.End.exists_eigenvalue (Uᵢ.toLinearMap.restrict hinv_Eα)
  obtain ⟨⟨ψ, hψ_Eα⟩, hψ_eig⟩ := hc_ev.exists_hasEigenvector
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ hψ_eig.right (Subtype.ext h0)
  have hψ_U : Uᵢ ψ = c • ψ := congrArg Subtype.val hψ_eig.apply_eq_smul
  have hc_norm : ‖c‖ = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hψ_ne) <| by
    have h1 := Uᵢ.norm_map ψ; rw [hψ_U, norm_smul] at h1; exact h1.trans (one_mul ‖ψ‖).symm
  let φ : Lp ℂ 2 μ := (‖ψ‖ : ℂ)⁻¹ • ψ
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ_ne)]
  have hφ_U : Uᵢ φ = c • φ := by dsimp only [φ]; rw [map_smul, hψ_U, smul_comm]
  have hφ_AK : AK φ = α • φ := by
    dsimp only [φ]; rw [map_smul, show AK ψ = α • ψ from Module.End.mem_eigenspace_iff.mp hψ_Eα,
      smul_comm]
  have hlim := tendsto_cesaro_norm_sq_inner_iterate hT g φ
  have hiter_const (h : ℕ) : ‖⟪φ, Uᵢ^[h] g⟫_ℂ‖ ^ 2 = ‖⟪φ, g⟫_ℂ‖ ^ 2 := by
    have hU_iter : ∀ m : ℕ, Uᵢ^[m] φ = c ^ m • φ := fun m ↦
      Nat.rec (by simp) (fun k ih ↦ by rw [iterate_succ_apply', ih, map_smul, hφ_U, smul_smul,
        pow_succ, mul_comm]) m
    have hiso : ⟪Uᵢ^[h] φ, Uᵢ^[h] g⟫_ℂ = ⟪φ, g⟫_ℂ :=
      Nat.rec rfl (fun k ih ↦ by rw [iterate_succ_apply', iterate_succ_apply', Uᵢ.inner_map_map,
        ih]) h
    rw [hU_iter h, inner_smul_left] at hiso
    rw [show ‖⟪φ, Uᵢ^[h] g⟫_ℂ‖ = ‖⟪φ, g⟫_ℂ‖ by
      calc ‖⟪φ, Uᵢ^[h] g⟫_ℂ‖ = ‖conj (c ^ h)‖ * ‖⟪φ, Uᵢ^[h] g⟫_ℂ‖ := by simp [hc_norm]
        _ = ‖conj (c ^ h) * ⟪φ, Uᵢ^[h] g⟫_ℂ‖ := (norm_mul _ _).symm
        _ = ‖⟪φ, g⟫_ℂ‖ := by rw [hiso]]
  have hlim2 : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ range H, ‖⟪φ, Uᵢ^[h] g⟫_ℂ‖ ^ 2)
      atTop (𝓝 (‖⟪φ, g⟫_ℂ‖ ^ 2)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun H hH ↦ by
      dsimp only; simp_rw [hiter_const, sum_const, card_range, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]⟩)
  have hre_eq : Complex.re ⟪AK φ, φ⟫_ℂ = ‖⟪φ, g⟫_ℂ‖ ^ 2 := tendsto_nhds_unique hlim hlim2
  have hα_real : conj α = α := hsymm.conj_eigenvalue_eq_self hα_ev
  rw [show ⟪AK φ, φ⟫_ℂ = conj α by
    rw [hφ_AK, inner_smul_left, inner_self_eq_norm_sq_to_K, hφ_norm]; simp, hα_real] at hre_eq
  refine ⟨c, φ, hc_norm, hφ_norm, hφ_U, ?_⟩; by_contra! hle
  rw [le_antisymm hle (norm_nonneg _), zero_pow two_ne_zero] at hre_eq
  exact hα_ne ((Complex.conj_eq_iff_re.mp hα_real).symm.trans (by rw [hre_eq, Complex.ofReal_zero]))

/-- **Unconditional dynamical $U^2_{\mathrm{diag}}$ inverse theorem (`L²` generality).** -/
theorem exists_koopmanEigenvector_of_diagU2Seminorm_pos_memLp_two [SigmaFinite μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f 2 μ)
    (hpos : 0 < diagU2Seminorm T μ hT f) :
    ∃ (c : ℂ) (φ : Lp ℂ 2 μ), ‖c‖ = 1 ∧ ‖φ‖ = 1 ∧
      Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ ∧ 0 < ‖⟪φ, hf.toLp f⟫_ℂ‖ := by
  refine exists_eigenvector_of_metProjection_ne_zero hT fun h0 ↦ hpos.ne' ?_
  rw [diagU2Seminorm_of_memLp hT hf, toLp_prodConjObs_eq_prodMul_star hf, h0, norm_zero]; norm_num

/-- **Unconditional dynamical $U^2_{\mathrm{diag}}$ inverse theorem (`L^∞` specialization).** -/
theorem exists_koopmanEigenvector_of_diagU2Seminorm_pos [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f ⊤ μ)
    (hpos : 0 < diagU2Seminorm T μ hT f) :
    ∃ (c : ℂ) (φ : Lp ℂ 2 μ), ‖c‖ = 1 ∧ ‖φ‖ = 1 ∧
      Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ ∧
        0 < ‖⟪φ, (hf.mono_exponent le_top).toLp f⟫_ℂ‖ :=
  exists_koopmanEigenvector_of_diagU2Seminorm_pos_memLp_two hT (hf.mono_exponent le_top) hpos

/-- **Unconditional dynamical $U^2$ inverse theorem on an ergodic probability space.** -/
theorem exists_koopmanEigenvector_of_hostKraSeminorm_two_pos [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {f : X → ℂ} (hf : MemLp f ⊤ μ)
    (hpos : 0 < hostKraSeminorm T μ hT 2 f) :
    ∃ (c : ℂ) (φ : Lp ℂ 2 μ), ‖c‖ = 1 ∧ ‖φ‖ = 1 ∧
      Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ ∧
        0 < ‖⟪φ, (hf.mono_exponent le_top).toLp f⟫_ℂ‖ := by
  rw [hostKraSeminorm_two_eq_diagU2Seminorm hT hT_erg hf] at hpos
  exact exists_koopmanEigenvector_of_diagU2Seminorm_pos hT hf hpos

/-- **Exact 4-way Kronecker characterization of `diagU2Seminorm = 0` (`L²` generality).** -/
theorem diagU2Seminorm_eq_zero_tfae_memLp_two [SigmaFinite μ] (hT : MeasurePreserving T μ μ)
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    List.TFAE [diagU2Seminorm T μ hT f = 0, hf.toLp f ∈ (kroneckerSubspace T μ hT)ᗮ,
      kroneckerProjection T μ hT (hf.toLp f) = 0,
      ∀ (c : ℂ) (φ : Lp ℂ 2 μ), Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ →
        ⟪φ, hf.toLp f⟫_ℂ = 0] := by
  tfae_have 1 → 4 := fun h0 c φ hφ ↦ by
    rcases eq_or_ne φ 0 with rfl | hφ0; · exact inner_zero_left _
    let ψ : Lp ℂ 2 μ := (‖φ‖ : ℂ)⁻¹ • φ
    have hψ_norm : ‖ψ‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ0)]
    have hψ_eig : Lp.compMeasurePreservingₗᵢ ℂ T hT ψ = c • ψ := by
      dsimp only [ψ]; rw [map_smul, hφ, smul_comm]
    have hle := h0 ▸
      (norm_eq_one_and_norm_inner_le_diagU2Seminorm_of_memLp_two hT hf hψ_norm hψ_eig).2
    have hψ0 : ⟪ψ, hf.toLp f⟫_ℂ = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [show φ = (‖φ‖ : ℂ) • ψ by
      dsimp only [ψ]; rw [smul_smul, mul_inv_cancel₀
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφ0)), one_smul],
      inner_smul_left, hψ0, mul_zero]
  tfae_have 4 ↔ 2 := (mem_kroneckerSubspace_orthogonal_iff_forall_inner_eq_zero hT).symm
  tfae_have 2 ↔ 3 := (kroneckerProjection_eq_zero_iff hT).symm
  tfae_have 4 → 1 := fun hall ↦ by
    by_contra hne
    obtain ⟨c, φ, -, -, hφ_eig, hφ_pos⟩ := exists_koopmanEigenvector_of_diagU2Seminorm_pos_memLp_two
      hT hf (lt_of_le_of_ne (diagU2Seminorm_nonneg hT f) (Ne.symm hne))
    rw [hall c φ hφ_eig, norm_zero] at hφ_pos; exact lt_irrefl 0 hφ_pos
  tfae_finish

/-- **Exact 4-way Kronecker characterization of `diagU2Seminorm = 0` (`L^∞` specialization).** -/
theorem diagU2Seminorm_eq_zero_tfae [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    List.TFAE [diagU2Seminorm T μ hT f = 0,
      (hf.mono_exponent le_top).toLp f ∈ (kroneckerSubspace T μ hT)ᗮ,
      kroneckerProjection T μ hT ((hf.mono_exponent le_top).toLp f) = 0,
      ∀ (c : ℂ) (φ : Lp ℂ 2 μ), Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ →
        ⟪φ, (hf.mono_exponent le_top).toLp f⟫_ℂ = 0] :=
  diagU2Seminorm_eq_zero_tfae_memLp_two hT (hf.mono_exponent le_top)

/-- Pairwise equivalence `diagU2Seminorm T μ hT f = 0 ↔ [f] ∈ 𝒦(T, μ)ᗮ` for `f ∈ L²(μ)`. -/
theorem diagU2Seminorm_eq_zero_iff_mem_kroneckerSubspace_orthogonal_memLp_two [SigmaFinite μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f 2 μ) :
    diagU2Seminorm T μ hT f = 0 ↔ hf.toLp f ∈ (kroneckerSubspace T μ hT)ᗮ :=
  (diagU2Seminorm_eq_zero_tfae_memLp_two hT hf).out 1 2

/-- Pairwise equivalence `diagU2Seminorm T μ hT f = 0 ↔ [f] ∈ 𝒦(T, μ)ᗮ` for `f ∈ L^∞(μ)`. -/
theorem diagU2Seminorm_eq_zero_iff_mem_kroneckerSubspace_orthogonal [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    diagU2Seminorm T μ hT f = 0 ↔
      (hf.mono_exponent le_top).toLp f ∈ (kroneckerSubspace T μ hT)ᗮ :=
  (diagU2Seminorm_eq_zero_tfae hT hf).out 1 2

/-- Pairwise equivalence `diagU2Seminorm T μ hT f = 0 ↔ P_{𝒦(T, μ)}([f]) = 0` for `f ∈ L^∞(μ)`. -/
theorem diagU2Seminorm_eq_zero_iff_kroneckerProjection_eq_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    diagU2Seminorm T μ hT f = 0 ↔
      kroneckerProjection T μ hT ((hf.mono_exponent le_top).toLp f) = 0 :=
  (diagU2Seminorm_eq_zero_tfae hT hf).out 1 3

/-- Equivalence between `diagU2Seminorm T μ hT f = 0` and orthogonality to all `L²` eigenvectors. -/
theorem diagU2Seminorm_eq_zero_iff_forall_inner_eq_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    diagU2Seminorm T μ hT f = 0 ↔
      ∀ (c : ℂ) (φ : Lp ℂ 2 μ), Lp.compMeasurePreservingₗᵢ ℂ T hT φ = c • φ →
        ⟪φ, (hf.mono_exponent le_top).toLp f⟫_ℂ = 0 :=
  (diagU2Seminorm_eq_zero_tfae hT hf).out 1 4

/-- `kroneckerSubspace T μ hT` is characteristic for `diagU2Seminorm T μ hT`. -/
theorem isCharacteristicSubspace_kroneckerSubspace_diagU2Seminorm [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    IsCharacteristicSubspace (diagU2Seminorm T μ hT) (kroneckerSubspace T μ hT) :=
  fun _ hf hmem ↦ (diagU2Seminorm_eq_zero_iff_mem_kroneckerSubspace_orthogonal hT hf).mpr hmem

/-- On an ergodic probability space, `hostKraSeminorm T μ hT 2 f = 0 ↔ [f] ∈ 𝒦(T, μ)ᗮ`. -/
theorem hostKraSeminorm_two_eq_zero_iff_mem_kroneckerSubspace_orthogonal [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    hostKraSeminorm T μ hT 2 f = 0 ↔
      (hf.mono_exponent le_top).toLp f ∈ (kroneckerSubspace T μ hT)ᗮ := by
  rw [hostKraSeminorm_two_eq_diagU2Seminorm hT hT_erg hf,
    diagU2Seminorm_eq_zero_iff_mem_kroneckerSubspace_orthogonal hT hf]

/-- On an ergodic probability space, `𝒦(T, μ)` is characteristic for `hostKraSeminorm · 2`. -/
theorem isCharacteristicSubspace_kroneckerSubspace_hostKraSeminorm_two [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) :
    IsCharacteristicSubspace (hostKraSeminorm T μ hT 2) (kroneckerSubspace T μ hT) :=
  fun _ hf hmem ↦
    (hostKraSeminorm_two_eq_zero_iff_mem_kroneckerSubspace_orthogonal hT hT_erg hf).mpr hmem
end U2InverseAndCharacteristic
/-! ### 5. Linear phase decay and Furstenberg double-recurrence reduction -/
section DoubleRecurrenceAndPhaseDecay
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
/-- **Linear phase decay on `𝒦(T, μ)ᗮ`:** `N⁻¹ • ∑_{n < N} c^n • U_T^n v → 0` when `‖c‖ = 1`. -/
theorem tendsto_cesaro_phase_smul_compMeasurePreserving_zero
    (hT : MeasurePreserving T μ μ) {v : Lp ℂ 2 μ} (hv : v ∈ (kroneckerSubspace T μ hT)ᗮ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ • ∑ n ∈ range N,
      c ^ n • (Lp.compMeasurePreservingₗᵢ ℂ T hT)^[n] v) atTop (𝓝 0) := by
  set Uᵢ : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ T hT
  let V : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := c • Uᵢ.toContinuousLinearMap
  have hV_norm : ‖V‖ ≤ 1 := by rw [norm_smul, hc, one_mul]; exact Uᵢ.norm_toContinuousLinearMap_le
  have hlim := V.tendsto_birkhoffAverage_orthogonalProjection hV_norm v
  have hiter (n : ℕ) : V^[n] v = c ^ n • Uᵢ^[n] v := Nat.rec (by simp) (fun k ih ↦ by
    rw [iterate_succ_apply', iterate_succ_apply', ih, smul_apply,
      LinearIsometry.coe_toContinuousLinearMap, map_smul, smul_smul, pow_succ, mul_comm]) n
  have hproj : (V.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto v = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]; refine Submodule.orthogonal_le ?_ hv
    intro w hw; rw [LinearMap.mem_eqLocus] at hw; change c • Uᵢ w = w at hw
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)
    have hw_eig : Uᵢ w = c⁻¹ • w := by
      have hsm := congrArg (c⁻¹ • ·) hw; simpa only [inv_smul_smul₀ hc0] using hsm
    exact mem_kroneckerSubspace_of_compMeasurePreserving_smul hT hw_eig
  rw [hproj, Submodule.coe_zero] at hlim
  exact hlim.congr fun N ↦ by simp only [birkhoffAverage, birkhoffSum, Function.id_def, hiter]

/-- Norm-decay form of `tendsto_cesaro_phase_smul_compMeasurePreserving_zero`. -/
theorem tendsto_norm_cesaro_phase_smul_compMeasurePreserving_zero
    (hT : MeasurePreserving T μ μ) {v : Lp ℂ 2 μ} (hv : v ∈ (kroneckerSubspace T μ hT)ᗮ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    Tendsto (fun N : ℕ ↦ ‖(N : ℝ)⁻¹ • ∑ n ∈ range N,
      c ^ n • (Lp.compMeasurePreservingₗᵢ ℂ T hT)^[n] v‖) atTop (𝓝 0) :=
  (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_cesaro_phase_smul_compMeasurePreserving_zero hT hv hc)).congr fun _ ↦ by
      simp only [norm_smul, norm_inv, RCLike.norm_natCast]

private lemma metProjection_eq_const_integral [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {g : X → ℂ} (hg : MemLp g 2 μ) :
    metProjection (𝕜 := ℂ) T hT (hg.toLp g) = Lp.const 2 μ (∫ x, g x ∂μ) := by
  let P := metProjection (𝕜 := ℂ) T hT (hg.toLp g)
  have hP_mem := (compMeasurePreserving_eq_self_iff _ _).mp
    ((mem_fixedSpace_iff _ _).mp (metProjection_mem_fixedSpace (𝕜 := ℂ) T hT (hg.toLp g)))
  obtain ⟨c, hc⟩ := hT_erg.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable P) hP_mem
  have h1 := (sub_metProjection_mem_orthogonal (𝕜 := ℂ) T hT (hg.toLp g)) (Lp.const 2 μ (1 : ℂ))
    ((mem_fixedSpace_iff _ _).mpr ((compMeasurePreserving_eq_self_iff _ _).mpr
      ((hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ (1 : ℂ))).trans
        (Lp.coeFn_const 2 μ (1 : ℂ)).symm)))
  rw [inner_sub_right, L2.inner_def, L2.inner_def, sub_eq_zero] at h1
  have hl : ∫ x, inner ℂ (Lp.const 2 μ (1 : ℂ) x) ((hg.toLp g) x) ∂μ = ∫ x, g x ∂μ :=
    integral_congr_ae <| by
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ), hg.coeFn_toLp] with x hx1 hxg; rw [hx1, hxg]; simp
  have hae : (fun x ↦ inner ℂ (Lp.const 2 μ (1 : ℂ) x) (P x)) =ᵐ[μ] fun _ ↦ c := by
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ), hc] with x hx1 hxP; rw [hx1, hxP]; simp
  rw [show ∫ x, g x ∂μ = c by
    rw [← hl, h1, integral_congr_ae hae, integral_const, probReal_univ, one_smul]]
  exact Lp.ext (hc.trans (Lp.coeFn_const 2 μ c).symm)

private lemma tendsto_cesaro_weighted_even_lag_zero {a b : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ h, 0 ≤ a h ∧ a h ≤ M * b (2 * h))
    (hb_lim : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ m ∈ range H, b m ^ 2) atTop (𝓝 0)) :
    Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, a h) atTop (𝓝 0) := by
  have hmul2 : Tendsto (fun H : ℕ ↦ 2 * H) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k ↦ ⟨k, fun n hn ↦ by omega⟩
  have hlim_even : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, b (2 * h) ^ 2) atTop (𝓝 0) := by
    have h2 := (hb_lim.comp hmul2).const_mul 2; rw [mul_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun H ↦ mul_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg H)) (sum_nonneg fun _ _ ↦ sq_nonneg _))
      (eventually_atTop.mpr ⟨1, fun H hH ↦ ?_⟩) h2
    dsimp only [Function.comp_apply]; have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hsum_le : ∑ h ∈ Ico 1 H, b (2 * h) ^ 2 ≤ ∑ m ∈ range (2 * H), b m ^ 2 := by
      rw [← sum_image (f := fun m ↦ b m ^ 2) (fun _ _ _ _ h ↦ by omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
      rcases mem_image.mp hm with ⟨h, hh, rfl⟩; rw [mem_range]; have := mem_Ico.mp hh; omega
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hHp.le)).trans_eq
      (by push_cast; field_simp [hHp.ne'])
  have hsqrt : Tendsto (fun H : ℕ ↦ M * Real.sqrt ((H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, b (2 * h) ^ 2))
      atTop (𝓝 0) := by simpa using ((Real.continuous_sqrt.tendsto 0).comp hlim_even).const_mul M
  refine squeeze_zero' (Eventually.of_forall fun H ↦ mul_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg H)) (sum_nonneg fun h _ ↦ (ha h).1))
    (eventually_atTop.mpr ⟨1, fun H hH ↦ ?_⟩) hsqrt
  have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hcs : (∑ h ∈ Ico 1 H, b (2 * h)) ^ 2 ≤ (H : ℝ) * ∑ h ∈ Ico 1 H, b (2 * h) ^ 2 := by
    have h1 := sum_mul_sq_le_sq_mul_sq (Ico 1 H) (fun h ↦ b (2 * h)) 1
    simp only [Pi.one_apply, mul_one, one_pow, sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    refine h1.trans ?_; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le H 1))
      (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have havg_le : (H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, b (2 * h) ≤
      Real.sqrt ((H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, b (2 * h) ^ 2) :=
    Real.le_sqrt_of_sq_le <| by
      rw [mul_pow, inv_pow]
      exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))).trans_eq
        (by field_simp [hHp.ne'])
  calc (H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, a h
      ≤ (H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, M * b (2 * h) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun h _ ↦ (ha h).2) (inv_nonneg.mpr hHp.le)
    _ = M * ((H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, b (2 * h)) := by rw [← mul_sum]; ring
    _ ≤ M * Real.sqrt ((H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, b (2 * h) ^ 2) :=
        mul_le_mul_of_nonneg_left havg_le hM

/-- **Furstenberg double-recurrence reduction to `𝒦(T, μ)` (`U² = 0` form).** -/
theorem tendsto_cesaro_double_recurrence_zero_of_hostKraSeminorm_two_eq_zero
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {f₁ f₂ : X → ℂ}
    (hf₁ : MemLp f₁ ⊤ μ) (hf₂ : MemLp f₂ ⊤ μ) (hf₂_u2 : hostKraSeminorm T μ hT 2 f₂ = 0) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ • ∑ n ∈ range N,
      ((((hf₁.comp_measurePreserving (hT.iterate n)).mul
        (hf₂.comp_measurePreserving (hT.iterate (2 * n)))).mono_exponent (p := 2) le_top).toLp
          (fun x ↦ f₁ (T^[n] x) * f₂ (T^[2 * n] x)))) atTop (𝓝 (0 : Lp ℂ 2 μ)) := by
  let hfn (n : ℕ) : MemLp (fun x ↦ f₁ (T^[n] x) * f₂ (T^[2 * n] x)) 2 μ :=
    ((hf₁.comp_measurePreserving (hT.iterate n)).mul
      (hf₂.comp_measurePreserving (hT.iterate (2 * n)))).mono_exponent le_top
  let u (n : ℕ) : Lp ℂ 2 μ := (hfn n).toLp (fun x ↦ f₁ (T^[n] x) * f₂ (T^[2 * n] x))
  have hu_bdd (n : ℕ) : ‖u n‖ ≤ (eLpNorm f₁ ⊤ μ).toReal * (eLpNorm f₂ ⊤ μ).toReal := by
    have htop : MemLp (fun x ↦ f₁ (T^[n] x) * f₂ (T^[2 * n] x)) ⊤ μ :=
      (hf₁.comp_measurePreserving (hT.iterate n)).mul
        (hf₂.comp_measurePreserving (hT.iterate (2 * n)))
    have hae : ∀ᵐ x ∂μ, ‖f₁ (T^[n] x) * f₂ (T^[2 * n] x)‖ₑ ≤ eLpNorm f₁ ⊤ μ * eLpNorm f₂ ⊤ μ := by
      filter_upwards [(hT.iterate n).quasiMeasurePreserving.tendsto_ae
          (ae_le_eLpNormEssSup (f := f₁) (μ := μ)),
        (hT.iterate (2 * n)).quasiMeasurePreserving.tendsto_ae
          (ae_le_eLpNormEssSup (f := f₂) (μ := μ))] with x hx1 hx2
      rw [eLpNorm_exponent_top hf₁.aestronglyMeasurable,
        eLpNorm_exponent_top hf₂.aestronglyMeasurable]
      simpa [eNorm_mul] using mul_le_mul' hx1 hx2
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ⊤) (μ := μ) le_top
      htop.aestronglyMeasurable
    rw [measure_univ, ENNReal.one_rpow, mul_one, eLpNorm_exponent_top htop.aestronglyMeasurable]
      at hle
    rw [Lp.norm_toLp]
    simpa [ENNReal.toReal_mul] using (ENNReal.toReal_le_toReal (hfn n).eLpNorm_lt_top.ne
      (ENNReal.mul_ne_top hf₁.eLpNorm_lt_top.ne hf₂.eLpNorm_lt_top.ne)).mpr
        (hle.trans (essSup_le_of_ae_le _ hae))
  let L (h : ℕ) : ℂ := (∫ x, dynMulDeriv T h f₁ x ∂μ) * (∫ x, dynMulDeriv T (2 * h) f₂ x ∂μ)
  refine tendsto_cesaro_zero_of_cesaro_inner_tendsto (u := u) (L := L) hu_bdd ?_ ?_
  · intro h _
    have hg₁ : MemLp (fun x ↦ conj (dynMulDeriv T h f₁ x)) 2 μ :=
      ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp'
        (hf₁.dynMulDeriv hT h)).mono_exponent le_top
    have hg₂ : MemLp (dynMulDeriv T (2 * h) f₂) 2 μ :=
      (hf₂.dynMulDeriv hT (2 * h)).mono_exponent le_top
    let g₁ : Lp ℂ 2 μ := hg₁.toLp (fun x ↦ conj (dynMulDeriv T h f₁ x))
    let g₂ : Lp ℂ 2 μ := hg₂.toLp (dynMulDeriv T (2 * h) f₂)
    have hlim_met := ((innerSL ℂ g₁).continuous.tendsto _).comp
      (birkhoffAverage_tendsto_metProjection (𝕜 := ℂ) T hT g₂)
    have hlim_val : innerSL ℂ g₁ (metProjection (𝕜 := ℂ) T hT g₂) = L h := by
      rw [innerSL_apply_apply, metProjection_eq_const_integral hT hT_erg hg₂, L2.inner_def]
      have hae : (fun x ↦ inner ℂ (g₁ x) (Lp.const 2 μ (∫ y, dynMulDeriv T (2 * h) f₂ y ∂μ) x))
          =ᵐ[μ] fun x ↦ dynMulDeriv T h f₁ x * (∫ y, dynMulDeriv T (2 * h) f₂ y ∂μ) := by
        filter_upwards [hg₁.coeFn_toLp,
          Lp.coeFn_const 2 μ (∫ y, dynMulDeriv T (2 * h) f₂ y ∂μ)] with x hx1 hx2
        rw [hx1, hx2, Function.const_apply, RCLike.inner_apply, starRingEnd_self_apply, mul_comm]
      rw [integral_congr_ae hae, integral_mul_const]
    rw [← hlim_val]; refine hlim_met.congr fun N ↦ ?_
    simp only [Function.comp_apply, innerSL_apply_apply, birkhoffAverage, birkhoffSum,
      inner_smul_right, inner_sum, LinearIsometry.coe_toContinuousLinearMap,
      Lp.coe_compMeasurePreservingₗᵢ, Function.id_def]
    refine congrArg (fun z : ℂ ↦ (N : ℂ)⁻¹ • z) (sum_congr rfl fun n _ ↦ ?_)
    let Uᵢ : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ T hT
    have hv₀_mem : MemLp (fun x ↦ f₁ x * f₂ (T^[n] x)) 2 μ :=
      (hf₁.mul (hf₂.comp_measurePreserving (hT.iterate n))).mono_exponent le_top
    have hv₁_mem : MemLp (fun x ↦ f₁ (T^[h] x) * f₂ (T^[n + 2 * h] x)) 2 μ :=
      ((hf₁.comp_measurePreserving (hT.iterate h)).mul
        (hf₂.comp_measurePreserving (hT.iterate (n + 2 * h)))).mono_exponent le_top
    let v₀ : Lp ℂ 2 μ := hv₀_mem.toLp (fun x ↦ f₁ x * f₂ (T^[n] x))
    let v₁ : Lp ℂ 2 μ := hv₁_mem.toLp (fun x ↦ f₁ (T^[h] x) * f₂ (T^[n + 2 * h] x))
    have hun : u n = Uᵢ^[n] v₀ := by
      rw [show ⇑Uᵢ = ⇑(Lp.compMeasurePreserving T hT) from Lp.coe_compMeasurePreservingₗᵢ ℂ hT]
      apply Lp.ext
      filter_upwards [(hfn n).coeFn_toLp,
        (Lp.coeFn_iterate_compMeasurePreserving v₀ hT n).trans
          ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp hv₀_mem.coeFn_toLp)] with x hx1 hx2
      rw [hx1, hx2, Function.comp_apply, ← Function.iterate_add_apply, two_mul]
    have hunh : u (n + h) = Uᵢ^[n] v₁ := by
      rw [show ⇑Uᵢ = ⇑(Lp.compMeasurePreserving T hT) from Lp.coe_compMeasurePreservingₗᵢ ℂ hT]
      apply Lp.ext
      filter_upwards [(hfn (n + h)).coeFn_toLp,
        (Lp.coeFn_iterate_compMeasurePreserving v₁ hT n).trans
          ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp hv₁_mem.coeFn_toLp)] with x hx1 hx2
      rw [hx1, hx2, Function.comp_apply, show 2 * (n + h) = (n + 2 * h) + n by omega,
        show n + h = h + n by omega, Function.iterate_add_apply, Function.iterate_add_apply]
    have hiso : ⟪Uᵢ^[n] v₀, Uᵢ^[n] v₁⟫_ℂ = ⟪v₀, v₁⟫_ℂ := Nat.rec rfl
      (fun _ ih ↦ by rw [iterate_succ_apply', iterate_succ_apply', Uᵢ.inner_map_map, ih]) n
    symm; change ⟪u n, u (n + h)⟫_ℂ = ⟪g₁, (Lp.compMeasurePreserving T hT)^[n] g₂⟫_ℂ
    rw [hun, hunh, hiso, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hv₀_mem.coeFn_toLp, hv₁_mem.coeFn_toLp, hg₁.coeFn_toLp,
      (Lp.coeFn_iterate_compMeasurePreserving g₂ hT n).trans
        ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp hg₂.coeFn_toLp)] with
      x hxv₀ hxv₁ hxg₁ hxg₂
    change inner ℂ (v₀ x) (v₁ x) = inner ℂ (g₁ x) (((Lp.compMeasurePreserving T hT)^[n] g₂) x)
    rw [hxv₀, hxv₁, hxg₁, hxg₂, Function.comp_apply, RCLike.inner_apply, RCLike.inner_apply,
      dynMulDeriv_apply, dynMulDeriv_apply, show n + 2 * h = 2 * h + n by omega,
      Function.iterate_add_apply, map_mul, starRingEnd_self_apply]
    ring
  · have hf₁_bound (h : ℕ) : ‖∫ x, dynMulDeriv T h f₁ x ∂μ‖ ≤ (eLpNorm f₁ ⊤ μ).toReal ^ 2 := by
      have hae : ∀ᵐ x ∂μ, ‖dynMulDeriv T h f₁ x‖ ≤ (eLpNorm f₁ ⊤ μ).toReal ^ 2 := by
        filter_upwards [ae_le_eLpNormEssSup (f := dynMulDeriv T h f₁) (μ := μ)] with x hx
        have hx' : ‖dynMulDeriv T h f₁ x‖ₑ ≤ eLpNorm f₁ ⊤ μ ^ 2 := hx.trans
          (eLpNorm_exponent_top (hf₁.dynMulDeriv hT h).aestronglyMeasurable ▸
            eLpNorm_dynMulDeriv_top_le hT hf₁ h)
        simpa [toReal_eNorm, ENNReal.toReal_pow] using
          (ENNReal.toReal_le_toReal eNorm_ne_top (ENNReal.pow_ne_top hf₁.eLpNorm_lt_top.ne)).mpr hx'
      exact (norm_integral_le_of_norm_le_const hae).trans_eq (by rw [probReal_univ, mul_one])
    have hlim2 := tendsto_cesaro_norm_sq_integral_dynMulDeriv hT hf₂
    rw [← hostKraSeminorm_two_eq_diagU2Seminorm hT hT_erg hf₂, hf₂_u2, zero_pow (by positivity)]
      at hlim2
    exact tendsto_cesaro_weighted_even_lag_zero (sq_nonneg (eLpNorm f₁ ⊤ μ).toReal)
      (fun h ↦ ⟨norm_nonneg _, by
        dsimp only [L]; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hf₁_bound h) (norm_nonneg _)⟩) hlim2

/-- `L²`-norm form of `tendsto_cesaro_double_recurrence_zero_of_hostKraSeminorm_two_eq_zero`. -/
theorem tendsto_norm_cesaro_double_recurrence_zero_of_hostKraSeminorm_two_eq_zero
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {f₁ f₂ : X → ℂ}
    (hf₁ : MemLp f₁ ⊤ μ) (hf₂ : MemLp f₂ ⊤ μ) (hf₂_u2 : hostKraSeminorm T μ hT 2 f₂ = 0) :
    Tendsto (fun N : ℕ ↦ ‖(N : ℝ)⁻¹ • ∑ n ∈ range N,
      ((((hf₁.comp_measurePreserving (hT.iterate n)).mul
        (hf₂.comp_measurePreserving (hT.iterate (2 * n)))).mono_exponent (p := 2) le_top).toLp
          (fun x ↦ f₁ (T^[n] x) * f₂ (T^[2 * n] x)))‖) atTop (𝓝 0) :=
  (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_cesaro_double_recurrence_zero_of_hostKraSeminorm_two_eq_zero
      hT hT_erg hf₁ hf₂ hf₂_u2)).congr fun _ ↦ by
    simp only [norm_smul, norm_inv, RCLike.norm_natCast]

/-- **Furstenberg double-recurrence reduction to `𝒦(T, μ)` (`𝒦(T, μ)ᗮ` form).** -/
theorem tendsto_cesaro_double_recurrence_zero_of_mem_kroneckerSubspace_orthogonal
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {f₁ f₂ : X → ℂ}
    (hf₁ : MemLp f₁ ⊤ μ) (hf₂ : MemLp f₂ ⊤ μ)
    (hf₂_orth : (hf₂.mono_exponent le_top).toLp f₂ ∈ (kroneckerSubspace T μ hT)ᗮ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ • ∑ n ∈ range N,
      ((((hf₁.comp_measurePreserving (hT.iterate n)).mul
        (hf₂.comp_measurePreserving (hT.iterate (2 * n)))).mono_exponent (p := 2) le_top).toLp
          (fun x ↦ f₁ (T^[n] x) * f₂ (T^[2 * n] x)))) atTop (𝓝 (0 : Lp ℂ 2 μ)) :=
  tendsto_cesaro_double_recurrence_zero_of_hostKraSeminorm_two_eq_zero hT hT_erg hf₁ hf₂
    ((hostKraSeminorm_two_eq_zero_iff_mem_kroneckerSubspace_orthogonal hT hT_erg hf₂).mpr hf₂_orth)

/-- `L²`-norm form of double-recurrence vanishing for `[f₂] ∈ 𝒦(T, μ)ᗮ`. -/
theorem tendsto_norm_cesaro_double_recurrence_zero_of_mem_kroneckerSubspace_orthogonal
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {f₁ f₂ : X → ℂ}
    (hf₁ : MemLp f₁ ⊤ μ) (hf₂ : MemLp f₂ ⊤ μ)
    (hf₂_orth : (hf₂.mono_exponent le_top).toLp f₂ ∈ (kroneckerSubspace T μ hT)ᗮ) :
    Tendsto (fun N : ℕ ↦ ‖(N : ℝ)⁻¹ • ∑ n ∈ range N,
      ((((hf₁.comp_measurePreserving (hT.iterate n)).mul
        (hf₂.comp_measurePreserving (hT.iterate (2 * n)))).mono_exponent (p := 2) le_top).toLp
          (fun x ↦ f₁ (T^[n] x) * f₂ (T^[2 * n] x)))‖) atTop (𝓝 0) :=
  tendsto_norm_cesaro_double_recurrence_zero_of_hostKraSeminorm_two_eq_zero hT hT_erg hf₁ hf₂
    ((hostKraSeminorm_two_eq_zero_iff_mem_kroneckerSubspace_orthogonal hT hT_erg hf₂).mpr hf₂_orth)
end DoubleRecurrenceAndPhaseDecay
/-! ### 6. Non-vacuity and non-tautology witnesses on `ZMod 2` -/
section Witnesses
/-- **Positive `[Nontrivial]` witness for `IsCharacteristicSubspace`** on `ZMod 2`. -/
theorem exists_nontrivial_isCharacteristicSubspace :
    ∃ (μ : Measure (ZMod 2)) (hT : MeasurePreserving (· + 1) μ μ)
      (V : Submodule ℂ (Lp ℂ 2 μ)) (hfin : IsFiniteMeasure μ),
      Nontrivial (ZMod 2) ∧ IsProbabilityMeasure μ ∧ Ergodic (· + 1) μ ∧
      @IsCharacteristicSubspace _ _ μ hfin (diagU2Seminorm (· + 1) μ hT) V ∧
      @IsCharacteristicSubspace _ _ μ hfin (hostKraSeminorm (· + 1) μ hT 2) V :=
  ⟨ZMod.uniformMeasure 2, ZMod.measurePreserving_add_one 2,
    kroneckerSubspace (· + 1) (ZMod.uniformMeasure 2) (ZMod.measurePreserving_add_one 2),
    inferInstance, inferInstance, inferInstance, ZMod.ergodic_add_one 2,
    isCharacteristicSubspace_kroneckerSubspace_diagU2Seminorm _,
    isCharacteristicSubspace_kroneckerSubspace_hostKraSeminorm_two _ (ZMod.ergodic_add_one 2)⟩

/-- **Negative `[Nontrivial]` witness for `IsCharacteristicSubspace`** on `ZMod 2`. -/
theorem exists_nontrivial_not_isCharacteristicSubspace :
    ∃ (μ : Measure (ZMod 2)) (hT : MeasurePreserving (· + 1) μ μ)
      (V : Submodule ℂ (Lp ℂ 2 μ)) (hfin : IsFiniteMeasure μ),
      Nontrivial (ZMod 2) ∧ IsProbabilityMeasure μ ∧ Ergodic (· + 1) μ ∧
      ¬ @IsCharacteristicSubspace _ _ μ hfin (diagU2Seminorm (· + 1) μ hT) V ∧
      ¬ @IsCharacteristicSubspace _ _ μ hfin (hostKraSeminorm (· + 1) μ hT 2) V := by
  rcases exists_nontrivial_hostKraSeminorm_one_lt_two with
    ⟨μ, hT, f, hnt, hprob, herg, hf_top, -, _, hf_u2⟩
  have hbot : (hf_top.mono_exponent le_top).toLp f ∈ (⊥ : Submodule ℂ (Lp ℂ 2 μ))ᗮ := by
    rw [Submodule.bot_orthogonal_eq_top]; trivial
  refine ⟨μ, hT, ⊥, inferInstance, hnt, hprob, herg, fun hchar ↦ ?_, fun hchar ↦ ?_⟩
  · have h0 := hchar hf_top hbot
    rw [← hostKraSeminorm_two_eq_diagU2Seminorm hT herg hf_top, hf_u2] at h0; exact one_ne_zero h0
  · have h0 := hchar hf_top hbot; rw [hf_u2] at h0; exact one_ne_zero h0
end Witnesses
end MeasureTheory
