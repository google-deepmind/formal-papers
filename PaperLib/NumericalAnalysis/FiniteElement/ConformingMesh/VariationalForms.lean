module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Variational Forms, Unconditional Analytic Estimates, and Lax–Milgram Solvability

This module builds the global Bochner-integral variational forms and unconditional finite element
estimates on `(σ, Q)`-conforming simplicial meshes (`IsConformingMesh Ω mesh σ Q`), completing the
Layer 3 infrastructure for
:

1. **`L^2(Ω)` embeddings, divergence seminorms, and body-force pairings**: `vecFEToL2` (isometric
   into `Lp Euc[d] 2 (volume.restrict Ω)`), `divInner`, `divNormSq`, `divNorm`, unconditional
   `divNorm_le_gradNorm_of_zeroOnFrontier`, `pressureDivForm`, `vecL2ForceInner`, and
   `forceGradForm`.
2. **Discrete Temam convective form & unconditional skew-symmetry**: `convectiveForm`, exact
   boundary flux formula `convectiveForm_self_eq_boundary_sum`, non-negativity under non-negative
   Neumann outflow (`convectiveForm_self_nonneg_of_partition`), and unconditional skew-symmetry
   `convectiveForm_self_eq_zero_of_zeroOnFrontier`.
3. **Convective-gradient form & unconditional Hölder estimate**: `convectiveGradForm` and
   `abs_two_mul_convectiveGradForm_le` transporting `TauCeti.abs_w1pSkewConvectiveGradForm_le`.
4. **Boundary data forms and Neumann pressure projection**: continuous extension `extClosure`,
   `tractionForm`, `dirichletAccelForm`, surface measure `neumannSurfaceMeasure`, and the
   $L^2(\Gamma_N)$-orthogonal projection `pressureNeumannProj` onto the pressure FE trace space
   (vanishing automatically when `Γ_N = ∅`).
5. **Connectedness kernel & finite-dimensional Lax–Milgram**:
   `pressureGradNormSq_eq_zero_iff_const` (on preconnected `Ω`),
   `pressureGradNormSq_eq_zero_iff_of_mem_zeroMean`, `existsUnique_bilinear_eq_of_definite`,
   `existsUnique_zeroMeanPressure_of_annihilates_const`, and
   `existsUnique_homDirichlet_aux_velocity`.

## Main declarations

* `FiniteElement.vecFEToL2`, `FiniteElement.divInner`, `FiniteElement.divNormSq`,
  `FiniteElement.divNorm`, `FiniteElement.divNorm_le_gradNorm_of_zeroOnFrontier`,
  `FiniteElement.pressureDivForm`, `FiniteElement.vecL2ForceInner`, `FiniteElement.forceGradForm`.
* `FiniteElement.convectiveForm`, `FiniteElement.convectiveForm_self_eq_boundary_sum`,
  `FiniteElement.convectiveForm_self_nonneg_of_partition`,
  `FiniteElement.convectiveForm_self_eq_zero_of_zeroOnFrontier`.
* `FiniteElement.convectiveGradForm`, `FiniteElement.abs_two_mul_convectiveGradForm_le`.
* `FiniteElement.extClosure`, `FiniteElement.tractionForm`, `FiniteElement.dirichletAccelForm`,
  `FiniteElement.neumannSurfaceMeasure`, `FiniteElement.pressureNeumannL2`,
  `FiniteElement.normalTractionResidualL2`, `FiniteElement.pressureNeumannProj`.
* `FiniteElement.pressureGradNormSq_eq_zero_iff_const`,
  `FiniteElement.pressureGradNormSq_eq_zero_iff_of_mem_zeroMean`,
  `FiniteElement.existsUnique_bilinear_eq_of_definite`,
  `FiniteElement.existsUnique_zeroMeanPressure_of_annihilates_const`,
  `FiniteElement.existsUnique_homDirichlet_aux_velocity`.

## References

* Douglas R. Q. Pacheco, *Consistent splitting SAV schemes for finite element approximations of
  incompressible flows*, arXiv:2503.20474 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. `L^2(Ω)` Embeddings, Divergence Seminorms, and Forcing Pairings -/

section L2AndDivergenceForms

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

theorem memLp_vecFE_value (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) : MemLp (u : Euc[d] → Euc[d]) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
    hmesh.isBounded u.continuousOn_closure).mono_exponent le_top

theorem memLp_scalarFE_value (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : ConformingScalarFE hmesh k) : MemLp (q : Euc[d] → ℝ) 2 (volume.restrict Ω) :=
  memLp_lagrange_value hmesh (ConformingFE.toSubmoduleLM q)

theorem integrableOn_mul_of_memLp {f g : Euc[d] → ℝ} {s : Set Euc[d]} {μ : Measure Euc[d]}
    (hf : MemLp f 2 (μ.restrict s)) (hg : MemLp g 2 (μ.restrict s)) :
    IntegrableOn (fun x ↦ f x * g x) s μ :=
  hf.integrable_mul hg

/-- Canonical isometric linear embedding `ConformingVecFE hmesh k →ₗ[ℝ] L^2(Ω)^d`. -/
def vecFEToL2 (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    ConformingVecFE hmesh k →ₗ[ℝ] Lp Euc[d] 2 (volume.restrict Ω) where
  toFun u := (memLp_vecFE_value hmesh u).toLp u
  map_add' u₁ u₂ := by
    rw [← (memLp_vecFE_value hmesh u₁).toLp_add (memLp_vecFE_value hmesh u₂),
      MemLp.toLp_eq_toLp_iff]
    rfl
  map_smul' r u := by
    rw [RingHom.id_apply, ← (memLp_vecFE_value hmesh u).toLp_const_smul r,
      MemLp.toLp_eq_toLp_iff]
    rfl

theorem coeFn_vecFEToL2_ae (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) :
    (vecFEToL2 hmesh k u : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] u :=
  (memLp_vecFE_value hmesh u).coeFn_toLp

theorem inner_vecFEToL2 (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u v : ConformingVecFE hmesh k) :
    ⟪vecFEToL2 hmesh k u, vecFEToL2 hmesh k v⟫ = ⟪u, v⟫ := by
  rw [L2.inner_def, ConformingFE.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_vecFEToL2_ae hmesh u, coeFn_vecFEToL2_ae hmesh v] with x hu hv
  rw [hu, hv]

@[simp, grind =]
theorem norm_vecFEToL2 (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) : ‖vecFEToL2 hmesh k u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vecFEToL2]

/-- `L^2(Ω)` pairing `⟨f, v⟩ = ⟪f, vecFEToL2 hmesh k_u v⟫` for general `f ∈ L^2(Ω)^d`. -/
def vecL2ForceInner (hmesh : IsConformingMesh Ω mesh σ Q) (k_u : ℕ) :
    Lp Euc[d] 2 (volume.restrict Ω) →ₗ[ℝ] ConformingVecFE hmesh k_u →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun v ↦ ⟪f, vecFEToL2 hmesh k_u v⟫
      map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
      map_smul' := fun r v ↦ by rw [map_smul, real_inner_smul_right]; rfl }
  map_add' f₁ f₂ := by ext v; simp [inner_add_left]
  map_smul' r f := by ext v; simp [real_inner_smul_left]

theorem vecL2ForceInner_def (hmesh : IsConformingMesh Ω mesh σ Q) (k_u : ℕ)
    (f : Lp Euc[d] 2 (volume.restrict Ω)) (v : ConformingVecFE hmesh k_u) :
    vecL2ForceInner hmesh k_u f v = ⟪f, vecFEToL2 hmesh k_u v⟫ := rfl

@[simp, grind =]
theorem vecL2ForceInner_vecFEToL2 (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (u v : ConformingVecFE hmesh k_u) :
    vecL2ForceInner hmesh k_u (vecFEToL2 hmesh k_u u) v = ⟪u, v⟫ :=
  inner_vecFEToL2 hmesh u v

variable [NeZero d]

theorem memLp_vecFE_div (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) : MemLp u.div 2 (volume.restrict Ω) := by
  have hdiv : u.div = fun x ↦ ∑ c : Fin d, (u.compGrad c x).ofLp c :=
    funext (ConformingFE.div_apply u)
  rw [hdiv]
  refine memLp_finsetSum Finset.univ fun c _ ↦ ?_
  have hmc : MemLp (u.compGrad c) 2 (volume.restrict Ω) :=
    memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c))
  exact (EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hmc

/-- Bilinear `L^2(Ω)` velocity divergence inner product `∫_Ω (div_h u)(x) (div_h v)(x)`. -/
def divInner (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    ConformingVecFE hmesh k →ₗ[ℝ] ConformingVecFE hmesh k →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∫ x in Ω, u.div x * v.div x
      map_add' := fun v₁ v₂ ↦ by
        have hint : ∀ v : ConformingVecFE hmesh k,
            IntegrableOn (fun x ↦ u.div x * v.div x) Ω volume :=
          fun v ↦ integrableOn_mul_of_memLp (memLp_vecFE_div hmesh u) (memLp_vecFE_div hmesh v)
        have hpt : (fun x ↦ u.div x * (v₁ + v₂).div x) =
            fun x ↦ u.div x * v₁.div x + u.div x * v₂.div x := by
          ext x
          change u.div x * (ConformingFE.divLM (v₁ + v₂)) x = _
          rw [map_add, Pi.add_apply, mul_add]; rfl
        rw [hpt, integral_add (hint v₁) (hint v₂)]
      map_smul' := fun r v ↦ by
        have hpt : (fun x ↦ u.div x * (r • v).div x) =
            fun x ↦ r * (u.div x * v.div x) := by
          ext x
          change u.div x * (ConformingFE.divLM (r • v)) x = _
          rw [map_smul, Pi.smul_apply, smul_eq_mul, ConformingFE.divLM_apply]; ring
        simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul] }
  map_add' u₁ u₂ := by
    ext v
    have hint : ∀ u : ConformingVecFE hmesh k,
        IntegrableOn (fun x ↦ u.div x * v.div x) Ω volume :=
      fun u ↦ integrableOn_mul_of_memLp (memLp_vecFE_div hmesh u) (memLp_vecFE_div hmesh v)
    have hpt : (fun x ↦ (u₁ + u₂).div x * v.div x) =
        fun x ↦ u₁.div x * v.div x + u₂.div x * v.div x := by
      ext x
      change (ConformingFE.divLM (u₁ + u₂)) x * v.div x = _
      rw [map_add, Pi.add_apply, add_mul]; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hpt,
      integral_add (hint u₁) (hint u₂)]
  map_smul' r u := by
    ext v
    have hpt : (fun x ↦ (r • u).div x * v.div x) = fun x ↦ r * (u.div x * v.div x) := by
      ext x
      change (ConformingFE.divLM (r • u)) x * v.div x = _
      rw [map_smul, Pi.smul_apply, smul_eq_mul, ConformingFE.divLM_apply]; ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, hpt, integral_const_mul]

theorem divInner_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (u v : ConformingVecFE hmesh k) :
    divInner hmesh k u v = ∫ x in Ω, u.div x * v.div x := rfl

theorem divInner_comm (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u v : ConformingVecFE hmesh k) : divInner hmesh k u v = divInner hmesh k v u := by
  simp only [divInner_def]
  exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ mul_comm _ _

/-- Squared `L^2(Ω)` velocity divergence seminorm `divInner hmesh k u u`. -/
def divNormSq (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : ConformingVecFE hmesh k) : ℝ :=
  divInner hmesh k u u

/-- `L^2(Ω)` velocity divergence seminorm `√(divNormSq hmesh k u)`. -/
def divNorm (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : ConformingVecFE hmesh k) : ℝ :=
  Real.sqrt (divNormSq hmesh k u)

theorem divNormSq_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : ConformingVecFE hmesh k) :
    divNormSq hmesh k u = divInner hmesh k u u := rfl

theorem divNorm_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : ConformingVecFE hmesh k) :
    divNorm hmesh k u = Real.sqrt (divNormSq hmesh k u) := rfl

theorem divNormSq_nonneg (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) : 0 ≤ divNormSq hmesh k u := by
  rw [divNormSq_def, divInner_def]; exact integral_nonneg fun _ ↦ mul_self_nonneg _

theorem divNorm_nonneg (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) : 0 ≤ divNorm hmesh k u := Real.sqrt_nonneg _

@[simp, grind =]
theorem divNorm_sq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (u : ConformingVecFE hmesh k) :
    divNorm hmesh k u ^ 2 = divNormSq hmesh k u := Real.sq_sqrt (divNormSq_nonneg hmesh u)

@[simp, grind =]
theorem divNormSq_zero (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    divNormSq hmesh k 0 = 0 := by simp [divNormSq_def]

@[simp, grind =]
theorem divNorm_zero (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    divNorm hmesh k 0 = 0 := by simp [divNorm_def]

theorem divNormSq_eq_w1pVecDiv_sq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) :
    divNormSq hmesh k u = ‖TauCeti.w1pVecDiv (vecFEToW1p hmesh u)‖ ^ 2 := by
  rw [divNormSq_def, divInner_def, norm_w1pVecDiv_vecFEToW1p_sq]
  exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ (sq _).symm

theorem divNorm_eq_w1pVecDiv (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) :
    divNorm hmesh k u = ‖TauCeti.w1pVecDiv (vecFEToW1p hmesh u)‖ := by
  refine (sq_eq_sq₀ (divNorm_nonneg hmesh u) (norm_nonneg _)).1 ?_
  rw [divNorm_sq, divNormSq_eq_w1pVecDiv_sq]

/-- **Unconditional divergence bound on `[H^1_0(Ω)]^d`**: `divNorm u ≤ gradNorm u` whenever `u`
vanishes on `boundaryMeshFacets Ω mesh` (equivalently on `frontier Ω`). -/
theorem divNorm_le_gradNorm_of_zeroOnFrontier (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {u : ConformingVecFE hmesh k}
    (hu : u ∈ zeroOnFacetsVecSubmodule hmesh k (boundaryMeshFacets Ω mesh)) :
    divNorm hmesh k u ≤ gradNorm hmesh k u := by
  rw [divNorm_eq_w1pVecDiv, gradNorm_eq_w1pVecGradNorm]
  exact TauCeti.norm_w1pVecDiv_le_w1pVecGradNorm fun c ↦
    vecFEToW1p_mem_w1p0Submodule hmesh (mem_zeroOnFacetsVecSubmodule_allDirichlet_iff.mp hu) c

/-- Squared form of `divNorm_le_gradNorm_of_zeroOnFrontier`. -/
theorem divNormSq_le_gradNormSq_of_zeroOnFrontier (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {u : ConformingVecFE hmesh k}
    (hu : u ∈ zeroOnFacetsVecSubmodule hmesh k (boundaryMeshFacets Ω mesh)) :
    divNormSq hmesh k u ≤ gradNormSq hmesh k u := by
  rw [← divNorm_sq hmesh u, ← gradNorm_sq hmesh u]
  exact pow_le_pow_left₀ (divNorm_nonneg hmesh u) (divNorm_le_gradNorm_of_zeroOnFrontier hmesh hu) 2

/-- Pressure-divergence bilinear form `∫_Ω p(x) (div_h v)(x)`. -/
def pressureDivForm (hmesh : IsConformingMesh Ω mesh σ Q) (k_p k_u : ℕ) :
    ConformingScalarFE hmesh k_p →ₗ[ℝ] ConformingVecFE hmesh k_u →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun v ↦ ∫ x in Ω, p x * v.div x
      map_add' := fun v₁ v₂ ↦ by
        have hint : ∀ v : ConformingVecFE hmesh k_u,
            IntegrableOn (fun x ↦ p x * v.div x) Ω volume :=
          fun v ↦ integrableOn_mul_of_memLp (memLp_scalarFE_value hmesh p) (memLp_vecFE_div hmesh v)
        have hpt : (fun x ↦ p x * (v₁ + v₂).div x) =
            fun x ↦ p x * v₁.div x + p x * v₂.div x := by
          ext x; change p x * (ConformingFE.divLM (v₁ + v₂)) x = _
          rw [map_add, Pi.add_apply, mul_add]; rfl
        rw [hpt, integral_add (hint v₁) (hint v₂)]
      map_smul' := fun r v ↦ by
        have hpt : (fun x ↦ p x * (r • v).div x) = fun x ↦ r * (p x * v.div x) := by
          ext x; change p x * (ConformingFE.divLM (r • v)) x = _
          rw [map_smul, Pi.smul_apply, smul_eq_mul, ConformingFE.divLM_apply]; ring
        simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul] }
  map_add' p₁ p₂ := by
    ext v
    have hint : ∀ p : ConformingScalarFE hmesh k_p,
        IntegrableOn (fun x ↦ p x * v.div x) Ω volume :=
      fun p ↦ integrableOn_mul_of_memLp (memLp_scalarFE_value hmesh p) (memLp_vecFE_div hmesh v)
    have hpt : (fun x ↦ (p₁ + p₂) x * v.div x) = fun x ↦ p₁ x * v.div x + p₂ x * v.div x := by
      ext x; simp [add_mul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hpt,
      integral_add (hint p₁) (hint p₂)]
  map_smul' r p := by
    ext v
    have hpt : (fun x ↦ (r • p) x * v.div x) = fun x ↦ r * (p x * v.div x) := by
      ext x; simp only [ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, hpt, integral_const_mul]

theorem pressureDivForm_def (hmesh : IsConformingMesh Ω mesh σ Q) (k_p k_u : ℕ)
    (p : ConformingScalarFE hmesh k_p) (v : ConformingVecFE hmesh k_u) :
    pressureDivForm hmesh k_p k_u p v = ∫ x in Ω, p x * v.div x := rfl

/-- Bilinear body-force pressure-gradient pairing `∫_Ω ⟪f x, q.grad x⟫` for `f ∈ L^2(Ω)^d`. -/
def forceGradForm (hmesh : IsConformingMesh Ω mesh σ Q) (k_p : ℕ) :
    Lp Euc[d] 2 (volume.restrict Ω) →ₗ[ℝ] ConformingScalarFE hmesh k_p →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun q ↦ ∫ x in Ω, ⟪(f : Euc[d] → Euc[d]) x, q.grad x⟫
      map_add' := fun q₁ q₂ ↦ by
        have hint : ∀ q : ConformingScalarFE hmesh k_p,
            IntegrableOn (fun x ↦ ⟪(f : Euc[d] → Euc[d]) x, q.grad x⟫) Ω volume := fun q ↦
          ((Lp.memLp f).norm.integrable_mul
            (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)).norm).mono'
            ((Lp.aestronglyMeasurable f).inner
              (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)).aestronglyMeasurable)
            (.of_forall fun x ↦ norm_inner_le_norm _ _)
        have hpt : (fun x ↦ ⟪(f : Euc[d] → Euc[d]) x, (q₁ + q₂).grad x⟫) =
            fun x ↦ ⟪(f : Euc[d] → Euc[d]) x, q₁.grad x⟫ +
              ⟪(f : Euc[d] → Euc[d]) x, q₂.grad x⟫ := by
          ext x; change ⟪(f : Euc[d] → Euc[d]) x, (ConformingFE.gradLM (q₁ + q₂)) x⟫ = _
          rw [map_add, Pi.add_apply, inner_add_right]; rfl
        rw [hpt, integral_add (hint q₁) (hint q₂)]
      map_smul' := fun r q ↦ by
        have hpt : (fun x ↦ ⟪(f : Euc[d] → Euc[d]) x, (r • q).grad x⟫) =
            fun x ↦ r * ⟪(f : Euc[d] → Euc[d]) x, q.grad x⟫ := by
          ext x; change ⟪(f : Euc[d] → Euc[d]) x, (ConformingFE.gradLM (r • q)) x⟫ = _
          rw [map_smul, Pi.smul_apply, real_inner_smul_right]; rfl
        simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul] }
  map_add' f₁ f₂ := by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have hint : ∀ f : Lp Euc[d] 2 (volume.restrict Ω),
        IntegrableOn (fun x ↦ ⟪(f : Euc[d] → Euc[d]) x, q.grad x⟫) Ω volume := fun f ↦
      ((Lp.memLp f).norm.integrable_mul
        (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)).norm).mono'
        ((Lp.aestronglyMeasurable f).inner
          (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)).aestronglyMeasurable)
        (.of_forall fun x ↦ norm_inner_le_norm _ _)
    rw [← integral_add (hint f₁) (hint f₂)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
    simp only [Pi.add_apply, hx, inner_add_left]
  map_smul' r f := by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r f] with x hx
    simp only [Pi.smul_apply, hx, real_inner_smul_left]

theorem forceGradForm_def (hmesh : IsConformingMesh Ω mesh σ Q) (k_p : ℕ)
    (f : Lp Euc[d] 2 (volume.restrict Ω)) (q : ConformingScalarFE hmesh k_p) :
    forceGradForm hmesh k_p f q = ∫ x in Ω, ⟪(f : Euc[d] → Euc[d]) x, q.grad x⟫ := rfl

end L2AndDivergenceForms

/-! ### 2. Discrete Temam Convective Form and Unconditional Skew-Symmetry -/

section ConvectiveForm

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

private lemma memLp_convectiveAdv (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w u : ConformingVecFE hmesh k) (c : Fin d) :
    MemLp (fun x ↦ ⟪w x, u.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * u.coord c x)
      2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  obtain ⟨Mw, hMw⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn w.continuousOn_closure
  obtain ⟨Mu, hMu⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn
    (u.coord c).continuousOn_closure
  have h1 : MemLp (fun x ↦ ⟪w x, u.compGrad c x⟫) 2 (volume.restrict Ω) :=
    (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c))).norm.const_mul
      (max Mw 0) |>.mono'
      (w.continuousOn_closure.aestronglyMeasurable_of_subset_isCompact hmesh.isCompact_closure
        hmesh.isOpen.measurableSet subset_closure |>.inner
        (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c))).aestronglyMeasurable)
      ((ae_restrict_iff' hmesh.isOpen.measurableSet).mpr (.of_forall fun x hx ↦
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hMw x (subset_closure hx)).trans (le_max_left _ _))
            (norm_nonneg _))))
  have h2 : MemLp (fun x ↦ (1 / 2 : ℝ) * w.div x * u.coord c x) 2 (volume.restrict Ω) :=
    (memLp_vecFE_div hmesh w).norm.const_mul ((1 / 2 : ℝ) * max Mu 0) |>.mono'
      (((memLp_vecFE_div hmesh w).aestronglyMeasurable.const_mul (1 / 2 : ℝ)).mul
        ((u.coord c).continuousOn_closure.aestronglyMeasurable_of_subset_isCompact
          hmesh.isCompact_closure hmesh.isOpen.measurableSet subset_closure))
      ((ae_restrict_iff' hmesh.isOpen.measurableSet).mpr (.of_forall fun x hx ↦ by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num)]
        calc (1 / 2 : ℝ) * ‖w.div x‖ * ‖u.coord c x‖
            ≤ (1 / 2 : ℝ) * ‖w.div x‖ * max Mu 0 :=
              mul_le_mul_of_nonneg_left ((hMu x (subset_closure hx)).trans (le_max_left _ _))
                (by positivity)
          _ = (1 / 2 : ℝ) * max Mu 0 * ‖w.div x‖ := by ring))
  exact h1.add h2

private lemma integrableOn_convective (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w u v : ConformingVecFE hmesh k) :
    IntegrableOn (fun x ↦ ∑ c : Fin d,
      (⟪w x, u.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * u.coord c x) * v.coord c x) Ω volume :=
  integrable_finsetSum Finset.univ fun c _ ↦
    integrableOn_mul_of_memLp (memLp_convectiveAdv hmesh w u c)
      (memLp_scalarFE_value hmesh (v.coord c))

/-- Discrete Temam skew-symmetrized convective trilinear form
`∫_Ω ∑ c, (⟪w x, ∇_h u_c x⟫ + (1/2) (div_h w x) u_c x) v_c x`. -/
def convectiveForm (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    ConformingVecFE hmesh k →ₗ[ℝ] ConformingVecFE hmesh k →ₗ[ℝ] ConformingVecFE hmesh k →ₗ[ℝ] ℝ
    where
  toFun w :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ x in Ω, ∑ c : Fin d,
            (⟪w x, u.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * u.coord c x) * v.coord c x
          map_add' := fun v₁ v₂ ↦ by
            have hpt : (fun x ↦ ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
                  (1 / 2 : ℝ) * w.div x * u.coord c x) * (v₁ + v₂).coord c x) =
                fun x ↦ (∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
                    (1 / 2 : ℝ) * w.div x * u.coord c x) * v₁.coord c x) +
                  ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
                    (1 / 2 : ℝ) * w.div x * u.coord c x) * v₂.coord c x := by
              ext x; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              simp [mul_add]
            rw [hpt, integral_add (integrableOn_convective hmesh w u v₁)
              (integrableOn_convective hmesh w u v₂)]
          map_smul' := fun r v ↦ by
            have hpt : (fun x ↦ ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
                  (1 / 2 : ℝ) * w.div x * u.coord c x) * (r • v).coord c x) =
                fun x ↦ r * ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
                  (1 / 2 : ℝ) * w.div x * u.coord c x) * v.coord c x := by
              ext x; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              simp only [ConformingFE.coord_apply, ConformingFE.coe_smul, Pi.smul_apply,
                PiLp.smul_apply, smul_eq_mul]
              ring
            simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        have hpt : (fun x ↦ ∑ c : Fin d, (⟪w x, (u₁ + u₂).compGrad c x⟫ +
              (1 / 2 : ℝ) * w.div x * (u₁ + u₂).coord c x) * v.coord c x) =
            fun x ↦ (∑ c : Fin d, (⟪w x, u₁.compGrad c x⟫ +
                (1 / 2 : ℝ) * w.div x * u₁.coord c x) * v.coord c x) +
              ∑ c : Fin d, (⟪w x, u₂.compGrad c x⟫ +
                (1 / 2 : ℝ) * w.div x * u₂.coord c x) * v.coord c x := by
          ext x; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have h1 : (u₁ + u₂).compGrad c x = u₁.compGrad c x + u₂.compGrad c x :=
            congrFun (ConformingFE.compGradLM c |>.map_add u₁ u₂) x
          simp only [h1, inner_add_right, ConformingFE.coord_apply, ConformingFE.coe_add,
            Pi.add_apply, PiLp.add_apply]
          ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hpt,
          integral_add (integrableOn_convective hmesh w u₁ v)
            (integrableOn_convective hmesh w u₂ v)]
      map_smul' := fun r u ↦ by
        ext v
        have hpt : (fun x ↦ ∑ c : Fin d, (⟪w x, (r • u).compGrad c x⟫ +
              (1 / 2 : ℝ) * w.div x * (r • u).coord c x) * v.coord c x) =
            fun x ↦ r * ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
              (1 / 2 : ℝ) * w.div x * u.coord c x) * v.coord c x := by
          ext x; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have h1 : (r • u).compGrad c x = r • u.compGrad c x :=
            congrFun (ConformingFE.compGradLM c |>.map_smul r u) x
          simp only [h1, real_inner_smul_right, ConformingFE.coord_apply, ConformingFE.coe_smul,
            Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, hpt, integral_const_mul] }
  map_add' w₁ w₂ := by
    ext u v
    have hpt : (fun x ↦ ∑ c : Fin d, (⟪(w₁ + w₂) x, u.compGrad c x⟫ +
          (1 / 2 : ℝ) * (w₁ + w₂).div x * u.coord c x) * v.coord c x) =
        fun x ↦ (∑ c : Fin d, (⟪w₁ x, u.compGrad c x⟫ +
            (1 / 2 : ℝ) * w₁.div x * u.coord c x) * v.coord c x) +
          ∑ c : Fin d, (⟪w₂ x, u.compGrad c x⟫ +
            (1 / 2 : ℝ) * w₂.div x * u.coord c x) * v.coord c x := by
      ext x; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hdiv : (w₁ + w₂).div x = w₁.div x + w₂.div x :=
        congrFun (ConformingFE.divLM.map_add w₁ w₂) x
      simp only [ConformingFE.coe_add, Pi.add_apply, inner_add_left, hdiv]; ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hpt,
      integral_add (integrableOn_convective hmesh w₁ u v)
        (integrableOn_convective hmesh w₂ u v)]
  map_smul' r w := by
    ext u v
    have hpt : (fun x ↦ ∑ c : Fin d, (⟪(r • w) x, u.compGrad c x⟫ +
          (1 / 2 : ℝ) * (r • w).div x * u.coord c x) * v.coord c x) =
        fun x ↦ r * ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
          (1 / 2 : ℝ) * w.div x * u.coord c x) * v.coord c x := by
      ext x; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hdiv : (r • w).div x = r * w.div x := congrFun (ConformingFE.divLM.map_smul r w) x
      simp only [ConformingFE.coe_smul, Pi.smul_apply, real_inner_smul_left, hdiv]; ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, hpt, integral_const_mul]

theorem convectiveForm_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (w u v : ConformingVecFE hmesh k) :
    convectiveForm hmesh k w u v = ∫ x in Ω, ∑ c : Fin d,
      (⟪w x, u.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * u.coord c x) * v.coord c x := rfl

omit [NeZero d] in
private lemma contDiff_polyFun {k : ℕ} (p : Module.polyFunSubmodule Euc[d] k) :
    ContDiff ℝ 1 (p : Euc[d] → ℝ) :=
  (analyticOnNhd_of_mem_polyFunSubmodule p.property).contDiff.of_le (m := 1) le_top

/-- **Exact boundary flux identity for `convectiveForm`**:
`convectiveForm hmesh k w v v = (1/2) * ∑ b ∈ boundaryMeshFacets Ω mesh, ∫_{F_b} ⟪w, ν_b⟫ ‖v‖^2`.
-/
theorem convectiveForm_self_eq_boundary_sum (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w v : ConformingVecFE hmesh k) :
    convectiveForm hmesh k w v v = (1 / 2 : ℝ) * ∑ b ∈ boundaryMeshFacets Ω mesh,
      ∫ x in simplexFace b.1 b.2, ⟪w x, simplexOutwardNormal b.1 b.2⟫ * ‖v x‖ ^ 2 ∂μHE[d - 1] := by
  rw [convectiveForm_def, hmesh.setIntegral_eq_sum_closedInterior
    (integrableOn_convective hmesh w v v)]
  have hcell : ∀ T ∈ mesh,
      ∫ x in T.closedInterior, ∑ c : Fin d,
        (⟪w x, v.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * v.coord c x) * v.coord c x =
      (1 / 2 : ℝ) * ∑ i : Fin (d + 1),
        ∫ x in simplexFace T i, ⟪w x, simplexOutwardNormal T i⟫ * ‖v x‖ ^ 2 ∂μHE[d - 1] := by
    intro T hT
    let pw : Fin d → Module.polyFunSubmodule Euc[d] k := fun c ↦
      localPolyRep hT (ConformingFE.toSubmoduleLM (w.coord c))
    let pv : Fin d → Module.polyFunSubmodule Euc[d] k := fun c ↦
      localPolyRep hT (ConformingFE.toSubmoduleLM (v.coord c))
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let Φ : Euc[d] → Euc[d] := fun x ↦
      ∑ c : Fin d, ((1 / 2 : ℝ) * (∑ j : Fin d, ((pv j : Euc[d] → ℝ) x) ^ 2) *
        (pw c : Euc[d] → ℝ) x) • b c
    have hΦ_c1 : ContDiff ℝ 1 Φ := ContDiff.sum fun c _ ↦
      (((contDiff_const.mul (ContDiff.sum fun j _ ↦ (contDiff_polyFun (pv j)).pow 2)).mul
        (contDiff_polyFun (pw c)))).smul contDiff_const
    have htr : ∀ x ∈ interior T.closedInterior,
        LinearMap.trace ℝ Euc[d] (fderiv ℝ Φ x : Euc[d] →ₗ[ℝ] Euc[d]) = ∑ c : Fin d,
          (⟪w x, v.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * v.coord c x) * v.coord c x := by
      intro x hx
      have hfd_coeff : ∀ c : Fin d, HasFDerivAt
          (fun y ↦ (1 / 2 : ℝ) * (∑ j : Fin d, ((pv j : Euc[d] → ℝ) y) ^ 2) *
            (pw c : Euc[d] → ℝ) y)
          (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * (∑ j : Fin d, ((pv j : Euc[d] → ℝ) y) ^ 2) *
            (pw c : Euc[d] → ℝ) y) x) x := fun c ↦
        ((((contDiff_const.mul (ContDiff.sum fun j _ ↦ (contDiff_polyFun (pv j)).pow 2)).mul
          (contDiff_polyFun (pw c))).differentiable one_ne_zero x)).hasFDerivAt
      have hfdΦ : HasFDerivAt Φ (∑ c : Fin d,
          (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * (∑ j : Fin d, ((pv j : Euc[d] → ℝ) y) ^ 2) *
            (pw c : Euc[d] → ℝ) y) x).smulRight (b c)) x :=
        HasFDerivAt.fun_sum fun c _ ↦ (hfd_coeff c).smul_const (b c)
      rw [hfdΦ.fderiv, LinearMap.trace_eq_sum_inner _ b]
      have hterm : ∀ m : Fin d, ⟪b m, (∑ c : Fin d,
          (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * (∑ j : Fin d, ((pv j : Euc[d] → ℝ) y) ^ 2) *
            (pw c : Euc[d] → ℝ) y) x).smulRight (b c)) (b m)⟫ =
          (∑ j : Fin d, (pw m : Euc[d] → ℝ) x * (pv j : Euc[d] → ℝ) x *
            (gradient (pv j : Euc[d] → ℝ) x).ofLp m) +
          (1 / 2 : ℝ) * (gradient (pw m : Euc[d] → ℝ) x).ofLp m *
            ∑ j : Fin d, ((pv j : Euc[d] → ℝ) x) ^ 2 := fun m ↦ by
        rw [real_inner_comm, FunLike.coe_sum, Finset.sum_apply, sum_inner]
        simp_rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_left,
          orthonormal_iff_ite.mp b.orthonormal]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hsq : HasFDerivAt (fun y ↦ ∑ j : Fin d, ((pv j : Euc[d] → ℝ) y) ^ 2)
            (∑ j : Fin d, ((2 : ℝ) * (pv j : Euc[d] → ℝ) x) •
              fderiv ℝ (pv j : Euc[d] → ℝ) x) x :=
          HasFDerivAt.fun_sum fun j _ ↦ by
            have hj : HasFDerivAt (pv j : Euc[d] → ℝ) (fderiv ℝ (pv j : Euc[d] → ℝ) x) x :=
              ((contDiff_polyFun (pv j)).differentiable one_ne_zero x).hasFDerivAt
            convert hj.fun_mul hj using 1
            · funext y; exact pow_two _
            · ext z; simp [two_mul]; ring
        have hprod := (hsq.const_mul (1 / 2 : ℝ)).fun_mul
          ((contDiff_polyFun (pw m)).differentiable one_ne_zero x).hasFDerivAt
        have hgd : ∀ (φ : Euc[d] → ℝ), fderiv ℝ φ x (b m) = (gradient φ x).ofLp m := fun φ ↦ by
          dsimp only [b]
          rw [← inner_gradient_left, EuclideanSpace.basisFun_apply,
            EuclideanSpace.inner_single_right, one_mul, conj_trivial]
        rw [hprod.fderiv]
        simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, hgd]
        rw [add_comm, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
        · ring
      simp_rw [ContinuousLinearMap.coe_coe, hterm, Finset.sum_add_distrib]
      have hw_eq : ∀ m : Fin d, (pw m : Euc[d] → ℝ) x = (w x).ofLp m := fun m ↦
        (eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM (w.coord m)) (interior_subset hx)).symm
      have hv_eq : ∀ j : Fin d, (pv j : Euc[d] → ℝ) x = v.coord j x := fun j ↦
        (eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM (v.coord j)) (interior_subset hx)).symm
      have hgv_eq : ∀ j : Fin d, gradient (pv j : Euc[d] → ℝ) x = v.compGrad j x := fun j ↦
        (hmesh.piecewiseGrad_eq_of_mem_interior hT (ConformingFE.toSubmoduleLM (v.coord j)) hx).symm
      have hdiv_eq : w.div x = ∑ m : Fin d, (gradient (pw m : Euc[d] → ℝ) x).ofLp m := by
        rw [ConformingFE.div_apply]
        exact Finset.sum_congr rfl fun m _ ↦ by
          change (piecewiseGrad (ConformingFE.toSubmoduleLM (w.coord m)) x).ofLp m = _
          rw [hmesh.piecewiseGrad_eq_of_mem_interior hT (ConformingFE.toSubmoduleLM (w.coord m)) hx]
      simp_rw [hw_eq, hv_eq, hgv_eq]
      rw [Finset.sum_comm]
      have hs1 : (∑ j : Fin d, ∑ m : Fin d, (w x).ofLp m * v.coord j x * (v.compGrad j x).ofLp m) =
          ∑ c : Fin d, ⟪w x, v.compGrad c x⟫ * v.coord c x := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [PiLp.inner_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring
      have hs2 : (∑ m : Fin d, (1 / 2 : ℝ) * (gradient (pw m : Euc[d] → ℝ) x).ofLp m *
            ∑ j : Fin d, (v.coord j x) ^ 2) =
          ∑ c : Fin d, (1 / 2 : ℝ) * w.div x * v.coord c x * v.coord c x := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.mul_sum, ← hdiv_eq]
        ring
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    have hae_int : (fun x ↦ ∑ c : Fin d,
          (⟪w x, v.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * v.coord c x) * v.coord c x)
          =ᵐ[volume.restrict T.closedInterior]
        fun x ↦ LinearMap.trace ℝ Euc[d] (fderiv ℝ Φ x : Euc[d] →ₗ[ℝ] Euc[d]) := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T)]
      exact (ae_restrict_iff' isOpen_interior.measurableSet).mpr
        (.of_forall fun x hx ↦ (htr x hx).symm)
    rw [integral_congr_ae hae_int, setIntegral_simplex_closedInterior_trace_fderiv T hΦ_c1,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_simplexFace T i) fun x hx ↦ ?_
    have hsub : x ∈ T.closedInterior := hx.1
    have hΦx : Φ x = ((1 / 2 : ℝ) * ‖v x‖ ^ 2) • w x := by
      have hsqv : ∑ j : Fin d, ((pv j : Euc[d] → ℝ) x) ^ 2 = ‖v x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM (v.coord j)) hsub]; rfl
      dsimp only [Φ]
      simp_rw [hsqv]
      ext c
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [b, EuclideanSpace.basisFun_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [← eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM (w.coord c)) hsub]; rfl
    rw [hΦx, real_inner_smul_left]; ring
  rw [Finset.sum_congr rfl hcell, ← Finset.mul_sum]
  rw [sum_mesh_facets_eq_boundary_add_interior Ω mesh (fun p ↦ ∫ x in simplexFace p.1 p.2,
    ⟪w x, simplexOutwardNormal p.1 p.2⟫ * ‖v x‖ ^ 2 ∂μHE[d - 1])]
  have hF_cont : ContinuousOn (fun x ↦ ‖v x‖ ^ 2 • w x) (closure Ω) :=
    (v.continuousOn_closure.norm.pow 2).smul w.continuousOn_closure
  have hint_zero : ∑ p ∈ interiorMeshFacets Ω mesh, ∫ x in simplexFace p.1 p.2,
      ⟪w x, simplexOutwardNormal p.1 p.2⟫ * ‖v x‖ ^ 2 ∂μHE[d - 1] = 0 := by
    have h0 := hmesh.sum_interiorMeshFacets_inner_normal_eq_zero hF_cont
    rw [← h0]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) fun x _ ↦ ?_
    simp [real_inner_smul_left, mul_comm]
  rw [hint_zero, add_zero]

/-- **Unconditional non-negativity of `convectiveForm hmesh k w v v`** whenever `v` vanishes on
`Γ_D` and `w` has non-negative normal outflow on `Γ_N`. -/
theorem convectiveForm_self_nonneg_of_partition (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {w v : ConformingVecFE hmesh k} (hv : v ∈ zeroOnFacetsVecSubmodule hmesh k Γ_D)
    (hw : ∀ b ∈ Γ_N, ∀ x ∈ simplexFace b.1 b.2, 0 ≤ ⟪w x, simplexOutwardNormal b.1 b.2⟫) :
    0 ≤ convectiveForm hmesh k w v v := by
  rw [convectiveForm_self_eq_boundary_sum, hpart.sum_boundary_eq_dirichlet_add_neumann]
  have hD : ∑ b ∈ Γ_D, ∫ x in simplexFace b.1 b.2,
      ⟪w x, simplexOutwardNormal b.1 b.2⟫ * ‖v x‖ ^ 2 ∂μHE[d - 1] = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by
      rw [setIntegral_congr_fun (measurableSet_simplexFace b.1 b.2) (g := 0) fun x hx ↦ by
        simp [hv b hb x hx]]
      simp
  have hN : 0 ≤ ∑ b ∈ Γ_N, ∫ x in simplexFace b.1 b.2,
      ⟪w x, simplexOutwardNormal b.1 b.2⟫ * ‖v x‖ ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun b hb ↦ setIntegral_nonneg (measurableSet_simplexFace b.1 b.2)
      fun x hx ↦ mul_nonneg (hw b hb x hx) (sq_nonneg _)
  rw [hD, zero_add]; exact mul_nonneg (by norm_num) hN

/-- **Unconditional skew-symmetry** under `v|_{Γ_D} = 0` and zero normal outflow `⟪w, ν⟫ = 0` on
`Γ_N`. -/
theorem convectiveForm_self_eq_zero_of_outflow_zero (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {w v : ConformingVecFE hmesh k} (hv : v ∈ zeroOnFacetsVecSubmodule hmesh k Γ_D)
    (hw : ∀ b ∈ Γ_N, ∀ x ∈ simplexFace b.1 b.2, ⟪w x, simplexOutwardNormal b.1 b.2⟫ = 0) :
    convectiveForm hmesh k w v v = 0 := by
  rw [convectiveForm_self_eq_boundary_sum, hpart.sum_boundary_eq_dirichlet_add_neumann]
  have hD : ∑ b ∈ Γ_D, ∫ x in simplexFace b.1 b.2,
      ⟪w x, simplexOutwardNormal b.1 b.2⟫ * ‖v x‖ ^ 2 ∂μHE[d - 1] = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by
      rw [setIntegral_congr_fun (measurableSet_simplexFace b.1 b.2) (g := 0) fun x hx ↦ by
        simp [hv b hb x hx]]
      simp
  have hN : ∑ b ∈ Γ_N, ∫ x in simplexFace b.1 b.2,
      ⟪w x, simplexOutwardNormal b.1 b.2⟫ * ‖v x‖ ^ 2 ∂μHE[d - 1] = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by
      rw [setIntegral_congr_fun (measurableSet_simplexFace b.1 b.2) (g := 0) fun x hx ↦ by
        simp [hw b hb x hx]]
      simp
  rw [hD, hN, add_zero, mul_zero]

/-- **Unconditional homogeneous-Dirichlet skew-symmetry**: `convectiveForm hmesh k w v v = 0`
whenever `v` vanishes on `boundaryMeshFacets Ω mesh` (i.e., on `frontier Ω`). -/
theorem convectiveForm_self_eq_zero_of_zeroOnFrontier (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w : ConformingVecFE hmesh k) {v : ConformingVecFE hmesh k}
    (hv : v ∈ zeroOnFacetsVecSubmodule hmesh k (boundaryMeshFacets Ω mesh)) :
    convectiveForm hmesh k w v v = 0 :=
  convectiveForm_self_eq_zero_of_outflow_zero hmesh
    (isBoundaryFacetPartition_allDirichlet Ω mesh) hv (fun _ hb ↦ by simp at hb)

end ConvectiveForm

/-! ### 3. Convective-Gradient Form and Unconditional Hölder–Sobolev Bound -/

section ConvectiveGradForm

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

theorem integrableOn_convectiveGrad (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p : ℕ}
    (w u : ConformingVecFE hmesh k_u) (q : ConformingScalarFE hmesh k_p) :
    IntegrableOn (fun x ↦ ∑ c : Fin d,
      (⟪w x, u.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * u.coord c x) * (q.grad x).ofLp c)
      Ω volume :=
  integrable_finsetSum Finset.univ fun c _ ↦
    integrableOn_mul_of_memLp (memLp_convectiveAdv hmesh w u c)
      ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp'
        (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)))

/-- Convective pressure-gradient trilinear pairing
`∫_Ω ∑ c, (⟪w x, ∇_h u_c x⟫ + (1/2) (div_h w x) u_c x) (∇_h q x)_c`. -/
def convectiveGradForm (hmesh : IsConformingMesh Ω mesh σ Q) (k_u k_p : ℕ) :
    ConformingVecFE hmesh k_u →ₗ[ℝ] ConformingVecFE hmesh k_u →ₗ[ℝ]
      ConformingScalarFE hmesh k_p →ₗ[ℝ] ℝ where
  toFun w :=
    { toFun := fun u ↦
        { toFun := fun q ↦ ∫ x in Ω, ∑ c : Fin d,
            (⟪w x, u.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * u.coord c x) * (q.grad x).ofLp c
          map_add' := fun q₁ q₂ ↦ by
            have hpt : (fun x ↦ ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
                  (1 / 2 : ℝ) * w.div x * u.coord c x) * ((q₁ + q₂).grad x).ofLp c) =
                fun x ↦ (∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
                    (1 / 2 : ℝ) * w.div x * u.coord c x) * (q₁.grad x).ofLp c) +
                  ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
                    (1 / 2 : ℝ) * w.div x * u.coord c x) * (q₂.grad x).ofLp c := by
              ext x; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              have hg : (q₁ + q₂).grad x = q₁.grad x + q₂.grad x :=
                congrFun (ConformingFE.gradLM.map_add q₁ q₂) x
              simp only [hg, WithLp.ofLp_add, Pi.add_apply]; ring
            rw [hpt, integral_add (integrableOn_convectiveGrad hmesh w u q₁)
              (integrableOn_convectiveGrad hmesh w u q₂)]
          map_smul' := fun r q ↦ by
            have hpt : (fun x ↦ ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
                  (1 / 2 : ℝ) * w.div x * u.coord c x) * ((r • q).grad x).ofLp c) =
                fun x ↦ r * ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
                  (1 / 2 : ℝ) * w.div x * u.coord c x) * (q.grad x).ofLp c := by
              ext x; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              have hg : (r • q).grad x = r • q.grad x :=
                congrFun (ConformingFE.gradLM.map_smul r q) x
              simp only [hg, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
            simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext q
        have hpt : (fun x ↦ ∑ c : Fin d, (⟪w x, (u₁ + u₂).compGrad c x⟫ +
              (1 / 2 : ℝ) * w.div x * (u₁ + u₂).coord c x) * (q.grad x).ofLp c) =
            fun x ↦ (∑ c : Fin d, (⟪w x, u₁.compGrad c x⟫ +
                (1 / 2 : ℝ) * w.div x * u₁.coord c x) * (q.grad x).ofLp c) +
              ∑ c : Fin d, (⟪w x, u₂.compGrad c x⟫ +
                (1 / 2 : ℝ) * w.div x * u₂.coord c x) * (q.grad x).ofLp c := by
          ext x; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hg : (u₁ + u₂).compGrad c x = u₁.compGrad c x + u₂.compGrad c x :=
            congrFun (ConformingFE.compGradLM c |>.map_add u₁ u₂) x
          simp only [hg, inner_add_right, ConformingFE.coord_apply, ConformingFE.coe_add,
            Pi.add_apply, PiLp.add_apply]
          ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hpt,
          integral_add (integrableOn_convectiveGrad hmesh w u₁ q)
            (integrableOn_convectiveGrad hmesh w u₂ q)]
      map_smul' := fun r u ↦ by
        ext q
        have hpt : (fun x ↦ ∑ c : Fin d, (⟪w x, (r • u).compGrad c x⟫ +
              (1 / 2 : ℝ) * w.div x * (r • u).coord c x) * (q.grad x).ofLp c) =
            fun x ↦ r * ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
              (1 / 2 : ℝ) * w.div x * u.coord c x) * (q.grad x).ofLp c := by
          ext x; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hg : (r • u).compGrad c x = r • u.compGrad c x :=
            congrFun (ConformingFE.compGradLM c |>.map_smul r u) x
          simp only [hg, real_inner_smul_right, ConformingFE.coord_apply, ConformingFE.coe_smul,
            Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, hpt, integral_const_mul] }
  map_add' w₁ w₂ := by
    ext u q
    have hpt : (fun x ↦ ∑ c : Fin d, (⟪(w₁ + w₂) x, u.compGrad c x⟫ +
          (1 / 2 : ℝ) * (w₁ + w₂).div x * u.coord c x) * (q.grad x).ofLp c) =
        fun x ↦ (∑ c : Fin d, (⟪w₁ x, u.compGrad c x⟫ +
            (1 / 2 : ℝ) * w₁.div x * u.coord c x) * (q.grad x).ofLp c) +
          ∑ c : Fin d, (⟪w₂ x, u.compGrad c x⟫ +
            (1 / 2 : ℝ) * w₂.div x * u.coord c x) * (q.grad x).ofLp c := by
      ext x; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hdiv : (w₁ + w₂).div x = w₁.div x + w₂.div x :=
        congrFun (ConformingFE.divLM.map_add w₁ w₂) x
      simp only [ConformingFE.coe_add, Pi.add_apply, inner_add_left, hdiv]; ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hpt,
      integral_add (integrableOn_convectiveGrad hmesh w₁ u q)
        (integrableOn_convectiveGrad hmesh w₂ u q)]
  map_smul' r w := by
    ext u q
    have hpt : (fun x ↦ ∑ c : Fin d, (⟪(r • w) x, u.compGrad c x⟫ +
          (1 / 2 : ℝ) * (r • w).div x * u.coord c x) * (q.grad x).ofLp c) =
        fun x ↦ r * ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ +
          (1 / 2 : ℝ) * w.div x * u.coord c x) * (q.grad x).ofLp c := by
      ext x; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hdiv : (r • w).div x = r * w.div x := congrFun (ConformingFE.divLM.map_smul r w) x
      simp only [ConformingFE.coe_smul, Pi.smul_apply, real_inner_smul_left, hdiv]; ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, hpt, integral_const_mul]

theorem convectiveGradForm_def (hmesh : IsConformingMesh Ω mesh σ Q) (k_u k_p : ℕ)
    (w u : ConformingVecFE hmesh k_u) (q : ConformingScalarFE hmesh k_p) :
    convectiveGradForm hmesh k_u k_p w u q = ∫ x in Ω, ∑ c : Fin d,
      (⟪w x, u.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * u.coord c x) * (q.grad x).ofLp c := rfl

theorem convectiveGradForm_eq_w1pSkewConvectiveGradForm
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p : ℕ}
    (u : ConformingVecFE hmesh k_u) (q : ConformingScalarFE hmesh k_p) :
    convectiveGradForm hmesh k_u k_p u u q =
      TauCeti.w1pSkewConvectiveGradForm (vecFEToW1p hmesh u) (vecFEToLpTop hmesh u)
        (scalarFEToW1p hmesh q) := by
  rw [convectiveGradForm_def, TauCeti.w1pSkewConvectiveGradForm_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_vecFEToLpTop_ae hmesh u, w1pVecDiv_vecFEToW1p_ae hmesh u,
    gradient_scalarFEToW1p_ae hmesh q,
    Filter.eventually_all.2 fun c ↦
      gradient_scalarFEToW1p_ae hmesh (u.coord c)] with x hu hdiv hgq hgu
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hu, hdiv, hgq, vecFEToW1p_apply, hgu c]
  rfl

/-- **Unconditional convective-gradient `L^∞`–`L^2`–`L^2` Hölder bound**:
`|2 * convectiveGradForm hmesh k_u k_p u u q| ≤
  pressureGradNorm q * ‖vecFEToLpTop u‖ * (2 * gradNorm u + divNorm u)`. -/
theorem abs_two_mul_convectiveGradForm_le (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p : ℕ}
    (u : ConformingVecFE hmesh k_u) (q : ConformingScalarFE hmesh k_p) :
    |2 * convectiveGradForm hmesh k_u k_p u u q| ≤
      pressureGradNorm hmesh k_p q * ‖vecFEToLpTop hmesh u‖ *
        (2 * gradNorm hmesh k_u u + divNorm hmesh k_u u) := by
  have hbase := TauCeti.abs_w1pSkewConvectiveGradForm_le (vecFEToW1p hmesh u)
    (vecFEToLpTop hmesh u) (scalarFEToW1p hmesh q)
  rw [← convectiveGradForm_eq_w1pSkewConvectiveGradForm] at hbase
  have hp : ‖TauCeti.W1p.gradient (scalarFEToW1p hmesh q)‖ = pressureGradNorm hmesh k_p q := by
    refine (sq_eq_sq₀ (norm_nonneg _) (pressureGradNorm_nonneg hmesh q)).1 ?_
    rw [pressureGradNorm_sq, pressureGradNormSq_eq_w1p]
  rw [hp, ← gradNorm_eq_w1pVecGradNorm, ← divNorm_eq_w1pVecDiv] at hbase
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * |convectiveGradForm hmesh k_u k_p u u q|
      ≤ 2 * (‖vecFEToLpTop hmesh u‖ * pressureGradNorm hmesh k_p q *
          (gradNorm hmesh k_u u + (1 / 2 : ℝ) * divNorm hmesh k_u u)) :=
        mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ = pressureGradNorm hmesh k_p q * ‖vecFEToLpTop hmesh u‖ *
          (2 * gradNorm hmesh k_u u + divNorm hmesh k_u u) := by ring

end ConvectiveGradForm

/-! ### 4. Boundary Data Forms and Neumann Pressure Projection -/

section BoundaryDataAndProjection

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Extension by zero outside `closure Ω` for continuous boundary data `g : C(closure Ω, Euc[d])`.
-/
def extClosure (Ω : Set Euc[d]) (g : C(closure Ω, Euc[d])) (x : Euc[d]) : Euc[d] :=
  @dite Euc[d] (x ∈ closure Ω) (Classical.dec _) (fun hx ↦ g ⟨x, hx⟩) (fun _ ↦ 0)

@[simp, grind =]
theorem extClosure_of_mem {g : C(closure Ω, Euc[d])} {x : Euc[d]} (hx : x ∈ closure Ω) :
    extClosure Ω g x = g ⟨x, hx⟩ := by
  rw [extClosure]; exact dite_eq_left hx

@[simp, grind =]
theorem extClosure_of_notMem {g : C(closure Ω, Euc[d])} {x : Euc[d]} (hx : x ∉ closure Ω) :
    extClosure Ω g x = 0 := by
  rw [extClosure]; exact dite_eq_right hx

@[simp, grind =]
theorem extClosure_zero (x : Euc[d]) : extClosure Ω 0 x = 0 := by
  by_cases hx : x ∈ closure Ω <;> simp [hx]

@[simp, grind =]
theorem extClosure_add (g₁ g₂ : C(closure Ω, Euc[d])) (x : Euc[d]) :
    extClosure Ω (g₁ + g₂) x = extClosure Ω g₁ x + extClosure Ω g₂ x := by
  by_cases hx : x ∈ closure Ω <;> simp [hx]

@[simp, grind =]
theorem extClosure_smul (r : ℝ) (g : C(closure Ω, Euc[d])) (x : Euc[d]) :
    extClosure Ω (r • g) x = r • extClosure Ω g x := by
  by_cases hx : x ∈ closure Ω <;> simp [hx]

theorem continuousOn_extClosure (g : C(closure Ω, Euc[d])) :
    ContinuousOn (extClosure Ω g) (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact g.continuous.congr fun x ↦ (extClosure_of_mem x.property).symm

/-- Union of all Neumann facets in `Γ_N`. -/
def neumannFacetSet (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) : Set Euc[d] :=
  ⋃ b ∈ Γ_N, simplexFace b.1 b.2

@[simp, grind =]
theorem neumannFacetSet_empty : neumannFacetSet (d := d) ∅ = ∅ := by
  simp [neumannFacetSet]

/-- Surface Hausdorff measure `μHE[d - 1]` restricted to `neumannFacetSet Γ_N`. -/
def neumannSurfaceMeasure (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) : Measure Euc[d] :=
  (μHE[d - 1]).restrict (neumannFacetSet Γ_N)

@[simp, grind =]
theorem neumannSurfaceMeasure_empty : neumannSurfaceMeasure (d := d) ∅ = 0 := by
  simp [neumannSurfaceMeasure]

theorem neumannSurfaceMeasure_empty_eq_subsingleton :
    Subsingleton (Lp ℝ 2 (neumannSurfaceMeasure (d := d) ∅)) :=
  ⟨fun _ _ ↦ Lp.ext (by
    simp only [neumannSurfaceMeasure_empty, ae_zero, Filter.EventuallyEq]
    exact Filter.eventually_bot)⟩

variable [NeZero d]

private lemma integrableOn_boundaryFacet_continuousOn
    {b : MeshSimplex[d] × Fin (d + 1)} (hb : b ∈ boundaryMeshFacets Ω mesh) {f : Euc[d] → ℝ}
    (hf : ContinuousOn f (closure Ω)) :
    IntegrableOn f (simplexFace b.1 b.2) μHE[d - 1] := by
  have hsub : simplexFace b.1 b.2 ⊆ closure Ω :=
    (mem_boundaryMeshFacets_iff.mp hb).2.trans frontier_subset_closure
  have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace b.1 b.2)) :=
    ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top b.1 b.2]⟩
  obtain ⟨M, hM⟩ := (isCompact_simplexFace b.1 b.2).exists_bound_of_continuousOn (hf.mono hsub)
  exact (memLp_top_of_bound ((hf.mono hsub).aestronglyMeasurable_of_subset_isCompact
    (isCompact_simplexFace b.1 b.2) (measurableSet_simplexFace b.1 b.2) Subset.rfl) M
    ((ae_restrict_iff' (measurableSet_simplexFace b.1 b.2)).mpr (.of_forall hM))).integrable le_top

/-- Neumann boundary traction bilinear form `∑ b ∈ Γ_N, ∫_{F_b} ⟪t_bc, v⟫ dH^{d-1}`. -/
def tractionForm (_hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    (k_u : ℕ) :
    C(closure Ω, Euc[d]) →ₗ[ℝ] ConformingVecFE _hmesh k_u →ₗ[ℝ] ℝ where
  toFun t_bc :=
    { toFun := fun v ↦ ∑ b ∈ Γ_N,
        ∫ x in simplexFace b.1 b.2, ⟪extClosure Ω t_bc x, v x⟫ ∂μHE[d - 1]
      map_add' := fun v₁ v₂ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hint : ∀ v : ConformingVecFE _hmesh k_u,
            IntegrableOn (fun x ↦ ⟪extClosure Ω t_bc x, v x⟫) (simplexFace b.1 b.2) μHE[d - 1] :=
          fun v ↦ integrableOn_boundaryFacet_continuousOn (hΓ hb)
            ((continuousOn_extClosure t_bc).inner v.continuousOn_closure)
        simp_rw [ConformingFE.coe_add, Pi.add_apply, inner_add_right]
        exact integral_add (hint v₁) (hint v₂)
      map_smul' := fun r v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp_rw [ConformingFE.coe_smul, Pi.smul_apply, real_inner_smul_right, integral_const_mul] }
  map_add' t₁ t₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, extClosure_add,
      inner_add_left]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hint : ∀ t : C(closure Ω, Euc[d]),
        IntegrableOn (fun x ↦ ⟪extClosure Ω t x, v x⟫) (simplexFace b.1 b.2) μHE[d - 1] :=
      fun t ↦ integrableOn_boundaryFacet_continuousOn (hΓ hb)
        ((continuousOn_extClosure t).inner v.continuousOn_closure)
    exact integral_add (hint t₁) (hint t₂)
  map_smul' r t_bc := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, extClosure_smul, real_inner_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [integral_const_mul]

theorem tractionForm_def (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    (k_u : ℕ) (t_bc : C(closure Ω, Euc[d])) (v : ConformingVecFE hmesh k_u) :
    tractionForm hmesh Γ_N hΓ k_u t_bc v = ∑ b ∈ Γ_N,
      ∫ x in simplexFace b.1 b.2, ⟪extClosure Ω t_bc x, v x⟫ ∂μHE[d - 1] := rfl

@[simp, grind =]
theorem tractionForm_empty (hmesh : IsConformingMesh Ω mesh σ Q) (k_u : ℕ)
    (t_bc : C(closure Ω, Euc[d])) (v : ConformingVecFE hmesh k_u) :
    tractionForm hmesh ∅ (Finset.empty_subset _) k_u t_bc v = 0 := by
  simp [tractionForm_def]

/-- Dirichlet boundary normal-acceleration pairing
`∑ b ∈ Γ_D, ∫_{F_b} ⟪ν_b, gDot x⟫ q x dH^{d-1}`. -/
def dirichletAccelForm (_hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ : Γ_D ⊆ boundaryMeshFacets Ω mesh)
    (k_p : ℕ) :
    C(closure Ω, Euc[d]) →ₗ[ℝ] ConformingScalarFE _hmesh k_p →ₗ[ℝ] ℝ where
  toFun gDot :=
    { toFun := fun q ↦ ∑ b ∈ Γ_D,
        ∫ x in simplexFace b.1 b.2,
          ⟪simplexOutwardNormal b.1 b.2, extClosure Ω gDot x⟫ * q x ∂μHE[d - 1]
      map_add' := fun q₁ q₂ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hint : ∀ q : ConformingScalarFE _hmesh k_p, IntegrableOn
            (fun x ↦ ⟪simplexOutwardNormal b.1 b.2, extClosure Ω gDot x⟫ * q x)
            (simplexFace b.1 b.2) μHE[d - 1] := fun q ↦
          integrableOn_boundaryFacet_continuousOn (hΓ hb)
            ((continuousOn_const.inner (continuousOn_extClosure gDot)).mul q.continuousOn_closure)
        simp_rw [ConformingFE.coe_add, Pi.add_apply, mul_add]
        exact integral_add (hint q₁) (hint q₂)
      map_smul' := fun r q ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hpt : (fun x ↦ ⟪simplexOutwardNormal b.1 b.2, extClosure Ω gDot x⟫ * (r * q x)) =
            fun x ↦ r * (⟪simplexOutwardNormal b.1 b.2, extClosure Ω gDot x⟫ * q x) := by
          ext x; ring
        rw [hpt, integral_const_mul] }
  map_add' g₁ g₂ := by
    ext q; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, extClosure_add,
      inner_add_right, add_mul]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hint : ∀ g : C(closure Ω, Euc[d]), IntegrableOn
        (fun x ↦ ⟪simplexOutwardNormal b.1 b.2, extClosure Ω g x⟫ * q x)
        (simplexFace b.1 b.2) μHE[d - 1] := fun g ↦
      integrableOn_boundaryFacet_continuousOn (hΓ hb)
        ((continuousOn_const.inner (continuousOn_extClosure g)).mul q.continuousOn_closure)
    exact integral_add (hint g₁) (hint g₂)
  map_smul' r gDot := by
    ext q; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, extClosure_smul, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hpt : (fun x ↦ (r * ⟪simplexOutwardNormal b.1 b.2, extClosure Ω gDot x⟫) * q x) =
        fun x ↦ r * (⟪simplexOutwardNormal b.1 b.2, extClosure Ω gDot x⟫ * q x) := by
      ext x; ring
    rw [hpt, integral_const_mul]

theorem dirichletAccelForm_def (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ : Γ_D ⊆ boundaryMeshFacets Ω mesh)
    (k_p : ℕ) (gDot : C(closure Ω, Euc[d])) (q : ConformingScalarFE hmesh k_p) :
    dirichletAccelForm hmesh Γ_D hΓ k_p gDot q = ∑ b ∈ Γ_D,
      ∫ x in simplexFace b.1 b.2,
        ⟪simplexOutwardNormal b.1 b.2, extClosure Ω gDot x⟫ * q x ∂μHE[d - 1] := rfl

theorem isFiniteMeasure_neumannSurface (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) :
    IsFiniteMeasure ((μHE[d - 1]).restrict (neumannFacetSet Γ_N)) := by
  refine ⟨?_⟩
  rw [neumannFacetSet, Measure.restrict_apply_univ]
  calc μHE[d - 1] (⋃ b ∈ Γ_N, simplexFace b.1 b.2)
      ≤ ∑ b ∈ Γ_N, μHE[d - 1] (simplexFace b.1 b.2) := measure_biUnion_finset_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun b _ ↦
      euclideanHausdorffMeasure_simplexFace_lt_top b.1 b.2

instance instIsFiniteMeasureNeumannSurface (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) :
    IsFiniteMeasure (neumannSurfaceMeasure Γ_N) :=
  isFiniteMeasure_neumannSurface Γ_N

theorem memLp_scalar_neumannSurface (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ_N : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    {k : ℕ} (q : ConformingScalarFE hmesh k) :
    MemLp (q : Euc[d] → ℝ) 2 (neumannSurfaceMeasure Γ_N) := by
  have : IsFiniteMeasure ((μHE[d - 1]).restrict (neumannFacetSet Γ_N)) :=
    isFiniteMeasure_neumannSurface Γ_N
  obtain ⟨M, hM⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn q.continuousOn_closure
  have hsub : neumannFacetSet Γ_N ⊆ closure Ω :=
    iUnion₂_subset fun b hb ↦
      (mem_boundaryMeshFacets_iff.mp (hΓ_N hb)).2.trans frontier_subset_closure
  have hmeas : MeasurableSet (neumannFacetSet Γ_N) :=
    MeasurableSet.biUnion Γ_N.countable_toSet fun b _ ↦ measurableSet_simplexFace b.1 b.2
  have hcp : IsCompact (neumannFacetSet Γ_N) :=
    Γ_N.finite_toSet.isCompact_biUnion fun b _ ↦ isCompact_simplexFace b.1 b.2
  have haes : AEStronglyMeasurable (q : Euc[d] → ℝ) (neumannSurfaceMeasure Γ_N) :=
    (q.continuousOn_closure.mono hsub).aestronglyMeasurable_of_subset_isCompact
      hcp hmeas Subset.rfl
  refine (memLp_top_of_bound haes (max M 0) ?_).mono_exponent le_top
  exact (ae_restrict_iff' hmeas).mpr (.of_forall fun x hx ↦
    (hM x (hsub hx)).trans (le_max_left _ _))

/-- Boundary pressure trace map `q ↦ q|_{Γ_N} ∈ L^2(Γ_N)`. -/
def pressureNeumannL2 (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ_N : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    (k_p : ℕ) : ConformingScalarFE hmesh k_p →ₗ[ℝ] Lp ℝ 2 (neumannSurfaceMeasure Γ_N) where
  toFun q := (memLp_scalar_neumannSurface hmesh Γ_N hΓ_N q).toLp q
  map_add' q₁ q₂ := by
    rw [← (memLp_scalar_neumannSurface hmesh Γ_N hΓ_N q₁).toLp_add
      (memLp_scalar_neumannSurface hmesh Γ_N hΓ_N q₂), MemLp.toLp_eq_toLp_iff]; rfl
  map_smul' r q := by
    rw [RingHom.id_apply, ← (memLp_scalar_neumannSurface hmesh Γ_N hΓ_N q).toLp_const_smul r,
      MemLp.toLp_eq_toLp_iff]; rfl

theorem coeFn_pressureNeumannL2_ae (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} (hΓ_N : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    {k_p : ℕ} (q : ConformingScalarFE hmesh k_p) :
    (pressureNeumannL2 hmesh Γ_N hΓ_N k_p q : Euc[d] → ℝ) =ᵐ[neumannSurfaceMeasure Γ_N] q :=
  (memLp_scalar_neumannSurface hmesh Γ_N hΓ_N q).coeFn_toLp

/-- Finite-dimensional `L^2(Γ_N)` subspace spanned by pressure FE traces. -/
def neumannPressureTraceSubmodule (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ_N : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    (k_p : ℕ) : Submodule ℝ (Lp ℝ 2 (neumannSurfaceMeasure Γ_N)) :=
  LinearMap.range (pressureNeumannL2 hmesh Γ_N hΓ_N k_p)

instance instCompleteNeumannPressureTrace (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ_N : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    (k_p : ℕ) : CompleteSpace (neumannPressureTraceSubmodule hmesh Γ_N hΓ_N k_p) := by
  have : FiniteDimensional ℝ (neumannPressureTraceSubmodule hmesh Γ_N hΓ_N k_p) :=
    LinearMap.finiteDimensional_range _
  exact FiniteDimensional.completeSpace ℝ _

/-- Facet integrand `ν ∇ u : (n ⊗ n) - t_bc · n` on a Neumann boundary facet `b ∈ Γ_N`. -/
def normalTractionFacetFun (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} (hΓ_N : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    {k_u : ℕ} (ν : ℝ) (u : ConformingVecFE hmesh k_u) (t_bc : C(closure Ω, Euc[d]))
    (b : {b // b ∈ Γ_N}) (x : Euc[d]) : ℝ :=
  let hT := (mem_boundaryMeshFacets_iff.mp (hΓ_N b.property)).1
  let νb := simplexOutwardNormal b.val.1 b.val.2
  ν * ∑ c : Fin d, ∑ l : Fin d,
      (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) : Euc[d] → ℝ) x).ofLp l *
        νb.ofLp l * νb.ofLp c -
    ⟪extClosure Ω t_bc x, νb⟫

theorem memLp_normalTractionResidual (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ_N : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    {k_u : ℕ} (ν : ℝ) (u : ConformingVecFE hmesh k_u) (t_bc : C(closure Ω, Euc[d])) :
    MemLp (fun x ↦ ∑ b ∈ Γ_N.attach, (simplexFace b.val.1 b.val.2).indicator
        (normalTractionFacetFun hmesh hΓ_N ν u t_bc b) x)
      2 (neumannSurfaceMeasure Γ_N) := by
  have : IsFiniteMeasure ((μHE[d - 1]).restrict (neumannFacetSet Γ_N)) :=
    isFiniteMeasure_neumannSurface Γ_N
  refine memLp_finsetSum Γ_N.attach fun b _ ↦ ?_
  let hT := (mem_boundaryMeshFacets_iff.mp (hΓ_N b.property)).1
  have hf_cont : ContinuousOn (normalTractionFacetFun hmesh hΓ_N ν u t_bc b)
      (simplexFace b.val.1 b.val.2) := by
    have hsub : simplexFace b.val.1 b.val.2 ⊆ closure Ω :=
      (mem_boundaryMeshFacets_iff.mp (hΓ_N b.property)).2.trans frontier_subset_closure
    have hgrad_cont : ∀ c : Fin d, Continuous (gradient
        (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) : Euc[d] → ℝ)) := fun c ↦
      (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c))).property).2
    refine ContinuousOn.sub ?_
      ((continuousOn_extClosure t_bc).mono hsub |>.inner continuousOn_const)
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun c _ ↦
      continuousOn_finsetSum Finset.univ fun l _ ↦ ?_)
    exact (((((PiLp.continuous_apply 2 _ l).comp (hgrad_cont c)).mul continuous_const).mul
      continuous_const)).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_simplexFace b.val.1 b.val.2).exists_bound_of_continuousOn hf_cont
  have hmeasF : MeasurableSet (simplexFace b.val.1 b.val.2) := measurableSet_simplexFace _ _
  have haes : AEStronglyMeasurable ((simplexFace b.val.1 b.val.2).indicator
      (normalTractionFacetFun hmesh hΓ_N ν u t_bc b)) (neumannSurfaceMeasure Γ_N) :=
    (aestronglyMeasurable_indicator_iff hmeasF).mpr
      (hf_cont.aestronglyMeasurable_of_subset_isCompact (isCompact_simplexFace b.val.1 b.val.2)
        hmeasF Subset.rfl)
  refine (memLp_top_of_bound haes (max M 0) (.of_forall fun x ↦ ?_)).mono_exponent le_top
  by_cases hx : x ∈ simplexFace b.val.1 b.val.2
  · rw [Set.indicator_of_mem hx]; exact (hM x hx).trans (le_max_left _ _)
  · simp [hx]

/-- `L^2(Γ_N)` element representing `ν ∇ u : (n ⊗ n) - t_bc · n` across Neumann facets `Γ_N`. -/
def normalTractionResidualL2 (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ_N : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    {k_u : ℕ} (ν : ℝ) (u : ConformingVecFE hmesh k_u) (t_bc : C(closure Ω, Euc[d])) :
    Lp ℝ 2 (neumannSurfaceMeasure Γ_N) :=
  (memLp_normalTractionResidual hmesh Γ_N hΓ_N ν u t_bc).toLp _

/-- Orthogonal `L^2(Γ_N)` projection operator `P` mapping `(ν, u, t_bc)` onto the continuous
pressure FE trace space on `Γ_N` (`Preprint.tex:204, 217`). -/
def pressureNeumannProj (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (hΓ_N : Γ_N ⊆ boundaryMeshFacets Ω mesh)
    (k_u k_p : ℕ) (ν : ℝ) (u : ConformingVecFE hmesh k_u) (t_bc : C(closure Ω, Euc[d])) :
    Lp ℝ 2 (neumannSurfaceMeasure Γ_N) :=
  ((neumannPressureTraceSubmodule hmesh Γ_N hΓ_N k_p).orthogonalProjectionOnto
    (normalTractionResidualL2 hmesh Γ_N hΓ_N ν u t_bc) : Lp ℝ 2 (neumannSurfaceMeasure Γ_N))

theorem pressureNeumannTrace_eq_proj_of_empty (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p : ℕ}
    (ν ψ : ℝ) (u : ConformingVecFE hmesh k_u) (p : ConformingScalarFE hmesh k_p)
    (t_bc : C(closure Ω, Euc[d])) :
    ψ • pressureNeumannL2 hmesh ∅ (Finset.empty_subset _) k_p p =
      pressureNeumannProj hmesh ∅ (Finset.empty_subset _) k_u k_p ν u t_bc :=
  neumannSurfaceMeasure_empty_eq_subsingleton.elim _ _

end BoundaryDataAndProjection

/-! ### 5. Connectedness Kernel of `∇_h` and Finite-Dimensional Lax–Milgram -/

section ConnectedKernelAndLaxMilgram

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- On a connected domain `Ω`, `pressureGradNormSq hmesh k_p q = 0` iff `q` is constant on
`closure Ω`. -/
theorem pressureGradNormSq_eq_zero_iff_const (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {k_p : ℕ} (q : ConformingScalarFE hmesh k_p) :
    pressureGradNormSq hmesh k_p q = 0 ↔ ∃ c : ℝ, ∀ x ∈ closure Ω, q x = c := by
  constructor
  · intro h0
    have hint_q : IntegrableOn (fun x ↦ ‖q.grad x‖ ^ 2) Ω volume :=
      (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)).norm.integrable_sq
    have hnorm0 : ∫ x in Ω, ‖q.grad x‖ ^ 2 = 0 := by
      rw [← norm_gradient_scalarFEToW1p_sq, ← pressureGradNormSq_eq_w1p, h0]
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_q] at hnorm0
    have hcell0 : ∀ T ∈ mesh, ∫ x in T.closedInterior, ‖q.grad x‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).mp hnorm0
    have hconst_cell : ∀ T ∈ mesh, ∃ cT : ℝ, ∀ x ∈ T.closedInterior, q x = cT := by
      intro T hT
      let pT : Module.polyFunSubmodule Euc[d] k_p := localPolyRep hT (ConformingFE.toSubmoduleLM q)
      have hpT_cont : Continuous (gradient (pT : Euc[d] → ℝ)) :=
        (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
          (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule pT.property).2
      have hcell_pT : ∫ x in interior T.closedInterior, ‖gradient (pT : Euc[d] → ℝ) x‖ ^ 2 = 0 := by
        rw [setIntegral_congr_set (ae_eq_volume_interior_closedInterior T), ← hcell0 T hT]
        refine integral_congr_ae ?_
        filter_upwards [hmesh.piecewiseGrad_ae_eq_on_closedInterior hT
          (ConformingFE.toSubmoduleLM q)] with x hx
        have hqx : q.grad x = gradient (pT : Euc[d] → ℝ) x := hx
        rw [hqx]
      have hae0 : (fun x ↦ ‖gradient (pT : Euc[d] → ℝ) x‖ ^ 2) =ᵐ[volume.restrict
          (interior T.closedInterior)] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          ((hpT_cont.norm.pow 2).continuousOn.integrableOn_compact
            (isCompact_closedInterior T) |>.mono_set interior_subset)).mp hcell_pT
      have hgrad0 : ∀ x ∈ interior T.closedInterior,
          gradient (pT : Euc[d] → ℝ) x = 0 := fun x hx ↦ by
        have hx0 := Measure.eqOn_open_of_ae_eq hae0 isOpen_interior
          (hpT_cont.norm.pow 2).continuousOn continuousOn_const hx
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
      have hfd0 : ∀ x ∈ interior T.closedInterior, fderiv ℝ (pT : Euc[d] → ℝ) x = 0 := fun x hx ↦ by
        rw [← toDual_gradient, hgrad0 x hx, map_zero]
      have hconv_cl : Convex ℝ T.closedInterior :=
        T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
      have hconv_int : Convex ℝ (interior T.closedInterior) := hconv_cl.interior
      obtain ⟨x₀, hx₀⟩ := nonempty_interior_closedInterior T
      have hconst_int : ∀ x ∈ interior T.closedInterior,
          (pT : Euc[d] → ℝ) x = (pT : Euc[d] → ℝ) x₀ := fun x hx ↦
        hconv_int.is_const_of_fderivWithin_eq_zero
          ((contDiff_polyFun pT).differentiable one_ne_zero).differentiableOn
          (fun y hy ↦ by rw [fderivWithin_of_isOpen isOpen_interior hy, hfd0 y hy]) hx hx₀
      have hcl_int : closure (interior T.closedInterior) = T.closedInterior := by
        rw [hconv_cl.closure_interior_eq_closure_of_nonempty_interior
          (nonempty_interior_closedInterior T), (isClosed_closedInterior T).closure_eq]
      refine ⟨(pT : Euc[d] → ℝ) x₀, fun x hx ↦ ?_⟩
      change (ConformingFE.toSubmoduleLM q : Euc[d] → ℝ) x = _
      rw [eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM q) hx]
      have hclosed : IsClosed ((pT : Euc[d] → ℝ) ⁻¹' {(pT : Euc[d] → ℝ) x₀}) :=
        isClosed_singleton.preimage (contDiff_polyFun pT).continuous
      have hmem_cl : closure (interior T.closedInterior) ⊆
          (pT : Euc[d] → ℝ) ⁻¹' {(pT : Euc[d] → ℝ) x₀} :=
        hclosed.closure_subset_iff.mpr fun y hy ↦ hconst_int y hy
      exact hmem_cl (hcl_int.symm ▸ hx)
    let S : Finset ℝ := mesh.image (fun T ↦ q (T.points 0))
    have himg_sub : (q : Euc[d] → ℝ) '' closure Ω ⊆ (S : Set ℝ) := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
      obtain ⟨cT, hcT⟩ := hconst_cell T hT
      have h0 : T.points 0 ∈ T.closedInterior := T.point_mem_closedInterior 0
      rw [hcT x hxT, ← hcT (T.points 0) h0]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hT)
    have himg_conn : IsPreconnected ((q : Euc[d] → ℝ) '' closure Ω) :=
      hconn.closure.image q q.continuousOn_closure
    have himg_subsing : ((q : Euc[d] → ℝ) '' closure Ω).Subsingleton := by
      intro a ha b hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact (Set.Icc_infinite hab) ((S.finite_toSet).subset
          ((himg_conn.ordConnected.out ha hb).trans himg_sub))
      · exact (Set.Icc_infinite hba) ((S.finite_toSet).subset
          ((himg_conn.ordConnected.out hb ha).trans himg_sub))
    obtain ⟨x₀, hx₀⟩ := hmesh.nonempty_domain
    exact ⟨q x₀, fun x hx ↦
      himg_subsing (mem_image_of_mem q hx) (mem_image_of_mem q (subset_closure hx₀))⟩
  · rintro ⟨c, hc⟩
    have hint_q : IntegrableOn (fun x ↦ ‖q.grad x‖ ^ 2) Ω volume :=
      (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)).norm.integrable_sq
    rw [pressureGradNormSq_eq_w1p, norm_gradient_scalarFEToW1p_sq,
      hmesh.setIntegral_eq_sum_closedInterior hint_q]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hc_poly : Function.const Euc[d] c ∈ Module.polyFunSubmodule Euc[d] k_p :=
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C c,
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp), fun _ ↦ by simp⟩
    have hrep : localPolyRep hT (ConformingFE.toSubmoduleLM q) =
        ⟨Function.const Euc[d] c, hc_poly⟩ :=
      localPolyRep_eq_of_eqOn hT fun x hx ↦ hc x (hmesh.closedInterior_subset_closure hT hx)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hmesh.piecewiseGrad_ae_eq_on_closedInterior hT
      (ConformingFE.toSubmoduleLM q)] with x hx
    have hqx : q.grad x =
        gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x := hx
    rw [hqx, hrep]; simp

/-- On a connected domain `Ω`, `pressureGradNormSq` is strictly definite on
`zeroMeanScalarSubmodule hmesh k_p`. -/
theorem pressureGradNormSq_eq_zero_iff_of_mem_zeroMean (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {k_p : ℕ} {q : ConformingScalarFE hmesh k_p}
    (hq : q ∈ zeroMeanScalarSubmodule hmesh k_p) :
    pressureGradNormSq hmesh k_p q = 0 ↔ q = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, pressureGradNormSq_zero]⟩
  obtain ⟨c, hc⟩ := (pressureGradNormSq_eq_zero_iff_const hmesh hconn q).mp h0
  have hint_eq : ∫ x in Ω, q x = c * volume.real Ω := by
    rw [setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦ hc x (subset_closure hx),
      integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
      ← Measure.real_def, mul_comm]
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos
    (hmesh.isOpen.measure_pos volume hmesh.nonempty_domain).ne'
    hmesh.isBounded.measure_lt_top.ne
  have hc0 : c = 0 := by
    rw [mem_zeroMeanScalarSubmodule_iff.mp hq] at hint_eq
    exact (mul_eq_zero.mp hint_eq.symm).resolve_right hvol_pos.ne'
  exact ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by rw [hc x hx, hc0]; rfl

/-- **Finite-dimensional Lax–Milgram theorem**: any definite bilinear form on a finite-dimensional
real vector space admits a unique solution for every linear functional. -/
theorem existsUnique_bilinear_eq_of_definite {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hdef : ∀ v : V, v ≠ 0 → B v v ≠ 0) (ℓ : V →ₗ[ℝ] ℝ) :
    ∃! u : V, ∀ v : V, B u v = ℓ v := by
  have hinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hne
    exact hdef u hne (by rw [hu, LinearMap.zero_apply])
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj
  obtain ⟨u, hu⟩ := hsurj ℓ
  refine ⟨u, fun v ↦ congrArg (· v) hu, fun u' hu' ↦ hinj ?_⟩
  ext v; exact (hu' v).trans (congrArg (· v) hu).symm

/-- **Unconditional unique solvability of the weak PPE in `zeroMeanScalarSubmodule`** on a
connected domain whenever the RHS linear functional annihilates constants (`ψ ≠ 0`). -/
theorem existsUnique_zeroMeanPressure_of_annihilates_const (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {k_p : ℕ} {ψ : ℝ} (hψ : ψ ≠ 0)
    (ℓ : ConformingScalarFE hmesh k_p →ₗ[ℝ] ℝ)
    (hconst : ∀ c : ℝ, ∀ q : ConformingScalarFE hmesh k_p, (∀ x ∈ closure Ω, q x = c) → ℓ q = 0) :
    ∃! p : zeroMeanScalarSubmodule hmesh k_p,
      ∀ q : ConformingScalarFE hmesh k_p, ψ * pressureGradInner hmesh k_p p q = ℓ q := by
  let Z := zeroMeanScalarSubmodule hmesh k_p
  let B : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦
        { toFun := fun q ↦ ψ * pressureGradInner hmesh k_p p q
          map_add' := fun q₁ q₂ ↦ by simp [map_add, mul_add]
          map_smul' := fun r q ↦ by simp [map_smul]; ring }
      map_add' := fun p₁ p₂ ↦ by ext q; simp [map_add, mul_add]
      map_smul' := fun r p ↦ by ext q; simp [map_smul]; ring }
  have hdef : ∀ p : Z, p ≠ 0 → B p p ≠ 0 := fun p hp heq ↦ by
    have h0 : pressureGradNormSq hmesh k_p (p : ConformingScalarFE hmesh k_p) = 0 :=
      (mul_eq_zero.mp heq).resolve_left hψ
    exact hp (Subtype.ext
        ((pressureGradNormSq_eq_zero_iff_of_mem_zeroMean hmesh hconn p.property).mp h0))
  obtain ⟨p, hp, huniq⟩ := existsUnique_bilinear_eq_of_definite B hdef (ℓ.comp Z.subtype)
  have hall : ∀ q : ConformingScalarFE hmesh k_p, ψ * pressureGradInner hmesh k_p p q = ℓ q := by
    intro q
    have hone_poly : (1 : Euc[d] → ℝ) ∈ Module.polyFunSubmodule Euc[d] k_p :=
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨1,
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp), fun _ ↦ by simp⟩
    have h1 : (1 : Euc[d] → ℝ) ∈ lagrangeSimplexSubmodule Ω mesh k_p :=
      ⟨continuousOn_const, fun _ _ ↦ ⟨1, hone_poly, fun _ _ ↦ rfl⟩⟩
    let oneFE : ConformingScalarFE hmesh k_p := ⟨(closure Ω).indicator 1,
      ⟨h1.1.congr fun _ hx ↦ Set.indicator_of_mem hx _, fun T hT ↦
        ⟨1, hone_poly, fun _ hx ↦
          Set.indicator_of_mem (hmesh.closedInterior_subset_closure hT hx) _⟩⟩,
      fun _ hx ↦ Set.indicator_of_notMem hx _⟩
    have hone_const : ∀ x ∈ closure Ω, oneFE x = (1 : ℝ) := fun _ hx ↦ Set.indicator_of_mem hx _
    have hone_grad0 : pressureGradNormSq hmesh k_p oneFE = 0 :=
      (pressureGradNormSq_eq_zero_iff_const hmesh hconn oneFE).mpr ⟨1, hone_const⟩
    have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos
      (hmesh.isOpen.measure_pos volume hmesh.nonempty_domain).ne'
      hmesh.isBounded.measure_lt_top.ne
    let c : ℝ := (∫ x in Ω, q x) / volume.real Ω
    have hq0_mem : q - c • oneFE ∈ Z := by
      rw [mem_zeroMeanScalarSubmodule_iff]
      have hq_int : IntegrableOn (q : Euc[d] → ℝ) Ω volume :=
        (q.continuousOn_closure.integrableOn_compact hmesh.isCompact_closure).mono_set
          subset_closure
      have ho_int : IntegrableOn (oneFE : Euc[d] → ℝ) Ω volume :=
        (oneFE.continuousOn_closure.integrableOn_compact hmesh.isCompact_closure).mono_set
          subset_closure
      change ∫ x in Ω, (q x - c * oneFE x) = 0
      rw [integral_sub hq_int (ho_int.const_mul c), integral_const_mul,
        setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦
          hone_const x (subset_closure hx),
        integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
        ← Measure.real_def]
      dsimp only [c]; rw [mul_one, div_mul_cancel₀ _ hvol_pos.ne', sub_self]
    have hq0 := hp ⟨q - c • oneFE, hq0_mem⟩
    have h_inner_one : pressureGradInner hmesh k_p p oneFE = 0 := by
      have hmem : MemLp (p : ConformingScalarFE hmesh k_p).grad 2 (volume.restrict Ω) :=
        memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (p : ConformingScalarFE hmesh k_p))
      have hmem1 : MemLp oneFE.grad 2 (volume.restrict Ω) :=
        memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM oneFE)
      have hsq : |pressureGradInner hmesh k_p p oneFE| ^ 2 ≤
          pressureGradNormSq hmesh k_p p * pressureGradNormSq hmesh k_p oneFE := by
        rw [pressureGradNormSq_def, pressureGradNormSq_def, pressureGradInner_def,
          pressureGradInner_def, pressureGradInner_def]
        have heq_p : ∫ x in Ω, ⟪(p : ConformingScalarFE hmesh k_p).grad x, oneFE.grad x⟫ =
            ⟪hmem.toLp _, hmem1.toLp _⟫ := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hmem.coeFn_toLp, hmem1.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2]
        have hnp : ‖hmem.toLp (p : ConformingScalarFE hmesh k_p).grad‖ ^ 2 =
            ∫ x in Ω, ⟪(p : ConformingScalarFE hmesh k_p).grad x,
              (p : ConformingScalarFE hmesh k_p).grad x⟫ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hmem.coeFn_toLp] with x hx; rw [hx]
        have hn1 : ‖hmem1.toLp oneFE.grad‖ ^ 2 = ∫ x in Ω, ⟪oneFE.grad x, oneFE.grad x⟫ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hmem1.coeFn_toLp] with x hx; rw [hx]
        rw [heq_p, ← hnp, ← hn1, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      rw [hone_grad0, mul_zero] at hsq
      exact abs_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    have hconst_ell : ℓ (c • oneFE) = 0 := hconst c (c • oneFE) fun x hx ↦ by
      simp [hone_const x hx]
    have hlhs : B p ⟨q - c • oneFE, hq0_mem⟩ = ψ * pressureGradInner hmesh k_p p q := by
      change ψ * pressureGradInner hmesh k_p p (q - c • oneFE) = _
      rw [map_sub, map_smul, smul_eq_mul, h_inner_one, mul_zero, sub_zero]
    have hrhs : (ℓ.comp Z.subtype) ⟨q - c • oneFE, hq0_mem⟩ = ℓ q := by
      change ℓ (q - c • oneFE) = ℓ q
      rw [map_sub, hconst_ell, sub_zero]
    rw [← hlhs, hq0, hrhs]
  refine ⟨p, hall, fun p' hp' ↦ huniq p' fun q ↦ ?_⟩
  exact hp' q

/-- **Unconditional unique solvability of the homogeneous-Dirichlet auxiliary advection-diffusion
reaction step** (Steps 1 and 2 of Subsection 3.3) whenever `τ > 0`, `ν ≥ 0`, `γ ≥ 0`, and
`0 ≤ ⟪w, ν_b⟫` on `Γ_N`. -/
theorem existsUnique_homDirichlet_aux_velocity (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {k_u : ℕ} {τ ν γ : ℝ} (hτ : 0 < τ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (w : ConformingVecFE hmesh k_u)
    (hw : ∀ b ∈ Γ_N, ∀ x ∈ simplexFace b.1 b.2, 0 ≤ ⟪w x, simplexOutwardNormal b.1 b.2⟫)
    (ℓ : ConformingVecFE hmesh k_u →ₗ[ℝ] ℝ) :
    ∃! u : zeroOnFacetsVecSubmodule hmesh k_u Γ_D,
      ∀ v : zeroOnFacetsVecSubmodule hmesh k_u Γ_D,
        (3 / (2 * τ)) * ⟪(u : ConformingVecFE hmesh k_u), v⟫ +
          convectiveForm hmesh k_u w u v + ν * gradInner hmesh k_u u v +
          γ * ν * divInner hmesh k_u u v = ℓ v := by
  let V := zeroOnFacetsVecSubmodule hmesh k_u Γ_D
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (3 / (2 * τ)) * ⟪(u : ConformingVecFE hmesh k_u), v⟫ +
            convectiveForm hmesh k_u w u v + ν * gradInner hmesh k_u u v +
            γ * ν * divInner hmesh k_u u v
          map_add' := fun v₁ v₂ ↦ by
            simp only [Submodule.coe_add, inner_add_right, map_add]; ring
          map_smul' := fun r v ↦ by
            simp only [SetLike.val_smul, real_inner_smul_right, map_smul, RingHom.id_apply,
              smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, inner_add_left,
          LinearMap.map_add, LinearMap.add_apply]; ring
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, real_inner_smul_left,
          LinearMap.map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  have hdef : ∀ u : V, u ≠ 0 → B u u ≠ 0 := fun u hu ↦ by
    have hpos_m : 0 < (3 / (2 * τ)) * ‖(u : ConformingVecFE hmesh k_u)‖ ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hu (Subtype.ext h0)))
    have hnn_c := convectiveForm_self_nonneg_of_partition hmesh hpart u.property hw
    have hnn_g := gradNormSq_nonneg hmesh (u : ConformingVecFE hmesh k_u)
    have hnn_d := divNormSq_nonneg hmesh (u : ConformingVecFE hmesh k_u)
    have hB : 0 < B u u := by
      change 0 < (3 / (2 * τ)) * ⟪(u : ConformingVecFE hmesh k_u), u⟫ +
        convectiveForm hmesh k_u w u u + ν * gradInner hmesh k_u u u +
        γ * ν * divInner hmesh k_u u u
      rw [real_inner_self_eq_norm_sq, ← gradNormSq_def, ← divNormSq_def]
      linarith [mul_nonneg hν hnn_g, mul_nonneg (mul_nonneg hγ hν) hnn_d]
    exact hB.ne'
  exact existsUnique_bilinear_eq_of_definite B hdef (ℓ.comp V.subtype)

end ConnectedKernelAndLaxMilgram

end FiniteElement

end
