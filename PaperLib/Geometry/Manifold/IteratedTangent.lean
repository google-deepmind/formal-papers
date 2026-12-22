/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Diffeomorph.Tangent
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Iterated Tangent Bundles, Induced Charts, and Higher-Order Curve Lifts

Recursive construction and smooth manifold API for iterated tangent bundles `T^p M` over genuine
Mathlib manifolds, together with dimension formulas `2^p * dim M`, bundle projections and fibers,
smooth open-chart trivializations, induced tangent-bundle charts (including finite-coordinate
flattening), iterated tangent maps `D^p f`, diffeomorphism lifts, and higher-order curve velocity
lifts `γ^(p)`.

## Main declarations

- **Iterated models & finite-coordinate flattening**: `TauCeti.Manifold.IteratedModelVec`,
  `TauCeti.Manifold.IteratedModelSpace`, `TauCeti.Manifold.iteratedModel`,
  `TauCeti.Manifold.finTwoMulEquivProd`, `TauCeti.Manifold.iteratedModelVecEquivFinPow`,
  `TauCeti.Manifold.finrank_iteratedModelVec`, `TauCeti.Manifold.finrank_iteratedModelVec_two`.
- **Iterated tangent bundle manifolds**: `TauCeti.Manifold.isManifold_tangentBundle`,
  `TauCeti.Manifold.isManifold_tangentBundle_infty`, `TauCeti.Manifold.IteratedTangentManifold`,
  `TauCeti.Manifold.iteratedTangentManifold`, `TauCeti.Manifold.IteratedTangentBundle`,
  `TauCeti.Manifold.finrank_tangentSpace_iteratedTangentBundle`.
- **Projections, fibers, trivializations, and induced charts**:
  `TauCeti.Manifold.iteratedTangentProj`, `TauCeti.Manifold.contMDiff_iteratedTangentProj`,
  `TauCeti.Manifold.iteratedTangentBaseProj`, `TauCeti.Manifold.contMDiff_iteratedTangentBaseProj`,
  `TauCeti.Manifold.iUnion_preimage_tangentProj_singleton`,
  `TauCeti.Manifold.iUnion_preimage_iteratedTangentProj_singleton`,
  `TauCeti.Manifold.iUnion_preimage_iteratedTangentBaseProj_singleton`,
  `TauCeti.Manifold.tangentFiberEquiv`, `TauCeti.Manifold.iteratedTangentFiberEquiv`,
  `TauCeti.Manifold.tangentSpaceTrivCLE`, `TauCeti.Manifold.tangentSpaceOpenTrivCLE`,
  `TauCeti.Manifold.tangentBundleOpenTrivialization`,
  `TauCeti.Manifold.chartAt_tangentBundle_source`, `TauCeti.Manifold.chartAt_tangentBundle_apply`,
  `TauCeti.Manifold.extChartAt_tangentBundle_source`,
  `TauCeti.Manifold.extChartAt_tangentBundle_apply`,
  `TauCeti.Manifold.extChartAt_tangentBundle_apply_same_base`,
  `TauCeti.Manifold.finTwoMulEquivProd_symm_extChartAt_tangentBundle`,
  `TauCeti.Manifold.finTwoMulEquivProd_symm_extChartAt_tangentBundle_apply`.
- **Iterated tangent maps & higher-order curve lifts**:
  `TauCeti.Manifold.iteratedTangentMap`, `ContMDiff.iteratedTangentMap`,
  `TauCeti.Manifold.iteratedTangentMap_comp`, `Diffeomorph.iteratedTangent`,
  `TauCeti.Manifold.iteratedCurveVelocityLift`, `ContMDiff.iteratedCurveVelocityLift`,
  `TauCeti.Manifold.iteratedTangentMap_iteratedCurveVelocityLift`,
  `Diffeomorph.iteratedTangent_iteratedCurveVelocityLift`.
- **Non-vacuity and separation witnesses**:
  `TauCeti.Manifold.finrank_tangentSpace_iteratedTangentBundle_circle`,
  `TauCeti.Manifold.finrank_tangentSpace_iteratedTangentBundle_sphereTwo`,
  `TauCeti.Manifold.finrank_tangentSpace_iteratedTangentBundle_finTwo`,
  `TauCeti.Manifold.exists_smooth_curve_first_ne_second_deriv`.
-/

@[expose] public section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

universe v u w w'

namespace TauCeti.Manifold

/-! ### 1. Iterated models and dimension formulas -/

section Models

/-- Recursive ambient normed vector space modeling the `p`-fold iterated tangent bundle over `E`. -/
def IteratedModelVec : ℕ → Type u → Type u
  | 0, E => E
  | p + 1, E => IteratedModelVec p E × IteratedModelVec p E

@[simp] theorem iteratedModelVec_zero (E : Type u) : IteratedModelVec 0 E = E := rfl

@[simp] theorem iteratedModelVec_succ (p : ℕ) (E : Type u) :
    IteratedModelVec (p + 1) E = (IteratedModelVec p E × IteratedModelVec p E) := rfl

/-- Normed commutative group instance on the `p`-fold iterated model vector space. -/
instance instNormedAddCommGroupIteratedModelVec (E : Type u) [NormedAddCommGroup E] :
    ∀ p : ℕ, NormedAddCommGroup (IteratedModelVec p E)
  | 0 => inferInstanceAs (NormedAddCommGroup E)
  | p + 1 =>
    let _ := instNormedAddCommGroupIteratedModelVec E p
    inferInstanceAs (NormedAddCommGroup (IteratedModelVec p E × IteratedModelVec p E))

/-- Normed `𝕜`-vector space instance on the `p`-fold iterated model vector space. -/
instance instNormedSpaceIteratedModelVec (𝕜 : Type v) [NontriviallyNormedField 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ∀ p : ℕ, NormedSpace 𝕜 (IteratedModelVec p E)
  | 0 => inferInstanceAs (NormedSpace 𝕜 E)
  | p + 1 =>
    let _ := instNormedSpaceIteratedModelVec 𝕜 E p
    inferInstanceAs (NormedSpace 𝕜 (IteratedModelVec p E × IteratedModelVec p E))

/-- Freeness of the `p`-fold iterated model vector space when `E` is free over `𝕜`. -/
instance instModuleFreeIteratedModelVec (𝕜 : Type v) [NontriviallyNormedField 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module.Free 𝕜 E] :
    ∀ p : ℕ, Module.Free 𝕜 (IteratedModelVec p E)
  | 0 => inferInstanceAs (Module.Free 𝕜 E)
  | p + 1 =>
    let _ := instModuleFreeIteratedModelVec 𝕜 E p
    inferInstanceAs (Module.Free 𝕜 (IteratedModelVec p E × IteratedModelVec p E))

/-- Finite-dimensionality of the `p`-fold iterated model vector space when `E` is finite. -/
instance instModuleFiniteIteratedModelVec (𝕜 : Type v) [NontriviallyNormedField 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module.Finite 𝕜 E] :
    ∀ p : ℕ, Module.Finite 𝕜 (IteratedModelVec p E)
  | 0 => inferInstanceAs (Module.Finite 𝕜 E)
  | p + 1 =>
    let _ := instModuleFiniteIteratedModelVec 𝕜 E p
    inferInstanceAs (Module.Finite 𝕜 (IteratedModelVec p E × IteratedModelVec p E))

/-- Recursive corner model space for the `p`-fold iterated tangent bundle. -/
def IteratedModelSpace : ℕ → Type u → Type u → Type u
  | 0, _, H => H
  | p + 1, E, H => ModelProd (IteratedModelSpace p E H) (IteratedModelVec p E)

@[simp] theorem iteratedModelSpace_zero (E H : Type u) : IteratedModelSpace 0 E H = H := rfl

@[simp] theorem iteratedModelSpace_succ (p : ℕ) (E H : Type u) :
    IteratedModelSpace (p + 1) E H =
      ModelProd (IteratedModelSpace p E H) (IteratedModelVec p E) := rfl

/-- Topological space instance on the `p`-fold iterated model space. -/
instance instTopologicalSpaceIteratedModelSpace (E H : Type u) [NormedAddCommGroup E]
    [TopologicalSpace H] : ∀ p : ℕ, TopologicalSpace (IteratedModelSpace p E H)
  | 0 => inferInstanceAs (TopologicalSpace H)
  | p + 1 =>
    let _ := instTopologicalSpaceIteratedModelSpace E H p
    inferInstanceAs
      (TopologicalSpace (ModelProd (IteratedModelSpace p E H) (IteratedModelVec p E)))

section IteratedModelCorners

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]

/-- The `p`-fold iterated model with corners built recursively via `ModelWithCorners.tangent`. -/
def iteratedModel {E H : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] :
    ∀ p : ℕ, ModelWithCorners 𝕜 E H →
      ModelWithCorners 𝕜 (IteratedModelVec p E) (IteratedModelSpace p E H)
  | 0, I => I
  | p + 1, I => (iteratedModel p I).tangent

@[simp] theorem iteratedModel_zero {E H : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) : iteratedModel 0 I = I := rfl

@[simp] theorem iteratedModel_succ {E H : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (p : ℕ) (I : ModelWithCorners 𝕜 E H) :
    iteratedModel (p + 1) I = (iteratedModel p I).tangent := rfl

/-- Iterating a boundaryless model with corners preserves boundarylessness at every order `p`. -/
instance instBoundarylessIteratedModel {E H : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (p : ℕ) (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] :
    (iteratedModel p I).Boundaryless :=
  match p with
  | 0 => inferInstanceAs I.Boundaryless
  | p + 1 =>
    let _ := instBoundarylessIteratedModel p I
    ModelWithCorners.range_eq_univ_prod (iteratedModel p I) 𝓘(𝕜, IteratedModelVec p E)

end IteratedModelCorners

/-- Canonical continuous linear equivalence splitting `Fin (2 * n) → 𝕜` into
`(Fin n → 𝕜) × (Fin n → 𝕜)` via `Fin.castAdd` and `Fin.natAdd`. -/
def finTwoMulEquivProd (𝕜 : Type v) [NontriviallyNormedField 𝕜] (n : ℕ) :
    (Fin (2 * n) → 𝕜) ≃L[𝕜] (Fin n → 𝕜) × (Fin n → 𝕜) where
  toFun f :=
    (fun i ↦ f (Fin.cast (two_mul n).symm (Fin.castAdd n i)),
     fun i ↦ f (Fin.cast (two_mul n).symm (Fin.natAdd n i)))
  invFun p i := Fin.append p.1 p.2 (Fin.cast (two_mul n) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun i ↦ by
    have h := congrFun
      (Fin.append_castAdd_natAdd (f := fun j : Fin (n + n) ↦ f (Fin.cast (two_mul n).symm j)))
      (Fin.cast (two_mul n) i)
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using h
  right_inv p := by
    ext i
    · change Fin.append p.1 p.2 (Fin.cast (two_mul n) (Fin.cast _ (Fin.castAdd n i))) = p.1 i
      rw [Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]
    · change Fin.append p.1 p.2 (Fin.cast (two_mul n) (Fin.cast _ (Fin.natAdd n i))) = p.2 i
      rw [Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
  continuous_toFun :=
    (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
  continuous_invFun := continuous_pi fun i ↦
    Fin.addCases
      (motive := fun k ↦ Continuous fun p : (Fin n → 𝕜) × (Fin n → 𝕜) ↦ Fin.append p.1 p.2 k)
      (fun j ↦ by simp only [Fin.append_left]; exact (continuous_apply j).comp continuous_fst)
      (fun j ↦ by simp only [Fin.append_right]; exact (continuous_apply j).comp continuous_snd)
      (Fin.cast (two_mul n) i)

@[simp] theorem finTwoMulEquivProd_apply_fst (𝕜 : Type v) [NontriviallyNormedField 𝕜] (n : ℕ)
    (f : Fin (2 * n) → 𝕜) (i : Fin n) :
    (finTwoMulEquivProd 𝕜 n f).1 i = f (Fin.cast (two_mul n).symm (Fin.castAdd n i)) := rfl

@[simp] theorem finTwoMulEquivProd_apply_snd (𝕜 : Type v) [NontriviallyNormedField 𝕜] (n : ℕ)
    (f : Fin (2 * n) → 𝕜) (i : Fin n) :
    (finTwoMulEquivProd 𝕜 n f).2 i = f (Fin.cast (two_mul n).symm (Fin.natAdd n i)) := rfl

@[simp] theorem finTwoMulEquivProd_symm_apply (𝕜 : Type v) [NontriviallyNormedField 𝕜] (n : ℕ)
    (p : (Fin n → 𝕜) × (Fin n → 𝕜)) (i : Fin (2 * n)) :
    (finTwoMulEquivProd 𝕜 n).symm p i = Fin.append p.1 p.2 (Fin.cast (two_mul n) i) := rfl

section IteratedModelFinrank

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]

/-- Canonical linear equivalence flattening `IteratedModelVec p (Fin n → 𝕜)` to
`Fin (2 ^ p * n) → 𝕜`. -/
def iteratedModelVecEquivFinPow :
    ∀ (p n : ℕ), IteratedModelVec p (Fin n → 𝕜) ≃ₗ[𝕜] (Fin (2 ^ p * n) → 𝕜)
  | 0, n => LinearEquiv.funCongrLeft 𝕜 𝕜 (finCongr (by simp : 2 ^ 0 * n = n))
  | p + 1, n =>
    let ih := iteratedModelVecEquivFinPow p n
    { toFun := fun uv i ↦ Fin.append (ih uv.1) (ih uv.2) (Fin.cast (by ring) i)
      invFun := fun y ↦
        (ih.symm fun i ↦ y (Fin.cast (by ring) (Fin.castAdd (2 ^ p * n) i)),
         ih.symm fun i ↦ y (Fin.cast (by ring) (Fin.natAdd (2 ^ p * n) i)))
      map_add' := fun u v ↦ funext fun i ↦ by
        change Fin.append (ih (u.1 + v.1)) (ih (u.2 + v.2)) _ = _
        rw [map_add, map_add]
        exact Fin.addCases
          (motive := fun k ↦ Fin.append (ih u.1 + ih v.1) (ih u.2 + ih v.2) k =
            Fin.append (ih u.1) (ih u.2) k + Fin.append (ih v.1) (ih v.2) k)
          (fun j ↦ by simp only [Fin.append_left, Pi.add_apply])
          (fun j ↦ by simp only [Fin.append_right, Pi.add_apply])
          (Fin.cast (by ring) i)
      map_smul' := fun c u ↦ funext fun i ↦ by
        change Fin.append (ih (c • u.1)) (ih (c • u.2)) _ = _
        rw [map_smul, map_smul]
        exact Fin.addCases
          (motive := fun k ↦ Fin.append (c • ih u.1) (c • ih u.2) k =
            c • Fin.append (ih u.1) (ih u.2) k)
          (fun j ↦ by simp only [Fin.append_left, Pi.smul_apply])
          (fun j ↦ by simp only [Fin.append_right, Pi.smul_apply])
          (Fin.cast (by ring) i)
      left_inv := fun uv ↦ Prod.ext
        (by simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.append_left, ih.symm_apply_apply])
        (by simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.append_right, ih.symm_apply_apply])
      right_inv := fun y ↦ funext fun i ↦ by
        simp only [ih.apply_symm_apply]
        have h := congrFun (Fin.append_castAdd_natAdd
          (f := fun j : Fin (2 ^ p * n + 2 ^ p * n) ↦ y (Fin.cast (by ring) j)))
          (Fin.cast (by ring) i)
        simpa only [Fin.cast_cast, Fin.cast_eq_self] using h }

/-- Evaluation formula for `iteratedModelVecEquivFinPow 0 n`. -/
theorem iteratedModelVecEquivFinPow_zero_apply (n : ℕ) (x : Fin n → 𝕜) (i : Fin (2 ^ 0 * n)) :
    iteratedModelVecEquivFinPow (𝕜 := 𝕜) 0 n x i = x (Fin.cast (by simp) i) := rfl

/-- Inverse evaluation formula for `iteratedModelVecEquivFinPow 0 n`. -/
theorem iteratedModelVecEquivFinPow_zero_symm_apply (n : ℕ) (y : Fin (2 ^ 0 * n) → 𝕜)
    (i : Fin n) :
    (iteratedModelVecEquivFinPow (𝕜 := 𝕜) 0 n).symm y i = y (Fin.cast (by simp) i) := rfl

/-- Recursive evaluation formula for `iteratedModelVecEquivFinPow (p + 1) n`. -/
theorem iteratedModelVecEquivFinPow_succ_apply (p n : ℕ)
    (uv : IteratedModelVec (p + 1) (Fin n → 𝕜)) (i : Fin (2 ^ (p + 1) * n)) :
    iteratedModelVecEquivFinPow (𝕜 := 𝕜) (p + 1) n uv i =
      Fin.append (iteratedModelVecEquivFinPow (𝕜 := 𝕜) p n uv.1)
        (iteratedModelVecEquivFinPow (𝕜 := 𝕜) p n uv.2) (Fin.cast (by ring) i) := rfl

/-- First-component inverse formula for `iteratedModelVecEquivFinPow (p + 1) n`. -/
theorem iteratedModelVecEquivFinPow_succ_symm_fst (p n : ℕ) (y : Fin (2 ^ (p + 1) * n) → 𝕜) :
    ((iteratedModelVecEquivFinPow (𝕜 := 𝕜) (p + 1) n).symm y).1 =
      (iteratedModelVecEquivFinPow (𝕜 := 𝕜) p n).symm fun i ↦
        y (Fin.cast (by ring) (Fin.castAdd (2 ^ p * n) i)) := rfl

/-- Second-component inverse formula for `iteratedModelVecEquivFinPow (p + 1) n`. -/
theorem iteratedModelVecEquivFinPow_succ_symm_snd (p n : ℕ) (y : Fin (2 ^ (p + 1) * n) → 𝕜) :
    ((iteratedModelVecEquivFinPow (𝕜 := 𝕜) (p + 1) n).symm y).2 =
      (iteratedModelVecEquivFinPow (𝕜 := 𝕜) p n).symm fun i ↦
        y (Fin.cast (by ring) (Fin.natAdd (2 ^ p * n) i)) := rfl

/-- Dimension formula for the `p`-fold iterated model vector space:
`dim (IteratedModelVec p E) = 2 ^ p * dim E`. -/
@[simp] theorem finrank_iteratedModelVec {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Module.Free 𝕜 E] [Module.Finite 𝕜 E] (p : ℕ) :
    Module.finrank 𝕜 (IteratedModelVec p E) = 2 ^ p * Module.finrank 𝕜 E := by
  induction p with
  | zero => change Module.finrank 𝕜 E = 2 ^ 0 * Module.finrank 𝕜 E; simp
  | succ p ih =>
    let _ := instNormedAddCommGroupIteratedModelVec E p
    let _ := instNormedSpaceIteratedModelVec 𝕜 E p
    let _ := instModuleFreeIteratedModelVec 𝕜 E p
    let _ := instModuleFiniteIteratedModelVec 𝕜 E p
    change Module.finrank 𝕜 (IteratedModelVec p E × IteratedModelVec p E) =
      2 ^ (p + 1) * Module.finrank 𝕜 E
    rw [Module.finrank_prod, ih]; ring

/-- Second-order specialization of `finrank_iteratedModelVec`:
`dim (IteratedModelVec 2 E) = 4 * dim E`. -/
theorem finrank_iteratedModelVec_two {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Module.Free 𝕜 E] [Module.Finite 𝕜 E] :
    Module.finrank 𝕜 (IteratedModelVec 2 E) = 4 * Module.finrank 𝕜 E := by
  simpa using finrank_iteratedModelVec (𝕜 := 𝕜) (E := E) 2

end IteratedModelFinrank

end Models

/-! ### 2. Iterated tangent bundle manifolds -/

section TangentStep

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Finite-regularity step theorem: the tangent bundle of a `C^(n + 1)` manifold is a `C^n`
manifold modeled on `I.tangent`. -/
theorem isManifold_tangentBundle (n : ℕ∞ω) [IsManifold I (n + 1) M] :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
    IsManifold I.tangent n (TangentBundle I M) := by
  intro _
  let _ : IsManifold I n M := IsManifold.of_le (n := n + 1) le_self_add
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := n)
  exact Bundle.TotalSpace.isManifold E (TangentSpace I)

/-- Smooth (`C^∞`) specialization of `isManifold_tangentBundle`. -/
theorem isManifold_tangentBundle_infty [h : IsManifold I ∞ M] :
    IsManifold I.tangent ∞ (TangentBundle I M) := by
  have _ : IsManifold I (∞ + 1) M := h
  exact isManifold_tangentBundle ∞

/-- The tangent bundle of a boundaryless manifold is boundaryless. -/
instance instBoundarylessManifoldTangentBundle [IsManifold I 1 M] [BoundarylessManifold I M] :
    BoundarylessManifold I.tangent (TangentBundle I M) where
  isInteriorPoint' q := by
    rw [ModelWithCorners.IsInteriorPoint, ModelWithCorners.tangent, ModelWithCorners.range_prod,
      ModelWithCorners.range_eq_univ 𝓘(𝕜, E), interior_prod_eq, interior_univ, Set.mem_prod]
    refine ⟨?_, Set.mem_univ _⟩
    have hq : q.proj ∈ (trivializationAt E (TangentSpace I) q.proj).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) q.proj
    change extChartAt I q.proj (trivializationAt E (TangentSpace I) q.proj q).1 ∈
      interior (Set.range I)
    rw [Trivialization.coe_fst' _ hq]
    exact BoundarylessManifold.isInteriorPoint

end TangentStep

section BundleManifold

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type u} [TopologicalSpace H]

/-- Bundled carrier and smooth manifold data for the `p`-fold iterated tangent bundle over `M`. -/
structure IteratedTangentManifold (p : ℕ) (I : ModelWithCorners 𝕜 E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- Underlying total space of the `p`-fold iterated tangent bundle. -/
  carrier : Type u
  /-- Canonical bundle topology on `carrier`. -/
  topologicalSpace : TopologicalSpace carrier
  /-- Canonical charted space structure over `IteratedModelSpace p E H`. -/
  chartedSpace : ChartedSpace (IteratedModelSpace p E H) carrier
  /-- Smooth (`C^∞`) manifold compatibility with respect to `iteratedModel p I`. -/
  isManifold : IsManifold (iteratedModel p I) ∞ carrier

/-- Recursive construction of the `p`-fold iterated tangent manifold structure over `M`. -/
def iteratedTangentManifold (p : ℕ) (I : ModelWithCorners 𝕜 E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [hM : IsManifold I ∞ M] :
    IteratedTangentManifold p I M :=
  match p with
  | 0 =>
    { carrier := M
      topologicalSpace := inferInstanceAs (TopologicalSpace M)
      chartedSpace := inferInstanceAs (ChartedSpace H M)
      isManifold := hM }
  | p + 1 =>
    let prev := iteratedTangentManifold p I M
    let _ := prev.topologicalSpace
    let _ := prev.chartedSpace
    let _ := prev.isManifold
    { carrier := TangentBundle (iteratedModel p I) prev.carrier
      topologicalSpace :=
        inferInstanceAs (TopologicalSpace (TangentBundle (iteratedModel p I) prev.carrier))
      chartedSpace := inferInstanceAs
        (ChartedSpace (ModelProd (IteratedModelSpace p E H) (IteratedModelVec p E))
          (TangentBundle (iteratedModel p I) prev.carrier))
      isManifold := isManifold_tangentBundle_infty }

/-- The `p`-fold iterated tangent bundle `T^p M` of a smooth manifold `M`, defined recursively via
Mathlib's `TangentBundle`. -/
def IteratedTangentBundle (p : ℕ) (I : ModelWithCorners 𝕜 E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type u :=
  (iteratedTangentManifold p I M).carrier

/-- Canonical topology on `IteratedTangentBundle p I M`. -/
instance instTopologicalSpaceIteratedTangentBundle (p : ℕ) (I : ModelWithCorners 𝕜 E H)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    TopologicalSpace (IteratedTangentBundle p I M) :=
  (iteratedTangentManifold p I M).topologicalSpace

/-- Canonical charted-space structure on `IteratedTangentBundle p I M`. -/
instance instChartedSpaceIteratedTangentBundle (p : ℕ) (I : ModelWithCorners 𝕜 E H)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    ChartedSpace (IteratedModelSpace p E H) (IteratedTangentBundle p I M) :=
  (iteratedTangentManifold p I M).chartedSpace

/-- Canonical `C^∞` manifold structure on `IteratedTangentBundle p I M`. -/
instance instIsManifoldIteratedTangentBundle (p : ℕ) (I : ModelWithCorners 𝕜 E H)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold (iteratedModel p I) ∞ (IteratedTangentBundle p I M) :=
  (iteratedTangentManifold p I M).isManifold

@[simp] theorem iteratedTangentBundle_zero (I : ModelWithCorners 𝕜 E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IteratedTangentBundle 0 I M = M := rfl

@[simp] theorem iteratedTangentBundle_succ (p : ℕ) (I : ModelWithCorners 𝕜 E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IteratedTangentBundle (p + 1) I M =
      TangentBundle (iteratedModel p I) (IteratedTangentBundle p I M) := rfl

/-- Every iterated tangent bundle of a boundaryless smooth manifold is boundaryless. -/
instance instBoundarylessManifoldIteratedTangentBundle {I : ModelWithCorners 𝕜 E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] :
    ∀ p : ℕ, BoundarylessManifold (iteratedModel p I) (IteratedTangentBundle p I M)
  | 0 => inferInstanceAs (BoundarylessManifold I M)
  | p + 1 =>
    let _ := instBoundarylessManifoldIteratedTangentBundle (I := I) (M := M) p
    inferInstanceAs (BoundarylessManifold (iteratedModel p I).tangent
      (TangentBundle (iteratedModel p I) (IteratedTangentBundle p I M)))

/-- Tangent spaces to the `p`-fold iterated tangent bundle have dimension `2 ^ p * dim M`. -/
theorem finrank_tangentSpace_iteratedTangentBundle {I : ModelWithCorners 𝕜 E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Module.Free 𝕜 E] [Module.Finite 𝕜 E] {p : ℕ} (q : IteratedTangentBundle p I M) :
    Module.finrank 𝕜 (TangentSpace (iteratedModel p I) q) = 2 ^ p * Module.finrank 𝕜 E := by
  rw [TauCeti.finrank_tangentSpace, finrank_iteratedModelVec]

end BundleManifold

/-! ### 3. Projections, fibers, open-chart trivializations, and induced charts -/

section ProjectionsAndFibers

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- Canonical bundle projection `T^(p + 1) M → T^p M`. -/
def iteratedTangentProj [IsManifold I ∞ M] (p : ℕ) :
    IteratedTangentBundle (p + 1) I M → IteratedTangentBundle p I M := TotalSpace.proj

@[simp] theorem iteratedTangentProj_mk [IsManifold I ∞ M] (p : ℕ)
    (x : IteratedTangentBundle p I M) (v : TangentSpace (iteratedModel p I) x) :
    iteratedTangentProj (I := I) (M := M) p (TotalSpace.mk' (IteratedModelVec p E) x v) = x := rfl

/-- Smoothness of the step projection `T^(p + 1) M → T^p M`. -/
theorem contMDiff_iteratedTangentProj [IsManifold I ∞ M] (p : ℕ) (n : ℕ∞ω) :
    ContMDiff (iteratedModel (p + 1) I) (iteratedModel p I) n
      (iteratedTangentProj (I := I) (M := M) p) :=
  (Bundle.contMDiff_proj (TangentSpace (iteratedModel p I)) :
    ContMDiff (iteratedModel p I).tangent (iteratedModel p I) n
      (TotalSpace.proj : TangentBundle (iteratedModel p I) (IteratedTangentBundle p I M) →
        IteratedTangentBundle p I M))

/-- Iterated projection `T^p M → M` down to the base manifold. -/
def iteratedTangentBaseProj [IsManifold I ∞ M] : ∀ p : ℕ, IteratedTangentBundle p I M → M
  | 0 => id
  | p + 1 => iteratedTangentBaseProj p ∘ iteratedTangentProj p

@[simp] theorem iteratedTangentBaseProj_zero [IsManifold I ∞ M] (x : M) :
    iteratedTangentBaseProj (I := I) (M := M) 0 x = x := rfl

@[simp] theorem iteratedTangentBaseProj_succ [IsManifold I ∞ M] (p : ℕ)
    (q : IteratedTangentBundle (p + 1) I M) :
    iteratedTangentBaseProj (I := I) (M := M) (p + 1) q =
      iteratedTangentBaseProj (I := I) (M := M) p (iteratedTangentProj p q) := rfl

/-- Smoothness of the base projection `T^p M → M`. -/
theorem contMDiff_iteratedTangentBaseProj [IsManifold I ∞ M] (p : ℕ) (n : ℕ∞ω) :
    ContMDiff (iteratedModel p I) I n (iteratedTangentBaseProj (I := I) (M := M) p) := by
  induction p with
  | zero => exact (contMDiff_id : ContMDiff I I n (@id M))
  | succ p ih =>
    have hstep : ContMDiff (iteratedModel (p + 1) I) I n
        (iteratedTangentBaseProj (I := I) (M := M) p ∘ iteratedTangentProj p) :=
      ih.comp (contMDiff_iteratedTangentProj p n)
    exact hstep

/-- Decomposition of the tangent bundle `TM` as the union of its fibers `π⁻¹({x})`. -/
theorem iUnion_preimage_tangentProj_singleton :
    (⋃ x : M, (TotalSpace.proj : TangentBundle I M → M) ⁻¹' {x}) = Set.univ :=
  Set.ext fun _ ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_iUnion.2 ⟨_, rfl⟩⟩

/-- Decomposition of `T^(p + 1) M` as the union of its step fibers over `T^p M`. -/
theorem iUnion_preimage_iteratedTangentProj_singleton [IsManifold I ∞ M] (p : ℕ) :
    (⋃ x : IteratedTangentBundle p I M,
      iteratedTangentProj (I := I) (M := M) p ⁻¹' {x}) = Set.univ :=
  Set.ext fun _ ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_iUnion.2 ⟨_, rfl⟩⟩

/-- Decomposition of `T^p M` as the union of its base fibers over `M`. -/
theorem iUnion_preimage_iteratedTangentBaseProj_singleton [IsManifold I ∞ M] (p : ℕ) :
    (⋃ x : M, iteratedTangentBaseProj (I := I) (M := M) p ⁻¹' {x}) = Set.univ :=
  Set.ext fun _ ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_iUnion.2 ⟨_, rfl⟩⟩

/-- Explicit bijection identifying the fiber `π⁻¹({x}) ⊆ TM` with `{x} × T_x M`. -/
def tangentFiberEquiv (x : M) :
    ((TotalSpace.proj : TangentBundle I M → M) ⁻¹' {x}) ≃
      (({x} : Set M) × TangentSpace I x) where
  toFun p := (⟨x, rfl⟩, tangentSpaceCast I p.val.proj x p.val.snd)
  invFun q := ⟨TotalSpace.mk' E x q.2, rfl⟩
  left_inv p := by rcases p with ⟨⟨y, v⟩, hy⟩; change y = x at hy; subst hy; rfl
  right_inv q := by rcases q with ⟨⟨y, hy⟩, v⟩; change y = x at hy; subst hy; rfl

@[simp] theorem tangentFiberEquiv_apply_fst (x : M)
    (p : (TotalSpace.proj : TangentBundle I M → M) ⁻¹' {x}) :
    (tangentFiberEquiv (I := I) x p).1 = ⟨x, rfl⟩ := rfl

@[simp] theorem tangentFiberEquiv_apply_snd (x : M)
    (p : (TotalSpace.proj : TangentBundle I M → M) ⁻¹' {x}) :
    (tangentFiberEquiv (I := I) x p).2 = tangentSpaceCast I p.val.proj x p.val.snd := rfl

@[simp] theorem tangentFiberEquiv_symm_apply (x : M) (q : ({x} : Set M) × TangentSpace I x) :
    ((tangentFiberEquiv (I := I) x).symm q : TangentBundle I M) = TotalSpace.mk' E x q.2 := rfl

/-- Explicit bijection identifying the fiber `(iteratedTangentProj p)⁻¹({x})` with
`{x} × T_x(T^p M)`. -/
def iteratedTangentFiberEquiv [IsManifold I ∞ M] {p : ℕ} (x : IteratedTangentBundle p I M) :
    (iteratedTangentProj (I := I) (M := M) p ⁻¹' {x}) ≃
      (({x} : Set (IteratedTangentBundle p I M)) × TangentSpace (iteratedModel p I) x) :=
  tangentFiberEquiv (I := iteratedModel p I) x

@[simp] theorem iteratedTangentFiberEquiv_apply_fst [IsManifold I ∞ M] {p : ℕ}
    (x : IteratedTangentBundle p I M) (q : iteratedTangentProj (I := I) (M := M) p ⁻¹' {x}) :
    (iteratedTangentFiberEquiv (I := I) x q).1 = ⟨x, rfl⟩ := rfl

@[simp] theorem iteratedTangentFiberEquiv_apply_snd [IsManifold I ∞ M] {p : ℕ}
    (x : IteratedTangentBundle p I M) (q : iteratedTangentProj (I := I) (M := M) p ⁻¹' {x}) :
    (iteratedTangentFiberEquiv (I := I) x q).2 =
      tangentSpaceCast (iteratedModel p I) (iteratedTangentProj p q.val) x q.val.snd := rfl

@[simp] theorem iteratedTangentFiberEquiv_symm_apply [IsManifold I ∞ M] {p : ℕ}
    (x : IteratedTangentBundle p I M)
    (q : ({x} : Set (IteratedTangentBundle p I M)) × TangentSpace (iteratedModel p I) x) :
    ((iteratedTangentFiberEquiv (I := I) x).symm q : IteratedTangentBundle (p + 1) I M) =
      TotalSpace.mk' (IteratedModelVec p E) x q.2 := rfl

end ProjectionsAndFibers

section OpenAndInducedCharts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Fiberwise continuous linear equivalence `T_x M ≃L[𝕜] E` induced by the canonical tangent
trivialization centered at `x₀`, for any `x` in the chart source at `x₀`. -/
def tangentSpaceTrivCLE [IsManifold I 1 M] (x₀ : M) {x : M}
    (hx : x ∈ (chartAt H x₀).source) : TangentSpace I x ≃L[𝕜] E :=
  (trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt 𝕜 x
    (by simpa [TangentBundle.trivializationAt_baseSet] using hx)

@[simp] theorem tangentSpaceTrivCLE_apply [IsManifold I 1 M] (x₀ : M) {x : M}
    (hx : x ∈ (chartAt H x₀).source) (v : TangentSpace I x) :
    tangentSpaceTrivCLE (I := I) x₀ hx v =
      (trivializationAt E (TangentSpace I) x₀ ⟨x, v⟩).2 := rfl

@[simp] theorem tangentSpaceTrivCLE_symm_apply [IsManifold I 1 M] (x₀ : M) {x : M}
    (hx : x ∈ (chartAt H x₀).source) (w : E) :
    (tangentSpaceTrivCLE (I := I) x₀ hx).symm w =
      (trivializationAt E (TangentSpace I) x₀).symm x w := rfl

/-- Fiberwise continuous linear equivalence `T_u U ≃L[𝕜] E` over an open set `U` contained in the
chart source at `x₀`. -/
def tangentSpaceOpenTrivCLE [IsManifold I 1 M] (x₀ : M) {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt H x₀).source) (u : U) : TangentSpace I u ≃L[𝕜] E :=
  (tangentSpaceOpenEquiv (I := I) u).trans (tangentSpaceTrivCLE (I := I) x₀ (hU u.property))

@[simp] theorem tangentSpaceOpenTrivCLE_apply [IsManifold I 1 M] (x₀ : M) {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt H x₀).source) (u : U) (v : TangentSpace I u) :
    tangentSpaceOpenTrivCLE (I := I) x₀ hU u v =
      (trivializationAt E (TangentSpace I) x₀
        ⟨(u : M), tangentSpaceOpenEquiv (I := I) u v⟩).2 := rfl

@[simp] theorem tangentSpaceOpenTrivCLE_symm_apply [IsManifold I 1 M] (x₀ : M) {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt H x₀).source) (u : U) (w : E) :
    (tangentSpaceOpenTrivCLE (I := I) x₀ hU u).symm w =
      (tangentSpaceOpenEquiv (I := I) u).symm
        ((trivializationAt E (TangentSpace I) x₀).symm (u : M) w) := rfl

/-- Canonical smooth diffeomorphism trivializing `T U` onto `U × E` for any open subset `U`
contained in the source of `chartAt H x₀`. -/
def tangentBundleOpenTrivialization [IsManifold I ∞ M] (x₀ : M) {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt H x₀).source) :
    TangentBundle I U ≃ₘ⟮I.tangent, I.prod 𝓘(𝕜, E)⟯ U × E where
  toEquiv :=
    { toFun := fun p ↦ (p.proj, tangentSpaceOpenTrivCLE (I := I) x₀ hU p.proj p.snd)
      invFun := fun q ↦
        TotalSpace.mk' E q.1 ((tangentSpaceOpenTrivCLE (I := I) x₀ hU q.1).symm q.2)
      left_inv := fun p ↦
        TotalSpace.ext rfl (heq_of_eq (ContinuousLinearEquiv.symm_apply_apply _ _))
      right_inv := fun q ↦ Prod.ext rfl (ContinuousLinearEquiv.apply_symm_apply _ _) }
  contMDiff_toFun := by
    let e := trivializationAt E (TangentSpace I : M → Type _) x₀
    have htan : ContMDiff I.tangent I.tangent ∞ (tangentMap I I (Subtype.val : U → M)) :=
      (contMDiff_subtypeVal (I := I) (U := U) (n := ∞)).contMDiff_tangentMap (m := ∞) le_rfl
    have heval : ContMDiff I.tangent (I.prod 𝓘(𝕜, E)) ∞
        (fun p : TangentBundle I U ↦ e (tangentMap I I (Subtype.val : U → M) p)) :=
      e.contMDiffOn.comp_contMDiff htan fun p ↦ by
        rw [TangentBundle.trivializationAt_source]; exact hU p.proj.property
    have hsnd : ContMDiff I.tangent 𝓘(𝕜, E) ∞
        (fun p : TangentBundle I U ↦ (e ⟨(p.proj : M), tangentSpaceOpenEquiv p.proj p.snd⟩).2) := by
      simpa only [tangentMap_subtype_val, Function.comp_def] using contMDiff_snd.comp heval
    refine (Bundle.contMDiff_proj (TangentSpace I : U → Type _)).prodMk ?_
    exact hsnd
  contMDiff_invFun := by
    let e := trivializationAt E (TangentSpace I : M → Type _) x₀
    let invF : U × E → TangentBundle I U := fun q ↦
      TotalSpace.mk' E q.1 ((tangentSpaceOpenTrivCLE (I := I) x₀ hU q.1).symm q.2)
    let g : U × E → TangentBundle I M := fun q ↦ e.toOpenPartialHomeomorph.symm ((q.1 : M), q.2)
    have hg_maps : ∀ q : U × E, ((q.1 : M), q.2) ∈ e.target := fun q ↦ by
      rw [TangentBundle.trivializationAt_target]; exact ⟨hU q.1.property, Set.mem_univ _⟩
    have hg_cmd : ContMDiff (I.prod 𝓘(𝕜, E)) I.tangent ∞ g :=
      e.contMDiffOn_symm.comp_contMDiff
        ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd) hg_maps
    intro q₀
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_fst, ?_⟩
    let eU := trivializationAt E (TangentSpace I : U → Type _) q₀.1
    let eM := trivializationAt E (TangentSpace I : M → Type _) (q₀.1 : M)
    have hM_cmd : ContMDiffAt (I.prod 𝓘(𝕜, E)) 𝓘(𝕜, E) ∞ (fun q : U × E ↦ (eM (g q)).2) q₀ := by
      have hcomp := hg_cmd q₀
      rw [Bundle.contMDiffAt_totalSpace_iff, e.proj_symm_apply (hg_maps q₀)] at hcomp; exact hcomp.2
    refine hM_cmd.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ u : U in 𝓝 q₀.1, u ∈ eU.baseSet :=
      eU.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ q₀.1)
    have h2 : ∀ᶠ u : U in 𝓝 q₀.1, (u : M) ∈ eM.baseSet := continuousAt_subtypeVal.eventually
      (eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ (q₀.1 : M)))
    filter_upwards [continuousAt_fst.eventually
      (h1.and (h2.and (eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) q₀.1)))]
      with q ⟨hqU, hqM, hsymm⟩
    change (eU (invF q)).2 = (eM (g q)).2
    have hq_mem : (q.1 : M) ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]; exact hU q.1.property
    let w : TangentSpace I (q.1 : M) := e.symmL 𝕜 (q.1 : M) q.2
    have hpt_src : (⟨(q.1 : M), w⟩ : TangentBundle I M) ∈ e.source := e.mem_source.2 hq_mem
    have hpt_eq : e ⟨(q.1 : M), w⟩ = ((q.1 : M), q.2) := Prod.ext (e.coe_fst hpt_src) <| by
      rw [← e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hq_mem,
        e.continuousLinearMapAt_symmL hq_mem]
    have hg_eq : g q = ⟨(q.1 : M), w⟩ := e.toOpenPartialHomeomorph.injOn
      (e.toOpenPartialHomeomorph.map_target (hg_maps q)) hpt_src
      ((e.toOpenPartialHomeomorph.right_inv (hg_maps q)).trans hpt_eq.symm)
    have hinv2 : (invF q).snd = eU.symmL 𝕜 q.1 (eM (g q)).2 := by
      apply (tangentSpaceOpenEquiv (I := I) q.1).injective
      change tangentSpaceOpenEquiv (I := I) q.1
        ((tangentSpaceOpenEquiv (I := I) q.1).symm (e.symm (q.1 : M) q.2)) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, hsymm _, hg_eq,
        ← eM.continuousLinearMapAt_apply_of_mem (R := 𝕜) hqM,
        eM.symmL_continuousLinearMapAt hqM, ← e.symmL_apply (R := 𝕜) hq_mem]
    rw [← eU.continuousLinearMapAt_apply_of_mem (R := 𝕜) hqU]
    change eU.continuousLinearMapAt 𝕜 q.1 (invF q).snd = (eM (g q)).2
    rw [hinv2, eU.continuousLinearMapAt_symmL hqU]

@[simp] theorem tangentBundleOpenTrivialization_apply [IsManifold I ∞ M] (x₀ : M) {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt H x₀).source) (p : TangentBundle I U) :
    tangentBundleOpenTrivialization x₀ hU p =
      (p.proj, tangentSpaceOpenTrivCLE (I := I) x₀ hU p.proj p.snd) := rfl

/-- First coordinate of `tangentBundleOpenTrivialization` is the base projection `p.proj`. -/
theorem tangentBundleOpenTrivialization_fst [IsManifold I ∞ M] (x₀ : M) {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt H x₀).source) (p : TangentBundle I U) :
    (tangentBundleOpenTrivialization x₀ hU p).1 = p.proj := rfl

/-- Second coordinate of `tangentBundleOpenTrivialization` is the trivialization fiber vector. -/
theorem tangentBundleOpenTrivialization_snd [IsManifold I ∞ M] (x₀ : M) {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt H x₀).source) (p : TangentBundle I U) :
    (tangentBundleOpenTrivialization x₀ hU p).2 =
      (trivializationAt E (TangentSpace I) x₀
        ⟨(p.proj : M), tangentSpaceOpenEquiv (I := I) p.proj p.snd⟩).2 := rfl

@[simp] theorem tangentBundleOpenTrivialization_symm_apply [IsManifold I ∞ M] (x₀ : M)
    {U : Opens M} (hU : (U : Set M) ⊆ (chartAt H x₀).source) (q : U × E) :
    (tangentBundleOpenTrivialization x₀ hU).symm q =
      TotalSpace.mk' E q.1 ((tangentSpaceOpenTrivCLE (I := I) x₀ hU q.1).symm q.2) := rfl

/-- Source equality for the induced chart `chartAt (ModelProd H E) q` as
`π⁻¹((chartAt H q.proj).source)`. -/
theorem chartAt_tangentBundle_source [IsManifold I 1 M] (q : TangentBundle I M) :
    (chartAt (ModelProd H E) q).source =
      (TotalSpace.proj : TangentBundle I M → M) ⁻¹' (chartAt H q.proj).source :=
  Set.ext fun p ↦ TangentBundle.mem_chart_source_iff p q

/-- The induced tangent-bundle chart centered at `q : TM` acts on `p : TM` via the base chart
`chartAt H q.proj` and the tangent coordinate change `tangentCoordChange I p.proj q.proj`. -/
theorem chartAt_tangentBundle_apply [IsManifold I 1 M] (p q : TangentBundle I M) :
    chartAt (ModelProd H E) q p =
      (chartAt H q.proj p.proj, tangentCoordChange I p.proj q.proj p.proj p.snd) :=
  Prod.ext (TangentBundle.coe_chartAt_fst p q) TangentBundle.coe_chartAt_snd

/-- Source equality for the extended tangent-bundle chart `extChartAt I.tangent q`. -/
theorem extChartAt_tangentBundle_source [IsManifold I 1 M] (q : TangentBundle I M) :
    (extChartAt I.tangent q).source =
      (TotalSpace.proj : TangentBundle I M → M) ⁻¹' (extChartAt I q.proj).source := by
  ext p; rw [Set.mem_preimage, extChartAt_source, extChartAt_source]
  exact TangentBundle.mem_chart_source_iff p q

/-- The extended tangent-bundle chart centered at `q : TM` evaluates at `p : TM` as
`(extChartAt I q.proj p.proj, tangentCoordChange I p.proj q.proj p.proj p.2)`. -/
theorem extChartAt_tangentBundle_apply [IsManifold I 1 M] (p q : TangentBundle I M) :
    extChartAt I.tangent q p =
      (extChartAt I q.proj p.proj, tangentCoordChange I p.proj q.proj p.proj p.snd) :=
  congrArg I.tangent (chartAt_tangentBundle_apply p q)

/-- When `p` and `q` lie in the same fiber, `extChartAt I.tangent q p` preserves the fiber vector
`p.2` verbatim. -/
theorem extChartAt_tangentBundle_apply_same_base [IsManifold I 1 M] {x : M}
    (v w : TangentSpace I x) :
    extChartAt I.tangent (TotalSpace.mk' E x w) (TotalSpace.mk' E x v) =
      (extChartAt I x x, v) := by
  rw [extChartAt_tangentBundle_apply]
  exact Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source x))

end OpenAndInducedCharts

section FiniteCoordInducedCharts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Finite-coordinate flattening of the extended tangent-bundle chart when `E = Fin n → 𝕜`. -/
theorem finTwoMulEquivProd_symm_extChartAt_tangentBundle (n : ℕ)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 (Fin n → 𝕜) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : TangentBundle I M) :
    (finTwoMulEquivProd 𝕜 n).symm (extChartAt I.tangent q p) =
      (finTwoMulEquivProd 𝕜 n).symm
        (extChartAt I q.proj p.proj, tangentCoordChange I p.proj q.proj p.proj p.snd) :=
  congrArg (finTwoMulEquivProd 𝕜 n).symm (extChartAt_tangentBundle_apply p q)

/-- Coordinatewise formula for the flattened extended tangent-bundle chart in `Fin (2 * n) → 𝕜`. -/
theorem finTwoMulEquivProd_symm_extChartAt_tangentBundle_apply (n : ℕ)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 (Fin n → 𝕜) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : TangentBundle I M) (i : Fin (2 * n)) :
    (finTwoMulEquivProd 𝕜 n).symm (extChartAt I.tangent q p) i =
      Fin.append (extChartAt I q.proj p.proj) (tangentCoordChange I p.proj q.proj p.proj p.snd)
        (Fin.cast (two_mul n) i) := by
  rw [finTwoMulEquivProd_symm_extChartAt_tangentBundle, finTwoMulEquivProd_symm_apply]

end FiniteCoordInducedCharts

/-! ### 4. Iterated tangent maps, diffeomorphism lifts, and higher-order curve lifts -/

section IteratedMaps

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u} [TopologicalSpace H]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {H' : Type w} [TopologicalSpace H']

/-- The `p`-fold iterated tangent map `D^p f : T^p M → T^p N` defined recursively via Mathlib's
`tangentMap`. -/
def iteratedTangentMap (p : ℕ) (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {N : Type w} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (f : M → N) : IteratedTangentBundle p I M → IteratedTangentBundle p J N :=
  match p with
  | 0 => f
  | p + 1 =>
    (tangentMap (iteratedModel p I) (iteratedModel p J) (iteratedTangentMap p I J f) :
      TangentBundle (iteratedModel p I) (IteratedTangentBundle p I M) →
        TangentBundle (iteratedModel p J) (IteratedTangentBundle p J N))

/-- The `p`-fold iterated curve velocity lift `γ^(p) : 𝕜 → T^p M`, defined recursively via
`TauCeti.Manifold.curveVelocityLift`. -/
def iteratedCurveVelocityLift (p : ℕ) (I : ModelWithCorners 𝕜 E H)
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (γ : 𝕜 → M) : 𝕜 → IteratedTangentBundle p I M :=
  match p with
  | 0 => γ
  | p + 1 =>
    (curveVelocityLift (iteratedModel p I) (iteratedCurveVelocityLift p I γ) :
      𝕜 → TangentBundle (iteratedModel p I) (IteratedTangentBundle p I M))

section Lemmas

variable {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type w} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

@[simp] theorem iteratedTangentMap_zero (f : M → N) : iteratedTangentMap 0 I J f = f := rfl

@[simp] theorem iteratedTangentMap_succ (p : ℕ) (f : M → N) :
    iteratedTangentMap (p + 1) I J f =
      tangentMap (iteratedModel p I) (iteratedModel p J) (iteratedTangentMap p I J f) := rfl

@[simp] theorem iteratedTangentMap_id (p : ℕ) : iteratedTangentMap p I I (@id M) = id := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hstep :
        tangentMap (iteratedModel p I) (iteratedModel p I) (iteratedTangentMap p I I (@id M)) =
          (@id (TangentBundle (iteratedModel p I) (IteratedTangentBundle p I M))) := by
      rw [ih, tangentMap_id]
    exact hstep

/-- The step projection intertwines `D^(p + 1) f` with `D^p f`. -/
theorem iteratedTangentProj_iteratedTangentMap (p : ℕ) (f : M → N)
    (q : IteratedTangentBundle (p + 1) I M) :
    iteratedTangentProj p (iteratedTangentMap (p + 1) I J f q) =
      iteratedTangentMap p I J f (iteratedTangentProj p q) := rfl

@[simp] theorem iteratedTangentBaseProj_iteratedTangentMap (p : ℕ) (f : M → N)
    (q : IteratedTangentBundle p I M) :
    iteratedTangentBaseProj p (iteratedTangentMap p I J f q) =
      f (iteratedTangentBaseProj p q) := by
  induction p with
  | zero => rfl
  | succ p ih => exact ih (iteratedTangentProj p q)

@[simp] theorem iteratedCurveVelocityLift_zero (γ : 𝕜 → M) :
    iteratedCurveVelocityLift 0 I γ = γ := rfl

@[simp] theorem iteratedCurveVelocityLift_succ (p : ℕ) (γ : 𝕜 → M) :
    iteratedCurveVelocityLift (p + 1) I γ =
      curveVelocityLift (iteratedModel p I) (iteratedCurveVelocityLift p I γ) := rfl

/-- Projecting `γ^(p + 1)(t)` along the step projection recovers `γ^(p)(t)`. -/
theorem iteratedTangentProj_iteratedCurveVelocityLift (p : ℕ) (γ : 𝕜 → M) (t : 𝕜) :
    iteratedTangentProj p (iteratedCurveVelocityLift (p + 1) I γ t) =
      iteratedCurveVelocityLift p I γ t := by
  have h := curveVelocityLift_proj (I := iteratedModel p I) (iteratedCurveVelocityLift p I γ) t
  exact h

@[simp] theorem iteratedTangentBaseProj_iteratedCurveVelocityLift (p : ℕ) (γ : 𝕜 → M) (t : 𝕜) :
    iteratedTangentBaseProj p (iteratedCurveVelocityLift p I γ t) = γ t := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [iteratedTangentBaseProj_succ, iteratedTangentProj_iteratedCurveVelocityLift, ih]

end Lemmas

end IteratedMaps

end TauCeti.Manifold

namespace ContMDiff

open TauCeti.Manifold

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type w} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type w} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Regularity transfer for iterated tangent maps: if `f` is `C^n` with `m + p ≤ n`, then
`D^p f : T^p M → T^p N` is `C^m`. -/
theorem iteratedTangentMap {p : ℕ} {m n : ℕ∞ω} {f : M → N}
    (hf : ContMDiff I J n f) (hmp : m + p ≤ n) :
    ContMDiff (iteratedModel p I) (iteratedModel p J) m
      (TauCeti.Manifold.iteratedTangentMap p I J f) := by
  induction p generalizing m with
  | zero => exact (hf.of_le (by simpa only [Nat.cast_zero, add_zero] using hmp) : ContMDiff I J m f)
  | succ p ih =>
    have hm1p : (m + 1) + p ≤ n := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hmp
    have hstep : ContMDiff (iteratedModel p I).tangent (iteratedModel p J).tangent m
        (tangentMap (iteratedModel p I) (iteratedModel p J)
          (TauCeti.Manifold.iteratedTangentMap p I J f)) :=
      (ih hm1p).contMDiff_tangentMap le_rfl
    exact hstep

/-- Regularity of the `p`-fold velocity lift: if `γ : 𝕜 → M` is `C^n` with `m + p ≤ n`, then
`γ^(p) : 𝕜 → T^p M` is `C^m`. -/
theorem iteratedCurveVelocityLift {p : ℕ} {m n : ℕ∞ω} {γ : 𝕜 → M}
    (hγ : ContMDiff 𝓘(𝕜, 𝕜) I n γ) (hmp : m + p ≤ n) :
    ContMDiff 𝓘(𝕜, 𝕜) (iteratedModel p I) m
      (TauCeti.Manifold.iteratedCurveVelocityLift p I γ) := by
  induction p generalizing m with
  | zero =>
    exact (hγ.of_le (by simpa only [Nat.cast_zero, add_zero] using hmp) : ContMDiff 𝓘(𝕜, 𝕜) I m γ)
  | succ p ih =>
    have hm1p : (m + 1) + p ≤ n := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hmp
    have hprev := (ih hm1p).contMDiffOn (s := Set.univ)
    have hstep : ContMDiff 𝓘(𝕜, 𝕜) (iteratedModel p I).tangent m
        (curveVelocityLift (iteratedModel p I)
          (TauCeti.Manifold.iteratedCurveVelocityLift p I γ)) := by
      rw [← contMDiffOn_univ, ← curveVelocityLiftWithin_univ]
      exact hprev.contMDiffOn_curveVelocityLiftWithin le_rfl uniqueMDiffOn_univ
    exact hstep

end ContMDiff

namespace TauCeti.Manifold

section IteratedCompositions

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type w} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {G : Type w'} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H'' : Type w'} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type w} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {P : Type w'} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]

/-- Functoriality of `iteratedTangentMap` under composition for `C^p` maps. -/
theorem iteratedTangentMap_comp {p : ℕ} {g : N → P} {f : M → N}
    (hg : ContMDiff J K p g) (hf : ContMDiff I J p f) :
    iteratedTangentMap p I K (g ∘ f) =
      iteratedTangentMap p J K g ∘ iteratedTangentMap p I J f := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hp : (p : ℕ∞ω) ≤ ((p + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
    have h1p : (1 : ℕ∞ω) + p ≤ ((p + 1 : ℕ) : ℕ∞ω) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
    have hstep :
        tangentMap (iteratedModel p I) (iteratedModel p K) (iteratedTangentMap p I K (g ∘ f)) =
          tangentMap (iteratedModel p J) (iteratedModel p K) (iteratedTangentMap p J K g) ∘
            tangentMap (iteratedModel p I) (iteratedModel p J) (iteratedTangentMap p I J f) := by
      rw [ih (hg.of_le hp) (hf.of_le hp)]
      exact tangentMap_comp ((hg.iteratedTangentMap h1p).mdifferentiable one_ne_zero)
        ((hf.iteratedTangentMap h1p).mdifferentiable one_ne_zero)
    exact hstep

/-- Iterated tangent maps carry iterated curve velocity lifts to iterated curve velocity lifts
of the image curve under `C^p` regularity. -/
theorem iteratedTangentMap_iteratedCurveVelocityLift {p : ℕ} {f : M → N} {γ : 𝕜 → M}
    (hf : ContMDiff I J p f) (hγ : ContMDiff 𝓘(𝕜, 𝕜) I p γ) (t : 𝕜) :
    iteratedTangentMap p I J f (iteratedCurveVelocityLift p I γ t) =
      iteratedCurveVelocityLift p J (f ∘ γ) t := by
  induction p generalizing t with
  | zero => rfl
  | succ p ih =>
    have hp : (p : ℕ∞ω) ≤ ((p + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
    have h1p : (1 : ℕ∞ω) + p ≤ ((p + 1 : ℕ) : ℕ∞ω) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
    have heq : iteratedTangentMap p I J f ∘ iteratedCurveVelocityLift p I γ =
        iteratedCurveVelocityLift p J (f ∘ γ) := funext (ih (hf.of_le hp) (hγ.of_le hp))
    have hstep :
        tangentMap (iteratedModel p I) (iteratedModel p J) (iteratedTangentMap p I J f)
            (curveVelocityLift (iteratedModel p I) (iteratedCurveVelocityLift p I γ) t) =
          curveVelocityLift (iteratedModel p J) (iteratedCurveVelocityLift p J (f ∘ γ)) t := by
      rw [← heq]
      exact tangentMap_curveVelocityLift
        (((hf.iteratedTangentMap h1p).mdifferentiable one_ne_zero)
          (iteratedCurveVelocityLift p I γ t))
        (((hγ.iteratedCurveVelocityLift h1p).mdifferentiable one_ne_zero) t)
    exact hstep

end IteratedCompositions

end TauCeti.Manifold

namespace Diffeomorph

open TauCeti.Manifold

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type w} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {G : Type w'} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H'' : Type w'} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type w} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {P : Type w'} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]

/-- The `p`-fold iterated tangent lift `D^p h : T^p M ≃ₘ T^p N` of a smooth diffeomorphism
`h : M ≃ₘ⟮I, J⟯ N`. -/
protected def iteratedTangent (p : ℕ) (h : M ≃ₘ⟮I, J⟯ N) :
    IteratedTangentBundle p I M ≃ₘ⟮iteratedModel p I, iteratedModel p J⟯
      IteratedTangentBundle p J N :=
  match p with
  | 0 => h
  | p + 1 =>
    ((Diffeomorph.iteratedTangent p h).tangent :
      TangentBundle (iteratedModel p I) (IteratedTangentBundle p I M) ≃ₘ⟮
        (iteratedModel p I).tangent, (iteratedModel p J).tangent⟯
        TangentBundle (iteratedModel p J) (IteratedTangentBundle p J N))

@[simp] theorem coe_iteratedTangent (p : ℕ) (h : M ≃ₘ⟮I, J⟯ N) :
    ⇑(h.iteratedTangent p) = iteratedTangentMap p I J h := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hstep : ⇑(h.iteratedTangent p).tangent =
        tangentMap (iteratedModel p I) (iteratedModel p J) (iteratedTangentMap p I J h) := by
      rw [Diffeomorph.coe_tangent, ih]
    exact hstep

@[simp] theorem iteratedTangent_symm (p : ℕ) (h : M ≃ₘ⟮I, J⟯ N) :
    (h.iteratedTangent p).symm = h.symm.iteratedTangent p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hstep : (h.iteratedTangent p).tangent.symm = (h.symm.iteratedTangent p).tangent := by
      rw [Diffeomorph.tangent_symm, ih]
    exact hstep

@[simp] theorem iteratedTangent_refl (p : ℕ) :
    (Diffeomorph.refl I M ∞).iteratedTangent p =
      Diffeomorph.refl (iteratedModel p I) (IteratedTangentBundle p I M) ∞ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hstep : ((Diffeomorph.refl I M ∞).iteratedTangent p).tangent =
        Diffeomorph.refl (iteratedModel p I).tangent
          (TangentBundle (iteratedModel p I) (IteratedTangentBundle p I M)) ∞ := by
      rw [ih, Diffeomorph.tangent_refl]
    exact hstep

@[simp] theorem iteratedTangent_trans (p : ℕ) (h : M ≃ₘ⟮I, J⟯ N) (g : N ≃ₘ⟮J, K⟯ P) :
    (h.trans g).iteratedTangent p = (h.iteratedTangent p).trans (g.iteratedTangent p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hstep : ((h.trans g).iteratedTangent p).tangent =
        (h.iteratedTangent p).tangent.trans (g.iteratedTangent p).tangent := by
      rw [ih, Diffeomorph.tangent_trans]
    exact hstep

/-- Smooth diffeomorphisms transport iterated curve velocity lifts to iterated curve velocity
lifts of the image curve. -/
theorem iteratedTangent_iteratedCurveVelocityLift {p : ℕ} (h : M ≃ₘ⟮I, J⟯ N)
    {γ : 𝕜 → M} (hγ : ContMDiff 𝓘(𝕜, 𝕜) I p γ) (t : 𝕜) :
    h.iteratedTangent p (iteratedCurveVelocityLift p I γ t) =
      iteratedCurveVelocityLift p J (h ∘ γ) t := by
  rw [coe_iteratedTangent]
  exact iteratedTangentMap_iteratedCurveVelocityLift (h.contMDiff.of_le (by simp)) hγ t

end Diffeomorph

/-! ### 5. Non-vacuity and separation witnesses -/

namespace TauCeti.Manifold

section Witnesses

/-- Nontrivial closed `1`-manifold witness (`Circle`): `IteratedTangentBundle p (𝓡 1) Circle` is
nonempty and has `2 ^ p`-dimensional tangent spaces (`4`-dimensional at `p = 2`). -/
theorem finrank_tangentSpace_iteratedTangentBundle_circle (p : ℕ) :
    Nonempty (IteratedTangentBundle p (𝓡 1) Circle) ∧
      (∀ q : IteratedTangentBundle p (𝓡 1) Circle,
        Module.finrank ℝ (TangentSpace (iteratedModel p (𝓡 1)) q) = 2 ^ p) ∧
      (∀ q : IteratedTangentBundle 2 (𝓡 1) Circle,
        Module.finrank ℝ (TangentSpace (iteratedModel 2 (𝓡 1)) q) = 4) := by
  refine ⟨⟨iteratedCurveVelocityLift p (𝓡 1) Circle.exp 0⟩, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [finrank_tangentSpace_iteratedTangentBundle, finrank_euclideanSpace_fin, mul_one]
  · rw [finrank_tangentSpace_iteratedTangentBundle, finrank_euclideanSpace_fin]; norm_num

/-- Nontrivial closed `2`-manifold witness (`S²`): the `p`-fold iterated tangent bundle of the unit
`2`-sphere is nonempty and has `(2 ^ p * 2)`-dimensional tangent spaces (`8` at `p = 2`). -/
theorem finrank_tangentSpace_iteratedTangentBundle_sphereTwo (p : ℕ) :
    Nonempty (IteratedTangentBundle p (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (∀ q : IteratedTangentBundle p (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Module.finrank ℝ (TangentSpace (iteratedModel p (𝓡 2)) q) = 2 ^ p * 2) ∧
      (∀ q : IteratedTangentBundle 2 (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Module.finrank ℝ (TangentSpace (iteratedModel 2 (𝓡 2)) q) = 8) := by
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨⟨iteratedCurveVelocityLift p (𝓡 2) (fun _ : ℝ ↦ x₀) 0⟩, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [finrank_tangentSpace_iteratedTangentBundle, finrank_euclideanSpace_fin]
  · rw [finrank_tangentSpace_iteratedTangentBundle, finrank_euclideanSpace_fin]; norm_num

/-- Coordinate-model `2`-manifold witness (`Fin 2 → ℝ`): tangent spaces of `T^p (Fin 2 → ℝ)` have
dimension `2 ^ p * 2`. -/
theorem finrank_tangentSpace_iteratedTangentBundle_finTwo (p : ℕ)
    (q : IteratedTangentBundle p 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)) :
    Module.finrank ℝ (TangentSpace (iteratedModel p 𝓘(ℝ, Fin 2 → ℝ)) q) = 2 ^ p * 2 := by
  rw [finrank_tangentSpace_iteratedTangentBundle, Module.finrank_fin_fun]

/-- Separation witness on `ℝ`: there exists a smooth curve `γ : ℝ → ℝ` whose first and second
derivatives at `0` differ, separating first-order and second-order velocity lifts. -/
theorem exists_smooth_curve_first_ne_second_deriv :
    ∃ γ : ℝ → ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ γ ∧
      deriv γ 0 ≠ deriv (deriv γ) 0 ∧
      ((iteratedCurveVelocityLift 2 𝓘(ℝ) γ 0).snd : ℝ × ℝ).1 ≠
        ((iteratedCurveVelocityLift 2 𝓘(ℝ) γ 0).snd : ℝ × ℝ).2 := by
  let γ : ℝ → ℝ := fun t ↦ t ^ 2
  have hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ γ := (contDiff_id.pow 2).contMDiff
  have hd : deriv γ = fun t : ℝ ↦ 2 * t := funext fun t ↦ by simp [γ]
  refine ⟨γ, hγ, by simp [hd], ?_⟩
  have hη_cmd : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent 1 (curveVelocityLift 𝓘(ℝ) γ) := by
    have h := hγ.iteratedCurveVelocityLift (p := 1) (m := 1) (by simp)
    exact h
  have hchart := hasDerivAt_extChartAt_comp_curve
    (hasMFDerivAt_curveVelocity ((hη_cmd.mdifferentiable one_ne_zero) 0))
  have hcomp : extChartAt 𝓘(ℝ).tangent (curveVelocityLift 𝓘(ℝ) γ 0) ∘
      curveVelocityLift 𝓘(ℝ) γ = fun t : ℝ ↦ (t ^ 2, 2 * t) := funext fun t ↦ by
    rw [Function.comp_apply, extChartAt_tangentBundle_apply]
    simp only [curveVelocityLift_proj, curveVelocityLift_snd, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, curveVelocity_eq_deriv, hd,
      TangentBundle.coordChange_model_space, one_apply_eq_self]
    rfl
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ (t ^ 2, 2 * t)) ((0 : ℝ), (2 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    exact h1.prodMk h2
  rw [hcomp] at hchart
  have hsnd : ((curveVelocityLift 𝓘(ℝ).tangent (curveVelocityLift 𝓘(ℝ) γ) 0).snd : ℝ × ℝ) =
      ((0 : ℝ), (2 : ℝ)) := by
    rw [curveVelocityLift_snd]; exact hchart.unique hderiv0
  have hw : ((iteratedCurveVelocityLift 2 𝓘(ℝ) γ 0).snd : ℝ × ℝ) = ((0 : ℝ), (2 : ℝ)) := hsnd
  rw [hw]
  exact (two_ne_zero (α := ℝ)).symm

end Witnesses

end TauCeti.Manifold

end
