/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde

/-!
# Fréchet Sequence Spaces, Weighted Shifts, and Diagonal Rescaling Conjugacy

Index-polymorphic Fréchet sequence spaces (`SequenceSpace.IsFrechetSequenceSpace`), bilateral (`ℤ`)
and unilateral (`ℕ`) canonical-vector bases (`SequenceSpace.HasBilateralBasisInt`,
`SequenceSpace.HasCanonicalBasisNat`), Banach–Steinhaus partial-sum and coordinate equicontinuity,
closed-graph weighted shifts with exact iterate formulas, and diagonal rescaling conjugacy
(`SequenceSpace.shiftWeightCocycle`, `SequenceSpace.DiagRescale`, `SequenceSpace.diagRescaleEquiv`).

## Main declarations

* `IsFrechetSpace.continuous_of_isClosed_graph` and
  `IsFrechetSpace.continuousLinearEquivOfBijective`.
* `SequenceSpace.IsFrechetSequenceSpace`, `SequenceSpace.HasBilateralBasisInt`,
  `SequenceSpace.HasCanonicalBasisNat` and Banach–Steinhaus partial-sum/coordinate equicontinuity.
* `SequenceSpace.biBackwardShiftCLM`, `SequenceSpace.biBackwardShiftCLE`,
  `SequenceSpace.biForwardShiftCLM`, `SequenceSpace.biForwardShiftCLE`,
  `SequenceSpace.uniBackwardShiftCLM`, `SequenceSpace.uniForwardShiftCLM`, and `*_pow_e`.
* `SequenceSpace.shiftWeightCocycle`, `SequenceSpace.DiagRescale`, `SequenceSpace.diagRescaleEquiv`,
  `SequenceSpace.diagRescaleEquiv_comp_unweighted_eq_weighted`.

## References

* Nilson C. Bernardes Jr., Félix Martínez-Giménez, Francisco Rodenas, *On Notions of Expansivity
  for Operators on Locally Convex Spaces*, arXiv:2509.12410 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Topology UniformSpace
open scoped BigOperators ComplexOrder NNReal Uniformity

/-! ### Section 1: Fréchet Closed Graph and Inverse Mapping Theorems -/

section FrechetClosedGraph

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]

private lemma isScalarTower_real_of_rcLike {M : Type*} [AddCommGroup M] [Module 𝕜 M] :
    let _ : Module ℝ M := Module.compHom M (algebraMap ℝ 𝕜)
    IsScalarTower ℝ 𝕜 M := by
  let _ : Module ℝ M := Module.compHom M (algebraMap ℝ 𝕜)
  exact ⟨fun r c x ↦ by
    rw [Algebra.smul_def]
    change (algebraMap ℝ 𝕜 r * c) • x = algebraMap ℝ 𝕜 r • (c • x); rw [mul_smul]⟩

/-- **Closed Graph Theorem for Fréchet spaces**: every `𝕜`-linear map `T : E →ₗ[𝕜] F` with closed
graph between Fréchet spaces over `[RCLike 𝕜]` is continuous. -/
theorem IsFrechetSpace.continuous_of_isClosed_graph [hE : IsFrechetSpace 𝕜 E]
    [hF : IsFrechetSpace 𝕜 F] (T : E →ₗ[𝕜] F) (hT : IsClosed (T.graph : Set (E × F))) :
    Continuous T := by
  have := hE.isUniformAddGroup; have := hE.firstCountableTopology; have := hE.baireSpace
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 E := isScalarTower_real_of_rcLike (𝕜 := 𝕜)
  have := hF.isUniformAddGroup; have := hF.firstCountableTopology; have := hF.completeSpace
  have : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  let : Module ℝ F := Module.compHom F (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 F := isScalarTower_real_of_rcLike (𝕜 := 𝕜)
  have : LocallyConvexSpace ℝ F := hF.locallyConvexSpace
  have : WebbedSpace 𝕜 F := WebbedSpace.of_complete_firstCountable_polynormable
  exact T.continuous_of_isClosed_graph_webbed hT

/-- Automatic continuity of `T : E →ₗ[𝕜] F` between Fréchet spaces when `F` is separated by
continuous linear maps `φ : ι → F →L[𝕜] G` into a Hausdorff space `G`. -/
theorem IsFrechetSpace.continuous_of_pointwise_coord_continuous {ι G : Type*} [AddCommMonoid G]
    [Module 𝕜 G] [TopologicalSpace G] [T2Space G] [IsFrechetSpace 𝕜 E] [IsFrechetSpace 𝕜 F]
    (φ : ι → F →L[𝕜] G) (hφ_inj : Function.Injective (fun y i ↦ φ i y)) (T : E →ₗ[𝕜] F)
    (hT : ∀ i, Continuous fun x : E ↦ φ i (T x)) : Continuous T := by
  refine IsFrechetSpace.continuous_of_isClosed_graph T ?_
  have hgraph : (T.graph : Set (E × F)) = ⋂ i : ι, {p : E × F | φ i (T p.1) = φ i p.2} := by
    ext ⟨x, y⟩; simp only [mem_iInter, mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_graph_iff]
    exact ⟨fun h i ↦ by rw [h], fun h ↦ hφ_inj (funext fun i ↦ (h i).symm)⟩
  rw [hgraph]; exact isClosed_iInter fun i ↦
    isClosed_eq ((hT i).comp continuous_fst) ((φ i).continuous.comp continuous_snd)

private lemma continuous_symm_of_bijective [IsFrechetSpace 𝕜 E] [IsFrechetSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : Function.Bijective T) :
    Continuous (LinearEquiv.ofBijective T.toLinearMap hT).symm := by
  let e : E ≃ₗ[𝕜] F := LinearEquiv.ofBijective T.toLinearMap hT
  refine IsFrechetSpace.continuous_of_isClosed_graph e.symm.toLinearMap ?_
  have := IsFrechetSpace.t2Space (𝕜 := 𝕜) (E := F)
  have hgraph : (e.symm.toLinearMap.graph : Set (F × E)) = {p : F × E | T p.2 = p.1} := by
    ext ⟨y, x⟩; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ by rw [hx]; exact e.apply_symm_apply y,
      fun hy ↦ by rw [← hy]; exact (e.symm_apply_apply x).symm⟩
  rw [hgraph]; exact isClosed_eq (T.continuous.comp continuous_snd) continuous_fst

/-- **Banach–Schauder Inverse Mapping Theorem for Fréchet spaces**: every bijective continuous
linear map `T : E →L[𝕜] F` between Fréchet spaces over `[RCLike 𝕜]` upgrades to `E ≃L[𝕜] F`. -/
noncomputable def IsFrechetSpace.continuousLinearEquivOfBijective [IsFrechetSpace 𝕜 E]
    [IsFrechetSpace 𝕜 F] (T : E →L[𝕜] F) (hT : Function.Bijective T) : E ≃L[𝕜] F :=
  { toLinearEquiv := LinearEquiv.ofBijective T.toLinearMap hT
    continuous_toFun := T.continuous, continuous_invFun := continuous_symm_of_bijective T hT }

@[simp, grind =] theorem IsFrechetSpace.continuousLinearEquivOfBijective_apply
    [IsFrechetSpace 𝕜 E] [IsFrechetSpace 𝕜 F] (T : E →L[𝕜] F) (hT : Function.Bijective T) (x : E) :
    IsFrechetSpace.continuousLinearEquivOfBijective T hT x = T x := (rfl)

@[simp, grind =] theorem IsFrechetSpace.continuousLinearEquivOfBijective_toContinuousLinearMap
    [IsFrechetSpace 𝕜 E] [IsFrechetSpace 𝕜 F] (T : E →L[𝕜] F) (hT : Function.Bijective T) :
    (IsFrechetSpace.continuousLinearEquivOfBijective T hT : E →L[𝕜] F) = T := by
  ext x; exact (rfl)

end FrechetClosedGraph

namespace SequenceSpace

/-! ### Section 2: Index-Polymorphic Fréchet Sequence Spaces -/

/-- An index-polymorphic **Fréchet sequence space** (FK-space) over `J` with scalar field `𝕜` is a
Fréchet space `E` equipped with continuous coordinate functionals `coord : J → E →L[𝕜] 𝕜` that
jointly separate points of `E`. -/
class IsFrechetSequenceSpace (𝕜 : Type*) [RCLike 𝕜] (J : Type*) (E : Type*)
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] extends IsFrechetSpace 𝕜 E where
  /-- The `j`-th continuous coordinate evaluation functional `E →L[𝕜] 𝕜`. -/
  coord : J → E →L[𝕜] 𝕜
  /-- Coordinate evaluations jointly determine vectors in `E`. -/
  coord_injective : Function.Injective (fun x : E ↦ fun j : J ↦ coord j x)

/-- Coordinate evaluation `coord j x` with explicit scalar, index, and carrier parameters. -/
abbrev seqCoord (𝕜 J : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSequenceSpace 𝕜 J E] : J → E →L[𝕜] 𝕜 :=
  IsFrechetSequenceSpace.coord (𝕜 := 𝕜) (J := J) (E := E)

section IsFrechetSequenceSpaceAPI
variable {𝕜 J E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 J E]

/-- Coordinate extensionality in a Fréchet sequence space. -/
theorem IsFrechetSequenceSpace.ext {x y : E} (h : ∀ j : J, seqCoord 𝕜 J j x = seqCoord 𝕜 J j y) :
    x = y := IsFrechetSequenceSpace.coord_injective (𝕜 := 𝕜) (J := J) (E := E) (funext h)

theorem IsFrechetSequenceSpace.eq_zero_iff {x : E} : x = 0 ↔ ∀ j : J, seqCoord 𝕜 J j x = 0 :=
  ⟨fun hx j ↦ by rw [hx, map_zero],
   fun h ↦ IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := J) fun j ↦ by simp [h j]⟩

/-- Any linear map from a Fréchet space `F` into a Fréchet sequence space `E` whose coordinate
compositions are continuous is automatically continuous. -/
theorem IsFrechetSequenceSpace.continuous_of_coord_continuous {F : Type*} [AddCommGroup F]
    [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F] (T : F →ₗ[𝕜] E)
    (hT : ∀ j : J, Continuous fun y : F ↦ seqCoord 𝕜 J j (T y)) : Continuous T :=
  IsFrechetSpace.continuous_of_pointwise_coord_continuous (seqCoord 𝕜 J (E := E))
    (IsFrechetSequenceSpace.coord_injective (𝕜 := 𝕜) (J := J) (E := E)) T hT
end IsFrechetSequenceSpaceAPI

/-- Any bijective linear map between Fréchet sequence spaces whose forward coordinate compositions
are continuous upgrades automatically to a `ContinuousLinearEquiv`. -/
noncomputable def IsFrechetSequenceSpace.continuousLinearEquivOfCoordBijective
    {𝕜 J₁ J₂ E₁ E₂ : Type*} [RCLike 𝕜] [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁]
    [IsFrechetSequenceSpace 𝕜 J₁ E₁] [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂]
    [IsFrechetSequenceSpace 𝕜 J₂ E₂] (T : E₁ →ₗ[𝕜] E₂) (hbij : Function.Bijective T)
    (hT : ∀ j : J₂, Continuous fun x : E₁ ↦ seqCoord 𝕜 J₂ j (T x)) : E₁ ≃L[𝕜] E₂ :=
  IsFrechetSpace.continuousLinearEquivOfBijective
    ⟨T, IsFrechetSequenceSpace.continuous_of_coord_continuous (𝕜 := 𝕜) (J := J₂) T hT⟩ hbij

@[simp, grind =] theorem IsFrechetSequenceSpace.continuousLinearEquivOfCoordBijective_apply
    {𝕜 J₁ J₂ E₁ E₂ : Type*} [RCLike 𝕜] [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁]
    [IsFrechetSequenceSpace 𝕜 J₁ E₁] [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂]
    [IsFrechetSequenceSpace 𝕜 J₂ E₂] (T : E₁ →ₗ[𝕜] E₂) (hbij : Function.Bijective T)
    (hT : ∀ j : J₂, Continuous fun x : E₁ ↦ seqCoord 𝕜 J₂ j (T x)) (x : E₁) :
    IsFrechetSequenceSpace.continuousLinearEquivOfCoordBijective
      (J₁ := J₁) (J₂ := J₂) T hbij hT x = T x := (rfl)

/-! ### Section 3: Canonical Bilateral (`ℤ`) and Unilateral (`ℕ`) Bases & Equicontinuity -/

/-- A Fréchet sequence space `E` over `ℤ` has the **canonical bilateral basis** `(e_j)_{j ∈ ℤ}` if
it contains canonical unit vectors `e : ℤ → E` with `coord i (e j) = δ_{i,j}` such that the
two-sided partial sums `∑ j ∈ Finset.Icc (-m) n, coord j x • e j` converge to `x` as `m, n → ∞`. -/
class HasBilateralBasisInt (𝕜 : Type*) [RCLike 𝕜] (E : Type*)
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℤ E] where
  /-- The `j`-th canonical unit vector `e_j ∈ E`. -/
  e : ℤ → E
  /-- Coordinate biorthogonality `coord i (e j) = if i = j then 1 else 0`. -/
  coord_e : ∀ i j : ℤ, seqCoord 𝕜 ℤ i (e j) = if i = j then 1 else 0
  /-- Two-sided partial-sum convergence `∑_{j = -m}^n x_j e_j → x` as `m, n → ∞`. -/
  tendsto_partialSum : ∀ x : E, Tendsto (fun mn : ℕ × ℕ ↦
    ∑ j ∈ Finset.Icc (-(mn.1 : ℤ)) (mn.2 : ℤ), seqCoord 𝕜 ℤ j x • e j) (atTop ×ˢ atTop) (𝓝 x)

/-- Construct `HasBilateralBasisInt` from unconditional summability `HasSum` of `j ↦ x_j • e_j`. -/
@[instance_reducible] def HasBilateralBasisInt.ofHasSum {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℤ E] (e : ℤ → E)
    (hcoord : ∀ i j : ℤ, seqCoord 𝕜 ℤ i (e j) = if i = j then 1 else 0)
    (hsum : ∀ x : E, HasSum (fun j : ℤ ↦ seqCoord 𝕜 ℤ j x • e j) x) : HasBilateralBasisInt 𝕜 E :=
  { e := e, coord_e := hcoord
    tendsto_partialSum := fun x ↦ (hsum x).comp <| tendsto_atTop.mpr fun s ↦ by
      refine eventually_prod_iff.mpr ⟨fun m : ℕ ↦ ∀ j ∈ s, -(m : ℤ) ≤ j,
        s.eventually_all.mpr fun j _ ↦ eventually_atTop.mpr ⟨(-j).toNat, fun _ _ ↦ by omega⟩,
        fun n : ℕ ↦ ∀ j ∈ s, j ≤ (n : ℤ),
        s.eventually_all.mpr fun j _ ↦ eventually_atTop.mpr ⟨j.toNat, fun _ _ ↦ by omega⟩, ?_⟩
      intro _ hm _ hn j hjs; exact Finset.mem_Icc.mpr ⟨hm j hjs, hn j hjs⟩ }

/-- The basis vectors of `HasBilateralBasisInt.ofHasSum e hcoord hsum` are `e`. -/
theorem HasBilateralBasisInt.ofHasSum_e {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℤ E] (e : ℤ → E)
    (hcoord : ∀ i j : ℤ, seqCoord 𝕜 ℤ i (e j) = if i = j then 1 else 0)
    (hsum : ∀ x : E, HasSum (fun j : ℤ ↦ seqCoord 𝕜 ℤ j x • e j) x) :
    (HasBilateralBasisInt.ofHasSum e hcoord hsum).e = e := (rfl)

section BilateralBasisLemmas
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 ℤ E] [HasBilateralBasisInt 𝕜 E]

@[simp, grind =] theorem HasBilateralBasisInt.coord_e_self (j : ℤ) :
    seqCoord 𝕜 ℤ j (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) = 1 := by
  simp [HasBilateralBasisInt.coord_e]

/-- Off-diagonal coordinate evaluation vanishes: `coord i (e j) = 0` for `i ≠ j`. -/
theorem HasBilateralBasisInt.coord_e_of_ne {i j : ℤ} (hij : i ≠ j) :
    seqCoord 𝕜 ℤ i (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) = 0 := by
  simp [HasBilateralBasisInt.coord_e, hij]

/-- Every canonical bilateral basis vector `e j` is nonzero. -/
theorem HasBilateralBasisInt.e_ne_zero (j : ℤ) :
    HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j ≠ 0 := fun h0 ↦ by
  have h1 := HasBilateralBasisInt.coord_e_self (𝕜 := 𝕜) (E := E) j; simp [h0] at h1

/-- Symmetric partial sums `∑_{j = -n}^n x_j e_j` converge to `x` as `n → ∞`. -/
theorem HasBilateralBasisInt.tendsto_symmPartialSum (x : E) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      seqCoord 𝕜 ℤ j x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) atTop (𝓝 x) := fun _ hU ↦ by
  obtain ⟨_, hpa, _, hpb, hMN⟩ :=
    eventually_prod_iff.mp ((HasBilateralBasisInt.tendsto_partialSum (𝕜 := 𝕜) (E := E) x) hU)
  exact (hpa.and hpb).mono fun _ ⟨hma, hnb⟩ ↦ hMN hma hnb

/-- The canonical basis vectors `e_j` (`j : ℤ`) span a dense `𝕜`-submodule of `E`. -/
theorem HasBilateralBasisInt.dense_span_e :
    Dense (Submodule.span 𝕜 (Set.range (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E))) : Set E) :=
  fun x ↦ mem_closure_of_tendsto (HasBilateralBasisInt.tendsto_symmPartialSum (𝕜 := 𝕜) x)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

end BilateralBasisLemmas

/-- Any Fréchet sequence space over `ℤ` with a canonical bilateral basis is nontrivial. -/
theorem HasBilateralBasisInt.nontrivial (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℤ E] [HasBilateralBasisInt 𝕜 E] :
    Nontrivial E :=
  ⟨HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) 0, 0, HasBilateralBasisInt.e_ne_zero (𝕜 := 𝕜) 0⟩

/-- A Fréchet sequence space `E` over `ℕ` has the **canonical unilateral basis** `(e_j)_{j ∈ ℕ}` if
it contains canonical unit vectors `e : ℕ → E` with `coord i (e j) = δ_{i,j}` such that the prefix
partial sums `∑ j ∈ Finset.range n, coord j x • e j` converge to `x` as `n → ∞`. -/
class HasCanonicalBasisNat (𝕜 : Type*) [RCLike 𝕜] (E : Type*)
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℕ E] where
  /-- The `j`-th canonical unit vector `e_j ∈ E`. -/
  e : ℕ → E
  /-- Coordinate biorthogonality `coord i (e j) = if i = j then 1 else 0`. -/
  coord_e : ∀ i j : ℕ, seqCoord 𝕜 ℕ i (e j) = if i = j then 1 else 0
  /-- Prefix partial-sum convergence `∑_{j < n} x_j e_j → x` as `n → ∞`. -/
  tendsto_partialSum : ∀ x : E,
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, seqCoord 𝕜 ℕ j x • e j) atTop (𝓝 x)

/-- Construct `HasCanonicalBasisNat` from unconditional summability `HasSum` of `j ↦ x_j • e_j`. -/
@[instance_reducible] def HasCanonicalBasisNat.ofHasSum {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℕ E] (e : ℕ → E)
    (hcoord : ∀ i j : ℕ, seqCoord 𝕜 ℕ i (e j) = if i = j then 1 else 0)
    (hsum : ∀ x : E, HasSum (fun j : ℕ ↦ seqCoord 𝕜 ℕ j x • e j) x) : HasCanonicalBasisNat 𝕜 E :=
  ⟨e, hcoord, fun x ↦ (hsum x).tendsto_sum_nat⟩

/-- The basis vectors of `HasCanonicalBasisNat.ofHasSum e hcoord hsum` are `e`. -/
theorem HasCanonicalBasisNat.ofHasSum_e {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℕ E] (e : ℕ → E)
    (hcoord : ∀ i j : ℕ, seqCoord 𝕜 ℕ i (e j) = if i = j then 1 else 0)
    (hsum : ∀ x : E, HasSum (fun j : ℕ ↦ seqCoord 𝕜 ℕ j x • e j) x) :
    (HasCanonicalBasisNat.ofHasSum e hcoord hsum).e = e := (rfl)

@[simp, grind =] theorem HasCanonicalBasisNat.coord_e_self {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℕ E]
    [HasCanonicalBasisNat 𝕜 E] (j : ℕ) :
    seqCoord 𝕜 ℕ j (HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) j) = 1 := by
  simp [HasCanonicalBasisNat.coord_e]

private theorem exists_monotone_seminorm_bound_of_pointwise_bdd {𝕜 E ι : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
    {q : ℕ → Seminorm 𝕜 E} (hq : WithSeminorms q) (hq_mono : Monotone q) (T : ι → E →L[𝕜] E)
    (hbdd : ∀ (k : ℕ) (x : E), BddAbove (Set.range fun i : ι ↦ q k (T i x))) (k : ℕ) :
    ∃ (m : ℕ) (D : ℝ), 0 < D ∧ ∀ (x : E) (i : ι), q k (T i x) ≤ D * q m x := by
  have := hE.isUniformAddGroup; have := hE.barrelledSpace
  have : ContinuousSMul 𝕜 E := hq.continuousSMul
  obtain ⟨p, hp_cont, hp_le⟩ := (hq.uniformEquicontinuous_iff_exists_continuous_seminorm
    (fun i : ι ↦ (T i).toLinearMap)).mp (hq.banach_steinhaus hbdd) k
  obtain ⟨s, C, hC_ne, hC_le⟩ := Seminorm.bound_of_continuous hq p hp_cont
  have hs_le : s.sup q ≤ q (s.sup id) :=
    Finset.sup_le fun _ hr ↦ hq_mono (Finset.le_sup (f := id) hr)
  exact ⟨s.sup id, C, NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC_ne), fun x i ↦
    (hp_le i x).trans ((hC_le x).trans (mul_le_mul_of_nonneg_left (hs_le x) C.coe_nonneg))⟩

/-- **Banach–Steinhaus equicontinuity of bilateral `Icc` partial sums**: for any monotone generating
sequence of seminorms `q` on `E`, the two-sided partial-sum projections are uniformly bounded from
`q m_k` to `q k`. -/
theorem HasBilateralBasisInt.exists_bound_Icc_partialSum {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hFS : IsFrechetSequenceSpace 𝕜 ℤ E]
    [HasBilateralBasisInt 𝕜 E] {q : ℕ → Seminorm 𝕜 E} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (k : ℕ) : ∃ (m_k : ℕ) (D : ℝ), 0 < D ∧ ∀ (x : E) (m n : ℕ),
      q k (∑ j ∈ Finset.Icc (-(m : ℤ)) (n : ℤ),
        seqCoord 𝕜 ℤ j x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) ≤ D * q m_k x := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup; have : ContinuousSMul 𝕜 E := hq.continuousSMul
  let P : ℕ × ℕ → E →L[𝕜] E := fun mn ↦ ∑ j ∈ Finset.Icc (-(mn.1 : ℤ)) (mn.2 : ℤ),
    (seqCoord 𝕜 ℤ j).smulRight (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)
  have hP (mn : ℕ × ℕ) (x : E) : P mn x = ∑ j ∈ Finset.Icc (-(mn.1 : ℤ)) (mn.2 : ℤ),
      seqCoord 𝕜 ℤ j x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j := by
    simp [P, ContinuousLinearMap.smulRight_apply]
  have hbdd (r : ℕ) (x : E) : BddAbove (Set.range fun mn : ℕ × ℕ ↦ q r (P mn x)) := by
    have ht : Tendsto (fun mn : ℕ × ℕ ↦ q r (P mn x)) (atTop ×ˢ atTop) (𝓝 (q r x)) := by
      simpa only [Function.comp_def, hP] using ((hq.continuous_seminorm r).tendsto x).comp
        (HasBilateralBasisInt.tendsto_partialSum (𝕜 := 𝕜) (E := E) x)
    obtain ⟨_, hpa, _, hpb, hMN⟩ :=
      eventually_prod_iff.mp (ht.eventually (Iic_mem_nhds (lt_add_one (q r x))))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hpa; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hpb
    have hslice (f : ℕ → E) (K : ℕ) (S_ex : E) (hbig : ∀ t, K < t → q r (f t + S_ex) ≤ q r x + 1) :
        ∃ C : ℝ, ∀ t : ℕ, q r (f t) ≤ C := by
      refine ⟨max ((Finset.range (K + 1)).sup' ⟨0, by simp⟩ (fun t ↦ q r (f t)))
        (q r x + 1 + q r S_ex), fun t ↦ ?_⟩
      by_cases htK : t ≤ K
      · exact (Finset.le_sup' (f := fun u ↦ q r (f u))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le htK))).trans (le_max_left _ _)
      · have htri : q r (f t) ≤ q r (f t + S_ex) + q r S_ex := by
          simpa only [add_sub_cancel_right] using map_sub_le_add (q r) (f t + S_ex) S_ex
        have hbt := hbig t (by omega); exact (htri.trans (by linarith)).trans (le_max_right _ _)
    have hrow (a : Fin (M₀ + 1)) : ∃ Ca : ℝ, ∀ b : ℕ, q r (P (a.val, b) x) ≤ Ca :=
      hslice (fun b ↦ P (a.val, b) x) N₀ (∑ j ∈ Finset.Ico (-(M₀ : ℤ)) (-(a.val : ℤ)),
          seqCoord 𝕜 ℤ j x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) fun b hb ↦ by
        have hsplit : P (a.val, b) x + ∑ j ∈ Finset.Ico (-(M₀ : ℤ)) (-(a.val : ℤ)),
            seqCoord 𝕜 ℤ j x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j = P (M₀, b) x := by
          rw [add_comm, hP, hP, ← Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
            simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega)]
          congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hsplit]; exact hMN (hM₀ M₀ le_rfl) (hN₀ b (by omega))
    have hcol (b : Fin (N₀ + 1)) : ∃ Cb : ℝ, ∀ a : ℕ, q r (P (a, b.val) x) ≤ Cb :=
      hslice (fun a ↦ P (a, b.val) x) M₀ (∑ j ∈ Finset.Ioc (b.val : ℤ) (N₀ : ℤ),
          seqCoord 𝕜 ℤ j x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) fun a ha ↦ by
        have hsplit : P (a, b.val) x + ∑ j ∈ Finset.Ioc (b.val : ℤ) (N₀ : ℤ),
            seqCoord 𝕜 ℤ j x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j = P (a, N₀) x := by
          rw [hP, hP, ← Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)]
          congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        rw [hsplit]; exact hMN (hM₀ a (by omega)) (hN₀ N₀ le_rfl)
    choose Crow hCrow using hrow; choose Ccol hCcol using hcol
    let Rrow : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ Crow
    let Rcol : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ Ccol
    refine ⟨max (q r x + 1) (max Rrow Rcol), ?_⟩; rintro _ ⟨⟨a, b⟩, rfl⟩
    by_cases ha : a ≤ M₀
    · exact (hCrow ⟨a, Nat.lt_succ_of_le ha⟩ b).trans ((Finset.le_sup' Crow
        (Finset.mem_univ _)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · by_cases hb : b ≤ N₀
      · exact (hCcol ⟨b, Nat.lt_succ_of_le hb⟩ a).trans ((Finset.le_sup' Ccol
          (Finset.mem_univ _)).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact (hMN (hM₀ a (by omega)) (hN₀ b (by omega))).trans (le_max_left _ _)
  obtain ⟨m_k, D, hD, hle⟩ := exists_monotone_seminorm_bound_of_pointwise_bdd hq hq_mono P hbdd k
  exact ⟨m_k, D, hD, fun x m n ↦ by simpa only [hP] using hle x (m, n)⟩

/-- **Banach–Steinhaus coordinate-projection equicontinuity over `ℤ`**: for any monotone generating
seminorm sequence `q`, each `k : ℕ` admits `m_k : ℕ` and `D > 0` such that
`q k (coord j x • e j) ≤ D * q m_k x` uniformly for all `x : E` and `j : ℤ`. -/
theorem HasBilateralBasisInt.exists_bound_coord_smul_e {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℤ E]
    [HasBilateralBasisInt 𝕜 E] {q : ℕ → Seminorm 𝕜 E} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (k : ℕ) : ∃ (m_k : ℕ) (D : ℝ), 0 < D ∧ ∀ (x : E) (j : ℤ),
      q k (seqCoord 𝕜 ℤ j x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) ≤ D * q m_k x := by
  obtain ⟨m_k, D, hD, hle⟩ := HasBilateralBasisInt.exists_bound_Icc_partialSum hq hq_mono k
  refine ⟨m_k, 2 * D, by positivity, fun x j ↦ ?_⟩
  let N : ℕ := j.natAbs
  by_cases hj0 : j = 0
  · subst hj0; simpa using (hle x 0 0).trans
      (mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _))
  · have hdiff (s : Finset ℤ) (hs_un : Finset.Icc (-(N : ℤ)) (N : ℤ) = insert j s) (hs_nm : j ∉ s)
        (hs_le : q k (∑ i ∈ s, seqCoord 𝕜 ℤ i x •
          HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) i) ≤ D * q m_k x) :
        q k (seqCoord 𝕜 ℤ j x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) ≤ 2 * D * q m_k x := by
      have h1 := hle x N N
      have hsplit : (∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          seqCoord 𝕜 ℤ i x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) i) -
          (∑ i ∈ s, seqCoord 𝕜 ℤ i x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) i) =
          seqCoord 𝕜 ℤ j x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j := by
        rw [hs_un, Finset.sum_insert hs_nm, add_sub_cancel_right]
      rw [← hsplit]; exact (map_sub_le_add (q k) _ _).trans (by linarith)
    rcases lt_or_gt_of_ne hj0 with hj_neg | hj_pos
    · exact hdiff (Finset.Icc (-((N - 1 : ℕ) : ℤ)) (N : ℤ))
        (by ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega)
        (by simp only [Finset.mem_Icc]; omega) (hle x (N - 1) N)
    · exact hdiff (Finset.Icc (-(N : ℤ)) ((N - 1 : ℕ) : ℤ))
        (by ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega)
        (by simp only [Finset.mem_Icc]; omega) (hle x N (N - 1))

/-- **Banach–Steinhaus equicontinuity of unilateral `range` partial sums**: for any monotone
generating seminorm sequence `q` on `E`, the prefix partial-sum projections are uniformly bounded
from `q m_k` to `q k`. -/
theorem HasCanonicalBasisNat.exists_bound_range_partialSum {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hFS : IsFrechetSequenceSpace 𝕜 ℕ E]
    [HasCanonicalBasisNat 𝕜 E] {q : ℕ → Seminorm 𝕜 E} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (k : ℕ) : ∃ (m_k : ℕ) (D : ℝ), 0 < D ∧ ∀ (x : E) (n : ℕ),
      q k (∑ j ∈ Finset.range n,
        seqCoord 𝕜 ℕ j x • HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) j) ≤ D * q m_k x := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup; have : ContinuousSMul 𝕜 E := hq.continuousSMul
  let P : ℕ → E →L[𝕜] E := fun n ↦
    ∑ j ∈ Finset.range n, (seqCoord 𝕜 ℕ j).smulRight (HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) j)
  have hP (n : ℕ) (x : E) : P n x = ∑ j ∈ Finset.range n,
      seqCoord 𝕜 ℕ j x • HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) j := by
    simp [P, ContinuousLinearMap.smulRight_apply]
  obtain ⟨m_k, D, hD, hle⟩ := exists_monotone_seminorm_bound_of_pointwise_bdd hq hq_mono P
    (fun r x ↦ (((hq.continuous_seminorm r).tendsto x).comp
      (HasCanonicalBasisNat.tendsto_partialSum (𝕜 := 𝕜) (E := E) x) |>.congr fun n ↦
        by simp [hP]).bddAbove_range) k
  exact ⟨m_k, D, hD, fun x n ↦ by simpa only [hP] using hle x n⟩

/-- **Banach–Steinhaus coordinate-projection equicontinuity over `ℕ`**: for any monotone generating
seminorm sequence `q`, each `k : ℕ` admits `m_k : ℕ` and `D > 0` such that
`q k (coord j x • e j) ≤ D * q m_k x` uniformly for all `x : E` and `j : ℕ`. -/
theorem HasCanonicalBasisNat.exists_bound_coord_smul_e {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℕ E]
    [HasCanonicalBasisNat 𝕜 E] {q : ℕ → Seminorm 𝕜 E} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (k : ℕ) : ∃ (m_k : ℕ) (D : ℝ), 0 < D ∧ ∀ (x : E) (j : ℕ),
      q k (seqCoord 𝕜 ℕ j x • HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) j) ≤ D * q m_k x := by
  obtain ⟨m_k, D, hD, hle⟩ := HasCanonicalBasisNat.exists_bound_range_partialSum hq hq_mono k
  refine ⟨m_k, 2 * D, by positivity, fun x j ↦ ?_⟩
  have h1 := hle x (j + 1); have h2 := hle x j
  have hsplit : (∑ i ∈ Finset.range (j + 1),
        seqCoord 𝕜 ℕ i x • HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) i) -
      (∑ i ∈ Finset.range j, seqCoord 𝕜 ℕ i x • HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) i) =
      seqCoord 𝕜 ℕ j x • HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) j := by
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  rw [← hsplit]; exact (map_sub_le_add (q k) _ _).trans (by linarith)

/-! ### Section 4: Closed-Graph Weighted Shift Constructors and Exact Iterate Formulas -/

private noncomputable def shiftCLMOfFormula {𝕜 J E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsFrechetSequenceSpace 𝕜 J E] (Φ : E → J → 𝕜)
    (hadd : ∀ x y j, Φ (x + y) j = Φ x j + Φ y j) (hsmul : ∀ (c : 𝕜) x j, Φ (c • x) j = c * Φ x j)
    (hcont : ∀ j, Continuous fun x : E ↦ Φ x j)
    (hmem : ∀ x : E, ∃ y : E, ∀ j : J, seqCoord 𝕜 J j y = Φ x j) : E →L[𝕜] E :=
  let T : E →ₗ[𝕜] E :=
    { toFun := fun x ↦ (hmem x).choose
      map_add' := fun x y ↦ IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := J) fun j ↦ by
        rw [map_add, (hmem _).choose_spec j, (hmem x).choose_spec j, (hmem y).choose_spec j, hadd]
      map_smul' := fun c x ↦ IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := J) fun j ↦ by
        rw [RingHom.id_apply, map_smul, smul_eq_mul, (hmem _).choose_spec j, (hmem x).choose_spec j,
          hsmul] }
  ⟨T, IsFrechetSequenceSpace.continuous_of_coord_continuous (𝕜 := 𝕜) (J := J) T fun j ↦ by
    simpa only [show (fun x : E ↦ seqCoord 𝕜 J j (T x)) = fun x ↦ Φ x j from
      funext fun x ↦ (hmem x).choose_spec j] using hcont j⟩

private theorem coord_shiftCLMOfFormula {𝕜 J E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsFrechetSequenceSpace 𝕜 J E] (Φ : E → J → 𝕜)
    (hadd : ∀ x y j, Φ (x + y) j = Φ x j + Φ y j) (hsmul : ∀ (c : 𝕜) x j, Φ (c • x) j = c * Φ x j)
    (hcont : ∀ j, Continuous fun x : E ↦ Φ x j)
    (hmem : ∀ x : E, ∃ y : E, ∀ j : J, seqCoord 𝕜 J j y = Φ x j) (x : E) (j : J) :
    seqCoord 𝕜 J j (shiftCLMOfFormula Φ hadd hsmul hcont hmem x) = Φ x j := (hmem x).choose_spec j

/-- Invariance of `E` under a bilateral weighted backward shift `x ↦ (w_{j+1} x_{j+1})`. -/
abbrev IsBiBackwardInv (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSequenceSpace 𝕜 ℤ E] (w : ℤ → 𝕜) : Prop :=
  ∀ x : E, ∃ y : E, ∀ j : ℤ, seqCoord 𝕜 ℤ j y = w (j + 1) * seqCoord 𝕜 ℤ (j + 1) x

/-- Invariance of `E` under a bilateral weighted forward shift `x ↦ (w_{j-1} x_{j-1})`. -/
abbrev IsBiForwardInv (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSequenceSpace 𝕜 ℤ E] (w : ℤ → 𝕜) : Prop :=
  ∀ x : E, ∃ y : E, ∀ j : ℤ, seqCoord 𝕜 ℤ j y = w (j - 1) * seqCoord 𝕜 ℤ (j - 1) x

/-- Invariance of `E` under the inverse backward shift `x ↦ (w_j⁻¹ x_{j-1})`. -/
abbrev IsBiBackwardSymmInv (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSequenceSpace 𝕜 ℤ E] (w : ℤ → 𝕜) : Prop :=
  ∀ x : E, ∃ y : E, ∀ j : ℤ, seqCoord 𝕜 ℤ j y = (w j)⁻¹ * seqCoord 𝕜 ℤ (j - 1) x

/-- Invariance of `E` under the inverse forward shift `x ↦ (w_j⁻¹ x_{j+1})`. -/
abbrev IsBiForwardSymmInv (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSequenceSpace 𝕜 ℤ E] (w : ℤ → 𝕜) : Prop :=
  ∀ x : E, ∃ y : E, ∀ j : ℤ, seqCoord 𝕜 ℤ j y = (w j)⁻¹ * seqCoord 𝕜 ℤ (j + 1) x

section BilateralShifts

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 ℤ E]

/-- **Closed-graph bilateral weighted backward shift** `B_w(x)_j = w (j + 1) * x (j + 1)` on `E`. -/
noncomputable def biBackwardShiftCLM (w : ℤ → 𝕜) (hmem : IsBiBackwardInv 𝕜 E w) : E →L[𝕜] E :=
  shiftCLMOfFormula (fun x j ↦ w (j + 1) * seqCoord 𝕜 ℤ (j + 1) x) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [mul_left_comm])
    (fun j ↦ continuous_const.mul (seqCoord 𝕜 ℤ (E := E) (j + 1)).continuous) hmem

@[simp, grind =] theorem coord_biBackwardShiftCLM (w : ℤ → 𝕜) (hmem : IsBiBackwardInv 𝕜 E w)
    (x : E) (j : ℤ) :
    seqCoord 𝕜 ℤ j (biBackwardShiftCLM w hmem x) = w (j + 1) * seqCoord 𝕜 ℤ (j + 1) x :=
  (hmem x).choose_spec j

/-- **Closed-graph bilateral weighted forward shift** `F_w(x)_j = w (j - 1) * x (j - 1)` on `E`. -/
noncomputable def biForwardShiftCLM (w : ℤ → 𝕜) (hmem : IsBiForwardInv 𝕜 E w) : E →L[𝕜] E :=
  shiftCLMOfFormula (fun x j ↦ w (j - 1) * seqCoord 𝕜 ℤ (j - 1) x) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [mul_left_comm])
    (fun j ↦ continuous_const.mul (seqCoord 𝕜 ℤ (E := E) (j - 1)).continuous) hmem

@[simp, grind =] theorem coord_biForwardShiftCLM (w : ℤ → 𝕜) (hmem : IsBiForwardInv 𝕜 E w)
    (x : E) (j : ℤ) :
    seqCoord 𝕜 ℤ j (biForwardShiftCLM w hmem x) = w (j - 1) * seqCoord 𝕜 ℤ (j - 1) x :=
  (hmem x).choose_spec j

/-- **Invertible bilateral weighted backward shift** `B_w : E ≃L[𝕜] E` constructed from invariance
of `B_w` and its formal inverse `(B_w⁻¹ x)_j = (w j)⁻¹ * x (j - 1)`. -/
noncomputable def biBackwardShiftCLE (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiBackwardInv 𝕜 E w) (hinv : IsBiBackwardSymmInv 𝕜 E w) : E ≃L[𝕜] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (biBackwardShiftCLM w hmem)
    (biForwardShiftCLM (fun m ↦ (w (m + 1))⁻¹) fun x ↦ ⟨(hinv x).choose, fun j ↦ by
      simpa only [sub_add_cancel] using (hinv x).choose_spec j⟩)
    (ContinuousLinearMap.ext fun x ↦ IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun j ↦ by
      simp [add_sub_cancel_right, mul_inv_cancel_left₀ (hw (j + 1))])
    (ContinuousLinearMap.ext fun x ↦ IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun j ↦ by
      simp [sub_add_cancel, inv_mul_cancel_left₀ (hw j)])

@[simp, grind =] theorem coord_biBackwardShiftCLE (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiBackwardInv 𝕜 E w) (hinv : IsBiBackwardSymmInv 𝕜 E w) (x : E) (j : ℤ) :
    seqCoord 𝕜 ℤ j (biBackwardShiftCLE w hw hmem hinv x) = w (j + 1) * seqCoord 𝕜 ℤ (j + 1) x :=
  coord_biBackwardShiftCLM w hmem x j

@[simp, grind =] theorem biBackwardShiftCLE_toContinuousLinearMap (w : ℤ → 𝕜)
    (hw : ∀ j : ℤ, w j ≠ 0) (hmem : IsBiBackwardInv 𝕜 E w) (hinv : IsBiBackwardSymmInv 𝕜 E w) :
    (biBackwardShiftCLE w hw hmem hinv : E →L[𝕜] E) = biBackwardShiftCLM w hmem := by
  ext x; exact (rfl)

@[simp, grind =] theorem coord_biBackwardShiftCLE_symm (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiBackwardInv 𝕜 E w) (hinv : IsBiBackwardSymmInv 𝕜 E w) (x : E) (j : ℤ) :
    seqCoord 𝕜 ℤ j ((biBackwardShiftCLE w hw hmem hinv).symm x) =
      (w j)⁻¹ * seqCoord 𝕜 ℤ (j - 1) x :=
  coord_biForwardShiftCLM (fun m ↦ (w (m + 1))⁻¹) _ x j |>.trans (by rw [sub_add_cancel])

/-- **Invertible bilateral weighted forward shift** `F_w : E ≃L[𝕜] E` constructed from invariance of
`F_w` and its formal inverse `(F_w⁻¹ x)_j = (w j)⁻¹ * x (j + 1)`. -/
noncomputable def biForwardShiftCLE (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiForwardInv 𝕜 E w) (hinv : IsBiForwardSymmInv 𝕜 E w) : E ≃L[𝕜] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (biForwardShiftCLM w hmem)
    (biBackwardShiftCLM (fun m ↦ (w (m - 1))⁻¹) fun x ↦ ⟨(hinv x).choose, fun j ↦ by
      simpa only [add_sub_cancel_right] using (hinv x).choose_spec j⟩)
    (ContinuousLinearMap.ext fun x ↦ IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun j ↦ by
      simp [sub_add_cancel, mul_inv_cancel_left₀ (hw (j - 1))])
    (ContinuousLinearMap.ext fun x ↦ IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun j ↦ by
      simp [add_sub_cancel_right, inv_mul_cancel_left₀ (hw j)])

@[simp, grind =] theorem coord_biForwardShiftCLE (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiForwardInv 𝕜 E w) (hinv : IsBiForwardSymmInv 𝕜 E w) (x : E) (j : ℤ) :
    seqCoord 𝕜 ℤ j (biForwardShiftCLE w hw hmem hinv x) = w (j - 1) * seqCoord 𝕜 ℤ (j - 1) x :=
  coord_biForwardShiftCLM w hmem x j

@[simp, grind =] theorem biForwardShiftCLE_toContinuousLinearMap (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiForwardInv 𝕜 E w) (hinv : IsBiForwardSymmInv 𝕜 E w) :
    (biForwardShiftCLE w hw hmem hinv : E →L[𝕜] E) = biForwardShiftCLM w hmem := by
  ext x; exact (rfl)

@[simp, grind =] theorem coord_biForwardShiftCLE_symm (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiForwardInv 𝕜 E w) (hinv : IsBiForwardSymmInv 𝕜 E w) (x : E) (j : ℤ) :
    seqCoord 𝕜 ℤ j ((biForwardShiftCLE w hw hmem hinv).symm x) =
      (w j)⁻¹ * seqCoord 𝕜 ℤ (j + 1) x :=
  coord_biBackwardShiftCLM (fun m ↦ (w (m - 1))⁻¹) _ x j |>.trans (by rw [add_sub_cancel_right])

/-- Exact inverse identity `F_w⁻¹ = B_{w'}` where `w'_j = (w (j - 1))⁻¹`. -/
theorem biForwardShiftCLE_symm_eq_biBackwardShiftCLE (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiForwardInv 𝕜 E w) (hinv : IsBiForwardSymmInv 𝕜 E w)
    (hmem' : IsBiBackwardInv 𝕜 E (fun m ↦ (w (m - 1))⁻¹))
    (hinv' : IsBiBackwardSymmInv 𝕜 E (fun m ↦ (w (m - 1))⁻¹)) :
    (biForwardShiftCLE w hw hmem hinv).symm = biBackwardShiftCLE (fun m ↦ (w (m - 1))⁻¹)
      (fun m ↦ inv_ne_zero (hw (m - 1))) hmem' hinv' := by
  ext x; refine IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun j ↦ ?_; simp [add_sub_cancel_right]

/-- Exact `j`-th coordinate formula `(B_w^n x)_j = (∏ i ∈ range n, w (j + i + 1)) * x (j + n)`. -/
theorem coord_biBackwardShiftCLM_pow (w : ℤ → 𝕜) (hmem : IsBiBackwardInv 𝕜 E w) (n : ℕ) (x : E)
    (j : ℤ) : seqCoord 𝕜 ℤ j (((biBackwardShiftCLM w hmem) ^ n) x) =
      (∏ i ∈ Finset.range n, w (j + (i : ℤ) + 1)) * seqCoord 𝕜 ℤ (j + (n : ℤ)) x := by
  induction n generalizing x j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, coord_biBackwardShiftCLM, ih,
      Finset.prod_range_succ', Nat.cast_add, Nat.cast_one]
    have hprod : ∏ i ∈ Finset.range n, w (j + 1 + (i : ℤ) + 1) =
        ∏ i ∈ Finset.range n, w (j + ((i + 1 : ℕ) : ℤ) + 1) :=
      Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring_nf
    rw [show j + 1 + (n : ℤ) = j + ((n : ℤ) + 1) by ring, hprod]
    simp only [Nat.cast_zero, add_zero]; ring

/-- Exact `j`-th coordinate formula `(F_w^n x)_j = (∏ i ∈ range n, w (j - n + i)) * x (j - n)`. -/
theorem coord_biForwardShiftCLM_pow (w : ℤ → 𝕜) (hmem : IsBiForwardInv 𝕜 E w) (n : ℕ) (x : E)
    (j : ℤ) : seqCoord 𝕜 ℤ j (((biForwardShiftCLM w hmem) ^ n) x) =
      (∏ i ∈ Finset.range n, w (j - (n : ℤ) + (i : ℤ))) * seqCoord 𝕜 ℤ (j - (n : ℤ)) x := by
  induction n generalizing x j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, coord_biForwardShiftCLM, ih,
      Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    have h1 : j - 1 - (n : ℤ) = j - ((n : ℤ) + 1) := by ring
    have hprod : ∏ i ∈ Finset.range n, w (j - 1 - (n : ℤ) + (i : ℤ)) =
        ∏ i ∈ Finset.range n, w (j - ((n : ℤ) + 1) + (i : ℤ)) :=
      Finset.prod_congr rfl fun _ _ ↦ by rw [h1]
    rw [h1, show j - ((n : ℤ) + 1) + (n : ℤ) = j - 1 by ring, ← hprod]; ring

/-- Exact `j`-th coordinate formula for `((B_w⁻¹)^n x)_j`. -/
theorem coord_biBackwardShiftCLE_symm_pow (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiBackwardInv 𝕜 E w) (hinv : IsBiBackwardSymmInv 𝕜 E w) (n : ℕ) (x : E) (j : ℤ) :
    seqCoord 𝕜 ℤ j ((((biBackwardShiftCLE w hw hmem hinv).symm : E →L[𝕜] E) ^ n) x) =
      (∏ i ∈ Finset.range n, (w (j - (n : ℤ) + (i : ℤ) + 1))⁻¹) *
        seqCoord 𝕜 ℤ (j - (n : ℤ)) x :=
  coord_biForwardShiftCLM_pow (fun r ↦ (w (r + 1))⁻¹) _ n x j

/-- Exact `j`-th coordinate formula for `((F_w⁻¹)^n x)_j`. -/
theorem coord_biForwardShiftCLE_symm_pow (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiForwardInv 𝕜 E w) (hinv : IsBiForwardSymmInv 𝕜 E w) (n : ℕ) (x : E) (j : ℤ) :
    seqCoord 𝕜 ℤ j ((((biForwardShiftCLE w hw hmem hinv).symm : E →L[𝕜] E) ^ n) x) =
      (∏ i ∈ Finset.range n, (w (j + (i : ℤ)))⁻¹) * seqCoord 𝕜 ℤ (j + (n : ℤ)) x :=
  (coord_biBackwardShiftCLM_pow (fun r ↦ (w (r - 1))⁻¹)
    (fun y ↦ ⟨(hinv y).choose, fun m ↦ by
      simpa only [add_sub_cancel_right] using (hinv y).choose_spec m⟩) n x j).trans
    (congrArg (· * _) (Finset.prod_congr rfl fun _ _ ↦ by rw [add_sub_cancel_right]))

section WithBilateralBasis
variable [HasBilateralBasisInt 𝕜 E]

private theorem eq_smul_e_of_coord {x : E} {k : ℤ} {c : ℤ → 𝕜}
    (hx : ∀ m : ℤ, seqCoord 𝕜 ℤ m x = c m * if m = k then 1 else 0) :
    x = c k • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) k :=
  IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun m ↦ by
    rw [hx m, map_smul, smul_eq_mul, HasBilateralBasisInt.coord_e]; split_ifs <;> simp [*]

/-- Action of `B_w^n` on `e_j`: `B_w^n (e_j) = (∏ i ∈ range n, w (j - n + i + 1)) • e_{j - n}`. -/
theorem biBackwardShiftCLM_pow_e (w : ℤ → 𝕜) (hmem : IsBiBackwardInv 𝕜 E w) (n : ℕ) (j : ℤ) :
    ((biBackwardShiftCLM w hmem) ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) =
      (∏ i ∈ Finset.range n, w (j - (n : ℤ) + (i : ℤ) + 1)) •
        HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) (j - (n : ℤ)) :=
  eq_smul_e_of_coord (𝕜 := 𝕜) (E := E) (c := fun m ↦ ∏ i ∈ Finset.range n, w (m + (i : ℤ) + 1))
    (k := j - (n : ℤ)) fun m ↦ by
      rw [coord_biBackwardShiftCLM_pow, HasBilateralBasisInt.coord_e]
      exact congrArg _ (if_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ rfl rfl)

/-- Action of `(B_w⁻¹)^n` on `e_j`: `(∏ i ∈ range n, (w (j + i + 1))⁻¹) • e_{j + n}`. -/
theorem biBackwardShiftCLE_symm_pow_e (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiBackwardInv 𝕜 E w) (hinv : IsBiBackwardSymmInv 𝕜 E w) (n : ℕ) (j : ℤ) :
    (((biBackwardShiftCLE w hw hmem hinv).symm : E →L[𝕜] E) ^ n)
        (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) =
      (∏ i ∈ Finset.range n, (w (j + (i : ℤ) + 1))⁻¹) •
        HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) (j + (n : ℤ)) := by
  simpa only [add_sub_cancel_right] using eq_smul_e_of_coord (𝕜 := 𝕜) (E := E)
    (c := fun m ↦ ∏ i ∈ Finset.range n, (w (m - (n : ℤ) + (i : ℤ) + 1))⁻¹) (k := j + (n : ℤ))
    fun m ↦ by
      rw [coord_biBackwardShiftCLE_symm_pow, HasBilateralBasisInt.coord_e]
      exact congrArg _ (if_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ rfl rfl)

/-- Action of `F_w^n` on `e_j`: `F_w^n (e_j) = (∏ i ∈ range n, w (j + i)) • e_{j + n}`. -/
theorem biForwardShiftCLM_pow_e (w : ℤ → 𝕜) (hmem : IsBiForwardInv 𝕜 E w) (n : ℕ) (j : ℤ) :
    ((biForwardShiftCLM w hmem) ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) =
      (∏ i ∈ Finset.range n, w (j + (i : ℤ))) •
        HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) (j + (n : ℤ)) := by
  simpa only [add_sub_cancel_right] using eq_smul_e_of_coord (𝕜 := 𝕜) (E := E)
    (c := fun m ↦ ∏ i ∈ Finset.range n, w (m - (n : ℤ) + (i : ℤ))) (k := j + (n : ℤ)) fun m ↦ by
      rw [coord_biForwardShiftCLM_pow, HasBilateralBasisInt.coord_e]
      exact congrArg _ (if_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ rfl rfl)

/-- Action of `(F_w⁻¹)^n` on `e_j`: `(∏ i ∈ range n, (w (j - n + i))⁻¹) • e_{j - n}`. -/
theorem biForwardShiftCLE_symm_pow_e (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiForwardInv 𝕜 E w) (hinv : IsBiForwardSymmInv 𝕜 E w) (n : ℕ) (j : ℤ) :
    (((biForwardShiftCLE w hw hmem hinv).symm : E →L[𝕜] E) ^ n)
        (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j) =
      (∏ i ∈ Finset.range n, (w (j - (n : ℤ) + (i : ℤ)))⁻¹) •
        HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) (j - (n : ℤ)) :=
  eq_smul_e_of_coord (𝕜 := 𝕜) (E := E) (c := fun m ↦ ∏ i ∈ Finset.range n, (w (m + (i : ℤ)))⁻¹)
    (k := j - (n : ℤ)) fun m ↦ by
      rw [coord_biForwardShiftCLE_symm_pow, HasBilateralBasisInt.coord_e]
      exact congrArg _ (if_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ rfl rfl)

end WithBilateralBasis

end BilateralShifts

/-- Invariance of `E` under a unilateral weighted backward shift `x ↦ (w_{j+1} x_{j+1})`. -/
abbrev IsUniBackwardInv (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSequenceSpace 𝕜 ℕ E] (w : ℕ → 𝕜) : Prop :=
  ∀ x : E, ∃ y : E, ∀ j : ℕ, seqCoord 𝕜 ℕ j y = w (j + 1) * seqCoord 𝕜 ℕ (j + 1) x

/-- Invariance of `E` under a unilateral weighted forward shift `F_w(x)_0 = 0`,
`F_w(x)_{j+1} = w_j x_j`. -/
abbrev IsUniForwardInv (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSequenceSpace 𝕜 ℕ E] (w : ℕ → 𝕜) : Prop :=
  ∀ x : E, ∃ y : E, seqCoord 𝕜 ℕ 0 y = 0 ∧ ∀ j : ℕ, seqCoord 𝕜 ℕ (j + 1) y = w j * seqCoord 𝕜 ℕ j x

section UnilateralShifts

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 ℕ E]

/-- **Closed-graph unilateral weighted backward shift** `B_w(x)_j = w (j + 1) * x (j + 1)`. -/
noncomputable def uniBackwardShiftCLM (w : ℕ → 𝕜) (hmem : IsUniBackwardInv 𝕜 E w) : E →L[𝕜] E :=
  shiftCLMOfFormula (fun x j ↦ w (j + 1) * seqCoord 𝕜 ℕ (j + 1) x) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [mul_left_comm])
    (fun j ↦ continuous_const.mul (seqCoord 𝕜 ℕ (E := E) (j + 1)).continuous) hmem

@[simp, grind =] theorem coord_uniBackwardShiftCLM (w : ℕ → 𝕜) (hmem : IsUniBackwardInv 𝕜 E w)
    (x : E) (j : ℕ) :
    seqCoord 𝕜 ℕ j (uniBackwardShiftCLM w hmem x) = w (j + 1) * seqCoord 𝕜 ℕ (j + 1) x :=
  (hmem x).choose_spec j

/-- Exact `j`-th coordinate formula for `(B_w^n x)_j` on a unilateral Fréchet sequence space. -/
theorem coord_uniBackwardShiftCLM_pow (w : ℕ → 𝕜) (hmem : IsUniBackwardInv 𝕜 E w) (n : ℕ) (x : E)
    (j : ℕ) : seqCoord 𝕜 ℕ j (((uniBackwardShiftCLM w hmem) ^ n) x) =
      (∏ i ∈ Finset.range n, w (j + i + 1)) * seqCoord 𝕜 ℕ (j + n) x := by
  induction n generalizing x j with
  | zero => simp
  | succ n ih =>
    have hprod : ∏ i ∈ Finset.range n, w (j + 1 + i + 1) =
        ∏ i ∈ Finset.range n, w (j + (i + 1) + 1) :=
      Finset.prod_congr rfl fun _ _ ↦ by congr 1; omega
    rw [pow_succ', mul_apply_eq_comp, coord_uniBackwardShiftCLM, ih, Finset.prod_range_succ',
      show j + 1 + n = j + (n + 1) by omega, hprod]; ring

/-- **Closed-graph unilateral weighted forward shift** `F_w(x)_0 = 0`,
`F_w(x)_{j+1} = w_j * x_j`. -/
noncomputable def uniForwardShiftCLM (w : ℕ → 𝕜) (hmem : IsUniForwardInv 𝕜 E w) : E →L[𝕜] E :=
  shiftCLMOfFormula (fun x j ↦ match j with | 0 => 0 | n + 1 => w n * seqCoord 𝕜 ℕ n x)
    (fun _ _ j ↦ by cases j <;> simp [mul_add]) (fun _ _ j ↦ by cases j <;> simp [mul_left_comm])
    (fun | 0 => continuous_const
         | n + 1 => continuous_const.mul (seqCoord 𝕜 ℕ (E := E) n).continuous)
    (fun x ↦ ⟨(hmem x).choose,
      fun | 0 => (hmem x).choose_spec.1 | n + 1 => (hmem x).choose_spec.2 n⟩)

@[simp, grind =] theorem coord_uniForwardShiftCLM_zero (w : ℕ → 𝕜) (hmem : IsUniForwardInv 𝕜 E w)
    (x : E) : seqCoord 𝕜 ℕ 0 (uniForwardShiftCLM w hmem x) = 0 :=
  coord_shiftCLMOfFormula _ _ _ _ _ x 0

@[simp, grind =] theorem coord_uniForwardShiftCLM_succ (w : ℕ → 𝕜) (hmem : IsUniForwardInv 𝕜 E w)
    (x : E) (j : ℕ) : seqCoord 𝕜 ℕ (j + 1) (uniForwardShiftCLM w hmem x) = w j * seqCoord 𝕜 ℕ j x :=
  coord_shiftCLMOfFormula _ _ _ _ _ x (j + 1)

/-- Action of `F_w^n` on `e_j`: `F_w^n (e_j) = (∏ i ∈ range n, w (j + i)) • e_{j + n}`. -/
theorem uniForwardShiftCLM_pow_e [HasCanonicalBasisNat 𝕜 E] (w : ℕ → 𝕜)
    (hmem : IsUniForwardInv 𝕜 E w) (n j : ℕ) :
    ((uniForwardShiftCLM w hmem) ^ n) (HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) j) =
      (∏ i ∈ Finset.range n, w (j + i)) • HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) (j + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, Finset.prod_range_succ]
    have hstep : uniForwardShiftCLM w hmem (HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) (j + n)) =
        w (j + n) • HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) (j + (n + 1)) :=
      IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℕ) fun
        | 0 => by simp [HasCanonicalBasisNat.coord_e]
        | r + 1 => by
          rw [coord_uniForwardShiftCLM_succ, map_smul, smul_eq_mul,
            HasCanonicalBasisNat.coord_e, HasCanonicalBasisNat.coord_e]
          by_cases hr : r = j + n
          · subst hr; simp [Nat.add_assoc]
          · simp [hr, show r + 1 ≠ j + (n + 1) by omega]
    rw [hstep, smul_smul, mul_comm]

/-- Action of `B_w^n` on `e_j`: `(∏ i ∈ range n, w (j - n + i + 1)) • e_{j - n}` if `n ≤ j`,
and `0` if `j < n`. -/
theorem uniBackwardShiftCLM_pow_e [HasCanonicalBasisNat 𝕜 E] (w : ℕ → 𝕜)
    (hmem : IsUniBackwardInv 𝕜 E w) (n j : ℕ) :
    ((uniBackwardShiftCLM w hmem) ^ n) (HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) j) =
      if n ≤ j then (∏ i ∈ Finset.range n, w (j - n + i + 1)) •
        HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := E) (j - n) else 0 := by
  refine IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℕ) fun m ↦ ?_
  rw [coord_uniBackwardShiftCLM_pow, HasCanonicalBasisNat.coord_e]
  split_ifs with h1 h2 h2
  · have hm : m = j - n := by omega
    subst hm; simp [map_smul]
  · omega
  · simp [map_smul, HasCanonicalBasisNat.coord_e, show m ≠ j - n by omega]
  · simp

end UnilateralShifts

/-! ### Section 5: Diagonal Rescaling Conjugacy (`shiftWeightCocycle`, `DiagRescale`) -/

/-- **Bilateral shift weight cocycle** `v : ℤ → 𝕜` associated to `w : ℤ → 𝕜`, defined by `v 0 = 1`,
`v (-j) = ∏ r ∈ range j, w (-r)` (`j ≥ 1`), and `v j = (∏ r ∈ range j, w (r + 1))⁻¹` (`j ≥ 1`). -/
def shiftWeightCocycle {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) (j : ℤ) : 𝕜 :=
  if 0 ≤ j then (∏ r ∈ Finset.range j.toNat, w ((r : ℤ) + 1))⁻¹
  else ∏ r ∈ Finset.range (-j).toNat, w (-(r : ℤ))

theorem shiftWeightCocycle_def {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) (j : ℤ) :
    shiftWeightCocycle w j = if 0 ≤ j then (∏ r ∈ Finset.range j.toNat, w ((r : ℤ) + 1))⁻¹
      else ∏ r ∈ Finset.range (-j).toNat, w (-(r : ℤ)) := (rfl)

@[simp, grind =] theorem shiftWeightCocycle_zero {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) :
    shiftWeightCocycle w 0 = 1 := by simp [shiftWeightCocycle]

/-- Formula for `shiftWeightCocycle w` on nonnegative integers `n : ℕ`. -/
theorem shiftWeightCocycle_natCast {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) (n : ℕ) :
    shiftWeightCocycle w (n : ℤ) = (∏ r ∈ Finset.range n, w ((r : ℤ) + 1))⁻¹ := by
  simp [shiftWeightCocycle]

/-- Formula for `shiftWeightCocycle w` on nonpositive integers `-(n : ℤ)`. -/
theorem shiftWeightCocycle_neg_natCast {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) (n : ℕ) :
    shiftWeightCocycle w (-(n : ℤ)) = ∏ r ∈ Finset.range n, w (-(r : ℤ)) := by
  cases n with
  | zero => simp
  | succ m => rw [shiftWeightCocycle_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; simp

/-- If `w j ≠ 0` for every `j : ℤ`, then `shiftWeightCocycle w j ≠ 0` for every `j : ℤ`. -/
theorem shiftWeightCocycle_ne_zero {𝕜 : Type*} [Field 𝕜] {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0)
    (j : ℤ) : shiftWeightCocycle w j ≠ 0 := by
  rw [shiftWeightCocycle_def]; split_ifs
  · exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hw _)
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hw _

/-- **Exact coboundary identity** `w j * v j = v (j - 1)` for all `j : ℤ`. -/
theorem mul_shiftWeightCocycle {𝕜 : Type*} [Field 𝕜] {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0)
    (j : ℤ) : w j * shiftWeightCocycle w j = shiftWeightCocycle w (j - 1) := by
  by_cases hj1 : 1 ≤ j
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = (m : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    have hm1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by ring, shiftWeightCocycle_natCast]
    conv_lhs => rw [hm1, shiftWeightCocycle_natCast, ← hm1]
    rw [Finset.prod_range_succ, mul_comm (∏ r ∈ Finset.range m, w ((r : ℤ) + 1)), mul_inv,
      mul_inv_cancel_left₀ (hw ((m : ℤ) + 1))]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
    rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring, shiftWeightCocycle_neg_natCast,
      shiftWeightCocycle_neg_natCast, Finset.prod_range_succ, mul_comm]

/-- Shifted coboundary identity `w (j + 1) * v (j + 1) = v j` for all `j : ℤ`. -/
theorem mul_shiftWeightCocycle_add_one {𝕜 : Type*} [Field 𝕜] {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0)
    (j : ℤ) : w (j + 1) * shiftWeightCocycle w (j + 1) = shiftWeightCocycle w j := by
  simpa only [add_sub_cancel_right] using mul_shiftWeightCocycle hw (j + 1)

/-- The **diagonally rescaled sequence space** `X_v = {x ∈ 𝕜^J : (v_j x_j)_{j ∈ J} ∈ E}`, modeled
canonically via its isomorphic image in `E` with rescaled coordinate evaluations
`coord_v j y = (v j)⁻¹ * coord_E j y`. -/
@[ext] structure DiagRescale (𝕜 : Type*) (J : Type*) (E : Type*) (v : J → 𝕜) where
  /-- The image vector `φ_v(x) = (v_j x_j)_{j ∈ J} ∈ E`. -/
  toTarget : E

namespace DiagRescale

variable {𝕜 J E : Type*} {v : J → 𝕜}

/-- Zero element of `DiagRescale 𝕜 J E v`, lifted from `E`. -/
instance instZero [Zero E] : Zero (DiagRescale 𝕜 J E v) := ⟨⟨0⟩⟩

/-- Addition on `DiagRescale 𝕜 J E v`, lifted from `E`. -/
instance instAdd [Add E] : Add (DiagRescale 𝕜 J E v) := ⟨fun x y ↦ ⟨x.toTarget + y.toTarget⟩⟩

/-- Negation on `DiagRescale 𝕜 J E v`, lifted from `E`. -/
instance instNeg [Neg E] : Neg (DiagRescale 𝕜 J E v) := ⟨fun x ↦ ⟨-x.toTarget⟩⟩

/-- Subtraction on `DiagRescale 𝕜 J E v`, lifted from `E`. -/
instance instSub [Sub E] : Sub (DiagRescale 𝕜 J E v) := ⟨fun x y ↦ ⟨x.toTarget - y.toTarget⟩⟩

/-- Scalar multiplication on `DiagRescale 𝕜 J E v`, lifted from `E`. -/
instance instSMul {R : Type*} [SMul R E] : SMul R (DiagRescale 𝕜 J E v) :=
  ⟨fun c x ↦ ⟨c • x.toTarget⟩⟩

@[simp, grind =] theorem toTarget_zero [Zero E] : (0 : DiagRescale 𝕜 J E v).toTarget = 0 := (rfl)

@[simp, grind =] theorem toTarget_add [Add E] (x y : DiagRescale 𝕜 J E v) :
    (x + y).toTarget = x.toTarget + y.toTarget := (rfl)

@[simp, grind =] theorem toTarget_neg [Neg E] (x : DiagRescale 𝕜 J E v) :
    (-x).toTarget = -x.toTarget := (rfl)

@[simp, grind =] theorem toTarget_sub [Sub E] (x y : DiagRescale 𝕜 J E v) :
    (x - y).toTarget = x.toTarget - y.toTarget := (rfl)

@[simp, grind =] theorem toTarget_smul {R : Type*} [SMul R E] (c : R) (x : DiagRescale 𝕜 J E v) :
    (c • x).toTarget = c • x.toTarget := (rfl)

/-- Additive commutative group structure on `DiagRescale 𝕜 J E v`, transferred from `E`. -/
instance instAddCommGroup [AddCommGroup E] : AddCommGroup (DiagRescale 𝕜 J E v) :=
  Function.Injective.addCommGroup DiagRescale.toTarget (fun _ _ h ↦ DiagRescale.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `𝕜`-module structure on `DiagRescale 𝕜 J E v`, transferred from `E`. -/
instance instModule [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E] : Module 𝕜 (DiagRescale 𝕜 J E v) :=
  Function.Injective.module 𝕜 ⟨⟨DiagRescale.toTarget, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ DiagRescale.ext h) (fun _ _ ↦ rfl)

/-- Uniform structure on `DiagRescale 𝕜 J E v`, pulled back along `toTarget`. -/
instance instUniformSpace [UniformSpace E] : UniformSpace (DiagRescale 𝕜 J E v) :=
  UniformSpace.comap DiagRescale.toTarget inferInstance

/-- `DiagRescale.toTarget` is uniformly inducing onto `E`. -/
theorem isUniformInducing_toTarget [UniformSpace E] :
    IsUniformInducing (DiagRescale.toTarget : DiagRescale 𝕜 J E v → E) := ⟨rfl⟩

/-- `DiagRescale.toTarget` is a uniform embedding into `E`. -/
theorem isUniformEmbedding_toTarget [UniformSpace E] :
    IsUniformEmbedding (DiagRescale.toTarget : DiagRescale 𝕜 J E v → E) :=
  ⟨isUniformInducing_toTarget, fun _ _ h ↦ DiagRescale.ext h⟩

/-- Uniform additive group structure on `DiagRescale 𝕜 J E v`, pulled back from `E`. -/
instance instIsUniformAddGroup [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] :
    IsUniformAddGroup (DiagRescale 𝕜 J E v) :=
  IsUniformAddGroup.comap (⟨⟨DiagRescale.toTarget, rfl⟩, fun _ _ ↦ rfl⟩ : DiagRescale 𝕜 J E v →+ E)

/-- `DiagRescale 𝕜 J E v` inherits the Hausdorff property (`T2Space`) from `E`. -/
instance instT2Space [UniformSpace E] [T2Space E] : T2Space (DiagRescale 𝕜 J E v) :=
  isUniformEmbedding_toTarget.isEmbedding.t2Space

/-- `DiagRescale 𝕜 J E v` inherits completeness (`CompleteSpace`) from `E`. -/
instance instCompleteSpace [UniformSpace E] [CompleteSpace E] :
    CompleteSpace (DiagRescale 𝕜 J E v) := by
  rw [completeSpace_iff_isComplete_range isUniformInducing_toTarget,
    show Set.range (DiagRescale.toTarget : DiagRescale 𝕜 J E v → E) = Set.univ from
      Set.eq_univ_of_forall fun y ↦ ⟨⟨y⟩, rfl⟩]
  exact isComplete_univ

/-- `DiagRescale 𝕜 J E v` inherits nontriviality (`Nontrivial`) from `E`. -/
instance instNontrivial [Nontrivial E] : Nontrivial (DiagRescale 𝕜 J E v) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne E; ⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg DiagRescale.toTarget h)⟩

end DiagRescale

section DiagRescaleEquiv
variable {𝕜 J E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]

/-- Canonical topological linear isomorphism `φ_v : DiagRescale 𝕜 J E v ≃L[𝕜] E` sending
`y ∈ X_v` to `y.toTarget ∈ E` (`(x_j)_{j ∈ J} ↦ (v_j x_j)_{j ∈ J}`). -/
def diagRescaleEquiv (v : J → 𝕜) : DiagRescale 𝕜 J E v ≃L[𝕜] E where
  toLinearEquiv := { toFun := DiagRescale.toTarget, invFun := DiagRescale.mk
                     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
                     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  continuous_toFun := DiagRescale.isUniformInducing_toTarget.isInducing.continuous
  continuous_invFun :=
    DiagRescale.isUniformInducing_toTarget.isInducing.continuous_iff.mpr continuous_id

@[simp, grind =] theorem diagRescaleEquiv_apply (v : J → 𝕜) (y : DiagRescale 𝕜 J E v) :
    diagRescaleEquiv v y = y.toTarget := (rfl)

@[simp, grind =] theorem diagRescaleEquiv_symm_apply (v : J → 𝕜) (x : E) :
    (diagRescaleEquiv (J := J) v).symm x = ⟨x⟩ := (rfl)

/-- `DiagRescale 𝕜 J E v` inherits the Fréchet space structure (`IsFrechetSpace 𝕜`) from `E`. -/
instance DiagRescale.instIsFrechetSpace [hE : IsFrechetSpace 𝕜 E] (v : J → 𝕜) :
    IsFrechetSpace 𝕜 (DiagRescale 𝕜 J E v) := by
  have := hE.isUniformAddGroup; have := hE.t2Space; have := hE.completeSpace
  obtain ⟨q, -, hq⟩ := hE.exists_monotone_nat
  have hq' : WithSeminorms (fun k ↦ (q k).comp (diagRescaleEquiv (J := J) v).toLinearMap) :=
    DiagRescale.isUniformInducing_toTarget.isInducing.withSeminorms hq
  exact IsFrechetSpace.of_withSeminorms hq'

/-- `IsFrechetSequenceSpace` structure on `DiagRescale 𝕜 J E v` when `∀ j, v j ≠ 0`. -/
@[instance_reducible] def DiagRescale.isFrechetSequenceSpace [IsFrechetSequenceSpace 𝕜 J E]
    (v : J → 𝕜) (hv : ∀ j : J, v j ≠ 0) : IsFrechetSequenceSpace 𝕜 J (DiagRescale 𝕜 J E v) where
  toIsFrechetSpace := inferInstance
  coord j := ((v j)⁻¹ • seqCoord 𝕜 J (E := E) j).comp (diagRescaleEquiv v).toContinuousLinearMap
  coord_injective _ _ h := DiagRescale.ext <| IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := J)
    fun j ↦ mul_left_cancel₀ (inv_ne_zero (hv j)) (congrFun h j)

@[simp, grind =] theorem DiagRescale.coord_apply [IsFrechetSequenceSpace 𝕜 J E] (v : J → 𝕜)
    (hv : ∀ j : J, v j ≠ 0) (y : DiagRescale 𝕜 J E v) (j : J) :
    @seqCoord 𝕜 J (DiagRescale 𝕜 J E v) _ _ _ _ (DiagRescale.isFrechetSequenceSpace v hv) j y =
      (v j)⁻¹ * seqCoord 𝕜 J j (diagRescaleEquiv v y) := (rfl)

/-- Fundamental coordinate rescaling identity `coord_E j (φ_v y) = v j * coord_{X_v} j y`. -/
theorem coord_diagRescaleEquiv [IsFrechetSequenceSpace 𝕜 J E] (v : J → 𝕜) (hv : ∀ j : J, v j ≠ 0)
    (y : DiagRescale 𝕜 J E v) (j : J) :
    seqCoord 𝕜 J j (diagRescaleEquiv v y) = v j * @seqCoord 𝕜 J (DiagRescale 𝕜 J E v) _ _ _ _
      (DiagRescale.isFrechetSequenceSpace v hv) j y := by
  rw [DiagRescale.coord_apply, mul_inv_cancel_left₀ (hv j)]

end DiagRescaleEquiv

section DiagRescaleConjugacy

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 ℤ E]

/-- `HasBilateralBasisInt` on `DiagRescale 𝕜 ℤ E v` with unit vectors `φ_v⁻¹(v_j • e_j)`. -/
@[instance_reducible] def DiagRescale.hasBilateralBasisInt [HasBilateralBasisInt 𝕜 E] (v : ℤ → 𝕜)
    (hv : ∀ j : ℤ, v j ≠ 0) : @HasBilateralBasisInt 𝕜 _ (DiagRescale 𝕜 ℤ E v) _ _ _
      (DiagRescale.isFrechetSequenceSpace v hv) := by
  let _ : IsFrechetSequenceSpace 𝕜 ℤ (DiagRescale 𝕜 ℤ E v) :=
    DiagRescale.isFrechetSequenceSpace v hv
  exact {
    e := fun j ↦ (diagRescaleEquiv v).symm (v j • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)
    coord_e := fun i j ↦ by
      rw [DiagRescale.coord_apply v hv, ContinuousLinearEquiv.apply_symm_apply, map_smul,
        smul_eq_mul, HasBilateralBasisInt.coord_e]
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hv i)]
      · simp [hij]
    tendsto_partialSum := fun y ↦
      (((diagRescaleEquiv (J := ℤ) v).symm.continuous.tendsto y.toTarget).comp
        (HasBilateralBasisInt.tendsto_partialSum (𝕜 := 𝕜) (E := E) y.toTarget)).congr fun mn ↦ by
        simp only [Function.comp_apply, map_sum, map_smul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [DiagRescale.coord_apply v hv, diagRescaleEquiv_apply, smul_smul,
          mul_right_comm, inv_mul_cancel₀ (hv j), one_mul] }

/-- `diagRescaleEquiv v` maps the `j`-th canonical bilateral basis vector of `DiagRescale 𝕜 ℤ E v`
to `v j • e_j` in `E`. -/
theorem diagRescaleEquiv_e [HasBilateralBasisInt 𝕜 E] (v : ℤ → 𝕜) (hv : ∀ j : ℤ, v j ≠ 0) (j : ℤ) :
    diagRescaleEquiv v (@HasBilateralBasisInt.e 𝕜 _ (DiagRescale 𝕜 ℤ E v) _ _ _
      (DiagRescale.isFrechetSequenceSpace v hv) (DiagRescale.hasBilateralBasisInt v hv) j) =
      v j • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j := (rfl)

/-- **Diagonal rescaling conjugacy theorem**: for any nonzero weight sequence `w : ℤ → 𝕜` defining
an invertible bilateral weighted backward shift `B_w : E ≃L[𝕜] E`, setting
`v = shiftWeightCocycle w` makes the unweighted bilateral backward shift `B` invertible on
`DiagRescale 𝕜 ℤ E v` and conjugates `B_w` to `B` via `B_w ∘ φ_v = φ_v ∘ B`. -/
theorem diagRescaleEquiv_comp_unweighted_eq_weighted (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiBackwardInv 𝕜 E w) (hinv : IsBiBackwardSymmInv 𝕜 E w) :
    let v : ℤ → 𝕜 := shiftWeightCocycle w
    let hv : ∀ j : ℤ, v j ≠ 0 := shiftWeightCocycle_ne_zero hw
    let instFS : IsFrechetSequenceSpace 𝕜 ℤ (DiagRescale 𝕜 ℤ E v) :=
      DiagRescale.isFrechetSequenceSpace v hv
    ∃ (hmem1 : @IsBiBackwardInv 𝕜 (DiagRescale 𝕜 ℤ E v) _ _ _ _ instFS (fun _ ↦ 1))
      (hinv1 : @IsBiBackwardSymmInv 𝕜 (DiagRescale 𝕜 ℤ E v) _ _ _ _ instFS (fun _ ↦ 1)),
      ∀ y : DiagRescale 𝕜 ℤ E v, biBackwardShiftCLE w hw hmem hinv (diagRescaleEquiv v y) =
        diagRescaleEquiv v (@biBackwardShiftCLE 𝕜 (DiagRescale 𝕜 ℤ E v) _ _ _ _ instFS
          (fun _ ↦ 1) (fun _ ↦ one_ne_zero) hmem1 hinv1 y) := by
  let v : ℤ → 𝕜 := shiftWeightCocycle w; have hv : ∀ j : ℤ, v j ≠ 0 := shiftWeightCocycle_ne_zero hw
  let instFS : IsFrechetSequenceSpace 𝕜 ℤ (DiagRescale 𝕜 ℤ E v) :=
    DiagRescale.isFrechetSequenceSpace v hv
  have hmem1 : @IsBiBackwardInv 𝕜 (DiagRescale 𝕜 ℤ E v) _ _ _ _ instFS (fun _ ↦ 1) := fun y ↦
    ⟨⟨biBackwardShiftCLE w hw hmem hinv y.toTarget⟩, fun j ↦ by
      rw [DiagRescale.coord_apply v hv, DiagRescale.coord_apply v hv, diagRescaleEquiv_apply,
        diagRescaleEquiv_apply, coord_biBackwardShiftCLE, one_mul, ← mul_assoc]
      congr 1; dsimp only [v]; rw [← mul_shiftWeightCocycle_add_one hw j, mul_inv,
        mul_comm (w (j + 1))⁻¹, mul_assoc, inv_mul_cancel₀ (hw (j + 1)), mul_one]⟩
  have hinv1 : @IsBiBackwardSymmInv 𝕜 (DiagRescale 𝕜 ℤ E v) _ _ _ _ instFS (fun _ ↦ 1) := fun y ↦
    ⟨⟨(biBackwardShiftCLE w hw hmem hinv).symm y.toTarget⟩, fun j ↦ by
      rw [DiagRescale.coord_apply v hv, DiagRescale.coord_apply v hv, diagRescaleEquiv_apply,
        diagRescaleEquiv_apply, coord_biBackwardShiftCLE_symm, inv_one, one_mul, ← mul_assoc]
      congr 1; dsimp only [v]; rw [← mul_shiftWeightCocycle hw j, mul_inv, mul_comm]⟩
  refine ⟨hmem1, hinv1, fun y ↦ IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun j ↦ ?_⟩
  rw [coord_diagRescaleEquiv v hv, coord_biBackwardShiftCLE,
    @coord_biBackwardShiftCLE 𝕜 (DiagRescale 𝕜 ℤ E v) _ _ _ _ instFS,
    one_mul, coord_diagRescaleEquiv v hv y (j + 1), ← mul_assoc]
  exact congrArg (· * _) (mul_shiftWeightCocycle_add_one hw j)

end DiagRescaleConjugacy

end SequenceSpace
