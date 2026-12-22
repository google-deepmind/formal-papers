module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.PiSystem

/-!
# Distributional Maps, Embeddings, Isomorphisms, and Generated `σ`-Algebra Extensions

This module develops the theory of distributional maps, linear distributional embeddings, and
distributional isomorphisms between subspaces of `Lᵖ` spaces over measure spaces, proves
Cramér–Wold joint distribution preservation and `Lᵖ` limit stability on finite measure spaces, and
establishes the simultaneous `Lᵖ` and `L²` extension of any distributional isomorphism (`1 ≤ p < ∞`)
to the generated sub-`σ`-algebras.

## Main declarations

* `MeasureTheory.IsDistributionalMap`, `MeasureTheory.DistributionalEmbedding`,
  `MeasureTheory.DistributionalIso`, `MeasureTheory.IsDistributionallyIsomorphic`:
  distributional maps, linear distributional embeddings, and distributional isomorphisms between
  subspaces of `Lp ℝ p μ`.
* `MeasureTheory.identDistrib_pi_of_isDistributional`,
  `MeasureTheory.identDistrib_of_tendsto_Lp`:
  Cramér–Wold joint distribution preservation for finite tuples under real-linear distributional
  maps, and preservation of equality in distribution under `Lᵖ` convergence (`1 ≤ p ≤ ∞`) on finite
  measure spaces.
* `MeasureTheory.exists_distributional_extension_sigma`:
  simultaneous `Lᵖ` and `L²` extension of a distributional isomorphism `e : DistributionalIso p X Y`
  (`1 ≤ p < ∞`) to distributional linear isometry equivalences on `lpMeas` over generated
  sub-`σ`-algebras, agreeing almost everywhere on `Lᵖ ∩ L²`.

## References

* Konstantinos Konstantos, Pavlos Motakis, *Orthogonal factors of operators on the Rosenthal
  X_{p,w} spaces and the Bourgain-Rosenthal-Schechtman R_ω^p space*, arXiv:2401.09583 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Complex

namespace MeasureTheory

/-! ### Section 1: Distributional Maps, Embeddings, and Isomorphisms -/

section DistributionalMaps

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''} {p : ℝ≥0∞}

/-- A map from a subspace `X ≤ Lp ℝ p μ` into `Lp ℝ p μ'` is *distributional* if every element of
`X` has the same distribution as its image. -/
def IsDistributionalMap {X : Submodule ℝ (Lp ℝ p μ)} (f : X → Lp ℝ p μ') : Prop :=
  ∀ x : X, ProbabilityTheory.IdentDistrib (x.val : Ω → ℝ) (f x : Ω' → ℝ) μ μ'

@[simp, grind =]
theorem isDistributionalMap_iff {X : Submodule ℝ (Lp ℝ p μ)} (f : X → Lp ℝ p μ') :
    IsDistributionalMap f ↔
      ∀ x : X, ProbabilityTheory.IdentDistrib (x.val : Ω → ℝ) (f x : Ω' → ℝ) μ μ' := Iff.rfl

/-- A distributional map preserves `eLpNorm` for every exponent `q`. -/
theorem IsDistributionalMap.eLpNorm_eq {X : Submodule ℝ (Lp ℝ p μ)} {f : X → Lp ℝ p μ'}
    (hf : IsDistributionalMap f) (q : ℝ≥0∞) (x : X) :
    eLpNorm (f x : Ω' → ℝ) q μ' = eLpNorm (x.val : Ω → ℝ) q μ := ((hf x).eLpNorm_eq q).symm

/-- A distributional map preserves the `Lᵖ` norm (`1 ≤ p ≤ ∞`). -/
theorem IsDistributionalMap.norm_eq [Fact (1 ≤ p)] {X : Submodule ℝ (Lp ℝ p μ)} {f : X → Lp ℝ p μ'}
    (hf : IsDistributionalMap f) (x : X) : ‖f x‖ = ‖x‖ := by
  change ‖f x‖ = ‖x.val‖; rw [Lp.norm_def, Lp.norm_def, hf.eLpNorm_eq p x]

/-- A distributional map preserves `MemLp` membership at every exponent `q`. -/
theorem IsDistributionalMap.memLp_iff {X : Submodule ℝ (Lp ℝ p μ)} {f : X → Lp ℝ p μ'}
    (hf : IsDistributionalMap f) (q : ℝ≥0∞) (x : X) :
    MemLp (f x : Ω' → ℝ) q μ' ↔ MemLp (x.val : Ω → ℝ) q μ := (hf x).memLp_iff.symm

/-- A distributional map preserves Bochner integrals. -/
theorem IsDistributionalMap.integral_eq {X : Submodule ℝ (Lp ℝ p μ)} {f : X → Lp ℝ p μ'}
    (hf : IsDistributionalMap f) (x : X) :
    ∫ ω', (f x : Ω' → ℝ) ω' ∂μ' = ∫ ω, (x.val : Ω → ℝ) ω ∂μ := (hf x).integral_eq.symm

/-- A real-linear map `X →ₗ[ℝ] Y` between `Lᵖ` subspaces preserving distributions. -/
structure DistributionalEmbedding (p : ℝ≥0∞)
    (X : Submodule ℝ (Lp ℝ p μ)) (Y : Submodule ℝ (Lp ℝ p μ')) where
  /-- The underlying real-linear map. -/
  toLinearMap : X →ₗ[ℝ] Y
  /-- Every element has the same distribution as its image. -/
  identDistrib' : ∀ x : X,
    ProbabilityTheory.IdentDistrib (x.val : Ω → ℝ) ((toLinearMap x).val : Ω' → ℝ) μ μ'

namespace DistributionalEmbedding

variable {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
  {Z : Submodule ℝ (Lp ℝ p μ'')}

/-- Function coercion for `DistributionalEmbedding`. -/
instance instFunLike : FunLike (DistributionalEmbedding p X Y) X Y where
  coe j := j.toLinearMap
  coe_injective j₁ j₂ h := by cases j₁; cases j₂; congr; exact DFunLike.coe_injective h

/-- Real-linear map class instance for `DistributionalEmbedding`. -/
instance instLinearMapClass : LinearMapClass (DistributionalEmbedding p X Y) ℝ X Y where
  map_add j := j.toLinearMap.map_add
  map_smulₛₗ j := j.toLinearMap.map_smul

@[ext] theorem ext {j₁ j₂ : DistributionalEmbedding p X Y} (h : ∀ x, j₁ x = j₂ x) : j₁ = j₂ :=
  DFunLike.ext j₁ j₂ h

@[simp] theorem coe_toLinearMap (j : DistributionalEmbedding p X Y) :
    (j.toLinearMap : X → Y) = j := rfl

/-- Every element of `X` is identically distributed with its image under `j`. -/
theorem identDistrib (j : DistributionalEmbedding p X Y) (x : X) :
    ProbabilityTheory.IdentDistrib (x.val : Ω → ℝ) ((j x).val : Ω' → ℝ) μ μ' := j.identDistrib' x

/-- A `DistributionalEmbedding` induces an `IsDistributionalMap` into the ambient `Lᵖ` space. -/
theorem isDistributionalMap (j : DistributionalEmbedding p X Y) :
    IsDistributionalMap (fun x : X ↦ (j x).val) := j.identDistrib

/-- The identity distributional embedding of a subspace into itself. -/
def id (p : ℝ≥0∞) (X : Submodule ℝ (Lp ℝ p μ)) : DistributionalEmbedding p X X where
  toLinearMap := LinearMap.id
  identDistrib' x :=
    ProbabilityTheory.IdentDistrib.refl (Lp.aestronglyMeasurable x.val).aemeasurable

@[simp, grind =] theorem id_apply (x : X) : DistributionalEmbedding.id p X x = x := rfl

/-- Composition of distributional embeddings. -/
def comp (j₁ : DistributionalEmbedding p Y Z) (j₂ : DistributionalEmbedding p X Y) :
    DistributionalEmbedding p X Z where
  toLinearMap := j₁.toLinearMap.comp j₂.toLinearMap
  identDistrib' x := (j₂.identDistrib x).trans (j₁.identDistrib (j₂ x))

@[simp, grind =] theorem comp_apply (j₁ : DistributionalEmbedding p Y Z)
    (j₂ : DistributionalEmbedding p X Y) (x : X) : (j₁.comp j₂) x = j₁ (j₂ x) := rfl

@[simp] theorem comp_id (j : DistributionalEmbedding p X Y) :
    j.comp (DistributionalEmbedding.id p X) = j := rfl

@[simp] theorem id_comp (j : DistributionalEmbedding p X Y) :
    (DistributionalEmbedding.id p Y).comp j = j := rfl

/-- Associativity of composition of distributional embeddings. -/
theorem comp_assoc {Ω₃ : Type*} [MeasurableSpace Ω₃] {μ₃ : Measure Ω₃}
    {W : Submodule ℝ (Lp ℝ p μ₃)} (j₁ : DistributionalEmbedding p Z W)
    (j₂ : DistributionalEmbedding p Y Z) (j₃ : DistributionalEmbedding p X Y) :
    (j₁.comp j₂).comp j₃ = j₁.comp (j₂.comp j₃) := rfl

/-- The image of a distributional embedding, viewed as a submodule of the ambient `Lp ℝ p μ'`. -/
def range (j : DistributionalEmbedding p X Y) : Submodule ℝ (Lp ℝ p μ') :=
  LinearMap.range (Y.subtype.comp j.toLinearMap)

/-- Definitional unfolding of `DistributionalEmbedding.range`. -/
theorem range_def (j : DistributionalEmbedding p X Y) :
    j.range = LinearMap.range (Y.subtype.comp j.toLinearMap) := rfl

@[simp, grind =] theorem mem_range (j : DistributionalEmbedding p X Y) {y : Lp ℝ p μ'} :
    y ∈ j.range ↔ ∃ x : X, (j x).val = y := Iff.rfl

/-- The range of `j : DistributionalEmbedding p X Y` is contained in `Y`. -/
theorem range_le (j : DistributionalEmbedding p X Y) : j.range ≤ Y := by
  rintro y ⟨x, rfl⟩; exact (j x).property

/-- Monotonicity of ranges under right composition of distributional embeddings. -/
theorem range_comp_le (j₁ : DistributionalEmbedding p Y Z) (j₂ : DistributionalEmbedding p X Y) :
    (j₁.comp j₂).range ≤ j₁.range := by rintro z ⟨x, rfl⟩; exact ⟨j₂ x, rfl⟩

section Normed

variable [Fact (1 ≤ p)]

theorem norm_map (j : DistributionalEmbedding p X Y) (x : X) : ‖j x‖ = ‖x‖ :=
  j.isDistributionalMap.norm_eq x

/-- A distributional embedding induces a real-linear isometry `X →ₗᵢ[ℝ] Y`. -/
def toLinearIsometry (j : DistributionalEmbedding p X Y) : X →ₗᵢ[ℝ] Y where
  toLinearMap := j.toLinearMap
  norm_map' := j.norm_map

@[simp, grind =] theorem toLinearIsometry_apply (j : DistributionalEmbedding p X Y) (x : X) :
    j.toLinearIsometry x = j x := rfl

/-- The continuous linear map underlying a distributional embedding. -/
def toContinuousLinearMap (j : DistributionalEmbedding p X Y) : X →L[ℝ] Y :=
  j.toLinearIsometry.toContinuousLinearMap

@[simp, grind =] theorem toContinuousLinearMap_apply (j : DistributionalEmbedding p X Y) (x : X) :
    j.toContinuousLinearMap x = j x := rfl

/-- The operator norm of a distributional embedding is at most `1`. -/
theorem norm_toContinuousLinearMap_le (j : DistributionalEmbedding p X Y) :
    ‖j.toContinuousLinearMap‖ ≤ 1 := j.toLinearIsometry.norm_toContinuousLinearMap_le

/-- Every distributional embedding (`1 ≤ p ≤ ∞`) is injective. -/
theorem injective (j : DistributionalEmbedding p X Y) : Function.Injective j :=
  j.toLinearIsometry.injective

/-- The linear isometry equivalence `X ≃ₗᵢ[ℝ] j.range` induced by a distributional embedding. -/
def equivRange (j : DistributionalEmbedding p X Y) : X ≃ₗᵢ[ℝ] j.range :=
  let f : X →ₗᵢ[ℝ] Lp ℝ p μ' := Y.subtypeₗᵢ.comp j.toLinearIsometry
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := f.toLinearMap.rangeRestrict, norm_map' := fun x ↦ j.norm_map x }
    f.toLinearMap.surjective_rangeRestrict

@[simp, grind =] theorem equivRange_apply (j : DistributionalEmbedding p X Y) (x : X) :
    (j.equivRange x).val = (j x).val := rfl

/-- The continuous inverse `j.range →L[ℝ] X` of a distributional embedding on its range. -/
def symmRange (j : DistributionalEmbedding p X Y) : j.range →L[ℝ] X :=
  j.equivRange.symm.toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `DistributionalEmbedding.symmRange`. -/
theorem symmRange_def (j : DistributionalEmbedding p X Y) :
    j.symmRange = j.equivRange.symm.toLinearIsometry.toContinuousLinearMap := rfl

@[simp] theorem symmRange_apply_self (j : DistributionalEmbedding p X Y) (x : X) :
    j.symmRange ⟨(j x).val, ⟨x, rfl⟩⟩ = x := j.equivRange.symm_apply_apply x

@[simp] theorem apply_symmRange (j : DistributionalEmbedding p X Y) (y : j.range) :
    (j (j.symmRange y)).val = y.val := congrArg Subtype.val (j.equivRange.apply_symm_apply y)

/-- The operator norm of `symmRange` is at most `1`. -/
theorem norm_symmRange_le (j : DistributionalEmbedding p X Y) : ‖j.symmRange‖ ≤ 1 :=
  j.equivRange.symm.toLinearIsometry.norm_toContinuousLinearMap_le

end Normed

end DistributionalEmbedding

/-- A real-linear equivalence `X ≃ₗ[ℝ] Y` between `Lᵖ` subspaces preserving distributions. -/
structure DistributionalIso (p : ℝ≥0∞)
    (X : Submodule ℝ (Lp ℝ p μ)) (Y : Submodule ℝ (Lp ℝ p μ')) where
  /-- The underlying real-linear equivalence. -/
  toLinearEquiv : X ≃ₗ[ℝ] Y
  /-- Every element has the same distribution as its image. -/
  identDistrib' : ∀ x : X,
    ProbabilityTheory.IdentDistrib (x.val : Ω → ℝ) ((toLinearEquiv x).val : Ω' → ℝ) μ μ'

namespace DistributionalIso

variable {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
  {Z : Submodule ℝ (Lp ℝ p μ'')}

/-- Equivalence coercion for `DistributionalIso`. -/
instance instEquivLike : EquivLike (DistributionalIso p X Y) X Y where
  coe e := e.toLinearEquiv; inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv; right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- Real-linear equivalence class instance for `DistributionalIso`. -/
instance instLinearEquivClass : LinearEquivClass (DistributionalIso p X Y) ℝ X Y where
  map_add e := e.toLinearEquiv.map_add; map_smulₛₗ e := e.toLinearEquiv.map_smul

@[ext] theorem ext {e₁ e₂ : DistributionalIso p X Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toLinearEquiv (e : DistributionalIso p X Y) : (e.toLinearEquiv : X → Y) = e :=
  rfl

/-- Every element of `X` is identically distributed with its image under `e`. -/
theorem identDistrib (e : DistributionalIso p X Y) (x : X) :
    ProbabilityTheory.IdentDistrib (x.val : Ω → ℝ) ((e x).val : Ω' → ℝ) μ μ' := e.identDistrib' x

/-- A `DistributionalIso` induces an `IsDistributionalMap` into the ambient `Lᵖ` space. -/
theorem isDistributionalMap (e : DistributionalIso p X Y) :
    IsDistributionalMap (fun x : X ↦ (e x).val) := e.identDistrib

/-- The identity distributional isomorphism. -/
def refl (p : ℝ≥0∞) (X : Submodule ℝ (Lp ℝ p μ)) : DistributionalIso p X X where
  toLinearEquiv := LinearEquiv.refl ℝ X
  identDistrib' x :=
    ProbabilityTheory.IdentDistrib.refl (Lp.aestronglyMeasurable x.val).aemeasurable

@[simp, grind =] theorem refl_apply (x : X) : DistributionalIso.refl p X x = x := rfl

/-- The inverse of a distributional isomorphism. -/
def symm (e : DistributionalIso p X Y) : DistributionalIso p Y X where
  toLinearEquiv := e.toLinearEquiv.symm
  identDistrib' y := by
    have h := (e.identDistrib' (e.toLinearEquiv.symm y)).symm
    rwa [e.toLinearEquiv.apply_symm_apply] at h

@[simp, grind =] theorem symm_apply_apply (e : DistributionalIso p X Y) (x : X) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : DistributionalIso p X Y) (y : Y) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

@[simp] theorem symm_symm (e : DistributionalIso p X Y) : e.symm.symm = e := rfl

/-- Composition of distributional isomorphisms. -/
def trans (e₁ : DistributionalIso p X Y) (e₂ : DistributionalIso p Y Z) :
    DistributionalIso p X Z where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  identDistrib' x := (e₁.identDistrib x).trans (e₂.identDistrib (e₁ x))

@[simp, grind =] theorem trans_apply (e₁ : DistributionalIso p X Y)
    (e₂ : DistributionalIso p Y Z) (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- View a distributional isomorphism as a distributional embedding. -/
def toDistributionalEmbedding (e : DistributionalIso p X Y) : DistributionalEmbedding p X Y where
  toLinearMap := e.toLinearEquiv.toLinearMap; identDistrib' := e.identDistrib'

@[simp, grind =] theorem toDistributionalEmbedding_apply (e : DistributionalIso p X Y) (x : X) :
    e.toDistributionalEmbedding x = e x := rfl

theorem norm_map [Fact (1 ≤ p)] (e : DistributionalIso p X Y) (x : X) : ‖e x‖ = ‖x‖ :=
  e.isDistributionalMap.norm_eq x

/-- A distributional isomorphism induces a linear isometry equivalence `X ≃ₗᵢ[ℝ] Y`. -/
def toLinearIsometryEquiv [Fact (1 ≤ p)] (e : DistributionalIso p X Y) : X ≃ₗᵢ[ℝ] Y where
  toLinearEquiv := e.toLinearEquiv; norm_map' := e.norm_map

@[simp, grind =] theorem toLinearIsometryEquiv_apply [Fact (1 ≤ p)]
    (e : DistributionalIso p X Y) (x : X) : e.toLinearIsometryEquiv x = e x := rfl

@[simp, grind =] theorem toLinearIsometryEquiv_symm_apply [Fact (1 ≤ p)]
    (e : DistributionalIso p X Y) (y : Y) : e.toLinearIsometryEquiv.symm y = e.symm y := rfl

end DistributionalIso

/-- A distributional embedding `j : X → Y` induces a distributional isomorphism `X ≃ j.range`. -/
def DistributionalEmbedding.isoRange [Fact (1 ≤ p)]
    {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (j : DistributionalEmbedding p X Y) : DistributionalIso p X j.range where
  toLinearEquiv := j.equivRange.toLinearEquiv; identDistrib' x := j.identDistrib x

@[simp, grind =] theorem DistributionalEmbedding.isoRange_apply [Fact (1 ≤ p)]
    {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (j : DistributionalEmbedding p X Y) (x : X) : (j.isoRange x).val = (j x).val := rfl

@[simp] theorem DistributionalEmbedding.isoRange_symm_apply [Fact (1 ≤ p)]
    {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (j : DistributionalEmbedding p X Y) (y : j.range) : j.isoRange.symm y = j.symmRange y := rfl

/-- Two subspaces `X ≤ Lp ℝ p μ` and `Y ≤ Lp ℝ p μ'` are *distributionally isomorphic* if there
exists a distributional isomorphism between them. -/
def IsDistributionallyIsomorphic (p : ℝ≥0∞)
    (X : Submodule ℝ (Lp ℝ p μ)) (Y : Submodule ℝ (Lp ℝ p μ')) : Prop :=
  Nonempty (DistributionalIso p X Y)

@[simp, grind =] theorem isDistributionallyIsomorphic_iff (p : ℝ≥0∞)
    (X : Submodule ℝ (Lp ℝ p μ)) (Y : Submodule ℝ (Lp ℝ p μ')) :
    IsDistributionallyIsomorphic p X Y ↔ Nonempty (DistributionalIso p X Y) := Iff.rfl

/-- Reflexivity of distributional isomorphism. -/
theorem IsDistributionallyIsomorphic.refl (p : ℝ≥0∞) (X : Submodule ℝ (Lp ℝ p μ)) :
    IsDistributionallyIsomorphic p X X := ⟨DistributionalIso.refl p X⟩

/-- Symmetry of distributional isomorphism. -/
theorem IsDistributionallyIsomorphic.symm {X : Submodule ℝ (Lp ℝ p μ)}
    {Y : Submodule ℝ (Lp ℝ p μ')} (h : IsDistributionallyIsomorphic p X Y) :
    IsDistributionallyIsomorphic p Y X := h.map DistributionalIso.symm

/-- Transitivity of distributional isomorphism. -/
theorem IsDistributionallyIsomorphic.trans {X : Submodule ℝ (Lp ℝ p μ)}
    {Y : Submodule ℝ (Lp ℝ p μ')} {Z : Submodule ℝ (Lp ℝ p μ'')}
    (h₁ : IsDistributionallyIsomorphic p X Y) (h₂ : IsDistributionallyIsomorphic p Y Z) :
    IsDistributionallyIsomorphic p X Z := ⟨h₁.some.trans h₂.some⟩

end DistributionalMaps

/-! ### Section 2: Joint Distribution Preservation and Extension to Generated `σ`-Algebras -/

section JointDistributionAndExtension

variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {p : ℝ≥0∞}

private lemma charFun_map_pi_eq {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {p : ℝ≥0∞} (ν : Measure α) (f : ι → Lp ℝ p ν)
    (hfm : AEMeasurable (fun a i ↦ (f i : α → ℝ) a) ν) (t : PiLp 2 (fun _ : ι ↦ ℝ)) :
    charFun ((ν.map (fun a i ↦ (f i : α → ℝ) a)).map (MeasurableEquiv.toLp 2 (ι → ℝ))) t =
      ∫ a, Complex.exp (((∑ i : ι, (t i) • f i : Lp ℝ p ν) : α → ℝ) a * Complex.I) ∂ν := by
  have hme : Measurable (fun v : PiLp 2 (fun _ : ι ↦ ℝ) ↦ Complex.exp (⟪v, t⟫_ℝ * Complex.I)) :=
    by fun_prop
  have hme' : Measurable (fun v : ι → ℝ ↦
      Complex.exp (⟪(MeasurableEquiv.toLp 2 (ι → ℝ)) v, t⟫_ℝ * Complex.I)) :=
    hme.comp (MeasurableEquiv.measurable _)
  rw [charFun_apply, integral_map (MeasurableEquiv.measurable _).aemeasurable
    hme.aestronglyMeasurable, integral_map hfm hme'.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset ι) (fun i ↦ (t i) • f i),
    ae_all_iff.mpr fun i : ι ↦ Lp.coeFn_smul (t i) (f i)] with a ha has
  simp only [MeasurableEquiv.coe_toLp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    ha, Finset.sum_apply]
  congr 3; exact Finset.sum_congr rfl fun i _ ↦ by simpa [mul_comm] using (has i).symm

/-- **Cramér–Wold joint distribution preservation**: any real-linear distributional map
`T : X →ₗ[ℝ] Lp ℝ p μ'` between finite measure spaces preserves the joint distribution of every
finite tuple of elements of `X`. -/
theorem identDistrib_pi_of_isDistributional [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    {X : Submodule ℝ (Lp ℝ p μ)} (T : X →ₗ[ℝ] Lp ℝ p μ') (hT : IsDistributionalMap T)
    {ι : Type*} [Finite ι] (x : ι → X) :
    ProbabilityTheory.IdentDistrib
      (fun ω i ↦ ((x i).val : Ω → ℝ) ω) (fun ω' i ↦ (T (x i) : Ω' → ℝ) ω') μ μ' := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let F : Ω → ι → ℝ := fun ω i ↦ ((x i).val : Ω → ℝ) ω
  let G : Ω' → ι → ℝ := fun ω' i ↦ (T (x i) : Ω' → ℝ) ω'
  have hFm : AEMeasurable F μ :=
    aemeasurable_pi_iff.mpr fun i ↦ (Lp.aestronglyMeasurable (x i).val).aemeasurable
  have hGm : AEMeasurable G μ' :=
    aemeasurable_pi_iff.mpr fun i ↦ (Lp.aestronglyMeasurable (T (x i))).aemeasurable
  refine ⟨hFm, hGm, (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective ?_⟩
  have : IsFiniteMeasure (μ.map F) := Measure.isFiniteMeasure_map μ F
  have : IsFiniteMeasure (μ'.map G) := Measure.isFiniteMeasure_map μ' G
  have : IsFiniteMeasure ((μ.map F).map (MeasurableEquiv.toLp 2 (ι → ℝ))) :=
    Measure.isFiniteMeasure_map (μ.map F) _
  have : IsFiniteMeasure ((μ'.map G).map (MeasurableEquiv.toLp 2 (ι → ℝ))) :=
    Measure.isFiniteMeasure_map (μ'.map G) _
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_map_pi_eq μ (fun i ↦ (x i).val) hFm t, charFun_map_pi_eq μ' (fun i ↦ T (x i)) hGm t]
  let z : X := ∑ i : ι, (t i) • x i
  have hz1 : z.val = ∑ i : ι, (t i) • (x i).val := by simp [z]
  have hz2 : T z = ∑ i : ι, (t i) • T (x i) := by simp [z, map_sum, map_smul]
  rw [← hz1, ← hz2]
  exact ((hT z).comp
    (by fun_prop : Measurable fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I))).integral_eq

/-- Equality in distribution is preserved under `Lᵖ` convergence (`1 ≤ p ≤ ∞`) on finite measure
spaces. -/
theorem identDistrib_of_tendsto_Lp [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [Fact (1 ≤ p)]
    {f : ℕ → Lp ℝ p μ} {g : ℕ → Lp ℝ p μ'} {f₀ : Lp ℝ p μ} {g₀ : Lp ℝ p μ'}
    (hf : Tendsto f atTop (𝓝 f₀)) (hg : Tendsto g atTop (𝓝 g₀))
    (hfg : ∀ n, ProbabilityTheory.IdentDistrib (f n : Ω → ℝ) (g n : Ω' → ℝ) μ μ') :
    ProbabilityTheory.IdentDistrib (f₀ : Ω → ℝ) (g₀ : Ω' → ℝ) μ μ' := by
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hf_ae : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ (f (φ (ψ m)) : Ω → ℝ) ω) atTop (𝓝 ((f₀ : Ω → ℝ) ω)) :=
    hφ_ae.mono fun ω hω ↦ hω.comp hψ_mono.tendsto_atTop
  have hf0m : AEMeasurable (f₀ : Ω → ℝ) μ := (Lp.aestronglyMeasurable f₀).aemeasurable
  have hg0m : AEMeasurable (g₀ : Ω' → ℝ) μ' := (Lp.aestronglyMeasurable g₀).aemeasurable
  refine ⟨hf0m, hg0m, ?_⟩
  have : IsFiniteMeasure (μ.map (f₀ : Ω → ℝ)) := Measure.isFiniteMeasure_map μ _
  have : IsFiniteMeasure (μ'.map (g₀ : Ω' → ℝ)) := Measure.isFiniteMeasure_map μ' _
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  let u : ℝ → ℂ := fun r ↦ Complex.exp ((⟪r, t⟫_ℝ : ℂ) * Complex.I)
  have hu_cont : Continuous u := by fun_prop
  rw [charFun_apply, charFun_apply, integral_map hf0m hu_cont.measurable.aestronglyMeasurable,
    integral_map hg0m hu_cont.measurable.aestronglyMeasurable]
  have htf := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ hu_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) (integrable_const 1)
    (fun _ ↦ ae_of_all _ fun _ ↦ by simp only [u, Complex.norm_exp_ofReal_mul_I, le_refl])
    (hf_ae.mono fun ω hω ↦ (hu_cont.tendsto _).comp hω)
  have htg := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ hu_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) (integrable_const 1)
    (fun _ ↦ ae_of_all _ fun _ ↦ by simp only [u, Complex.norm_exp_ofReal_mul_I, le_refl])
    (hψ_ae.mono fun ω' hω' ↦ (hu_cont.tendsto _).comp hω')
  have heq : ∀ m, ∫ ω, u ((f (φ (ψ m)) : Ω → ℝ) ω) ∂μ =
      ∫ ω', u ((g (φ (ψ m)) : Ω' → ℝ) ω') ∂μ' :=
    fun m ↦ ((hfg (φ (ψ m))).comp hu_cont.measurable).integral_eq
  simp_rw [heq] at htf; exact tendsto_nhds_unique htf htg

@[instance_reducible]
private def genSigma {α ι : Type*} (ξ : ι → α → ℝ) : MeasurableSpace α :=
  ⨆ i : ι, MeasurableSpace.comap (ξ i) inferInstance

private lemma comap_finTuple_mono {α ι : Type*} (ξ : ι → α → ℝ) {s₁ s₂ : Finset ι} (h : s₁ ⊆ s₂) :
    MeasurableSpace.comap (fun ω (i : s₁) ↦ ξ i.val ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (i : s₂) ↦ ξ i.val ω) inferInstance := by
  have hcomp : (fun ω (i : s₁) ↦ ξ i.val ω) =
      (fun (v : s₂ → ℝ) (i : s₁) ↦ v ⟨i.val, h i.property⟩) ∘ (fun ω (i : s₂) ↦ ξ i.val ω) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (by fun_prop : Measurable _).comap_le

private lemma comap_finTuple_le_genSigma {α ι : Type*} (ξ : ι → α → ℝ) (s : Finset ι) :
    MeasurableSpace.comap (fun ω (i : s) ↦ ξ i.val ω) inferInstance ≤ genSigma ξ := by
  have hmeas : @Measurable α (s → ℝ) (genSigma ξ) inferInstance (fun ω (i : s) ↦ ξ i.val ω) := by
    let _ : MeasurableSpace α := genSigma ξ
    exact Measurable.of_eval fun i : s ↦ (Measurable.of_comap_le le_rfl).mono
      (le_iSup (fun j ↦ MeasurableSpace.comap (ξ j) _) i.val) le_rfl
  exact hmeas.comap_le

private def finTupleSubspace {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (ξ : ι → α → ℝ) (r : ℝ≥0∞) : Submodule ℝ (lpMeas ℝ ℝ (genSigma ξ) r μ) where
  carrier := {f | ∃ s : Finset ι,
    AEStronglyMeasurable[MeasurableSpace.comap (fun ω (i : s) ↦ ξ i.val ω) inferInstance] f.val μ}
  zero_mem' := ⟨∅, ⟨0, @stronglyMeasurable_zero _ _ _ _ _, Lp.coeFn_zero ℝ r μ⟩⟩
  add_mem' := by
    rintro f g ⟨s₁, hf⟩ ⟨s₂, hg⟩; classical
    exact ⟨s₁ ∪ s₂, ((hf.mono (comap_finTuple_mono ξ Finset.subset_union_left)).add
      (hg.mono (comap_finTuple_mono ξ Finset.subset_union_right))).congr
        (Lp.coeFn_add f.val g.val).symm⟩
  smul_mem' := by
    rintro c f ⟨s, hf⟩; exact ⟨s, (hf.const_smul c).congr (Lp.coeFn_smul c f.val).symm⟩

private lemma eq_top_of_indicatorConstLp_mem {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (S : Submodule ℝ (Lp ℝ r ν)) (hS : IsClosed (S : Set (Lp ℝ r ν)))
    (hind : ∀ (c : ℝ) {A : Set α} (hA : MeasurableSet A) (hνA : ν A < ∞),
      indicatorConstLp r hA hνA.ne c ∈ S) : S = ⊤ := by
  have hsf : (Lp.simpleFunc ℝ r ν : Set (Lp ℝ r ν)) ⊆ (S : Set (Lp ℝ r ν)) := fun f hf ↦
    Lp.simpleFunc.induction hr (P := fun g ↦ (g : Lp ℝ r ν) ∈ S)
      (fun c _ hA hνA ↦ hind c hA hνA) (fun _ _ _ _ _ ih₁ ih₂ ↦ S.add_mem ih₁ ih₂) ⟨f, hf⟩
  exact eq_top_iff.mpr fun f _ ↦ hS.closure_subset_iff.mpr hsf (Lp.simpleFunc.dense hr f)

private lemma dense_finTupleSubspace {α ι : Type*} [mα : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {ξ : ι → α → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) :
    Dense (finTupleSubspace μ ξ r : Set (lpMeas ℝ ℝ (genSigma ξ) r μ)) := by
  have hB : genSigma ξ ≤ mα := iSup_le fun i ↦ (hξ i).comap_le
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let D := finTupleSubspace μ ξ r
  let ind (A : Set α) (hA : MeasurableSet[genSigma ξ] A) : lpMeas ℝ ℝ (genSigma ξ) r μ :=
    ⟨indicatorConstLp r (hB A hA) (measure_ne_top μ A) (1 : ℝ),
      mem_lpMeas_indicatorConstLp hB hA (measure_ne_top μ A)⟩
  suffices htop : D.topologicalClosure = ⊤ by
    rw [dense_iff_closure_eq]; exact congrArg SetLike.coe htop
  let Cset : Set (Set α) :=
    {A | ∃ s : Finset ι,
      MeasurableSet[MeasurableSpace.comap (fun ω (i : s) ↦ ξ i.val ω) inferInstance] A}
  have hC_pi : IsPiSystem Cset := by
    rintro A ⟨s₁, hA⟩ A' ⟨s₂, hA'⟩ _; classical
    exact ⟨s₁ ∪ s₂, (comap_finTuple_mono ξ Finset.subset_union_left A hA).inter
      (comap_finTuple_mono ξ Finset.subset_union_right A' hA')⟩
  have hB_eq : genSigma ξ = MeasurableSpace.generateFrom Cset := by
    refine le_antisymm (iSup_le fun i A hA ↦ MeasurableSpace.measurableSet_generateFrom ?_)
      (MeasurableSpace.generateFrom_le fun A ⟨s, hA⟩ ↦ comap_finTuple_le_genSigma ξ s A hA)
    rcases hA with ⟨S, hS, rfl⟩
    exact ⟨{i}, (fun v : ({i} : Finset ι) → ℝ ↦ v ⟨i, Finset.mem_singleton_self i⟩) ⁻¹' S,
      hS.preimage (by fun_prop), rfl⟩
  have hind : ∀ A (hA : MeasurableSet[genSigma ξ] A), ind A hA ∈ D.topologicalClosure := by
    refine MeasurableSpace.induction_on_inter (m := genSigma ξ) hB_eq hC_pi ?_ ?_ ?_ ?_
    · have h0 : ind ∅ (@MeasurableSet.empty _ (genSigma ξ)) = 0 :=
        Subtype.ext indicatorConstLp_empty
      rw [h0]; exact D.topologicalClosure.zero_mem
    · rintro A ⟨s, hAs⟩
      have hAB : MeasurableSet[genSigma ξ] A := comap_finTuple_le_genSigma ξ s A hAs
      exact D.le_topologicalClosure ⟨s, A.indicator (fun _ ↦ (1 : ℝ)),
        (@stronglyMeasurable_const _ _ (MeasurableSpace.comap _ _) _ _).indicator hAs,
        indicatorConstLp_coeFn (hs := hB A hAB) (hμs := measure_ne_top μ A)⟩
    · intro A hA hA_mem
      have hunivM : MeasurableSet[genSigma ξ] (univ : Set α) := @MeasurableSet.univ _ (genSigma ξ)
      have huniv : ind univ hunivM ∈ D.topologicalClosure :=
        D.le_topologicalClosure ⟨∅, univ.indicator (fun _ ↦ (1 : ℝ)),
          (@stronglyMeasurable_const _ _ (MeasurableSpace.comap _ _) _ _).indicator
            (@MeasurableSet.univ _ _),
          indicatorConstLp_coeFn (hs := hB univ hunivM) (hμs := measure_ne_top μ univ)⟩
      have hsub : ind Aᶜ hA.compl = ind univ hunivM - ind A hA := by
        ext1; apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (hs := hB Aᶜ hA.compl) (hμs := measure_ne_top μ Aᶜ)
            (c := (1 : ℝ)),
          indicatorConstLp_coeFn (hs := hB univ hunivM) (hμs := measure_ne_top μ univ)
            (c := (1 : ℝ)),
          indicatorConstLp_coeFn (hs := hB A hA) (hμs := measure_ne_top μ A) (c := (1 : ℝ)),
          Lp.coeFn_sub (ind univ hunivM).val (ind A hA).val] with ω h1 h2 h3 h4
        change (indicatorConstLp r (hB Aᶜ hA.compl) (measure_ne_top μ Aᶜ) (1 : ℝ) : α → ℝ) ω =
          (((ind univ hunivM).val - (ind A hA).val : Lp ℝ r μ) : α → ℝ) ω
        rw [h1, h4, Pi.sub_apply, h2, h3]; by_cases hω : ω ∈ A <;> simp [hω]
      rw [hsub]; exact D.topologicalClosure.sub_mem huniv hA_mem
    · intro f hf_disj hfm hmem
      let F : Set α := ⋃ n, f n
      have hF : MeasurableSet[genSigma ξ] F := @MeasurableSet.iUnion _ _ (genSigma ξ) _ _ hfm
      let u : ℕ → lpMeas ℝ ℝ (genSigma ξ) r μ := fun N ↦ ∑ n ∈ Finset.range N, ind (f n) (hfm n)
      suffices hlim : Tendsto u atTop (𝓝 (ind F hF)) from
        D.isClosed_topologicalClosure.mem_of_tendsto hlim
          (Eventually.of_forall fun N ↦ D.topologicalClosure.sum_mem fun n _ ↦ hmem n)
      rw [Metric.tendsto_atTop]; intro ε hε
      let tail : ℕ → Set α := fun N ↦ F \ ⋃ n ∈ Finset.range N, f n
      have htail_meas : ∀ N, MeasurableSet (tail N) := fun N ↦
        (hB F hF).diff (Finset.measurableSet_biUnion _ fun n _ ↦ hB (f n) (hfm n))
      have htail_anti : Antitone tail := fun M N hMN ω ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 <| by
        simp only [mem_iUnion, Finset.mem_range] at h ⊢
        rcases h with ⟨n, hn, hfn⟩; exact ⟨n, lt_of_lt_of_le hn hMN, hfn⟩⟩
      have htail_inter : ⋂ N, tail N = ∅ := by
        ext ω
        simp only [mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range, mem_empty_iff_false,
          iff_false, not_forall, not_and, not_not, tail, F]
        by_cases hω : ∃ i, ω ∈ f i
        · rcases hω with ⟨k, hk⟩; exact ⟨k + 1, fun _ ↦ ⟨k, Nat.lt_succ_self k, hk⟩⟩
        · exact ⟨0, fun h ↦ absurd h hω⟩
      have hreal_zero : Tendsto (fun N ↦ (μ (tail N)).toReal ^ (1 / r.toReal)) atTop (𝓝 0) := by
        have hmeas : Tendsto (fun N ↦ μ (tail N)) atTop (𝓝 0) := by
          simpa [Function.comp_def, htail_inter] using
            tendsto_measure_iInter_atTop (fun N ↦ (htail_meas N).nullMeasurableSet)
              htail_anti ⟨0, measure_ne_top μ (tail 0)⟩
        have h1 : Tendsto (fun N ↦ (μ (tail N)).toReal) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas
        have hr_pos : 0 < 1 / r.toReal := by positivity [ENNReal.toReal_pos hr0 hr]
        have h2 := (Real.continuousAt_rpow_const (0 : ℝ) (1 / r.toReal) (Or.inr hr_pos.le)).tendsto
        rw [Real.zero_rpow hr_pos.ne'] at h2; exact h2.comp h1
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hreal_zero) ε hε
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hdiff : (ind F hF - u N).val =
          indicatorConstLp r (htail_meas N) (measure_ne_top μ (tail N)) (1 : ℝ) := by
        apply Lp.ext
        have hsum_ae := Lp.coeFn_finsetSum (Finset.range N) (fun n ↦ (ind (f n) (hfm n)).val)
        have hind_all : ∀ᵐ ω ∂μ, ∀ n : ℕ, ((ind (f n) (hfm n)).val : α → ℝ) ω =
            (f n).indicator (fun _ ↦ (1 : ℝ)) ω := ae_all_iff.mpr fun n ↦
          indicatorConstLp_coeFn (hs := hB (f n) (hfm n)) (hμs := measure_ne_top μ (f n))
        filter_upwards [Lp.coeFn_sub (ind F hF).val (u N).val,
          indicatorConstLp_coeFn (hs := hB F hF) (hμs := measure_ne_top μ F) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (hs := htail_meas N) (hμs := measure_ne_top μ (tail N))
            (c := (1 : ℝ)), hsum_ae, hind_all] with ω hsub ht htail hsum hfa
        have huN : ((u N).val : Lp ℝ r μ) = ∑ n ∈ Finset.range N, (ind (f n) (hfm n)).val := by
          simp [u]
        change (((ind F hF).val - (u N).val : Lp ℝ r μ) : α → ℝ) ω = _
        rw [hsub, Pi.sub_apply, ht, htail, huN, hsum, Finset.sum_apply]
        let U : Set α := ⋃ n ∈ Finset.range N, f n
        have hsum_eq : ∑ n ∈ Finset.range N, ((ind (f n) (hfm n)).val : α → ℝ) ω =
            U.indicator (fun _ ↦ (1 : ℝ)) ω := by
          rw [Finset.sum_congr rfl fun n _ ↦ hfa n]
          by_cases hmemU : ω ∈ U
          · rw [Set.indicator_of_mem hmemU]
            simp only [U, mem_iUnion, Finset.mem_range] at hmemU
            rcases hmemU with ⟨k, hk, hfk⟩
            rw [Finset.sum_eq_single k]
            · simp [hfk]
            · intro j _ hjk; simp [show ω ∉ f j from fun hfj ↦ (hf_disj hjk).le_bot ⟨hfj, hfk⟩]
            · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
          · rw [Set.indicator_of_notMem hmemU]
            exact Finset.sum_eq_zero fun n hn ↦ by
              simp [show ω ∉ f n from fun hfn ↦ hmemU (mem_biUnion hn hfn)]
        rw [hsum_eq]
        change F.indicator (fun _ ↦ (1 : ℝ)) ω - U.indicator (fun _ ↦ (1 : ℝ)) ω =
          (F \ U).indicator (fun _ ↦ (1 : ℝ)) ω
        by_cases hFω : ω ∈ F <;> by_cases hUω : ω ∈ U
        · simp [Set.mem_sdiff, hFω, hUω]
        · simp [Set.mem_sdiff, hFω, hUω]
        · exfalso; simp only [U, mem_iUnion, Finset.mem_range] at hUω
          rcases hUω with ⟨n, _, hfn⟩; exact hFω (mem_iUnion.mpr ⟨n, hfn⟩)
        · simp [Set.mem_sdiff, hFω, hUω]
      rw [dist_eq_norm, norm_sub_rev]; change ‖(ind F hF - u N).val‖ < ε
      rw [hdiff, norm_indicatorConstLp hr0 hr, norm_one, one_mul]
      simpa [Measure.real, Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
        using hN₀ N hN
  let eTrim : lpMeas ℝ ℝ (genSigma ξ) r μ ≃ₗᵢ[ℝ] Lp ℝ r (μ.trim hB) :=
    lpMeasToLpTrimLie ℝ ℝ r μ hB
  let S : Submodule ℝ (Lp ℝ r (μ.trim hB)) := D.topologicalClosure.map eTrim.toLinearMap
  have hS_closed : IsClosed (S : Set (Lp ℝ r (μ.trim hB))) := by
    have hpre : (S : Set (Lp ℝ r (μ.trim hB))) =
        eTrim.symm ⁻¹' (D.topologicalClosure : Set (lpMeas ℝ ℝ (genSigma ξ) r μ)) := by
      ext y; simp only [SetLike.mem_coe, Submodule.mem_map, mem_preimage, S]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx, fun hy ↦ ⟨eTrim.symm y, hy, by simp⟩⟩
    rw [hpre]; exact D.isClosed_topologicalClosure.preimage eTrim.symm.continuous
  have hS_top : S = ⊤ := by
    refine @eq_top_of_indicatorConstLp_mem α (genSigma ξ) (μ.trim hB) r _ hr S hS_closed ?_
    intro c A hA hμA
    refine ⟨c • ind A hA, D.topologicalClosure.smul_mem c (hind A hA), ?_⟩
    apply eTrim.symm.injective; change eTrim.symm (eTrim _) = _
    rw [LinearIsometryEquiv.symm_apply_apply]; ext1; apply Lp.ext
    have h1 := lpTrimToLpMeas_ae_eq (F := ℝ) (𝕜 := ℝ) (p := r) (μ := μ) hB
      (indicatorConstLp (m := genSigma ξ) r hA hμA.ne c)
    have h2 : (indicatorConstLp (m := genSigma ξ) r hA hμA.ne c : α → ℝ) =ᵐ[μ]
        A.indicator (fun _ ↦ c) := ae_eq_of_ae_eq_trim
      (indicatorConstLp_coeFn (m := genSigma ξ) (μ := μ.trim hB)
        (hs := hA) (hμs := hμA.ne) (c := c))
    filter_upwards [h1, h2, Lp.coeFn_smul c (ind A hA).val,
      indicatorConstLp_coeFn (μ := μ) (hs := hB A hA) (hμs := measure_ne_top μ A) (c := (1 : ℝ))]
      with ω hω1 hω2 hω3 hω4
    change ((c • (ind A hA).val : Lp ℝ r μ) : α → ℝ) ω =
      (lpTrimToLpMeas ℝ ℝ r μ hB (indicatorConstLp (m := genSigma ξ) r hA hμA.ne c) : α → ℝ) ω
    rw [hω1, hω2, hω3, Pi.smul_apply, hω4]; by_cases hω : ω ∈ A <;> simp [hω]
  exact eq_top_iff.mpr fun f _ ↦ by
    rcases (hS_top ▸ trivial : eTrim f ∈ S) with ⟨g, hg, hgf⟩; exact eTrim.injective hgf ▸ hg

private lemma buildDistributionalSigmaMap {Ω₁ Ω₂ ι : Type*}
    [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (α₁ : ι → Ω₁ → ℝ) (α₂ : ι → Ω₂ → ℝ) (hα₁ : ∀ i, Measurable (α₁ i))
    (hα₂ : ∀ i, Measurable (α₂ i))
    (hJ : ∀ s : Finset ι, ProbabilityTheory.IdentDistrib
      (fun ω (i : s) ↦ α₁ i.val ω) (fun ω' (i : s) ↦ α₂ i.val ω') μ₁ μ₂)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) :
    ∃ T : lpMeas ℝ ℝ (genSigma α₁) r μ₁ →L[ℝ] lpMeas ℝ ℝ (genSigma α₂) r μ₂,
      (∀ f, ‖T f‖ = ‖f‖) ∧
      (∀ f, ProbabilityTheory.IdentDistrib (f.val : Ω₁ → ℝ) ((T f).val : Ω₂ → ℝ) μ₁ μ₂) ∧
      (∀ (s : Finset ι) (φ : (s → ℝ) → ℝ) (_ : StronglyMeasurable φ)
        (f : lpMeas ℝ ℝ (genSigma α₁) r μ₁),
        (f.val : Ω₁ → ℝ) =ᵐ[μ₁] (fun ω ↦ φ (fun i ↦ α₁ i.val ω)) →
        ((T f).val : Ω₂ → ℝ) =ᵐ[μ₂] (fun ω' ↦ φ (fun i ↦ α₂ i.val ω'))) := by
  have : Fact (genSigma α₁ ≤ m₁) := ⟨iSup_le fun i ↦ (hα₁ i).comap_le⟩
  have : Fact (genSigma α₂ ≤ m₂) := ⟨iSup_le fun i ↦ (hα₂ i).comap_le⟩
  let D₁ := finTupleSubspace μ₁ α₁ r
  have hD₁_dense : Dense (D₁ : Set (lpMeas ℝ ℝ (genSigma α₁) r μ₁)) :=
    dense_finTupleSubspace hα₁ hr
  have hfac : ∀ f : D₁, ∃ (s : Finset ι) (φ : (s → ℝ) → ℝ),
      StronglyMeasurable φ ∧ (f.val.val : Ω₁ → ℝ) =ᵐ[μ₁] fun ω ↦ φ (fun i ↦ α₁ i.val ω) := by
    rintro ⟨f, s, hfs⟩
    obtain ⟨φ, hφ, hφeq⟩ := hfs.stronglyMeasurable_mk.exists_eq_measurable_comp
    exact ⟨s, φ, hφ, hfs.ae_eq_mk.trans (ae_of_all _ fun ω ↦ congrFun hφeq ω)⟩
  have hwd : ∀ {s₁ s₂ : Finset ι} {φ₁ : (s₁ → ℝ) → ℝ} {φ₂ : (s₂ → ℝ) → ℝ},
      StronglyMeasurable φ₁ → StronglyMeasurable φ₂ →
      ((fun ω ↦ φ₁ (fun i ↦ α₁ i.val ω)) =ᵐ[μ₁] fun ω ↦ φ₂ (fun i ↦ α₁ i.val ω)) →
      ((fun ω' ↦ φ₁ (fun i ↦ α₂ i.val ω')) =ᵐ[μ₂] fun ω' ↦ φ₂ (fun i ↦ α₂ i.val ω')) := by
    intro s₁ s₂ φ₁ φ₂ hφ₁ hφ₂ heq; classical
    let s := s₁ ∪ s₂
    let ψ : (s → ℝ) → ℝ := fun v ↦
      φ₁ (fun i ↦ v ⟨i.val, Finset.mem_union_left s₂ i.property⟩) -
      φ₂ (fun i ↦ v ⟨i.val, Finset.mem_union_right s₁ i.property⟩)
    have hψ : Measurable ψ :=
      (hφ₁.measurable.comp (by fun_prop)).sub (hφ₂.measurable.comp (by fun_prop))
    exact (((hJ s).comp hψ).ae_snd (measurableSet_singleton 0)
      (heq.mono fun _ hω ↦ sub_eq_zero.mpr hω)).mono fun _ hω' ↦ sub_eq_zero.mp hω'
  have hmem_img : ∀ (f : D₁) (s : Finset ι) (φ : (s → ℝ) → ℝ), StronglyMeasurable φ →
      ((f.val.val : Ω₁ → ℝ) =ᵐ[μ₁] fun ω ↦ φ (fun i ↦ α₁ i.val ω)) →
      MemLp (fun ω' ↦ φ (fun i ↦ α₂ i.val ω')) r μ₂ := fun f s φ hφ heq ↦
    ((hJ s).comp hφ.measurable).memLp_snd ((Lp.memLp f.val.val).ae_eq heq)
  let rawFun : D₁ → lpMeas ℝ ℝ (genSigma α₂) r μ₂ := fun f ↦
    let s := (hfac f).choose; let φ := (hfac f).choose_spec.choose
    let hφ := (hfac f).choose_spec.choose_spec.1; let heq := (hfac f).choose_spec.choose_spec.2
    let hmem := hmem_img f s φ hφ heq
    ⟨hmem.toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr (by
      have hsm : StronglyMeasurable[genSigma α₂] (fun ω' ↦ φ (fun i ↦ α₂ i.val ω')) :=
        (hφ.comp_measurable (Measurable.of_comap_le le_rfl)).mono (comap_finTuple_le_genSigma α₂ s)
      exact ⟨_, hsm, hmem.coeFn_toLp⟩)⟩
  have hraw_spec : ∀ (f : D₁) (s : Finset ι) (φ : (s → ℝ) → ℝ) (hφ : StronglyMeasurable φ),
      ((f.val.val : Ω₁ → ℝ) =ᵐ[μ₁] fun ω ↦ φ (fun i ↦ α₁ i.val ω)) →
      ((rawFun f).val : Ω₂ → ℝ) =ᵐ[μ₂] fun ω' ↦ φ (fun i ↦ α₂ i.val ω') := fun f s φ hφ heq ↦
    (hmem_img f _ _ (hfac f).choose_spec.choose_spec.1
      (hfac f).choose_spec.choose_spec.2).coeFn_toLp.trans
      (hwd (hfac f).choose_spec.choose_spec.1 hφ
        ((hfac f).choose_spec.choose_spec.2.symm.trans heq))
  let rawLin : D₁ →ₗ[ℝ] lpMeas ℝ ℝ (genSigma α₂) r μ₂ :=
    { toFun := rawFun
      map_add' := fun f g ↦ by
        obtain ⟨s₁, φ₁, hφ₁, heq₁⟩ := hfac f; obtain ⟨s₂, φ₂, hφ₂, heq₂⟩ := hfac g; classical
        let s := s₁ ∪ s₂
        let φ : (s → ℝ) → ℝ := fun v ↦
          φ₁ (fun i ↦ v ⟨i.val, Finset.mem_union_left s₂ i.property⟩) +
          φ₂ (fun i ↦ v ⟨i.val, Finset.mem_union_right s₁ i.property⟩)
        have hφ : StronglyMeasurable φ :=
          (hφ₁.comp_measurable (by fun_prop)).add (hφ₂.comp_measurable (by fun_prop))
        have heq_add : ((f + g).val.val : Ω₁ → ℝ) =ᵐ[μ₁] fun ω ↦ φ (fun i ↦ α₁ i.val ω) := by
          filter_upwards [Lp.coeFn_add f.val.val g.val.val, heq₁, heq₂] with ω h1 h2 h3
          change ((f.val.val + g.val.val : Lp ℝ r μ₁) : Ω₁ → ℝ) ω = _; rw [h1, Pi.add_apply, h2, h3]
        ext1; apply Lp.ext
        filter_upwards [hraw_spec (f + g) s φ hφ heq_add, hraw_spec f s₁ φ₁ hφ₁ heq₁,
          hraw_spec g s₂ φ₂ hφ₂ heq₂,
            Lp.coeFn_add (rawFun f).val (rawFun g).val] with ω' h1 h2 h3 h4
        change ((rawFun (f + g)).val : Ω₂ → ℝ) ω' =
          (((rawFun f).val + (rawFun g).val : Lp ℝ r μ₂) : Ω₂ → ℝ) ω'
        rw [h1, h4, Pi.add_apply, h2, h3]
      map_smul' := fun c f ↦ by
        obtain ⟨s, φ, hφ, heq⟩ := hfac f
        have heq_smul : ((c • f).val.val : Ω₁ → ℝ) =ᵐ[μ₁] fun ω ↦ c * φ (fun i ↦ α₁ i.val ω) := by
          filter_upwards [Lp.coeFn_smul c f.val.val, heq] with ω h1 h2
          change ((c • f.val.val : Lp ℝ r μ₁) : Ω₁ →
            ℝ) ω = _; rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        ext1; apply Lp.ext
        filter_upwards [hraw_spec (c • f) s (fun v ↦ c * φ v) (hφ.const_mul c) heq_smul,
          hraw_spec f s φ hφ heq, Lp.coeFn_smul c (rawFun f).val] with ω' h1 h2 h3
        change ((rawFun (c • f)).val : Ω₂ → ℝ) ω' = ((c • (rawFun f).val : Lp ℝ r μ₂) : Ω₂ → ℝ) ω'
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2] }
  have hraw_id : ∀ f : D₁,
      ProbabilityTheory.IdentDistrib (f.val.val : Ω₁ → ℝ) ((rawLin f).val : Ω₂ → ℝ) μ₁ μ₂ :=
        fun f ↦ by
    obtain ⟨s, φ, hφ, heq⟩ := hfac f
    exact ((ProbabilityTheory.IdentDistrib.of_ae_eq
        (Lp.aestronglyMeasurable f.val.val).aemeasurable heq).trans
          ((hJ s).comp hφ.measurable)).trans
      (ProbabilityTheory.IdentDistrib.of_ae_eq
        (hφ.measurable.comp (Measurable.of_eval fun i : s ↦ hα₂ i.val)).aemeasurable
        (hraw_spec f s φ hφ heq).symm)
  have hraw_norm : ∀ f : D₁, ‖rawLin f‖ = ‖f‖ := fun f ↦ by
    change ‖(rawLin f).val‖ =
      ‖f.val.val‖; rw [Lp.norm_def, Lp.norm_def, ((hraw_id f).eLpNorm_eq r).symm]
  let T : lpMeas ℝ ℝ (genSigma α₁) r μ₁ →L[ℝ] lpMeas ℝ ℝ (genSigma α₂) r μ₂ :=
    rawLin.extendOfNorm D₁.subtype
  have hT_eq : ∀ f : D₁, T f.val = rawLin f := fun f ↦
    LinearMap.extendOfNorm_eq ((denseRange_subtypeVal).2 hD₁_dense)
      ⟨1, fun x ↦ by simp [hraw_norm x]⟩ f
  have hT_norm : ∀ f, ‖T f‖ = ‖f‖ := fun f ↦ by
    have hcl : IsClosed {g : lpMeas ℝ ℝ (genSigma α₁) r μ₁ | ‖T g‖ = ‖g‖} :=
      isClosed_eq (continuous_norm.comp T.continuous) continuous_norm
    have hsub : (D₁ : Set (lpMeas ℝ ℝ (genSigma α₁) r μ₁)) ⊆ {g | ‖T g‖ = ‖g‖} := fun g hg ↦ by
      change ‖T (⟨g, hg⟩ : D₁).val‖ = ‖g‖; rw [hT_eq ⟨g, hg⟩, hraw_norm ⟨g, hg⟩]; rfl
    exact hD₁_dense.closure_eq ▸ hcl.closure_subset_iff.mpr hsub <| Set.mem_univ f
  have hT_id : ∀ f, ProbabilityTheory.IdentDistrib (f.val : Ω₁ → ℝ) ((T f).val : Ω₂ → ℝ) μ₁ μ₂ :=
    fun f ↦ by
      obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
        (show f ∈ closure (D₁ : Set _) by rw [hD₁_dense.closure_eq]; trivial)
      refine identDistrib_of_tendsto_Lp ((continuous_subtypeVal.tendsto f).comp hu_lim)
        ((continuous_subtypeVal.tendsto (T f)).comp ((T.continuous.tendsto f).comp hu_lim))
        fun n ↦ ?_
      change ProbabilityTheory.IdentDistrib ((u n).val : Ω₁ → ℝ) ((T (u n)).val : Ω₂ → ℝ) μ₁ μ₂
      rw [hT_eq ⟨u n, hu_mem n⟩]; exact hraw_id ⟨u n, hu_mem n⟩
  have hT_spec : ∀ (s : Finset ι) (φ : (s → ℝ) → ℝ) (hφ : StronglyMeasurable φ)
      (f : lpMeas ℝ ℝ (genSigma α₁) r μ₁),
      (f.val : Ω₁ → ℝ) =ᵐ[μ₁] (fun ω ↦ φ (fun i ↦ α₁ i.val ω)) →
      ((T f).val : Ω₂ → ℝ) =ᵐ[μ₂] (fun ω' ↦ φ (fun i ↦ α₂ i.val ω')) := fun s φ hφ f hf_ae ↦ by
    have hfD : f ∈ D₁ := ⟨s, ⟨_, hφ.comp_measurable (Measurable.of_comap_le le_rfl), hf_ae⟩⟩
    rw [hT_eq ⟨f, hfD⟩]; exact hraw_spec ⟨f, hfD⟩ s φ hφ hf_ae
  exact ⟨T, hT_norm, hT_id, hT_spec⟩

private lemma sigmaMap_comp_eq_id {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν' : Measure β} [IsFiniteMeasure ν] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (a : ι → α → ℝ) (b : ι → β → ℝ) (ha : ∀ i, Measurable (a i))
    (F : lpMeas ℝ ℝ (genSigma a) r ν →L[ℝ] lpMeas ℝ ℝ (genSigma b) r ν')
    (G : lpMeas ℝ ℝ (genSigma b) r ν' →L[ℝ] lpMeas ℝ ℝ (genSigma a) r ν)
    (hF : ∀ (s : Finset ι) (φ : (s → ℝ) → ℝ) (_ : StronglyMeasurable φ) f,
      (f.val : α → ℝ) =ᵐ[ν] (fun ω ↦ φ (fun i ↦ a i.val ω)) →
      ((F f).val : β → ℝ) =ᵐ[ν'] (fun ω' ↦ φ (fun i ↦ b i.val ω')))
    (hG : ∀ (s : Finset ι) (φ : (s → ℝ) → ℝ) (_ : StronglyMeasurable φ) g,
      (g.val : β → ℝ) =ᵐ[ν'] (fun ω' ↦ φ (fun i ↦ b i.val ω')) →
      ((G g).val : α → ℝ) =ᵐ[ν] (fun ω ↦ φ (fun i ↦ a i.val ω))) :
    G.comp F = ContinuousLinearMap.id ℝ _ := by
  have hcl : IsClosed {f : lpMeas ℝ ℝ (genSigma a) r ν | G (F f) = f} :=
    isClosed_eq (G.continuous.comp F.continuous) continuous_id
  have hsub : (finTupleSubspace ν a r : Set (lpMeas ℝ ℝ (genSigma a) r ν)) ⊆
      {f | G (F f) = f} := by
    rintro x ⟨s, hxs⟩
    obtain ⟨φ, hφ, hφeq⟩ := hxs.stronglyMeasurable_mk.exists_eq_measurable_comp
    have hx : (x.val : α → ℝ) =ᵐ[ν] fun ω ↦ φ (fun i ↦ a i.val ω) :=
      hxs.ae_eq_mk.trans (ae_of_all _ fun ω ↦ congrFun hφeq ω)
    exact Subtype.ext (Lp.ext ((hG s φ hφ (F x) (hF s φ hφ x hx)).trans hx.symm))
  exact ContinuousLinearMap.ext fun f ↦ (dense_finTupleSubspace (μ := ν) ha hr).closure_eq ▸
    hcl.closure_subset_iff.mpr hsub <| Set.mem_univ f

private lemma exists_distributional_extension_sigma_aux {ι : Type*}
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (ξ : ι → Ω → ℝ) (η : ι → Ω' → ℝ)
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hjoint : ∀ s : Finset ι, ProbabilityTheory.IdentDistrib
      (fun ω (i : s) ↦ ξ i.val ω) (fun ω' (i : s) ↦ η i.val ω') μ μ')
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) :
    ∃ (j : lpMeas ℝ ℝ (genSigma ξ) r μ ≃ₗᵢ[ℝ] lpMeas ℝ ℝ (genSigma η) r μ'),
      (∀ f : lpMeas ℝ ℝ (genSigma ξ) r μ,
        ProbabilityTheory.IdentDistrib (f.val : Ω → ℝ) ((j f).val : Ω' → ℝ) μ μ') ∧
      (∀ (s : Finset ι) (φ : (s → ℝ) → ℝ) (_ : StronglyMeasurable φ)
        (f : lpMeas ℝ ℝ (genSigma ξ) r μ),
        (f.val : Ω → ℝ) =ᵐ[μ] (fun ω ↦ φ (fun i ↦ ξ i.val ω)) →
        ((j f).val : Ω' → ℝ) =ᵐ[μ'] (fun ω' ↦ φ (fun i ↦ η i.val ω'))) := by
  obtain ⟨T, hT_norm, hT_id, hT_spec⟩ := buildDistributionalSigmaMap ξ η hξ hη hjoint hr
  obtain ⟨S, _, _, hS_spec⟩ := buildDistributionalSigmaMap η ξ hη hξ (fun s ↦ (hjoint s).symm) hr
  have hST := sigmaMap_comp_eq_id hr ξ η hξ T S hT_spec hS_spec
  have hTS := sigmaMap_comp_eq_id hr η ξ hη S T hS_spec hT_spec
  let j : lpMeas ℝ ℝ (genSigma ξ) r μ ≃ₗᵢ[ℝ] lpMeas ℝ ℝ (genSigma η) r μ' :=
    { toLinearMap := T.toLinearMap, invFun := S,
      left_inv := fun f ↦ DFunLike.congr_fun hST f,
      right_inv := fun g ↦ DFunLike.congr_fun hTS g, norm_map' := hT_norm }
  exact ⟨j, hT_id, hT_spec⟩

private lemma sigma_maps_ae_eq_of_le {ι : Type*} [IsFiniteMeasure μ]
    (ξ : ι → Ω → ℝ) (η : ι → Ω' → ℝ) (hξ : ∀ i, Measurable (ξ i))
    {r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hr₁ : r₁ ≠ ∞) (hr₂ : r₂ ≠ ∞) (hle : r₁ ≤ r₂)
    (j₁ : lpMeas ℝ ℝ (genSigma ξ) r₁ μ ≃ₗᵢ[ℝ] lpMeas ℝ ℝ (genSigma η) r₁ μ')
    (j₂ : lpMeas ℝ ℝ (genSigma ξ) r₂ μ ≃ₗᵢ[ℝ] lpMeas ℝ ℝ (genSigma η) r₂ μ')
    (hj₁ : ∀ (s : Finset ι) (φ : (s → ℝ) → ℝ) (_ : StronglyMeasurable φ) f,
      (f.val : Ω → ℝ) =ᵐ[μ] (fun ω ↦ φ (fun i ↦ ξ i.val ω)) →
      ((j₁ f).val : Ω' → ℝ) =ᵐ[μ'] (fun ω' ↦ φ (fun i ↦ η i.val ω')))
    (hj₂ : ∀ (s : Finset ι) (φ : (s → ℝ) → ℝ) (_ : StronglyMeasurable φ) g,
      (g.val : Ω → ℝ) =ᵐ[μ] (fun ω ↦ φ (fun i ↦ ξ i.val ω)) →
      ((j₂ g).val : Ω' → ℝ) =ᵐ[μ'] (fun ω' ↦ φ (fun i ↦ η i.val ω')))
    (f : lpMeas ℝ ℝ (genSigma ξ) r₁ μ) (g : lpMeas ℝ ℝ (genSigma ξ) r₂ μ)
    (hfg : (f.val : Ω → ℝ) =ᵐ[μ] (g.val : Ω → ℝ)) :
    ((j₁ f).val : Ω' → ℝ) =ᵐ[μ'] ((j₂ g).val : Ω' → ℝ) := by
  have hr₁0 : r₁ ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp
    (show g ∈ closure (finTupleSubspace μ ξ r₂ : Set _) by
      rw [(dense_finTupleSubspace hξ hr₂).closure_eq]; trivial)
  let u : ℕ → lpMeas ℝ ℝ (genSigma ξ) r₁ μ := fun n ↦
    ⟨((Lp.memLp (v n).val).mono_exponent hle).toLp (v n).val,
      mem_lpMeas_iff_aestronglyMeasurable.mpr ((lpMeas.aestronglyMeasurable (v n)).congr
        ((Lp.memLp (v n).val).mono_exponent hle).coeFn_toLp.symm)⟩
  have hu_ae : ∀ n, ((u n).val : Ω → ℝ) =ᵐ[μ] ((v n).val : Ω → ℝ) :=
    fun n ↦ ((Lp.memLp (v n).val).mono_exponent hle).coeFn_toLp
  have hu_lim : Tendsto u atTop (𝓝 f) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]; intro ε hε
    have hv' := Metric.tendsto_atTop.mp ((continuous_subtypeVal.tendsto g).comp hv_lim)
    let K : ℝ := (μ univ).toReal ^ (1 / r₁.toReal - 1 / r₂.toReal) + 1
    have hK : 0 < K := by positivity
    obtain ⟨N, hN⟩ := hv' (ε / K) (div_pos hε hK)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hdiff : ((u n).val - f.val : Lp ℝ r₁ μ) =ᵐ[μ] ((v n).val - g.val : Lp ℝ r₂ μ) := by
      filter_upwards [Lp.coeFn_sub (u n).val f.val, Lp.coeFn_sub (v n).val g.val, hu_ae n, hfg]
        with ω h1 h2 h3 h4; rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
    rw [eLpNorm_congr_ae hdiff]
    have hexp : 0 ≤ 1 / r₁.toReal - 1 / r₂.toReal :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (ENNReal.toReal_pos hr₁0 hr₁)
        (ENNReal.toReal_mono hr₂ hle))
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) (ENNReal.rpow_ne_top_of_nonneg hexp
        (measure_ne_top μ univ)))
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle (Lp.aestronglyMeasurable ((v n).val - g.val)))
    rw [ENNReal.toReal_mul, ← Lp.norm_def, ← dist_eq_norm, ← ENNReal.toReal_rpow] at htr
    calc (eLpNorm (((v n).val - g.val : Lp ℝ r₂ μ) : Ω → ℝ) r₁ μ).toReal
        ≤ dist (v n).val g.val * (μ univ).toReal ^ (1 / r₁.toReal - 1 / r₂.toReal) := htr
      _ ≤ dist (v n).val g.val * K := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ < (ε / K) * K := by gcongr; exact hN n hn
      _ = ε := div_mul_cancel₀ ε hK.ne'
  have huv : ∀ n, ((j₁ (u n)).val : Ω' → ℝ) =ᵐ[μ'] ((j₂ (v n)).val : Ω' → ℝ) := fun n ↦ by
    rcases hv_mem n with ⟨s, hvs⟩
    obtain ⟨φ, hφ, hφeq⟩ := hvs.stronglyMeasurable_mk.exists_eq_measurable_comp
    have hv_ae : ((v n).val : Ω → ℝ) =ᵐ[μ] fun ω ↦ φ (fun i ↦ ξ i.val ω) :=
      hvs.ae_eq_mk.trans (ae_of_all _ fun ω ↦ congrFun hφeq ω)
    exact (hj₁ s φ hφ (u n) ((hu_ae n).trans hv_ae)).trans (hj₂ s φ hφ (v n) hv_ae).symm
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_subtypeVal.tendsto (j₁ f)).comp
      ((j₁.continuous.tendsto f).comp hu_lim))).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((continuous_subtypeVal.tendsto (j₂ g)).comp
      ((j₂.continuous.tendsto g).comp hv_lim)).comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hφ_ae.mono fun ω' hω' ↦ hω'.comp hψ_mono.tendsto_atTop, hψ_ae,
    ae_all_iff.mpr fun m ↦ huv (φ (ψ m))] with ω' h1 h2 hEq
  exact tendsto_nhds_unique (h1.congr hEq) h2

/-- **Extension of distributional isomorphisms to generated `σ`-algebras**: any distributional
isomorphism `e : DistributionalIso p X Y` (`1 ≤ p < ∞`) between subspaces of finite measure spaces
extends simultaneously to distributional linear isometry equivalences on `Lᵖ` and `L²` over
generated sub-`σ`-algebras `B ≤ mΩ` and `B' ≤ mΩ'`, agreeing almost everywhere on `Lᵖ ∩ L²`. -/
theorem exists_distributional_extension_sigma [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')} (e : DistributionalIso p X Y) :
    ∃ (B : {m : MeasurableSpace Ω // m ≤ mΩ}) (B' : {m : MeasurableSpace Ω' // m ≤ mΩ'})
      (hX : X ≤ lpMeas ℝ ℝ B.val p μ) (_ : Y ≤ lpMeas ℝ ℝ B'.val p μ')
      (j : lpMeas ℝ ℝ B.val p μ ≃ₗᵢ[ℝ] lpMeas ℝ ℝ B'.val p μ')
      (j₂ : lpMeas ℝ ℝ B.val 2 μ ≃ₗᵢ[ℝ] lpMeas ℝ ℝ B'.val 2 μ'),
      (∀ f : lpMeas ℝ ℝ B.val p μ,
        ProbabilityTheory.IdentDistrib (f.val : Ω → ℝ) ((j f).val : Ω' → ℝ) μ μ') ∧
      (∀ f : lpMeas ℝ ℝ B.val 2 μ,
        ProbabilityTheory.IdentDistrib (f.val : Ω → ℝ) ((j₂ f).val : Ω' → ℝ) μ μ') ∧
      (∀ x : X, (j ⟨x.val, hX x.property⟩).val = (e x).val) ∧
      (∀ (f : lpMeas ℝ ℝ B.val p μ) (g : lpMeas ℝ ℝ B.val 2 μ),
        (f.val : Ω → ℝ) =ᵐ[μ] (g.val : Ω → ℝ) → ((j f).val : Ω' → ℝ) =ᵐ[μ'] ((j₂ g).val : Ω' →
          ℝ)) := by
  let ξ : X → Ω → ℝ := fun x ↦ (Lp.aestronglyMeasurable x.val).mk x.val
  let η : X → Ω' → ℝ := fun x ↦ (Lp.aestronglyMeasurable (e x).val).mk (e x).val
  have hξ : ∀ x : X, Measurable (ξ x) := fun x ↦
    (Lp.aestronglyMeasurable x.val).stronglyMeasurable_mk.measurable
  have hη : ∀ x : X, Measurable (η x) := fun x ↦
    (Lp.aestronglyMeasurable (e x).val).stronglyMeasurable_mk.measurable
  have hξ_ae : ∀ x : X, (x.val : Ω → ℝ) =ᵐ[μ] ξ x :=
    fun x ↦ (Lp.aestronglyMeasurable x.val).ae_eq_mk
  have hη_ae : ∀ x : X, ((e x).val : Ω' → ℝ) =ᵐ[μ'] η x := fun x ↦
    (Lp.aestronglyMeasurable (e x).val).ae_eq_mk
  have hjoint : ∀ s : Finset X, ProbabilityTheory.IdentDistrib
      (fun ω (i : s) ↦ ξ i.val ω) (fun ω' (i : s) ↦ η i.val ω') μ μ' := fun s ↦ by
    have hpi := identDistrib_pi_of_isDistributional (Y.subtype.comp e.toLinearEquiv.toLinearMap)
      e.isDistributionalMap (fun i : s ↦ i.val)
    have h1 : (fun ω (i : s) ↦ ((i.val).val : Ω → ℝ) ω) =ᵐ[μ] fun ω (i : s) ↦ ξ i.val ω :=
      (ae_all_iff.mpr fun i : s ↦ hξ_ae i.val).mono fun ω hω ↦ funext hω
    have h2 : (fun ω' (i : s) ↦ ((e i.val).val : Ω' → ℝ) ω') =ᵐ[μ'] fun ω' (i : s) ↦ η i.val ω' :=
      (ae_all_iff.mpr fun i : s ↦ hη_ae i.val).mono fun ω' hω' ↦ funext hω'
    exact ((ProbabilityTheory.IdentDistrib.of_ae_eq
        (Measurable.of_eval fun i : s ↦ hξ i.val).aemeasurable h1.symm).trans hpi).trans
      (ProbabilityTheory.IdentDistrib.of_ae_eq hpi.aemeasurable_snd h2)
  have hB : genSigma ξ ≤ mΩ := iSup_le fun x ↦ (hξ x).comap_le
  have hB' : genSigma η ≤ mΩ' := iSup_le fun x ↦ (hη x).comap_le
  have hX : X ≤ lpMeas ℝ ℝ (genSigma ξ) p μ := fun f hf ↦ mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨ξ ⟨f, hf⟩, ((Measurable.of_comap_le le_rfl).mono
      (le_iSup (fun y : X ↦ MeasurableSpace.comap (ξ y) _) ⟨f, hf⟩) le_rfl).stronglyMeasurable,
      hξ_ae ⟨f, hf⟩⟩
  have hY : Y ≤ lpMeas ℝ ℝ (genSigma η) p μ' := fun g hg ↦ mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨η (e.symm ⟨g, hg⟩), ((Measurable.of_comap_le le_rfl).mono
      (le_iSup (fun y : X ↦ MeasurableSpace.comap (η y) _) (e.symm ⟨g, hg⟩))
      le_rfl).stronglyMeasurable,
      by simpa [congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)] using hη_ae (e.symm ⟨g, hg⟩)⟩
  obtain ⟨j, hj_id, hj_spec⟩ :=
    exists_distributional_extension_sigma_aux (r := p) ξ η hξ hη hjoint hp
  obtain ⟨j₂, hj₂_id, hj₂_spec⟩ :=
    exists_distributional_extension_sigma_aux (r := 2) ξ η hξ hη hjoint ENNReal.ofNat_ne_top
  refine ⟨⟨genSigma ξ, hB⟩, ⟨genSigma η, hB'⟩, hX, hY, j, j₂, hj_id, hj₂_id, ?_, ?_⟩
  · intro x
    let s : Finset X := {x}
    have hφ : StronglyMeasurable (fun v : s → ℝ ↦ v ⟨x, Finset.mem_singleton_self x⟩) :=
      (by fun_prop : Continuous _).stronglyMeasurable
    exact Lp.ext ((hj_spec s _ hφ ⟨x.val, hX x.property⟩ (hξ_ae x)).trans (hη_ae x).symm)
  · intro f g hfg
    rcases le_total p 2 with hp2 | h2p
    · exact sigma_maps_ae_eq_of_le ξ η hξ hp ENNReal.ofNat_ne_top hp2 j j₂ hj_spec hj₂_spec f g hfg
    · exact (sigma_maps_ae_eq_of_le ξ η hξ ENNReal.ofNat_ne_top hp h2p j₂ j hj₂_spec hj_spec g f
        hfg.symm).symm

end JointDistributionAndExtension

end MeasureTheory
