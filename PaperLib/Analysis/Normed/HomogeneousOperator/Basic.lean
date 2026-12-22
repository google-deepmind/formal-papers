/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.HomogeneousMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bounded Degree-1 Homogeneous Operators Between Normed Spaces

For normed spaces `X` and `Y` over a normed field `𝕜`, a degree-`1` homogeneous operator
`f : X → Y` (`f (r • x) = r • f x`) is *bounded* if there exists `C : ℝ` such that
`‖f x‖ ≤ C * ‖x‖` for all `x : X`. Unlike bounded linear operators, bounded degree-`1` homogeneous
operators need not be additive when `dim X ≥ 2`, yet they form a normed vector space `H(X, Y)`
(`BoundedHomogeneousMap 𝕜 X Y`) under the operator norm
`‖f‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖}` that is a Banach space whenever `Y` is
complete, contains `X →L[𝕜] Y` isometrically, and satisfies a Jacobson-type invertibility
equivalence `I_Y + T ∘ S ↔ I_X + S ∘ T` under mutual range quasi-additivity.

## Main declarations

- `IsHomogeneousSet`: scalar-closed subsets `D : Set X` (`∀ r {x}, x ∈ D → r • x ∈ D`).
- `IsQuasiAdditiveOn`: directional additivity `∀ x, ∀ z ∈ M, f (x + z) = f x + f z` along a
  subset `M : Set X`, with sum-set propagation (`IsQuasiAdditiveOn.map_add_of_mem_add`,
  `IsQuasiAdditiveOn.of_subset_add`), subtraction on homogeneous sets
  (`IsQuasiAdditiveOn.map_sub`), and linear/range composition bridges.
- `BoundedHomogeneousMap`: bundled bounded degree-`1` homogeneous operators `H(X, Y)` with
  `FunLike`, module operations, composition, operator norm `BoundedHomogeneousMap.opNorm`,
  unit-sphere supremum formula `BoundedHomogeneousMap.opNorm_eq_sSup_sphere`, bounded-image
  characterization `BoundedHomogeneousMap.isBounded_image_iff`, `SeminormedAddCommGroup` /
  `NormedAddCommGroup` / `NormedSpace` instances, and Banach completeness
  `BoundedHomogeneousMap.instCompleteSpace`.
- `BoundedHomogeneousMap.ofContinuousLinearMap`, `BoundedHomogeneousMap.ofContinuousLinearMapₗᵢ`,
  `BoundedHomogeneousMap.toContinuousLinearMap`, and
  `BoundedHomogeneousMap.compContinuousLinearMap`: isometric embedding of `X →L[𝕜] Y` into
  `BoundedHomogeneousMap 𝕜 X Y` and upgrades back to `ContinuousLinearMap` under additivity or
  range quasi-additivity.
- `BoundedHomogeneousMap.nullSet` and `BoundedHomogeneousMap.IsInvertible`: homogeneous null sets,
  two-sided invertibility in `BoundedHomogeneousMap 𝕜 X X`, Banach openness upgrade
  `BoundedHomogeneousMap.isInvertible_ofContinuousLinearMap_iff_isUnit`, and the Jacobson-type
  invertibility equivalence `BoundedHomogeneousMap.isInvertible_id_add_comp_iff` with intertwining
  identity `BoundedHomogeneousMap.comp_inv_id_add_comp_eq_inv_id_add_comp_comp`.
- `BoundedHomogeneousMap.cubicRatioMap`: explicit nonlinear operator in
  `BoundedHomogeneousMap ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))` of norm `1`.

## References

* Jianbing Cao, Yifeng Xue, *Perturbation analysis of bounded homogeneous generalized inverses
  on Banach spaces*, arXiv:1302.3965 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Topology

/-! ### Homogeneous subsets -/

section HomogeneousSet

/-- A subset `D : Set X` of a type carrying a scalar action of `R` is *homogeneous* if it is
closed under scalar multiplication: `r • x ∈ D` whenever `x ∈ D` and `r : R`. -/
def IsHomogeneousSet (R : Type*) {X : Type*} [SMul R X] (D : Set X) : Prop :=
  ∀ (r : R) {x : X}, x ∈ D → r • x ∈ D

theorem isHomogeneousSet_def {R X : Type*} [SMul R X] {D : Set X} :
    IsHomogeneousSet R D ↔ ∀ (r : R) {x : X}, x ∈ D → r • x ∈ D := Iff.rfl

theorem isHomogeneousSet_iff {R X : Type*} [SMul R X] {D : Set X} :
    IsHomogeneousSet R D ↔ ∀ (r : R) {x : X}, x ∈ D → r • x ∈ D := Iff.rfl

/-- Every `R`-submodule of an `R`-module is an `R`-homogeneous subset. -/
theorem Submodule.isHomogeneousSet {R X : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
    (p : Submodule R X) : IsHomogeneousSet R (p : Set X) := fun r _ hx ↦ p.smul_mem r hx

namespace IsHomogeneousSet

/-- Scalar-multiplication closure of an `R`-homogeneous subset. -/
theorem smul_mem {R X : Type*} [SMul R X] {D : Set X} (hD : IsHomogeneousSet R D) (r : R)
    {x : X} (hx : x ∈ D) : r • x ∈ D := hD r hx

/-- An `R`-homogeneous subset of a module over a ring is closed under negation. -/
theorem neg_mem {R X : Type*} [Ring R] [AddCommGroup X] [Module R X] {D : Set X}
    (hD : IsHomogeneousSet R D) {x : X} (hx : x ∈ D) : -x ∈ D := by simpa using hD (-1 : R) hx

/-- Every nonempty `R`-homogeneous subset contains `0` when `0 • x = 0`. -/
theorem zero_mem {R X : Type*} [Zero R] [Zero X] [SMulWithZero R X] {D : Set X}
    (hD : IsHomogeneousSet R D) (hne : D.Nonempty) : (0 : X) ∈ D :=
  let ⟨_, hx⟩ := hne; by simpa using hD (0 : R) hx

end IsHomogeneousSet

end HomogeneousSet

/-! ### Quasi-additive maps along subsets -/

section QuasiAdditive

/-- A map `f : X → Y` between types with addition is *quasi-additive on* `M : Set X` if
`f (x + z) = f x + f z` for every `x : X` and every `z ∈ M`. -/
def IsQuasiAdditiveOn {X Y : Type*} [Add X] [Add Y] (M : Set X) (f : X → Y) : Prop :=
  ∀ x : X, ∀ z ∈ M, f (x + z) = f x + f z

theorem isQuasiAdditiveOn_def {X Y : Type*} [Add X] [Add Y] {M : Set X} {f : X → Y} :
    IsQuasiAdditiveOn M f ↔ ∀ x : X, ∀ z ∈ M, f (x + z) = f x + f z := Iff.rfl

theorem isQuasiAdditiveOn_iff {X Y : Type*} [Add X] [Add Y] {M : Set X} {f : X → Y} :
    IsQuasiAdditiveOn M f ↔ ∀ x : X, ∀ z ∈ M, f (x + z) = f x + f z := Iff.rfl

namespace IsQuasiAdditiveOn

/-- Quasi-additivity is antitonic in the subset `M`. -/
theorem mono {X Y : Type*} [Add X] [Add Y] {M₁ M₂ : Set X} {f : X → Y}
    (hf : IsQuasiAdditiveOn M₂ f) (hsub : M₁ ⊆ M₂) : IsQuasiAdditiveOn M₁ f :=
  fun x z hz ↦ hf x z (hsub hz)

/-- Quasi-additivity on `Set.univ` is equivalent to global additivity. -/
theorem univ_iff {X Y : Type*} [Add X] [Add Y] {f : X → Y} :
    IsQuasiAdditiveOn Set.univ f ↔ ∀ x z : X, f (x + z) = f x + f z :=
  ⟨fun h x z ↦ h x z (Set.mem_univ z), fun h x z _ ↦ h x z⟩

/-- If `f` is quasi-additive on both `M₁` and `M₂`, then `f` is additive with respect to any sum
`z₁ + z₂` with `z₁ ∈ M₁` and `z₂ ∈ M₂`. -/
theorem map_add_of_mem_add {X Y : Type*} [AddSemigroup X] [AddSemigroup Y] {M₁ M₂ : Set X}
    {f : X → Y} (hf₁ : IsQuasiAdditiveOn M₁ f) (hf₂ : IsQuasiAdditiveOn M₂ f) (x : X)
    {z₁ z₂ : X} (hz₁ : z₁ ∈ M₁) (hz₂ : z₂ ∈ M₂) :
    f (x + (z₁ + z₂)) = f x + f (z₁ + z₂) := by
  rw [← add_assoc, hf₂ (x + z₁) z₂ hz₂, hf₁ x z₁ hz₁, add_assoc, ← hf₂ z₁ z₂ hz₂]

/-- If `f` is quasi-additive on `M₁` and `M₂`, then `f` is quasi-additive on any subset `M` whose
elements decompose as `z₁ + z₂` with `z₁ ∈ M₁` and `z₂ ∈ M₂`. -/
theorem of_subset_add {X Y : Type*} [AddSemigroup X] [AddSemigroup Y] {M M₁ M₂ : Set X}
    {f : X → Y} (hf₁ : IsQuasiAdditiveOn M₁ f) (hf₂ : IsQuasiAdditiveOn M₂ f)
    (hsub : M ⊆ {w | ∃ z₁ ∈ M₁, ∃ z₂ ∈ M₂, w = z₁ + z₂}) : IsQuasiAdditiveOn M f := by
  intro x w hw
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hsub hw
  exact hf₁.map_add_of_mem_add hf₂ x hz₁ hz₂

/-- If `f` is quasi-additive on `M`, `-z ∈ M`, and `f (-z) = -f z`, then
`f (x - z) = f x - f z`. -/
theorem map_sub_of_neg_mem {X Y : Type*} [AddGroup X] [AddGroup Y] {M : Set X} {f : X → Y}
    (hf : IsQuasiAdditiveOn M f) (x : X) {z : X} (hz : -z ∈ M) (hfz : f (-z) = -f z) :
    f (x - z) = f x - f z := by
  rw [sub_eq_add_neg, hf x (-z) hz, hfz, ← sub_eq_add_neg]

/-- If `f` is quasi-additive on an `R`-homogeneous set `M` and degree-`1` homogeneous over a ring
`R`, then `f (x - z) = f x - f z` for every `x : X` and `z ∈ M`. -/
theorem map_sub {R X Y : Type*} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] {M : Set X} {f : X → Y}
    (hf : IsQuasiAdditiveOn M f) (hfh : IsHomogeneousMap R f) (hM : IsHomogeneousSet R M)
    (x : X) {z : X} (hz : z ∈ M) : f (x - z) = f x - f z :=
  hf.map_sub_of_neg_mem x (hM.neg_mem hz) (by simpa using hfh.map_smul (-1 : R) z)

/-- The zero map is quasi-additive on any subset. -/
theorem zero {X Y : Type*} [Add X] [AddZeroClass Y] (M : Set X) :
    IsQuasiAdditiveOn M (0 : X → Y) := fun _ _ _ ↦ (add_zero 0).symm

/-- Pointwise sum of maps quasi-additive on `M`. -/
theorem add {X Y : Type*} [Add X] [AddCommSemigroup Y] {M : Set X} {f g : X → Y}
    (hf : IsQuasiAdditiveOn M f) (hg : IsQuasiAdditiveOn M g) : IsQuasiAdditiveOn M (f + g) :=
  fun x z hz ↦ by simp only [Pi.add_apply, hf x z hz, hg x z hz, add_add_add_comm]

/-- Pointwise negation preserves quasi-additivity on `M`. -/
theorem neg {X Y : Type*} [Add X] [AddCommGroup Y] {M : Set X} {f : X → Y}
    (hf : IsQuasiAdditiveOn M f) : IsQuasiAdditiveOn M (-f) :=
  fun x z hz ↦ by simp only [Pi.neg_apply, hf x z hz, neg_add]

/-- Pointwise difference of maps quasi-additive on `M`. -/
theorem sub {X Y : Type*} [Add X] [AddCommGroup Y] {M : Set X} {f g : X → Y}
    (hf : IsQuasiAdditiveOn M f) (hg : IsQuasiAdditiveOn M g) : IsQuasiAdditiveOn M (f - g) :=
  fun x z hz ↦ by simp only [Pi.sub_apply, hf x z hz, hg x z hz, add_sub_add_comm]

/-- Pointwise scalar multiplication by a distributive scalar action preserves quasi-additivity. -/
theorem smul {S X Y : Type*} [Add X] [AddZeroClass Y] [DistribSMul S Y] {M : Set X}
    (c : S) {f : X → Y} (hf : IsQuasiAdditiveOn M f) : IsQuasiAdditiveOn M (c • f) :=
  fun x z hz ↦ by simp only [Pi.smul_apply, hf x z hz, smul_add]

/-- Every linear map (via `IsLinearMap`) is quasi-additive on any subset. -/
theorem of_isLinearMap {R X Y : Type*} [Semiring R] [AddCommMonoid X] [AddCommMonoid Y]
    [Module R X] [Module R Y] (M : Set X) {f : X → Y} (hf : IsLinearMap R f) :
    IsQuasiAdditiveOn M f := fun x z _ ↦ hf.map_add x z

/-- Postcomposition with a linear map preserves quasi-additivity on `M`. -/
theorem comp_linearMap_left {R X Y Z : Type*} [Semiring R] [Add X] [AddCommMonoid Y]
    [AddCommMonoid Z] [Module R Y] [Module R Z] {M : Set X} {f : X → Y}
    (hf : IsQuasiAdditiveOn M f) (L : Y →ₗ[R] Z) : IsQuasiAdditiveOn M (L ∘ f) :=
  fun x z hz ↦ by simp only [Function.comp_apply, hf x z hz, L.map_add]

/-- If `f` is quasi-additive on `Set.range L` and `L` is additive, then `f ∘ L` is additive. -/
theorem map_add_comp_of_range {U X Y : Type*} [Add U] [Add X] [Add Y] {L : U → X} {f : X → Y}
    (hf : IsQuasiAdditiveOn (Set.range L) f) (hL : ∀ u v : U, L (u + v) = L u + L v)
    (u v : U) : f (L (u + v)) = f (L u) + f (L v) := by
  rw [hL u v, hf (L u) (L v) (Set.mem_range_self v)]

end IsQuasiAdditiveOn

/-- Every bundled linear map is quasi-additive on any subset of its domain. -/
theorem LinearMap.isQuasiAdditiveOn {R X Y : Type*} [Semiring R] [AddCommMonoid X]
    [AddCommMonoid Y] [Module R X] [Module R Y] (L : X →ₗ[R] Y) (M : Set X) :
    IsQuasiAdditiveOn M L := fun x z _ ↦ L.map_add x z

/-- Every continuous semilinear map is quasi-additive on any subset of its domain. -/
theorem ContinuousLinearMap.isQuasiAdditiveOn {R₁ R₂ X Y : Type*} [Semiring R₁] [Semiring R₂]
    {σ : R₁ →+* R₂} [AddCommMonoid X] [TopologicalSpace X] [Module R₁ X]
    [AddCommMonoid Y] [TopologicalSpace Y] [Module R₂ Y] (L : X →SL[σ] Y) (M : Set X) :
    IsQuasiAdditiveOn M L := fun x z _ ↦ L.map_add x z

end QuasiAdditive

/-! ### Bundled bounded homogeneous operators `BoundedHomogeneousMap` -/

/-- A bundled bounded degree-`1` homogeneous operator `f : X → Y` between seminormed spaces over a
normed field `𝕜`, extending `HomogeneousMap 𝕜 X Y` with a linear-growth norm bound
`∃ C : ℝ, ∀ x : X, ‖toHomogeneousMap x‖ ≤ C * ‖x‖`. -/
structure BoundedHomogeneousMap (𝕜 X Y : Type*) [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    extends HomogeneousMap 𝕜 X Y where
  /-- Existence of a uniform norm bound `‖toHomogeneousMap x‖ ≤ C * ‖x‖` for all `x : X`. -/
  bound' : ∃ C : ℝ, ∀ x : X, ‖toHomogeneousMap x‖ ≤ C * ‖x‖

namespace BoundedHomogeneousMap

/-- The identity operator as a bounded degree-`1` homogeneous map. -/
def id (𝕜 X : Type*) [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    BoundedHomogeneousMap 𝕜 X X where
  toHomogeneousMap := HomogeneousMap.id 𝕜 X
  bound' := ⟨1, fun x ↦ by simp⟩

section Basic

variable {𝕜 X Y Z : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Forgetting the norm bound from `BoundedHomogeneousMap` to `HomogeneousMap` is injective. -/
theorem toHomogeneousMap_injective :
    Function.Injective (toHomogeneousMap (𝕜 := 𝕜) (X := X) (Y := Y)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

/-- Coercion of `BoundedHomogeneousMap 𝕜 X Y` to functions `X → Y`. -/
instance instFunLike : FunLike (BoundedHomogeneousMap 𝕜 X Y) X Y where
  coe f := f.toHomogeneousMap
  coe_injective _ _ h := toHomogeneousMap_injective (DFunLike.coe_injective h)

@[ext] theorem ext {f g : BoundedHomogeneousMap 𝕜 X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem coe_mk (H : HomogeneousMap 𝕜 X Y) (hb : ∃ C : ℝ, ∀ x : X, ‖H x‖ ≤ C * ‖x‖) :
    ((⟨H, hb⟩ : BoundedHomogeneousMap 𝕜 X Y) : X → Y) = H := rfl

@[simp, grind =] theorem coe_toHomogeneousMap (f : BoundedHomogeneousMap 𝕜 X Y) :
    (f.toHomogeneousMap : X → Y) = f := rfl

@[simp, grind =] theorem map_smul (f : BoundedHomogeneousMap 𝕜 X Y) (r : 𝕜) (x : X) :
    f (r • x) = r • f x := f.toHomogeneousMap.map_smul r x

@[simp, grind =] theorem map_zero (f : BoundedHomogeneousMap 𝕜 X Y) : f 0 = 0 :=
  f.toHomogeneousMap.map_zero

@[simp, grind =] theorem map_neg (f : BoundedHomogeneousMap 𝕜 X Y) (x : X) : f (-x) = -f x := by
  simpa using f.map_smul (-1 : 𝕜) x

/-- Every bounded homogeneous map admits a uniform bound `‖f x‖ ≤ C * ‖x‖`. -/
theorem bound (f : BoundedHomogeneousMap 𝕜 X Y) : ∃ C : ℝ, ∀ x : X, ‖f x‖ ≤ C * ‖x‖ := f.bound'

/-- Every bounded homogeneous map admits a nonnegative bound `0 ≤ C` with `‖f x‖ ≤ C * ‖x‖`. -/
theorem exists_nonneg_bound (f : BoundedHomogeneousMap 𝕜 X Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖f x‖ ≤ C * ‖x‖ :=
  let ⟨C, hC⟩ := f.bound
  ⟨max C 0, le_max_right C 0,
    fun x ↦ (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg x))⟩

/-- Every `BoundedHomogeneousMap` satisfies `IsHomogeneousMap`. -/
theorem isHomogeneousMap (f : BoundedHomogeneousMap 𝕜 X Y) : IsHomogeneousMap 𝕜 f :=
  f.toHomogeneousMap.isHomogeneousMap

@[simp, grind =] theorem id_apply (x : X) : id 𝕜 X x = x := rfl

/-- Composition of bounded degree-`1` homogeneous operators. -/
def comp (g : BoundedHomogeneousMap 𝕜 Y Z) (f : BoundedHomogeneousMap 𝕜 X Y) :
    BoundedHomogeneousMap 𝕜 X Z where
  toHomogeneousMap := g.toHomogeneousMap.comp f.toHomogeneousMap
  bound' := by
    obtain ⟨Cg, hCg₀, hCg⟩ := g.exists_nonneg_bound
    obtain ⟨Cf, _, hCf⟩ := f.exists_nonneg_bound
    exact ⟨Cg * Cf, fun x ↦ (hCg (f x)).trans <|
      (mul_le_mul_of_nonneg_left (hCf x) hCg₀).trans_eq (mul_assoc Cg Cf ‖x‖).symm⟩

@[simp, grind =]
theorem comp_apply (g : BoundedHomogeneousMap 𝕜 Y Z) (f : BoundedHomogeneousMap 𝕜 X Y) (x : X) :
    (g.comp f) x = g (f x) := rfl

@[simp] theorem comp_id (f : BoundedHomogeneousMap 𝕜 X Y) : f.comp (id 𝕜 X) = f := rfl

@[simp] theorem id_comp (f : BoundedHomogeneousMap 𝕜 X Y) : (id 𝕜 Y).comp f = f := rfl

/-- Composition of bounded homogeneous maps is associative. -/
theorem comp_assoc {W : Type*} [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
    (h : BoundedHomogeneousMap 𝕜 Z W) (g : BoundedHomogeneousMap 𝕜 Y Z)
    (f : BoundedHomogeneousMap 𝕜 X Y) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-! ### Algebraic structure -/

/-- The zero bounded homogeneous operator. -/
instance instZero : Zero (BoundedHomogeneousMap 𝕜 X Y) where
  zero := ⟨0, 0, fun x ↦ by simp⟩

@[simp, grind =] theorem zero_apply (x : X) : (0 : BoundedHomogeneousMap 𝕜 X Y) x = 0 := rfl

/-- Pointwise addition of bounded homogeneous operators. -/
instance instAdd : Add (BoundedHomogeneousMap 𝕜 X Y) where
  add f g := ⟨f.toHomogeneousMap + g.toHomogeneousMap,
    let ⟨Cf, hCf⟩ := f.bound; let ⟨Cg, hCg⟩ := g.bound
    ⟨Cf + Cg, fun x ↦ (norm_add_le (f x) (g x)).trans <|
      (add_le_add (hCf x) (hCg x)).trans_eq (add_mul Cf Cg ‖x‖).symm⟩⟩

@[simp, grind =] theorem add_apply (f g : BoundedHomogeneousMap 𝕜 X Y) (x : X) :
    (f + g) x = f x + g x := rfl

/-- Pointwise negation of a bounded homogeneous operator. -/
instance instNeg : Neg (BoundedHomogeneousMap 𝕜 X Y) where
  neg f := ⟨-f.toHomogeneousMap, let ⟨C, hC⟩ := f.bound; ⟨C, fun x ↦ by simpa using hC x⟩⟩

@[simp, grind =] theorem neg_apply (f : BoundedHomogeneousMap 𝕜 X Y) (x : X) : (-f) x = -f x := rfl

/-- Pointwise subtraction of bounded homogeneous operators. -/
instance instSub : Sub (BoundedHomogeneousMap 𝕜 X Y) where
  sub f g := ⟨f.toHomogeneousMap - g.toHomogeneousMap,
    let ⟨Cf, hCf⟩ := f.bound; let ⟨Cg, hCg⟩ := g.bound
    ⟨Cf + Cg, fun x ↦ (norm_sub_le (f x) (g x)).trans <|
      (add_le_add (hCf x) (hCg x)).trans_eq (add_mul Cf Cg ‖x‖).symm⟩⟩

@[simp, grind =] theorem sub_apply (f g : BoundedHomogeneousMap 𝕜 X Y) (x : X) :
    (f - g) x = f x - g x := rfl

/-- Pointwise `ℕ`-scalar multiplication on `BoundedHomogeneousMap 𝕜 X Y`. -/
instance instSMulNat : SMul ℕ (BoundedHomogeneousMap 𝕜 X Y) where
  smul n f := ⟨n • f.toHomogeneousMap, by
    obtain ⟨C, _, hC⟩ := f.exists_nonneg_bound
    refine ⟨n * C, fun x ↦ ?_⟩
    rw [HomogeneousMap.smul_apply, mul_assoc]
    exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left (hC x) (Nat.cast_nonneg n))⟩

/-- Pointwise `ℤ`-scalar multiplication on `BoundedHomogeneousMap 𝕜 X Y`. -/
instance instSMulInt : SMul ℤ (BoundedHomogeneousMap 𝕜 X Y) where
  smul z f := ⟨z • f.toHomogeneousMap, by
    obtain ⟨C, _, hC⟩ := f.exists_nonneg_bound
    refine ⟨‖z‖ * C, fun x ↦ ?_⟩
    rw [HomogeneousMap.smul_apply, mul_assoc]
    exact (norm_zsmul_le z (f x)).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg z))⟩

/-- Pointwise scalar multiplication by `𝕜` on `BoundedHomogeneousMap 𝕜 X Y`. -/
instance instSMul : SMul 𝕜 (BoundedHomogeneousMap 𝕜 X Y) where
  smul c f := ⟨c • f.toHomogeneousMap, by
    obtain ⟨C, _, hC⟩ := f.exists_nonneg_bound
    refine ⟨‖c‖ * C, fun x ↦ ?_⟩
    rw [HomogeneousMap.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)⟩

@[simp, grind =] theorem smul_apply (c : 𝕜) (f : BoundedHomogeneousMap 𝕜 X Y) (x : X) :
    (c • f) x = c • f x := rfl

/-- `AddCommGroup` structure on `BoundedHomogeneousMap 𝕜 X Y` inherited pointwise from `Y`. -/
instance instAddCommGroup : AddCommGroup (BoundedHomogeneousMap 𝕜 X Y) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module 𝕜` structure on `BoundedHomogeneousMap 𝕜 X Y`. -/
instance instModule : Module 𝕜 (BoundedHomogeneousMap 𝕜 X Y) :=
  DFunLike.coe_injective.module 𝕜
    { toFun := fun f ↦ (f : X → Y), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-! ### Operator norm -/

/-- The operator norm of a bounded homogeneous map `f`, defined as
`sInf {C : ℝ | 0 ≤ C ∧ ∀ x : X, ‖f x‖ ≤ C * ‖x‖}`. -/
noncomputable def opNorm (f : BoundedHomogeneousMap 𝕜 X Y) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x : X, ‖f x‖ ≤ C * ‖x‖}

/-- Operator norm instance on `BoundedHomogeneousMap 𝕜 X Y`. -/
noncomputable instance instNorm : Norm (BoundedHomogeneousMap 𝕜 X Y) := ⟨opNorm⟩

theorem norm_def (f : BoundedHomogeneousMap 𝕜 X Y) :
    ‖f‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x : X, ‖f x‖ ≤ C * ‖x‖} := rfl

/-- The set of nonnegative norm bounds of a bounded homogeneous map is nonempty. -/
theorem bounds_nonempty (f : BoundedHomogeneousMap 𝕜 X Y) :
    {C : ℝ | 0 ≤ C ∧ ∀ x : X, ‖f x‖ ≤ C * ‖x‖}.Nonempty :=
  let ⟨C, hC₀, hC⟩ := f.exists_nonneg_bound; ⟨C, hC₀, hC⟩

/-- The set of nonnegative norm bounds of a bounded homogeneous map is bounded below by `0`. -/
theorem bounds_bddBelow (f : BoundedHomogeneousMap 𝕜 X Y) :
    BddBelow {C : ℝ | 0 ≤ C ∧ ∀ x : X, ‖f x‖ ≤ C * ‖x‖} := ⟨0, fun _ h ↦ h.1⟩

/-- The operator norm `‖f‖` is the least nonnegative bound of `f`. -/
theorem isLeast_opNorm (f : BoundedHomogeneousMap 𝕜 X Y) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x : X, ‖f x‖ ≤ C * ‖x‖} ‖f‖ := by
  refine IsClosed.isLeast_csInf ?_ f.bounds_nonempty f.bounds_bddBelow
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine isClosed_Ici.inter <| isClosed_iInter fun _ ↦ isClosed_le ?_ ?_ <;> fun_prop

/-- The operator norm of a bounded homogeneous map is nonnegative. -/
theorem opNorm_nonneg (f : BoundedHomogeneousMap 𝕜 X Y) : 0 ≤ ‖f‖ := f.isLeast_opNorm.1.1

/-- Fundamental operator-norm inequality: `‖f x‖ ≤ ‖f‖ * ‖x‖`. -/
theorem le_opNorm (f : BoundedHomogeneousMap 𝕜 X Y) (x : X) : ‖f x‖ ≤ ‖f‖ * ‖x‖ :=
  f.isLeast_opNorm.1.2 x

/-- If `‖f‖ ≤ C`, then `‖f x‖ ≤ C * ‖x‖` for all `x : X`. -/
theorem le_of_opNorm_le (f : BoundedHomogeneousMap 𝕜 X Y) {C : ℝ} (h : ‖f‖ ≤ C) (x : X) :
    ‖f x‖ ≤ C * ‖x‖ := (f.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))

/-- If `‖x‖ ≤ c`, then `‖f x‖ ≤ ‖f‖ * c`. -/
theorem le_opNorm_of_le (f : BoundedHomogeneousMap 𝕜 X Y) {c : ℝ} {x : X} (h : ‖x‖ ≤ c) :
    ‖f x‖ ≤ ‖f‖ * c := (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left h f.opNorm_nonneg)

/-- Any nonnegative uniform bound `M` for `f` bounds `‖f‖` from above. -/
theorem opNorm_le_bound (f : BoundedHomogeneousMap 𝕜 X Y) {M : ℝ} (hMp : 0 ≤ M)
    (hM : ∀ x : X, ‖f x‖ ≤ M * ‖x‖) : ‖f‖ ≤ M := csInf_le f.bounds_bddBelow ⟨hMp, hM⟩

private lemma norm_apply_eq_zero_of_norm_eq_zero (f : BoundedHomogeneousMap 𝕜 X Y) {x : X}
    (hx : ‖x‖ = 0) : ‖f x‖ = 0 :=
  let ⟨_, hC⟩ := f.bound; le_antisymm (by simpa [hx] using hC x) (norm_nonneg _)

/-- Any nonnegative bound `M` valid whenever `‖x‖ ≠ 0` bounds `‖f‖` from above. -/
theorem opNorm_le_bound' (f : BoundedHomogeneousMap 𝕜 X Y) {M : ℝ} (hMp : 0 ≤ M)
    (hM : ∀ x : X, ‖x‖ ≠ 0 → ‖f x‖ ≤ M * ‖x‖) : ‖f‖ ≤ M :=
  f.opNorm_le_bound hMp fun x ↦ (ne_or_eq ‖x‖ 0).elim (hM x) fun hx ↦ by
    rw [hx, mul_zero, f.norm_apply_eq_zero_of_norm_eq_zero hx]

/-- For `0 ≤ M`, `‖f‖ ≤ M` if and only if `‖f x‖ ≤ M * ‖x‖` for all `x : X`. -/
theorem opNorm_le_iff (f : BoundedHomogeneousMap 𝕜 X Y) {M : ℝ} (hMp : 0 ≤ M) :
    ‖f‖ ≤ M ↔ ∀ x : X, ‖f x‖ ≤ M * ‖x‖ := ⟨f.le_of_opNorm_le, f.opNorm_le_bound hMp⟩

/-- Characterization of `‖f‖ = M` by upper and minimal nonnegative bounds. -/
theorem opNorm_eq_of_bounds (f : BoundedHomogeneousMap 𝕜 X Y) {M : ℝ} (hMp : 0 ≤ M)
    (h_above : ∀ x : X, ‖f x‖ ≤ M * ‖x‖)
    (h_below : ∀ N ≥ 0, (∀ x : X, ‖f x‖ ≤ N * ‖x‖) → M ≤ N) : ‖f‖ = M :=
  le_antisymm (f.opNorm_le_bound hMp h_above)
    (le_csInf f.bounds_nonempty fun N ⟨hN₀, hN⟩ ↦ h_below N hN₀ hN)

/-- The operator norm of the zero bounded homogeneous map is `0`. -/
theorem opNorm_zero : ‖(0 : BoundedHomogeneousMap 𝕜 X Y)‖ = 0 :=
  le_antisymm ((0 : BoundedHomogeneousMap 𝕜 X Y).opNorm_le_bound le_rfl fun _ ↦ by simp)
    (opNorm_nonneg 0)

/-- Negation preserves the operator norm of a bounded homogeneous map. -/
theorem opNorm_neg (f : BoundedHomogeneousMap 𝕜 X Y) : ‖-f‖ = ‖f‖ := by
  simp only [norm_def, neg_apply, norm_neg]

/-- Triangle inequality for the operator norm on `BoundedHomogeneousMap 𝕜 X Y`. -/
theorem opNorm_add_le (f g : BoundedHomogeneousMap 𝕜 X Y) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ :=
  (f + g).opNorm_le_bound (add_nonneg f.opNorm_nonneg g.opNorm_nonneg) fun x ↦
    (norm_add_le (f x) (g x)).trans <|
      (add_le_add (f.le_opNorm x) (g.le_opNorm x)).trans_eq (add_mul ‖f‖ ‖g‖ ‖x‖).symm

/-- Submultiplicativity of the operator norm under scalar multiplication. -/
theorem opNorm_smul_le (c : 𝕜) (f : BoundedHomogeneousMap 𝕜 X Y) : ‖c • f‖ ≤ ‖c‖ * ‖f‖ :=
  (c • f).opNorm_le_bound (mul_nonneg (norm_nonneg c) f.opNorm_nonneg) fun x ↦ by
    rw [smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (f.le_opNorm x) (norm_nonneg c)

/-- Submultiplicativity of the operator norm under composition. -/
theorem opNorm_comp_le (g : BoundedHomogeneousMap 𝕜 Y Z) (f : BoundedHomogeneousMap 𝕜 X Y) :
    ‖g.comp f‖ ≤ ‖g‖ * ‖f‖ :=
  (g.comp f).opNorm_le_bound (mul_nonneg g.opNorm_nonneg f.opNorm_nonneg) fun x ↦
    (g.le_opNorm (f x)).trans <|
      (mul_le_mul_of_nonneg_left (f.le_opNorm x) g.opNorm_nonneg).trans_eq
        (mul_assoc ‖g‖ ‖f‖ ‖x‖).symm

/-- The operator norm of `id 𝕜 X` is at most `1`. -/
theorem norm_id_le : ‖id 𝕜 X‖ ≤ 1 := (id 𝕜 X).opNorm_le_bound zero_le_one fun x ↦ by simp

/-- On a subsingleton domain, every bounded homogeneous map has operator norm `0`. -/
theorem opNorm_subsingleton [Subsingleton X] (f : BoundedHomogeneousMap 𝕜 X Y) : ‖f‖ = 0 :=
  le_antisymm (f.opNorm_le_bound le_rfl fun x ↦ by simp [Subsingleton.elim x 0]) f.opNorm_nonneg

/-- `SeminormedAddCommGroup` structure on `BoundedHomogeneousMap 𝕜 X Y` induced by `opNorm`. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (BoundedHomogeneousMap 𝕜 X Y) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := opNorm, map_zero' := opNorm_zero, add_le' := opNorm_add_le, neg' := opNorm_neg }

/-- `NormedSpace 𝕜` structure on `BoundedHomogeneousMap 𝕜 X Y`. -/
instance instNormedSpace : NormedSpace 𝕜 (BoundedHomogeneousMap 𝕜 X Y) where
  norm_smul_le := opNorm_smul_le

/-- Homogeneity of the operator norm under scalar multiplication over `𝕜`. -/
theorem opNorm_smul (c : 𝕜) (f : BoundedHomogeneousMap 𝕜 X Y) : ‖c • f‖ = ‖c‖ * ‖f‖ := norm_smul c f

/-- Over a normed `ℝ`-algebra `𝕜`, a nonnegative bound on the unit sphere `{x | ‖x‖ = 1}` bounds
the operator norm. -/
theorem opNorm_le_of_unit_norm [NormedAlgebra ℝ 𝕜] (f : BoundedHomogeneousMap 𝕜 X Y) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x : X, ‖x‖ = 1 → ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  refine f.opNorm_le_bound' hC fun x hx ↦ ?_
  have hnorm : ‖algebraMap ℝ 𝕜 ‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx]
  have hfx : ‖x‖⁻¹ * ‖f x‖ ≤ C := by
    simpa [f.map_smul, norm_smul, norm_algebraMap', abs_norm] using hf _ hnorm
  rwa [inv_mul_le_iff₀ ((norm_nonneg x).lt_of_ne' hx), mul_comm] at hfx

end Basic

/-! ### Unit-sphere formula, bounded-set characterization, and Banach completeness -/

section NormedDomain

variable {𝕜 X Y : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- On a nontrivial normed space `X`, the identity bounded homogeneous operator has norm `1`. -/
@[simp] theorem norm_id : ‖id 𝕜 X‖ = 1 := by
  refine le_antisymm norm_id_le ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hle := (id 𝕜 X).le_opNorm x
  rwa [id_apply, le_mul_iff_one_le_left (norm_pos_iff.mpr hx)] at hle

/-- Over a normed `ℝ`-algebra `𝕜` and a nontrivial normed space `X`, the operator norm of `f`
equals the supremum of `‖f x‖` over the unit sphere `Metric.sphere (0 : X) 1`. -/
theorem opNorm_eq_sSup_sphere [NormedAlgebra ℝ 𝕜] (f : BoundedHomogeneousMap 𝕜 X Y) :
    ‖f‖ = sSup ((fun x : X ↦ ‖f x‖) '' Metric.sphere (0 : X) 1) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀n : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  let u : X := algebraMap ℝ 𝕜 ‖x₀‖⁻¹ • x₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx₀n]
  have hu_mem : u ∈ Metric.sphere (0 : X) 1 := by simp [hu_norm]
  have hne : ((fun x : X ↦ ‖f x‖) '' Metric.sphere (0 : X) 1).Nonempty := ⟨‖f u‖, u, hu_mem, rfl⟩
  have hbdd : BddAbove ((fun x : X ↦ ‖f x‖) '' Metric.sphere (0 : X) 1) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxn : ‖x‖ = 1 := by simpa using hx
    simpa [hxn] using f.le_opNorm x
  refine le_antisymm ?_ (csSup_le hne ?_)
  · have hsSup_nonneg : 0 ≤ sSup ((fun x : X ↦ ‖f x‖) '' Metric.sphere (0 : X) 1) :=
      (norm_nonneg (f u)).trans (le_csSup hbdd ⟨u, hu_mem, rfl⟩)
    refine f.opNorm_le_of_unit_norm hsSup_nonneg fun x hxn ↦ ?_
    exact le_csSup hbdd ⟨x, by simp [hxn], rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxn : ‖x‖ = 1 := by simpa using hx
    simpa [hxn] using f.le_opNorm x

end NormedDomain

section BoundedImage

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Over a nontrivially normed field `𝕜`, a degree-`1` homogeneous map `H : HomogeneousMap 𝕜 X Y`
admits a linear-growth bound `∃ C, ∀ x, ‖H x‖ ≤ C * ‖x‖` if and only if it maps bounded sets in
`X` to bounded sets in `Y`. -/
theorem isBounded_image_iff (H : HomogeneousMap 𝕜 X Y) :
    (∃ C : ℝ, ∀ x : X, ‖H x‖ ≤ C * ‖x‖) ↔
      ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (H '' s) := by
  constructor
  · rintro ⟨C, hC⟩ s hs
    obtain ⟨R, hR⟩ := hs.exists_norm_le
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max C 0 * max R 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC x).trans <|
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg x)).trans <|
        mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left R 0)) (le_max_right C 0)
  · intro hbd
    obtain ⟨M, _, hMb⟩ := (hbd _ Metric.isBounded_closedBall).exists_pos_norm_le
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
    refine ⟨M * ‖c‖, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ = 0
    · rw [hx, mul_zero]
      by_contra hHx
      push Not at hHx
      have hpos : 0 < ‖H x‖ := (norm_nonneg (H x)).lt_of_ne' (ne_of_gt hHx)
      obtain ⟨r, hr⟩ := NormedField.exists_lt_norm 𝕜 (M / ‖H x‖)
      have hrx_mem : r • x ∈ Metric.closedBall (0 : X) 1 := by
        simp [Metric.mem_closedBall, norm_smul, hx]
      have hle : ‖H (r • x)‖ ≤ M := hMb _ ⟨r • x, hrx_mem, rfl⟩
      rw [H.map_smul, norm_smul] at hle
      exact not_lt_of_ge hle ((div_lt_iff₀ hpos).mp hr)
    · obtain ⟨d, hd₀, hdx_lt, -, hd_inv⟩ := rescale_to_shell_semi_normed hc zero_lt_one hx
      have hdx_mem : d • x ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hdx_lt.le
      have hHdx : ‖H (d • x)‖ ≤ M := hMb _ ⟨d • x, hdx_mem, rfl⟩
      have hHx_eq : H x = d⁻¹ • H (d • x) := by rw [H.map_smul, inv_smul_smul₀ hd₀]
      calc
        ‖H x‖ = ‖d‖⁻¹ * ‖H (d • x)‖ := by rw [hHx_eq, norm_smul, norm_inv]
        _ ≤ (1⁻¹ * ‖c‖ * ‖x‖) * M := mul_le_mul hd_inv hHdx (norm_nonneg _) (by positivity)
        _ = (M * ‖c‖) * ‖x‖ := by ring

end BoundedImage

section NormedCodomain

variable {𝕜 X Y : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- When `Y` is a normed group, `‖f‖ = 0` if and only if `f = 0`. -/
theorem opNorm_zero_iff {f : BoundedHomogeneousMap 𝕜 X Y} : ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ext fun x ↦ norm_le_zero_iff.mp ?_, fun h ↦ h ▸ opNorm_zero⟩
  simpa [h] using f.le_opNorm x

/-- `NormedAddCommGroup` structure on `BoundedHomogeneousMap 𝕜 X Y` when `Y` is separated. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (BoundedHomogeneousMap 𝕜 X Y) :=
  NormedAddCommGroup.ofSeparation fun _ h ↦ opNorm_zero_iff.mp h

/-- **Banach completeness of `BoundedHomogeneousMap 𝕜 X Y`**: whenever `Y` is a Banach space over
`𝕜`, `BoundedHomogeneousMap 𝕜 X Y` is complete under the operator norm. -/
instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (BoundedHomogeneousMap 𝕜 X Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨b, hb₀, hfb, hb_lim⟩ := cauchySeq_iff_le_tendsto_0.mp hf
  simp_rw [dist_eq_norm] at hfb
  have hcauchy : ∀ x : X, CauchySeq (fun n ↦ f n x) := fun x ↦
    cauchySeq_iff_le_tendsto_0.mpr ⟨fun n ↦ b n * ‖x‖, fun n ↦ mul_nonneg (hb₀ n) (norm_nonneg x),
      fun n m N hn hm ↦ by
        rw [dist_eq_norm, ← sub_apply]
        exact (f n - f m).le_of_opNorm_le (hfb n m N hn hm) x,
      by simpa using hb_lim.mul_const ‖x‖⟩
  choose g₀ hg₀ using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hg₀_smul : ∀ (r : 𝕜) (x : X), g₀ (r • x) = r • g₀ x := fun r x ↦ by
    have h₂ : Tendsto (fun n ↦ f n (r • x)) atTop (𝓝 (r • g₀ x)) := by
      simp_rw [(f _).map_smul]
      exact ((continuous_const_smul r).tendsto (g₀ x)).comp (hg₀ x)
    exact tendsto_nhds_unique (hg₀ (r • x)) h₂
  have hdist : ∀ (n : ℕ) (x : X), ‖f n x - g₀ x‖ ≤ b n * ‖x‖ := fun n x ↦ by
    refine le_of_tendsto ((tendsto_const_nhds.sub (hg₀ x)).norm)
      (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
    rw [← sub_apply]
    exact (f n - f m).le_of_opNorm_le (hfb n m n le_rfl hm) x
  have hg₀_bound : ∃ C : ℝ, ∀ x : X, ‖g₀ x‖ ≤ C * ‖x‖ := ⟨‖f 0‖ + b 0, fun x ↦ by
    calc
      ‖g₀ x‖ = ‖f 0 x - (f 0 x - g₀ x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f 0 x‖ + ‖f 0 x - g₀ x‖ := norm_sub_le _ _
      _ ≤ ‖f 0‖ * ‖x‖ + b 0 * ‖x‖ := add_le_add ((f 0).le_opNorm x) (hdist 0 x)
      _ = (‖f 0‖ + b 0) * ‖x‖ := (add_mul _ _ _).symm⟩
  let g : BoundedHomogeneousMap 𝕜 X Y := ⟨⟨g₀, hg₀_smul⟩, hg₀_bound⟩
  refine ⟨g, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun n ↦ norm_nonneg (f n - g))
    (fun n ↦ (f n - g).opNorm_le_bound (hb₀ n) (hdist n)) hb_lim

end NormedCodomain

/-! ### Isometric embedding of `ContinuousLinearMap` and upgrades -/

section ContinuousLinearUpgrade

variable {𝕜 X Y : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Upgrade an additive `BoundedHomogeneousMap 𝕜 X Y` to a `ContinuousLinearMap` `X →L[𝕜] Y`. -/
def toContinuousLinearMap (f : BoundedHomogeneousMap 𝕜 X Y)
    (hadd : ∀ x y : X, f (x + y) = f x + f y) : X →L[𝕜] Y :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := f, map_add' := hadd, map_smul' := f.map_smul } f.bound

@[simp, grind =] theorem toContinuousLinearMap_apply (f : BoundedHomogeneousMap 𝕜 X Y)
    (hadd : ∀ x y : X, f (x + y) = f x + f y) (x : X) : f.toContinuousLinearMap hadd x = f x := rfl

end ContinuousLinearUpgrade

section ContinuousLinearEmbedding

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- View a continuous linear map `L : X →L[𝕜] Y` as a bounded homogeneous operator. -/
def ofContinuousLinearMap (L : X →L[𝕜] Y) : BoundedHomogeneousMap 𝕜 X Y where
  toHomogeneousMap := HomogeneousMap.ofLinearMap L.toLinearMap
  bound' := ⟨‖L‖, L.le_opNorm⟩

@[simp, grind =] theorem ofContinuousLinearMap_apply (L : X →L[𝕜] Y) (x : X) :
    ofContinuousLinearMap L x = L x := rfl

@[simp, grind =] theorem ofContinuousLinearMap_zero :
    ofContinuousLinearMap (0 : X →L[𝕜] Y) = 0 := rfl

@[simp, grind =] theorem ofContinuousLinearMap_add (L₁ L₂ : X →L[𝕜] Y) :
    ofContinuousLinearMap (L₁ + L₂) = ofContinuousLinearMap L₁ + ofContinuousLinearMap L₂ := rfl

@[simp, grind =] theorem ofContinuousLinearMap_neg (L : X →L[𝕜] Y) :
    ofContinuousLinearMap (-L) = -ofContinuousLinearMap L := rfl

@[simp, grind =] theorem ofContinuousLinearMap_sub (L₁ L₂ : X →L[𝕜] Y) :
    ofContinuousLinearMap (L₁ - L₂) = ofContinuousLinearMap L₁ - ofContinuousLinearMap L₂ := rfl

@[simp, grind =] theorem ofContinuousLinearMap_smul (c : 𝕜) (L : X →L[𝕜] Y) :
    ofContinuousLinearMap (c • L) = c • ofContinuousLinearMap L := rfl

@[simp, grind =] theorem ofContinuousLinearMap_id :
    ofContinuousLinearMap (ContinuousLinearMap.id 𝕜 X) = id 𝕜 X := rfl

@[simp, grind =] theorem ofContinuousLinearMap_comp (L₂ : Y →L[𝕜] Z) (L₁ : X →L[𝕜] Y) :
    ofContinuousLinearMap (L₂.comp L₁) =
      (ofContinuousLinearMap L₂).comp (ofContinuousLinearMap L₁) := rfl

/-- The canonical embedding `ofContinuousLinearMap` preserves the operator norm. -/
@[simp] theorem norm_ofContinuousLinearMap (L : X →L[𝕜] Y) : ‖ofContinuousLinearMap L‖ = ‖L‖ :=
  le_antisymm ((ofContinuousLinearMap L).opNorm_le_bound L.opNorm_nonneg L.le_opNorm)
    (L.opNorm_le_bound (ofContinuousLinearMap L).opNorm_nonneg (ofContinuousLinearMap L).le_opNorm)

/-- `ofContinuousLinearMap` is injective. -/
theorem ofContinuousLinearMap_injective :
    Function.Injective (ofContinuousLinearMap (𝕜 := 𝕜) (X := X) (Y := Y)) :=
  fun _ _ h ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x

/-- The canonical linear isometric embedding of `X →L[𝕜] Y` into `BoundedHomogeneousMap 𝕜 X Y`. -/
noncomputable def ofContinuousLinearMapₗᵢ :
    (X →L[𝕜] Y) →ₗᵢ[𝕜] BoundedHomogeneousMap 𝕜 X Y where
  toFun := ofContinuousLinearMap
  map_add' := ofContinuousLinearMap_add
  map_smul' := ofContinuousLinearMap_smul
  norm_map' := norm_ofContinuousLinearMap

@[simp, grind =] theorem ofContinuousLinearMapₗᵢ_apply (L : X →L[𝕜] Y) :
    ofContinuousLinearMapₗᵢ L = ofContinuousLinearMap L := rfl

@[simp] theorem ofContinuousLinearMap_toContinuousLinearMap (f : BoundedHomogeneousMap 𝕜 X Y)
    (hadd : ∀ x y : X, f (x + y) = f x + f y) :
    ofContinuousLinearMap (f.toContinuousLinearMap hadd) = f := by ext; rfl

/-- Upgrading an additive bounded homogeneous map to `X →L[𝕜] Y` preserves the operator norm. -/
@[simp] theorem norm_toContinuousLinearMap (f : BoundedHomogeneousMap 𝕜 X Y)
    (hadd : ∀ x y : X, f (x + y) = f x + f y) : ‖f.toContinuousLinearMap hadd‖ = ‖f‖ := by
  rw [← norm_ofContinuousLinearMap, ofContinuousLinearMap_toContinuousLinearMap]

/-- Precomposing `f : BoundedHomogeneousMap 𝕜 Y Z` with `L : X →L[𝕜] Y` produces a continuous
linear map `X →L[𝕜] Z` whenever `f` is quasi-additive on `Set.range L`. -/
def compContinuousLinearMap (f : BoundedHomogeneousMap 𝕜 Y Z) (L : X →L[𝕜] Y)
    (hqa : IsQuasiAdditiveOn (Set.range L) f) : X →L[𝕜] Z :=
  (f.comp (ofContinuousLinearMap L)).toContinuousLinearMap
    (fun u v ↦ hqa.map_add_comp_of_range L.map_add u v)

@[simp, grind =] theorem compContinuousLinearMap_apply (f : BoundedHomogeneousMap 𝕜 Y Z)
    (L : X →L[𝕜] Y) (hqa : IsQuasiAdditiveOn (Set.range L) f) (x : X) :
    f.compContinuousLinearMap L hqa x = f (L x) := rfl

@[simp] theorem ofContinuousLinearMap_compContinuousLinearMap (f : BoundedHomogeneousMap 𝕜 Y Z)
    (L : X →L[𝕜] Y) (hqa : IsQuasiAdditiveOn (Set.range L) f) :
    ofContinuousLinearMap (f.compContinuousLinearMap L hqa) = f.comp (ofContinuousLinearMap L) :=
  ofContinuousLinearMap_toContinuousLinearMap _ _

/-- The operator norm of `f.compContinuousLinearMap L hqa` in `X →L[𝕜] Z` equals the homogeneous
operator norm of `f.comp (ofContinuousLinearMap L)`. -/
@[simp] theorem norm_compContinuousLinearMap (f : BoundedHomogeneousMap 𝕜 Y Z)
    (L : X →L[𝕜] Y) (hqa : IsQuasiAdditiveOn (Set.range L) f) :
    ‖f.compContinuousLinearMap L hqa‖ = ‖f.comp (ofContinuousLinearMap L)‖ := by
  rw [← norm_ofContinuousLinearMap, ofContinuousLinearMap_compContinuousLinearMap]

/-- Submultiplicativity bound `‖f.compContinuousLinearMap L hqa‖ ≤ ‖f‖ * ‖L‖` for the continuous
linear map obtained by precomposing a quasi-additive bounded homogeneous operator with `L`. -/
theorem norm_compContinuousLinearMap_le (f : BoundedHomogeneousMap 𝕜 Y Z)
    (L : X →L[𝕜] Y) (hqa : IsQuasiAdditiveOn (Set.range L) f) :
    ‖f.compContinuousLinearMap L hqa‖ ≤ ‖f‖ * ‖L‖ := by
  rw [norm_compContinuousLinearMap, ← norm_ofContinuousLinearMap L]
  exact f.opNorm_comp_le (ofContinuousLinearMap L)

end ContinuousLinearEmbedding

/-! ### Null set and range -/

section NullSet

variable {𝕜 X Y : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The null set (zero locus) `{x : X | f x = 0}` of a bounded homogeneous map `f`. -/
def nullSet (f : BoundedHomogeneousMap 𝕜 X Y) : Set X := {x : X | f x = 0}

theorem nullSet_def (f : BoundedHomogeneousMap 𝕜 X Y) : f.nullSet = {x : X | f x = 0} := rfl

@[simp, grind =] theorem mem_nullSet_iff {f : BoundedHomogeneousMap 𝕜 X Y} {x : X} :
    x ∈ f.nullSet ↔ f x = 0 := Iff.rfl

/-- The origin belongs to the null set of every bounded homogeneous map. -/
theorem zero_mem_nullSet (f : BoundedHomogeneousMap 𝕜 X Y) : (0 : X) ∈ f.nullSet := f.map_zero

/-- The null set of a bounded homogeneous map is a `𝕜`-homogeneous subset of `X`. -/
theorem isHomogeneousSet_nullSet (f : BoundedHomogeneousMap 𝕜 X Y) :
    IsHomogeneousSet 𝕜 f.nullSet := fun r _ hx ↦ by simp [mem_nullSet_iff.mp hx]

/-- The range of a bounded homogeneous map is a `𝕜`-homogeneous subset of `Y`. -/
theorem isHomogeneousSet_range (f : BoundedHomogeneousMap 𝕜 X Y) :
    IsHomogeneousSet 𝕜 (Set.range f) := by rintro r _ ⟨x, rfl⟩; exact ⟨r • x, f.map_smul r x⟩

end NullSet

section NullSetLinear

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The null set of `ofContinuousLinearMap L` coincides with `(L.ker : Set X)`. -/
@[simp] theorem nullSet_ofContinuousLinearMap (L : X →L[𝕜] Y) :
    (ofContinuousLinearMap L).nullSet = (L.ker : Set X) := rfl

/-- The range of `ofContinuousLinearMap L` coincides with `(L.range : Set Y)`. -/
@[simp] theorem range_ofContinuousLinearMap (L : X →L[𝕜] Y) :
    Set.range (ofContinuousLinearMap L) = (L.range : Set Y) := rfl

end NullSetLinear

/-! ### Invertibility and Jacobson-type equivalence -/

section Invertibility

variable {𝕜 X Y : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A bounded homogeneous endomorphism `f : BoundedHomogeneousMap 𝕜 X X` is *invertible* in
`BoundedHomogeneousMap 𝕜 X X` if it admits a two-sided bounded homogeneous inverse. -/
def IsInvertible (f : BoundedHomogeneousMap 𝕜 X X) : Prop :=
  ∃ g : BoundedHomogeneousMap 𝕜 X X, f.comp g = id 𝕜 X ∧ g.comp f = id 𝕜 X

theorem isInvertible_def {f : BoundedHomogeneousMap 𝕜 X X} :
    f.IsInvertible ↔ ∃ g : BoundedHomogeneousMap 𝕜 X X, f.comp g = id 𝕜 X ∧ g.comp f = id 𝕜 X :=
  Iff.rfl

theorem isInvertible_iff {f : BoundedHomogeneousMap 𝕜 X X} :
    f.IsInvertible ↔ ∃ g : BoundedHomogeneousMap 𝕜 X X, f.comp g = id 𝕜 X ∧ g.comp f = id 𝕜 X :=
  Iff.rfl

namespace IsInvertible

/-- Any left inverse `g₁` and right inverse `g₂` of `f` in `BoundedHomogeneousMap 𝕜 X X` are
equal. -/
theorem unique_inverse {f g₁ g₂ : BoundedHomogeneousMap 𝕜 X X}
    (h₁ : g₁.comp f = id 𝕜 X) (h₂ : f.comp g₂ = id 𝕜 X) : g₁ = g₂ :=
  calc
    g₁ = g₁.comp (id 𝕜 X) := (comp_id g₁).symm
    _ = g₁.comp (f.comp g₂) := by rw [h₂]
    _ = (g₁.comp f).comp g₂ := (comp_assoc g₁ f g₂).symm
    _ = (id 𝕜 X).comp g₂ := by rw [h₁]
    _ = g₂ := id_comp g₂

/-- Every invertible bounded homogeneous endomorphism is bijective. -/
theorem bijective {f : BoundedHomogeneousMap 𝕜 X X} (hf : f.IsInvertible) :
    Function.Bijective f := by
  obtain ⟨g, hfg, hgf⟩ := hf
  exact ⟨Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hgf x),
    Function.RightInverse.surjective (fun x ↦ DFunLike.congr_fun hfg x)⟩

/-- The unique two-sided inverse of an invertible bounded homogeneous endomorphism `f`. -/
noncomputable def inv {f : BoundedHomogeneousMap 𝕜 X X} (hf : f.IsInvertible) :
    BoundedHomogeneousMap 𝕜 X X := Classical.choose hf

@[simp, grind =] theorem comp_inv {f : BoundedHomogeneousMap 𝕜 X X} (hf : f.IsInvertible) :
    f.comp hf.inv = id 𝕜 X := (Classical.choose_spec hf).1

@[simp, grind =] theorem inv_comp {f : BoundedHomogeneousMap 𝕜 X X} (hf : f.IsInvertible) :
    hf.inv.comp f = id 𝕜 X := (Classical.choose_spec hf).2

@[simp, grind =] theorem apply_inv {f : BoundedHomogeneousMap 𝕜 X X} (hf : f.IsInvertible)
    (x : X) : f (hf.inv x) = x := DFunLike.congr_fun hf.comp_inv x

@[simp, grind =] theorem inv_apply {f : BoundedHomogeneousMap 𝕜 X X} (hf : f.IsInvertible)
    (x : X) : hf.inv (f x) = x := DFunLike.congr_fun hf.inv_comp x

/-- Uniqueness of `hf.inv`: any two-sided inverse `g` of `f` equals `hf.inv`. -/
theorem inv_unique {f g : BoundedHomogeneousMap 𝕜 X X} (hf : f.IsInvertible)
    (hg : f.comp g = id 𝕜 X ∧ g.comp f = id 𝕜 X) : hf.inv = g := unique_inverse hf.inv_comp hg.1

/-- The inverse `hf.inv` is itself invertible in `BoundedHomogeneousMap 𝕜 X X`. -/
theorem isInvertible_inv {f : BoundedHomogeneousMap 𝕜 X X} (hf : f.IsInvertible) :
    hf.inv.IsInvertible := ⟨f, hf.inv_comp, hf.comp_inv⟩

@[simp] theorem inv_inv {f : BoundedHomogeneousMap 𝕜 X X} (hf : f.IsInvertible) :
    hf.isInvertible_inv.inv = f := hf.isInvertible_inv.inv_unique ⟨hf.inv_comp, hf.comp_inv⟩

end IsInvertible

/-- The identity bounded homogeneous operator is invertible. -/
theorem isInvertible_id : (id 𝕜 X).IsInvertible := ⟨id 𝕜 X, comp_id _, id_comp _⟩

/-- The composition of two invertible bounded homogeneous endomorphisms is invertible. -/
theorem isInvertible_comp {f g : BoundedHomogeneousMap 𝕜 X X}
    (hf : f.IsInvertible) (hg : g.IsInvertible) : (f.comp g).IsInvertible := by
  refine ⟨hg.inv.comp hf.inv, ?_, ?_⟩
  · rw [comp_assoc, ← comp_assoc g hg.inv hf.inv, hg.comp_inv, id_comp, hf.comp_inv]
  · rw [comp_assoc, ← comp_assoc hf.inv f g, hf.inv_comp, id_comp, hg.inv_comp]

/-! ### Jacobson-type invertibility lemma -/

private lemma jacobson_inverse_pair {T : BoundedHomogeneousMap 𝕜 X Y}
    {S : BoundedHomogeneousMap 𝕜 Y X} (hT : IsQuasiAdditiveOn (Set.range S) T)
    (hY : (id 𝕜 Y + T.comp S).IsInvertible) :
    let Ψ := id 𝕜 X - (S.comp hY.inv).comp T
    (id 𝕜 X + S.comp T).comp Ψ = id 𝕜 X ∧ Ψ.comp (id 𝕜 X + S.comp T) = id 𝕜 X := by
  dsimp only
  constructor
  · ext x
    have hsub : T (x - S (hY.inv (T x))) = T x - T (S (hY.inv (T x))) :=
      hT.map_sub T.isHomogeneousMap S.isHomogeneousSet_range x (Set.mem_range_self (hY.inv (T x)))
    have hdiff : T x - T (S (hY.inv (T x))) = hY.inv (T x) :=
      (eq_sub_of_add_eq (hY.apply_inv (T x))).symm
    simp only [comp_apply, add_apply, sub_apply, id_apply]
    rw [hsub, hdiff, sub_add_cancel]
  · ext x
    have hadd : T (x + S (T x)) = T x + T (S (T x)) := hT x (S (T x)) (Set.mem_range_self (T x))
    have hΦTx : hY.inv (T x + T (S (T x))) = T x := hY.inv_apply (T x)
    simp only [comp_apply, add_apply, sub_apply, id_apply]
    rw [hadd, hΦTx, add_sub_cancel_right]

/-- **Jacobson-type invertibility transfer**: if `T : BoundedHomogeneousMap 𝕜 X Y` is
quasi-additive on `Set.range S` and `id 𝕜 Y + T.comp S` is invertible with inverse `Φ = hY.inv`,
then `id 𝕜 X + S.comp T` is invertible with explicit inverse `id 𝕜 X - (S.comp Φ).comp T`. -/
theorem isInvertible_id_add_comp_of {T : BoundedHomogeneousMap 𝕜 X Y}
    {S : BoundedHomogeneousMap 𝕜 Y X} (hT : IsQuasiAdditiveOn (Set.range S) T)
    (hY : (id 𝕜 Y + T.comp S).IsInvertible) : (id 𝕜 X + S.comp T).IsInvertible :=
  ⟨id 𝕜 X - (S.comp hY.inv).comp T, jacobson_inverse_pair hT hY⟩

/-- Explicit formula `id 𝕜 X - (S.comp hY.inv).comp T` for the inverse of `id 𝕜 X + S.comp T`
when `T` is quasi-additive on `Set.range S`. -/
theorem inv_id_add_comp_eq {T : BoundedHomogeneousMap 𝕜 X Y}
    {S : BoundedHomogeneousMap 𝕜 Y X} (hT : IsQuasiAdditiveOn (Set.range S) T)
    (hY : (id 𝕜 Y + T.comp S).IsInvertible) (hX : (id 𝕜 X + S.comp T).IsInvertible) :
    hX.inv = id 𝕜 X - (S.comp hY.inv).comp T :=
  hX.inv_unique (jacobson_inverse_pair hT hY)

/-- **Jacobson-type invertibility equivalence** for bounded homogeneous operators: when `T` is
quasi-additive on `Set.range S` and `S` is quasi-additive on `Set.range T`, `id 𝕜 Y + T.comp S` is
invertible if and only if `id 𝕜 X + S.comp T` is invertible. -/
theorem isInvertible_id_add_comp_iff {T : BoundedHomogeneousMap 𝕜 X Y}
    {S : BoundedHomogeneousMap 𝕜 Y X}
    (hT : IsQuasiAdditiveOn (Set.range S) T) (hS : IsQuasiAdditiveOn (Set.range T) S) :
    (id 𝕜 Y + T.comp S).IsInvertible ↔ (id 𝕜 X + S.comp T).IsInvertible :=
  ⟨isInvertible_id_add_comp_of hT, isInvertible_id_add_comp_of hS⟩

/-- **Jacobson intertwining identity**: if `S` is quasi-additive on `Set.range T` and both
`id 𝕜 Y + T.comp S` and `id 𝕜 X + S.comp T` are invertible, then `S.comp hY.inv = hX.inv.comp S`. -/
theorem comp_inv_id_add_comp_eq_inv_id_add_comp_comp {T : BoundedHomogeneousMap 𝕜 X Y}
    {S : BoundedHomogeneousMap 𝕜 Y X} (hS : IsQuasiAdditiveOn (Set.range T) S)
    (hY : (id 𝕜 Y + T.comp S).IsInvertible) (hX : (id 𝕜 X + S.comp T).IsInvertible) :
    S.comp hY.inv = hX.inv.comp S := by
  have hcomm : (id 𝕜 X + S.comp T).comp (S.comp hY.inv) = S := by
    ext y
    have hadd : S (hY.inv y) + S (T (S (hY.inv y))) = S (hY.inv y + T (S (hY.inv y))) :=
      (hS (hY.inv y) (T (S (hY.inv y))) (Set.mem_range_self _)).symm
    have hy : hY.inv y + T (S (hY.inv y)) = y := hY.apply_inv y
    simp only [comp_apply, add_apply, id_apply]
    rw [hadd, hy]
  calc
    S.comp hY.inv = (id 𝕜 X).comp (S.comp hY.inv) := (id_comp _).symm
    _ = (hX.inv.comp (id 𝕜 X + S.comp T)).comp (S.comp hY.inv) := by rw [hX.inv_comp]
    _ = hX.inv.comp ((id 𝕜 X + S.comp T).comp (S.comp hY.inv)) := comp_assoc _ _ _
    _ = hX.inv.comp S := by rw [hcomm]

/-- Symmetric Jacobson intertwining identity: if `T` is quasi-additive on `Set.range S` and both
`id 𝕜 Y + T.comp S` and `id 𝕜 X + S.comp T` are invertible, then `T.comp hX.inv = hY.inv.comp T`. -/
theorem comp_inv_id_add_comp_eq_inv_id_add_comp_comp_symm {T : BoundedHomogeneousMap 𝕜 X Y}
    {S : BoundedHomogeneousMap 𝕜 Y X} (hT : IsQuasiAdditiveOn (Set.range S) T)
    (hY : (id 𝕜 Y + T.comp S).IsInvertible) (hX : (id 𝕜 X + S.comp T).IsInvertible) :
    T.comp hX.inv = hY.inv.comp T :=
  comp_inv_id_add_comp_eq_inv_id_add_comp_comp hT hX hY

end Invertibility

section InvertibilityLinear

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]

section Seminormed

variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma ringInverse_pair {L : X →L[𝕜] X} (hL : IsUnit L) :
    (ofContinuousLinearMap L).comp (ofContinuousLinearMap (Ring.inverse L)) = id 𝕜 X ∧
      (ofContinuousLinearMap (Ring.inverse L)).comp (ofContinuousLinearMap L) = id 𝕜 X := by
  constructor
  · rw [← ofContinuousLinearMap_comp, ← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel L hL,
      ContinuousLinearMap.one_def, ofContinuousLinearMap_id]
  · rw [← ofContinuousLinearMap_comp, ← ContinuousLinearMap.mul_def, Ring.inverse_mul_cancel L hL,
      ContinuousLinearMap.one_def, ofContinuousLinearMap_id]

/-- Every unit `L : X →L[𝕜] X` embeds as an invertible bounded homogeneous operator. -/
theorem isInvertible_ofContinuousLinearMap_of_isUnit {L : X →L[𝕜] X} (hL : IsUnit L) :
    (ofContinuousLinearMap L).IsInvertible :=
  ⟨ofContinuousLinearMap (Ring.inverse L), ringInverse_pair hL⟩

/-- When `L : X →L[𝕜] X` is a unit, the bounded homogeneous inverse of `ofContinuousLinearMap L`
coincides with `ofContinuousLinearMap (Ring.inverse L)`. -/
theorem inv_ofContinuousLinearMap_eq_ringInverse {L : X →L[𝕜] X} (hL : IsUnit L) :
    (isInvertible_ofContinuousLinearMap_of_isUnit hL).inv =
      ofContinuousLinearMap (Ring.inverse L) :=
  (isInvertible_ofContinuousLinearMap_of_isUnit hL).inv_unique (ringInverse_pair hL)

end Seminormed

section Banach

variable [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- Over a Banach space `X`, `ofContinuousLinearMap L` is invertible in
`BoundedHomogeneousMap 𝕜 X X` if and only if `L` is a unit in `X →L[𝕜] X`: any nonlinear bounded
homogeneous inverse forces bijectivity of `L`, hence linear invertibility by Banach's open mapping
theorem. -/
theorem isInvertible_ofContinuousLinearMap_iff_isUnit {L : X →L[𝕜] X} :
    (ofContinuousLinearMap L).IsInvertible ↔ IsUnit L :=
  ⟨fun h ↦ ContinuousLinearMap.isUnit_iff_bijective.mpr h.bijective,
    isInvertible_ofContinuousLinearMap_of_isUnit⟩

end Banach

end InvertibilityLinear

/-! ### Concrete nonlinear bounded homogeneous witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private lemma sq_sum_fin_two (x : EuclideanSpace ℝ (Fin 2)) : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma sq_sum_fin_two_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < x 0 ^ 2 + x 1 ^ 2 :=
  (sq_sum_fin_two x).symm ▸ sq_pos_of_pos (norm_pos_iff.mpr hx)

private lemma norm_single_zero_fin_two : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0

private lemma cubicRatio_nonzero_norm_le {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖(x 0 ^ 3 / (x 0 ^ 2 + x 1 ^ 2)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 * ‖x‖ := by
  have hden_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := sq_sum_fin_two_pos hx
  have hsq_le : x 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := le_add_of_nonneg_right (sq_nonneg (x 1))
  have hx0_le : |x 0| ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, ← sq_sum_fin_two]; exact hsq_le
  have hdiv_le : x 0 ^ 2 / (x 0 ^ 2 + x 1 ^ 2) ≤ 1 := (div_le_one hden_pos).mpr hsq_le
  have hpow : |x 0 ^ 3| = |x 0| * x 0 ^ 2 := by rw [abs_pow, pow_succ', sq_abs]
  simp only [norm_smul, Real.norm_eq_abs, norm_single_zero_fin_two, mul_one, one_mul,
    abs_div, abs_of_pos hden_pos, hpow, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)).trans (by simpa using hx0_le)

/-- Concrete nonlinear bounded degree-`1` homogeneous operator on `EuclideanSpace ℝ (Fin 2)`
sending `x` to `(x 0 ^ 3 / (x 0 ^ 2 + x 1 ^ 2)) • EuclideanSpace.single 0 1` for `x ≠ 0` and `0`
at `x = 0`. -/
noncomputable def cubicRatioMap :
    BoundedHomogeneousMap ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toHomogeneousMap :=
    { toFun := fun x ↦ by
        classical
        exact if x = 0 then 0 else (x 0 ^ 3 / (x 0 ^ 2 + x 1 ^ 2)) • EuclideanSpace.single 0 1
      map_smul' := fun r x ↦ by
        classical
        by_cases hr : r = 0
        · subst hr; simp
        · by_cases hx : x = 0
          · subst hx; simp
          · have hrx : r • x ≠ 0 := smul_ne_zero hr hx
            have hden : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := (sq_sum_fin_two_pos hx).ne'
            simp only [hrx, hx, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, smul_smul]
            congr 1; field_simp [hr, hden] }
  bound' := by
    classical
    refine ⟨1, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · simpa [hx] using cubicRatio_nonzero_norm_le hx

theorem cubicRatioMap_apply (x : EuclideanSpace ℝ (Fin 2)) [Decidable (x = 0)] :
    cubicRatioMap x =
      if x = 0 then 0 else (x 0 ^ 3 / (x 0 ^ 2 + x 1 ^ 2)) • EuclideanSpace.single 0 1 := by
  by_cases hx : x = 0 <;> simp [cubicRatioMap, hx]

/-- The nonlinear bounded homogeneous witness `cubicRatioMap` has operator norm `1`. -/
theorem norm_cubicRatioMap : ‖cubicRatioMap‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine cubicRatioMap.opNorm_le_bound zero_le_one fun x ↦ ?_
    classical
    rw [cubicRatioMap_apply]
    by_cases hx : x = 0
    · simp [hx]
    · simpa [hx] using cubicRatio_nonzero_norm_le hx
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := norm_single_zero_fin_two
    have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
    have heval : cubicRatioMap e₀ = e₀ := by
      classical rw [cubicRatioMap_apply]; simp [he₀_ne, e₀]
    have hle := cubicRatioMap.le_opNorm e₀
    rwa [heval, he₀_norm, mul_one] at hle

/-- The bounded homogeneous operator `cubicRatioMap` is not additive. -/
theorem not_additive_cubicRatioMap :
    ¬ ∀ x y : EuclideanSpace ℝ (Fin 2),
      cubicRatioMap (x + y) = cubicRatioMap x + cubicRatioMap y := by
  intro hadd
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 : (e₀ : Fin 2 → ℝ) 0 = 0 := by simp [h]
    simp [e₀] at h0
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h1 : (e₁ : Fin 2 → ℝ) 1 = 0 := by simp [h]
    simp [e₁] at h1
  have hsum_ne : e₀ + e₁ ≠ 0 := fun h ↦ by
    have h0 : ((e₀ + e₁ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ) 0 = 0 := by simp [h]
    simp [e₀, e₁] at h0
  have h_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hadd e₀ e₁)
  classical
  rw [PiLp.add_apply, cubicRatioMap_apply, cubicRatioMap_apply, cubicRatioMap_apply] at h_eq
  simp [hsum_ne, he₀_ne, he₁_ne, e₀, e₁] at h_eq

end Witness

end BoundedHomogeneousMap

end
