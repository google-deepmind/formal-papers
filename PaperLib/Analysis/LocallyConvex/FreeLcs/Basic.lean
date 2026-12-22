module

public import PaperLib.Topology.Algebra.Group.FreeTopological
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Free Locally Convex Spaces (Raikov's Construction) and Functionally Bounded Sets

This module constructs the canonical **free locally convex space**
`LocallyConvex.FreeLocallyConvexSpace 𝕜 X` over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
(`RCLike 𝕜`) together with its real specialization `FreeLocallyConvexSpace X` (denoted $L(X)$) on
an arbitrary topological space `X`, and develops **functionally bounded subsets**
(`TopologicalSpace.IsFunctionallyBounded`).

We establish the admissible-seminorm characterization and universal property for continuous maps
into locally convex spaces, functoriality, Hausdorffness and closed embedding of `X` for Tychonoff
(`T35Space`) spaces, Okunev's quotient-map lifting theorem (`isOpenMap_map`, `isQuotientMap_map`),
the canonical continuous homomorphism `toFreeLcs : FreeAbelianTopologicalGroup X →ₜ+
FreeLocallyConvexSpace X`, the augmentation hyperplane `zeroSubspace X` ($L_0(X)$) and
`FreeAbelianTopologicalGroup` augmentation subgroup `zeroAddSubgroup X`, identification of
free sums `FreeLocallyConvexSpace (Σ i, X i)` with `TauCeti.finalLocallyConvexTopology`, and
continuity of all seminorms on `FreeLocallyConvexSpace X` for discrete `X`.

## Main declarations

- `TopologicalSpace.IsFunctionallyBounded`, `TopologicalSpace.isFunctionallyBounded_def`,
  `TopologicalSpace.isFunctionallyBounded_iff`,
  `TopologicalSpace.isFunctionallyBounded_iff_forall_continuousMap_rclike`,
  `TopologicalSpace.isFunctionallyBounded_empty`, `TopologicalSpace.IsFunctionallyBounded.subset`,
  `TopologicalSpace.IsFunctionallyBounded.union`, `TopologicalSpace.IsFunctionallyBounded.image`,
  `TopologicalSpace.IsFunctionallyBounded.closure`, `Set.Finite.isFunctionallyBounded`,
  `IsCompact.isFunctionallyBounded`.
- `LocallyConvex.FreeLocallyConvexSpace`, `LocallyConvex.FreeLocallyConvexSpace.ofFinsupp`,
  `LocallyConvex.FreeLocallyConvexSpace.support`,
  `LocallyConvex.FreeLocallyConvexSpace.toFinsuppEquiv`,
  `LocallyConvex.FreeLocallyConvexSpace.of`,
  `LocallyConvex.FreeLocallyConvexSpace.IsAdmissibleSeminorm`,
  `LocallyConvex.FreeLocallyConvexSpace.seminormFamily`,
  `LocallyConvex.FreeLocallyConvexSpace.withSeminorms`,
  `LocallyConvex.FreeLocallyConvexSpace.topology_le_of_continuous_of`,
  `LocallyConvex.FreeLocallyConvexSpace.liftLinear`,
  `LocallyConvex.FreeLocallyConvexSpace.liftCLM`,
  `LocallyConvex.FreeLocallyConvexSpace.liftCLMEquiv`,
  `LocallyConvex.FreeLocallyConvexSpace.dualEquiv`,
  `LocallyConvex.FreeLocallyConvexSpace.instSeparatingDual`,
  `LocallyConvex.FreeLocallyConvexSpace.instT2Space`.
- `FreeLocallyConvexSpace`, `FreeLocallyConvexSpace.toFinsupp`, `FreeLocallyConvexSpace.of`,
  `FreeLocallyConvexSpace.of_injective`, `FreeLocallyConvexSpace.span_range_of`,
  `FreeLocallyConvexSpace.linearIndependent_of`, `FreeLocallyConvexSpace.evalFun`,
  `FreeLocallyConvexSpace.instTopologicalSpace`, `FreeLocallyConvexSpace.continuous_of`,
  `FreeLocallyConvexSpace.topologicalSpace_le`, `FreeLocallyConvexSpace.hom_ext`,
  `FreeLocallyConvexSpace.continuous_iff_continuous_comp_of`, `FreeLocallyConvexSpace.lift`,
  `FreeLocallyConvexSpace.liftEquiv`, `FreeLocallyConvexSpace.map`, `FreeLocallyConvexSpace.congr`.
- `FreeLocallyConvexSpace.instT2Space`, `FreeLocallyConvexSpace.isEmbedding_of`,
  `FreeLocallyConvexSpace.isClosedEmbedding_of`,
  `FreeLocallyConvexSpace.map_surjective_of_surjective`,
  `FreeLocallyConvexSpace.isOpenMap_map`, `FreeLocallyConvexSpace.isQuotientMap_map`.
- `FreeLocallyConvexSpace.toFreeLcs`, `FreeLocallyConvexSpace.toFreeLcs_injective`,
  `FreeLocallyConvexSpace.augmentation`, `FreeLocallyConvexSpace.zeroSubspace`,
  `FreeLocallyConvexSpace.isClosed_zeroSubspace`, `FreeLocallyConvexSpace.projZeroSubspace`,
  `FreeLocallyConvexSpace.equivZeroSubspaceProdReal`,
  `FreeLocallyConvexSpace.zeroSubspace_coe_eq_sum_sub`,
  `FreeAbelianTopologicalGroup.augmentation`, `FreeAbelianTopologicalGroup.zeroAddSubgroup`,
  `FreeAbelianTopologicalGroup.zeroAddSubgroup_coe_eq_sum_sub`,
  `FreeLocallyConvexSpace.toFreeLcsZero`.
- `FreeLocallyConvexSpace.topologicalSpace_sigma_eq_finalLocallyConvexTopology`,
  `FreeLocallyConvexSpace.continuous_seminorm_of_continuous_sub`,
  `FreeLocallyConvexSpace.continuous_seminorm_of_discreteTopology`,
  `FreeLocallyConvexSpace.t2Space_of_t2Space`,
  `FreeLocallyConvexSpace.not_t2Space_indiscrete_bool`.

## References

* Arkady Leiderman, Vladimir Uspenskij, *Is the free locally convex space $L(X)$ nuclear?*,
  arXiv:2106.13413 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v w

open Bornology Filter Set Topology
open scoped ComplexOrder unitInterval

/-! ### Functionally bounded sets -/

namespace TopologicalSpace

/-- A subset `s` of a topological space `X` is **functionally bounded** (or *bounded* in `X`)
if every continuous function `f : C(X, ℝ)` has bounded image `f '' s`. -/
@[expose]
def IsFunctionallyBounded {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∀ f : C(X, ℝ), Bornology.IsBounded (f '' s)

/-- Definitional unfolding of `TopologicalSpace.IsFunctionallyBounded`. -/
theorem isFunctionallyBounded_def {X : Type*} [TopologicalSpace X] (s : Set X) :
    IsFunctionallyBounded s = ∀ f : C(X, ℝ), Bornology.IsBounded (f '' s) := rfl

/-- Characterization of `TopologicalSpace.IsFunctionallyBounded`. -/
@[grind =]
theorem isFunctionallyBounded_iff {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsFunctionallyBounded s ↔ ∀ f : C(X, ℝ), Bornology.IsBounded (f '' s) := Iff.rfl

/-- Functional boundedness over `ℝ` is equivalent to functional boundedness against `C(X, 𝕜)`
for any `𝕜` with `[RCLike 𝕜]`. -/
theorem isFunctionallyBounded_iff_forall_continuousMap_rclike (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] {s : Set X} :
    IsFunctionallyBounded s ↔ ∀ f : C(X, 𝕜), Bornology.IsBounded (f '' s) := by
  constructor
  · intro hs f
    obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp
      (hs ⟨fun x ↦ RCLike.re (f x), RCLike.continuous_re.comp f.continuous⟩)
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp
      (hs ⟨fun x ↦ RCLike.im (f x), RCLike.continuous_im.comp f.continuous⟩)
    refine isBounded_iff_forall_norm_le.mpr ⟨M₁ + M₂, fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_⟩
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
      by_cases h0 : (RCLike.I : 𝕜) = 0; · simp [h0]
      · rw [RCLike.norm_I_of_ne_zero h0]
    have hre : |RCLike.re (f x)| ≤ M₁ := by simpa using hM₁ _ (mem_image_of_mem _ hx)
    have him : |RCLike.im (f x)| ≤ M₂ := by simpa using hM₂ _ (mem_image_of_mem _ hx)
    calc ‖f x‖ = ‖(RCLike.re (f x) : 𝕜) + (RCLike.im (f x) : 𝕜) * RCLike.I‖ := by
          rw [RCLike.re_add_im]
      _ ≤ ‖(RCLike.re (f x) : 𝕜)‖ + ‖(RCLike.im (f x) : 𝕜)‖ * ‖(RCLike.I : 𝕜)‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ |RCLike.re (f x)| + |RCLike.im (f x)| * 1 := by
          rw [RCLike.norm_ofReal, RCLike.norm_ofReal]; gcongr
      _ ≤ M₁ + M₂ := by linarith
  · intro hs f
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
      (hs ⟨fun x ↦ (f x : 𝕜), RCLike.continuous_ofReal.comp f.continuous⟩)
    refine isBounded_iff_forall_norm_le.mpr ⟨M, fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_⟩
    simpa [Real.norm_eq_abs] using hM _ (mem_image_of_mem _ hx)

/-- The empty set is functionally bounded. -/
@[simp]
theorem isFunctionallyBounded_empty {X : Type*} [TopologicalSpace X] :
    IsFunctionallyBounded (∅ : Set X) := fun _ ↦ by simp

/-- Every subset of a functionally bounded set is functionally bounded. -/
theorem IsFunctionallyBounded.subset {X : Type*} [TopologicalSpace X] {s t : Set X}
    (ht : IsFunctionallyBounded t) (hst : s ⊆ t) : IsFunctionallyBounded s :=
  fun f ↦ (ht f).subset (Set.image_mono hst)

/-- The union of two functionally bounded sets is functionally bounded. -/
theorem IsFunctionallyBounded.union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsFunctionallyBounded s) (ht : IsFunctionallyBounded t) :
    IsFunctionallyBounded (s ∪ t) := fun f ↦ by
  rw [Set.image_union]; exact (hs f).union (ht f)

/-- The continuous image of a functionally bounded set is functionally bounded. -/
theorem IsFunctionallyBounded.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} (hs : IsFunctionallyBounded s) {g : X → Y} (hg : Continuous g) :
    IsFunctionallyBounded (g '' s) := fun f ↦ by
  rw [← Set.image_comp]; exact hs (f.comp ⟨g, hg⟩)

/-- The closure of a functionally bounded set is functionally bounded. -/
theorem IsFunctionallyBounded.closure {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsFunctionallyBounded s) : IsFunctionallyBounded (closure s) := fun f ↦
  (hs f).closure.subset (image_closure_subset_closure_image f.continuous)

end TopologicalSpace

/-- Every finite set is functionally bounded. -/
theorem Set.Finite.isFunctionallyBounded {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : s.Finite) : TopologicalSpace.IsFunctionallyBounded s := fun f ↦
  (hs.image f).isBounded

/-- Every compact subset of a topological space is functionally bounded. -/
theorem IsCompact.isFunctionallyBounded {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) : TopologicalSpace.IsFunctionallyBounded s := fun f ↦
  (hs.image f.continuous).isBounded

/-! ### Canonical `𝕜`-parameterized free locally convex space -/

namespace LocallyConvex

/-- The free locally convex vector space $L(X)$ over $\mathbb{K}$ on a topological space $X$,
wrapping finitely supported functions `X →₀ 𝕜`. -/
@[ext]
structure FreeLocallyConvexSpace (𝕜 X : Type*) [Zero 𝕜] where
  /-- The underlying finitely supported function `X →₀ 𝕜`. -/
  toFinsupp : X →₀ 𝕜

namespace FreeLocallyConvexSpace

section Algebraic

variable {𝕜 X R R₁ R₂ : Type*}

/-- Wrap a finitely supported function `X →₀ 𝕜` as an element of
`LocallyConvex.FreeLocallyConvexSpace 𝕜 X`. -/
@[expose] def ofFinsupp [Zero 𝕜] (μ : X →₀ 𝕜) : FreeLocallyConvexSpace 𝕜 X := ⟨μ⟩
theorem ofFinsupp_def [Zero 𝕜] (μ : X →₀ 𝕜) : ofFinsupp μ = ⟨μ⟩ := rfl
@[simp, grind =] theorem toFinsupp_ofFinsupp [Zero 𝕜] (μ : X →₀ 𝕜) :
    (ofFinsupp μ).toFinsupp = μ := rfl
@[simp, grind =] theorem ofFinsupp_toFinsupp [Zero 𝕜] (μ : FreeLocallyConvexSpace 𝕜 X) :
    ofFinsupp μ.toFinsupp = μ := rfl
theorem toFinsupp_injective [Zero 𝕜] :
    Function.Injective (toFinsupp : FreeLocallyConvexSpace 𝕜 X → (X →₀ 𝕜)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- The finite support of an element `μ : LocallyConvex.FreeLocallyConvexSpace 𝕜 X`. -/
@[expose] def support [Zero 𝕜] (μ : FreeLocallyConvexSpace 𝕜 X) : Finset X := μ.toFinsupp.support
theorem support_def [Zero 𝕜] (μ : FreeLocallyConvexSpace 𝕜 X) :
    μ.support = μ.toFinsupp.support := rfl
@[simp, grind =] theorem mem_support_iff [Zero 𝕜] {μ : FreeLocallyConvexSpace 𝕜 X} {x : X} :
    x ∈ μ.support ↔ μ.toFinsupp x ≠ 0 := Finsupp.mem_support_iff

instance instZero [Zero 𝕜] : Zero (FreeLocallyConvexSpace 𝕜 X) := ⟨⟨0⟩⟩
instance instInhabited [Zero 𝕜] : Inhabited (FreeLocallyConvexSpace 𝕜 X) := ⟨0⟩
@[simp] theorem toFinsupp_zero [Zero 𝕜] : (0 : FreeLocallyConvexSpace 𝕜 X).toFinsupp = 0 := rfl
instance instAdd [AddZeroClass 𝕜] : Add (FreeLocallyConvexSpace 𝕜 X) :=
  ⟨fun μ ν ↦ ⟨μ.toFinsupp + ν.toFinsupp⟩⟩
@[simp] theorem toFinsupp_add [AddZeroClass 𝕜] (μ ν : FreeLocallyConvexSpace 𝕜 X) :
    (μ + ν).toFinsupp = μ.toFinsupp + ν.toFinsupp := rfl
instance instNeg [AddGroup 𝕜] : Neg (FreeLocallyConvexSpace 𝕜 X) :=
  ⟨fun μ ↦ ⟨-μ.toFinsupp⟩⟩
@[simp] theorem toFinsupp_neg [AddGroup 𝕜] (μ : FreeLocallyConvexSpace 𝕜 X) :
    (-μ).toFinsupp = -μ.toFinsupp := rfl
instance instSub [AddGroup 𝕜] : Sub (FreeLocallyConvexSpace 𝕜 X) :=
  ⟨fun μ ν ↦ ⟨μ.toFinsupp - ν.toFinsupp⟩⟩
@[simp] theorem toFinsupp_sub [AddGroup 𝕜] (μ ν : FreeLocallyConvexSpace 𝕜 X) :
    (μ - ν).toFinsupp = μ.toFinsupp - ν.toFinsupp := rfl
instance instSMul [Zero 𝕜] [SMulZeroClass R 𝕜] : SMul R (FreeLocallyConvexSpace 𝕜 X) :=
  ⟨fun r μ ↦ ⟨r • μ.toFinsupp⟩⟩
@[simp] theorem toFinsupp_smul [Zero 𝕜] [SMulZeroClass R 𝕜] (r : R)
    (μ : FreeLocallyConvexSpace 𝕜 X) : (r • μ).toFinsupp = r • μ.toFinsupp := rfl
instance instAddCommMonoid [AddCommMonoid 𝕜] :
    AddCommMonoid (FreeLocallyConvexSpace 𝕜 X) :=
  fast_instance% toFinsupp_injective.addCommMonoid toFinsupp toFinsupp_zero toFinsupp_add
    (fun _ _ ↦ rfl)
instance instAddCommGroup [AddCommGroup 𝕜] : AddCommGroup (FreeLocallyConvexSpace 𝕜 X) :=
  fast_instance% toFinsupp_injective.addCommGroup toFinsupp toFinsupp_zero toFinsupp_add
    toFinsupp_neg toFinsupp_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule [Semiring R] [AddCommMonoid 𝕜] [Module R 𝕜] :
    Module R (FreeLocallyConvexSpace 𝕜 X) :=
  fast_instance% toFinsupp_injective.module R
    { toFun := toFinsupp, map_zero' := toFinsupp_zero, map_add' := fun _ _ ↦ rfl }
    toFinsupp_smul
instance instIsScalarTower [Zero 𝕜] [SMul R₁ R₂] [SMulZeroClass R₁ 𝕜]
    [SMulZeroClass R₂ 𝕜] [IsScalarTower R₁ R₂ 𝕜] :
    IsScalarTower R₁ R₂ (FreeLocallyConvexSpace 𝕜 X) where
  smul_assoc r₁ r₂ μ := toFinsupp_injective (smul_assoc r₁ r₂ μ.toFinsupp)
instance instUnique [Zero 𝕜] [IsEmpty X] : Unique (FreeLocallyConvexSpace 𝕜 X) :=
  Equiv.unique ⟨toFinsupp, ofFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instFunLike [Zero 𝕜] : FunLike (FreeLocallyConvexSpace 𝕜 X) X 𝕜 where
  coe μ := μ.toFinsupp
  coe_injective _ _ h := toFinsupp_injective (DFunLike.coe_injective h)

/-- Canonical `𝕜`-linear equivalence identifying `LocallyConvex.FreeLocallyConvexSpace 𝕜 X` with
`X →₀ 𝕜`. -/
@[expose] def toFinsuppEquiv [Semiring 𝕜] : FreeLocallyConvexSpace 𝕜 X ≃ₗ[𝕜] (X →₀ 𝕜) where
  toFun := toFinsupp; invFun := ofFinsupp; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem toFinsuppEquiv_apply [Semiring 𝕜] (μ : FreeLocallyConvexSpace 𝕜 X) :
    toFinsuppEquiv μ = μ.toFinsupp := rfl
@[simp, grind =] theorem toFinsuppEquiv_symm_apply [Semiring 𝕜] (μ : X →₀ 𝕜) :
    (toFinsuppEquiv (𝕜 := 𝕜) (X := X)).symm μ = ofFinsupp μ := rfl

/-- The canonical Dirac inclusion `δ : X → LocallyConvex.FreeLocallyConvexSpace 𝕜 X`. -/
@[expose] def of [Semiring 𝕜] (x : X) : FreeLocallyConvexSpace 𝕜 X :=
  ofFinsupp (Finsupp.single x (1 : 𝕜))
theorem of_def [Semiring 𝕜] (x : X) :
    of (𝕜 := 𝕜) x = ofFinsupp (Finsupp.single x (1 : 𝕜)) := rfl
@[simp, grind =] theorem toFinsupp_of [Semiring 𝕜] (x : X) :
    (of (𝕜 := 𝕜) x).toFinsupp = Finsupp.single x (1 : 𝕜) := rfl
/-- The Dirac map `of : X → LocallyConvex.FreeLocallyConvexSpace 𝕜 X` is injective whenever `𝕜` is
nontrivial. -/
theorem of_injective [Semiring 𝕜] [Nontrivial 𝕜] :
    Function.Injective (of (𝕜 := 𝕜) (X := X)) := fun _ _ h ↦
  Finsupp.single_left_injective one_ne_zero (congrArg toFinsupp h)
instance instNontrivial [Semiring 𝕜] [Nontrivial 𝕜] [Nonempty X] :
    Nontrivial (FreeLocallyConvexSpace 𝕜 X) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨0, of x, fun h ↦ one_ne_zero (α := 𝕜) (by simpa using congr_arg (fun μ ↦ μ.toFinsupp x) h.symm)⟩

/-- Every element `μ : LocallyConvex.FreeLocallyConvexSpace 𝕜 X` decomposes as
`∑ x ∈ μ.support, μ.toFinsupp x • of x`. -/
theorem sum_support_smul_of [Semiring 𝕜] (μ : FreeLocallyConvexSpace 𝕜 X) :
    (∑ x ∈ μ.support, μ.toFinsupp x • of x) = μ := by
  apply toFinsupp_injective; simp only [support_def]
  have hlin : (∑ x ∈ μ.toFinsupp.support, (μ.toFinsupp x • of x)).toFinsupp =
      ∑ x ∈ μ.toFinsupp.support, μ.toFinsupp x • Finsupp.single x (1 : 𝕜) := by
    change toFinsuppEquiv (∑ x ∈ μ.toFinsupp.support, μ.toFinsupp x • of x) = _
    rw [map_sum]; rfl
  rw [hlin]; simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single μ.toFinsupp

/-- Induction principle on `LocallyConvex.FreeLocallyConvexSpace 𝕜 X` by finite linear
combinations of `of x`. -/
@[elab_as_elim] theorem induction [Semiring 𝕜] {P : FreeLocallyConvexSpace 𝕜 X → Prop}
    (zero : P 0) (of : ∀ x, P (of x)) (add : ∀ μ ν, P μ → P ν → P (μ + ν))
    (smul : ∀ (c : 𝕜) μ, P μ → P (c • μ)) (μ : FreeLocallyConvexSpace 𝕜 X) : P μ := by
  rw [← sum_support_smul_of μ]; classical
  exact Finset.sum_induction _ P add zero fun x _ ↦ smul _ _ (of x)

end Algebraic

section Topology

variable {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]

private lemma locallyConvexSpace_of_real {E : Type*} [AddCommMonoid E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [LocallyConvexSpace ℝ E] : LocallyConvexSpace 𝕜 E :=
  (locallyConvexSpace_iff_exists_convex_subset 𝕜 E).mpr fun x U hU ↦
    let ⟨S, hS, hSc, hSU⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ E).mp inferInstance x U hU
    ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSU⟩

/-- A $\mathbb{K}$-seminorm $p$ on `X →₀ 𝕜` is *admissible* if $x \mapsto \delta_x$ is
$p$-continuous on $X$, i.e. $p(\delta_x - \delta_{x_0}) \to 0$ as $x \to x_0$. -/
@[expose]
def IsAdmissibleSeminorm (p : Seminorm 𝕜 (X →₀ 𝕜)) : Prop :=
  ∀ x₀ : X, Tendsto (fun x ↦ p (Finsupp.single x (1 : 𝕜) - Finsupp.single x₀ (1 : 𝕜))) (𝓝 x₀) (𝓝 0)
theorem isAdmissibleSeminorm_def (p : Seminorm 𝕜 (X →₀ 𝕜)) :
    IsAdmissibleSeminorm p =
      (∀ x₀ : X, Tendsto (fun x ↦ p (Finsupp.single x (1 : 𝕜) - Finsupp.single x₀ (1 : 𝕜)))
        (𝓝 x₀) (𝓝 0)) := rfl
@[simp, grind =] theorem isAdmissibleSeminorm_iff {p : Seminorm 𝕜 (X →₀ 𝕜)} :
    IsAdmissibleSeminorm p ↔
      ∀ x₀ : X, Tendsto (fun x ↦ p (Finsupp.single x (1 : 𝕜) - Finsupp.single x₀ (1 : 𝕜)))
        (𝓝 x₀) (𝓝 0) := Iff.rfl

/-- `IsAdmissibleSeminorm p` is equivalent to continuity of `x ↦ Finsupp.single x 1` into `X →₀ 𝕜`
endowed with the seminorm topology of `p`. -/
theorem isAdmissibleSeminorm_iff_continuous (p : Seminorm 𝕜 (X →₀ 𝕜)) :
    IsAdmissibleSeminorm p ↔
      @Continuous X (X →₀ 𝕜) _ p.toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
        (fun x ↦ Finsupp.single x (1 : 𝕜)) := by
  let _ : SeminormedAddCommGroup (X →₀ 𝕜) := p.toSeminormedAddCommGroup
  rw [continuous_iff_continuousAt]; refine forall_congr' fun x₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero (f := fun x ↦ Finsupp.single x (1 : 𝕜))]
  simp_rw [dist_eq_norm]; rfl

/-- Every admissible seminorm $p$ satisfies continuity of $x \mapsto p(\delta_x)$ on $X$. -/
theorem IsAdmissibleSeminorm.continuous_apply_single {p : Seminorm 𝕜 (X →₀ 𝕜)}
    (hp : IsAdmissibleSeminorm p) : Continuous (fun x : X ↦ p (Finsupp.single x (1 : 𝕜))) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(hp x₀).eventually (Metric.ball_mem_nhds 0 hε)] with x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg p _)] at hx
  have h1 := map_add_le_add p (Finsupp.single x 1 - Finsupp.single x₀ 1) (Finsupp.single x₀ 1)
  rw [sub_add_cancel] at h1
  have h2 := map_add_le_add p (Finsupp.single x₀ 1 - Finsupp.single x 1) (Finsupp.single x 1)
  rw [sub_add_cancel, map_sub_rev] at h2
  rw [Real.dist_eq]; exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

variable (𝕜 X) in
/-- The family of all admissible $\mathbb{K}$-seminorms on
`LocallyConvex.FreeLocallyConvexSpace 𝕜 X`. -/
@[expose] def seminormFamily :
    SeminormFamily 𝕜 (FreeLocallyConvexSpace 𝕜 X)
      { p : Seminorm 𝕜 (X →₀ 𝕜) // IsAdmissibleSeminorm p } :=
  fun p ↦ p.val.comp toFinsuppEquiv.toLinearMap
@[simp, grind =] theorem seminormFamily_apply
    (p : { p : Seminorm 𝕜 (X →₀ 𝕜) // IsAdmissibleSeminorm p }) (μ : FreeLocallyConvexSpace 𝕜 X) :
    seminormFamily 𝕜 X p μ = p.val μ.toFinsupp := rfl

/-- The free locally convex topology on `LocallyConvex.FreeLocallyConvexSpace 𝕜 X`. -/
instance instTopologicalSpace : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X) :=
  (seminormFamily 𝕜 X).moduleFilterBasis.topology
/-- `LocallyConvex.FreeLocallyConvexSpace 𝕜 X` is a topological additive group. -/
instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (FreeLocallyConvexSpace 𝕜 X) :=
  (seminormFamily 𝕜 X).addGroupFilterBasis.isTopologicalAddGroup
/-- Scalar multiplication by `𝕜` is continuous on `LocallyConvex.FreeLocallyConvexSpace 𝕜 X`. -/
instance instContinuousSMul : ContinuousSMul 𝕜 (FreeLocallyConvexSpace 𝕜 X) :=
  (seminormFamily 𝕜 X).moduleFilterBasis.continuousSMul
/-- Scalar multiplication by `ℝ` is continuous on `LocallyConvex.FreeLocallyConvexSpace 𝕜 X`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (FreeLocallyConvexSpace 𝕜 X) :=
  IsScalarTower.continuousSMul 𝕜
/-- The topology of `LocallyConvex.FreeLocallyConvexSpace 𝕜 X` is induced by
`seminormFamily 𝕜 X`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 X) := ⟨rfl⟩
/-- `LocallyConvex.FreeLocallyConvexSpace 𝕜 X` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (FreeLocallyConvexSpace 𝕜 X) :=
  (withSeminorms (𝕜 := 𝕜) (X := X)).toLocallyConvexSpace
/-- `LocallyConvex.FreeLocallyConvexSpace 𝕜 X` is polynormable over `ℝ`. -/
instance instPolynormableSpace : PolynormableSpace ℝ (FreeLocallyConvexSpace 𝕜 X) :=
  LocallyConvexSpace.toPolynormableSpace

/-- The canonical Dirac map `of : X → LocallyConvex.FreeLocallyConvexSpace 𝕜 X` is continuous. -/
@[continuity, fun_prop] theorem continuous_of : Continuous (of (𝕜 := 𝕜) (X := X)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, (withSeminorms (𝕜 := 𝕜) (X := X)).tendsto_nhds]
  intro p ε hε
  filter_upwards [(p.property x₀).eventually (Iio_mem_nhds hε)] with x hx; simpa using hx

private lemma tendsto_seminorm_sub_of_continuous {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (τ : TopologicalSpace V) (hadd : @IsTopologicalAddGroup V τ _) (g : X → V)
    (hg : @Continuous X V _ τ g) (q : Seminorm 𝕜 V) (hq : @Continuous V ℝ τ _ q) (x₀ : X) :
    Tendsto (fun x ↦ q (g x - g x₀)) (𝓝 x₀) (𝓝 0) := by
  let _ := τ; let _ := hadd
  have hcomp : Continuous (fun x : X ↦ q (g x - g x₀)) := hq.comp (hg.sub continuous_const)
  simpa [map_sub] using (hcomp.continuousAt (x := x₀)).tendsto

private lemma exists_continuous_seminorm_ball_of_isOpen {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V] (τ : TopologicalSpace V)
    (hadd : @IsTopologicalAddGroup V τ _) (hsmul : @ContinuousSMul 𝕜 V _ _ τ)
    (hlc : @LocallyConvexSpace ℝ V _ _ _ _ τ) {U : Set V} (hUo : @IsOpen V τ U) (μ₀ : V)
    (hμ₀ : μ₀ ∈ U) :
    ∃ p : Seminorm 𝕜 V, ∃ r > 0, @Continuous V ℝ τ _ p ∧ {μ | p (μ - μ₀) < r} ⊆ U := by
  let _ := τ; let _ := hadd; let _ := hsmul; let _ := hlc
  have : ContinuousSMul ℝ V := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 V := locallyConvexSpace_of_real
  have hws := with_gaugeSeminormFamily (𝕜 := 𝕜) (E := V)
  have hV : (fun μ ↦ μ + μ₀) ⁻¹' U ∈ 𝓝 (0 : V) :=
    ((continuous_add_const μ₀).isOpen_preimage U hUo).mem_nhds (by simpa using hμ₀)
  obtain ⟨s, r, hr, hsub⟩ := (hws.mem_nhds_iff 0 _).mp hV
  refine ⟨s.sup (gaugeSeminormFamily 𝕜 V), r, hr,
    Finset.sup_induction (p := fun p : Seminorm 𝕜 V ↦ Continuous ⇑p) continuous_const
      (fun _ ha _ hb ↦ Continuous.max ha hb) fun i _ ↦ hws.continuous_seminorm i, fun μ hμ ↦ ?_⟩
  have hmem : μ - μ₀ + μ₀ ∈ U := hsub (by simpa [Seminorm.mem_ball_zero] using hμ)
  rwa [sub_add_cancel] at hmem

/-- The free locally convex topology is finer than every locally convex `𝕜`-topology on
`LocallyConvex.FreeLocallyConvexSpace 𝕜 X` making `of` continuous. -/
theorem topology_le_of_continuous_of {τ : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X)}
    (hadd : @IsTopologicalAddGroup (FreeLocallyConvexSpace 𝕜 X) τ _)
    (hsmul : @ContinuousSMul 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ τ)
    (hlc : @LocallyConvexSpace ℝ (FreeLocallyConvexSpace 𝕜 X) _ _ _ _ τ)
    (hof : @Continuous X (FreeLocallyConvexSpace 𝕜 X) _ τ (of (𝕜 := 𝕜) (X := X))) :
    (instTopologicalSpace : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X)) ≤ τ := by
  rw [TopologicalSpace.le_def]; intro U hUo
  rw [@isOpen_iff_mem_nhds _ instTopologicalSpace]; intro μ₀ hμ₀
  obtain ⟨q, r, hr, hq, hqU⟩ :=
    exists_continuous_seminorm_ball_of_isOpen (𝕜 := 𝕜) τ hadd hsmul hlc hUo μ₀ hμ₀
  have hp_adm : IsAdmissibleSeminorm (q.comp toFinsuppEquiv.symm.toLinearMap) := fun x₀ ↦ by
    have hsub_eq : ∀ x, of (𝕜 := 𝕜) x - of x₀ =
        ofFinsupp (Finsupp.single x 1 - Finsupp.single x₀ 1) :=
      fun x ↦ toFinsupp_injective (by simp)
    simpa [hsub_eq] using
      tendsto_seminorm_sub_of_continuous (𝕜 := 𝕜) τ hadd (of (𝕜 := 𝕜)) hof q hq x₀
  clear hq hof hlc hsmul hadd hUo τ
  have hcont : Continuous (fun μ ↦ q (μ - μ₀)) :=
    ((withSeminorms (𝕜 := 𝕜) (X := X)).continuous_seminorm ⟨_, hp_adm⟩).comp
      (continuous_id.sub continuous_const)
  exact mem_of_superset (hcont.continuousAt.preimage_mem_nhds
    (isOpen_Iio.mem_nhds (by simpa using hr))) hqU

omit [TopologicalSpace X] in
/-- Algebraic linear extension of `f : X → E` to
`LocallyConvex.FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] E`. -/
@[expose] def liftLinear {E : Type*} [AddCommGroup E] [Module 𝕜 E] (f : X → E) :
    FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] E :=
  (Finsupp.linearCombination 𝕜 f).comp toFinsuppEquiv.toLinearMap
omit [TopologicalSpace X] in
theorem liftLinear_apply {E : Type*} [AddCommGroup E] [Module 𝕜 E] (f : X → E)
    (μ : FreeLocallyConvexSpace 𝕜 X) :
    liftLinear (𝕜 := 𝕜) f μ = Finsupp.linearCombination 𝕜 f μ.toFinsupp := rfl
omit [TopologicalSpace X] in
@[simp, grind =] theorem liftLinear_of {E : Type*} [AddCommGroup E] [Module 𝕜 E] (f : X → E)
    (x : X) : liftLinear (𝕜 := 𝕜) f (of x) = f x := by simp [liftLinear]

section UniversalProperty

variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

/-- **Universal Property of `LocallyConvex.FreeLocallyConvexSpace`**: every continuous map
`f : C(X, E)` into a locally convex `𝕜`-TVS `E` extends uniquely to a continuous `𝕜`-linear map
`liftCLM f : FreeLocallyConvexSpace 𝕜 X →L[𝕜] E` satisfying `liftCLM f (of x) = f x`. -/
@[expose] def liftCLM (f : C(X, E)) : FreeLocallyConvexSpace 𝕜 X →L[𝕜] E where
  toLinearMap := liftLinear f
  cont := by
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    have : LocallyConvexSpace 𝕜 E := locallyConvexSpace_of_real
    have hws := with_gaugeSeminormFamily (𝕜 := 𝕜) (E := E)
    refine WithSeminorms.continuous_of_continuous_comp hws (liftLinear (𝕜 := 𝕜) f) fun s ↦ ?_
    refine (withSeminorms (𝕜 := 𝕜) (X := X)).continuous_seminorm
      ⟨(gaugeSeminormFamily 𝕜 E s).comp (Finsupp.linearCombination 𝕜 f), fun x₀ ↦ ?_⟩
    have hcomp : Continuous (fun x : X ↦ gaugeSeminormFamily 𝕜 E s (f x - f x₀)) :=
      (hws.continuous_seminorm s).comp (f.continuous.sub continuous_const)
    simpa [map_sub] using (hcomp.continuousAt (x := x₀)).tendsto
theorem liftCLM_apply (f : C(X, E)) (μ : FreeLocallyConvexSpace 𝕜 X) :
    liftCLM (𝕜 := 𝕜) f μ = Finsupp.linearCombination 𝕜 f μ.toFinsupp := rfl
@[simp, grind =] theorem liftCLM_of (f : C(X, E)) (x : X) :
    liftCLM (𝕜 := 𝕜) f (of x) = f x := liftLinear_of f x
theorem liftCLM_unique (f : C(X, E)) (T : FreeLocallyConvexSpace 𝕜 X →L[𝕜] E)
    (hT : ∀ x : X, T (of x) = f x) : T = liftCLM (𝕜 := 𝕜) f := by
  ext μ; induction μ using FreeLocallyConvexSpace.induction with
  | zero => simp
  | of x => simp [hT x]
  | add μ ν hμ hν => simp [map_add, hμ, hν]
  | smul c μ hμ => simp [map_smul, hμ]

variable (𝕜 X E) in
/-- The universal property of `LocallyConvex.FreeLocallyConvexSpace 𝕜 X` as a `𝕜`-linear
isomorphism `C(X, E) ≃ₗ[𝕜] (FreeLocallyConvexSpace 𝕜 X →L[𝕜] E)`. -/
@[expose] def liftCLMEquiv : C(X, E) ≃ₗ[𝕜] (FreeLocallyConvexSpace 𝕜 X →L[𝕜] E) where
  toFun := liftCLM; invFun T := ⟨fun x ↦ T (of x), T.continuous.comp continuous_of⟩
  left_inv f := by ext x; simp
  right_inv T := (liftCLM_unique _ T fun _ ↦ rfl).symm
  map_add' f g := by ext μ; simp only [liftCLM_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, FunLike.coe_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext μ; simp only [liftCLM_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, FunLike.coe_smul, Pi.smul_apply, smul_apply,
    Finset.smul_sum, smul_comm _ c, RingHom.id_apply]
@[simp, grind =] theorem liftCLMEquiv_apply (f : C(X, E)) :
    liftCLMEquiv 𝕜 X E f = liftCLM f := rfl
@[simp, grind =] theorem liftCLMEquiv_symm_apply (T : FreeLocallyConvexSpace 𝕜 X →L[𝕜] E)
    (x : X) : (liftCLMEquiv 𝕜 X E).symm T x = T (of x) := rfl

end UniversalProperty

variable (𝕜 X) in
/-- Canonical `𝕜`-linear isomorphism identifying `C(X, 𝕜)` with `StrongDual 𝕜 (L(X))`. -/
@[expose] def dualEquiv : C(X, 𝕜) ≃ₗ[𝕜] StrongDual 𝕜 (FreeLocallyConvexSpace 𝕜 X) :=
  liftCLMEquiv 𝕜 X 𝕜
@[simp, grind =] theorem dualEquiv_apply (f : C(X, 𝕜)) (μ : FreeLocallyConvexSpace 𝕜 X) :
    dualEquiv 𝕜 X f μ = Finsupp.linearCombination 𝕜 f μ.toFinsupp := rfl
@[simp, grind =] theorem dualEquiv_symm_apply (φ : StrongDual 𝕜 (FreeLocallyConvexSpace 𝕜 X))
    (x : X) : (dualEquiv 𝕜 X).symm φ x = φ (of x) := rfl

private lemma exists_continuousMap_eq_one_eqOn_zero [CompletelyRegularSpace X] (K : Set X)
    (hK : IsClosed K) (x₀ : X) (hx₀ : x₀ ∉ K) : ∃ f : C(X, 𝕜), f x₀ = 1 ∧ EqOn f 0 K := by
  obtain ⟨h, hc, hx0, hhK⟩ := CompletelyRegularSpace.completely_regular x₀ K hK hx₀
  refine ⟨⟨fun x ↦ ((1 - (h x : ℝ) : ℝ) : 𝕜), RCLike.continuous_ofReal.comp
    (continuous_const.sub (continuous_subtypeVal.comp hc))⟩, by simp [hx0], fun x hx ↦ ?_⟩
  simp [congrArg Subtype.val (hhK hx)]

/-- For a Tychonoff space `X`, `LocallyConvex.FreeLocallyConvexSpace 𝕜 X` has separating dual. -/
instance instSeparatingDual [T35Space X] : SeparatingDual 𝕜 (FreeLocallyConvexSpace 𝕜 X) where
  exists_ne_zero' μ hμ := by
    classical
    obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr fun h ↦ hμ (toFinsupp_injective h)
    let K : Set X := ((μ.support.erase x₀ : Finset X) : Set X)
    obtain ⟨f, hf1, hf0⟩ := exists_continuousMap_eq_one_eqOn_zero (𝕜 := 𝕜) K
      (Finset.finite_toSet _).isClosed x₀ (by simp [K])
    refine ⟨dualEquiv 𝕜 X f, ?_⟩
    rw [dualEquiv_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single x₀
      (fun x hx hne ↦ by simp [hf0 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hx⟩))])
      (fun h ↦ absurd hx₀ h), hf1, smul_eq_mul, mul_one]
    exact Finsupp.mem_support_iff.mp hx₀

/-- For a Tychonoff space `X`, `LocallyConvex.FreeLocallyConvexSpace 𝕜 X` is Hausdorff
(`T2Space`). -/
instance instT2Space [T35Space X] : T2Space (FreeLocallyConvexSpace 𝕜 X) :=
  SeparatingDual.t2Space (R := 𝕜)

end Topology

end FreeLocallyConvexSpace

end LocallyConvex

/-! ### Real specialization `FreeLocallyConvexSpace X` -/

/-- The **free locally convex space** on a topological space `X`: the specialization
`LocallyConvex.FreeLocallyConvexSpace ℝ X` over `ℝ` with the finest locally convex real vector
space topology making the canonical insertion `of : X → FreeLocallyConvexSpace X` continuous. -/
@[nolint unusedArguments]
abbrev FreeLocallyConvexSpace (X : Type u) [TopologicalSpace X] : Type u :=
  LocallyConvex.FreeLocallyConvexSpace ℝ X

namespace FreeLocallyConvexSpace

section Algebraic

variable {X : Type u} [TopologicalSpace X]

/-- Additive commutative group structure on `FreeLocallyConvexSpace X`, inherited from `X →₀ ℝ`. -/
@[expose, instance_reducible] def instAddCommGroup : AddCommGroup (FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.instAddCommGroup
/-- Real vector space structure on `FreeLocallyConvexSpace X`, inherited from `X →₀ ℝ`. -/
@[expose, instance_reducible] def instModule : Module ℝ (FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.instModule
/-- Default inhabited instance on `FreeLocallyConvexSpace X`. -/
@[expose, instance_reducible] def instInhabited : Inhabited (FreeLocallyConvexSpace X) := ⟨0⟩
/-- Canonical `ℝ`-linear isomorphism between `FreeLocallyConvexSpace X` and `X →₀ ℝ`. -/
@[expose] def toFinsupp : FreeLocallyConvexSpace X ≃ₗ[ℝ] (X →₀ ℝ) :=
  LocallyConvex.FreeLocallyConvexSpace.toFinsuppEquiv
/-- The canonical insertion of basis generators `X → FreeLocallyConvexSpace X`. -/
@[expose] def of (x : X) : FreeLocallyConvexSpace X :=
  LocallyConvex.FreeLocallyConvexSpace.of x
@[simp, grind =] theorem toFinsupp_of (x : X) : toFinsupp (of x) = Finsupp.single x 1 := rfl
@[simp, grind =] theorem toFinsupp_symm_single (x : X) (c : ℝ) :
    toFinsupp.symm (Finsupp.single x c) = c • of x := by
  apply toFinsupp.injective; simp
/-- The canonical insertion `of : X → FreeLocallyConvexSpace X` is injective. -/
theorem of_injective : Function.Injective (of : X → FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.of_injective
@[simp] theorem of_ne_zero (x : X) : of x ≠ 0 := fun h ↦
  one_ne_zero (α := ℝ) (by simpa using congr_arg (fun μ ↦ toFinsupp μ x) h)
@[simp] theorem zero_ne_of (x : X) : (0 : FreeLocallyConvexSpace X) ≠ of x := (of_ne_zero x).symm
/-- `FreeLocallyConvexSpace X` is nontrivial whenever `X` is nonempty. -/
theorem instNontrivial [Nonempty X] : Nontrivial (FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.instNontrivial
/-- `FreeLocallyConvexSpace X` is trivial when `X` is empty. -/
@[expose, instance_reducible] def instUnique [IsEmpty X] : Unique (FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.instUnique

/-- Expansion of any element of `FreeLocallyConvexSpace X` as a finite linear combination over its
support. -/
theorem eq_sum_of (w : FreeLocallyConvexSpace X) :
    w = ∑ x ∈ (toFinsupp w).support, (toFinsupp w x) • of x :=
  (LocallyConvex.FreeLocallyConvexSpace.sum_support_smul_of w).symm

/-- The linear span of `Set.range of` is all of `FreeLocallyConvexSpace X`. -/
theorem span_range_of :
    Submodule.span ℝ (Set.range (of : X → FreeLocallyConvexSpace X)) = ⊤ := by
  refine eq_top_iff.mpr fun w _ ↦ ?_; rw [eq_sum_of w]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

private lemma linearCombination_of_eq_toFinsupp_symm (l : X →₀ ℝ) :
    Finsupp.linearCombination ℝ (of : X → FreeLocallyConvexSpace X) l = toFinsupp.symm l := by
  induction l using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [map_add, Finsupp.linearCombination_single, ih, map_add, toFinsupp_symm_single]

/-- The canonical basis vectors `(of x)_{x ∈ X}` are linearly independent over `ℝ`. -/
theorem linearIndependent_of : LinearIndependent ℝ (of : X → FreeLocallyConvexSpace X) := by
  rw [linearIndependent_iff]; intro l hl; rw [linearCombination_of_eq_toFinsupp_symm] at hl
  exact toFinsupp.symm.injective (hl.trans (map_zero _).symm)

/-- Algebraic linear extension of an arbitrary map `f : X → E` into a real vector space `E`. -/
@[expose] def evalFun {E : Type v} [AddCommGroup E] [Module ℝ E] (f : X → E) :
    FreeLocallyConvexSpace X →ₗ[ℝ] E :=
  LocallyConvex.FreeLocallyConvexSpace.liftLinear f
@[simp, grind =] theorem evalFun_of {E : Type v} [AddCommGroup E] [Module ℝ E] (f : X → E) (x : X) :
    evalFun f (of x) = f x :=
  LocallyConvex.FreeLocallyConvexSpace.liftLinear_of f x
theorem evalFun_eq_sum {E : Type v} [AddCommGroup E] [Module ℝ E] (f : X → E)
    (w : FreeLocallyConvexSpace X) :
    evalFun f w = ∑ x ∈ (toFinsupp w).support, (toFinsupp w x) • f x := by
  conv_lhs => rw [eq_sum_of w]
  simp only [map_sum, map_smul, evalFun_of]

end Algebraic

/-! ### Canonical Raikov locally convex topology -/

section Topology

variable {X : Type u} [TopologicalSpace X]

/-- The **Raikov free locally convex topology** on `FreeLocallyConvexSpace X`: the finest
locally convex real topological vector space topology making `of` continuous. -/
@[expose, instance_reducible] def instTopologicalSpace :
    TopologicalSpace (FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.instTopologicalSpace
/-- `FreeLocallyConvexSpace X` is a topological additive group. -/
theorem instIsTopologicalAddGroup : IsTopologicalAddGroup (FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.instIsTopologicalAddGroup
/-- Scalar multiplication by `ℝ` is continuous on `FreeLocallyConvexSpace X`. -/
theorem instContinuousSMul : ContinuousSMul ℝ (FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.instContinuousSMul
/-- `FreeLocallyConvexSpace X` is a locally convex real topological vector space. -/
theorem instLocallyConvexSpace : LocallyConvexSpace ℝ (FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.instLocallyConvexSpace
/-- `FreeLocallyConvexSpace X` is a polynormable space over `ℝ`. -/
theorem instPolynormableSpace : PolynormableSpace ℝ (FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.instPolynormableSpace
/-- The canonical insertion `of : X → FreeLocallyConvexSpace X` is continuous. -/
@[continuity, fun_prop]
theorem continuous_of : Continuous (of : X → FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.continuous_of

/-- The Raikov topology is finer than every locally convex real vector topology making `of`
continuous. -/
theorem topologicalSpace_le (t : TopologicalSpace (FreeLocallyConvexSpace X))
    (ht_grp : @IsTopologicalAddGroup (FreeLocallyConvexSpace X) t _)
    (ht_smul : @ContinuousSMul ℝ (FreeLocallyConvexSpace X) _ _ t)
    (ht_lc : @LocallyConvexSpace ℝ (FreeLocallyConvexSpace X) _ _ _ _ t)
    (hof : @Continuous X (FreeLocallyConvexSpace X) _ t of) :
    instTopologicalSpace ≤ t :=
  LocallyConvex.FreeLocallyConvexSpace.topology_le_of_continuous_of ht_grp ht_smul ht_lc hof

end Topology

/-! ### Universal property and functoriality -/

section HomExt
variable {X : Type u} [TopologicalSpace X]
variable {E : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Extensionality for continuous `ℝ`-linear maps out of `FreeLocallyConvexSpace X`: two
continuous linear maps agreeing on `of x` for all `x : X` are equal. -/
@[ext]
theorem hom_ext {φ ψ : FreeLocallyConvexSpace X →L[ℝ] E} (h : ∀ x, φ (of x) = ψ (of x)) :
    φ = ψ := by
  ext w; rw [eq_sum_of w]; simp only [map_sum, map_smul, h]
end HomExt

section UniversalProperty

variable {X : Type u} [TopologicalSpace X]
variable {E : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- A real linear map out of `FreeLocallyConvexSpace X` into a real locally convex space `E` is
continuous if and only if its precomposition with `of` is continuous. -/
theorem continuous_iff_continuous_comp_of (φ : FreeLocallyConvexSpace X →ₗ[ℝ] E) :
    Continuous φ ↔ Continuous (φ ∘ of) := by
  refine ⟨fun hφ ↦ hφ.comp continuous_of, fun hcomp ↦ ?_⟩
  rw [continuous_iff_le_induced]
  exact topologicalSpace_le (TopologicalSpace.induced φ ‹_›)
    (isTopologicalAddGroup_induced φ) (continuousSMul_induced φ)
    (LocallyConvexSpace.induced φ) (continuous_induced_rng.mpr hcomp)

/-- The unique continuous `ℝ`-linear map `FreeLocallyConvexSpace X →L[ℝ] E` extending a
continuous map `f : C(X, E)` into a real locally convex space `E`. -/
@[expose] def lift (f : C(X, E)) : FreeLocallyConvexSpace X →L[ℝ] E :=
  LocallyConvex.FreeLocallyConvexSpace.liftCLM f
@[simp, grind =] theorem lift_of (f : C(X, E)) (x : X) : lift f (of x) = f x :=
  LocallyConvex.FreeLocallyConvexSpace.liftCLM_of f x
@[simp] theorem lift_comp_of (f : C(X, E)) : (lift f : FreeLocallyConvexSpace X → E) ∘ of = f :=
  funext (lift_of f)
/-- Uniqueness in the universal property of `FreeLocallyConvexSpace X`. -/
theorem lift_unique (f : C(X, E)) (φ : FreeLocallyConvexSpace X →L[ℝ] E)
    (hφ : ∀ x, φ (of x) = f x) : φ = lift f :=
  LocallyConvex.FreeLocallyConvexSpace.liftCLM_unique f φ hφ
/-- The natural bijection `C(X, E) ≃ (FreeLocallyConvexSpace X →L[ℝ] E)`. -/
@[expose] def liftEquiv : C(X, E) ≃ (FreeLocallyConvexSpace X →L[ℝ] E) :=
  (LocallyConvex.FreeLocallyConvexSpace.liftCLMEquiv ℝ X E).toEquiv
@[simp] theorem liftEquiv_apply (f : C(X, E)) : liftEquiv f = lift f := rfl
@[simp] theorem liftEquiv_symm_apply (φ : FreeLocallyConvexSpace X →L[ℝ] E) (x : X) :
    liftEquiv.symm φ x = φ (of x) := rfl

/-- Naturality of `lift` under postcomposition with a continuous linear map. -/
theorem comp_lift {F : Type w} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (ψ : E →L[ℝ] F) (f : C(X, E)) :
    ψ.comp (lift f) = lift (ContinuousMap.comp ⟨ψ, ψ.continuous⟩ f) :=
  hom_ext fun x ↦ by simp

/-- Lifting the canonical insertion `of` recovers the identity continuous linear map. -/
@[simp] theorem lift_of_eq_id :
    lift ⟨of, continuous_of⟩ = ContinuousLinearMap.id ℝ (FreeLocallyConvexSpace X) :=
  (lift_unique _ _ fun _ ↦ rfl).symm

end UniversalProperty

section Functoriality

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]

/-- Functorial action of `FreeLocallyConvexSpace` on a continuous map `f : C(X, Y)`. -/
@[expose] def map (f : C(X, Y)) : FreeLocallyConvexSpace X →L[ℝ] FreeLocallyConvexSpace Y :=
  lift ⟨of ∘ f, continuous_of.comp f.continuous⟩
@[simp, grind =] theorem map_of (f : C(X, Y)) (x : X) : map f (of x) = of (f x) := lift_of _ x
@[simp] theorem map_id :
    map (ContinuousMap.id X) = ContinuousLinearMap.id ℝ (FreeLocallyConvexSpace X) :=
  hom_ext fun x ↦ by simp
/-- Functoriality of `FreeLocallyConvexSpace.map` with respect to composition. -/
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) : map (g.comp f) = (map g).comp (map f) :=
  hom_ext fun x ↦ by simp
/-- Compatibility of `lift` with precomposition by `map`. -/
theorem lift_comp_map {E : Type w} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (g : C(Y, E)) (f : C(X, Y)) : (lift g).comp (map f) = lift (g.comp f) :=
  hom_ext fun x ↦ by simp

/-- A homeomorphism `X ≃ₜ Y` induces a topological linear isomorphism
`FreeLocallyConvexSpace X ≃L[ℝ] FreeLocallyConvexSpace Y`. -/
@[expose] def congr (e : X ≃ₜ Y) : FreeLocallyConvexSpace X ≃L[ℝ] FreeLocallyConvexSpace Y where
  toLinearMap := (map ⟨e, e.continuous⟩).toLinearMap
  invFun := map ⟨e.symm, e.symm.continuous⟩
  left_inv w := DFunLike.congr_fun
    (hom_ext (φ := (map ⟨e.symm, e.symm.continuous⟩).comp (map ⟨e, e.continuous⟩))
      (ψ := ContinuousLinearMap.id ℝ _) fun x ↦ by simp) w
  right_inv w := DFunLike.congr_fun
    (hom_ext (φ := (map ⟨e, e.continuous⟩).comp (map ⟨e.symm, e.symm.continuous⟩))
      (ψ := ContinuousLinearMap.id ℝ _) fun y ↦ by simp) w
  continuous_toFun := (map ⟨e, e.continuous⟩).continuous
  continuous_invFun := (map ⟨e.symm, e.symm.continuous⟩).continuous

@[simp] theorem congr_of (e : X ≃ₜ Y) (x : X) : congr e (of x) = of (e x) :=
  map_of ⟨e, e.continuous⟩ x
@[simp] theorem congr_symm (e : X ≃ₜ Y) : (congr e).symm = congr e.symm := rfl
@[simp] theorem congr_refl :
    congr (Homeomorph.refl X) = ContinuousLinearEquiv.refl ℝ (FreeLocallyConvexSpace X) :=
  ContinuousLinearEquiv.ext (funext fun w ↦ DFunLike.congr_fun (map_id (X := X)) w)
/-- Compatibility of `congr` with composition of homeomorphisms. -/
theorem congr_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) :=
  ContinuousLinearEquiv.ext (funext fun w ↦
    DFunLike.congr_fun (map_comp ⟨e₂, e₂.continuous⟩ ⟨e₁, e₁.continuous⟩) w)

end Functoriality

/-! ### Hausdorffness and closed embedding for Tychonoff spaces -/

section SeparationAndEmbedding

variable {X : Type u} [TopologicalSpace X]

private lemma continuous_real_bump_of_t35 [T35Space X] (S : Finset X) {x₀ : X} :
    ∃ f : C(X, ℝ), f x₀ = 1 ∧ (∀ y ∈ S, y ≠ x₀ → f y = 0) ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  classical
  have hK : IsClosed (↑(S.erase x₀) : Set X) := (Finset.finite_toSet _).isClosed
  obtain ⟨g, hg_cont, hg₀, hgK⟩ :=
    CompletelyRegularSpace.completely_regular x₀ _ hK (by simp)
  refine ⟨⟨fun x ↦ 1 - (g x : ℝ), continuous_const.sub (continuous_subtypeVal.comp hg_cont)⟩,
    by simp [hg₀], fun y hy hne ↦ by have hgy : g y = 1 := hgK (by simp [hne, hy]); simp [hgy],
    fun x ↦ ?_⟩
  have hx : (0 : ℝ) ≤ (g x : ℝ) ∧ (g x : ℝ) ≤ 1 := (g x).property
  change 0 ≤ 1 - (g x : ℝ) ∧ 1 - (g x : ℝ) ≤ 1
  constructor <;> linarith

/-- **Hausdorffness of `L(X)`**: for every Tychonoff space `X`, `FreeLocallyConvexSpace X` is
Hausdorff. -/
theorem instT2Space [T35Space X] : T2Space (FreeLocallyConvexSpace X) :=
  LocallyConvex.FreeLocallyConvexSpace.instT2Space

/-- For every completely regular space `X`, the canonical insertion
`of : X → FreeLocallyConvexSpace X` is a topological embedding. -/
theorem isEmbedding_of [CompletelyRegularSpace X] :
    IsEmbedding (of : X → FreeLocallyConvexSpace X) := by
  refine ⟨?_, of_injective⟩
  rw [isInducing_iff_nhds]
  intro x
  refine le_antisymm (map_le_iff_le_comap.mp continuous_of.continuousAt) ?_
  simp_rw [le_nhds_iff, ((nhds_basis_opens _).comap _).mem_iff, and_assoc]
  intro U hxU hU
  obtain ⟨g, hg_cont, hgx, hgU⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen x U hU hxU
  let φ : FreeLocallyConvexSpace X →L[ℝ] ℝ :=
    lift ⟨fun y ↦ (g y : ℝ), continuous_subtypeVal.comp hg_cont⟩
  refine ⟨φ ⁻¹' {1}ᶜ, by simp [φ, hgx], isOpen_compl_singleton.preimage φ.continuous, fun y hy ↦ ?_⟩
  by_contra hyU
  exact hy (by simp [φ, hgU hyU])

/-- **Closed embedding of `X` into `L(X)`**: for every Tychonoff space `X`, the canonical
insertion `of : X → FreeLocallyConvexSpace X` is a closed topological embedding. -/
theorem isClosedEmbedding_of [T35Space X] :
    IsClosedEmbedding (of : X → FreeLocallyConvexSpace X) := by
  refine ⟨isEmbedding_of, ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro w hw
  let c : X →₀ ℝ := toFinsupp w
  let S : Finset X := c.support
  by_cases hsum : ∑ y ∈ S, c y = 1
  · have hcard2 : ∃ x₀ ∈ S, ∃ y₀ ∈ S, x₀ ≠ y₀ := by
      rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
      · simp [hS] at hsum
      · by_cases hne : ∃ y₀ ∈ S, y₀ ≠ x₀
        · obtain ⟨y₀, hy₀, hxy⟩ := hne
          exact ⟨x₀, hx₀, y₀, hy₀, hxy.symm⟩
        · push Not at hne
          have hS1 : S = {x₀} := by
            ext y
            exact ⟨fun hy ↦ Finset.mem_singleton.mpr (hne y hy),
              fun hy ↦ (Finset.mem_singleton.mp hy) ▸ hx₀⟩
          have hcx₀ : c x₀ = 1 := by simpa [hS1] using hsum
          have hw_eq : w = of x₀ := toFinsupp.injective <| by
            ext y
            by_cases hy : y = x₀
            · subst hy; simp [c, hcx₀]
            · have hyS : y ∉ S := by simp [hS1, hy]
              simp [c, Finsupp.notMem_support_iff.mp hyS, hy]
          exact absurd ⟨x₀, hw_eq.symm⟩ hw
    by_cases hneg : ∃ z ∈ S, c z < 0
    · obtain ⟨z, hzS, hz_neg⟩ := hneg
      obtain ⟨f, hfz, hfS, hf_bounds⟩ := continuous_real_bump_of_t35 S (x₀ := z)
      let φ : FreeLocallyConvexSpace X →L[ℝ] ℝ := lift f
      refine ⟨φ ⁻¹' Set.Iio 0, fun u hu ⟨x, hx⟩ ↦ ?_, isOpen_Iio.preimage φ.continuous, ?_⟩
      · subst hx
        have hnonneg : 0 ≤ f x := (hf_bounds x).1
        have hlt : f x < 0 := by simpa [φ] using hu
        linarith
      · change evalFun f w < 0
        rw [evalFun_eq_sum, Finset.sum_eq_single z]
        · rw [hfz, smul_eq_mul, mul_one]; exact hz_neg
        · intro y hy hne; rw [hfS y hy hne, smul_zero]
        · intro hnot; exact absurd hzS hnot
    · push Not at hneg
      have hpos : ∀ y ∈ S, 0 < c y := fun y hy ↦
        lt_of_le_of_ne (hneg y hy) (Finsupp.mem_support_iff.mp hy).symm
      obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := hcard2
      obtain ⟨h, hh_cont, hhx₀, hhy₀⟩ :=
        CompletelyRegularSpace.completely_regular x₀ {y₀} isClosed_singleton (by simp [hxy])
      have hhy₀' : h y₀ = 1 := hhy₀ rfl
      let f₁ : C(X, ℝ) :=
        ⟨fun x ↦ max 0 (1 - 2 * (h x : ℝ)),
          continuous_const.max (continuous_const.sub (continuous_const.mul
            (continuous_subtypeVal.comp hh_cont)))⟩
      let f₂ : C(X, ℝ) :=
        ⟨fun x ↦ max 0 (2 * (h x : ℝ) - 1),
          continuous_const.max ((continuous_const.mul
            (continuous_subtypeVal.comp hh_cont)).sub continuous_const)⟩
      let φ₁ : FreeLocallyConvexSpace X →L[ℝ] ℝ := lift f₁
      let φ₂ : FreeLocallyConvexSpace X →L[ℝ] ℝ := lift f₂
      refine ⟨φ₁ ⁻¹' Set.Ioi 0 ∩ φ₂ ⁻¹' Set.Ioi 0, fun u ⟨hu₁, hu₂⟩ ⟨x, hx⟩ ↦ ?_,
        (isOpen_Ioi.preimage φ₁.continuous).inter (isOpen_Ioi.preimage φ₂.continuous), ⟨?_, ?_⟩⟩
      · subst hx
        have h1 : 0 < max 0 (1 - 2 * (h x : ℝ)) := by simpa [φ₁, f₁] using hu₁
        have h2 : 0 < max 0 (2 * (h x : ℝ) - 1) := by simpa [φ₂, f₂] using hu₂
        rcases le_or_gt (h x : ℝ) (1 / 2) with hxle | hxgt
        · exact absurd h2 (not_lt_of_ge (max_le le_rfl (by linarith)))
        · exact absurd h1 (not_lt_of_ge (max_le le_rfl (by linarith)))
      · change 0 < evalFun f₁ w
        rw [evalFun_eq_sum]
        simp only [smul_eq_mul]
        have hterm : c x₀ * f₁ x₀ ≤ ∑ y ∈ S, c y * f₁ y :=
          Finset.single_le_sum (f := fun y ↦ c y * f₁ y)
            (fun y hy ↦ mul_nonneg (hpos y hy).le (le_max_left _ _)) hx₀
        have hf₁x₀ : f₁ x₀ = 1 := by simp [f₁, hhx₀]
        calc 0 < c x₀ := hpos x₀ hx₀
          _ = c x₀ * f₁ x₀ := by rw [hf₁x₀, mul_one]
          _ ≤ ∑ y ∈ S, c y * f₁ y := hterm
      · change 0 < evalFun f₂ w
        rw [evalFun_eq_sum]
        simp only [smul_eq_mul]
        have hterm : c y₀ * f₂ y₀ ≤ ∑ y ∈ S, c y * f₂ y :=
          Finset.single_le_sum (f := fun y ↦ c y * f₂ y)
            (fun y hy ↦ mul_nonneg (hpos y hy).le (le_max_left _ _)) hy₀
        have hf₂y₀ : f₂ y₀ = 1 := by simp [f₂, hhy₀']; norm_num
        calc 0 < c y₀ := hpos y₀ hy₀
          _ = c y₀ * f₂ y₀ := by rw [hf₂y₀, mul_one]
          _ ≤ ∑ y ∈ S, c y * f₂ y := hterm
  · let φ : FreeLocallyConvexSpace X →L[ℝ] ℝ := lift (ContinuousMap.const X (1 : ℝ))
    refine ⟨φ ⁻¹' {1}ᶜ, fun u hu ⟨x, hx⟩ ↦ hu (by subst hx; simp [φ]),
      isOpen_compl_singleton.preimage φ.continuous, ?_⟩
    change evalFun (ContinuousMap.const X (1 : ℝ)) w ≠ 1
    rw [evalFun_eq_sum]
    simpa [c, S] using hsum

end SeparationAndEmbedding

/-! ### Okunev quotient-map lifting -/

section QuotientMap

private lemma isOpenMap_coinduced_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) :
    @IsOpenMap E F _ (TopologicalSpace.coinduced T inferInstance) T := by
  intro U hU
  change IsOpen (T ⁻¹' (T '' U))
  have hpre : T ⁻¹' (T '' U) = ⋃ k : LinearMap.ker T, (fun x : E ↦ x + (k : E)) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    refine ⟨fun ⟨u, hu, hux⟩ ↦ ⟨⟨-x + u, by simp [LinearMap.mem_ker, hux]⟩, ?_⟩,
      fun ⟨k, hk⟩ ↦ ⟨x + (k : E), hk, by rw [map_add, k.property, add_zero]⟩⟩
    simpa only [add_neg_cancel_left] using hu
  rw [hpre]
  exact isOpen_iUnion fun k ↦ hU.preimage (continuous_id.add continuous_const)

private lemma isTopologicalAddGroup_coinduced_linear_surj {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    @IsTopologicalAddGroup F (TopologicalSpace.coinduced T inferInstance) _ := by
  let _ : TopologicalSpace F := TopologicalSpace.coinduced T inferInstance
  have hcont : Continuous T := continuous_coinduced_rng
  have hopen : IsOpenMap T := isOpenMap_coinduced_linearMap T
  have hquot : IsQuotientMap T := ⟨⟨rfl⟩, hT⟩
  have hquot₂ : IsQuotientMap (Prod.map T T) :=
    (hopen.prodMap hopen).isQuotientMap (hcont.prodMap hcont) (hT.prodMap hT)
  refine
    { continuous_add := hquot₂.continuous_iff.mpr ?_
      continuous_neg := hquot.continuous_iff.mpr ?_ }
  · have hadd : (fun p : F × F ↦ p.1 + p.2) ∘ Prod.map T T = T ∘ fun p : E × E ↦ p.1 + p.2 :=
      funext fun p ↦ (map_add T p.1 p.2).symm
    exact hadd ▸ hcont.comp continuous_add
  · have hneg : (Neg.neg : F → F) ∘ T = T ∘ (Neg.neg : E → E) :=
      funext fun x ↦ (map_neg T x).symm
    exact hneg ▸ hcont.comp continuous_neg

private lemma continuousSMul_coinduced_linear_surj {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    @ContinuousSMul ℝ F _ _ (TopologicalSpace.coinduced T inferInstance) := by
  let _ : TopologicalSpace F := TopologicalSpace.coinduced T inferInstance
  have hcont : Continuous T := continuous_coinduced_rng
  have hopen : IsOpenMap T := isOpenMap_coinduced_linearMap T
  have hquot : IsQuotientMap (Prod.map (id : ℝ → ℝ) T) :=
    (IsOpenMap.id.prodMap hopen).isQuotientMap (continuous_id.prodMap hcont)
      (Function.surjective_id.prodMap hT)
  refine ⟨hquot.continuous_iff.mpr ?_⟩
  have hsmul : (fun p : ℝ × F ↦ p.1 • p.2) ∘ Prod.map id T = T ∘ fun p : ℝ × E ↦ p.1 • p.2 :=
    funext fun p ↦ (map_smul T p.1 p.2).symm
  exact hsmul ▸ hcont.comp continuous_smul

private lemma locallyConvexSpace_coinduced_linear_surj {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    @LocallyConvexSpace ℝ F _ _ _ _ (TopologicalSpace.coinduced T inferInstance) := by
  let _ : TopologicalSpace F := TopologicalSpace.coinduced T inferInstance
  have : IsTopologicalAddGroup F := isTopologicalAddGroup_coinduced_linear_surj T hT
  have hcont : Continuous T := continuous_coinduced_rng
  have hopen : IsOpenMap T := isOpenMap_coinduced_linearMap T
  refine (locallyConvexSpace_iff_exists_convex_subset_zero ℝ F).mpr fun V hV ↦ ?_
  have hpre : T ⁻¹' V ∈ 𝓝 (0 : E) := hcont.continuousAt (by simpa using hV)
  obtain ⟨U, hU, hUconv, hUV⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset_zero ℝ E).mp inferInstance (T ⁻¹' V) hpre
  refine ⟨T '' U, ?_, hUconv.linear_image T, image_subset_iff.mpr hUV⟩
  refine mem_of_superset ((hopen _ isOpen_interior).mem_nhds ?_)
    (image_mono interior_subset)
  exact ⟨0, mem_interior_iff_mem_nhds.mpr hU, map_zero T⟩

private lemma continuous_of_comp_isQuotientMap {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (tC : TopologicalSpace C) {f : A → B} (hf : IsQuotientMap f)
    {g : B → C} (hg : @Continuous A C _ tC (g ∘ f)) : @Continuous B C _ tC g :=
  let _ := tC; hf.continuous_iff.mpr hg

private lemma continuous_comp_coinduced {A E F : Type*} [TopologicalSpace A] [TopologicalSpace E]
    (T : E → F) {g : A → E} (hg : Continuous g) :
    @Continuous A F _ (TopologicalSpace.coinduced T inferInstance) (T ∘ g) :=
  let _ : TopologicalSpace F := TopologicalSpace.coinduced T inferInstance
  continuous_coinduced_rng.comp hg

section QuotientMapVars

variable {X : Type u} [TopologicalSpace X]
variable {Y : Type v} [TopologicalSpace Y]

/-- If `f : C(X, Y)` is surjective, then `map f : L(X) →L[ℝ] L(Y)` is surjective. -/
theorem map_surjective_of_surjective {f : C(X, Y)} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  intro w
  change ∃ a, (map f).toLinearMap a = w
  rw [← LinearMap.mem_range]
  have htop :
      (⊤ : Submodule ℝ (FreeLocallyConvexSpace Y)) ≤ LinearMap.range (map f).toLinearMap := by
    rw [← span_range_of, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨of x, map_of f x⟩
  exact htop trivial

/-- **Okunev's quotient-map lifting theorem (quotient property)**: if `f : C(X, Y)` is a
topological quotient map, then `map f : FreeLocallyConvexSpace X →L[ℝ] FreeLocallyConvexSpace Y`
is a topological quotient map. -/
theorem isQuotientMap_map {f : C(X, Y)} (hf : IsQuotientMap f) : IsQuotientMap (map f) := by
  have hsurj : Function.Surjective (map f) := map_surjective_of_surjective hf.surjective
  let F : FreeLocallyConvexSpace X →ₗ[ℝ] FreeLocallyConvexSpace Y := (map f).toLinearMap
  have hgrp : @IsTopologicalAddGroup (FreeLocallyConvexSpace Y)
      (TopologicalSpace.coinduced F inferInstance) _ :=
    isTopologicalAddGroup_coinduced_linear_surj F hsurj
  have hsmul : @ContinuousSMul ℝ (FreeLocallyConvexSpace Y) _ _
      (TopologicalSpace.coinduced F inferInstance) :=
    continuousSMul_coinduced_linear_surj F hsurj
  have hlc : @LocallyConvexSpace ℝ (FreeLocallyConvexSpace Y) _ _ _ _
      (TopologicalSpace.coinduced F inferInstance) :=
    locallyConvexSpace_coinduced_linear_surj F hsurj
  have hof : @Continuous Y (FreeLocallyConvexSpace Y) _
      (TopologicalSpace.coinduced F inferInstance) of := by
    refine continuous_of_comp_isQuotientMap (TopologicalSpace.coinduced F inferInstance) hf ?_
    have hcomp : (of ∘ ⇑f : X → FreeLocallyConvexSpace Y) = (F ∘ of) :=
      funext fun x ↦ (map_of f x).symm
    change @Continuous X (FreeLocallyConvexSpace Y) _
      (TopologicalSpace.coinduced F inferInstance) (of ∘ ⇑f)
    rw [hcomp]
    exact continuous_comp_coinduced F continuous_of
  have hle : instTopologicalSpace ≤ TopologicalSpace.coinduced F inferInstance :=
    topologicalSpace_le (TopologicalSpace.coinduced F inferInstance) hgrp hsmul hlc hof
  have hge : TopologicalSpace.coinduced F inferInstance ≤ instTopologicalSpace :=
    continuous_iff_coinduced_le.mp (map f).continuous
  exact ⟨⟨le_antisymm hle hge⟩, hsurj⟩

/-- **Okunev's quotient-map lifting theorem (openness)**: if `f : C(X, Y)` is a topological
quotient map, then `map f : FreeLocallyConvexSpace X →L[ℝ] FreeLocallyConvexSpace Y` is an open
map. -/
theorem isOpenMap_map {f : C(X, Y)} (hf : IsQuotientMap f) : IsOpenMap (map f) := by
  let F : FreeLocallyConvexSpace X →ₗ[ℝ] FreeLocallyConvexSpace Y := (map f).toLinearMap
  have hq : instTopologicalSpace = TopologicalSpace.coinduced F inferInstance :=
    (isQuotientMap_map hf).eq_coinduced
  have hopen := isOpenMap_coinduced_linearMap F
  change @IsOpenMap _ _ instTopologicalSpace instTopologicalSpace F
  rw [hq]; exact hopen

end QuotientMapVars

end QuotientMap

/-! ### Canonical map from `FreeAbelianTopologicalGroup` and augmentation hyperplanes -/

section CanonicalMapAndAugmentation

/-- The canonical continuous additive homomorphism
`FreeAbelianTopologicalGroup X →ₜ+ FreeLocallyConvexSpace X` sending `of x` to `of x`. -/
@[expose] def toFreeLcs (X : Type u) [TopologicalSpace X] :
    FreeAbelianTopologicalGroup X →ₜ+ FreeLocallyConvexSpace X :=
  FreeAbelianTopologicalGroup.lift ⟨of, continuous_of⟩

/-- The continuous augmentation linear functional `FreeLocallyConvexSpace X →L[ℝ] ℝ` sending each
generator `of x` to `1`. -/
@[expose] def augmentation (X : Type u) [TopologicalSpace X] : FreeLocallyConvexSpace X →L[ℝ] ℝ :=
  lift (ContinuousMap.const X 1)

/-- The augmentation hyperplane $L_0(X) = \ker(\mathrm{augmentation}_X)$ in
`FreeLocallyConvexSpace X`. -/
@[expose] def zeroSubspace (X : Type u) [TopologicalSpace X] :
    Submodule ℝ (FreeLocallyConvexSpace X) :=
  LinearMap.ker (augmentation X).toLinearMap

section AugmentationVars

variable {X : Type u} [TopologicalSpace X]

@[simp, grind =]
theorem toFreeLcs_of (x : X) : toFreeLcs X (FreeAbelianTopologicalGroup.of x) = of x :=
  FreeAbelianTopologicalGroup.lift_of ⟨of, continuous_of⟩ x

theorem toFreeLcs_coeff (t : FreeAbelianTopologicalGroup X) (x : X) :
    toFinsupp (toFreeLcs X t) x =
      (FreeAddCommGroup.coeff x (FreeAbelianTopologicalGroup.toFreeAbelianGroup t) : ℝ) := by
  classical
  have hof : ∀ y : X,
      toFinsupp (toFreeLcs X (FreeAbelianTopologicalGroup.toFreeAbelianGroup.symm
        (FreeAddCommGroup.of y))) x = (FreeAddCommGroup.coeff x (FreeAddCommGroup.of y) : ℝ) := by
    intro y
    rw [FreeAbelianTopologicalGroup.toFreeAbelianGroup_symm_of, toFreeLcs_of, toFinsupp_of,
      Finsupp.single_apply, FreeAddCommGroup.coeff_of]
    simp
  have hmem : ∀ a : FreeAddCommGroup X,
      toFinsupp (toFreeLcs X (FreeAbelianTopologicalGroup.toFreeAbelianGroup.symm a)) x =
        (FreeAddCommGroup.coeff x a : ℝ) := by
    intro a
    induction a using FreeAddCommGroup.induction_on with
    | zero => simp
    | of y => exact hof y
    | neg y _ =>
      rw [map_neg, map_neg, map_neg, map_neg, neg_apply, Int.cast_neg, hof y]
    | add _ _ iha ihb => simp [iha, ihb]
  simpa using hmem (FreeAbelianTopologicalGroup.toFreeAbelianGroup t)

/-- The canonical homomorphism `toFreeLcs X : A(X) →ₜ+ L(X)` is injective. -/
theorem toFreeLcs_injective : Function.Injective (toFreeLcs X) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  apply FreeAbelianTopologicalGroup.toFreeAbelianGroup.injective
  apply (FreeAddCommGroup.equivFinsupp X).injective
  ext x
  have hx := congrArg (fun w : FreeLocallyConvexSpace X ↦ toFinsupp w x) ht
  rw [toFreeLcs_coeff, map_zero, FunLike.coe_zero, Pi.zero_apply, Int.cast_eq_zero] at hx
  simpa [FreeAddCommGroup.coeff] using hx

@[simp, grind =]
theorem augmentation_of (x : X) : augmentation X (of x) = 1 :=
  lift_of (ContinuousMap.const X 1) x

/-- Formula for `augmentation X w` as the sum of the coefficients of `w`. -/
theorem augmentation_eq_sum (w : FreeLocallyConvexSpace X) :
    augmentation X w = ∑ x ∈ (toFinsupp w).support, toFinsupp w x := by
  change evalFun (ContinuousMap.const X (1 : ℝ)) w = _
  rw [evalFun_eq_sum]; simp

@[simp, grind =]
theorem mem_zeroSubspace_iff {w : FreeLocallyConvexSpace X} :
    w ∈ zeroSubspace X ↔ augmentation X w = 0 := Iff.rfl

/-- The augmentation hyperplane `zeroSubspace X` is closed in `FreeLocallyConvexSpace X`. -/
theorem isClosed_zeroSubspace : IsClosed (zeroSubspace X : Set (FreeLocallyConvexSpace X)) :=
  isClosed_singleton.preimage (augmentation X).continuous

/-- Every difference `of x - of y` belongs to `zeroSubspace X`. -/
theorem of_sub_of_mem_zeroSubspace (x y : X) : of x - of y ∈ zeroSubspace X := by
  simp [mem_zeroSubspace_iff]

/-- Decomposition of any element `v : zeroSubspace X` as a finite linear combination of
differences `of x - of x₀`. -/
theorem zeroSubspace_coe_eq_sum_sub (v : zeroSubspace X) (x₀ : X) :
    (v : FreeLocallyConvexSpace X) =
      ∑ x ∈ (toFinsupp (v : FreeLocallyConvexSpace X)).support,
        (toFinsupp (v : FreeLocallyConvexSpace X) x) • (of x - of x₀) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← augmentation_eq_sum,
    mem_zeroSubspace_iff.mp v.property, zero_smul, sub_zero]
  exact eq_sum_of v.val

/-- Continuous projection `w ↦ w - (augmentation X w) • of x₀` onto `zeroSubspace X` associated
to a basepoint `x₀ : X`. -/
@[expose] def projZeroSubspace (x₀ : X) : FreeLocallyConvexSpace X →L[ℝ] zeroSubspace X :=
  (ContinuousLinearMap.id ℝ (FreeLocallyConvexSpace X) -
    (augmentation X).smulRight (of x₀)).codRestrict (zeroSubspace X) fun w ↦ by
    simp [mem_zeroSubspace_iff]

@[simp, grind =]
theorem projZeroSubspace_apply (x₀ : X) (w : FreeLocallyConvexSpace X) :
    (projZeroSubspace x₀ w : FreeLocallyConvexSpace X) = w - (augmentation X w) • of x₀ := rfl

@[simp]
theorem projZeroSubspace_of_mem (x₀ : X) (v : zeroSubspace X) :
    projZeroSubspace x₀ (v : FreeLocallyConvexSpace X) = v := by
  ext; simp [mem_zeroSubspace_iff.mp v.property]

/-- Basepoint topological linear equivalence `FreeLocallyConvexSpace X ≃L[ℝ] zeroSubspace X × ℝ`. -/
@[expose] def equivZeroSubspaceProdReal (x₀ : X) :
    FreeLocallyConvexSpace X ≃L[ℝ] zeroSubspace X × ℝ where
  toLinearMap := (projZeroSubspace x₀).toLinearMap.prod (augmentation X).toLinearMap
  invFun p := (p.1 : FreeLocallyConvexSpace X) + p.2 • of x₀
  left_inv w := by simp
  right_inv p := Prod.ext (Subtype.ext <| by simp [mem_zeroSubspace_iff.mp p.1.property])
    (by simp [mem_zeroSubspace_iff.mp p.1.property])
  continuous_toFun := (projZeroSubspace x₀).continuous.prodMk (augmentation X).continuous
  continuous_invFun := continuous_subtypeVal.comp continuous_fst |>.add
    (continuous_snd.smul continuous_const)

@[simp, grind =]
theorem equivZeroSubspaceProdReal_apply (x₀ : X) (w : FreeLocallyConvexSpace X) :
    equivZeroSubspaceProdReal x₀ w = (projZeroSubspace x₀ w, augmentation X w) := rfl

@[simp, grind =]
theorem equivZeroSubspaceProdReal_symm_apply (x₀ : X) (p : zeroSubspace X × ℝ) :
    (equivZeroSubspaceProdReal x₀).symm p = (p.1 : FreeLocallyConvexSpace X) + p.2 • of x₀ := rfl

end AugmentationVars

end CanonicalMapAndAugmentation

end FreeLocallyConvexSpace

namespace FreeAbelianTopologicalGroup

/-- The continuous augmentation homomorphism `FreeAbelianTopologicalGroup X →ₜ+ ℤ` (into discrete
`ℤ`) sending each generator `of x` to `1`. -/
@[expose] def augmentation (X : Type u) [TopologicalSpace X] :
    FreeAbelianTopologicalGroup X →ₜ+ ℤ :=
  lift (ContinuousMap.const X (1 : ℤ))

/-- The augmentation subgroup $A_0(X) = \ker(\mathrm{augmentation}_X)$ in
`FreeAbelianTopologicalGroup X`. -/
@[expose] def zeroAddSubgroup (X : Type u) [TopologicalSpace X] :
    AddSubgroup (FreeAbelianTopologicalGroup X) :=
  AddMonoidHom.ker (augmentation X).toAddMonoidHom

section ZeroAddSubgroupLemmas

variable {X : Type u} [TopologicalSpace X]

@[simp, grind =]
theorem augmentation_of (x : X) : augmentation X (of x) = 1 :=
  lift_of (ContinuousMap.const X (1 : ℤ)) x

@[simp, grind =]
theorem mem_zeroAddSubgroup_iff {t : FreeAbelianTopologicalGroup X} :
    t ∈ zeroAddSubgroup X ↔ augmentation X t = 0 := Iff.rfl

/-- The augmentation subgroup `zeroAddSubgroup X` is open in `FreeAbelianTopologicalGroup X`. -/
theorem isOpen_zeroAddSubgroup :
    IsOpen (zeroAddSubgroup X : Set (FreeAbelianTopologicalGroup X)) :=
  (isOpen_discrete {(0 : ℤ)}).preimage (augmentation X).continuous

/-- The augmentation subgroup `zeroAddSubgroup X` is closed in `FreeAbelianTopologicalGroup X`. -/
theorem isClosed_zeroAddSubgroup :
    IsClosed (zeroAddSubgroup X : Set (FreeAbelianTopologicalGroup X)) :=
  isClosed_singleton.preimage (augmentation X).continuous

/-- Every difference `of x - of y` belongs to `zeroAddSubgroup X`. -/
theorem of_sub_of_mem_zeroAddSubgroup (x y : X) : of x - of y ∈ zeroAddSubgroup X := by
  simp [mem_zeroAddSubgroup_iff]

/-- Formula for `augmentation X t` as the sum of the integer coefficients of `t`. -/
theorem augmentation_eq_sum (t : FreeAbelianTopologicalGroup X) :
    augmentation X t =
      ∑ x ∈ (toFreeAbelianGroup t).support, FreeAddCommGroup.coeff x (toFreeAbelianGroup t) := by
  have ht : t = ∑ x ∈ (toFreeAbelianGroup t).support,
      FreeAddCommGroup.coeff x (toFreeAbelianGroup t) • of x := by
    apply toFreeAbelianGroup.injective
    rw [map_sum]
    conv_lhs => rw [FreeAddCommGroup.eq_sum_support_coeff_smul_of (toFreeAbelianGroup t)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  conv_lhs => rw [ht]
  simp [map_sum, map_zsmul]

/-- Every element `t : zeroAddSubgroup X` has coefficient sum `0`. -/
theorem zeroAddSubgroup_sum_coeff_eq_zero (t : zeroAddSubgroup X) :
    ∑ x ∈ (toFreeAbelianGroup t.val).support,
      FreeAddCommGroup.coeff x (toFreeAbelianGroup t.val) = 0 :=
  (augmentation_eq_sum t.val).symm.trans (mem_zeroAddSubgroup_iff.mp t.property)

/-- Decomposition of any element `t : zeroAddSubgroup X` as a finite integer combination of
differences `of x - of x₀`. -/
theorem zeroAddSubgroup_coe_eq_sum_sub (t : zeroAddSubgroup X) (x₀ : X) :
    (t : FreeAbelianTopologicalGroup X) =
      ∑ x ∈ (toFreeAbelianGroup t.val).support,
        FreeAddCommGroup.coeff x (toFreeAbelianGroup t.val) • (of x - of x₀) := by
  classical
  have hsum : ∀ s : Finset X,
      ∑ x ∈ s, FreeAddCommGroup.coeff x (toFreeAbelianGroup t.val) • of x₀ =
        (∑ x ∈ s, FreeAddCommGroup.coeff x (toFreeAbelianGroup t.val)) • of x₀ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, add_zsmul, ih]
  rw [Finset.sum_congr rfl fun x _ ↦ zsmul_sub (of x) (of x₀) _, Finset.sum_sub_distrib,
    hsum, zeroAddSubgroup_sum_coeff_eq_zero t, zero_zsmul, sub_zero]
  apply toFreeAbelianGroup.injective
  rw [map_sum]
  conv_lhs => rw [FreeAddCommGroup.eq_sum_support_coeff_smul_of (toFreeAbelianGroup t.val)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

end ZeroAddSubgroupLemmas

end FreeAbelianTopologicalGroup

namespace FreeLocallyConvexSpace

section ToFreeLcsZero

theorem augmentation_toFreeLcs {X : Type u} [TopologicalSpace X]
    (t : FreeAbelianTopologicalGroup X) :
    augmentation X (toFreeLcs X t) = (FreeAbelianTopologicalGroup.augmentation X t : ℝ) := by
  have hmem : ∀ a : FreeAddCommGroup X,
      augmentation X (toFreeLcs X (FreeAbelianTopologicalGroup.toFreeAbelianGroup.symm a)) =
        (FreeAbelianTopologicalGroup.augmentation X
          (FreeAbelianTopologicalGroup.toFreeAbelianGroup.symm a) : ℝ) := by
    intro a
    induction a using FreeAddCommGroup.induction_on with
    | zero => simp
    | of y => simp
    | neg _ _ => simp
    | add _ _ iha ihb => simp [iha, ihb]
  simpa using hmem (FreeAbelianTopologicalGroup.toFreeAbelianGroup t)

/-- `toFreeLcs X` maps `t` into `zeroSubspace X` if and only if `t ∈ zeroAddSubgroup X`. -/
theorem toFreeLcs_zeroAddSubgroup {X : Type u} [TopologicalSpace X]
    (t : FreeAbelianTopologicalGroup X) :
    toFreeLcs X t ∈ zeroSubspace X ↔ t ∈ FreeAbelianTopologicalGroup.zeroAddSubgroup X := by
  rw [mem_zeroSubspace_iff, augmentation_toFreeLcs,
    FreeAbelianTopologicalGroup.mem_zeroAddSubgroup_iff, Int.cast_eq_zero]

/-- The canonical continuous additive embedding restriction `A_0(X) →ₜ+ L_0(X)`. -/
@[expose] def toFreeLcsZero (X : Type u) [TopologicalSpace X] :
    FreeAbelianTopologicalGroup.zeroAddSubgroup X →ₜ+ zeroSubspace X where
  toFun t := ⟨toFreeLcs X t.val, (toFreeLcs_zeroAddSubgroup t.val).mpr t.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  continuous_toFun :=
    Continuous.subtype_mk ((toFreeLcs X).continuous.comp continuous_subtypeVal) _

@[simp, grind =]
theorem toFreeLcsZero_coe {X : Type u} [TopologicalSpace X]
    (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) :
    (toFreeLcsZero X t : FreeLocallyConvexSpace X) = toFreeLcs X t.val := rfl

/-- `toFreeLcsZero X` is injective. -/
theorem toFreeLcsZero_injective {X : Type u} [TopologicalSpace X] :
    Function.Injective (toFreeLcsZero X) := fun _ _ h ↦
  Subtype.ext (toFreeLcs_injective (congrArg Subtype.val h))

end ToFreeLcsZero

/-! ### Free sums, discrete spaces, and seminorm continuity -/

section SumAndDiscrete

private lemma seminorm_topology_props {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) :
    let t := p.toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    @IsTopologicalAddGroup E t _ ∧ @ContinuousSMul ℝ E _ _ t ∧
      @LocallyConvexSpace ℝ E _ _ _ _ t ∧ @Continuous E ℝ t _ p := by
  let _ : SeminormedAddCommGroup E := p.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ E := { norm_smul_le := fun c w ↦ (map_smul_eq_mul p c w).le }
  exact ⟨inferInstance, inferInstance, inferInstance, continuous_norm⟩

private lemma seminorm_continuous_comp {X E : Type*} [TopologicalSpace X]
    [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) (g : X → E)
    (h : ∀ x₀ : X, Tendsto (fun x ↦ p (g x - g x₀)) (𝓝 x₀) (𝓝 0)) :
    @Continuous X E _ p.toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace g := by
  let _ : SeminormedAddCommGroup E := p.toSeminormedAddCommGroup
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(h x₀) (Iio_mem_nhds hε)] with x hx
  rw [dist_eq_norm]
  exact hx

private lemma continuous_sigma_to {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {Z : Type*} (tZ : TopologicalSpace Z) {g : (Σ i, X i) → Z}
    (hg : ∀ i, @Continuous (X i) Z _ tZ (fun a ↦ g ⟨i, a⟩)) : @Continuous (Σ i, X i) Z _ tZ g :=
  let _ := tZ; continuous_sigma_iff.mpr hg

private lemma continuous_mono_dom {E F : Type*} {t₁ t₂ : TopologicalSpace E} [TopologicalSpace F]
    (hle : t₁ ≤ t₂) {g : E → F} (hg : @Continuous E F t₂ _ g) : @Continuous E F t₁ _ g :=
  @continuous_def E F t₁ _ g |>.mpr fun s hs ↦ hle _ ((@continuous_def E F t₂ _ g).mp hg s hs)

private lemma continuous_comp_custom {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (tC : TopologicalSpace C) {g : B → C} {f : A → B} (hg : @Continuous B C _ tC g)
    (hf : Continuous f) : @Continuous A C _ tC (g ∘ f) :=
  @continuous_def A C _ tC (g ∘ f) |>.mpr fun s hs ↦
    ((@continuous_def B C _ tC g).mp hg s hs).preimage hf

/-- **Free sum theorem**: for a family `X : ι → Type u` of topological spaces, the topology of
`FreeLocallyConvexSpace (Σ i, X i)` equals `TauCeti.finalLocallyConvexTopology` induced by the
canonical maps `map ⟨Sigma.mk i, continuous_sigmaMk⟩`. -/
theorem topologicalSpace_sigma_eq_finalLocallyConvexTopology
    {ι : Type*} (X : ι → Type u) [∀ i, TopologicalSpace (X i)] :
    (instTopologicalSpace : TopologicalSpace (FreeLocallyConvexSpace (Σ i, X i))) =
      TauCeti.finalLocallyConvexTopology
        (fun i ↦ (map (⟨Sigma.mk i, continuous_sigmaMk⟩ : C(X i, Σ j, X j))).toLinearMap) := by
  let f : ∀ i, FreeLocallyConvexSpace (X i) →ₗ[ℝ] FreeLocallyConvexSpace (Σ j, X j) :=
    fun i ↦ (map (⟨Sigma.mk i, continuous_sigmaMk⟩ : C(X i, Σ j, X j))).toLinearMap
  refine le_antisymm ?_ ?_
  · refine topologicalSpace_le (TauCeti.finalLocallyConvexTopology f)
      inferInstance inferInstance inferInstance ?_
    refine continuous_sigma_to (TauCeti.finalLocallyConvexTopology f) fun i ↦ ?_
    have hcomp : (fun a : X i ↦ (of (⟨i, a⟩ : Σ j, X j) : FreeLocallyConvexSpace (Σ j, X j))) =
        (fun w ↦ f i w) ∘ of :=
      funext fun x ↦ (map_of (⟨Sigma.mk i, continuous_sigmaMk⟩ : C(X i, Σ j, X j)) x).symm
    change @Continuous (X i) (FreeLocallyConvexSpace (Σ j, X j)) _
      (TauCeti.finalLocallyConvexTopology f) (fun a ↦ of ⟨i, a⟩)
    rw [hcomp]
    exact continuous_comp_custom (TauCeti.finalLocallyConvexTopology f)
      (TauCeti.FinalLocallyConvexTopology.continuous f i) continuous_of
  · exact (TauCeti.FinalLocallyConvexTopology.le_iff f instTopologicalSpace).mpr fun i ↦
      (map (⟨Sigma.mk i, continuous_sigmaMk⟩ : C(X i, Σ j, X j))).continuous

/-- A seminorm `p` on `FreeLocallyConvexSpace X` is continuous if `y ↦ p (of y - of x₀)` tends to
`0` at `x₀` for every `x₀ : X`. -/
theorem continuous_seminorm_of_continuous_sub {X : Type u} [TopologicalSpace X]
    (p : Seminorm ℝ (FreeLocallyConvexSpace X))
    (h : ∀ x₀ : X, Tendsto (fun x ↦ p (of x - of x₀)) (𝓝 x₀) (𝓝 0)) : Continuous p := by
  obtain ⟨hgrp, hsmul, hlc, hcont⟩ := seminorm_topology_props p
  have hof := seminorm_continuous_comp p (of : X → FreeLocallyConvexSpace X) h
  exact continuous_mono_dom (topologicalSpace_le _ hgrp hsmul hlc hof) hcont

/-- If `X` carries the discrete topology, every `ℝ`-seminorm on `FreeLocallyConvexSpace X` is
continuous. -/
theorem continuous_seminorm_of_discreteTopology {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] (p : Seminorm ℝ (FreeLocallyConvexSpace X)) : Continuous p :=
  continuous_seminorm_of_continuous_sub p fun x₀ ↦ by
    rw [nhds_discrete, tendsto_pure_left]
    intro s hs
    simpa [sub_self, map_zero] using mem_of_mem_nhds hs

end SumAndDiscrete

end FreeLocallyConvexSpace

/-! ### Concrete witnesses on `Bool` and `ℝ` -/

section Witnesses

private lemma not_t2Space_indiscrete_bool_lcs_aux : ¬ @T2Space Bool ⊤ := by
  let _ : TopologicalSpace Bool := ⊤
  intro hBool
  have hdisj : Disjoint (𝓝 (false : Bool)) (𝓝 true) := disjoint_nhds_nhds.mpr (by decide)
  rw [nhds_top, nhds_top] at hdisj
  exact top_ne_bot (disjoint_self.mp hdisj)

private lemma not_discreteTopology_real_lcs_aux : ¬ DiscreteTopology ℝ := by
  intro hR
  have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := isOpen_discrete _
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 rfl
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have heq : ε / 2 = 0 := hsub hmem
  linarith

namespace FreeLocallyConvexSpace

/-- If `FreeLocallyConvexSpace X` is Hausdorff, then `X` is Hausdorff. -/
theorem t2Space_of_t2Space {X : Type u} [TopologicalSpace X]
    [T2Space (FreeLocallyConvexSpace X)] : T2Space X :=
  T2Space.of_injective_continuous of_injective continuous_of

private theorem bool_witness :
    Nontrivial (FreeLocallyConvexSpace Bool) ∧ T2Space (FreeLocallyConvexSpace Bool) ∧
      IsClosedEmbedding (of : Bool → FreeLocallyConvexSpace Bool) ∧
      ∀ p : Seminorm ℝ (FreeLocallyConvexSpace Bool), Continuous p :=
  ⟨inferInstance, inferInstance, isClosedEmbedding_of, continuous_seminorm_of_discreteTopology⟩

/-- Negative witness on indiscrete `Bool`: `FreeLocallyConvexSpace` over indiscrete `Bool` is not
Hausdorff. -/
theorem not_t2Space_indiscrete_bool :
    ¬ @T2Space (@FreeLocallyConvexSpace Bool ⊤)
      (@FreeLocallyConvexSpace.instTopologicalSpace Bool ⊤) := fun hT2 ↦
  not_t2Space_indiscrete_bool_lcs_aux (@t2Space_of_t2Space Bool ⊤ hT2)

private theorem real_witness :
    Nontrivial (FreeLocallyConvexSpace ℝ) ∧ T2Space (FreeLocallyConvexSpace ℝ) ∧
      IsClosedEmbedding (of : ℝ → FreeLocallyConvexSpace ℝ) ∧
      ¬ DiscreteTopology (FreeLocallyConvexSpace ℝ) :=
  ⟨inferInstance, inferInstance, isClosedEmbedding_of, fun _ ↦
    not_discreteTopology_real_lcs_aux isEmbedding_of.discreteTopology⟩

end FreeLocallyConvexSpace

end Witnesses
