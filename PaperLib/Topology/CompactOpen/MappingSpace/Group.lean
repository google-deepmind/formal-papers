module

public import PaperLib.AlgebraicTopology.FundamentalGroup.FundamentalGroupoid.ConnectedComponents
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
public import TauCeti.Topology.MappingSpace.Evaluation
public import TauCeti.Topology.MappingSpace.Sphere.Group
public import TauCeti.Topology.MappingSpace.Sphere.PathComponent

import TauCeti.Topology.CompactOpen

/-!
# Topological-Group Mapping Spaces, Semidirect Splitting Laws, and Path Components

For a topological space `B` and a topological group `G`, the compact-open mapping space `C(B, G)`
carries pointwise group operations, an unconditional involutive inversion homeomorphism
`PaperLib.ContinuousMap.invHomeomorph`, and—whenever `B` is regular (or `G` is commutative)—a full
topological-group structure. Evaluation at a basepoint `b₀ : B` and constant maps form continuous
monoid homomorphisms splitting on `G`, with normal kernel `PaperLib.basedMapSubgroup B b₀` whose
underlying subtype `TauCeti.BasedMap B G b₀ 1` inherits group and topological-group structures.

Without any separation or compactness assumption on `B`, left translation identifies any two based
mapping fibers `TauCeti.BasedMap B G b₀ g₁ ≃ₜ TauCeti.BasedMap B G b₀ g₂`, and
`TauCeti.mappingSpaceEval b₀` is both an open map and a Hurewicz fibration in every test universe
via the global product homeomorphism
`TauCeti.mappingSpaceGroupHomeomorph b₀ : G × TauCeti.BasedMap B G b₀ 1 ≃ₜ C(B, G)`.
Under this decomposition, pointwise multiplication follows a conjugation-twisted semidirect law:
it is a group homomorphism if and only if every element of `G` commutes with all values taken by
based maps, upgrading to `PaperLib.mappingSpaceCommGroupContinuousMulEquiv` when `G` is
commutative, whereas on the connected non-abelian affine group `PaperLib.PosRealAffine`
(`ℝ_{>0} ⋉ ℝ`) over `Circle` it fails to preserve multiplication. Passing to `ZerothHomotopy`
yields canonical splittings of `π₀(C(B, G))` and `π₀(C(S^k, G)) ≃ π₀(G) × π_k(G, 1)` (`k ≥ 1`),
natural along continuous group homomorphisms `G →ₜ* H`.

## Main declarations

- `PaperLib.ContinuousMap.instInvolutiveInv`, `PaperLib.ContinuousMap.instContinuousInv`,
  `PaperLib.ContinuousMap.invHomeomorph`,
  `PaperLib.ContinuousMap.instContinuousMulOfRegularSpace`,
  `PaperLib.ContinuousMap.instIsTopologicalGroupOfRegularSpace`
- `PaperLib.mappingSpaceEvalMonoidHom`, `PaperLib.mappingSpaceConstMonoidHom`,
  `PaperLib.mappingSpaceEvalContinuousMonoidHom`,
  `PaperLib.mappingSpaceConstContinuousMonoidHom`,
  `PaperLib.basedMapSubgroup`, `PaperLib.isClosed_basedMapSubgroup`
- `PaperLib.BasedMap.instGroup`, `PaperLib.BasedMap.instCommGroup`,
  `PaperLib.BasedMap.invHomeomorph`,
  `PaperLib.BasedMap.instIsTopologicalGroupOfRegularSpace`,
  `PaperLib.BasedMap.instIsTopologicalGroupOfCommGroup`,
  `PaperLib.BasedMap.mapContinuousMonoidHom`, `PaperLib.BasedMap.leftTranslateHomeomorph`
- `PaperLib.isOpenMap_mappingSpaceEval_group`,
  `PaperLib.isHurewiczFibration_mappingSpaceEval_group`,
  `PaperLib.mappingSpaceGroupHomeomorph_mul`,
  `PaperLib.mappingSpaceGroupHomeomorph_map_mul_iff`,
  `PaperLib.mappingSpaceCommGroupContinuousMulEquiv`
- `PaperLib.PosRealAffine`, `PaperLib.PosRealAffine.circleLoop`,
  `PaperLib.exists_mappingSpaceGroupHomeomorph_circle_mul_ne`
- `PaperLib.ZerothHomotopy.prodEquiv`,
  `PaperLib.zerothHomotopyMappingSpaceGroupEquiv`,
  `PaperLib.zerothHomotopySphereGroupEquiv`,
  `PaperLib.sphereGroupHomeomorphIteratedLoopSpace_postcomp`,
  `PaperLib.zerothHomotopySphereGroupEquiv_postcomp`

## References

* W. Hurewicz, *On the concept of fiber space*, Proc. Natl. Acad. Sci. USA 41 (1955), 956–961,
  DOI `10.1073/pnas.41.11.956`.
* N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann / Addison-Wesley, 1966.
* G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61, Springer, 1978,
  DOI `10.1007/978-1-4612-6318-0`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
* A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*,
  Atlantis Studies in Mathematics 1, Atlantis Press, 2008, DOI `10.2991/978-94-91216-35-0`.
-/

public section

namespace PaperLib

open _root_.Topology TauCeti
open scoped unitInterval

/-! ### 1. Pointwise inversion and regular-source topological groups -/

namespace ContinuousMap

section ContinuousInv
variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G]

/-- Pointwise inversion on `C(B, G)` is continuous for every topological space `B` whenever
inversion on `G` is continuous, as postcomposition with `Inv.inv`. -/
@[to_additive /-- Pointwise negation on `C(B, G)` is continuous for every topological space `B`
whenever negation on `G` is continuous, as postcomposition with `Neg.neg`. -/]
scoped instance instContinuousInv [Inv G] [ContinuousInv G] : ContinuousInv C(B, G) where
  continuous_inv := _root_.ContinuousMap.continuous_postcomp ⟨Inv.inv, continuous_inv⟩

/-- Pointwise inversion on `C(B, G)` is involutive whenever `G` has continuous involutive
inversion. -/
@[to_additive /-- Pointwise negation on `C(B, G)` is involutive whenever `G` has continuous
involutive negation. -/]
scoped instance instInvolutiveInv [InvolutiveInv G] [ContinuousInv G] : InvolutiveInv C(B, G) where
  inv_inv f := _root_.ContinuousMap.ext fun x ↦ inv_inv (f x)
end ContinuousInv

section InvHomeomorph
variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G] [InvolutiveInv G]
  [ContinuousInv G]

/-- Pointwise inversion as an involutive self-homeomorphism of `C(B, G)` for any space `B`. -/
@[to_additive /-- Pointwise negation as an involutive self-homeomorphism of `C(B, G)` for any
space `B`. -/]
def invHomeomorph : C(B, G) ≃ₜ C(B, G) :=
  ⟨⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩, continuous_inv, continuous_inv⟩

/-- Underlying-function formula for `PaperLib.ContinuousMap.invHomeomorph`. -/
@[to_additive /-- Underlying-function formula for `PaperLib.ContinuousMap.negHomeomorph`. -/]
theorem invHomeomorph_def : (invHomeomorph : C(B, G) → C(B, G)) = Inv.inv := by rfl

@[to_additive (attr := simp, grind =)]
theorem invHomeomorph_apply (f : C(B, G)) : invHomeomorph f = f⁻¹ := by rfl

@[to_additive (attr := simp, grind =)]
theorem invHomeomorph_symm : (invHomeomorph : C(B, G) ≃ₜ C(B, G)).symm = invHomeomorph := by rfl

@[to_additive (attr := simp, grind =)]
theorem invHomeomorph_trans_self :
    (invHomeomorph : C(B, G) ≃ₜ C(B, G)).trans invHomeomorph = Homeomorph.refl C(B, G) :=
  Homeomorph.ext inv_inv
end InvHomeomorph

section RegularSpace
variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G] [RegularSpace B]

/-- Pointwise multiplication on `C(B, G)` is continuous whenever `B` is regular and `G` has
continuous multiplication. -/
@[to_additive /-- Pointwise addition on `C(B, G)` is continuous whenever `B` is regular and `G`
has continuous addition. -/]
scoped instance instContinuousMulOfRegularSpace [Mul G] [ContinuousMul G] :
    ContinuousMul C(B, G) where
  continuous_mul :=
    (_root_.ContinuousMap.continuous_postcomp ⟨fun p : G × G ↦ p.1 * p.2, continuous_mul⟩).comp
      _root_.ContinuousMap.continuous_prodMk'

/-- For any regular source space `B` and topological group `G`, `C(B, G)` is a topological group. -/
@[to_additive /-- For any regular source space `B` and topological additive group `G`, `C(B, G)`
is a topological additive group. -/]
scoped instance instIsTopologicalGroupOfRegularSpace [Group G] [IsTopologicalGroup G] :
    IsTopologicalGroup C(B, G) where
end RegularSpace

end ContinuousMap

/-! ### 2. Evaluation and constant monoid homomorphisms and the based mapping subgroup -/

section ConstMonoidHom
variable {G : Type*} [TopologicalSpace G] [Monoid G] [ContinuousMul G]

/-- Constant maps bundled as a monoid homomorphism `G →* C(B, G)`. -/
def mappingSpaceConstMonoidHom (B : Type*) [TopologicalSpace B] : G →* C(B, G) :=
  ⟨⟨_root_.ContinuousMap.const B, rfl⟩, fun _ _ ↦ rfl⟩

/-- Underlying-function formula for `PaperLib.mappingSpaceConstMonoidHom`. -/
theorem mappingSpaceConstMonoidHom_def (B : Type*) [TopologicalSpace B] :
    (mappingSpaceConstMonoidHom B : G → C(B, G)) = _root_.ContinuousMap.const B := by rfl

@[simp, grind =]
theorem mappingSpaceConstMonoidHom_apply (B : Type*) [TopologicalSpace B] (g : G) :
    mappingSpaceConstMonoidHom B g = _root_.ContinuousMap.const B g := by rfl

/-- The constant-map monoid homomorphism `G →* C(B, G)` is continuous. -/
theorem continuous_mappingSpaceConstMonoidHom (B : Type*) [TopologicalSpace B] :
    Continuous (mappingSpaceConstMonoidHom (G := G) B) := _root_.ContinuousMap.continuous_const'

/-- Constant maps bundled as a continuous monoid homomorphism `G →ₜ* C(B, G)`. -/
def mappingSpaceConstContinuousMonoidHom (B : Type*) [TopologicalSpace B] : G →ₜ* C(B, G) :=
  ⟨mappingSpaceConstMonoidHom B, _root_.ContinuousMap.continuous_const'⟩

/-- Underlying-function formula for `PaperLib.mappingSpaceConstContinuousMonoidHom`. -/
theorem mappingSpaceConstContinuousMonoidHom_def (B : Type*) [TopologicalSpace B] :
    (mappingSpaceConstContinuousMonoidHom B : G → C(B, G)) = _root_.ContinuousMap.const B := by rfl

@[simp, grind =] theorem mappingSpaceConstContinuousMonoidHom_apply
    (B : Type*) [TopologicalSpace B] (g : G) :
    mappingSpaceConstContinuousMonoidHom B g = _root_.ContinuousMap.const B g := by rfl

@[simp, grind =] theorem coe_toMonoidHom_mappingSpaceConstContinuousMonoidHom
    (B : Type*) [TopologicalSpace B] :
    (mappingSpaceConstContinuousMonoidHom (G := G) B : G →* C(B, G)) =
      mappingSpaceConstMonoidHom B := by rfl

@[simp, grind =] theorem coe_toContinuousMap_mappingSpaceConstContinuousMonoidHom
    (B : Type*) [TopologicalSpace B] :
    (mappingSpaceConstContinuousMonoidHom (G := G) B).toContinuousMap =
      _root_.ContinuousMap.const' := by rfl
end ConstMonoidHom

section EvalMonoidHom
variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G] [Monoid G] [ContinuousMul G]

/-- Evaluation at a basepoint `b₀ : B` bundled as a monoid homomorphism `C(B, G) →* G`. -/
def mappingSpaceEvalMonoidHom (b₀ : B) : C(B, G) →* G :=
  ⟨⟨fun f ↦ f b₀, rfl⟩, fun _ _ ↦ rfl⟩

/-- Underlying-function formula for `PaperLib.mappingSpaceEvalMonoidHom`. -/
theorem mappingSpaceEvalMonoidHom_def (b₀ : B) :
    (mappingSpaceEvalMonoidHom b₀ : C(B, G) → G) = fun f ↦ f b₀ := by rfl

@[simp, grind =] theorem mappingSpaceEvalMonoidHom_apply (b₀ : B) (f : C(B, G)) :
    mappingSpaceEvalMonoidHom b₀ f = f b₀ := by rfl

/-- Evaluation at `b₀` as a monoid homomorphism is continuous for the compact-open topology. -/
theorem continuous_mappingSpaceEvalMonoidHom (b₀ : B) :
    Continuous (mappingSpaceEvalMonoidHom (G := G) b₀) := continuous_eval_const b₀

/-- Constant maps split evaluation at `b₀` as monoid homomorphisms. -/
@[simp, grind =] theorem mappingSpaceEvalMonoidHom_comp_constMonoidHom (b₀ : B) :
    (mappingSpaceEvalMonoidHom b₀).comp (mappingSpaceConstMonoidHom (G := G) B) =
      MonoidHom.id G := by ext g; rfl

/-- Evaluation at any basepoint `b₀ : B` is surjective onto `G`. -/
theorem mappingSpaceEvalMonoidHom_surjective (b₀ : B) :
    Function.Surjective (mappingSpaceEvalMonoidHom (G := G) b₀) :=
  fun g ↦ ⟨_root_.ContinuousMap.const B g, rfl⟩

/-- When `B` is nonempty, `PaperLib.mappingSpaceConstMonoidHom B : G →* C(B, G)` is injective. -/
theorem mappingSpaceConstMonoidHom_injective [Nonempty B] :
    Function.Injective (mappingSpaceConstMonoidHom (G := G) B) :=
  fun _ _ h ↦ DFunLike.congr_fun h (Classical.arbitrary B)

/-- Evaluation at `b₀ : B` bundled as a continuous monoid homomorphism `C(B, G) →ₜ* G`. -/
def mappingSpaceEvalContinuousMonoidHom (b₀ : B) : C(B, G) →ₜ* G :=
  ⟨mappingSpaceEvalMonoidHom b₀, continuous_eval_const b₀⟩

/-- Underlying-function formula for `PaperLib.mappingSpaceEvalContinuousMonoidHom`. -/
theorem mappingSpaceEvalContinuousMonoidHom_def (b₀ : B) :
    (mappingSpaceEvalContinuousMonoidHom b₀ : C(B, G) → G) = fun f ↦ f b₀ := by rfl

@[simp, grind =] theorem mappingSpaceEvalContinuousMonoidHom_apply (b₀ : B) (f : C(B, G)) :
    mappingSpaceEvalContinuousMonoidHom b₀ f = f b₀ := by rfl

@[simp, grind =] theorem coe_toMonoidHom_mappingSpaceEvalContinuousMonoidHom (b₀ : B) :
    (mappingSpaceEvalContinuousMonoidHom (G := G) b₀ : C(B, G) →* G) =
      mappingSpaceEvalMonoidHom b₀ := by rfl

@[simp, grind =] theorem coe_toContinuousMap_mappingSpaceEvalContinuousMonoidHom (b₀ : B) :
    (mappingSpaceEvalContinuousMonoidHom (G := G) b₀).toContinuousMap = mappingSpaceEval b₀ := by
  ext f; simp

/-- Constant maps split evaluation at `b₀` as continuous monoid homomorphisms. -/
@[simp, grind =]
theorem mappingSpaceEvalContinuousMonoidHom_comp_constContinuousMonoidHom (b₀ : B) :
    (mappingSpaceEvalContinuousMonoidHom b₀).comp
      (mappingSpaceConstContinuousMonoidHom (G := G) B) = ContinuousMonoidHom.id G := by
  ext g; rfl

/-- When `B` is nonempty, `PaperLib.mappingSpaceConstContinuousMonoidHom B : G →ₜ* C(B, G)` is
injective. -/
theorem mappingSpaceConstContinuousMonoidHom_injective [Nonempty B] :
    Function.Injective (mappingSpaceConstContinuousMonoidHom (G := G) B) :=
  mappingSpaceConstMonoidHom_injective
end EvalMonoidHom

section BasedSubgroup
variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- The normal subgroup of `C(B, G)` consisting of continuous maps sending `b₀` to `1`, defined as
the kernel of evaluation at `b₀`. -/
def basedMapSubgroup (B : Type*) [TopologicalSpace B] (b₀ : B) : Subgroup C(B, G) :=
  (MonoidHom.mk' (fun f : C(B, G) ↦ f b₀) fun _ _ ↦ rfl).ker

/-- Underlying-set formula for `PaperLib.basedMapSubgroup`. -/
theorem basedMapSubgroup_def (B : Type*) [TopologicalSpace B] (b₀ : B) :
    (basedMapSubgroup (G := G) B b₀ : Set C(B, G)) = {f : C(B, G) | f b₀ = 1} := by rfl

@[simp, grind =] theorem mem_basedMapSubgroup_iff {B : Type*} [TopologicalSpace B] {b₀ : B}
    {f : C(B, G)} : f ∈ basedMapSubgroup B b₀ ↔ f b₀ = 1 := Iff.rfl

/-- The based mapping subgroup `PaperLib.basedMapSubgroup B b₀` is normal in `C(B, G)`. -/
instance instNormalBasedMapSubgroup (B : Type*) [TopologicalSpace B] (b₀ : B) :
    (basedMapSubgroup (G := G) B b₀).Normal := MonoidHom.normal_ker _

/-- Whenever `G` is a `T₁` space, `PaperLib.basedMapSubgroup B b₀` is a closed subgroup of
`C(B, G)`. -/
theorem isClosed_basedMapSubgroup [T1Space G] (B : Type*) [TopologicalSpace B] (b₀ : B) :
    IsClosed (basedMapSubgroup (G := G) B b₀ : Set C(B, G)) := by
  change IsClosed ((fun f : C(B, G) ↦ f b₀) ⁻¹' {1})
  exact isClosed_singleton.preimage (continuous_eval_const b₀)
end BasedSubgroup

open scoped PaperLib.ContinuousMap

namespace BasedMap

section One
variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G] [One G] {b₀ : B}
/-- Identity element of `TauCeti.BasedMap B G b₀ 1`, given by the constant map at `1`. -/
scoped instance instOne : One (TauCeti.BasedMap B G b₀ 1) := ⟨⟨1, rfl⟩⟩

@[simp] theorem val_one : (1 : TauCeti.BasedMap B G b₀ 1).val = 1 := by rfl
end One

section Group
variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {b₀ : B}

/-- Pointwise multiplication on `TauCeti.BasedMap B G b₀ 1`. -/
scoped instance instMul : Mul (TauCeti.BasedMap B G b₀ 1) :=
  ⟨fun f g ↦ ⟨f.val * g.val, by simp [f.property, g.property]⟩⟩

/-- Pointwise inversion on `TauCeti.BasedMap B G b₀ 1`. -/
scoped instance instInv : Inv (TauCeti.BasedMap B G b₀ 1) :=
    ⟨fun f ↦ ⟨f.val⁻¹, by simp [f.property]⟩⟩

/-- Pointwise division on `TauCeti.BasedMap B G b₀ 1`. -/
scoped instance instDiv : Div (TauCeti.BasedMap B G b₀ 1) :=
  ⟨fun f g ↦ ⟨f.val / g.val, by simp [f.property, g.property]⟩⟩

/-- Pointwise natural-number power on `TauCeti.BasedMap B G b₀ 1`. -/
scoped instance instPow : Pow (TauCeti.BasedMap B G b₀ 1) ℕ :=
  ⟨fun f n ↦ ⟨f.val ^ n, by simp [f.property]⟩⟩

/-- Pointwise integer power on `TauCeti.BasedMap B G b₀ 1`. -/
scoped instance instZPow : Pow (TauCeti.BasedMap B G b₀ 1) ℤ :=
  ⟨fun f z ↦ ⟨f.val ^ z, by simp [f.property]⟩⟩

@[simp, grind =] theorem val_mul (f g : TauCeti.BasedMap B G b₀ 1) :
    (f * g).val = f.val * g.val := by rfl

@[simp, grind =] theorem val_inv (f : TauCeti.BasedMap B G b₀ 1) : (f⁻¹).val = f.val⁻¹ := by rfl

@[simp, grind =] theorem val_div (f g : TauCeti.BasedMap B G b₀ 1) :
    (f / g).val = f.val / g.val := by rfl

@[simp, grind =] theorem val_pow (f : TauCeti.BasedMap B G b₀ 1) (n : ℕ) :
    (f ^ n).val = f.val ^ n := by rfl

@[simp, grind =] theorem val_zpow (f : TauCeti.BasedMap B G b₀ 1) (z : ℤ) :
    (f ^ z).val = f.val ^ z := by rfl

/-- Pointwise group structure on `TauCeti.BasedMap B G b₀ 1`. -/
scoped instance instGroup : Group (TauCeti.BasedMap B G b₀ 1) :=
  Subtype.coe_injective.group _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise inversion on `TauCeti.BasedMap B G b₀ 1` is continuous for every topological space
`B`. -/
scoped instance instContinuousInv : ContinuousInv (TauCeti.BasedMap B G b₀ 1) where
  continuous_inv := (continuous_inv.comp continuous_subtypeVal).subtype_mk _

/-- Pointwise inversion as an involutive self-homeomorphism of `TauCeti.BasedMap B G b₀ 1` for any
topological space `B`. -/
def invHomeomorph : TauCeti.BasedMap B G b₀ 1 ≃ₜ TauCeti.BasedMap B G b₀ 1 :=
  ⟨⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩, continuous_inv, continuous_inv⟩

/-- Underlying-function formula for `PaperLib.BasedMap.invHomeomorph`. -/
theorem invHomeomorph_def :
    (invHomeomorph : TauCeti.BasedMap B G b₀ 1 → TauCeti.BasedMap B G b₀ 1) = Inv.inv := by rfl

@[simp, grind =] theorem invHomeomorph_apply (f : TauCeti.BasedMap B G b₀ 1) :
    invHomeomorph f = f⁻¹ := by rfl

@[simp, grind =] theorem invHomeomorph_symm :
    (invHomeomorph : TauCeti.BasedMap B G b₀ 1 ≃ₜ TauCeti.BasedMap B G b₀ 1).symm =
      invHomeomorph := by rfl

@[simp, grind =] theorem invHomeomorph_trans_self :
    (invHomeomorph : TauCeti.BasedMap B G b₀ 1 ≃ₜ TauCeti.BasedMap B G b₀ 1).trans invHomeomorph =
      Homeomorph.refl (TauCeti.BasedMap B G b₀ 1) := Homeomorph.ext inv_inv

/-- When the source space `B` is regular, multiplication on `TauCeti.BasedMap B G b₀ 1` is
continuous. -/
scoped instance instContinuousMulOfRegularSpace [RegularSpace B] :
    ContinuousMul (TauCeti.BasedMap B G b₀ 1) where
  continuous_mul := (continuous_fst.subtypeVal.mul continuous_snd.subtypeVal).subtype_mk _

/-- When the source space `B` is regular, `TauCeti.BasedMap B G b₀ 1` is a topological group. -/
scoped instance instIsTopologicalGroupOfRegularSpace [RegularSpace B] :
    IsTopologicalGroup (TauCeti.BasedMap B G b₀ 1) where
end Group

section CommGroup
variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G] [CommGroup G]
  [IsTopologicalGroup G] {b₀ : B}

/-- Pointwise commutative group structure on `TauCeti.BasedMap B G b₀ 1` when `G` is
commutative. -/
scoped instance instCommGroup : CommGroup (TauCeti.BasedMap B G b₀ 1) :=
  { instGroup with mul_comm f g := Subtype.ext <| mul_comm f.val g.val }

/-- When `G` is a commutative topological group, multiplication on `TauCeti.BasedMap B G b₀ 1` is
continuous for every topological space `B`. -/
scoped instance instContinuousMulOfCommGroup : ContinuousMul (TauCeti.BasedMap B G b₀ 1) where
  continuous_mul := (continuous_fst.subtypeVal.mul continuous_snd.subtypeVal).subtype_mk _

/-- When `G` is a commutative topological group, `TauCeti.BasedMap B G b₀ 1` is a topological group
for every topological space `B`. -/
scoped instance instIsTopologicalGroupOfCommGroup :
    IsTopologicalGroup (TauCeti.BasedMap B G b₀ 1) where
end CommGroup

section Functoriality
variable {B G H K : Type*} [TopologicalSpace B]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
  [TopologicalSpace K] [Group K] [IsTopologicalGroup K] {b₀ : B}

/-- Postcomposition by a continuous group homomorphism `φ : G →ₜ* H` induces a continuous monoid
homomorphism `TauCeti.BasedMap B G b₀ 1 →ₜ* TauCeti.BasedMap B H b₀ 1` for every space `B`. -/
def mapContinuousMonoidHom (φ : G →ₜ* H) :
    TauCeti.BasedMap B G b₀ 1 →ₜ* TauCeti.BasedMap B H b₀ 1 where
  toFun := TauCeti.BasedMap.map φ.toContinuousMap (map_one φ)
  map_one' := by apply Subtype.ext; ext b; simp
  map_mul' f₁ f₂ := by apply Subtype.ext; ext b; simp
  continuous_toFun := TauCeti.BasedMap.continuous_map φ.toContinuousMap (map_one φ)

/-- Underlying-function formula for `PaperLib.BasedMap.mapContinuousMonoidHom`. -/
theorem mapContinuousMonoidHom_def (φ : G →ₜ* H) :
    (mapContinuousMonoidHom φ : TauCeti.BasedMap B G b₀ 1 → TauCeti.BasedMap B H b₀ 1) =
      TauCeti.BasedMap.map φ.toContinuousMap (map_one φ) := by rfl

@[simp, grind =] theorem val_mapContinuousMonoidHom (φ : G →ₜ* H) (f : TauCeti.BasedMap B G b₀ 1) :
    (mapContinuousMonoidHom φ f).val = φ.toContinuousMap.comp f.val := by
  ext b; exact TauCeti.BasedMap.map_apply φ.toContinuousMap (map_one φ) f b

@[simp, grind =] theorem mapContinuousMonoidHom_id :
    mapContinuousMonoidHom (B := B) (b₀ := b₀) (ContinuousMonoidHom.id G) =
      ContinuousMonoidHom.id (TauCeti.BasedMap B G b₀ 1) := by
  ext f : 1; apply Subtype.ext; ext b; simp

@[simp, grind =] theorem mapContinuousMonoidHom_comp (ψ : H →ₜ* K) (φ : G →ₜ* H) :
    mapContinuousMonoidHom (B := B) (b₀ := b₀) (ψ.comp φ) =
      (mapContinuousMonoidHom ψ).comp (mapContinuousMonoidHom φ) := by
  ext f : 1; apply Subtype.ext; ext b; simp
end Functoriality

/-! ### 3. Fiber left-translation homeomorphisms -/

section LeftTranslate
variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- Left translation by `g₂ * g₁⁻¹` identifies the evaluation fiber `TauCeti.BasedMap B G b₀ g₁`
homeomorphically with `TauCeti.BasedMap B G b₀ g₂` for any space `B` and topological group `G`. -/
def leftTranslateHomeomorph (b₀ : B) (g₁ g₂ : G) :
    TauCeti.BasedMap B G b₀ g₁ ≃ₜ TauCeti.BasedMap B G b₀ g₂ where
  toFun f := ⟨_root_.ContinuousMap.const B (g₂ * g₁⁻¹) * f.val, by simp [f.property]⟩
  invFun f := ⟨_root_.ContinuousMap.const B (g₁ * g₂⁻¹) * f.val, by simp [f.property]⟩
  left_inv f := by apply Subtype.ext; ext b; simp [mul_assoc]
  right_inv f := by apply Subtype.ext; ext b; simp [mul_assoc]
  continuous_toFun :=
    ((_root_.ContinuousMap.continuous_postcomp
      ⟨fun x ↦ g₂ * g₁⁻¹ * x, continuous_const.mul continuous_id⟩).comp
      continuous_subtypeVal).subtype_mk fun f ↦ by simp [f.property]
  continuous_invFun :=
    ((_root_.ContinuousMap.continuous_postcomp
      ⟨fun x ↦ g₁ * g₂⁻¹ * x, continuous_const.mul continuous_id⟩).comp
      continuous_subtypeVal).subtype_mk fun f ↦ by simp [f.property]

/-- Underlying-function formula for `PaperLib.BasedMap.leftTranslateHomeomorph`. -/
theorem leftTranslateHomeomorph_def (b₀ : B) (g₁ g₂ : G) :
    (leftTranslateHomeomorph b₀ g₁ g₂ :
        TauCeti.BasedMap B G b₀ g₁ → TauCeti.BasedMap B G b₀ g₂) =
      fun f ↦ ⟨_root_.ContinuousMap.const B (g₂ * g₁⁻¹) * f.val, by simp [f.property]⟩ := by rfl

@[simp, grind =] theorem leftTranslateHomeomorph_apply
    (b₀ : B) (g₁ g₂ : G) (f : TauCeti.BasedMap B G b₀ g₁) :
    (leftTranslateHomeomorph b₀ g₁ g₂ f).val =
      _root_.ContinuousMap.const B (g₂ * g₁⁻¹) * f.val := by rfl

/-- Inverting `PaperLib.BasedMap.leftTranslateHomeomorph b₀ g₁ g₂` swaps `g₁` and `g₂`. -/
@[simp, grind =] theorem leftTranslateHomeomorph_symm (b₀ : B) (g₁ g₂ : G) :
    (leftTranslateHomeomorph b₀ g₁ g₂).symm = leftTranslateHomeomorph b₀ g₂ g₁ := by rfl

/-- Left translation from `g` to `g` is `Homeomorph.refl` on `TauCeti.BasedMap B G b₀ g`. -/
@[simp, grind =] theorem leftTranslateHomeomorph_refl (b₀ : B) (g : G) :
    leftTranslateHomeomorph b₀ g g = Homeomorph.refl (TauCeti.BasedMap B G b₀ g) := by
  ext f : 1; apply Subtype.ext; ext b; simp

/-- Groupoid composition law for `PaperLib.BasedMap.leftTranslateHomeomorph` across
`g₁, g₂, g₃ : G`. -/
@[simp, grind =] theorem leftTranslateHomeomorph_trans (b₀ : B) (g₁ g₂ g₃ : G) :
    (leftTranslateHomeomorph b₀ g₁ g₂).trans (leftTranslateHomeomorph b₀ g₂ g₃) =
      leftTranslateHomeomorph b₀ g₁ g₃ := by
  ext f : 1; apply Subtype.ext; ext b; simp [mul_assoc]
end LeftTranslate

end BasedMap

open scoped PaperLib.ContinuousMap PaperLib.BasedMap

/-! ### 4. Openness, Hurewicz fibration property, and semidirect multiplication law -/

section EvaluationAndSemidirect
universe w
variable {B Y G H : Type*} [TopologicalSpace B] [TopologicalSpace Y]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

/-- Evaluation at `b₀` factors as the first product projection after the inverse of
`TauCeti.mappingSpaceGroupHomeomorph b₀`. -/
theorem fst_comp_mappingSpaceGroupHomeomorph_symm (b₀ : B) :
    Prod.fst ∘ (mappingSpaceGroupHomeomorph (G := G) b₀).symm = mappingSpaceEval b₀ := by
  funext f; simp

/-- For every topological space `B` and topological group `G`, evaluation
`TauCeti.mappingSpaceEval b₀ : C(B, G) → G` is an open map. -/
theorem isOpenMap_mappingSpaceEval_group (b₀ : B) :
    IsOpenMap (mappingSpaceEval (X := G) b₀) :=
  fst_comp_mappingSpaceGroupHomeomorph_symm (G := G) b₀ ▸
    isOpenMap_fst.comp (mappingSpaceGroupHomeomorph b₀).symm.isOpenMap

/-- For every topological space `B` and topological group `G`, evaluation
`TauCeti.mappingSpaceEval b₀ : C(B, G) → G` is a Hurewicz fibration for test spaces in any
universe `w`. -/
theorem isHurewiczFibration_mappingSpaceEval_group (b₀ : B) :
    IsHurewiczFibration.{w} (mappingSpaceEval (X := G) b₀) :=
  fst_comp_mappingSpaceGroupHomeomorph_symm (G := G) b₀ ▸
    (isHurewiczFibration_fst (TauCeti.BasedMap B G b₀ 1)).comp_homeomorph
      (mappingSpaceGroupHomeomorph b₀).symm

/-- `TauCeti.mappingSpaceGroupHomeomorph b₀` carries the identity `(1, 1)` to `1 : C(B, G)`. -/
@[grind =] theorem mappingSpaceGroupHomeomorph_one (b₀ : B) :
    mappingSpaceGroupHomeomorph (G := G) b₀ 1 = 1 := by ext b; simp

/-- Forward naturality of `TauCeti.mappingSpaceGroupHomeomorph` under precomposition by a pointed
continuous map `h : C(Y, B)` with `h y₀ = b₀`. -/
theorem mappingSpaceGroupHomeomorph_comp (b₀ : B) (y₀ : Y) (h : C(Y, B)) (hh : h y₀ = b₀)
    (p : G × TauCeti.BasedMap B G b₀ 1) :
    (mappingSpaceGroupHomeomorph b₀ p).comp h =
      mappingSpaceGroupHomeomorph y₀ (p.1, ⟨p.2.val.comp h, by simp [hh, p.2.property]⟩) := by
          ext y; simp

/-- Forward naturality of `TauCeti.mappingSpaceGroupHomeomorph` under postcomposition by a
continuous group homomorphism `φ : G →ₜ* H`. -/
theorem mappingSpaceGroupHomeomorph_postcomp (b₀ : B) (φ : G →ₜ* H)
    (p : G × TauCeti.BasedMap B G b₀ 1) :
    φ.toContinuousMap.comp (mappingSpaceGroupHomeomorph b₀ p) =
      mappingSpaceGroupHomeomorph b₀ (φ p.1, BasedMap.mapContinuousMonoidHom φ p.2) := by
  ext b; simp

/-- Semidirect multiplication law under `TauCeti.mappingSpaceGroupHomeomorph b₀`: pointwise
multiplication in `C(B, G)` conjugates the first based factor by `q.1⁻¹` on the left and `q.1` on
the right. -/
theorem mappingSpaceGroupHomeomorph_mul (b₀ : B) (p q : G × TauCeti.BasedMap B G b₀ 1) :
    mappingSpaceGroupHomeomorph b₀ p * mappingSpaceGroupHomeomorph b₀ q =
      mappingSpaceGroupHomeomorph b₀
        (p.1 * q.1, ⟨_root_.ContinuousMap.const B q.1⁻¹ * p.2.val *
          _root_.ContinuousMap.const B q.1 * q.2.val,
          by simp [p.2.property, q.2.property]⟩) := by ext b; simp [mul_assoc]

/-- `TauCeti.mappingSpaceGroupHomeomorph b₀` preserves multiplication on all pairs if and only if
every element of `G` commutes with every value taken by every map in `TauCeti.BasedMap B G b₀ 1`. -/
theorem mappingSpaceGroupHomeomorph_map_mul_iff (b₀ : B) :
    (∀ p q : G × TauCeti.BasedMap B G b₀ 1,
      mappingSpaceGroupHomeomorph b₀ (p * q) =
        mappingSpaceGroupHomeomorph b₀ p * mappingSpaceGroupHomeomorph b₀ q) ↔
      ∀ (g : G) (f : TauCeti.BasedMap B G b₀ 1) (b : B), f.val b * g = g * f.val b := by
  refine ⟨fun hmul g f b ↦ ?_, fun hcomm p q ↦ ?_⟩
  · simpa using (DFunLike.congr_fun (hmul (1, f) (g, 1)) b).symm
  · ext b
    simp only [Prod.fst_mul, Prod.snd_mul, mappingSpaceGroupHomeomorph_apply,
      BasedMap.val_mul, mul_apply, _root_.ContinuousMap.const_apply]
    calc
      p.1 * q.1 * (p.2.val b * q.2.val b) = p.1 * (q.1 * p.2.val b) * q.2.val b := by group
      _ = p.1 * (p.2.val b * q.1) * q.2.val b := by rw [hcomm q.1 p.2 b]
      _ = p.1 * p.2.val b * (q.1 * q.2.val b) := by group
end EvaluationAndSemidirect

section CommGroupEquiv
variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G] [CommGroup G]
  [IsTopologicalGroup G]

/-- When `G` is a commutative topological group, `TauCeti.mappingSpaceGroupHomeomorph b₀` upgrades
to a topological-group isomorphism `G × TauCeti.BasedMap B G b₀ 1 ≃ₜ* C(B, G)` for any space `B`. -/
def mappingSpaceCommGroupContinuousMulEquiv (b₀ : B) :
    G × TauCeti.BasedMap B G b₀ 1 ≃ₜ* C(B, G) :=
  ContinuousMulEquiv.mk' (mappingSpaceGroupHomeomorph b₀) fun p q ↦ by
    ext b; simp [mul_assoc, mul_left_comm]

/-- Underlying-function formula for `PaperLib.mappingSpaceCommGroupContinuousMulEquiv`. -/
theorem mappingSpaceCommGroupContinuousMulEquiv_def (b₀ : B) :
    (mappingSpaceCommGroupContinuousMulEquiv b₀ :
        G × TauCeti.BasedMap B G b₀ 1 → C(B, G)) =
      mappingSpaceGroupHomeomorph b₀ := by rfl

@[simp, grind =] theorem mappingSpaceCommGroupContinuousMulEquiv_toHomeomorph (b₀ : B) :
    (mappingSpaceCommGroupContinuousMulEquiv (G := G) b₀).toHomeomorph =
      mappingSpaceGroupHomeomorph b₀ := by rfl

@[simp, grind =] theorem mappingSpaceCommGroupContinuousMulEquiv_apply
    (b₀ : B) (p : G × TauCeti.BasedMap B G b₀ 1) :
    mappingSpaceCommGroupContinuousMulEquiv b₀ p =
      _root_.ContinuousMap.const B p.1 * p.2.val := by
  simp [mappingSpaceCommGroupContinuousMulEquiv]

@[simp, grind =] theorem mappingSpaceCommGroupContinuousMulEquiv_symm_fst
    (b₀ : B) (f : C(B, G)) :
    ((mappingSpaceCommGroupContinuousMulEquiv b₀).symm f).1 = f b₀ := by
  change ((mappingSpaceGroupHomeomorph b₀).symm f).1 = f b₀; simp

@[simp, grind =] theorem mappingSpaceCommGroupContinuousMulEquiv_symm_snd_val
    (b₀ : B) (f : C(B, G)) :
    ((mappingSpaceCommGroupContinuousMulEquiv b₀).symm f).2.val =
      _root_.ContinuousMap.const B (f b₀)⁻¹ * f := by
  change ((mappingSpaceGroupHomeomorph b₀).symm f).2.val =
    _root_.ContinuousMap.const B (f b₀)⁻¹ * f; simp
end CommGroupEquiv

/-! ### 5. Connected non-abelian affine group sharpness witness on `Circle` -/

/-- The connected non-abelian real affine group `ℝ_{>0} ⋉ ℝ` of orientation-preserving affine
transformations `(a, b)` (`0 < a`, `b : ℝ`) with composition
`(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, b₁ + a₁ * b₂)`. -/
@[expose] def PosRealAffine : Type := {a : ℝ // 0 < a} × ℝ

namespace PosRealAffine

/-- Product topology on `PaperLib.PosRealAffine` inherited from `{a : ℝ // 0 < a} × ℝ`. -/
instance instTopologicalSpace : TopologicalSpace PosRealAffine :=
  inferInstanceAs (TopologicalSpace ({a : ℝ // 0 < a} × ℝ))

/-- Canonical homeomorphism identifying `PaperLib.PosRealAffine` with `{a : ℝ // 0 < a} × ℝ`. -/
def homeomorphProd : PosRealAffine ≃ₜ {a : ℝ // 0 < a} × ℝ :=
  Homeomorph.refl ({a : ℝ // 0 < a} × ℝ)

/-- Underlying-function formula for `PaperLib.PosRealAffine.homeomorphProd`. -/
theorem homeomorphProd_def :
    (homeomorphProd : PosRealAffine → {a : ℝ // 0 < a} × ℝ) = id := by rfl

@[simp, grind =] theorem homeomorphProd_apply (p : PosRealAffine) :
    homeomorphProd p = p := by rfl

@[simp, grind =] theorem homeomorphProd_symm_apply (p : {a : ℝ // 0 < a} × ℝ) :
    homeomorphProd.symm p = p := by rfl

/-- Coordinatewise extensionality on `PaperLib.PosRealAffine`. -/
@[ext] theorem ext {p q : PosRealAffine} (h₁ : (p.1 : ℝ) = q.1) (h₂ : p.2 = q.2) : p = q :=
  Prod.ext (Subtype.ext h₁) h₂

/-- Identity affine transformation `(1, 0)`. -/
noncomputable instance instOne : One PosRealAffine := ⟨(⟨1, zero_lt_one⟩, 0)⟩

/-- Semidirect affine multiplication `(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, b₁ + a₁ * b₂)`. -/
noncomputable instance instMul : Mul PosRealAffine :=
  ⟨fun p q ↦ (⟨p.1.val * q.1.val, mul_pos p.1.property q.1.property⟩, p.2 + p.1.val * q.2)⟩

/-- Affine group inverse `(a, b)⁻¹ = (a⁻¹, -a⁻¹ * b)`. -/
noncomputable instance instInv : Inv PosRealAffine :=
  ⟨fun p ↦ (⟨p.1.val⁻¹, inv_pos.mpr p.1.property⟩, -p.1.val⁻¹ * p.2)⟩

@[simp, grind =] theorem one_fst_val : ((1 : PosRealAffine).1 : ℝ) = 1 := by rfl

@[simp, grind =] theorem one_snd : (1 : PosRealAffine).2 = 0 := by rfl

@[simp, grind =] theorem mul_fst_val (p q : PosRealAffine) : ((p * q).1 : ℝ) = p.1 * q.1 := by rfl

@[simp, grind =] theorem mul_snd (p q : PosRealAffine) : (p * q).2 = p.2 + p.1 * q.2 := by rfl

@[simp, grind =] theorem inv_fst_val (p : PosRealAffine) : ((p⁻¹).1 : ℝ) = (p.1 : ℝ)⁻¹ := by rfl

@[simp, grind =] theorem inv_snd (p : PosRealAffine) : (p⁻¹).2 = -(p.1 : ℝ)⁻¹ * p.2 := by rfl

/-- Group structure on `PaperLib.PosRealAffine = ℝ_{>0} ⋉ ℝ`. -/
noncomputable instance instGroup : Group PosRealAffine where
  mul_assoc p q r := by
    ext
    · rw [mul_fst_val, mul_fst_val, mul_fst_val, mul_fst_val, mul_assoc]
    · rw [mul_snd, mul_snd, mul_fst_val, mul_snd, mul_snd]; ring
  one_mul p := by
    ext
    · rw [mul_fst_val, one_fst_val, one_mul]
    · rw [mul_snd, one_snd, one_fst_val]; ring
  mul_one p := by
    ext
    · rw [mul_fst_val, one_fst_val, mul_one]
    · rw [mul_snd, one_snd]; ring
  inv_mul_cancel p := by
    ext
    · rw [mul_fst_val, inv_fst_val, one_fst_val, inv_mul_cancel₀ p.1.property.ne']
    · have hp : (p.1 : ℝ) ≠ 0 := p.1.property.ne'
      rw [mul_snd, inv_snd, inv_fst_val, one_snd]; field_simp [hp]; ring

/-- `PaperLib.PosRealAffine` is a topological group under the product topology on
`ℝ_{>0} × ℝ`. -/
instance instIsTopologicalGroup : IsTopologicalGroup PosRealAffine where
  continuous_mul := by
    rw [homeomorphProd.isInducing.continuous_iff]
    have ha₁ : Continuous (fun pq : PosRealAffine × PosRealAffine ↦ (pq.1.1 : ℝ)) :=
      continuous_subtypeVal.comp (continuous_fst.comp
        (homeomorphProd.continuous.comp continuous_fst))
    have ha₂ : Continuous (fun pq : PosRealAffine × PosRealAffine ↦ (pq.2.1 : ℝ)) :=
      continuous_subtypeVal.comp (continuous_fst.comp
        (homeomorphProd.continuous.comp continuous_snd))
    have hb₁ : Continuous (fun pq : PosRealAffine × PosRealAffine ↦ pq.1.2) :=
      continuous_snd.comp (homeomorphProd.continuous.comp continuous_fst)
    have hb₂ : Continuous (fun pq : PosRealAffine × PosRealAffine ↦ pq.2.2) :=
      continuous_snd.comp (homeomorphProd.continuous.comp continuous_snd)
    exact ((ha₁.mul ha₂).subtype_mk _).prodMk (hb₁.add (ha₁.mul hb₂))
  continuous_inv := by
    rw [homeomorphProd.isInducing.continuous_iff]
    have ha : Continuous (fun p : PosRealAffine ↦ (p.1 : ℝ)) :=
      continuous_subtypeVal.comp (continuous_fst.comp homeomorphProd.continuous)
    have ha_inv : Continuous (fun p : PosRealAffine ↦ (p.1 : ℝ)⁻¹) :=
      ha.inv₀ fun p ↦ p.1.property.ne'
    exact (ha_inv.subtype_mk _).prodMk
      (ha_inv.neg.mul (continuous_snd.comp homeomorphProd.continuous))

/-- `PaperLib.PosRealAffine` is path connected, as the product of `(0, ∞)` and `ℝ`. -/
instance instPathConnectedSpace : PathConnectedSpace PosRealAffine := by
  let _ : PathConnectedSpace {a : ℝ // 0 < a} :=
    { nonempty := ⟨⟨1, zero_lt_one⟩⟩
      joined x y := ⟨{
        toFun t := ⟨(1 - (t : ℝ)) * x.val + (t : ℝ) * y.val, by
          rcases eq_or_lt_of_le t.property.1 with ht | ht
          · simp [← ht, x.property]
          · exact add_pos_of_nonneg_of_pos
              (mul_nonneg (sub_nonneg.mpr t.property.2) x.property.le) (mul_pos ht y.property)⟩
        continuous_toFun := by fun_prop
        source' := by ext; simp
        target' := by ext; simp }⟩ }
  exact homeomorphProd.symm.surjective.pathConnectedSpace homeomorphProd.symm.continuous

/-- `PaperLib.PosRealAffine` is nontrivial (`(2, 0) ≠ (1, 0)`). -/
instance instNontrivial : Nontrivial PosRealAffine :=
  ⟨(⟨1, zero_lt_one⟩, 0), (⟨2, two_pos⟩, 0), fun h ↦ by
    have := congrArg (fun p : PosRealAffine ↦ (p.1 : ℝ)) h; norm_num at this⟩

/-- Continuous based loop `S¹ → PaperLib.PosRealAffine` sending `z` to `(1, 1 - Re z)`, which takes
`1` to `(1, 0)` and `-1` to `(1, 2)`. -/
noncomputable def circleLoop : TauCeti.BasedMap Circle PosRealAffine 1 1 :=
  ⟨⟨fun z ↦ (⟨1, zero_lt_one⟩, 1 - (z : ℂ).re),
    homeomorphProd.isInducing.continuous_iff.mpr <|
      (Continuous.subtype_mk continuous_const _).prodMk (by fun_prop)⟩,
    PosRealAffine.ext rfl (by change 1 - ((1 : Circle) : ℂ).re = 0; simp)⟩

/-- Underlying-function formula for `PaperLib.PosRealAffine.circleLoop`. -/
theorem circleLoop_def :
    (circleLoop.val : Circle → PosRealAffine) =
      fun z : Circle ↦ ((⟨1, zero_lt_one⟩, 1 - (z : ℂ).re) : PosRealAffine) := by rfl

@[simp, grind =] theorem circleLoop_fst_val (z : Circle) :
    ((circleLoop.val z).1 : ℝ) = 1 := by rfl

@[simp, grind =] theorem circleLoop_snd (z : Circle) :
    (circleLoop.val z).2 = 1 - (z : ℂ).re := by rfl

/-- Pure scaling element `(2, 0) ∈ PaperLib.PosRealAffine`. -/
noncomputable def scaleTwo : PosRealAffine := (⟨2, two_pos⟩, 0)

/-- Definitional formula for `PaperLib.PosRealAffine.scaleTwo`. -/
theorem scaleTwo_def : scaleTwo = ((⟨2, two_pos⟩, 0) : PosRealAffine) := by rfl

@[simp, grind =] theorem scaleTwo_fst_val : (scaleTwo.1 : ℝ) = 2 := by rfl

@[simp, grind =] theorem scaleTwo_snd : scaleTwo.2 = 0 := by rfl
end PosRealAffine

/-- Explicit evaluation witness showing that `TauCeti.mappingSpaceGroupHomeomorph (1 : Circle)`
fails to preserve multiplication on the connected non-abelian group `PaperLib.PosRealAffine` at
`p = (1, circleLoop)` and `q = (scaleTwo, 1)`. -/
theorem mappingSpaceGroupHomeomorph_circle_posRealAffine_mul_ne :
    mappingSpaceGroupHomeomorph (1 : Circle)
        (((1, PosRealAffine.circleLoop) :
            PosRealAffine × TauCeti.BasedMap Circle PosRealAffine 1 1) *
          (PosRealAffine.scaleTwo, 1)) ≠
      mappingSpaceGroupHomeomorph (1 : Circle) (1, PosRealAffine.circleLoop) *
        mappingSpaceGroupHomeomorph (1 : Circle) (PosRealAffine.scaleTwo, 1) := by
  intro h
  have eval_neg_one := congrArg (fun p : PosRealAffine ↦ p.2) (DFunLike.congr_fun h (-1 : Circle))
  norm_num [mappingSpaceGroupHomeomorph_apply] at eval_neg_one

/-- On the connected non-abelian affine group `PaperLib.PosRealAffine`, the splitting homeomorphism
`TauCeti.mappingSpaceGroupHomeomorph (1 : Circle)` is not a group homomorphism, witnessing the
sharpness of commutativity in `PaperLib.mappingSpaceCommGroupContinuousMulEquiv`. -/
theorem exists_mappingSpaceGroupHomeomorph_circle_mul_ne :
    ∃ p q : PosRealAffine × TauCeti.BasedMap Circle PosRealAffine 1 1,
      mappingSpaceGroupHomeomorph (1 : Circle) (p * q) ≠
        mappingSpaceGroupHomeomorph (1 : Circle) p *
          mappingSpaceGroupHomeomorph (1 : Circle) q :=
  ⟨(1, PosRealAffine.circleLoop), (PosRealAffine.scaleTwo, 1),
    mappingSpaceGroupHomeomorph_circle_posRealAffine_mul_ne⟩

/-! ### 6. Path components of products, group mapping spaces, and sphere naturality -/

namespace ZerothHomotopy

section Prod
/-- Canonical bijection between the path components of a product space `X × Y` and the product of
the path-component sets of `X` and `Y`. -/
def prodEquiv (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    _root_.ZerothHomotopy (X × Y) ≃ _root_.ZerothHomotopy X × _root_.ZerothHomotopy Y where
  toFun := _root_.ZerothHomotopy.lift (fun p ↦ (.mk p.1, .mk p.2)) fun _ _ γ ↦
    Prod.ext (_root_.ZerothHomotopy.sound (γ.map continuous_fst))
      (_root_.ZerothHomotopy.sound (γ.map continuous_snd))
  invFun pq :=
    Quotient.lift₂ (fun x y ↦ _root_.ZerothHomotopy.mk (x, y))
      (fun _ _ _ _ (h₁ : Joined _ _) (h₂ : Joined _ _) ↦
        _root_.ZerothHomotopy.sound (h₁.somePath.prod h₂.somePath)) pq.1 pq.2
  left_inv c := _root_.ZerothHomotopy.rec (fun _ ↦ rfl) c
  right_inv := by
    rintro ⟨c₁, c₂⟩
    exact _root_.ZerothHomotopy.rec (fun _ ↦ _root_.ZerothHomotopy.rec (fun _ ↦ rfl) c₂) c₁

/-- Underlying-function formula for `PaperLib.ZerothHomotopy.prodEquiv`. -/
theorem prodEquiv_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    (prodEquiv X Y :
        _root_.ZerothHomotopy (X × Y) → _root_.ZerothHomotopy X × _root_.ZerothHomotopy Y) =
      _root_.ZerothHomotopy.lift (fun p ↦ (.mk p.1, .mk p.2)) (fun _ _ γ ↦
        Prod.ext (_root_.ZerothHomotopy.sound (γ.map continuous_fst))
          (_root_.ZerothHomotopy.sound (γ.map continuous_snd))) := by rfl

@[simp, grind =] theorem prodEquiv_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X × Y) : prodEquiv X Y (.mk p) = (.mk p.1, .mk p.2) := by rfl

@[simp, grind =] theorem prodEquiv_symm_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) : (prodEquiv X Y).symm (.mk x, .mk y) = .mk (x, y) := by rfl

@[simp, grind =] theorem prodEquiv_fst {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : _root_.ZerothHomotopy (X × Y)) :
    (prodEquiv X Y c).1 = PaperLib.ZerothHomotopy.map ⟨Prod.fst, continuous_fst⟩ c :=
  _root_.ZerothHomotopy.rec (fun _ ↦ by rfl) c

@[simp, grind =] theorem prodEquiv_snd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : _root_.ZerothHomotopy (X × Y)) :
    (prodEquiv X Y c).2 = PaperLib.ZerothHomotopy.map ⟨Prod.snd, continuous_snd⟩ c :=
  _root_.ZerothHomotopy.rec (fun _ ↦ by rfl) c
end Prod

end ZerothHomotopy

section ZerothHomotopyGroup
variable {B G H : Type*} [TopologicalSpace B]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

/-- Canonical splitting of the path components of `C(B, G)` into
`π₀(G) × π₀(TauCeti.BasedMap B G b₀ 1)` induced by `TauCeti.mappingSpaceGroupHomeomorph b₀`. -/
def zerothHomotopyMappingSpaceGroupEquiv (b₀ : B) :
    _root_.ZerothHomotopy C(B, G) ≃
      _root_.ZerothHomotopy G × _root_.ZerothHomotopy (TauCeti.BasedMap B G b₀ 1) :=
  (mappingSpaceGroupHomeomorph b₀).symm.zerothHomotopyCongr.trans
    (PaperLib.ZerothHomotopy.prodEquiv G (TauCeti.BasedMap B G b₀ 1))

/-- Definitional formula for `PaperLib.zerothHomotopyMappingSpaceGroupEquiv`. -/
theorem zerothHomotopyMappingSpaceGroupEquiv_def (b₀ : B) :
    zerothHomotopyMappingSpaceGroupEquiv (G := G) b₀ =
      (mappingSpaceGroupHomeomorph b₀).symm.zerothHomotopyCongr.trans
        (PaperLib.ZerothHomotopy.prodEquiv G (TauCeti.BasedMap B G b₀ 1)) := by rfl

@[simp, grind =] theorem zerothHomotopyMappingSpaceGroupEquiv_mk (b₀ : B) (f : C(B, G)) :
    zerothHomotopyMappingSpaceGroupEquiv b₀ (.mk f) =
      (.mk (f b₀), .mk ((mappingSpaceGroupHomeomorph b₀).symm f).2) := by
  simp [zerothHomotopyMappingSpaceGroupEquiv]

@[simp, grind =] theorem zerothHomotopyMappingSpaceGroupEquiv_symm_mk (b₀ : B) (g : G)
    (f : TauCeti.BasedMap B G b₀ 1) :
    (zerothHomotopyMappingSpaceGroupEquiv b₀).symm (.mk g, .mk f) =
      .mk (mappingSpaceGroupHomeomorph b₀ (g, f)) := by
  simp [zerothHomotopyMappingSpaceGroupEquiv]

/-- The first factor of `PaperLib.zerothHomotopyMappingSpaceGroupEquiv b₀` is the map on `π₀`
induced by evaluation at `b₀`. -/
@[simp, grind =] theorem zerothHomotopyMappingSpaceGroupEquiv_fst
    (b₀ : B) (c : _root_.ZerothHomotopy C(B, G)) :
    (zerothHomotopyMappingSpaceGroupEquiv b₀ c).1 =
      PaperLib.ZerothHomotopy.map (mappingSpaceEval b₀) c :=
  _root_.ZerothHomotopy.rec (fun f ↦ by simp) c

/-- Inclusion along the identity component `.mk 1` of the second factor of
`PaperLib.zerothHomotopyMappingSpaceGroupEquiv b₀` is the map on `π₀` induced by
`ContinuousMap.const'`. -/
@[simp, grind =] theorem zerothHomotopyMappingSpaceGroupEquiv_symm_one
    (b₀ : B) (cg : _root_.ZerothHomotopy G) :
    (zerothHomotopyMappingSpaceGroupEquiv b₀).symm
        (cg, .mk (1 : TauCeti.BasedMap B G b₀ 1)) =
      PaperLib.ZerothHomotopy.map _root_.ContinuousMap.const' cg := by
  refine _root_.ZerothHomotopy.rec (fun g ↦ ?_) cg
  rw [zerothHomotopyMappingSpaceGroupEquiv_symm_mk, PaperLib.ZerothHomotopy.map_mk]
  congr 1; ext b; simp

/-- Naturality of `PaperLib.zerothHomotopyMappingSpaceGroupEquiv b₀` along a continuous group
homomorphism `φ : G →ₜ* H`. -/
theorem zerothHomotopyMappingSpaceGroupEquiv_postcomp (b₀ : B) (φ : G →ₜ* H)
    (c : _root_.ZerothHomotopy C(B, G)) :
    zerothHomotopyMappingSpaceGroupEquiv b₀
        (PaperLib.ZerothHomotopy.map
          ⟨φ.toContinuousMap.comp, _root_.ContinuousMap.continuous_postcomp φ.toContinuousMap⟩ c) =
      Prod.map (PaperLib.ZerothHomotopy.map φ.toContinuousMap)
        (PaperLib.ZerothHomotopy.map (BasedMap.mapContinuousMonoidHom φ).toContinuousMap)
        (zerothHomotopyMappingSpaceGroupEquiv b₀ c) := by
  refine _root_.ZerothHomotopy.rec (fun f ↦ ?_) c
  rw [PaperLib.ZerothHomotopy.map_mk, zerothHomotopyMappingSpaceGroupEquiv_mk,
    zerothHomotopyMappingSpaceGroupEquiv_mk, Prod.map_apply, PaperLib.ZerothHomotopy.map_mk,
    PaperLib.ZerothHomotopy.map_mk]
  refine Prod.ext (by simp) (congrArg _root_.ZerothHomotopy.mk ?_)
  apply Subtype.ext; ext b; simp
end ZerothHomotopyGroup

section SphereGroup
universe u

/-- For `k ≥ 1`, a topological group `G`, and a basepoint `s₀ ∈ S^k`, the path components of the
unbased sphere mapping space `C(S^k, G)` split canonically as `π₀(G) × π_k(G, 1)`. -/
noncomputable def zerothHomotopySphereGroupEquiv (k : ℕ) [NeZero k] (G : Type*)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    _root_.ZerothHomotopy C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, G) ≃
      _root_.ZerothHomotopy G × HomotopyGroup (Fin k) G 1 :=
  (zerothHomotopyMappingSpaceGroupEquiv s₀).trans
    (Equiv.prodCongr (Equiv.refl (_root_.ZerothHomotopy G))
      (zerothHomotopyBasedMapSphereEquiv k (1 : G) s₀))

/-- Definitional formula for `PaperLib.zerothHomotopySphereGroupEquiv`. -/
theorem zerothHomotopySphereGroupEquiv_def (k : ℕ) [NeZero k] (G : Type*)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    zerothHomotopySphereGroupEquiv k G s₀ =
      (zerothHomotopyMappingSpaceGroupEquiv s₀).trans
        (Equiv.prodCongr (Equiv.refl (_root_.ZerothHomotopy G))
          (zerothHomotopyBasedMapSphereEquiv k (1 : G) s₀)) := by rfl

@[simp, grind =] theorem zerothHomotopySphereGroupEquiv_mk (k : ℕ) [NeZero k] {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, G)) :
    zerothHomotopySphereGroupEquiv k G s₀ (.mk f) =
      (.mk (f s₀),
        (⟦basedMapSphereHomeomorph k (1 : G) s₀
          ((mappingSpaceGroupHomeomorph s₀).symm f).2⟧ : HomotopyGroup (Fin k) G 1)) := by
  rw [zerothHomotopySphereGroupEquiv_def, Equiv.trans_apply,
    zerothHomotopyMappingSpaceGroupEquiv_mk, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, zerothHomotopyBasedMapSphereEquiv_mk]; rfl

@[simp, grind =] theorem zerothHomotopySphereGroupEquiv_symm_mk (k : ℕ) [NeZero k] {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (g : G) (p : GenLoop (Fin k) G 1) :
    (zerothHomotopySphereGroupEquiv k G s₀).symm (.mk g, (⟦p⟧ : HomotopyGroup (Fin k) G 1)) =
      .mk (mappingSpaceGroupHomeomorph s₀ (g, (basedMapSphereHomeomorph k (1 : G) s₀).symm p)) :=
  (Equiv.symm_apply_eq _).2 <| by
    rw [zerothHomotopySphereGroupEquiv_mk]
    refine Prod.ext (by simp [((basedMapSphereHomeomorph k (1 : G) s₀).symm p).property]) ?_
    rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]

/-- Naturality of `TauCeti.sphereGroupHomeomorphIteratedLoopSpace` along a continuous group
homomorphism `φ : G →ₜ* H`: postcomposition with `φ` intertwines `(g, γ)` with
`(φ g, Ω^[k] φ γ)`. -/
theorem sphereGroupHomeomorphIteratedLoopSpace_postcomp (k : ℕ) [NeZero k]
    {G H : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (φ : G →ₜ* H)
    (g : G) (γ : (BasedTopologicalSpace.iteratedLoopSpace ⟨G, 1⟩ k).carrier) :
    φ.toContinuousMap.comp (sphereGroupHomeomorphIteratedLoopSpace k G s₀ (g, γ)) =
      sphereGroupHomeomorphIteratedLoopSpace k H s₀
        (φ g, (⟨φ.toContinuousMap, map_one φ⟩ :
          BasedTopologicalSpace.Hom ⟨G, 1⟩ ⟨H, 1⟩).iteratedLoopSpace k γ) := by
  let φHom : BasedTopologicalSpace.Hom ⟨G, 1⟩ ⟨H, 1⟩ := ⟨φ.toContinuousMap, map_one φ⟩
  let eG := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace k ⟨G, 1⟩ s₀
  let eH := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace k ⟨H, 1⟩ s₀
  have hloop : eH.symm (φHom.iteratedLoopSpace k γ) =
      TauCeti.BasedMap.map φ.toContinuousMap (map_one φ) (eG.symm γ) := by
    apply eH.injective
    rw [eH.apply_symm_apply,
      BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_map k φHom s₀ (eG.symm γ),
      eG.apply_symm_apply]
  rw [sphereGroupHomeomorphIteratedLoopSpace_apply, sphereGroupHomeomorphIteratedLoopSpace_apply]
  change φ.toContinuousMap.comp (_root_.ContinuousMap.const _ g * (eG.symm γ).val) =
    _root_.ContinuousMap.const _ (φ g) * (eH.symm (φHom.iteratedLoopSpace k γ)).val
  rw [hloop]; ext x; simp

/-- Inverse naturality of `TauCeti.sphereGroupHomeomorphIteratedLoopSpace` along a continuous group
homomorphism `φ : G →ₜ* H`. -/
theorem sphereGroupHomeomorphIteratedLoopSpace_symm_postcomp (k : ℕ) [NeZero k]
    {G H : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (φ : G →ₜ* H)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, G)) :
    (sphereGroupHomeomorphIteratedLoopSpace k H s₀).symm (φ.toContinuousMap.comp f) =
      (φ (f s₀),
        (⟨φ.toContinuousMap, map_one φ⟩ :
          BasedTopologicalSpace.Hom ⟨G, 1⟩ ⟨H, 1⟩).iteratedLoopSpace k
            ((sphereGroupHomeomorphIteratedLoopSpace k G s₀).symm f).2) := by
  apply (sphereGroupHomeomorphIteratedLoopSpace k H s₀).injective
  rw [Homeomorph.apply_symm_apply, ← sphereGroupHomeomorphIteratedLoopSpace_postcomp]
  congr 1
  conv_lhs => rw [← (sphereGroupHomeomorphIteratedLoopSpace k G s₀).apply_symm_apply f]
  congr 1; exact Prod.ext (by simp) rfl

/-- Naturality of `PaperLib.zerothHomotopySphereGroupEquiv` on `.mk f` along a continuous group
homomorphism `φ : G →ₜ* H`. -/
theorem zerothHomotopySphereGroupEquiv_postcomp_mk (k : ℕ) [NeZero k]
    {G H : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (φ : G →ₜ* H)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, G)) :
    zerothHomotopySphereGroupEquiv k H s₀ (.mk (φ.toContinuousMap.comp f)) =
      Prod.map (PaperLib.ZerothHomotopy.map φ.toContinuousMap)
        (HomotopyGroup.map φ.toContinuousMap (map_one φ))
        (zerothHomotopySphereGroupEquiv k G s₀ (.mk f)) := by
  rw [zerothHomotopySphereGroupEquiv_def, Equiv.trans_apply, Equiv.prodCongr_apply,
    zerothHomotopySphereGroupEquiv_def, Equiv.trans_apply, Equiv.prodCongr_apply]
  have h := zerothHomotopyMappingSpaceGroupEquiv_postcomp s₀ φ (.mk f)
  change zerothHomotopyMappingSpaceGroupEquiv s₀ (.mk (φ.toContinuousMap.comp f)) = _ at h
  rw [h]
  simp only [Prod.map_apply, Equiv.refl_apply, zerothHomotopyMappingSpaceGroupEquiv_mk,
    PaperLib.ZerothHomotopy.map_mk]
  refine Prod.ext rfl ?_
  exact zerothHomotopyBasedMapSphereEquiv_map k (1 : G) s₀ φ.toContinuousMap (map_one φ)
    ((mappingSpaceGroupHomeomorph s₀).symm f).2

/-- Naturality of `PaperLib.zerothHomotopySphereGroupEquiv` on all path components along a
continuous group homomorphism `φ : G →ₜ* H`. -/
theorem zerothHomotopySphereGroupEquiv_postcomp (k : ℕ) [NeZero k]
    {G H : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (φ : G →ₜ* H)
    (c : _root_.ZerothHomotopy C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, G)) :
    zerothHomotopySphereGroupEquiv k H s₀
        (PaperLib.ZerothHomotopy.map
          ⟨φ.toContinuousMap.comp, _root_.ContinuousMap.continuous_postcomp φ.toContinuousMap⟩ c) =
      Prod.map (PaperLib.ZerothHomotopy.map φ.toContinuousMap)
        (HomotopyGroup.map φ.toContinuousMap (map_one φ))
        (zerothHomotopySphereGroupEquiv k G s₀ c) :=
  _root_.ZerothHomotopy.rec (zerothHomotopySphereGroupEquiv_postcomp_mk k s₀ φ) c
end SphereGroup

end PaperLib

end
