module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Spaces of Continuous Maps with the Topology of Pointwise Convergence

Foundational theory of $C_p(X, Y)$ and $C_p(X, G)$: the space of continuous maps from a
topological space $X$ to a topological space $Y$ (or topological monoid/group/module $G$) endowed
with the topology of pointwise convergence, i.e., the subspace topology from the product $X \to Y$.

## Main declarations

* `PointwiseContinuousMap`, `PointwiseContinuousMap.ofContinuousMap`,
  `PointwiseContinuousMap.const`, `PointwiseContinuousMap.instTopologicalSpace`.
* `PointwiseContinuousMap.isInducing_coeFn`, `PointwiseContinuousMap.isEmbedding_coeFn`,
  `PointwiseContinuousMap.continuous_coeFn`, `PointwiseContinuousMap.continuous_eval_const`,
  `PointwiseContinuousMap.continuous_iff_forall_eval`,
  `PointwiseContinuousMap.tendsto_iff_forall_eval`.
* `PointwiseContinuousMap.subbaseSet`, `PointwiseContinuousMap.isOpen_subbaseSet`,
  `PointwiseContinuousMap.instTopologicalSpace_eq_generateFrom_subbaseSet`,
  `PointwiseContinuousMap.setSubbaseSet`, `PointwiseContinuousMap.isOpen_setSubbaseSet_of_finite`.
* Separation and disconnectedness instances: `T0Space`, `T1Space`, `T2Space`, `RegularSpace`,
  `CompletelyRegularSpace`, `T35Space`, `TotallyDisconnectedSpace`, `TotallySeparatedSpace`.
* Pointwise algebraic and topological-algebra instances (`@[to_additive]`): `One`/`Zero`,
  `Mul`/`Add`, `Inv`/`Neg`, `Div`/`Sub`, `Monoid`/`AddMonoid`, `CommMonoid`/`AddCommMonoid`,
  `Group`/`AddGroup`, `CommGroup`/`AddCommGroup`, `ContinuousMul`/`ContinuousAdd`,
  `ContinuousInv`/`ContinuousNeg`, `ContinuousDiv`/`ContinuousSub`,
  `IsTopologicalGroup`/`IsTopologicalAddGroup`, `SMul`, `ContinuousConstSMul`, `ContinuousSMul`,
  `Module`.
* `ContinuousMulEquiv.multiplicativeEquiv`, `PointwiseContinuousMap.multiplicativeEquiv`.
* `PointwiseContinuousMap.precompHom`, `PointwiseContinuousMap.postcompHom`,
  `PointwiseContinuousMap.congrLeft`, `PointwiseContinuousMap.congrRight`,
  `PointwiseContinuousMap.prodEquiv`, `PointwiseContinuousMap.piEquiv`,
  `PointwiseContinuousMap.curryDiscreteEquiv`, `PointwiseContinuousMap.curryHom`,
  `PointwiseContinuousMap.isEmbedding_curryHom`, `PointwiseContinuousMap.curryRangeEquiv`,
  `PointwiseContinuousMap.constHom`, `PointwiseContinuousMap.isEmbedding_constHom`,
  `PointwiseContinuousMap.isClosed_range_constHom`, `PointwiseContinuousMap.constSubgroup`,
  `PointwiseContinuousMap.constSubgroupEquiv`,
  `PointwiseContinuousMap.disjointClopenCoverEquiv` (with additive counterparts).
* `PointwiseContinuousMap.homSubspace`, `PointwiseContinuousMap.isClosed_homSubspace`,
  `PointwiseContinuousMap.homSubgroup`, `PointwiseContinuousMap.homSubgroupCongrLeft`,
  `PointwiseContinuousMap.homSubgroupCongrRight` (with additive counterparts), and nontrivial
  witnesses on `ℝ`, `UnitAddCircle`, and `ZMod 2`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Topology

/-- The space of continuous maps `X → Y` equipped with the topology of pointwise convergence
(the subspace topology inherited from the product space `X → Y`), classically denoted $C_p(X, Y)$.
-/
structure PointwiseContinuousMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The underlying bundled continuous map `C(X, Y)`. -/
  toContinuousMap : C(X, Y)

namespace PointwiseContinuousMap

section Basic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Wrap a bundled continuous map `C(X, Y)` as an element of `PointwiseContinuousMap X Y`. -/
def ofContinuousMap (f : C(X, Y)) : PointwiseContinuousMap X Y := ⟨f⟩

theorem ofContinuousMap_def (f : C(X, Y)) : ofContinuousMap f = ⟨f⟩ := rfl

/-- Underlying function coercion for `PointwiseContinuousMap`. -/
instance instFunLike : FunLike (PointwiseContinuousMap X Y) X Y where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    cases f; cases g; congr 1; exact DFunLike.coe_injective h

/-- `PointwiseContinuousMap X Y` is a class of continuous maps. -/
instance instContinuousMapClass : ContinuousMapClass (PointwiseContinuousMap X Y) X Y where
  map_continuous f := f.toContinuousMap.continuous

/-- Every element of `PointwiseContinuousMap X Y` is continuous. -/
@[fun_prop]
protected theorem continuous (f : PointwiseContinuousMap X Y) : Continuous f :=
  f.toContinuousMap.continuous

/-- Two elements of `PointwiseContinuousMap X Y` are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : PointwiseContinuousMap X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

theorem toContinuousMap_injective :
    Injective (toContinuousMap : PointwiseContinuousMap X Y → C(X, Y)) := by
  intro f g h; cases f; cases g; cases h; rfl

@[simp, grind =]
theorem toContinuousMap_ofContinuousMap (f : C(X, Y)) :
    (ofContinuousMap f).toContinuousMap = f := rfl

@[simp, grind =]
theorem ofContinuousMap_toContinuousMap (f : PointwiseContinuousMap X Y) :
    ofContinuousMap f.toContinuousMap = f := rfl

@[simp, grind =]
theorem mk_apply (f : C(X, Y)) (x : X) : (⟨f⟩ : PointwiseContinuousMap X Y) x = f x := rfl

@[simp, grind =]
theorem ofContinuousMap_apply (f : C(X, Y)) (x : X) : ofContinuousMap f x = f x := rfl

@[simp, grind =]
theorem toContinuousMap_apply (f : PointwiseContinuousMap X Y) (x : X) :
    f.toContinuousMap x = f x := rfl

@[simp]
theorem coe_toContinuousMap (f : PointwiseContinuousMap X Y) : ⇑f.toContinuousMap = ⇑f := rfl

@[simp]
theorem coe_ofContinuousMap (f : C(X, Y)) : ⇑(ofContinuousMap f) = ⇑f := rfl

variable (X) in
/-- Constant map as an element of `PointwiseContinuousMap X Y`. -/
def const (y : Y) : PointwiseContinuousMap X Y := ofContinuousMap (ContinuousMap.const X y)

variable (X) in
theorem const_def (y : Y) : const X y = ofContinuousMap (ContinuousMap.const X y) := rfl

@[simp, grind =]
theorem const_apply (y : Y) (x : X) : const X y x = y := rfl

/-- The topology of pointwise convergence on `PointwiseContinuousMap X Y`, induced from `X → Y`. -/
instance instTopologicalSpace : TopologicalSpace (PointwiseContinuousMap X Y) :=
  TopologicalSpace.induced (DFunLike.coe : PointwiseContinuousMap X Y → (X → Y)) inferInstance

/-- The coercion `PointwiseContinuousMap X Y → (X → Y)` is topologically inducing. -/
theorem isInducing_coeFn :
    IsInducing (DFunLike.coe : PointwiseContinuousMap X Y → (X → Y)) := ⟨rfl⟩

/-- The coercion `PointwiseContinuousMap X Y → (X → Y)` is a topological embedding. -/
theorem isEmbedding_coeFn :
    IsEmbedding (DFunLike.coe : PointwiseContinuousMap X Y → (X → Y)) :=
  ⟨isInducing_coeFn, DFunLike.coe_injective⟩

/-- The coercion `PointwiseContinuousMap X Y → (X → Y)` is continuous. -/
theorem continuous_coeFn :
    Continuous (DFunLike.coe : PointwiseContinuousMap X Y → (X → Y)) :=
  isInducing_coeFn.continuous

/-- Point evaluation at a fixed point `x : X` is continuous on `PointwiseContinuousMap X Y`. -/
@[fun_prop]
theorem continuous_eval_const (x : X) : Continuous (fun f : PointwiseContinuousMap X Y ↦ f x) :=
  (continuous_apply x).comp continuous_coeFn

/-- `PointwiseContinuousMap X Y` has continuous constant-point evaluation. -/
instance instContinuousEvalConst : ContinuousEvalConst (PointwiseContinuousMap X Y) X Y where
  continuous_eval_const := continuous_eval_const

/-- A map into `PointwiseContinuousMap X Y` is continuous iff all its point evaluations are. -/
theorem continuous_iff_forall_eval {φ : Z → PointwiseContinuousMap X Y} :
    Continuous φ ↔ ∀ x : X, Continuous (fun z ↦ φ z x) := by
  rw [isInducing_coeFn.continuous_iff, continuous_pi_iff]; rfl

/-- Convergence in `PointwiseContinuousMap X Y` is equivalent to pointwise convergence. -/
theorem tendsto_iff_forall_eval {ι : Type*} {l : Filter ι}
    {f : ι → PointwiseContinuousMap X Y} {g : PointwiseContinuousMap X Y} :
    Tendsto f l (𝓝 g) ↔ ∀ x : X, Tendsto (fun i ↦ f i x) l (𝓝 (g x)) := by
  rw [isInducing_coeFn.tendsto_nhds_iff, tendsto_pi_nhds]; rfl

/-- Pointwise subbasic cylinder $W(x, U) = \{f \in C_p(X, Y) \mid f(x) \in U\}$. -/
def subbaseSet (x : X) (U : Set Y) : Set (PointwiseContinuousMap X Y) :=
  {f : PointwiseContinuousMap X Y | f x ∈ U}

theorem subbaseSet_def (x : X) (U : Set Y) :
    subbaseSet (X := X) x U = {f : PointwiseContinuousMap X Y | f x ∈ U} := rfl

@[simp, grind =]
theorem mem_subbaseSet {x : X} {U : Set Y} {f : PointwiseContinuousMap X Y} :
    f ∈ subbaseSet x U ↔ f x ∈ U := Iff.rfl

/-- Every pointwise subbasic cylinder $W(x, U)$ with $U$ open is open in $C_p(X, Y)$. -/
theorem isOpen_subbaseSet {x : X} {U : Set Y} (hU : IsOpen U) :
    IsOpen (subbaseSet (X := X) x U) := hU.preimage (continuous_eval_const x)

/-- The topology on `PointwiseContinuousMap X Y` is generated by the subbasic cylinders
$W(x, U)$ with $x \in X$ and $U \subseteq Y$ open. -/
theorem instTopologicalSpace_eq_generateFrom_subbaseSet :
    (inferInstance : TopologicalSpace (PointwiseContinuousMap X Y)) =
      TopologicalSpace.generateFrom
        {s : Set (PointwiseContinuousMap X Y) | ∃ x U, IsOpen U ∧ s = subbaseSet x U} := by
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro s ⟨x, U, hU, rfl⟩
    exact isOpen_subbaseSet hU
  · change TopologicalSpace.generateFrom _ ≤
      TopologicalSpace.induced (DFunLike.coe : PointwiseContinuousMap X Y → (X → Y))
        Pi.topologicalSpace
    rw [Pi.topologicalSpace, induced_iInf]
    refine le_iInf fun x ↦ ?_
    rw [induced_compose]
    rintro s ⟨U, hU, rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, U, hU, rfl⟩

/-- Network cylinder $W(N, U) = \{f \in C_p(X, Y) \mid f(N) \subseteq U\}$. -/
def setSubbaseSet (N : Set X) (U : Set Y) : Set (PointwiseContinuousMap X Y) :=
  {f : PointwiseContinuousMap X Y | Set.MapsTo f N U}

theorem setSubbaseSet_def (N : Set X) (U : Set Y) :
    setSubbaseSet (X := X) N U = {f : PointwiseContinuousMap X Y | Set.MapsTo f N U} := rfl

@[simp, grind =]
theorem mem_setSubbaseSet {N : Set X} {U : Set Y} {f : PointwiseContinuousMap X Y} :
    f ∈ setSubbaseSet N U ↔ Set.MapsTo f N U := Iff.rfl

@[simp]
theorem setSubbaseSet_empty (U : Set Y) :
    setSubbaseSet (X := X) (∅ : Set X) U = Set.univ := by ext _; simp [Set.mapsTo_empty]

@[simp]
theorem setSubbaseSet_singleton (x : X) (U : Set Y) :
    setSubbaseSet (X := X) ({x} : Set X) U = subbaseSet x U := by ext _; simp

theorem setSubbaseSet_union (N₁ N₂ : Set X) (U : Set Y) :
    setSubbaseSet (N₁ ∪ N₂) U = setSubbaseSet N₁ U ∩ setSubbaseSet N₂ U := by
  ext _; simp [Set.mapsTo_union]

/-- Every network cylinder $W(N, U)$ with $N$ finite and $U$ open is open in $C_p(X, Y)$. -/
theorem isOpen_setSubbaseSet_of_finite {N : Set X} {U : Set Y}
    (hN : N.Finite) (hU : IsOpen U) : IsOpen (setSubbaseSet (X := X) N U) := by
  have hEq : setSubbaseSet (X := X) N U = ⋂ x ∈ N, subbaseSet x U := by ext _; simp [Set.MapsTo]
  rw [hEq]; exact hN.isOpen_biInter fun _ _ ↦ isOpen_subbaseSet hU

end Basic

/-! ### Separation and disconnectedness instances -/

section Separation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- $C_p(X, Y)$ is $T_0$ whenever $Y$ is $T_0$. -/
instance instT0Space [T0Space Y] : T0Space (PointwiseContinuousMap X Y) :=
  isEmbedding_coeFn.t0Space

/-- $C_p(X, Y)$ is $T_1$ whenever $Y$ is $T_1$. -/
instance instT1Space [T1Space Y] : T1Space (PointwiseContinuousMap X Y) :=
  isEmbedding_coeFn.t1Space

/-- $C_p(X, Y)$ is Hausdorff whenever $Y$ is Hausdorff. -/
instance instT2Space [T2Space Y] : T2Space (PointwiseContinuousMap X Y) :=
  isEmbedding_coeFn.t2Space

/-- $C_p(X, Y)$ is regular whenever $Y$ is regular. -/
instance instRegularSpace [RegularSpace Y] : RegularSpace (PointwiseContinuousMap X Y) :=
  isEmbedding_coeFn.regularSpace

/-- $C_p(X, Y)$ is completely regular whenever $Y$ is completely regular. -/
instance instCompletelyRegularSpace [CompletelyRegularSpace Y] :
    CompletelyRegularSpace (PointwiseContinuousMap X Y) :=
  isInducing_coeFn.completelyRegularSpace

/-- $C_p(X, Y)$ is Tychonoff ($T_{3.5}$) whenever $Y$ is Tychonoff. -/
instance instT35Space [T35Space Y] : T35Space (PointwiseContinuousMap X Y) :=
  isEmbedding_coeFn.t35Space

/-- $C_p(X, Y)$ is totally disconnected whenever $Y$ is totally disconnected. -/
instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace Y] :
    TotallyDisconnectedSpace (PointwiseContinuousMap X Y) :=
  isEmbedding_coeFn.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- $C_p(X, Y)$ is totally separated whenever $Y$ is totally separated. -/
instance instTotallySeparatedSpace [TotallySeparatedSpace Y] :
    TotallySeparatedSpace (PointwiseContinuousMap X Y) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro f g hfg
  have hne : ∃ x : X, f x ≠ g x := by by_contra h; push Not at h; exact hfg (ext h)
  rcases hne with ⟨x, hx⟩
  rcases exists_isClopen_of_totally_separated hx with ⟨U, hU, hfx, hgx⟩
  exact ⟨subbaseSet x U, hU.preimage (continuous_eval_const x), hfx, hgx⟩

end Separation

/-! ### Pointwise algebraic and topological-algebra structures -/

section Algebra

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pointwise multiplicative identity on `PointwiseContinuousMap X Y`. -/
@[to_additive /-- Pointwise additive identity on `PointwiseContinuousMap X Y`. -/]
instance instOne [One Y] : One (PointwiseContinuousMap X Y) := ⟨⟨1⟩⟩

@[to_additive (attr := simp, grind =)]
theorem one_apply [One Y] (x : X) : (1 : PointwiseContinuousMap X Y) x = 1 := rfl

@[to_additive (attr := simp)]
theorem toContinuousMap_one [One Y] : (1 : PointwiseContinuousMap X Y).toContinuousMap = 1 := rfl

/-- Pointwise multiplication on `PointwiseContinuousMap X Y`. -/
@[to_additive /-- Pointwise addition on `PointwiseContinuousMap X Y`. -/]
instance instMul [Mul Y] [ContinuousMul Y] : Mul (PointwiseContinuousMap X Y) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap * g.toContinuousMap⟩⟩

@[to_additive (attr := simp, grind =)]
theorem mul_apply [Mul Y] [ContinuousMul Y] (f g : PointwiseContinuousMap X Y) (x : X) :
    (f * g) x = f x * g x := rfl

@[to_additive (attr := simp)]
theorem toContinuousMap_mul [Mul Y] [ContinuousMul Y] (f g : PointwiseContinuousMap X Y) :
    (f * g).toContinuousMap = f.toContinuousMap * g.toContinuousMap := rfl

/-- Pointwise inversion on `PointwiseContinuousMap X Y`. -/
@[to_additive /-- Pointwise negation on `PointwiseContinuousMap X Y`. -/]
instance instInv [Inv Y] [ContinuousInv Y] : Inv (PointwiseContinuousMap X Y) :=
  ⟨fun f ↦ ⟨f.toContinuousMap⁻¹⟩⟩

@[to_additive (attr := simp, grind =)]
theorem inv_apply [Inv Y] [ContinuousInv Y] (f : PointwiseContinuousMap X Y) (x : X) :
    f⁻¹ x = (f x)⁻¹ := rfl

@[to_additive (attr := simp)]
theorem toContinuousMap_inv [Inv Y] [ContinuousInv Y] (f : PointwiseContinuousMap X Y) :
    f⁻¹.toContinuousMap = f.toContinuousMap⁻¹ := rfl

/-- Pointwise division on `PointwiseContinuousMap X Y`. -/
@[to_additive /-- Pointwise subtraction on `PointwiseContinuousMap X Y`. -/]
instance instDiv [Div Y] [ContinuousDiv Y] : Div (PointwiseContinuousMap X Y) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap / g.toContinuousMap⟩⟩

@[to_additive (attr := simp, grind =)]
theorem div_apply [Div Y] [ContinuousDiv Y] (f g : PointwiseContinuousMap X Y) (x : X) :
    (f / g) x = f x / g x := rfl

@[to_additive (attr := simp)]
theorem toContinuousMap_div [Div Y] [ContinuousDiv Y] (f g : PointwiseContinuousMap X Y) :
    (f / g).toContinuousMap = f.toContinuousMap / g.toContinuousMap := rfl

/-- Pointwise natural-number power on `PointwiseContinuousMap X Y`. -/
@[to_additive /-- Pointwise natural-number scalar multiplication on
`PointwiseContinuousMap X Y`. -/]
instance instPow [Monoid Y] [ContinuousMul Y] : Pow (PointwiseContinuousMap X Y) ℕ :=
  ⟨fun f n ↦ ⟨f.toContinuousMap ^ n⟩⟩

@[to_additive (reorder := 7 8)]
theorem toContinuousMap_pow [Monoid Y] [ContinuousMul Y]
    (f : PointwiseContinuousMap X Y) (n : ℕ) : (f ^ n).toContinuousMap = f.toContinuousMap ^ n :=
  rfl

@[to_additive]
theorem pow_apply [Monoid Y] [ContinuousMul Y]
    (f : PointwiseContinuousMap X Y) (n : ℕ) (x : X) : (f ^ n) x = f x ^ n := rfl

attribute [simp] toContinuousMap_pow pow_apply

/-- Pointwise integer power on `PointwiseContinuousMap X Y`. -/
@[to_additive /-- Pointwise integer scalar multiplication on `PointwiseContinuousMap X Y`. -/]
instance instZPow [Group Y] [IsTopologicalGroup Y] : Pow (PointwiseContinuousMap X Y) ℤ :=
  ⟨fun f z ↦ ⟨f.toContinuousMap ^ z⟩⟩

@[to_additive (reorder := 7 8)]
theorem toContinuousMap_zpow [Group Y] [IsTopologicalGroup Y]
    (f : PointwiseContinuousMap X Y) (z : ℤ) : (f ^ z).toContinuousMap = f.toContinuousMap ^ z :=
  rfl

@[to_additive]
theorem zpow_apply [Group Y] [IsTopologicalGroup Y]
    (f : PointwiseContinuousMap X Y) (z : ℤ) (x : X) : (f ^ z) x = f x ^ z := rfl

attribute [simp] toContinuousMap_zpow zpow_apply

/-- Pointwise monoid structure on `PointwiseContinuousMap X Y`. -/
@[to_additive /-- Pointwise additive monoid structure on `PointwiseContinuousMap X Y`. -/]
instance instMonoid [Monoid Y] [ContinuousMul Y] : Monoid (PointwiseContinuousMap X Y) :=
  fast_instance% toContinuousMap_injective.monoid toContinuousMap
    toContinuousMap_one toContinuousMap_mul toContinuousMap_pow

/-- Pointwise commutative monoid structure on `PointwiseContinuousMap X Y`. -/
@[to_additive /-- Pointwise commutative additive monoid structure on
`PointwiseContinuousMap X Y`. -/]
instance instCommMonoid [CommMonoid Y] [ContinuousMul Y] :
    CommMonoid (PointwiseContinuousMap X Y) :=
  fast_instance% toContinuousMap_injective.commMonoid toContinuousMap
    toContinuousMap_one toContinuousMap_mul toContinuousMap_pow

/-- Pointwise group structure on `PointwiseContinuousMap X Y`. -/
@[to_additive /-- Pointwise additive group structure on `PointwiseContinuousMap X Y`. -/]
instance instGroup [Group Y] [IsTopologicalGroup Y] : Group (PointwiseContinuousMap X Y) :=
  fast_instance% toContinuousMap_injective.group toContinuousMap
    toContinuousMap_one toContinuousMap_mul toContinuousMap_inv toContinuousMap_div
    toContinuousMap_pow toContinuousMap_zpow

/-- Pointwise commutative group structure on `PointwiseContinuousMap X Y`. -/
@[to_additive /-- Pointwise commutative additive group structure on
`PointwiseContinuousMap X Y`. -/]
instance instCommGroup [CommGroup Y] [IsTopologicalGroup Y] :
    CommGroup (PointwiseContinuousMap X Y) :=
  fast_instance% toContinuousMap_injective.commGroup toContinuousMap
    toContinuousMap_one toContinuousMap_mul toContinuousMap_inv toContinuousMap_div
    toContinuousMap_pow toContinuousMap_zpow

/-- Pointwise multiplication on $C_p(X, Y)$ is continuous for arbitrary $X$. -/
@[to_additive /-- Pointwise addition on $C_p(X, Y)$ is continuous for arbitrary $X$. -/]
instance instContinuousMul [Mul Y] [ContinuousMul Y] :
    ContinuousMul (PointwiseContinuousMap X Y) where
  continuous_mul := continuous_iff_forall_eval.mpr fun x ↦
    ((continuous_eval_const x).comp continuous_fst).mul
      ((continuous_eval_const x).comp continuous_snd)

/-- Pointwise inversion on $C_p(X, Y)$ is continuous for arbitrary $X$. -/
@[to_additive /-- Pointwise negation on $C_p(X, Y)$ is continuous for arbitrary $X$. -/]
instance instContinuousInv [Inv Y] [ContinuousInv Y] :
    ContinuousInv (PointwiseContinuousMap X Y) where
  continuous_inv := continuous_iff_forall_eval.mpr fun x ↦ (continuous_eval_const x).inv

/-- Pointwise division on $C_p(X, Y)$ is continuous for arbitrary $X$. -/
@[to_additive /-- Pointwise subtraction on $C_p(X, Y)$ is continuous for arbitrary $X$. -/]
instance instContinuousDiv [Div Y] [ContinuousDiv Y] :
    ContinuousDiv (PointwiseContinuousMap X Y) where
  continuous_div' := continuous_iff_forall_eval.mpr fun x ↦
    ((continuous_eval_const x).comp continuous_fst).div'
      ((continuous_eval_const x).comp continuous_snd)

/-- $C_p(X, G)$ is a topological group for any topological space $X$ and topological group $G$. -/
@[to_additive /-- $C_p(X, G)$ is a topological additive group for any topological space $X$ and
topological additive group $G$. -/]
instance instIsTopologicalGroup [Group Y] [IsTopologicalGroup Y] :
    IsTopologicalGroup (PointwiseContinuousMap X Y) where

section Module

variable {R : Type*}

/-- Pointwise scalar multiplication on `PointwiseContinuousMap X Y`. -/
@[to_additive]
instance instSMul [SMul R Y] [ContinuousConstSMul R Y] : SMul R (PointwiseContinuousMap X Y) :=
  ⟨fun r f ↦ ⟨r • f.toContinuousMap⟩⟩

@[to_additive (attr := simp, grind =)]
theorem smul_apply [SMul R Y] [ContinuousConstSMul R Y]
    (r : R) (f : PointwiseContinuousMap X Y) (x : X) : (r • f) x = r • f x := rfl

@[to_additive (attr := simp)]
theorem toContinuousMap_smul [SMul R Y] [ContinuousConstSMul R Y]
    (r : R) (f : PointwiseContinuousMap X Y) :
    (r • f).toContinuousMap = r • f.toContinuousMap := rfl

/-- Pointwise multiplication by a fixed scalar is continuous on $C_p(X, Y)$. -/
@[to_additive]
instance instContinuousConstSMul [SMul R Y] [ContinuousConstSMul R Y] :
    ContinuousConstSMul R (PointwiseContinuousMap X Y) where
  continuous_const_smul r := continuous_iff_forall_eval.mpr fun x ↦
    (continuous_eval_const x).const_smul r

/-- Joint scalar multiplication is continuous on $C_p(X, Y)$ for arbitrary $X$. -/
@[to_additive]
instance instContinuousSMul [TopologicalSpace R] [SMul R Y] [ContinuousSMul R Y] :
    ContinuousSMul R (PointwiseContinuousMap X Y) where
  continuous_smul := continuous_iff_forall_eval.mpr fun x ↦
    continuous_fst.smul ((continuous_eval_const x).comp continuous_snd)

/-- Pointwise `Module` structure on `PointwiseContinuousMap X Y`. -/
instance instModule [Semiring R] [AddCommMonoid Y] [ContinuousAdd Y]
    [Module R Y] [ContinuousConstSMul R Y] : Module R (PointwiseContinuousMap X Y) :=
  fast_instance%
  Injective.module R
    { toFun := toContinuousMap, map_zero' := toContinuousMap_zero, map_add' := toContinuousMap_add }
    toContinuousMap_injective toContinuousMap_smul

end Module

end Algebra

end PointwiseContinuousMap

/-! ### Multiplicative–additive dictionary -/

section Multiplicative

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]

/-- Topological multiplicative isomorphisms `Multiplicative A ≃ₜ* Multiplicative B` correspond
bijectively to topological additive isomorphisms `A ≃ₜ+ B`. -/
def ContinuousMulEquiv.multiplicativeEquiv [Add A] [Add B] :
    (Multiplicative A ≃ₜ* Multiplicative B) ≃ (A ≃ₜ+ B) where
  toFun e :=
    { toFun := fun a ↦ Multiplicative.toAdd (e (Multiplicative.ofAdd a))
      invFun := fun b ↦ Multiplicative.toAdd (e.symm (Multiplicative.ofAdd b))
      left_inv := fun a ↦ by simp
      right_inv := fun b ↦ by simp
      map_add' := fun a₁ a₂ ↦ by
        change Multiplicative.toAdd (e (Multiplicative.ofAdd a₁ * Multiplicative.ofAdd a₂)) = _
        rw [map_mul]; rfl
      continuous_toFun := e.continuous_toFun
      continuous_invFun := e.continuous_invFun }
  invFun e :=
    { toFun := fun a ↦ Multiplicative.ofAdd (e (Multiplicative.toAdd a))
      invFun := fun b ↦ Multiplicative.ofAdd (e.symm (Multiplicative.toAdd b))
      left_inv := fun a ↦ by simp
      right_inv := fun b ↦ by simp
      map_mul' := fun a₁ a₂ ↦ by
        change Multiplicative.ofAdd (e (Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂)) = _
        rw [map_add]; rfl
      continuous_toFun := e.continuous_toFun
      continuous_invFun := e.continuous_invFun }
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl

@[simp, grind =]
theorem ContinuousMulEquiv.multiplicativeEquiv_apply [Add A] [Add B]
    (e : Multiplicative A ≃ₜ* Multiplicative B) (a : A) :
    ContinuousMulEquiv.multiplicativeEquiv e a =
      Multiplicative.toAdd (e (Multiplicative.ofAdd a)) := rfl

@[simp, grind =]
theorem ContinuousMulEquiv.multiplicativeEquiv_symm_apply [Add A] [Add B]
    (e : A ≃ₜ+ B) (a : Multiplicative A) :
    ContinuousMulEquiv.multiplicativeEquiv.symm e a =
      Multiplicative.ofAdd (e (Multiplicative.toAdd a)) := rfl

variable (X A) in
/-- Canonical topological multiplicative isomorphism between `C_p(X, Multiplicative A)` and
`Multiplicative (C_p(X, A))`. -/
def PointwiseContinuousMap.multiplicativeEquiv [Add A] [ContinuousAdd A] :
    PointwiseContinuousMap X (Multiplicative A) ≃ₜ*
      Multiplicative (PointwiseContinuousMap X A) where
  toFun f :=
    Multiplicative.ofAdd (ofContinuousMap ⟨fun x ↦ Multiplicative.toAdd (f x), f.continuous⟩)
  invFun f := ofContinuousMap ⟨fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd f x),
    (Multiplicative.toAdd f).continuous⟩
  left_inv _ := by ext _; rfl
  right_inv _ := Multiplicative.toAdd.injective (by ext _; rfl)
  map_mul' _ _ := Multiplicative.toAdd.injective (by ext _; rfl)
  continuous_toFun := continuous_iff_forall_eval.mpr fun x ↦ continuous_eval_const x
  continuous_invFun := continuous_iff_forall_eval.mpr fun x ↦ continuous_eval_const x

@[simp, grind =]
theorem PointwiseContinuousMap.multiplicativeEquiv_apply [Add A] [ContinuousAdd A]
    (f : PointwiseContinuousMap X (Multiplicative A)) (x : X) :
    Multiplicative.toAdd (PointwiseContinuousMap.multiplicativeEquiv X A f) x =
      Multiplicative.toAdd (f x) := rfl

@[simp, grind =]
theorem PointwiseContinuousMap.multiplicativeEquiv_symm_apply [Add A] [ContinuousAdd A]
    (f : Multiplicative (PointwiseContinuousMap X A)) (x : X) :
    (PointwiseContinuousMap.multiplicativeEquiv X A).symm f x =
      Multiplicative.ofAdd (Multiplicative.toAdd f x) := rfl

end Multiplicative

/-! ### Functoriality, products, currying, constants, and disjoint clopen covers -/

namespace PointwiseContinuousMap

section Functoriality

variable {X Y Z G H K : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]

/-- Precomposition by a continuous map `φ : C(X, Y)` as a continuous monoid homomorphism
`C_p(Y, G) →ₜ* C_p(X, G)`. -/
@[to_additive precompAddHom /-- Precomposition by a continuous map `φ : C(X, Y)` as a continuous
additive monoid homomorphism `C_p(Y, G) →ₜ+ C_p(X, G)`. -/]
def precompHom [Monoid G] [ContinuousMul G] (φ : C(X, Y)) :
    PointwiseContinuousMap Y G →ₜ* PointwiseContinuousMap X G where
  toFun f := ofContinuousMap (f.toContinuousMap.comp φ)
  map_one' := by ext _; rfl
  map_mul' _ _ := by ext _; rfl
  continuous_toFun := continuous_iff_forall_eval.mpr fun x ↦ continuous_eval_const (φ x)

@[to_additive (attr := simp, grind =) precompAddHom_apply]
theorem precompHom_apply [Monoid G] [ContinuousMul G] (φ : C(X, Y))
    (f : PointwiseContinuousMap Y G) (x : X) : precompHom φ f x = f (φ x) := rfl

@[to_additive (attr := simp) precompAddHom_id]
theorem precompHom_id [Monoid G] [ContinuousMul G] :
    precompHom (G := G) (ContinuousMap.id X) = ContinuousMonoidHom.id _ := by ext _ _; rfl

@[to_additive (attr := simp) precompAddHom_comp]
theorem precompHom_comp [Monoid G] [ContinuousMul G] (ψ : C(Y, Z)) (φ : C(X, Y)) :
    precompHom (G := G) (ψ.comp φ) = (precompHom φ).comp (precompHom ψ) := by ext _ _; rfl

variable (X) in
/-- Postcomposition by a continuous monoid homomorphism `ψ : G →ₜ* H` as a continuous monoid
homomorphism `C_p(X, G) →ₜ* C_p(X, H)`. -/
@[to_additive postcompAddHom /-- Postcomposition by a continuous additive monoid homomorphism
`ψ : G →ₜ+ H` as a continuous additive monoid homomorphism `C_p(X, G) →ₜ+ C_p(X, H)`. -/]
def postcompHom [Monoid G] [ContinuousMul G] [Monoid H] [ContinuousMul H] (ψ : G →ₜ* H) :
    PointwiseContinuousMap X G →ₜ* PointwiseContinuousMap X H where
  toFun f := ofContinuousMap (ψ.toContinuousMap.comp f.toContinuousMap)
  map_one' := by ext _; exact map_one ψ
  map_mul' f g := by ext x; exact map_mul ψ (f x) (g x)
  continuous_toFun := continuous_iff_forall_eval.mpr fun x ↦
    ψ.continuous_toFun.comp (continuous_eval_const x)

@[to_additive (attr := simp, grind =) postcompAddHom_apply]
theorem postcompHom_apply [Monoid G] [ContinuousMul G] [Monoid H] [ContinuousMul H]
    (ψ : G →ₜ* H) (f : PointwiseContinuousMap X G) (x : X) :
    postcompHom X ψ f x = ψ (f x) := rfl

@[to_additive (attr := simp) postcompAddHom_id]
theorem postcompHom_id [Monoid G] [ContinuousMul G] :
    postcompHom X (ContinuousMonoidHom.id G) = ContinuousMonoidHom.id _ := by ext _ _; rfl

@[to_additive (attr := simp) postcompAddHom_comp]
theorem postcompHom_comp [Monoid G] [ContinuousMul G] [Monoid H] [ContinuousMul H]
    [Monoid K] [ContinuousMul K] (ψ₂ : H →ₜ* K) (ψ₁ : G →ₜ* H) :
    postcompHom X (ψ₂.comp ψ₁) = (postcompHom X ψ₂).comp (postcompHom X ψ₁) := by ext _ _; rfl

/-- A homeomorphism `e : X ≃ₜ Y` induces a topological multiplicative isomorphism
`C_p(X, G) ≃ₜ* C_p(Y, G)` by precomposition with `e.symm`. -/
@[to_additive congrLeftAdd /-- A homeomorphism `e : X ≃ₜ Y` induces a topological additive
isomorphism `C_p(X, G) ≃ₜ+ C_p(Y, G)` by precomposition with `e.symm`. -/]
def congrLeft [Mul G] [ContinuousMul G] (e : X ≃ₜ Y) :
    PointwiseContinuousMap X G ≃ₜ* PointwiseContinuousMap Y G where
  toFun f := ofContinuousMap ⟨fun y ↦ f (e.symm y), f.continuous.comp e.symm.continuous⟩
  invFun g := ofContinuousMap ⟨fun x ↦ g (e x), g.continuous.comp e.continuous⟩
  left_inv f := by ext x; exact congrArg f (e.symm_apply_apply x)
  right_inv g := by ext y; exact congrArg g (e.apply_symm_apply y)
  map_mul' _ _ := by ext _; rfl
  continuous_toFun := continuous_iff_forall_eval.mpr fun y ↦ continuous_eval_const (e.symm y)
  continuous_invFun := continuous_iff_forall_eval.mpr fun x ↦ continuous_eval_const (e x)

@[to_additive (attr := simp, grind =) congrLeftAdd_apply]
theorem congrLeft_apply [Mul G] [ContinuousMul G] (e : X ≃ₜ Y)
    (f : PointwiseContinuousMap X G) (y : Y) : congrLeft e f y = f (e.symm y) := rfl

@[to_additive (attr := simp, grind =) congrLeftAdd_symm_apply]
theorem congrLeft_symm_apply [Mul G] [ContinuousMul G] (e : X ≃ₜ Y)
    (g : PointwiseContinuousMap Y G) (x : X) : (congrLeft e).symm g x = g (e x) := rfl

@[to_additive (attr := simp) congrLeftAdd_refl]
theorem congrLeft_refl [Mul G] [ContinuousMul G] :
    congrLeft (G := G) (Homeomorph.refl X) = ContinuousMulEquiv.refl _ := by ext _ _; rfl

@[to_additive (attr := simp) congrLeftAdd_trans]
theorem congrLeft_trans [Mul G] [ContinuousMul G] (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    congrLeft (G := G) (e₁.trans e₂) = (congrLeft e₁).trans (congrLeft e₂) := by ext _ _; rfl

variable (X) in
/-- A topological multiplicative isomorphism `e : G ≃ₜ* H` induces a topological multiplicative
isomorphism `C_p(X, G) ≃ₜ* C_p(X, H)` by postcomposition. -/
@[to_additive congrRightAdd /-- A topological additive isomorphism `e : G ≃ₜ+ H` induces a
topological additive isomorphism `C_p(X, G) ≃ₜ+ C_p(X, H)` by postcomposition. -/]
def congrRight [Mul G] [ContinuousMul G] [Mul H] [ContinuousMul H] (e : G ≃ₜ* H) :
    PointwiseContinuousMap X G ≃ₜ* PointwiseContinuousMap X H where
  toFun f := ofContinuousMap ⟨fun x ↦ e (f x), e.continuous_toFun.comp f.continuous⟩
  invFun g := ofContinuousMap ⟨fun x ↦ e.symm (g x), e.continuous_invFun.comp g.continuous⟩
  left_inv f := by ext x; exact e.symm_apply_apply (f x)
  right_inv g := by ext x; exact e.apply_symm_apply (g x)
  map_mul' f₁ f₂ := by ext x; exact map_mul e (f₁ x) (f₂ x)
  continuous_toFun := continuous_iff_forall_eval.mpr fun x ↦
    e.continuous_toFun.comp (continuous_eval_const x)
  continuous_invFun := continuous_iff_forall_eval.mpr fun x ↦
    e.continuous_invFun.comp (continuous_eval_const x)

@[to_additive (attr := simp, grind =) congrRightAdd_apply]
theorem congrRight_apply [Mul G] [ContinuousMul G] [Mul H] [ContinuousMul H]
    (e : G ≃ₜ* H) (f : PointwiseContinuousMap X G) (x : X) : congrRight X e f x = e (f x) := rfl

@[to_additive (attr := simp, grind =) congrRightAdd_symm_apply]
theorem congrRight_symm_apply [Mul G] [ContinuousMul G] [Mul H] [ContinuousMul H]
    (e : G ≃ₜ* H) (g : PointwiseContinuousMap X H) (x : X) :
    (congrRight X e).symm g x = e.symm (g x) := rfl

@[to_additive (attr := simp) congrRightAdd_refl]
theorem congrRight_refl [Mul G] [ContinuousMul G] :
    congrRight X (ContinuousMulEquiv.refl G) = ContinuousMulEquiv.refl _ := by ext _ _; rfl

@[to_additive (attr := simp) congrRightAdd_trans]
theorem congrRight_trans [Mul G] [ContinuousMul G] [Mul H] [ContinuousMul H]
    [Mul K] [ContinuousMul K] (e₁ : G ≃ₜ* H) (e₂ : H ≃ₜ* K) :
    congrRight X (e₁.trans e₂) = (congrRight X e₁).trans (congrRight X e₂) := by ext _ _; rfl

end Functoriality

section Products

variable {X G H : Type*} [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace H]
variable [Mul G] [ContinuousMul G] [Mul H] [ContinuousMul H]

variable (X G H) in
/-- Canonical topological multiplicative isomorphism `C_p(X, G × H) ≃ₜ* C_p(X, G) × C_p(X, H)`. -/
@[to_additive prodAddEquiv /-- Canonical topological additive isomorphism
`C_p(X, G × H) ≃ₜ+ C_p(X, G) × C_p(X, H)`. -/]
def prodEquiv :
    PointwiseContinuousMap X (G × H) ≃ₜ*
      PointwiseContinuousMap X G × PointwiseContinuousMap X H where
  toFun f :=
    (ofContinuousMap (ContinuousMap.fst.comp f.toContinuousMap),
     ofContinuousMap (ContinuousMap.snd.comp f.toContinuousMap))
  invFun p := ofContinuousMap (p.1.toContinuousMap.prodMk p.2.toContinuousMap)
  left_inv _ := by ext _ <;> rfl
  right_inv p := by rcases p with ⟨_, _⟩; ext _ <;> rfl
  map_mul' _ _ := by ext _ <;> rfl
  continuous_toFun :=
    (continuous_iff_forall_eval.mpr fun x ↦ continuous_fst.comp (continuous_eval_const x)).prodMk
      (continuous_iff_forall_eval.mpr fun x ↦ continuous_snd.comp (continuous_eval_const x))
  continuous_invFun := continuous_iff_forall_eval.mpr fun x ↦
    ((continuous_eval_const x).comp continuous_fst).prodMk
      ((continuous_eval_const x).comp continuous_snd)

@[to_additive (attr := simp, grind =) prodAddEquiv_apply_fst]
theorem prodEquiv_apply_fst (f : PointwiseContinuousMap X (G × H)) (x : X) :
    (prodEquiv X G H f).1 x = (f x).1 := rfl

@[to_additive (attr := simp, grind =) prodAddEquiv_apply_snd]
theorem prodEquiv_apply_snd (f : PointwiseContinuousMap X (G × H)) (x : X) :
    (prodEquiv X G H f).2 x = (f x).2 := rfl

@[to_additive (attr := simp, grind =) prodAddEquiv_symm_apply]
theorem prodEquiv_symm_apply (p : PointwiseContinuousMap X G × PointwiseContinuousMap X H) (x : X) :
    (prodEquiv X G H).symm p x = (p.1 x, p.2 x) := rfl

end Products

section Pi

variable {X I : Type*} [TopologicalSpace X] {G : I → Type*}
variable [∀ i, TopologicalSpace (G i)] [∀ i, Mul (G i)] [∀ i, ContinuousMul (G i)]

variable (X G) in
/-- Canonical topological multiplicative isomorphism `C_p(X, ∀ i, G i) ≃ₜ* ∀ i, C_p(X, G i)`. -/
@[to_additive piAddEquiv /-- Canonical topological additive isomorphism
`C_p(X, ∀ i, G i) ≃ₜ+ ∀ i, C_p(X, G i)`. -/]
def piEquiv :
    PointwiseContinuousMap X (∀ i, G i) ≃ₜ* ∀ i, PointwiseContinuousMap X (G i) where
  toFun f i := ofContinuousMap ((ContinuousMap.eval i).comp f.toContinuousMap)
  invFun g := ofContinuousMap ⟨fun x i ↦ g i x, continuous_pi fun i ↦ (g i).continuous⟩
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext _ _; rfl
  map_mul' _ _ := by ext _ _; rfl
  continuous_toFun := continuous_pi fun i ↦
    continuous_iff_forall_eval.mpr fun x ↦ (continuous_apply i).comp (continuous_eval_const x)
  continuous_invFun := continuous_iff_forall_eval.mpr fun x ↦
    continuous_pi fun i ↦ (continuous_eval_const x).comp (continuous_apply i)

@[to_additive (attr := simp, grind =) piAddEquiv_apply]
theorem piEquiv_apply (f : PointwiseContinuousMap X (∀ i, G i)) (i : I) (x : X) :
    piEquiv X G f i x = f x i := rfl

@[to_additive (attr := simp, grind =) piAddEquiv_symm_apply]
theorem piEquiv_symm_apply (g : ∀ i, PointwiseContinuousMap X (G i)) (x : X) (i : I) :
    (piEquiv X G).symm g x i = g i x := rfl

end Pi

section Currying

variable {X Y D G H : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
variable [TopologicalSpace G] [TopologicalSpace H]

variable (X D G) in
/-- For a discrete space `D`, currying yields a topological multiplicative isomorphism
`C_p(X × D, G) ≃ₜ* C_p(X, D → G)`. -/
@[to_additive curryDiscreteAddEquiv /-- For a discrete space `D`, currying yields a topological
additive isomorphism `C_p(X × D, G) ≃ₜ+ C_p(X, D → G)`. -/]
def curryDiscreteEquiv [DiscreteTopology D] [Mul G] [ContinuousMul G] :
    PointwiseContinuousMap (X × D) G ≃ₜ* PointwiseContinuousMap X (D → G) where
  toFun f := ofContinuousMap ⟨fun x d ↦ f (x, d),
    continuous_pi fun _ ↦ f.continuous.comp (continuous_id.prodMk continuous_const)⟩
  invFun g := ofContinuousMap ⟨fun p ↦ g p.1 p.2, by
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, d₀⟩
    have hSlice : Continuous (fun p : X × D ↦ g p.1 d₀) :=
      ((continuous_apply d₀).comp g.continuous).comp continuous_fst
    have hEq : (fun p : X × D ↦ g p.1 p.2) =ᶠ[𝓝 (x₀, d₀)] (fun p : X × D ↦ g p.1 d₀) := by
      filter_upwards [(isOpen_univ.prod (isOpen_discrete ({d₀} : Set D))).mem_nhds ⟨trivial, rfl⟩]
        with p hp
      have hd : p.2 = d₀ := hp.2
      simp [hd]
    exact hSlice.continuousAt.congr hEq.symm⟩
  left_inv _ := by ext ⟨_, _⟩; rfl
  right_inv _ := by ext _ _; rfl
  map_mul' _ _ := by ext _ _; rfl
  continuous_toFun := continuous_iff_forall_eval.mpr fun x ↦
    continuous_pi fun d ↦ continuous_eval_const (x, d)
  continuous_invFun := continuous_iff_forall_eval.mpr fun p ↦
    (continuous_apply p.2).comp (continuous_eval_const p.1)

@[to_additive (attr := simp, grind =) curryDiscreteAddEquiv_apply]
theorem curryDiscreteEquiv_apply [DiscreteTopology D] [Mul G] [ContinuousMul G]
    (f : PointwiseContinuousMap (X × D) G) (x : X) (d : D) :
    curryDiscreteEquiv X D G f x d = f (x, d) := rfl

@[to_additive (attr := simp, grind =) curryDiscreteAddEquiv_symm_apply]
theorem curryDiscreteEquiv_symm_apply [DiscreteTopology D] [Mul G] [ContinuousMul G]
    (g : PointwiseContinuousMap X (D → G)) (p : X × D) :
    (curryDiscreteEquiv X D G).symm g p = g p.1 p.2 := rfl

variable (X Y H) in
/-- Currying `C_p(X × Y, H) →ₜ* C_p(X, C_p(Y, H))` as a continuous monoid homomorphism. -/
@[to_additive curryAddHom /-- Currying `C_p(X × Y, H) →ₜ+ C_p(X, C_p(Y, H))` as a continuous
additive monoid homomorphism. -/]
def curryHom [Monoid H] [ContinuousMul H] :
    PointwiseContinuousMap (X × Y) H →ₜ*
      PointwiseContinuousMap X (PointwiseContinuousMap Y H) where
  toFun f := ofContinuousMap
    ⟨fun x ↦ ofContinuousMap ⟨fun y ↦ f (x, y),
        f.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      continuous_iff_forall_eval.mpr fun _ ↦
        f.continuous.comp (continuous_id.prodMk continuous_const)⟩
  map_one' := by ext _ _; rfl
  map_mul' _ _ := by ext _ _; rfl
  continuous_toFun := continuous_iff_forall_eval.mpr fun x ↦
    continuous_iff_forall_eval.mpr fun y ↦ continuous_eval_const (x, y)

@[to_additive (attr := simp, grind =) curryAddHom_apply]
theorem curryHom_apply [Monoid H] [ContinuousMul H]
    (f : PointwiseContinuousMap (X × Y) H) (x : X) (y : Y) : curryHom X Y H f x y = f (x, y) := rfl

variable (X Y H) in
/-- Currying `C_p(X × Y, H) → C_p(X, C_p(Y, H))` is a topological embedding. -/
@[to_additive isEmbedding_curryAddHom /-- Currying `C_p(X × Y, H) → C_p(X, C_p(Y, H))` is a
topological embedding. -/]
theorem isEmbedding_curryHom [Monoid H] [ContinuousMul H] : IsEmbedding (curryHom X Y H) := by
  refine ⟨isInducing_iff_nhds.mpr fun f ↦ ?_, fun f g h ↦ ?_⟩
  · apply le_antisymm
    · rw [← Filter.tendsto_iff_comap]
      exact (curryHom X Y H).continuous_toFun.continuousAt
    · change Tendsto id (comap (curryHom X Y H) (𝓝 (curryHom X Y H f))) (𝓝 f)
      rw [tendsto_iff_forall_eval]
      rintro ⟨x, y⟩
      exact ((continuous_eval_const y).comp (continuous_eval_const x)).continuousAt.tendsto.comp
        Filter.tendsto_comap
  · ext ⟨x, y⟩; exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

variable (X Y H) in
/-- Currying induces a topological group isomorphism from `C_p(X × Y, H)` onto the range subgroup
`(curryHom X Y H).range` inside `C_p(X, C_p(Y, H))`. -/
@[to_additive curryRangeAddEquiv /-- Currying induces a topological additive group isomorphism
from `C_p(X × Y, H)` onto the range subgroup `(curryAddHom X Y H).range` inside
`C_p(X, C_p(Y, H))`. -/]
def curryRangeEquiv [Group H] [IsTopologicalGroup H] :
    PointwiseContinuousMap (X × Y) H ≃ₜ* (curryHom X Y H).range where
  toFun f := ⟨curryHom X Y H f, ⟨f, rfl⟩⟩
  invFun g := ofContinuousMap ⟨fun p ↦ g.val p.1 p.2, by
    rcases g.property with ⟨f, hf⟩
    have hEq : (fun p : X × Y ↦ g.val p.1 p.2) = f := by funext ⟨x, y⟩; rw [← hf]; rfl
    rw [hEq]; exact f.continuous⟩
  left_inv _ := by ext ⟨_, _⟩; rfl
  right_inv _ := Subtype.ext (by ext _ _; rfl)
  map_mul' _ _ := Subtype.ext (by ext _ _; rfl)
  continuous_toFun := (curryHom X Y H).continuous_toFun.subtype_mk _
  continuous_invFun := continuous_iff_forall_eval.mpr fun p ↦
    ((continuous_eval_const p.2).comp (continuous_eval_const p.1)).comp continuous_subtypeVal

@[to_additive (attr := grind =) curryRangeAddEquiv_apply]
theorem curryRangeEquiv_apply [Group H] [IsTopologicalGroup H]
    (f : PointwiseContinuousMap (X × Y) H) (x : X) (y : Y) :
    (curryRangeEquiv X Y H f : PointwiseContinuousMap X (PointwiseContinuousMap Y H)) x y =
      f (x, y) := rfl

@[to_additive (attr := grind =) curryRangeAddEquiv_symm_apply]
theorem curryRangeEquiv_symm_apply [Group H] [IsTopologicalGroup H]
    (g : (curryHom X Y H).range) (p : X × Y) :
    (curryRangeEquiv X Y H).symm g p = g.val p.1 p.2 := rfl

end Currying

section Constants

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]

variable (X G) in
/-- Constant functions as a continuous monoid homomorphism `G →ₜ* C_p(X, G)`. -/
@[to_additive constAddHom /-- Constant functions as a continuous additive monoid homomorphism
`G →ₜ+ C_p(X, G)`. -/]
def constHom [Monoid G] [ContinuousMul G] : G →ₜ* PointwiseContinuousMap X G where
  toFun g := const X g
  map_one' := by ext _; rfl
  map_mul' _ _ := by ext _; rfl
  continuous_toFun := continuous_iff_forall_eval.mpr fun _ ↦ continuous_id

@[to_additive (attr := simp, grind =) constAddHom_apply]
theorem constHom_apply [Monoid G] [ContinuousMul G] (g : G) (x : X) : constHom X G g x = g := rfl

variable (X G) in
/-- When `X` is nonempty, `constHom X G` is a topological embedding. -/
@[to_additive isEmbedding_constAddHom /-- When `X` is nonempty, `constAddHom X G` is a topological
embedding. -/]
theorem isEmbedding_constHom [Nonempty X] [Monoid G] [ContinuousMul G] :
    IsEmbedding (constHom X G) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hLeft : LeftInverse (fun f : PointwiseContinuousMap X G ↦ f x₀) (constHom X G) :=
    fun _ ↦ rfl
  exact hLeft.isEmbedding (continuous_eval_const x₀) (constHom X G).continuous_toFun

variable (X G) in
/-- When `G` is Hausdorff, the range of `constHom X G` is closed in `C_p(X, G)`. -/
@[to_additive isClosed_range_constAddHom /-- When `G` is Hausdorff, the range of `constAddHom X G`
is closed in `C_p(X, G)`. -/]
theorem isClosed_range_constHom [T2Space G] [Monoid G] [ContinuousMul G] :
    IsClosed (Set.range (constHom X G)) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hEq : Set.range (constHom X G) =
        ⋂ x : X, {f : PointwiseContinuousMap X G | f x = f x₀} := by
      ext f
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hg⟩ _ ↦ by rw [← hg]; rfl, fun h ↦ ⟨f x₀, ext fun x ↦ (h x).symm⟩⟩
    rw [hEq]
    exact isClosed_iInter fun x ↦
      isClosed_eq (continuous_eval_const x) (continuous_eval_const x₀)
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
    have hEq : Set.range (constHom X G) = Set.univ := by
      ext f; simp only [Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨1, ext fun x ↦ hEmpty.elim x⟩
    rw [hEq]; exact isClosed_univ

variable (X G) in
/-- The subgroup of constant continuous maps inside `C_p(X, G)`. -/
@[to_additive /-- The additive subgroup of constant continuous maps inside `C_p(X, G)`. -/]
def constSubgroup [Group G] [IsTopologicalGroup G] : Subgroup (PointwiseContinuousMap X G) :=
  (constHom X G).range

@[to_additive (attr := simp, grind =)]
theorem mem_constSubgroup [Group G] [IsTopologicalGroup G] {f : PointwiseContinuousMap X G} :
    f ∈ constSubgroup X G ↔ ∃ g : G, constHom X G g = f := Iff.rfl

variable (X G) in
/-- For nonempty `X` and a topological group `G`, `G` is topologically isomorphic to the subgroup
`constSubgroup X G` of constant functions in `C_p(X, G)`. -/
@[to_additive /-- For nonempty `X` and a topological additive group `G`, `G` is topologically
isomorphic to the subgroup `constAddSubgroup X G` of constant functions in `C_p(X, G)`. -/]
noncomputable def constSubgroupEquiv [Nonempty X] [Group G] [IsTopologicalGroup G] :
    G ≃ₜ* constSubgroup X G where
  toFun g := ⟨constHom X G g, ⟨g, rfl⟩⟩
  invFun f := f.val (Classical.arbitrary X)
  left_inv _ := rfl
  right_inv f := Subtype.ext <| by
    rcases f.property with ⟨g, hg⟩
    change constHom X G (f.val (Classical.arbitrary X)) = f.val
    rw [← hg]; rfl
  map_mul' _ _ := Subtype.ext (by ext _; rfl)
  continuous_toFun := (constHom X G).continuous_toFun.subtype_mk _
  continuous_invFun := (continuous_eval_const (Classical.arbitrary X)).comp continuous_subtypeVal

@[to_additive (attr := simp, grind =)]
theorem constSubgroupEquiv_apply [Nonempty X] [Group G] [IsTopologicalGroup G]
    (g : G) (x : X) : (constSubgroupEquiv X G g : PointwiseContinuousMap X G) x = g := rfl

@[to_additive]
theorem constSubgroupEquiv_symm_apply [Nonempty X] [Group G] [IsTopologicalGroup G]
    (f : constSubgroup X G) (x : X) : (constSubgroupEquiv X G).symm f = f.val x := by
  rcases f.property with ⟨g, hg⟩
  change f.val (Classical.arbitrary X) = f.val x
  rw [← hg]; rfl

end Constants

section DisjointClopenCover

variable {X I G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Mul G] [ContinuousMul G]

/-- Given a pairwise disjoint open (hence clopen) cover `U : I → Set X` of `Set.univ`,
restriction induces a topological multiplicative isomorphism
`C_p(X, G) ≃ₜ* ∀ i, C_p(U i, G)`. -/
@[to_additive disjointClopenCoverAddEquiv /-- Given a pairwise disjoint open (hence clopen) cover
`U : I → Set X` of `Set.univ`, restriction induces a topological additive isomorphism
`C_p(X, G) ≃ₜ+ ∀ i, C_p(U i, G)`. -/]
noncomputable def disjointClopenCoverEquiv
    (U : I → Set X) (hU_open : ∀ i, IsOpen (U i))
    (hU_disj : Pairwise (Disjoint on U)) (hU_cover : ⋃ i, U i = Set.univ) :
    PointwiseContinuousMap X G ≃ₜ* ∀ i, PointwiseContinuousMap (U i) G :=
  let idx : X → I := fun x ↦
    (Set.mem_iUnion.mp (by rw [hU_cover]; exact Set.mem_univ x)).choose
  have hmem : ∀ x, x ∈ U (idx x) := fun x ↦
    (Set.mem_iUnion.mp (by rw [hU_cover]; exact Set.mem_univ x)).choose_spec
  have huniq : ∀ {x : X} {i : I}, x ∈ U i → idx x = i := fun {x i} hxi ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hU_disj hne) (hmem x) hxi
  have hcongr : ∀ (g : ∀ i, PointwiseContinuousMap (U i) G) {i j : I} (hij : i = j)
      {y : X} (hyi : y ∈ U i) (hyj : y ∈ U j), g i ⟨y, hyi⟩ = g j ⟨y, hyj⟩ := by
    intro g i j hij y hyi hyj; subst hij; rfl
  { toFun := fun f i ↦
      ofContinuousMap ⟨fun x : U i ↦ f x.val, f.continuous.comp continuous_subtypeVal⟩
    invFun := fun g ↦ ofContinuousMap ⟨fun x ↦ g (idx x) ⟨x, hmem x⟩, by
      rw [continuous_iff_continuousAt]
      intro x₀
      have hContOn : ContinuousOn (fun x ↦ g (idx x) ⟨x, hmem x⟩) (U (idx x₀)) := by
        intro x hx
        rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx]
        have hEqR : (U (idx x₀)).domRestrict (fun y ↦ g (idx y) ⟨y, hmem y⟩) =
            fun y ↦ g (idx x₀) y := by
          funext ⟨y, hy⟩; exact hcongr g (huniq hy) (hmem y) hy
        rw [hEqR]
        exact (g (idx x₀)).continuous.continuousAt
      exact hContOn.continuousAt ((hU_open (idx x₀)).mem_nhds (hmem x₀))⟩
    left_inv := fun _ ↦ by ext _; rfl
    right_inv := fun g ↦ by ext i ⟨x, hx⟩; exact hcongr g (huniq hx) (hmem x) hx
    map_mul' := fun _ _ ↦ by ext _ ⟨_, _⟩; rfl
    continuous_toFun := continuous_pi fun _ ↦
      continuous_iff_forall_eval.mpr fun x ↦ continuous_eval_const x.val
    continuous_invFun := continuous_iff_forall_eval.mpr fun x ↦
      (continuous_eval_const (⟨x, hmem x⟩ : U (idx x))).comp (continuous_apply (idx x)) }

@[to_additive (attr := simp, grind =) disjointClopenCoverAddEquiv_apply]
theorem disjointClopenCoverEquiv_apply (U : I → Set X) (hU_open : ∀ i, IsOpen (U i))
    (hU_disj : Pairwise (Disjoint on U)) (hU_cover : ⋃ i, U i = Set.univ)
    (f : PointwiseContinuousMap X G) (i : I) (x : U i) :
    disjointClopenCoverEquiv U hU_open hU_disj hU_cover f i x = f x.val := rfl

@[to_additive disjointClopenCoverAddEquiv_symm_apply]
theorem disjointClopenCoverEquiv_symm_apply (U : I → Set X) (hU_open : ∀ i, IsOpen (U i))
    (hU_disj : Pairwise (Disjoint on U)) (hU_cover : ⋃ i, U i = Set.univ)
    (g : ∀ i, PointwiseContinuousMap (U i) G) {i : I} {x : X} (hx : x ∈ U i) :
    (disjointClopenCoverEquiv U hU_open hU_disj hU_cover).symm g x = g i ⟨x, hx⟩ := by
  have hApply := disjointClopenCoverEquiv_apply U hU_open hU_disj hU_cover
    ((disjointClopenCoverEquiv U hU_open hU_disj hU_cover).symm g) i ⟨x, hx⟩
  simpa using hApply.symm

end DisjointClopenCover

/-! ### Subspace and subgroup of continuous homomorphisms -/

section HomSubspace

variable {G G₁ G₂ H H₁ H₂ : Type*}
variable [TopologicalSpace G] [TopologicalSpace G₁] [TopologicalSpace G₂]
variable [TopologicalSpace H] [TopologicalSpace H₁] [TopologicalSpace H₂]

variable (G H) in
/-- The subspace $\mathrm{Chom}_p(G, H) \subseteq C_p(G, H)$ of continuous monoid homomorphisms. -/
@[to_additive addHomSubspace /-- The subspace $\mathrm{Chom}_p(G, H) \subseteq C_p(G, H)$ of
continuous additive monoid homomorphisms. -/]
def homSubspace [Monoid G] [Monoid H] : Set (PointwiseContinuousMap G H) :=
  {f | f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y}

@[to_additive addHomSubspace_def]
theorem homSubspace_def [Monoid G] [Monoid H] :
    homSubspace G H = {f : PointwiseContinuousMap G H | f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y} :=
  rfl

@[to_additive (attr := simp, grind =) mem_addHomSubspace]
theorem mem_homSubspace [Monoid G] [Monoid H] {f : PointwiseContinuousMap G H} :
    f ∈ homSubspace G H ↔ f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y := Iff.rfl

/-- For groups `G` and `H`, membership in `homSubspace G H` is characterized by multiplicativity
alone. -/
@[to_additive mem_addHomSubspace_iff_map_add /-- For additive groups `G` and `H`, membership in
`addHomSubspace G H` is characterized by additivity alone. -/]
theorem mem_homSubspace_iff_map_mul [Group G] [Group H] {f : PointwiseContinuousMap G H} :
    f ∈ homSubspace G H ↔ ∀ x y, f (x * y) = f x * f y := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact mul_left_cancel (by rw [← h 1 1, mul_one, mul_one] : f 1 * f 1 = f 1 * 1)

variable (G H) in
/-- When `H` is Hausdorff with continuous multiplication, `homSubspace G H` is closed in
`C_p(G, H)`. -/
@[to_additive isClosed_addHomSubspace /-- When `H` is Hausdorff with continuous addition,
`addHomSubspace G H` is closed in `C_p(G, H)`. -/]
theorem isClosed_homSubspace [Monoid G] [Monoid H] [ContinuousMul H] [T2Space H] :
    IsClosed (homSubspace G H) := by
  have hEq : homSubspace G H =
      {f : PointwiseContinuousMap G H | f 1 = 1} ∩
        ⋂ x : G, ⋂ y : G, {f : PointwiseContinuousMap G H | f (x * y) = f x * f y} := by
    ext f; simp [homSubspace]
  rw [hEq]
  refine (isClosed_eq (continuous_eval_const 1) continuous_const).inter ?_
  refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
  exact isClosed_eq (continuous_eval_const (x * y))
    ((continuous_eval_const x).mul (continuous_eval_const y))

variable (G H) in
/-- The subgroup $\mathrm{Chom}_p(G, H)$ of continuous homomorphisms inside $C_p(G, H)$ when
$H$ is an abelian topological group. -/
@[to_additive addHomSubgroup /-- The additive subgroup $\mathrm{Chom}_p(G, H)$ of continuous
additive homomorphisms inside $C_p(G, H)$ when $H$ is an abelian topological additive group. -/]
def homSubgroup [Monoid G] [CommGroup H] [IsTopologicalGroup H] :
    Subgroup (PointwiseContinuousMap G H) where
  carrier := homSubspace G H
  one_mem' := ⟨rfl, fun _ _ ↦ (one_mul 1).symm⟩
  mul_mem' {f g} hf hg := ⟨by simp [hf.1, hg.1], fun x y ↦ by
    simp only [mul_apply, hf.2, hg.2]; exact mul_mul_mul_comm (f x) (f y) (g x) (g y)⟩
  inv_mem' {f} hf := ⟨by simp [hf.1], fun x y ↦ by
    simp only [inv_apply, hf.2]; exact mul_inv (f x) (f y)⟩

@[to_additive (attr := simp, grind =) mem_addHomSubgroup]
theorem mem_homSubgroup [Monoid G] [CommGroup H] [IsTopologicalGroup H]
    {f : PointwiseContinuousMap G H} :
    f ∈ homSubgroup G H ↔ f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y := Iff.rfl

@[to_additive (attr := simp) coe_addHomSubgroup]
theorem coe_homSubgroup [Monoid G] [CommGroup H] [IsTopologicalGroup H] :
    (homSubgroup G H : Set (PointwiseContinuousMap G H)) = homSubspace G H := rfl

/-- A topological monoid isomorphism `e : G₁ ≃ₜ* G₂` induces a topological group isomorphism
`homSubgroup G₁ H ≃ₜ* homSubgroup G₂ H` by precomposition with `e.symm`. -/
@[to_additive addHomSubgroupCongrLeft /-- A topological additive monoid isomorphism
`e : G₁ ≃ₜ+ G₂` induces a topological additive group isomorphism
`addHomSubgroup G₁ H ≃ₜ+ addHomSubgroup G₂ H` by precomposition with `e.symm`. -/]
def homSubgroupCongrLeft [Monoid G₁] [Monoid G₂] [CommGroup H] [IsTopologicalGroup H]
    (e : G₁ ≃ₜ* G₂) : homSubgroup G₁ H ≃ₜ* homSubgroup G₂ H where
  toFun f :=
    ⟨congrLeft e.toHomeomorph f.val, ⟨by simp [f.property.1], fun x y ↦ by simp [map_mul,
      f.property.2]⟩⟩
  invFun g :=
    ⟨(congrLeft e.toHomeomorph).symm g.val, ⟨by simp [g.property.1], fun x y ↦ by simp [map_mul,
      g.property.2]⟩⟩
  left_inv f := Subtype.ext ((congrLeft e.toHomeomorph).symm_apply_apply f.val)
  right_inv g := Subtype.ext ((congrLeft e.toHomeomorph).apply_symm_apply g.val)
  map_mul' f₁ f₂ := Subtype.ext (map_mul (congrLeft e.toHomeomorph) f₁.val f₂.val)
  continuous_toFun :=
    ((congrLeft e.toHomeomorph).continuous_toFun.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((congrLeft e.toHomeomorph).continuous_invFun.comp continuous_subtypeVal).subtype_mk _

@[to_additive (attr := simp, grind =) addHomSubgroupCongrLeft_apply]
theorem homSubgroupCongrLeft_apply [Monoid G₁] [Monoid G₂] [CommGroup H] [IsTopologicalGroup H]
    (e : G₁ ≃ₜ* G₂) (f : homSubgroup G₁ H) (y : G₂) :
    (homSubgroupCongrLeft e f : PointwiseContinuousMap G₂ H) y = f.val (e.symm y) := rfl

@[to_additive (attr := simp, grind =) addHomSubgroupCongrLeft_symm_apply]
theorem homSubgroupCongrLeft_symm_apply [Monoid G₁] [Monoid G₂] [CommGroup H] [IsTopologicalGroup H]
    (e : G₁ ≃ₜ* G₂) (g : homSubgroup G₂ H) (x : G₁) :
    ((homSubgroupCongrLeft e).symm g : PointwiseContinuousMap G₁ H) x = g.val (e x) := rfl

variable (G) in
/-- A topological group isomorphism `e : H₁ ≃ₜ* H₂` induces a topological group isomorphism
`homSubgroup G H₁ ≃ₜ* homSubgroup G H₂` by postcomposition. -/
@[to_additive addHomSubgroupCongrRight /-- A topological additive group isomorphism
`e : H₁ ≃ₜ+ H₂` induces a topological additive group isomorphism
`addHomSubgroup G H₁ ≃ₜ+ addHomSubgroup G H₂` by postcomposition. -/]
def homSubgroupCongrRight [Monoid G] [CommGroup H₁] [IsTopologicalGroup H₁]
    [CommGroup H₂] [IsTopologicalGroup H₂] (e : H₁ ≃ₜ* H₂) :
    homSubgroup G H₁ ≃ₜ* homSubgroup G H₂ where
  toFun f := ⟨congrRight G e f.val, ⟨by simp [f.property.1], fun x y ↦ by simp [f.property.2,
    map_mul]⟩⟩
  invFun g :=
    ⟨(congrRight G e).symm g.val, ⟨by simp [g.property.1], fun x y ↦ by simp [g.property.2,
    map_mul]⟩⟩
  left_inv f := Subtype.ext ((congrRight G e).symm_apply_apply f.val)
  right_inv g := Subtype.ext ((congrRight G e).apply_symm_apply g.val)
  map_mul' f₁ f₂ := Subtype.ext (map_mul (congrRight G e) f₁.val f₂.val)
  continuous_toFun :=
    ((congrRight G e).continuous_toFun.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((congrRight G e).continuous_invFun.comp continuous_subtypeVal).subtype_mk _

@[to_additive (attr := simp, grind =) addHomSubgroupCongrRight_apply]
theorem homSubgroupCongrRight_apply [Monoid G] [CommGroup H₁] [IsTopologicalGroup H₁]
    [CommGroup H₂] [IsTopologicalGroup H₂] (e : H₁ ≃ₜ* H₂) (f : homSubgroup G H₁) (x : G) :
    (homSubgroupCongrRight G e f : PointwiseContinuousMap G H₂) x = e (f.val x) := rfl

@[to_additive (attr := simp, grind =) addHomSubgroupCongrRight_symm_apply]
theorem homSubgroupCongrRight_symm_apply [Monoid G] [CommGroup H₁] [IsTopologicalGroup H₁]
    [CommGroup H₂] [IsTopologicalGroup H₂] (e : H₁ ≃ₜ* H₂) (g : homSubgroup G H₂) (x : G) :
    ((homSubgroupCongrRight G e).symm g : PointwiseContinuousMap G H₁) x = e.symm (g.val x) := rfl

end HomSubspace

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive and negative witness for `addHomSubspace ℝ ℝ`: the identity map belongs to
`addHomSubspace ℝ ℝ`, whereas the constant map `1` does not. -/
theorem exists_mem_and_not_mem_addHomSubspace_real :
    (∃ f : PointwiseContinuousMap ℝ ℝ, f ∈ addHomSubspace ℝ ℝ) ∧
      (∃ f : PointwiseContinuousMap ℝ ℝ, f ∉ addHomSubspace ℝ ℝ) :=
  ⟨⟨ofContinuousMap (ContinuousMap.id ℝ), ⟨rfl, fun _ _ ↦ rfl⟩⟩,
   ⟨const ℝ (1 : ℝ), fun h ↦ one_ne_zero h.1⟩⟩

/-- Positive and negative witness for `addHomSubspace UnitAddCircle UnitAddCircle`: the identity
map belongs to `addHomSubspace UnitAddCircle UnitAddCircle`, whereas a nonzero constant map does
not. -/
theorem exists_mem_and_not_mem_addHomSubspace_unitAddCircle :
    (∃ f : PointwiseContinuousMap UnitAddCircle UnitAddCircle,
        f ∈ addHomSubspace UnitAddCircle UnitAddCircle) ∧
      (∃ f : PointwiseContinuousMap UnitAddCircle UnitAddCircle,
        f ∉ addHomSubspace UnitAddCircle UnitAddCircle) := by
  have hHalf : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
    intro h
    rw [AddCircle.coe_eq_zero_iff] at h
    rcases h with ⟨n, hn⟩
    have hn' : (n : ℝ) = 1 / 2 := by simpa using hn
    have h0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
    have h1 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  exact ⟨⟨ofContinuousMap (ContinuousMap.id UnitAddCircle), ⟨rfl, fun _ _ ↦ rfl⟩⟩,
    ⟨const UnitAddCircle ((1 / 2 : ℝ) : UnitAddCircle), fun h ↦ hHalf h.1⟩⟩

/-- Positive and negative witness for `addHomSubspace (ZMod 2) (ZMod 2)` and `subbaseSet`: the
identity map is an additive homomorphism while the constant map `1` is not, and the open cylinder
$W(0, \{0\})$ contains `0` but omits `const (ZMod 2) 1`. -/
theorem exists_witnesses_zmod_two :
    (∃ f : PointwiseContinuousMap (ZMod 2) (ZMod 2), f ∈ addHomSubspace (ZMod 2) (ZMod 2)) ∧
      (∃ f : PointwiseContinuousMap (ZMod 2) (ZMod 2), f ∉ addHomSubspace (ZMod 2) (ZMod 2)) ∧
      (∃ f : PointwiseContinuousMap (ZMod 2) (ZMod 2),
        f ∈ subbaseSet (0 : ZMod 2) ({0} : Set (ZMod 2))) ∧
      (∃ f : PointwiseContinuousMap (ZMod 2) (ZMod 2),
        f ∉ subbaseSet (0 : ZMod 2) ({0} : Set (ZMod 2))) :=
  ⟨⟨ofContinuousMap (ContinuousMap.id (ZMod 2)), ⟨rfl, fun _ _ ↦ rfl⟩⟩,
   ⟨const (ZMod 2) (1 : ZMod 2), fun h ↦ one_ne_zero h.1⟩,
   ⟨0, rfl⟩,
   ⟨const (ZMod 2) (1 : ZMod 2), one_ne_zero⟩⟩

/-- Positive and negative witness for `setSubbaseSet` on `ℝ`: the zero function belongs to
$W(\{0\}, (-1, 1))$, while the constant function `2` does not. -/
theorem exists_mem_and_not_mem_setSubbaseSet_real :
    (∃ f : PointwiseContinuousMap ℝ ℝ, f ∈ setSubbaseSet ({0} : Set ℝ) (Set.Ioo (-1) 1)) ∧
      (∃ f : PointwiseContinuousMap ℝ ℝ, f ∉ setSubbaseSet ({0} : Set ℝ) (Set.Ioo (-1) 1)) := by
  refine ⟨⟨0, ?_⟩, ⟨const ℝ (2 : ℝ), ?_⟩⟩
  · intro x hx
    simp only [Set.mem_singleton_iff] at hx; subst hx
    simp only [zero_apply, Set.mem_Ioo]; constructor <;> norm_num
  · intro h
    have h2 : (2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := h (Set.mem_singleton 0)
    linarith [h2.2]

end Witnesses

end PointwiseContinuousMap
