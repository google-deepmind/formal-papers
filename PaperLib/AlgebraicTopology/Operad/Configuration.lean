module

public import PaperLib.CategoryTheory.Operad.Associative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.LocallyConstant.Basic

import TauCeti.AlgebraicTopology.Sphere.Contractible
import TauCeti.Topology.Constructions.Pi

/-!
# Coordinate-Free Ordered Configuration Spaces, Open-Cube Models, and Homotopy Types

Coordinate-free ordered configuration spaces `OrderedConfigurationSpace X I` of injective `I`-tuples
in `X`, open-interval and open-cube homeomorphism models, one-dimensional linear-order chambers and
`π₀`, the binary Gauss sphere homotopy equivalence, higher path-connectedness, and Milnor's
infinite-cube contractibility theorem.

## Main declarations

- `PaperLib.Topology.OrderedConfigurationSpace`,
  `PaperLib.Topology.OrderedConfigurationSpace.reindexHomeomorph`,
  `PaperLib.Topology.OrderedConfigurationSpace.mapOfEmbedding`,
  `PaperLib.Topology.OrderedConfigurationSpace.congrHomeomorph`,
  `PaperLib.Topology.OrderedConfigurationSpace.isOpenEmbedding_coe`: coordinate-free ordered
  configurations, free `(Equiv.Perm I)ᵐᵒᵖ`-action, and open-embedding structure.
- `PaperLib.Topology.OpenUnitInterval`, `PaperLib.Topology.openUnitIntervalHomeomorphReal`,
  `PaperLib.Topology.strictMono_openUnitIntervalHomeomorphReal`,
  `PaperLib.Topology.openCubePiHomeomorph`, `PaperLib.Topology.openCubeHomeomorphEuclidean`,
  `PaperLib.Topology.openCubeConfigHomeomorphEuclidean`,
  `PaperLib.Topology.openOneCubeConfigHomeomorph`: open-interval and open-cube configuration
  models.
- `PaperLib.Topology.OrderedConfigurationSpace.configLinearOrder`,
  `PaperLib.Topology.OrderedConfigurationSpace.orderChamber`,
  `PaperLib.Topology.OrderedConfigurationSpace.stdOrderConfig`,
  `PaperLib.Topology.OrderedConfigurationSpace.retractToStdOrderConfigHomotopy`,
  `PaperLib.Topology.OrderedConfigurationSpace.configOpenUnitIntervalZerothHomotopyEquiv`:
  linear-order chambers, convex chamber contractions, and `π₀(Conf_I((0, 1))) ≃ LinearOrder I`.
- `PaperLib.Topology.OrderedConfigurationSpace.binaryGaussMap`,
  `PaperLib.Topology.OrderedConfigurationSpace.binaryConfigHomotopyEquivSphere`,
  `PaperLib.Topology.OrderedConfigurationSpace.not_contractibleSpace_binaryConfig`,
  `PaperLib.Topology.OrderedConfigurationSpace.pathConnectedSpace_of_one_lt_rank`,
  `PaperLib.Topology.OrderedConfigurationSpace.instContractibleSpaceNatOpenUnitInterval`: binary
  Gauss sphere equivalence, non-contractibility, path-connectedness, and infinite-cube
  contractibility.

## References

* Florian Frick, Michael Harrison, *On inscribed trapezoids and affinely 3-regular maps*,
  arXiv:2109.05985 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Topology
open _root_.Topology ContinuousMap
universe u v w

/-- Coordinate-free ordered configuration space of pairwise distinct `I`-indexed points in `X`. -/
structure OrderedConfigurationSpace (X : Type u) (I : Type v) : Type (max u v) where
  /-- The underlying `I`-indexed tuple of points in `X`. -/
  toFun : I → X
  /-- Pairwise distinctness of all `I`-indexed points. -/
  injective' : Function.Injective toFun

namespace OrderedConfigurationSpace

section SetTheoretic
variable {X : Type u} {I : Type v} {I' : Type w}

/-- Function-like coercion evaluating an ordered configuration at an index `i : I`. -/
instance instFunLike : FunLike (OrderedConfigurationSpace X I) I X :=
  ⟨toFun, fun p q h ↦ by cases p; cases q; congr⟩

/-- Extensionality for ordered configurations: two configurations coincide if they agree at every
index. -/
@[ext] theorem ext {p q : OrderedConfigurationSpace X I} (h : ∀ i, p i = q i) : p = q :=
  DFunLike.ext p q h

/-- Evaluating a constructed ordered configuration recovers its underlying map. -/
@[simp, grind =] lemma mk_apply (f : I → X) (hf : Function.Injective f) (i : I) :
    (⟨f, hf⟩ : OrderedConfigurationSpace X I) i = f i := by rfl

/-- Every ordered configuration is an injective map `I → X`. -/
theorem injective (p : OrderedConfigurationSpace X I) : Function.Injective p := p.injective'

/-- Two evaluations of an ordered configuration coincide if and only if their indices coincide. -/
@[simp, grind =] theorem apply_eq_iff (p : OrderedConfigurationSpace X I) {i j : I} :
    p i = p j ↔ i = j := p.injective.eq_iff

/-- Distinct indices are mapped to distinct points by an ordered configuration. -/
theorem apply_ne (p : OrderedConfigurationSpace X I) {i j : I} (h : i ≠ j) :
    p i ≠ p j := p.injective.ne h

/-- Contravariant reindexing of an ordered configuration along a bijection `e : I' ≃ I`. -/
def reindex (e : I' ≃ I) (p : OrderedConfigurationSpace X I) : OrderedConfigurationSpace X I' :=
  ⟨p ∘ e, p.injective.comp e.injective⟩

/-- Definitional unfolding of `OrderedConfigurationSpace.reindex`. -/
lemma reindex_def (e : I' ≃ I) (p : OrderedConfigurationSpace X I) :
    p.reindex e = ⟨p ∘ e, p.injective.comp e.injective⟩ := by rfl

/-- Evaluation of a reindexed ordered configuration at an index `i' : I'`. -/
@[simp, grind =] lemma reindex_apply (e : I' ≃ I) (p : OrderedConfigurationSpace X I) (i' : I') :
    p.reindex e i' = p (e i') := by rfl

/-- Reindexing an ordered configuration along `Equiv.refl` is the identity. -/
@[simp, grind =] theorem reindex_refl (p : OrderedConfigurationSpace X I) :
    p.reindex (Equiv.refl I) = p := by ext; rfl

/-- Contravariant composition law for reindexing ordered configurations along bijections. -/
theorem reindex_trans {I₁ I₂ I₃ : Type*} (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃)
    (p : OrderedConfigurationSpace X I₃) :
    p.reindex (e₁.trans e₂) = (p.reindex e₂).reindex e₁ := by ext; rfl

/-- Reindexing along `e` followed by `e.symm` recovers the original ordered configuration. -/
@[simp, grind =] theorem reindex_symm_reindex (e : I' ≃ I) (p : OrderedConfigurationSpace X I) :
    (p.reindex e).reindex e.symm = p := by ext i; simp

/-- Right scalar multiplication of `(Equiv.Perm I)ᵐᵒᵖ` by `MulOpposite.op g • p = p.reindex g`. -/
instance instSMulPermOp : SMul (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I) :=
  ⟨fun g p ↦ p.reindex g.unop⟩

/-- Definitional unfolding of the `(Equiv.Perm I)ᵐᵒᵖ` scalar action on ordered configurations. -/
lemma smul_def (g : (Equiv.Perm I)ᵐᵒᵖ) (p : OrderedConfigurationSpace X I) :
    g • p = p.reindex g.unop := by rfl

/-- Action of `MulOpposite.op g` on an ordered configuration is reindexing by `g`. -/
@[simp, grind =] lemma op_smul_eq_reindex (g : Equiv.Perm I) (p : OrderedConfigurationSpace X I) :
    MulOpposite.op g • p = p.reindex g := by rfl

/-- Right multiplicative action of `(Equiv.Perm I)ᵐᵒᵖ` on `OrderedConfigurationSpace X I`. -/
instance instMulActionPermOp : MulAction (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I) :=
  { one_smul := reindex_refl, mul_smul := fun g₁ g₂ p ↦ p.reindex_trans g₁.unop g₂.unop }

/-- Freeness of the symmetric group action: `p.reindex g = p` holds if and only if `g = 1`. -/
@[simp] theorem reindex_eq_self_iff (g : Equiv.Perm I) (p : OrderedConfigurationSpace X I) :
    p.reindex g = p ↔ g = 1 :=
  ⟨fun h ↦ Equiv.Perm.ext fun i ↦ p.injective (by simpa using DFunLike.congr_fun h i),
    fun h ↦ h ▸ p.reindex_refl⟩

/-- On an empty index type `I`, there is a unique ordered configuration in `X`. -/
instance instUniqueOfIsEmpty [IsEmpty I] : Unique (OrderedConfigurationSpace X I) :=
  ⟨⟨⟨isEmptyElim, fun i ↦ isEmptyElim i⟩⟩, fun _ ↦ ext fun i ↦ isEmptyElim i⟩

/-- No injective configuration of a nontrivial index set can land in a subsingleton target. -/
instance instIsEmptyOfSubsingleton [Subsingleton X] [Nontrivial I] :
    IsEmpty (OrderedConfigurationSpace X I) :=
  ⟨fun p ↦ let ⟨i, j, hij⟩ := exists_pair_ne I
    hij (p.injective (Subsingleton.elim (p i) (p j)))⟩

end SetTheoretic
section Topological
variable {X : Type u} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  {I : Type v} {I' : Type w}

/-- Subspace topology on `OrderedConfigurationSpace X I` induced from `I → X`. -/
instance instTopologicalSpace : TopologicalSpace (OrderedConfigurationSpace X I) :=
  TopologicalSpace.induced (⇑·) inferInstance

/-- Coercion to `I → X` is a topological inducing map. -/
theorem isInducing_coe : IsInducing (fun p : OrderedConfigurationSpace X I ↦ (p : I → X)) := ⟨rfl⟩

/-- Coercion to `I → X` is a topological embedding. -/
theorem isEmbedding_coe : IsEmbedding (fun p : OrderedConfigurationSpace X I ↦ (p : I → X)) :=
  ⟨isInducing_coe, DFunLike.coe_injective⟩

/-- `OrderedConfigurationSpace X I` inherits the Hausdorff property from `X`. -/
instance instT2Space [T2Space X] : T2Space (OrderedConfigurationSpace X I) :=
  isEmbedding_coe.t2Space

/-- The coercion `OrderedConfigurationSpace X I → (I → X)` is continuous. -/
@[continuity, fun_prop] theorem continuous_coe :
    Continuous (fun p : OrderedConfigurationSpace X I ↦ (p : I → X)) := isInducing_coe.continuous

/-- Evaluating an ordered configuration at a fixed index `i : I` is continuous. -/
@[continuity, fun_prop] theorem continuous_eval (i : I) :
    Continuous (fun p : OrderedConfigurationSpace X I ↦ p i) :=
  (continuous_apply i).comp continuous_coe

/-- Continuity into `OrderedConfigurationSpace X I` is equivalent to coordinatewise continuity. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → OrderedConfigurationSpace X I} :
    Continuous f ↔ ∀ i, Continuous (fun z ↦ f z i) := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]; rfl

/-- Contravariant reindexing along `e : I' ≃ I` as a homeomorphism of configuration spaces. -/
def reindexHomeomorph (e : I' ≃ I) :
    OrderedConfigurationSpace X I ≃ₜ OrderedConfigurationSpace X I' :=
  ⟨⟨reindex e, reindex e.symm, reindex_symm_reindex e, reindex_symm_reindex e.symm⟩,
    continuous_iff.mpr fun i' ↦ continuous_eval (e i'),
    continuous_iff.mpr fun i ↦ continuous_eval (e.symm i)⟩

/-- Applying `reindexHomeomorph e` acts as `OrderedConfigurationSpace.reindex e`. -/
@[simp, grind =] lemma reindexHomeomorph_apply (e : I' ≃ I) (p : OrderedConfigurationSpace X I) :
    reindexHomeomorph e p = p.reindex e := by rfl

/-- The inverse of `reindexHomeomorph e` is `reindexHomeomorph e.symm`. -/
@[simp, grind =] lemma reindexHomeomorph_symm (e : I' ≃ I) :
    (reindexHomeomorph (X := X) e).symm = reindexHomeomorph e.symm := by rfl

/-- The right `(Equiv.Perm I)ᵐᵒᵖ`-action on `OrderedConfigurationSpace X I` is continuous. -/
instance instContinuousConstSMulPermOp :
    ContinuousConstSMul (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I) :=
  ⟨fun g ↦ (reindexHomeomorph g.unop).continuous⟩

/-- Pushforward of ordered configurations along a topological embedding `f : X → Y`. -/
def mapOfEmbedding {f : X → Y} (hf : IsEmbedding f) :
    C(OrderedConfigurationSpace X I, OrderedConfigurationSpace Y I) :=
  ⟨fun p ↦ ⟨f ∘ p, hf.injective.comp p.injective⟩,
    continuous_iff.mpr fun i ↦ hf.continuous.comp (continuous_eval i)⟩

/-- Pointwise evaluation of `mapOfEmbedding hf` at an index `i : I`. -/
@[simp, grind =] lemma mapOfEmbedding_apply {f : X → Y} (hf : IsEmbedding f)
    (p : OrderedConfigurationSpace X I) (i : I) : mapOfEmbedding hf p i = f (p i) := by rfl

/-- Pushforward of ordered configurations along a topological embedding is itself an embedding. -/
theorem isEmbedding_mapOfEmbedding {f : X → Y} (hf : IsEmbedding f) :
    IsEmbedding (mapOfEmbedding (I := I) hf) := by
  have hind : IsInducing (fun g : I → X ↦ f ∘ g) := ⟨by
    simp_rw [Pi.topologicalSpace, induced_iInf, induced_compose]
    exact iInf_congr fun i ↦ by rw [hf.eq_induced, induced_compose]; rfl⟩
  have hpi : IsEmbedding (fun g : I → X ↦ f ∘ g) :=
    ⟨hind, fun _ _ h ↦ funext fun i ↦ hf.injective (congrFun h i)⟩
  exact .of_comp (mapOfEmbedding hf).continuous continuous_coe (hpi.comp isEmbedding_coe)

/-- Homeomorphism of ordered configuration spaces induced by a homeomorphism `h : X ≃ₜ Y`. -/
def congrHomeomorph (h : X ≃ₜ Y) :
    OrderedConfigurationSpace X I ≃ₜ OrderedConfigurationSpace Y I :=
  ⟨⟨mapOfEmbedding h.isEmbedding, mapOfEmbedding h.symm.isEmbedding,
    fun p ↦ by ext i; simp, fun q ↦ by ext i; simp⟩,
    (mapOfEmbedding h.isEmbedding).continuous, (mapOfEmbedding h.symm.isEmbedding).continuous⟩

/-- Pointwise evaluation of `congrHomeomorph h` at an index `i : I`. -/
@[simp, grind =] lemma congrHomeomorph_apply (h : X ≃ₜ Y) (p : OrderedConfigurationSpace X I)
    (i : I) : congrHomeomorph h p i = h (p i) := by rfl

/-- The inverse of `congrHomeomorph h` is `congrHomeomorph h.symm`. -/
@[simp, grind =] lemma congrHomeomorph_symm (h : X ≃ₜ Y) :
    (congrHomeomorph (I := I) h).symm = congrHomeomorph h.symm := by rfl

/-- `congrHomeomorph h` commutes with contravariant index reindexing `reindexHomeomorph e`. -/
lemma congrHomeomorph_reindex (h : X ≃ₜ Y) (e : I' ≃ I) (p : OrderedConfigurationSpace X I) :
    congrHomeomorph h (reindexHomeomorph e p) = reindexHomeomorph e (congrHomeomorph h p) := by
  ext; rfl

/-- Restriction of ordered configurations along an injection of index sets `j : J ↪ I`. -/
def restrict {J : Type*} (j : J ↪ I) :
    C(OrderedConfigurationSpace X I, OrderedConfigurationSpace X J) :=
  ⟨fun p ↦ ⟨p ∘ j, p.injective.comp j.injective⟩,
    continuous_iff.mpr fun k ↦ continuous_eval (j k)⟩

/-- Pointwise evaluation of `OrderedConfigurationSpace.restrict j` at an index `k : J`. -/
@[simp, grind =] lemma restrict_apply {J : Type*} (j : J ↪ I) (p : OrderedConfigurationSpace X I)
    (k : J) : restrict j p k = p (j k) := by rfl

/-- On a singleton index type `I`, `OrderedConfigurationSpace X I` is homeomorphic to `X`. -/
def uniqueHomeomorph [Unique I] : OrderedConfigurationSpace X I ≃ₜ X :=
  ⟨⟨fun p ↦ p default, fun x ↦ ⟨fun _ ↦ x, fun i j _ ↦ Subsingleton.elim i j⟩,
    fun p ↦ ext fun i ↦ congrArg p (Subsingleton.elim default i), fun _ ↦ rfl⟩,
    continuous_eval default, continuous_iff.mpr fun _ ↦ continuous_id⟩

/-- Forward evaluation of `uniqueHomeomorph` evaluates at the unique index `default`. -/
@[simp, grind =] lemma uniqueHomeomorph_apply [Unique I] (p : OrderedConfigurationSpace X I) :
    uniqueHomeomorph p = p default := by rfl

/-- Inverse evaluation of `uniqueHomeomorph` produces the constant configuration at `x`. -/
@[simp, grind =] lemma uniqueHomeomorph_symm_apply [Unique I] (x : X) (i : I) :
    uniqueHomeomorph.symm x i = x := by rfl

/-- In a Hausdorff space `X`, the set of injective tuples `I → X` over finite `I` is open. -/
theorem isOpen_setOf_injective [T2Space X] [Finite I] :
    IsOpen {f : I → X | Function.Injective f} := TauCeti.isOpen_setOf_injective

/-- For finite `I` and Hausdorff `X`, `OrderedConfigurationSpace X I → (I → X)` is open. -/
theorem isOpenEmbedding_coe [T2Space X] [Finite I] :
    IsOpenEmbedding (fun p : OrderedConfigurationSpace X I ↦ (p : I → X)) := by
  refine ⟨isEmbedding_coe, ?_⟩
  rw [show Set.range (fun p : OrderedConfigurationSpace X I ↦ (p : I → X)) =
      {f : I → X | Function.Injective f} from
    Set.ext fun f ↦ ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.injective, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩]
  exact isOpen_setOf_injective

end Topological
end OrderedConfigurationSpace

section OpenCubeModels

/-- The open unit interval `(0, 1) ⊆ ℝ` with its subspace topology and linear order. -/
abbrev OpenUnitInterval : Type := Set.Ioo (0 : ℝ) 1

/-- Midpoint `1 / 2` as the default element of `OpenUnitInterval`. -/
noncomputable instance instInhabitedOpenUnitInterval : Inhabited OpenUnitInterval :=
  ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩

/-- Distinct points `1 / 3` and `1 / 2` witnessing `Nontrivial OpenUnitInterval`. -/
instance instNontrivialOpenUnitInterval : Nontrivial OpenUnitInterval :=
  ⟨⟨1 / 3, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
    fun h ↦ by have := congrArg Subtype.val h; norm_num at this⟩

private lemma one_sub_sq_two_mul_sub_one_pos (t : OpenUnitInterval) :
    0 < 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.property.1, t.property.2]

private lemma radialInv_mem_Ioo (y : ℝ) :
    (1 + y / Real.sqrt (1 + y ^ 2)) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt := abs_lt.mp <| Real.sqrt_sq_eq_abs y ▸ Real.sqrt_lt_sqrt (sq_nonneg y)
    (lt_add_of_pos_left (y ^ 2) zero_lt_one)
  have h1 : (-1 : ℝ) < y / Real.sqrt (1 + y ^ 2) := (lt_div_iff₀ hs).mpr (by linarith [hlt.1])
  have h2 : y / Real.sqrt (1 + y ^ 2) < 1 := (div_lt_one hs).mpr hlt.2
  exact ⟨by linarith, by linarith⟩

/-- Explicit algebraic radial homeomorphism `(0, 1) ≃ₜ ℝ` given by
`t ↦ (2t - 1) / √(1 - (2t - 1)²)` with inverse `y ↦ (1 + y / √(1 + y²)) / 2`. -/
noncomputable def openUnitIntervalHomeomorphReal : OpenUnitInterval ≃ₜ ℝ where
  toFun t := (2 * (t : ℝ) - 1) / Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2)
  invFun y := ⟨(1 + y / Real.sqrt (1 + y ^ 2)) / 2, radialInv_mem_Ioo y⟩
  left_inv t := Subtype.ext <| by
    set u : ℝ := 2 * (t : ℝ) - 1
    have hu : 0 < 1 - u ^ 2 := one_sub_sq_two_mul_sub_one_pos t
    change (1 + (u / Real.sqrt (1 - u ^ 2)) /
      Real.sqrt (1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2)) / 2 = (t : ℝ)
    rw [show 1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2 = (1 - u ^ 2)⁻¹ by
      rw [div_pow, Real.sq_sqrt hu.le]; field_simp [hu.ne']; ring,
      Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hu).ne']
    dsimp [u]; ring
  right_inv y := by
    have hy : 0 < 1 + y ^ 2 := by positivity
    dsimp only
    rw [show 2 * ((1 + y / Real.sqrt (1 + y ^ 2)) / 2) - 1 = y / Real.sqrt (1 + y ^ 2) by ring,
      show 1 - (y / Real.sqrt (1 + y ^ 2)) ^ 2 = (1 + y ^ 2)⁻¹ by
        rw [div_pow, Real.sq_sqrt hy.le]; field_simp [hy.ne']; ring,
      Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hy).ne']
  continuous_toFun := by
    have hu : Continuous (fun t : OpenUnitInterval ↦ 2 * (t : ℝ) - 1) :=
      (continuous_const.mul continuous_subtypeVal).sub continuous_const
    exact hu.div (Continuous.sqrt (continuous_const.sub (hu.pow 2))) fun t ↦
      (Real.sqrt_pos.mpr (one_sub_sq_two_mul_sub_one_pos t)).ne'
  continuous_invFun := Continuous.subtype_mk ((continuous_const.add (continuous_id.div
    (Continuous.sqrt (continuous_const.add (continuous_id.pow 2))) fun y ↦
      (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg y))).ne')).div_const 2) _

/-- Explicit formula for the forward map `openUnitIntervalHomeomorphReal : (0, 1) ≃ₜ ℝ`. -/
@[simp, grind =] lemma openUnitIntervalHomeomorphReal_apply (t : OpenUnitInterval) :
    openUnitIntervalHomeomorphReal t =
      (2 * (t : ℝ) - 1) / Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2) := by rfl

/-- Explicit real-valued formula for the inverse map `openUnitIntervalHomeomorphReal.symm`. -/
@[simp, grind =] lemma openUnitIntervalHomeomorphReal_symm_coe (y : ℝ) :
    ((openUnitIntervalHomeomorphReal.symm y : OpenUnitInterval) : ℝ) =
      (1 + y / Real.sqrt (1 + y ^ 2)) / 2 := by rfl

/-- The radial homeomorphism `openUnitIntervalHomeomorphReal : (0, 1) ≃ₜ ℝ` is strictly monotone. -/
theorem strictMono_openUnitIntervalHomeomorphReal :
    StrictMono openUnitIntervalHomeomorphReal := fun a b hab ↦ by
  rw [openUnitIntervalHomeomorphReal_apply, openUnitIntervalHomeomorphReal_apply]
  set u : ℝ := 2 * (a : ℝ) - 1; set v : ℝ := 2 * (b : ℝ) - 1
  have huv : u < v := by have : (a : ℝ) < (b : ℝ) := hab; dsimp [u, v]; linarith
  have hu := one_sub_sq_two_mul_sub_one_pos a; have hv := one_sub_sq_two_mul_sub_one_pos b
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)]
  rcases le_or_gt v 0 with hv0 | hv0
  · have : u < 0 := huv.trans_le hv0
    have : Real.sqrt (1 - u ^ 2) < Real.sqrt (1 - v ^ 2) := Real.sqrt_lt_sqrt hu.le (by nlinarith)
    nlinarith [Real.sqrt_pos.mpr hu, Real.sqrt_pos.mpr hv]
  · rcases le_or_gt u 0 with hu0 | hu0
    · nlinarith [Real.sqrt_pos.mpr hu, Real.sqrt_pos.mpr hv]
    · have : Real.sqrt (1 - v ^ 2) < Real.sqrt (1 - u ^ 2) := Real.sqrt_lt_sqrt hv.le (by nlinarith)
      nlinarith [Real.sqrt_pos.mpr hu, Real.sqrt_pos.mpr hv]

/-- Coordinatewise homeomorphism `(D → (0, 1)) ≃ₜ (D → ℝ)` for any indexing type `D`. -/
noncomputable def openCubePiHomeomorph (D : Type*) : (D → OpenUnitInterval) ≃ₜ (D → ℝ) :=
  Homeomorph.piCongrRight fun _ ↦ openUnitIntervalHomeomorphReal

/-- Coordinatewise evaluation of `openCubePiHomeomorph`. -/
@[simp, grind =] lemma openCubePiHomeomorph_apply {D : Type*} (x : D → OpenUnitInterval) (d : D) :
    openCubePiHomeomorph D x d = openUnitIntervalHomeomorphReal (x d) := by rfl

/-- Coordinatewise evaluation of `(openCubePiHomeomorph D).symm`. -/
@[simp, grind =] lemma openCubePiHomeomorph_symm_apply {D : Type*} (y : D → ℝ) (d : D) :
    (openCubePiHomeomorph D).symm y d = openUnitIntervalHomeomorphReal.symm (y d) := by rfl

/-- Homeomorphism between `Fin n → (0, 1)` and `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def openCubeHomeomorphEuclidean (n : ℕ) :
    (Fin n → OpenUnitInterval) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (openCubePiHomeomorph (Fin n)).trans (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph

/-- Coordinatewise evaluation of `openCubeHomeomorphEuclidean`. -/
@[simp, grind =] lemma openCubeHomeomorphEuclidean_apply (n : ℕ) (x : Fin n → OpenUnitInterval)
    (k : Fin n) : openCubeHomeomorphEuclidean n x k = openUnitIntervalHomeomorphReal (x k) := by rfl

/-- Homeomorphism between ordered configurations in `(0, 1)^n` and in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def openCubeConfigHomeomorphEuclidean (n : ℕ) (I : Type v) :
    OrderedConfigurationSpace (Fin n → OpenUnitInterval) I ≃ₜ
      OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) I :=
  OrderedConfigurationSpace.congrHomeomorph (openCubeHomeomorphEuclidean n)

/-- Pointwise evaluation of `openCubeConfigHomeomorphEuclidean`. -/
@[simp, grind =] lemma openCubeConfigHomeomorphEuclidean_apply (n : ℕ) {I : Type v}
    (p : OrderedConfigurationSpace (Fin n → OpenUnitInterval) I) (i : I) :
    openCubeConfigHomeomorphEuclidean n I p i = openCubeHomeomorphEuclidean n (p i) := by rfl

/-- `openCubeConfigHomeomorphEuclidean` commutes with contravariant index bijections. -/
theorem openCubeConfigHomeomorphEuclidean_reindex (n : ℕ) {I : Type v} {I' : Type w}
    (e : I' ≃ I) (p : OrderedConfigurationSpace (Fin n → OpenUnitInterval) I) :
    openCubeConfigHomeomorphEuclidean n I' (OrderedConfigurationSpace.reindexHomeomorph e p) =
      OrderedConfigurationSpace.reindexHomeomorph e (openCubeConfigHomeomorphEuclidean n I p) :=
  OrderedConfigurationSpace.congrHomeomorph_reindex (openCubeHomeomorphEuclidean n) e p

/-- Canonical homeomorphism `Conf_I((0, 1)^1) ≃ₜ Conf_I((0, 1))`. -/
def openOneCubeConfigHomeomorph (I : Type v) :
    OrderedConfigurationSpace (Fin 1 → OpenUnitInterval) I ≃ₜ
      OrderedConfigurationSpace OpenUnitInterval I :=
  OrderedConfigurationSpace.congrHomeomorph (Homeomorph.funUnique (Fin 1) OpenUnitInterval)

/-- Pointwise evaluation of `openOneCubeConfigHomeomorph`. -/
@[simp, grind =] lemma openOneCubeConfigHomeomorph_apply {I : Type v}
    (p : OrderedConfigurationSpace (Fin 1 → OpenUnitInterval) I) (i : I) :
    openOneCubeConfigHomeomorph I p i = p i 0 := by rfl

/-- Pointwise evaluation of `(openOneCubeConfigHomeomorph I).symm`. -/
@[simp, grind =] lemma openOneCubeConfigHomeomorph_symm_apply {I : Type v}
    (p : OrderedConfigurationSpace OpenUnitInterval I) (i : I) (k : Fin 1) :
    (openOneCubeConfigHomeomorph I).symm p i k = p i := by fin_cases k; rfl

/-- `openOneCubeConfigHomeomorph` commutes with contravariant index bijections. -/
theorem openOneCubeConfigHomeomorph_reindex {I : Type v} {I' : Type w}
    (e : I' ≃ I) (p : OrderedConfigurationSpace (Fin 1 → OpenUnitInterval) I) :
    openOneCubeConfigHomeomorph I' (OrderedConfigurationSpace.reindexHomeomorph e p) =
      OrderedConfigurationSpace.reindexHomeomorph e (openOneCubeConfigHomeomorph I p) :=
  OrderedConfigurationSpace.congrHomeomorph_reindex
    (Homeomorph.funUnique (Fin 1) OpenUnitInterval) e p

end OpenCubeModels

namespace OrderedConfigurationSpace
section OneDimensionalChambers

private lemma convex_line_mem_Ioo {a b t : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ unitInterval) :
    (1 - t) * a + t * b ∈ Set.Ioo (0 : ℝ) 1 := by
  simpa only [smul_eq_mul] using
    convex_Ioo (0 : ℝ) 1 ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma convex_line_strict_lt {a₁ a₂ b₁ b₂ t : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (ht : t ∈ unitInterval) :
    (1 - t) * a₁ + t * b₁ < (1 - t) * a₂ + t * b₂ := by
  by_cases h0 : t = 0
  · subst h0; linarith
  · linarith [mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr ht.2),
      mul_lt_mul_of_pos_left hb (lt_of_le_of_ne ht.1 (Ne.symm h0))]

/-- Linear order on `I` induced by pulling back the order on `(0, 1)` along `p`. -/
@[instance_reducible]
noncomputable def configLinearOrder {I : Type} (p : OrderedConfigurationSpace OpenUnitInterval I) :
    LinearOrder I := LinearOrder.lift' p p.injective

/-- Non-strict comparison in `configLinearOrder p` agrees with comparison in `(0, 1)`. -/
@[simp] theorem configLinearOrder_le_iff {I : Type}
    (p : OrderedConfigurationSpace OpenUnitInterval I) (i j : I) :
    (configLinearOrder p).le i j ↔ p i ≤ p j := by rfl

/-- Strict comparison in `configLinearOrder p` agrees with strict comparison in `(0, 1)`. -/
@[simp] theorem configLinearOrder_lt_iff {I : Type}
    (p : OrderedConfigurationSpace OpenUnitInterval I) (i j : I) :
    (configLinearOrder p).lt i j ↔ p i < p j := by rfl

/-- Reindexing `p` along `e : I' ≃ I` pulls back `configLinearOrder p` via `pullbackLinearOrder`. -/
theorem configLinearOrder_reindex {I I' : Type} (e : I' ≃ I)
    (p : OrderedConfigurationSpace OpenUnitInterval I) :
    configLinearOrder (p.reindex e) =
      CategoryTheory.Operad.pullbackLinearOrder e (configLinearOrder p) :=
  LinearOrder.ext fun _ _ ↦ by rfl

/-- The open chamber of configurations in `(0, 1)` whose induced linear order equals `L`. -/
def orderChamber {I : Type} (L : LinearOrder I) :
    Set (OrderedConfigurationSpace OpenUnitInterval I) := {p | configLinearOrder p = L}

/-- Definitional unfolding of `OrderedConfigurationSpace.orderChamber`. -/
lemma orderChamber_def {I : Type} (L : LinearOrder I) :
    orderChamber L = {p | configLinearOrder p = L} := by rfl

/-- Membership in `orderChamber L` means the induced linear order equals `L`. -/
@[simp, grind =] lemma mem_orderChamber_iff {I : Type} (L : LinearOrder I)
    (p : OrderedConfigurationSpace OpenUnitInterval I) :
    p ∈ orderChamber L ↔ configLinearOrder p = L := by rfl

/-- Membership in `orderChamber L` is equivalent to strictly preserving `L`-inequalities. -/
lemma mem_orderChamber_iff_forall_lt {I : Type} (L : LinearOrder I)
    (p : OrderedConfigurationSpace OpenUnitInterval I) :
    p ∈ orderChamber L ↔ ∀ i j, L.lt i j → p i < p j := by
  rw [mem_orderChamber_iff]
  refine ⟨fun h i j hij ↦ (configLinearOrder_lt_iff p i j).mp (h ▸ hij),
    fun h ↦ LinearOrder.ext fun i j ↦ ?_⟩
  let _ := L; rw [configLinearOrder_le_iff]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨fun _ ↦ hij.le, fun _ ↦ (h i j hij).le⟩
  · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · exact ⟨fun hp ↦ absurd (hp.trans_lt (h j i hji)) (lt_irrefl _),
      fun hij ↦ absurd (hij.trans_lt hji) (lt_irrefl _)⟩

/-- For finite `I`, each linear-order chamber `orderChamber L` is open. -/
theorem isOpen_orderChamber {I : Type} [Finite I] (L : LinearOrder I) :
    IsOpen (orderChamber L) := by
  rw [show orderChamber L = ⋂ (i : I) (j : I) (_ : L.lt i j), {p | p i < p j} by
    ext p; rw [mem_orderChamber_iff_forall_lt]; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_eval i) (continuous_eval j)

/-- On finite `I`, `configLinearOrder` is locally constant. -/
theorem isLocallyConstant_configLinearOrder {I : Type} [Finite I] :
    IsLocallyConstant (configLinearOrder (I := I)) :=
  IsLocallyConstant.iff_isOpen_fiber.mpr isOpen_orderChamber

/-- For finite `I`, each chamber `orderChamber L` is clopen. -/
theorem isClopen_orderChamber {I : Type} [Finite I] (L : LinearOrder I) :
    IsClopen (orderChamber L) := isLocallyConstant_configLinearOrder.isClopen_fiber L

private lemma evenSpace_mem_Ioo {n : ℕ} (k : Fin n) :
    ((k : ℝ) + 1) / ((n : ℝ) + 1) ∈ Set.Ioo (0 : ℝ) 1 :=
  have hden : 0 < (n : ℝ) + 1 := by positivity
  ⟨div_pos (by positivity) hden,
    (div_lt_one hden).mpr (by exact_mod_cast Nat.add_lt_add_right k.isLt 1)⟩

/-- Evenly spaced canonical configuration in `(0, 1)` realizing `L : LinearOrder I`, placing `i` at
`(((orderIsoFin L).symm i : ℝ) + 1) / (Nat.card I + 1)`. -/
noncomputable def stdOrderConfig {I : Type} [Finite I] (L : LinearOrder I) :
    OrderedConfigurationSpace OpenUnitInterval I where
  toFun i := ⟨((((CategoryTheory.Operad.orderIsoFin L).symm i : Fin (Nat.card I)) : ℝ) + 1) /
      ((Nat.card I : ℝ) + 1), evenSpace_mem_Ioo ((CategoryTheory.Operad.orderIsoFin L).symm i)⟩
  injective' _ _ hij := (CategoryTheory.Operad.orderIsoFin L).symm.injective <| Fin.ext <| by
    have hden : ((Nat.card I : ℝ) + 1) ≠ 0 := by positivity
    exact_mod_cast add_right_cancel ((div_left_inj₀ hden).mp (congrArg Subtype.val hij))

/-- Real-valued coordinate formula for `stdOrderConfig L` at an index `i : I`. -/
@[simp, grind =] lemma stdOrderConfig_coe_apply {I : Type} [Finite I] (L : LinearOrder I) (i : I) :
    (stdOrderConfig L i : ℝ) =
      ((((CategoryTheory.Operad.orderIsoFin L).symm i : Fin (Nat.card I)) : ℝ) + 1) /
        ((Nat.card I : ℝ) + 1) := by rfl

/-- The induced linear order of `stdOrderConfig L` is `L`. -/
@[simp, grind =]
theorem configLinearOrder_stdOrderConfig {I : Type} [Finite I] (L : LinearOrder I) :
    configLinearOrder (stdOrderConfig L) = L := by
  refine LinearOrder.ext fun i j ↦ ?_
  rw [configLinearOrder_le_iff, ← Subtype.coe_le_coe, stdOrderConfig_coe_apply,
    stdOrderConfig_coe_apply, div_le_div_iff_of_pos_right (by positivity),
    add_le_add_iff_right, Nat.cast_le, ← Fin.le_def]
  simpa only [Equiv.apply_symm_apply] using
    (CategoryTheory.Operad.orderIsoFin_le_iff L ((CategoryTheory.Operad.orderIsoFin L).symm i)
      ((CategoryTheory.Operad.orderIsoFin L).symm j)).symm

/-- `stdOrderConfig L` belongs to `orderChamber L`. -/
theorem stdOrderConfig_mem_orderChamber {I : Type} [Finite I] (L : LinearOrder I) :
    stdOrderConfig L ∈ orderChamber L := configLinearOrder_stdOrderConfig L

/-- Equivariance of `stdOrderConfig` under contravariant index bijections. -/
theorem stdOrderConfig_reindex {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (L : LinearOrder I) :
    (stdOrderConfig L).reindex e =
      stdOrderConfig (CategoryTheory.Operad.pullbackLinearOrder e L) := by
  refine ext fun i' ↦ Subtype.ext ?_
  rw [reindex_apply, stdOrderConfig_coe_apply, stdOrderConfig_coe_apply]
  set k := (CategoryTheory.Operad.orderIsoFin
    (CategoryTheory.Operad.pullbackLinearOrder e L)).symm i'
  have hk := Equiv.congr_fun (CategoryTheory.Operad.orderIsoFin_pullback e L)
    (finCongr (Nat.card_congr e) k)
  dsimp only [Equiv.trans_apply] at hk
  rw [show finCongr (Nat.card_congr e).symm (finCongr (Nat.card_congr e) k) = k by simp,
    Equiv.apply_symm_apply] at hk
  have hsymm : (CategoryTheory.Operad.orderIsoFin L).symm (e i') = finCongr (Nat.card_congr e) k :=
    (CategoryTheory.Operad.orderIsoFin L).injective (by rw [Equiv.apply_symm_apply, hk])
  rw [show (((CategoryTheory.Operad.orderIsoFin L).symm (e i') : Fin (Nat.card I)) : ℕ) = (k : ℕ)
    by rw [hsymm]; rfl, show (Nat.card I : ℝ) = (Nat.card I' : ℝ) by rw [Nat.card_congr e]]

/-- Constant retraction of `orderChamber L` onto `stdOrderConfig L`. -/
noncomputable def retractToStdOrderConfig {I : Type} [Finite I] (L : LinearOrder I) :
    C(orderChamber L, orderChamber L) :=
  ContinuousMap.const (orderChamber L) ⟨stdOrderConfig L, stdOrderConfig_mem_orderChamber L⟩

/-- Evaluating `retractToStdOrderConfig L` returns the constant point `stdOrderConfig L`. -/
@[simp, grind =] lemma retractToStdOrderConfig_apply {I : Type} [Finite I] (L : LinearOrder I)
    (p : orderChamber L) :
    retractToStdOrderConfig L p = ⟨stdOrderConfig L, stdOrderConfig_mem_orderChamber L⟩ := by rfl

private lemma chamber_line_lt {I : Type} [Finite I] (L : LinearOrder I)
    (tp : unitInterval × orderChamber L) {i j : I} (hij : L.lt i j) :
    (1 - (tp.1 : ℝ)) * (tp.2.val i : ℝ) + (tp.1 : ℝ) * (stdOrderConfig L i : ℝ) <
      (1 - (tp.1 : ℝ)) * (tp.2.val j : ℝ) + (tp.1 : ℝ) * (stdOrderConfig L j : ℝ) :=
  convex_line_strict_lt ((mem_orderChamber_iff_forall_lt L tp.2.val).mp tp.2.property i j hij)
    ((mem_orderChamber_iff_forall_lt L _).mp
      (stdOrderConfig_mem_orderChamber L) i j hij) tp.1.property

/-- Straight-line convex homotopy in `orderChamber L` from `id` to `retractToStdOrderConfig L`. -/
noncomputable def retractToStdOrderConfigHomotopy {I : Type} [Finite I] (L : LinearOrder I) :
    Homotopy (ContinuousMap.id (orderChamber L)) (retractToStdOrderConfig L) where
  toFun tp := ⟨⟨fun i ↦ ⟨(1 - (tp.1 : ℝ)) * (tp.2.val i : ℝ) +
    (tp.1 : ℝ) * (stdOrderConfig L i : ℝ),
      convex_line_mem_Ioo (tp.2.val i).property (stdOrderConfig L i).property tp.1.property⟩,
        fun i j hij ↦ by
    let _ := L
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (congrArg Subtype.val hij) (chamber_line_lt L tp hlt).ne
    · rfl
    · exact absurd (congrArg Subtype.val hij).symm (chamber_line_lt L tp hgt).ne⟩,
    (mem_orderChamber_iff_forall_lt L _).mpr fun _ _ hij ↦ chamber_line_lt L tp hij⟩
  continuous_toFun := Continuous.subtype_mk (continuous_iff.mpr fun i ↦ Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (continuous_subtypeVal.comp ((continuous_eval i).comp
        (continuous_subtypeVal.comp continuous_snd)))).add
      ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)) _) _
  map_zero_left p := Subtype.ext <| ext fun i ↦ Subtype.ext (by dsimp only; simp)
  map_one_left p := Subtype.ext <| ext fun i ↦ Subtype.ext (by dsimp only; simp)

/-- Every one-dimensional linear-order chamber `orderChamber L` is contractible. -/
instance instContractibleSpaceOrderChamber {I : Type} [Finite I] (L : LinearOrder I) :
    ContractibleSpace (orderChamber L) :=
  (contractible_iff_id_nullhomotopic (orderChamber L)).mpr
    ⟨⟨stdOrderConfig L, stdOrderConfig_mem_orderChamber L⟩, ⟨retractToStdOrderConfigHomotopy L⟩⟩

/-- Canonical bijection `π₀(Conf_I((0, 1))) ≃ LinearOrder I` classifying path components. -/
noncomputable def configOpenUnitIntervalZerothHomotopyEquiv {I : Type} [Finite I] :
    ZerothHomotopy (OrderedConfigurationSpace OpenUnitInterval I) ≃ LinearOrder I where
  toFun := ZerothHomotopy.lift configLinearOrder fun _ _ γ ↦ by
    have hlc := isLocallyConstant_configLinearOrder.comp_continuous γ.continuous
    simpa only [Function.comp_apply, γ.source, γ.target] using
      hlc.apply_eq_of_preconnectedSpace (0 : unitInterval) (1 : unitInterval)
  invFun L := ZerothHomotopy.mk (stdOrderConfig L)
  left_inv x := by
    induction x with | mk p =>
    obtain ⟨γ⟩ := PathConnectedSpace.joined
      (⟨stdOrderConfig (configLinearOrder p), stdOrderConfig_mem_orderChamber _⟩ :
        orderChamber (configLinearOrder p)) ⟨p, rfl⟩
    exact ZerothHomotopy.sound (γ.map continuous_subtypeVal)
  right_inv := configLinearOrder_stdOrderConfig

/-- Forward evaluation of `configOpenUnitIntervalZerothHomotopyEquiv` on a component class. -/
@[simp, grind =] lemma configOpenUnitIntervalZerothHomotopyEquiv_mk {I : Type} [Finite I]
    (p : OrderedConfigurationSpace OpenUnitInterval I) :
    configOpenUnitIntervalZerothHomotopyEquiv (ZerothHomotopy.mk p) = configLinearOrder p := by rfl

/-- Inverse evaluation of `configOpenUnitIntervalZerothHomotopyEquiv` on a linear order `L`. -/
@[simp, grind =] lemma configOpenUnitIntervalZerothHomotopyEquiv_symm_apply {I : Type} [Finite I]
    (L : LinearOrder I) :
    configOpenUnitIntervalZerothHomotopyEquiv.symm L = ZerothHomotopy.mk (stdOrderConfig L) := by
  rfl

/-- Equivariance of `configOpenUnitIntervalZerothHomotopyEquiv` under index bijections. -/
theorem configOpenUnitIntervalZerothHomotopyEquiv_reindex {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (p : OrderedConfigurationSpace OpenUnitInterval I) :
    configOpenUnitIntervalZerothHomotopyEquiv (ZerothHomotopy.mk (p.reindex e)) =
      CategoryTheory.Operad.pullbackLinearOrder e
        (configOpenUnitIntervalZerothHomotopyEquiv (ZerothHomotopy.mk p)) := by
  simp only [configOpenUnitIntervalZerothHomotopyEquiv_mk, configLinearOrder_reindex]

end OneDimensionalChambers
section HigherAndInfinite
section BinaryGauss
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Binary Gauss direction map `Conf_2(E) → S(E)` sending `(x₀, x₁)` to `normalize (x₁ - x₀)`. -/
noncomputable def binaryGaussMap :
    C(OrderedConfigurationSpace E (Fin 2), Metric.sphere (0 : E) 1) where
  toFun p := ⟨NormedSpace.normalize (p 1 - p 0), by
    rw [mem_sphere_zero_iff_norm]
    exact NormedSpace.norm_normalize (sub_ne_zero.mpr (p.apply_ne (by decide)))⟩
  continuous_toFun := by
    have hd : Continuous (fun p : OrderedConfigurationSpace E (Fin 2) ↦ p 1 - p 0) :=
      (continuous_eval 1).sub (continuous_eval 0)
    exact Continuous.subtype_mk ((Continuous.inv₀ hd.norm fun p ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (p.apply_ne (by decide)))).smul hd) _

/-- Underlying vector value of `binaryGaussMap` in `E`. -/
@[simp, grind =] lemma binaryGaussMap_coe (p : OrderedConfigurationSpace E (Fin 2)) :
    (binaryGaussMap p : E) = NormedSpace.normalize (p 1 - p 0) := by rfl

private lemma antipodal_ne {u : E} (hu : u ≠ 0) : -((2 : ℝ)⁻¹ • u) ≠ (2 : ℝ)⁻¹ • u := fun h ↦
  hu <| by
    have hs : ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹) • u = 0 := by
      rw [add_smul, ← eq_neg_iff_add_eq_zero]; exact h.symm
    norm_num at hs; exact hs

/-- Antipodal section `S(E) → Conf_2(E)` sending `u` to `(-u / 2, u / 2)`. -/
noncomputable def binaryGaussSection :
    C(Metric.sphere (0 : E) 1, OrderedConfigurationSpace E (Fin 2)) where
  toFun u := ⟨fun i ↦ if i = 0 then -((2 : ℝ)⁻¹ • (u : E)) else (2 : ℝ)⁻¹ • (u : E), by
    intro i j hij
    have hne := antipodal_ne (u := (u : E))
      (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.property]; norm_num))
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hne (by simpa using hij))
    · exact False.elim (hne (by simpa using hij.symm))
    · rfl⟩
  continuous_toFun := continuous_iff.mpr fun i ↦ by
    fin_cases i
    · exact (continuous_const.smul continuous_subtypeVal).neg
    · exact continuous_const.smul continuous_subtypeVal

/-- First coordinate of the antipodal section `binaryGaussSection u`. -/
@[simp, grind =] lemma binaryGaussSection_apply_zero (u : Metric.sphere (0 : E) 1) :
    binaryGaussSection u 0 = -((2 : ℝ)⁻¹ • (u : E)) := by rfl

/-- Second coordinate of the antipodal section `binaryGaussSection u`. -/
@[simp, grind =] lemma binaryGaussSection_apply_one (u : Metric.sphere (0 : E) 1) :
    binaryGaussSection u 1 = (2 : ℝ)⁻¹ • (u : E) := by rfl

/-- `binaryGaussSection` is a strict right inverse to `binaryGaussMap`. -/
@[simp, grind =] theorem binaryGaussMap_comp_binaryGaussSection :
    (binaryGaussMap (E := E)).comp binaryGaussSection = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun u ↦ Subtype.ext ?_
  change NormedSpace.normalize ((2 : ℝ)⁻¹ • (u : E) - -((2 : ℝ)⁻¹ • (u : E))) = (u : E)
  rw [show (2 : ℝ)⁻¹ • (u : E) - -((2 : ℝ)⁻¹ • (u : E)) = (u : E) by
    rw [sub_neg_eq_add, ← add_smul]; norm_num]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)

/-- Swapping the two points of a binary configuration negates its Gauss direction on `S(E)`. -/
theorem binaryGaussMap_swap (p : OrderedConfigurationSpace E (Fin 2)) :
    (binaryGaussMap (p.reindex (Equiv.swap (0 : Fin 2) 1)) : E) = -(binaryGaussMap p : E) := by
  simp only [binaryGaussMap_coe, reindex_apply]
  rw [show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide, show Equiv.swap (0 : Fin 2) 1 0 = 1 by decide,
    ← neg_sub, NormedSpace.normalize_neg]

private lemma binaryRetractDiff_eq (t : ℝ) (p : OrderedConfigurationSpace E (Fin 2)) :
    ((1 - t) • p 1 + t • ((2 : ℝ)⁻¹ • NormedSpace.normalize (p 1 - p 0))) -
      ((1 - t) • p 0 + t • -((2 : ℝ)⁻¹ • NormedSpace.normalize (p 1 - p 0))) =
      ((1 - t) * ‖p 1 - p 0‖ + t) • NormedSpace.normalize (p 1 - p 0) := by
  set u := NormedSpace.normalize (p 1 - p 0)
  have h1 : (1 - t) • (p 1 - p 0) = ((1 - t) * ‖p 1 - p 0‖) • u := by
    nth_rw 1 [(NormedSpace.norm_smul_normalize (p 1 - p 0)).symm]
    exact (mul_smul (1 - t) ‖p 1 - p 0‖ u).symm
  have h2 : t • ((2 : ℝ)⁻¹ • u) - t • -((2 : ℝ)⁻¹ • u) = t • u := by
    rw [smul_neg, sub_neg_eq_add, ← smul_add, ← add_smul]; norm_num
  rw [add_sub_add_comm, ← smul_sub, h1, h2, ← add_smul]

/-- Explicit deformation retraction homotopy equivalence `Conf_2(E) ≃ₕ S(E)`. -/
noncomputable def binaryConfigHomotopyEquivSphere :
    OrderedConfigurationSpace E (Fin 2) ≃ₕ Metric.sphere (0 : E) 1 where
  toFun := binaryGaussMap
  invFun := binaryGaussSection
  left_inv := ⟨{
    toFun := fun tp ↦ ⟨fun i ↦
      (1 - (tp.1 : ℝ)) • binaryGaussSection (binaryGaussMap tp.2) i + (tp.1 : ℝ) • tp.2 i, by
      intro i j hij
      set s : ℝ := 1 - (tp.1 : ℝ)
      have hn : 0 < ‖tp.2 1 - tp.2 0‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (tp.2.apply_ne (by decide)))
      have hpos : 0 < (1 - s) * ‖tp.2 1 - tp.2 0‖ + s := by
        by_cases h0 : s = 0
        · rw [h0]; simpa using hn
        · linarith [mul_nonneg (show 0 ≤ 1 - s by dsimp [s]; linarith [tp.1.property.1]) hn.le,
            lt_of_le_of_ne (sub_nonneg.mpr tp.1.property.2) (Ne.symm h0)]
      have hne01 : (s • binaryGaussSection (binaryGaussMap tp.2) 1 + (tp.1 : ℝ) • tp.2 1) -
          (s • binaryGaussSection (binaryGaussMap tp.2) 0 + (tp.1 : ℝ) • tp.2 0) ≠ 0 := by
        rw [show (tp.1 : ℝ) = 1 - s by dsimp [s]; ring, add_comm (s • _), add_comm (s • _),
          binaryGaussSection_apply_one, binaryGaussSection_apply_zero, binaryGaussMap_coe,
          binaryRetractDiff_eq]
        exact smul_ne_zero hpos.ne' ((NormedSpace.normalize_eq_zero_iff _).not.mpr
          (sub_ne_zero.mpr (tp.2.apply_ne (by decide))))
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hne01 (sub_eq_zero.mpr hij.symm))
      · exact False.elim (hne01 (sub_eq_zero.mpr hij))
      · rfl⟩
    continuous_toFun := continuous_iff.mpr fun i ↦ by
      have hc_t : Continuous (fun tp : unitInterval × OrderedConfigurationSpace E (Fin 2) ↦
          (tp.1 : ℝ)) := continuous_subtypeVal.comp continuous_fst
      exact ((continuous_const.sub hc_t).smul
        ((continuous_eval i).comp (binaryGaussSection.continuous.comp
          (binaryGaussMap.continuous.comp continuous_snd)))).add
        (hc_t.smul ((continuous_eval i).comp continuous_snd))
    map_zero_left := fun p ↦ ext fun i ↦ by dsimp only; simp
    map_one_left := fun p ↦ ext fun i ↦ by dsimp only; simp }⟩
  right_inv := by rw [binaryGaussMap_comp_binaryGaussSection]

/-- In any finite-dimensional real normed space `E`, `Conf_2(E)` is not contractible. -/
theorem not_contractibleSpace_binaryConfig [FiniteDimensional ℝ E] :
    ¬ ContractibleSpace (OrderedConfigurationSpace E (Fin 2)) := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · intro hcontr; let _ := hcontr
    obtain ⟨p⟩ := (inferInstance : Nonempty (OrderedConfigurationSpace E (Fin 2)))
    exact IsEmpty.false p
  · exact fun hcontr ↦ TauCeti.not_contractibleSpace_sphere
      ((binaryConfigHomotopyEquivSphere (E := E)).contractibleSpace_iff.mp hcontr)

/-- For every `n : ℕ`, `Conf_2((0, 1)^n)` is not contractible. -/
theorem not_contractibleSpace_openCubeBinaryConfig (n : ℕ) :
    ¬ ContractibleSpace (OrderedConfigurationSpace (Fin n → OpenUnitInterval) (Fin 2)) := by
  rw [(openCubeConfigHomeomorphEuclidean n (Fin 2)).contractibleSpace_iff]
  exact not_contractibleSpace_binaryConfig

end BinaryGauss
section HigherPathConnected

private lemma snoc_injective_of_notMem_range {E : Type*} {n : ℕ}
    (p : OrderedConfigurationSpace E (Fin n)) {x : E} (hx : x ∉ Set.range p) :
    Function.Injective (Fin.snoc (⇑p) x) :=
  Fin.lastCases (Fin.lastCases (fun _ ↦ rfl) fun j' hij ↦ by
    rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact False.elim (hx ⟨j', hij.symm⟩)) fun i' ↦
    Fin.lastCases (fun hij ↦ by
      rw [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact False.elim (hx ⟨i', hij⟩)) fun j' hij ↦ by
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (p.injective hij)

private lemma exists_disjoint_fin_config {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (hE : 1 < Module.rank ℝ E) (S : Set E) (hS : S.Countable) :
    ∀ n : ℕ, ∃ r : OrderedConfigurationSpace E (Fin n), ∀ i, r i ∉ S
  | 0 => ⟨default, fun i ↦ Fin.elim0 i⟩
  | n + 1 => by
    obtain ⟨r, hr⟩ := exists_disjoint_fin_config hE S hS n
    obtain ⟨x, hx⟩ :=
      ((hS.union (Set.to_countable (Set.range r))).isPathConnected_compl_of_one_lt_rank hE).nonempty
    exact ⟨⟨Fin.snoc r x, snoc_injective_of_notMem_range r fun h ↦ hx (Or.inr h)⟩,
      Fin.lastCases (by rw [mk_apply, Fin.snoc_last]; exact fun h ↦ hx (Or.inl h)) fun i' ↦ by
        rw [mk_apply, Fin.snoc_castSucc]; exact hr i'⟩

private lemma update_injective_of_forall_ne {E : Type*} {n : ℕ}
    (p : OrderedConfigurationSpace E (Fin n)) (k : Fin n) {x : E} (hx : ∀ i ≠ k, p i ≠ x) :
    Function.Injective (Function.update (⇑p) k x) := fun i j hij ↦ by
  by_cases hik : i = k <;> by_cases hjk : j = k
  · rw [hik, hjk]
  · subst hik; rw [Function.update_self, Function.update_of_ne hjk] at hij
    exact False.elim (hx j hjk hij.symm)
  · subst hjk; rw [Function.update_self, Function.update_of_ne hik] at hij
    exact False.elim (hx i hik hij)
  · rw [Function.update_of_ne hik, Function.update_of_ne hjk] at hij; exact p.injective hij

private lemma joined_update_of_one_lt_rank {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (hE : 1 < Module.rank ℝ E) {n : ℕ}
    (p : OrderedConfigurationSpace E (Fin n)) (k : Fin n) {x : E} (hx : ∀ i ≠ k, p i ≠ x) :
    Joined p ⟨Function.update (⇑p) k x, update_injective_of_forall_ne p k hx⟩ := by
  classical
  have hS := Set.to_countable ((⇑p) '' {i : Fin n | i ≠ k})
  obtain ⟨γ, hγ⟩ := (hS.isPathConnected_compl_of_one_lt_rank hE).joinedIn
    (p k) (fun ⟨i, hi, hik⟩ ↦ hi (p.injective hik)) x (fun ⟨i, hi, hix⟩ ↦ hx i hi hix)
  exact ⟨⟨⟨fun t ↦ ⟨Function.update (⇑p) k (γ t),
      update_injective_of_forall_ne p k fun i hi hix ↦ hγ t ⟨i, hi, hix⟩⟩,
    continuous_iff.mpr fun i ↦ by
      by_cases hik : i = k
      · subst hik; simpa only [mk_apply, Function.update_self] using γ.continuous
      · simpa only [mk_apply, Function.update_of_ne hik] using continuous_const⟩,
    by ext i; simp, by ext i; simp⟩⟩

private lemma joined_of_disjoint_ranges {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (hE : 1 < Module.rank ℝ E) {n : ℕ} :
    ∀ (m : ℕ), m ≤ n → ∀ (p q : OrderedConfigurationSpace E (Fin n)),
      (∀ (i j : Fin n), (j : ℕ) < m → p i ≠ q j) →
      (∀ k : Fin n, m ≤ (k : ℕ) → p k = q k) → Joined p q
  | 0, _, p, q, _, heq => (ext fun k ↦ heq k (Nat.zero_le _)) ▸ Joined.refl p
  | m + 1, hm, p, q, hdisj, heq => by
    classical
    let km : Fin n := ⟨m, hm⟩
    refine (joined_update_of_one_lt_rank hE p km fun i _ ↦ hdisj i km (Nat.lt_succ_self m)).trans
      (joined_of_disjoint_ranges hE m (Nat.le_of_succ_le hm) _ q (fun i j hj ↦ ?_) fun k hk ↦ ?_)
    · by_cases hik : i = km
      · subst hik; rw [mk_apply, Function.update_self]; exact q.apply_ne (Fin.ne_of_gt hj)
      · rw [mk_apply, Function.update_of_ne hik]; exact hdisj i j (Nat.lt_succ_of_lt hj)
    · rcases eq_or_lt_of_le hk with hkm | hgt
      · have hk' : k = km := Fin.ext hkm.symm
        subst hk'; rw [mk_apply, Function.update_self]
      · rw [mk_apply, Function.update_of_ne (Fin.ne_of_gt hgt)]; exact heq k hgt

/-- In any real topological vector space `E` with `1 < Module.rank ℝ E`,
`OrderedConfigurationSpace E I` is nonempty and path-connected for every finite `I`. -/
theorem pathConnectedSpace_of_one_lt_rank {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (hE : 1 < Module.rank ℝ E) (I : Type*) [Finite I] :
    PathConnectedSpace (OrderedConfigurationSpace E I) := by
  suffices PathConnectedSpace (OrderedConfigurationSpace E (Fin (Nat.card I))) from
    (reindexHomeomorph (Finite.equivFin I)).pathConnectedSpace
  obtain ⟨p₀, _⟩ := exists_disjoint_fin_config hE ∅ Set.countable_empty (Nat.card I)
  refine ⟨⟨p₀⟩, fun p q ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_disjoint_fin_config hE (Set.range p ∪ Set.range q)
    ((Set.to_countable _).union (Set.to_countable _)) (Nat.card I)
  exact (joined_of_disjoint_ranges hE (Nat.card I) le_rfl p r
    (fun i j _ h ↦ hr j (Or.inl ⟨i, h⟩)) fun k hk ↦ absurd hk (not_le_of_gt k.isLt)).trans
    (joined_of_disjoint_ranges hE (Nat.card I) le_rfl q r
      (fun i j _ h ↦ hr j (Or.inr ⟨i, h⟩)) fun k hk ↦ absurd hk (not_le_of_gt k.isLt)).symm

/-- For `n ≥ 2` and finite `I`, `OrderedConfigurationSpace (Fin n → OpenUnitInterval) I` is
nonempty and path-connected. -/
theorem pathConnectedSpace_openCubeConfig {n : ℕ} (hn : 2 ≤ n) (I : Type*) [Finite I] :
    PathConnectedSpace (OrderedConfigurationSpace (Fin n → OpenUnitInterval) I) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)
  let _ := pathConnectedSpace_of_one_lt_rank hrank I
  exact (openCubeConfigHomeomorphEuclidean n I).symm.pathConnectedSpace

end HigherPathConnected
section InfiniteCubeContractible

private noncomputable def shiftRightConfigMap {I : Type*} :
    C(OrderedConfigurationSpace (ℕ → OpenUnitInterval) I,
      OrderedConfigurationSpace (ℕ → OpenUnitInterval) I) :=
  ⟨fun p ↦ ⟨fun i n ↦ match n with | 0 => default | m + 1 => p i m,
    fun _ _ hij ↦ p.injective (funext fun m ↦ congrFun hij (m + 1))⟩,
    continuous_iff.mpr fun i ↦ continuous_pi fun
      | 0 => continuous_const | m + 1 => (continuous_apply m).comp (continuous_eval i)⟩

private lemma shiftRightConfigMap_zero {I : Type*}
    (p : OrderedConfigurationSpace (ℕ → OpenUnitInterval) I) (i : I) :
    shiftRightConfigMap p i 0 = default := by rfl

private lemma shiftRightConfigMap_succ {I : Type*}
    (p : OrderedConfigurationSpace (ℕ → OpenUnitInterval) I) (i : I) (m : ℕ) :
    shiftRightConfigMap p i (m + 1) = p i m := by rfl

private noncomputable def shiftRightConfigHomotopy {I : Type*} :
    Homotopy (ContinuousMap.id (OrderedConfigurationSpace (ℕ → OpenUnitInterval) I))
      (shiftRightConfigMap (I := I)) where
  toFun tp := ⟨fun i n ↦ match n with
    | 0 => ⟨(1 - (tp.1 : ℝ)) * (tp.2 i 0 : ℝ) + (tp.1 : ℝ) * ((default : OpenUnitInterval) : ℝ),
        convex_line_mem_Ioo (tp.2 i 0).property (default : OpenUnitInterval).property tp.1.property⟩
    | m + 1 => ⟨(1 - (tp.1 : ℝ)) * (tp.2 i (m + 1) : ℝ) + (tp.1 : ℝ) * (tp.2 i m : ℝ),
        convex_line_mem_Ioo (tp.2 i (m +
          1)).property (tp.2 i m).property tp.1.property⟩, fun i j hij ↦ by
    by_cases ht1 : (tp.1 : ℝ) = 1
    · refine tp.2.injective (funext fun m ↦ Subtype.ext ?_)
      have hm := congrArg Subtype.val (congrFun hij (m + 1))
      dsimp only at hm; rw [ht1] at hm; linarith
    · have h1t : 1 - (tp.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      have heq : ∀ m : ℕ, (tp.2 i m : ℝ) = (tp.2 j m : ℝ) := fun m ↦ by
        induction m with
        | zero =>
          have h0 := congrArg Subtype.val (congrFun hij 0)
          dsimp only at h0; exact mul_left_cancel₀ h1t (by linarith)
        | succ m ih =>
          have hm := congrArg Subtype.val (congrFun hij (m + 1))
          dsimp only at hm; rw [ih] at hm; exact mul_left_cancel₀ h1t (by linarith)
      exact tp.2.injective (funext fun m ↦ Subtype.ext (heq m))⟩
  continuous_toFun := continuous_iff.mpr fun i ↦ continuous_pi fun (n : ℕ) ↦ by
    have hc_t : Continuous
        (fun tp : unitInterval × OrderedConfigurationSpace (ℕ → OpenUnitInterval) I ↦ (tp.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    have hc_c : ∀ k : ℕ, Continuous
        (fun tp : unitInterval × OrderedConfigurationSpace (ℕ → OpenUnitInterval) I ↦
          (tp.2 i k : ℝ)) := fun k ↦
      continuous_subtypeVal.comp
        ((continuous_apply k).comp ((continuous_eval i).comp continuous_snd))
    rcases n with _ | m
    · exact Continuous.subtype_mk
        (((continuous_const.sub hc_t).mul (hc_c 0)).add (hc_t.mul continuous_const)) _
    · exact Continuous.subtype_mk
        (((continuous_const.sub hc_t).mul (hc_c (m + 1))).add (hc_t.mul (hc_c m))) _
  map_zero_left p := ext fun i ↦ funext fun n ↦ by cases n <;> exact Subtype.ext (by dsimp; simp)
  map_one_left p := ext fun i ↦ funext fun
    | 0 => Subtype.ext (by rw [shiftRightConfigMap_zero]; dsimp; simp)
    | _ + 1 => Subtype.ext (by rw [shiftRightConfigMap_succ]; dsimp; simp)

private noncomputable def stdInfiniteCubeFinConfig (m : ℕ) :
    OrderedConfigurationSpace (ℕ → OpenUnitInterval) (Fin m) :=
  ⟨fun k ↦ fun | 0 => ⟨((k : ℝ) + 1) / ((m : ℝ) + 1), evenSpace_mem_Ioo k⟩ | _ + 1 => default,
    fun _ _ hij ↦ Fin.ext <| by
      have hden : ((m : ℝ) + 1) ≠ 0 := by positivity
      exact_mod_cast add_right_cancel
        ((div_left_inj₀ hden).mp (congrArg Subtype.val (congrFun hij 0)))⟩

private lemma stdInfiniteCubeFinConfig_zero (m : ℕ) (k : Fin m) :
    (stdInfiniteCubeFinConfig m k 0 : ℝ) = ((k : ℝ) + 1) / ((m : ℝ) + 1) := by rfl

private noncomputable def shiftRightToStdFinHomotopy (m : ℕ) :
    Homotopy (shiftRightConfigMap (I := Fin m))
      (ContinuousMap.const _ (stdInfiniteCubeFinConfig m)) where
  toFun tp := ⟨fun i n ↦ ⟨(1 - (tp.1 : ℝ)) * (shiftRightConfigMap tp.2 i n : ℝ) +
      (tp.1 : ℝ) * (stdInfiniteCubeFinConfig m i n : ℝ),
      convex_line_mem_Ioo (shiftRightConfigMap tp.2 i n).property
        (stdInfiniteCubeFinConfig m i n).property tp.1.property⟩, fun i j hij ↦ by
    by_cases ht0 : (tp.1 : ℝ) = 0
    · refine tp.2.injective (funext fun r ↦ Subtype.ext ?_)
      have hr := congrArg Subtype.val (congrFun hij (r + 1))
      dsimp only at hr; rw [ht0, shiftRightConfigMap_succ, shiftRightConfigMap_succ] at hr; linarith
    · have h0 := congrArg Subtype.val (congrFun hij 0); dsimp only at h0
      rw [shiftRightConfigMap_zero, shiftRightConfigMap_zero,
        stdInfiniteCubeFinConfig_zero, stdInfiniteCubeFinConfig_zero] at h0
      have hdiv := mul_left_cancel₀ ht0 (by linarith :
        (tp.1 : ℝ) * (((i : ℝ) + 1) / ((m : ℝ) + 1)) =
          (tp.1 : ℝ) * (((j : ℝ) + 1) / ((m : ℝ) + 1)))
      have hden : ((m : ℝ) + 1) ≠ 0 := by positivity
      exact Fin.ext (by exact_mod_cast add_right_cancel ((div_left_inj₀ hden).mp hdiv))⟩
  continuous_toFun := continuous_iff.mpr fun i ↦ continuous_pi fun n ↦ Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (continuous_subtypeVal.comp ((continuous_apply n).comp ((continuous_eval i).comp
        (shiftRightConfigMap.continuous.comp continuous_snd))))).add
      ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)) _
  map_zero_left p := ext fun i ↦ funext fun n ↦ Subtype.ext (by dsimp only; simp)
  map_one_left p := ext fun i ↦ funext fun n ↦ Subtype.ext (by dsimp only; simp)

private theorem contractibleSpace_natOpenUnitInterval_fin (m : ℕ) :
    ContractibleSpace (OrderedConfigurationSpace (ℕ → OpenUnitInterval) (Fin m)) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨stdInfiniteCubeFinConfig m, ⟨shiftRightConfigHomotopy.trans (shiftRightToStdFinHomotopy m)⟩⟩

/-- For every finite index set `I`, `OrderedConfigurationSpace (ℕ → OpenUnitInterval) I` is
contractible. -/
instance instContractibleSpaceNatOpenUnitInterval {I : Type*} [Finite I] :
    ContractibleSpace (OrderedConfigurationSpace (ℕ → OpenUnitInterval) I) :=
  ((reindexHomeomorph (X := ℕ → OpenUnitInterval)
      (Finite.equivFin I)).contractibleSpace_iff).mp
    (contractibleSpace_natOpenUnitInterval_fin (Nat.card I))

end InfiniteCubeContractible
end HigherAndInfinite
end OrderedConfigurationSpace
end PaperLib.Topology
