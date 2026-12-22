module

public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Topology.Covering.AddCircle

/-!
# Orbit Configuration Spaces, Wreath-Product Coverings, and Equivariant Deck Lifts

Given a map `p : E → X` and an index type `I`, the *covering orbit configuration space*
`PaperLib.Topology.CoveringOrbitConfigurationSpace p I` consists of tuples `q : I → E` whose
`p`-projections `p ∘ q : I → X` are pairwise distinct (equivalently, injective tuples lying in
pairwise distinct `p`-fibers). When a group `π` acts on `E` preserving `p`-fibers, the full
permutation wreath product `TauCeti.WreathProduct π I` (`(I → π) ⋊ Equiv.Perm I`) acts on the
left by `(w • q) i = w.left i • q (w.right⁻¹ i)`, preserving the projected unordered configuration
`q.proj : UnorderedConfigurationSpace X I`.

This module develops four interconnected pillars:

1. **Covering orbit configuration spaces (`PaperLib.Topology.CoveringOrbitConfigurationSpace`)**:
   point-set API, embeddings into `OrderedConfigurationSpace E I` and `I → E`, base projections
   `toBaseOrderedConfigurationSpace` and `proj`, subspace topology, openness over Hausdorff spaces
   with finite index set `I`, and open quotient descent along open quotient maps `p`.
2. **Wreath-product action and Xicoténcatl's covering theorem**:
   continuous free left action `wreathMulAction` of `TauCeti.WreathProduct π I`, regular
   quotient covering structure `isQuotientCoveringMap_proj` and `isCoveringMap_proj` whenever
   `hp : IsQuotientCoveringMap p π`, `T2Space X`, and `Finite I`, plus fiber torsor cardinality.
3. **Map/homotopy lifting, deck-lifting homomorphisms, and lift-factor equivalence**:
   homotopy lifting (`liftHomotopy`, `liftHomotopy_of_homotopy`), unique lifting from simply
   connected locally path-connected total spaces (`exists_lift_of_continuousMap`), the unique
   deck-lifting homomorphism `liftDeckHom hp F hF : π →* TauCeti.WreathProduct π I` for a
   preconnected nonempty `E` (together with its homotopy invariance `liftDeckHom_eq_of_homotopy`),
   its induced permutation homomorphism `liftPermHom`, finite-index `σ`-stabilizers
   `liftPermStabilizer` with orbit-stabilizer index formula `index_liftPermStabilizer`, restricted
   factor homomorphisms `liftFactorHom`, and the algebraic/dynamical lift-factor equivalence
   relations (`liftFactorSetoid`, `liftFactorActionRel`) together with the canonical `σ`-orbit
   decomposition `liftFactorQuotientEquiv` and `ENat.card` summation over finite transversals.
4. **Domain-authentic lifts on the universal cover `ℝ → AddCircle (1 : ℝ)`**:
   both an untwisted 2-point lift (`σ = 1`, two `σ`-orbits, infinite `liftFactorSetoid` quotient)
   and the antipodal 2-braid twist lift `x ↦ ![x / 2, (x + 1) / 2]` (`σ = swap 0 1`, single
   `σ`-orbit, index-`2` stabilizer, nontrivial `liftFactorHom` sending `2 ↦ 1`, and singleton
   `liftFactorSetoid` quotient).

## Main declarations

- `PaperLib.Topology.CoveringOrbitConfigurationSpace`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.proj`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.isOpenEmbedding_coe`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.isOpenQuotientMap_proj_of_isOpenQuotientMap`
- `PaperLib.Topology.CoveringOrbitConfigurationSpace.wreathMulAction`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.proj_wreathSMul`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.isQuotientCoveringMap_proj`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.isCoveringMap_proj`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.isCancelSMul_wreathMulAction`
- `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftHomotopy`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftHomotopy_of_homotopy`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.exists_lift_of_continuousMap`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftDeckHom`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftDeckHom_eq_of_homotopy`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftPermHom`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftPermStabilizer`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.index_liftPermStabilizer`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftFactorHom`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftFactorSetoid`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftFactorActionRel`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftFactorQuotientEquiv`
- `PaperLib.Topology.CoveringOrbitConfigurationSpace.enatCard_liftFactorQuotient_eq_sum_transversal`
- `PaperLib.Topology.CoveringOrbitConfigurationSpace.enatCard_liftFactorQuotient_eq_finsum`
- `PaperLib.Topology.CoveringOrbitConfigurationSpace.isQuotientCoveringMap_addCircle_coe`,
  `PaperLib.Topology.CoveringOrbitConfigurationSpace.exists_addCircle_fin2_orbitCovering_lifts`

## References

* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Topology

open _root_.Topology
open ContinuousMap

universe u v w

/-- Covering orbit configuration space of `I`-indexed tuples in `E` whose `p`-projections in `X`
are pairwise distinct (so their points occupy pairwise distinct `p`-fibers). -/
structure CoveringOrbitConfigurationSpace {E : Type u} {X : Type v} (p : E → X)
    (I : Type w) : Type (max u w) where
  /-- The underlying `I`-indexed tuple of points in `E`. -/
  toFun : I → E
  /-- Pairwise distinctness of the `p`-projected coordinates in `X`. -/
  injective_comp' : Function.Injective (p ∘ toFun)

namespace CoveringOrbitConfigurationSpace

/-! ### Set-theoretic API and base projections -/

section SetTheoretic

variable {E : Type u} {X : Type v} {p : E → X} {I : Type w}

/-- Function-like coercion evaluating a covering orbit configuration at an index `i : I`. -/
instance instFunLike : FunLike (CoveringOrbitConfigurationSpace p I) I E where
  coe q := q.toFun
  coe_injective q₁ q₂ h := by cases q₁; cases q₂; congr

/-- Extensionality for `CoveringOrbitConfigurationSpace p I`. -/
@[ext]
theorem ext {q₁ q₂ : CoveringOrbitConfigurationSpace p I} (h : ∀ i, q₁ i = q₂ i) : q₁ = q₂ :=
  DFunLike.ext q₁ q₂ h

/-- Evaluating a constructed covering orbit configuration recovers its underlying map. -/
@[simp, grind =]
lemma mk_apply (f : I → E) (hf : Function.Injective (p ∘ f)) (i : I) :
    (⟨f, hf⟩ : CoveringOrbitConfigurationSpace p I) i = f i :=
  rfl

/-- Coercion of a constructed covering orbit configuration to `I → E`. -/
@[simp, grind =]
lemma coe_mk (f : I → E) (hf : Function.Injective (p ∘ f)) :
    ((⟨f, hf⟩ : CoveringOrbitConfigurationSpace p I) : I → E) = f :=
  rfl

/-- The `p`-projection of a covering orbit configuration is injective. -/
theorem injective_comp (q : CoveringOrbitConfigurationSpace p I) : Function.Injective (p ∘ q) :=
  q.injective_comp'

/-- Every covering orbit configuration is itself an injective tuple `I → E`. -/
theorem injective (q : CoveringOrbitConfigurationSpace p I) : Function.Injective q :=
  fun _ _ h ↦ q.injective_comp (congrArg p h)

/-- Two evaluations of a covering orbit configuration coincide iff their indices coincide. -/
@[simp, grind =]
theorem apply_eq_iff (q : CoveringOrbitConfigurationSpace p I) {i j : I} :
    q i = q j ↔ i = j :=
  q.injective.eq_iff

/-- Two projected evaluations of a covering orbit configuration coincide iff their indices
coincide. -/
theorem comp_apply_eq_iff (q : CoveringOrbitConfigurationSpace p I) {i j : I} :
    p (q i) = p (q j) ↔ i = j :=
  q.injective_comp.eq_iff

/-- Distinct indices yield distinct points in `E`. -/
theorem apply_ne (q : CoveringOrbitConfigurationSpace p I) {i j : I} (h : i ≠ j) :
    q i ≠ q j :=
  q.injective.ne h

/-- Distinct indices yield distinct `p`-projected points in `X`. -/
theorem comp_apply_ne (q : CoveringOrbitConfigurationSpace p I) {i j : I} (h : i ≠ j) :
    p (q i) ≠ p (q j) :=
  q.injective_comp.ne h

/-- Canonical inclusion into `OrderedConfigurationSpace E I`. -/
@[expose] def toOrderedConfigurationSpace (q : CoveringOrbitConfigurationSpace p I) :
    OrderedConfigurationSpace E I :=
  ⟨⇑q, q.injective⟩

/-- Definitional unfolding of `CoveringOrbitConfigurationSpace.toOrderedConfigurationSpace`. -/
lemma toOrderedConfigurationSpace_def (q : CoveringOrbitConfigurationSpace p I) :
    q.toOrderedConfigurationSpace = ⟨⇑q, q.injective⟩ :=
  rfl

/-- Evaluation of `toOrderedConfigurationSpace` at an index `i : I`. -/
@[simp, grind =]
lemma toOrderedConfigurationSpace_apply (q : CoveringOrbitConfigurationSpace p I) (i : I) :
    q.toOrderedConfigurationSpace i = q i :=
  rfl

/-- `toOrderedConfigurationSpace` is injective. -/
theorem toOrderedConfigurationSpace_injective :
    Function.Injective (toOrderedConfigurationSpace (p := p) (I := I)) :=
  fun _ _ h ↦ ext fun i ↦ DFunLike.congr_fun h i

/-- Projection of a covering orbit configuration to `OrderedConfigurationSpace X I`. -/
@[expose] def toBaseOrderedConfigurationSpace (q : CoveringOrbitConfigurationSpace p I) :
    OrderedConfigurationSpace X I :=
  ⟨p ∘ q, q.injective_comp⟩

/-- Definitional unfolding of `toBaseOrderedConfigurationSpace`. -/
lemma toBaseOrderedConfigurationSpace_def (q : CoveringOrbitConfigurationSpace p I) :
    q.toBaseOrderedConfigurationSpace = ⟨p ∘ q, q.injective_comp⟩ :=
  rfl

/-- Evaluation of `toBaseOrderedConfigurationSpace` at an index `i : I`. -/
@[simp, grind =]
lemma toBaseOrderedConfigurationSpace_apply (q : CoveringOrbitConfigurationSpace p I) (i : I) :
    q.toBaseOrderedConfigurationSpace i = p (q i) :=
  rfl

/-- Projection `CoveringOrbitConfigurationSpace p I → UnorderedConfigurationSpace X I` sending `q`
to the unordered `p`-projected configuration `UnorderedConfigurationSpace.mk (p ∘ q)`. -/
@[expose] def proj (q : CoveringOrbitConfigurationSpace p I) : UnorderedConfigurationSpace X I :=
  UnorderedConfigurationSpace.mk q.toBaseOrderedConfigurationSpace

/-- Definitional unfolding of `CoveringOrbitConfigurationSpace.proj`. -/
lemma proj_def (q : CoveringOrbitConfigurationSpace p I) :
    q.proj = UnorderedConfigurationSpace.mk q.toBaseOrderedConfigurationSpace :=
  rfl

/-- Support of `q.proj` in `X` equals `Set.range (p ∘ q)`. -/
@[simp, grind =]
theorem support_proj (q : CoveringOrbitConfigurationSpace p I) :
    q.proj.support = Set.range (p ∘ q) := by
  rw [proj_def, UnorderedConfigurationSpace.support_mk]
  ext x
  simp

/-- Surjectivity of `toBaseOrderedConfigurationSpace` whenever `p : E → X` is surjective (even for
empty or subsingleton `I`). -/
theorem surjective_toBaseOrderedConfigurationSpace (hp : Function.Surjective p) :
    Function.Surjective (toBaseOrderedConfigurationSpace (p := p) (I := I)) := by
  intro r
  choose g hg using fun i ↦ hp (r i)
  refine ⟨⟨g, fun i j hij ↦ r.injective ?_⟩, OrderedConfigurationSpace.ext hg⟩
  simpa only [Function.comp_apply, hg] using hij

/-- Surjectivity of `CoveringOrbitConfigurationSpace.proj` whenever `p : E → X` is surjective
(even for empty or subsingleton `I`). -/
theorem surjective_proj (hp : Function.Surjective p) :
    Function.Surjective (proj (p := p) (I := I)) := by
  intro c
  induction c using UnorderedConfigurationSpace.inductionOn with | h r => ?_
  obtain ⟨q, hq⟩ := surjective_toBaseOrderedConfigurationSpace (I := I) hp r
  exact ⟨q, by rw [proj_def, hq]⟩

/-- On an empty index type `I`, there is a unique covering orbit configuration. -/
instance instUniqueOfIsEmpty [IsEmpty I] : Unique (CoveringOrbitConfigurationSpace p I) where
  default := ⟨isEmptyElim, fun i ↦ isEmptyElim i⟩
  uniq _ := ext fun i ↦ isEmptyElim i

/-- Over a subsingleton base `X` and nontrivial `I`, `CoveringOrbitConfigurationSpace p I` is
empty. -/
instance instIsEmptyOfSubsingleton [Subsingleton X] [Nontrivial I] :
    IsEmpty (CoveringOrbitConfigurationSpace p I) :=
  ⟨fun q ↦ let ⟨i, j, hij⟩ := exists_pair_ne I
    hij (q.injective_comp (Subsingleton.elim (p (q i)) (p (q j))))⟩

end SetTheoretic

/-! ### Subspace topology, openness, and open quotient descent -/

section Topological

variable {E : Type u} [TopologicalSpace E] {X : Type v} {p : E → X} {I : Type w}

/-- Subspace topology on `CoveringOrbitConfigurationSpace p I` induced from `I → E`. -/
instance instTopologicalSpace :
    TopologicalSpace (CoveringOrbitConfigurationSpace p I) :=
  TopologicalSpace.induced (⇑·) inferInstance

/-- Coercion `CoveringOrbitConfigurationSpace p I → (I → E)` is a topological inducing map. -/
theorem isInducing_coe :
    IsInducing (fun q : CoveringOrbitConfigurationSpace p I ↦ (q : I → E)) :=
  ⟨rfl⟩

/-- Coercion `CoveringOrbitConfigurationSpace p I → (I → E)` is a topological embedding. -/
theorem isEmbedding_coe :
    IsEmbedding (fun q : CoveringOrbitConfigurationSpace p I ↦ (q : I → E)) :=
  ⟨isInducing_coe, DFunLike.coe_injective⟩

/-- `CoveringOrbitConfigurationSpace p I` inherits the Hausdorff property from `E`. -/
instance instT2Space [T2Space E] : T2Space (CoveringOrbitConfigurationSpace p I) :=
  isEmbedding_coe.t2Space

/-- Coercion `CoveringOrbitConfigurationSpace p I → (I → E)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_coe :
    Continuous (fun q : CoveringOrbitConfigurationSpace p I ↦ (q : I → E)) :=
  isInducing_coe.continuous

/-- Evaluation of a covering orbit configuration at any fixed index `i : I` is continuous. -/
@[continuity, fun_prop]
theorem continuous_eval (i : I) :
    Continuous (fun q : CoveringOrbitConfigurationSpace p I ↦ q i) :=
  (continuous_apply i).comp continuous_coe

/-- Continuity into `CoveringOrbitConfigurationSpace p I` is equivalent to coordinatewise
continuity. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z]
    {f : Z → CoveringOrbitConfigurationSpace p I} :
    Continuous f ↔ ∀ i, Continuous (fun z ↦ f z i) := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]
  rfl

/-- Inclusion into `OrderedConfigurationSpace E I` is a topological embedding. -/
theorem isEmbedding_toOrderedConfigurationSpace :
    IsEmbedding (toOrderedConfigurationSpace (p := p) (I := I)) :=
  .of_comp
    (OrderedConfigurationSpace.continuous_iff.mpr fun i ↦ continuous_eval i)
    OrderedConfigurationSpace.continuous_coe
    isEmbedding_coe

variable [TopologicalSpace X]

/-- Continuity of `toBaseOrderedConfigurationSpace` when `p` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toBaseOrderedConfigurationSpace (hp : Continuous p) :
    Continuous (toBaseOrderedConfigurationSpace (p := p) (I := I)) :=
  OrderedConfigurationSpace.continuous_iff.mpr fun i ↦ hp.comp (continuous_eval i)

/-- Continuity of `CoveringOrbitConfigurationSpace.proj` when `p` is continuous. -/
@[continuity, fun_prop]
theorem continuous_proj (hp : Continuous p) : Continuous (proj (p := p) (I := I)) :=
  UnorderedConfigurationSpace.continuous_mk.comp (continuous_toBaseOrderedConfigurationSpace hp)

/-- When `X` is Hausdorff, `I` is finite, and `p` is continuous, the locus of tuples `I → E`
with injective `p`-projections is open in `I → E`. -/
theorem isOpen_setOf_injective_comp [T2Space X] [Finite I] (hp : Continuous p) :
    IsOpen {f : I → E | Function.Injective (p ∘ f)} := by
  have hcont : Continuous (fun f : I → E ↦ p ∘ f) :=
    continuous_pi fun i ↦ hp.comp (continuous_apply i)
  exact OrderedConfigurationSpace.isOpen_setOf_injective.preimage hcont

/-- When `X` is Hausdorff, `I` is finite, and `p` is continuous, the coercion
`CoveringOrbitConfigurationSpace p I → (I → E)` is an open embedding. -/
theorem isOpenEmbedding_coe [T2Space X] [Finite I] (hp : Continuous p) :
    IsOpenEmbedding (fun q : CoveringOrbitConfigurationSpace p I ↦ (q : I → E)) := by
  refine ⟨isEmbedding_coe, ?_⟩
  have hrange :
      Set.range (fun q : CoveringOrbitConfigurationSpace p I ↦ (q : I → E)) =
        {f : I → E | Function.Injective (p ∘ f)} :=
    Set.ext fun f ↦ ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.injective_comp, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  rw [hrange]
  exact isOpen_setOf_injective_comp hp

/-- Whenever `p : E → X` is an open quotient map, `toBaseOrderedConfigurationSpace` is an open
map (for arbitrary `X` and `I`). -/
theorem isOpenMap_toBaseOrderedConfigurationSpace (hp : IsOpenQuotientMap p) :
    IsOpenMap (toBaseOrderedConfigurationSpace (p := p) (I := I)) := by
  intro W hW
  obtain ⟨V, hV_open, hVW⟩ := isInducing_coe.isOpen_iff.mp hW
  have hpi : IsOpenQuotientMap (Pi.map fun _ : I ↦ p) := IsOpenQuotientMap.piMap fun _ ↦ hp
  have him_open : IsOpen ((Pi.map fun _ : I ↦ p) '' V) := hpi.isOpenMap _ hV_open
  have him_eq :
      toBaseOrderedConfigurationSpace '' W =
        (fun r : OrderedConfigurationSpace X I ↦ (r : I → X)) ⁻¹'
          ((Pi.map fun _ : I ↦ p) '' V) := by
    ext r
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨q, hqW, rfl⟩
      refine ⟨(q : I → E), (by rw [← hVW] at hqW; exact hqW), ?_⟩
      ext i
      rfl
    · rintro ⟨f, hfV, hfr⟩
      have hfinj : Function.Injective (p ∘ f) := by
        have hpeq : p ∘ f = ⇑r := funext fun i ↦ by simpa [Pi.map] using congrFun hfr i
        rw [hpeq]
        exact r.injective
      let q : CoveringOrbitConfigurationSpace p I := ⟨f, hfinj⟩
      refine ⟨q, (by rwa [← hVW]), ?_⟩
      ext i
      simpa [q, Pi.map] using congrFun hfr i
  rw [him_eq]
  exact him_open.preimage OrderedConfigurationSpace.continuous_coe

/-- Whenever `p : E → X` is an open quotient map, `toBaseOrderedConfigurationSpace` is an open
quotient map. -/
theorem isOpenQuotientMap_toBaseOrderedConfigurationSpace (hp : IsOpenQuotientMap p) :
    IsOpenQuotientMap (toBaseOrderedConfigurationSpace (p := p) (I := I)) :=
  ⟨surjective_toBaseOrderedConfigurationSpace hp.surjective,
    continuous_toBaseOrderedConfigurationSpace hp.continuous,
    isOpenMap_toBaseOrderedConfigurationSpace hp⟩

/-- Whenever `p : E → X` is an open quotient map, `CoveringOrbitConfigurationSpace.proj` is an
open quotient map. -/
theorem isOpenQuotientMap_proj_of_isOpenQuotientMap (hp : IsOpenQuotientMap p) :
    IsOpenQuotientMap (proj (p := p) (I := I)) := by
  have heq :
      (proj (p := p) (I := I)) =
        UnorderedConfigurationSpace.mk ∘ toBaseOrderedConfigurationSpace := by
    ext q
    rfl
  rw [heq]
  exact UnorderedConfigurationSpace.isOpenQuotientMap_mk.comp
    (isOpenQuotientMap_toBaseOrderedConfigurationSpace hp)

end Topological

/-! ### Wreath-product action and Xicoténcatl's covering theorem -/

section WreathAction

variable {E : Type u} {X : Type v} {p : E → X} {I : Type w} {π : Type*}
  [Group π] [MulAction π E]

/-- Left action of `TauCeti.WreathProduct π I` on `CoveringOrbitConfigurationSpace p I` given
by `(w • q) i = w.left i • q (w.right⁻¹ i)`, whenever `π` preserves `p`-fibers. -/
@[expose, instance_reducible]
def wreathMulAction (hp_smul : ∀ (g : π) (e : E), p (g • e) = p e) :
    MulAction (TauCeti.WreathProduct π I) (CoveringOrbitConfigurationSpace p I) where
  smul w q :=
    ⟨fun i ↦ w.left i • q (w.right⁻¹ i), fun i j hij ↦ by
      have hp_eq : p (q (w.right⁻¹ i)) = p (q (w.right⁻¹ j)) := by
        simpa only [Function.comp_apply, hp_smul] using hij
      exact w.right⁻¹.injective (q.injective_comp hp_eq)⟩
  one_smul q := by
    ext i
    change (1 : TauCeti.WreathProduct π I).left i •
      q ((1 : TauCeti.WreathProduct π I).right⁻¹ i) = q i
    simp
  mul_smul w z q := by
    ext i
    change (w * z).left i • q ((w * z).right⁻¹ i) =
      w.left i • (z.left (w.right⁻¹ i) • q (z.right⁻¹ (w.right⁻¹ i)))
    rw [TauCeti.PermutationWreathProduct.mul_left, SemidirectProduct.mul_right, mul_inv_rev,
      Equiv.Perm.mul_apply, mul_smul]
    rfl

/-- Definitional evaluation formula for `wreathMulAction`. -/
lemma wreathMulAction_smul_def (hp_smul : ∀ (g : π) (e : E), p (g • e) = p e)
    (w : TauCeti.WreathProduct π I) (q : CoveringOrbitConfigurationSpace p I) (i : I) :
    let _ := wreathMulAction (I := I) hp_smul
    (w • q) i = w.left i • q (w.right⁻¹ i) :=
  rfl

/-- Evaluation formula for `wreathMulAction` in `simp`/`grind` normal form. -/
@[simp, grind =]
theorem wreathMulAction_smul_apply (hp_smul : ∀ (g : π) (e : E), p (g • e) = p e)
    (w : TauCeti.WreathProduct π I) (q : CoveringOrbitConfigurationSpace p I) (i : I) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (wreathMulAction (I := I) hp_smul).toSMul) w q i =
      w.left i • q (w.right⁻¹ i) :=
  rfl

/-- Base-ordered compatibility: `w • q` projects under `toBaseOrderedConfigurationSpace` to the
reindexing `w.right • q.toBaseOrderedConfigurationSpace`. -/
theorem toBaseOrderedConfigurationSpace_wreathSMul
    (hp_smul : ∀ (g : π) (e : E), p (g • e) = p e)
    (w : TauCeti.WreathProduct π I) (q : CoveringOrbitConfigurationSpace p I) :
    (@HSMul.hSMul _ _ _ (@instHSMul _ _ (wreathMulAction (I := I) hp_smul).toSMul) w q
      ).toBaseOrderedConfigurationSpace = w.right • q.toBaseOrderedConfigurationSpace := by
  ext i
  rw [toBaseOrderedConfigurationSpace_apply, wreathMulAction_smul_apply, hp_smul,
    OrderedConfigurationSpace.perm_smul_apply, toBaseOrderedConfigurationSpace_apply]

/-- `CoveringOrbitConfigurationSpace.proj` is invariant under the wreath-product action. -/
@[simp, grind =]
theorem proj_wreathSMul (hp_smul : ∀ (g : π) (e : E), p (g • e) = p e)
    (w : TauCeti.WreathProduct π I) (q : CoveringOrbitConfigurationSpace p I) :
    (@HSMul.hSMul _ _ _ (@instHSMul _ _ (wreathMulAction (I := I) hp_smul).toSMul) w q
      ).proj = q.proj := by
  rw [proj_def, toBaseOrderedConfigurationSpace_wreathSMul, UnorderedConfigurationSpace.mk_smul,
    ← proj_def]

/-- Freeness of the wreath-product action on `CoveringOrbitConfigurationSpace p I` whenever `π`
acts freely (`IsCancelSMul`) and preserves `p`-fibers. -/
theorem isCancelSMul_wreathMulAction [IsCancelSMul π E]
    (hp_smul : ∀ (g : π) (e : E), p (g • e) = p e) :
    @IsCancelSMul (TauCeti.WreathProduct π I) (CoveringOrbitConfigurationSpace p I)
      (wreathMulAction (I := I) hp_smul).toSMul := by
  let _ := wreathMulAction (I := I) hp_smul
  refine ⟨fun w₁ w₂ q h ↦ ?_⟩
  have hright : w₁.right = w₂.right := inv_injective <| Equiv.ext fun i ↦ by
    have hi : p (q (w₁.right⁻¹ i)) = p (q (w₂.right⁻¹ i)) := by
      have hqi := DFunLike.congr_fun h i
      simpa only [wreathMulAction_smul_apply, hp_smul] using congrArg p hqi
    exact q.injective_comp hi
  apply SemidirectProduct.ext
  · funext i
    have hqi := DFunLike.congr_fun h i
    simp only [wreathMulAction_smul_apply, hright] at hqi
    exact IsCancelSMul.right_cancel (w₁.left i) (w₂.left i) (q (w₂.right⁻¹ i)) hqi
  · exact hright

/-- Continuity of the wreath-product action for fixed `w : TauCeti.WreathProduct π I` when
`[ContinuousConstSMul π E]`. -/
theorem continuousConstSMul_wreathMulAction [TopologicalSpace E] [ContinuousConstSMul π E]
    (hp_smul : ∀ (g : π) (e : E), p (g • e) = p e) :
    @ContinuousConstSMul (TauCeti.WreathProduct π I) (CoveringOrbitConfigurationSpace p I) _
      (wreathMulAction (I := I) hp_smul).toSMul := by
  let _ := wreathMulAction (I := I) hp_smul
  refine ⟨fun w ↦ continuous_iff.mpr fun i ↦ ?_⟩
  simpa only [wreathMulAction_smul_apply, Function.comp_def] using
    (continuous_const_smul (w.left i)).comp (continuous_eval (w.right⁻¹ i))

end WreathAction

section Xicotencatl

variable {E : Type u} [TopologicalSpace E] {X : Type v} [TopologicalSpace X]
  {p : E → X} {I : Type w} {π : Type*} [Group π] [MulAction π E]

/-- For a quotient covering map `hp : IsQuotientCoveringMap p π`, the projection
`CoveringOrbitConfigurationSpace p I → UnorderedConfigurationSpace X I` is an open quotient
map. -/
theorem isOpenQuotientMap_proj (hp : IsQuotientCoveringMap p π) :
    IsOpenQuotientMap (proj (p := p) (I := I)) :=
  isOpenQuotientMap_proj_of_isOpenQuotientMap hp.isOpenQuotientMap

/-- For a quotient covering map `hp : IsQuotientCoveringMap p π`,
`CoveringOrbitConfigurationSpace.proj` is an open map. -/
theorem isOpenMap_proj (hp : IsQuotientCoveringMap p π) : IsOpenMap (proj (p := p) (I := I)) :=
  (isOpenQuotientMap_proj hp).isOpenMap

/-- For a quotient covering map `hp : IsQuotientCoveringMap p π`,
`CoveringOrbitConfigurationSpace.proj` is a topological quotient map. -/
theorem isQuotientMap_proj (hp : IsQuotientCoveringMap p π) :
    IsQuotientMap (proj (p := p) (I := I)) :=
  (isOpenQuotientMap_proj hp).isQuotientMap

/-- Fiber transitivity under `wreathMulAction` for `CoveringOrbitConfigurationSpace.proj`:
two covering orbit configurations have the same unordered base projection iff they lie in the same
`TauCeti.WreathProduct π I`-orbit. -/
theorem proj_eq_proj_iff_mem_orbit (hp : IsQuotientCoveringMap p π)
    {q₁ q₂ : CoveringOrbitConfigurationSpace p I} :
    let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
    q₁.proj = q₂.proj ↔ q₁ ∈ MulAction.orbit (TauCeti.WreathProduct π I) q₂ := by
  let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  constructor
  · intro h
    rw [proj_def, proj_def, UnorderedConfigurationSpace.mk_eq_mk_iff] at h
    obtain ⟨σ, hσ⟩ := h
    have horb : ∀ i : I, q₁ i ∈ MulAction.orbit π (q₂ (σ⁻¹ i)) := fun i ↦
      hp.apply_eq_iff_mem_orbit.mp <| by
        simpa only [OrderedConfigurationSpace.perm_smul_apply,
          toBaseOrderedConfigurationSpace_apply] using
          (DFunLike.congr_fun hσ i).symm
    choose γ hγ using horb
    refine ⟨⟨γ, σ⟩, ext fun i ↦ ?_⟩
    simpa only [wreathMulAction_smul_apply] using hγ i
  · rintro ⟨w, rfl⟩
    exact proj_wreathSMul (fun g _ ↦ hp.map_smul g) w q₂

/-- **Xicoténcatl's Covering Theorem**: when `hp : IsQuotientCoveringMap p π`, `X` is Hausdorff,
and `I` is finite, `CoveringOrbitConfigurationSpace.proj` is a regular quotient covering map for
the wreath-product action of `TauCeti.WreathProduct π I`. -/
theorem isQuotientCoveringMap_proj (hp : IsQuotientCoveringMap p π) [T2Space X] [Finite I] :
    @IsQuotientCoveringMap _ _ _ _ (proj (p := p) (I := I)) (TauCeti.WreathProduct π I) _
      (wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)) := by
  let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  have _ := hp.toContinuousConstSMul
  have _ := continuousConstSMul_wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  refine
    { toIsQuotientMap := isQuotientMap_proj hp
      continuous_const_smul :=
        (continuousConstSMul_wreathMulAction (I := I)
          (fun g _ ↦ hp.map_smul g)).continuous_const_smul
      apply_eq_iff_mem_orbit := proj_eq_proj_iff_mem_orbit hp
      disjoint := fun q ↦ ?_ }
  obtain ⟨V, hV_open, hV_disj⟩ := (Set.finite_range (p ∘ q)).t2_separation
  choose W hW_nhds hW_disj using fun i : I ↦ hp.disjoint (q i)
  let U_i (i : I) : Set E := W i ∩ p ⁻¹' V (p (q i))
  have hU_i_nhds (i : I) : U_i i ∈ 𝓝 (q i) :=
    Filter.inter_mem (hW_nhds i)
      ((hV_open (p (q i))).2.preimage hp.continuous |>.mem_nhds (hV_open (p (q i))).1)
  let U : Set (CoveringOrbitConfigurationSpace p I) :=
    ⋂ i : I, (fun r : CoveringOrbitConfigurationSpace p I ↦ r i) ⁻¹' U_i i
  have hU_nhds : U ∈ 𝓝 q :=
    Filter.iInter_mem.mpr fun i ↦ (continuous_eval i).continuousAt.preimage_mem_nhds (hU_i_nhds i)
  refine ⟨U, hU_nhds, fun w ⟨_, ⟨u₁, hu₁, rfl⟩, hu₂⟩ ↦ ?_⟩
  have hu₁_mem (i : I) : u₁ i ∈ U_i i := Set.mem_iInter.mp hu₁ i
  have hu₂_mem (i : I) : (w • u₁) i ∈ U_i i := Set.mem_iInter.mp hu₂ i
  have hright : w.right = 1 := inv_injective <| Equiv.ext fun i ↦ by
    by_contra hne
    simp only [inv_one, Equiv.Perm.one_apply] at hne
    have hdisj : Disjoint (V (p (q i))) (V (p (q (w.right⁻¹ i)))) :=
      hV_disj ⟨i, rfl⟩ ⟨w.right⁻¹ i, rfl⟩ (q.injective_comp.ne (fun h ↦ hne h.symm))
    have h1 : p (u₁ (w.right⁻¹ i)) ∈ V (p (q i)) := by
      have hp_eq : p ((w • u₁) i) = p (u₁ (w.right⁻¹ i)) := by
        simpa only [wreathMulAction_smul_apply] using hp.map_smul (w.left i)
      rw [← hp_eq]
      exact (hu₂_mem i).2
    exact Set.disjoint_left.mp hdisj h1 (hu₁_mem (w.right⁻¹ i)).2
  apply SemidirectProduct.ext
  · funext i
    have hinv : w.right⁻¹ i = i := by simp [hright]
    have h2 : w.left i • u₁ i ∈ W i := by
      simpa only [wreathMulAction_smul_apply, hinv] using (hu₂_mem i).1
    exact hW_disj i (w.left i) ⟨w.left i • u₁ i, ⟨u₁ i, (hu₁_mem i).1, rfl⟩, h2⟩
  · exact hright

/-- **Xicoténcatl's Covering Theorem (covering map form)**: when `hp : IsQuotientCoveringMap p π`,
`X` is Hausdorff, and `I` is finite, `CoveringOrbitConfigurationSpace.proj` is a covering map. -/
theorem isCoveringMap_proj (hp : IsQuotientCoveringMap p π) [T2Space X] [Finite I] :
    IsCoveringMap (proj (p := p) (I := I)) := by
  let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  exact (isQuotientCoveringMap_proj hp).isCoveringMap

/-- Every point-fiber `proj ⁻¹' {q.proj}` is a torsor for `TauCeti.WreathProduct π I`. -/
noncomputable def fiberEquivWreath (hp : IsQuotientCoveringMap p π)
    (q : CoveringOrbitConfigurationSpace p I) :
    (proj (p := p) (I := I) ⁻¹' {q.proj}) ≃ TauCeti.WreathProduct π I :=
  let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  have _ := hp.isCancelSMul
  have _ := isCancelSMul_wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  Equiv.symm <| Equiv.ofBijective
    (fun w ↦ ⟨w • q, proj_wreathSMul (fun g _ ↦ hp.map_smul g) w q⟩)
    ⟨fun w₁ w₂ h ↦ IsCancelSMul.right_cancel w₁ w₂ q (congrArg Subtype.val h),
      fun ⟨_, hr⟩ ↦ let ⟨w, hw⟩ := (proj_eq_proj_iff_mem_orbit hp).mp hr
        ⟨w, Subtype.ext hw⟩⟩

/-- For finite `I`, every fiber `proj ⁻¹' {c}` over `c : UnorderedConfigurationSpace X I` has
exact cardinality `Nat.card π ^ Nat.card I * (Nat.card I)!`. -/
theorem natCard_fiber_proj (hp : IsQuotientCoveringMap p π) [Finite I]
    (c : UnorderedConfigurationSpace X I) :
    Nat.card (proj (p := p) (I := I) ⁻¹' {c}) =
      Nat.card π ^ Nat.card I * (Nat.card I).factorial := by
  obtain ⟨q, rfl⟩ := surjective_proj (I := I) hp.surjective c
  rw [Nat.card_congr (fiberEquivWreath hp q), TauCeti.WreathProduct.card]

/-- Homotopy lifting for `CoveringOrbitConfigurationSpace.proj`: any homotopy
`H : C(unitInterval × A, UnorderedConfigurationSpace X I)` with a chosen lift `f` at `t = 0`
lifts to a homotopy `C(unitInterval × A, CoveringOrbitConfigurationSpace p I)`. -/
noncomputable def liftHomotopy (hp : IsQuotientCoveringMap p π) [T2Space X] [Finite I]
    {A : Type*} [TopologicalSpace A]
    (H : C(unitInterval × A, UnorderedConfigurationSpace X I))
    (f : C(A, CoveringOrbitConfigurationSpace p I))
    (H_0 : ∀ a, H (0, a) = (f a).proj) :
    C(unitInterval × A, CoveringOrbitConfigurationSpace p I) :=
  (isCoveringMap_proj hp).liftHomotopy H f H_0

/-- The lifted homotopy `liftHomotopy` projects under `proj` back to `H`. -/
theorem liftHomotopy_lifts (hp : IsQuotientCoveringMap p π) [T2Space X] [Finite I]
    {A : Type*} [TopologicalSpace A]
    (H : C(unitInterval × A, UnorderedConfigurationSpace X I))
    (f : C(A, CoveringOrbitConfigurationSpace p I)) (H_0 : ∀ a, H (0, a) = (f a).proj) :
    proj ∘ liftHomotopy hp H f H_0 = H :=
  (isCoveringMap_proj hp).liftHomotopy_lifts H f H_0

/-- At time `t = 0`, `liftHomotopy` agrees with the initial lift `f`. -/
theorem liftHomotopy_zero (hp : IsQuotientCoveringMap p π) [T2Space X] [Finite I]
    {A : Type*} [TopologicalSpace A]
    (H : C(unitInterval × A, UnorderedConfigurationSpace X I))
    (f : C(A, CoveringOrbitConfigurationSpace p I)) (H_0 : ∀ a, H (0, a) = (f a).proj) (a : A) :
    liftHomotopy hp H f H_0 (0, a) = f a :=
  (isCoveringMap_proj hp).liftHomotopy_zero H f H_0 a

/-- If `f₀` and `f₁` are homotopic maps `A → UnorderedConfigurationSpace X I`, then any lift `F₀`
of `f₀` along `proj` is homotopic to a lift `F₁` of `f₁` along `proj`. -/
theorem liftHomotopy_of_homotopy (hp : IsQuotientCoveringMap p π) [T2Space X] [Finite I]
    {A : Type*} [TopologicalSpace A]
    {f₀ f₁ : C(A, UnorderedConfigurationSpace X I)} (h : f₀.Homotopic f₁)
    (F₀ : C(A, CoveringOrbitConfigurationSpace p I)) (h₀ : proj ∘ F₀ = f₀) :
    ∃ F₁ : C(A, CoveringOrbitConfigurationSpace p I), F₀.Homotopic F₁ ∧ proj ∘ F₁ = f₁ := by
  obtain ⟨H⟩ := h
  have H_0 : ∀ a, H (0, a) = (F₀ a).proj := fun a ↦ (H.apply_zero a).trans (congrFun h₀ a).symm
  let L := liftHomotopy hp H.toContinuousMap F₀ H_0
  let F₁ : C(A, CoveringOrbitConfigurationSpace p I) :=
    ⟨fun a ↦ L (1, a), L.continuous_toFun.comp (continuous_const.prodMk continuous_id)⟩
  let hL_hom : F₀.Homotopy F₁ :=
    { toContinuousMap := L
      map_zero_left := liftHomotopy_zero hp H.toContinuousMap F₀ H_0
      map_one_left := fun _ ↦ rfl }
  refine ⟨F₁, ⟨hL_hom⟩, funext fun a ↦ ?_⟩
  exact (congrFun (liftHomotopy_lifts hp H.toContinuousMap F₀ H_0) (1, a)).trans (H.apply_one a)

/-- Unique lifting of continuous maps from a simply connected, locally path-connected space `A`
into `CoveringOrbitConfigurationSpace p I` with prescribed value `q₀` at `a₀ : A`. -/
theorem existsUnique_lift_of_continuousMap_at (hp : IsQuotientCoveringMap p π)
    [T2Space X] [Finite I] {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A, UnorderedConfigurationSpace X I)) (a₀ : A)
    (q₀ : CoveringOrbitConfigurationSpace p I) (hq₀ : q₀.proj = f a₀) :
    ∃! F : C(A, CoveringOrbitConfigurationSpace p I), F a₀ = q₀ ∧ proj ∘ F = f :=
  (isCoveringMap_proj hp).existsUnique_continuousMap_lifts f a₀ q₀ hq₀

/-- Existence of a continuous lift `F : C(A, CoveringOrbitConfigurationSpace p I)` for any
continuous map `f : C(A, UnorderedConfigurationSpace X I)` from a simply connected, locally
path-connected space `A` (in particular for `f ∘ p` when `A = E`). -/
theorem exists_lift_of_continuousMap (hp : IsQuotientCoveringMap p π)
    [T2Space X] [Finite I] {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A, UnorderedConfigurationSpace X I)) :
    ∃ F : C(A, CoveringOrbitConfigurationSpace p I), proj ∘ F = f := by
  let a₀ : A := Classical.arbitrary A
  obtain ⟨q₀, hq₀⟩ := surjective_proj (I := I) hp.surjective (f a₀)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := existsUnique_lift_of_continuousMap_at hp f a₀ q₀ hq₀
  exact ⟨F, hF⟩

end Xicotencatl

/-! ### Deck-lifting homomorphisms, `σ`-orbits, stabilizers, and lift-factor equivalence -/

section LiftHomomorphism

variable {E : Type u} [TopologicalSpace E] {X : Type v}
  {p : E → X} {I : Type w} {π : Type*} [Group π] [MulAction π E]

/-- Dynamical equivalence relation on lift-factor labels `π × I`: `(α, i)` and `(β, j)` are
conjugate if `∃ γ : π, ∀ x : E, α • F x i = γ • (β • F (γ⁻¹ • x) j)`. -/
@[expose] def liftFactorActionRel (F : C(E, CoveringOrbitConfigurationSpace p I))
    (a b : π × I) : Prop :=
  ∃ γ : π, ∀ x : E, a.1 • F x a.2 = γ • (b.1 • F (γ⁻¹ • x) b.2)

/-- `liftFactorActionRel` is unconditionally an equivalence relation on `π × I`. -/
theorem liftFactorActionRel_equivalence (F : C(E, CoveringOrbitConfigurationSpace p I)) :
    Equivalence (liftFactorActionRel (π := π) F) where
  refl a := ⟨1, fun x ↦ by simp⟩
  symm := by
    rintro ⟨α, i⟩ ⟨β, j⟩ ⟨γ, hγ⟩
    refine ⟨γ⁻¹, fun y ↦ ?_⟩
    have hx := congrArg (γ⁻¹ • ·) (hγ (γ • y))
    simp only [inv_smul_smul] at hx
    simpa only [inv_inv] using hx.symm
  trans := by
    rintro ⟨α, i⟩ ⟨β, j⟩ ⟨δ, k⟩ ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩
    refine ⟨γ₁ * γ₂, fun x ↦ ?_⟩
    rw [h₁ x, h₂ (γ₁⁻¹ • x), mul_inv_rev, mul_smul, mul_smul]

variable [TopologicalSpace X] [T2Space X] [Finite I] [PreconnectedSpace E] [Nonempty E]

/-- Unique wreath-product deck element realizing the `γ`-shift of a continuous lift `F` of
`f ∘ p` over a preconnected nonempty total space `E`. -/
theorem existsUnique_wreath_deck (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (γ : π) :
    ∃! w : TauCeti.WreathProduct π I,
      ∀ (x : E) (i : I), F (γ • x) i = w.left i • F x (w.right⁻¹ i) := by
  let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  have _ := hp.toContinuousConstSMul
  have _ := continuousConstSMul_wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  have _ := hp.isCancelSMul
  have _ := isCancelSMul_wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  let x₀ : E := Classical.arbitrary E
  have hproj₀ : (F (γ • x₀)).proj = (F x₀).proj := by
    calc (F (γ • x₀)).proj = f (p (γ • x₀)) := congrFun hF (γ • x₀)
    _ = f (p x₀) := by rw [hp.map_smul]
    _ = (F x₀).proj := (congrFun hF x₀).symm
  obtain ⟨w, hw₀⟩ := (proj_eq_proj_iff_mem_orbit hp).mp hproj₀
  refine ⟨w, fun x i ↦ ?_, fun w' hw' ↦ IsCancelSMul.right_cancel w' w (F x₀) ?_⟩
  · let g₁ : E → CoveringOrbitConfigurationSpace p I := fun y ↦ F (γ • y)
    let g₂ : E → CoveringOrbitConfigurationSpace p I := fun y ↦ w • F y
    have hcomp : proj ∘ g₁ = proj ∘ g₂ := funext fun y ↦ by
      calc (g₁ y).proj = f (p (γ • y)) := congrFun hF (γ • y)
      _ = f (p y) := by rw [hp.map_smul]
      _ = (F y).proj := (congrFun hF y).symm
      _ = (g₂ y).proj := (proj_wreathSMul (fun g _ ↦ hp.map_smul g) w (F y)).symm
    have hfx := congrFun ((isCoveringMap_proj hp).eq_of_comp_eq
      (F.continuous.comp (continuous_const_smul γ))
      ((continuous_const_smul w).comp F.continuous) hcomp x₀ hw₀.symm) x
    simpa only [Function.comp_apply, wreathMulAction_smul_apply] using DFunLike.congr_fun hfx i
  · have hfx' : F (γ • x₀) = w' • F x₀ := by
      ext i; simpa only [wreathMulAction_smul_apply] using hw' x₀ i
    exact hfx'.symm.trans hw₀.symm

/-- Given a lift `F : C(E, CoveringOrbitConfigurationSpace p I)` of `f ∘ p` over a preconnected
nonempty total space `E`, `liftDeckHom hp f F hF : π →* TauCeti.WreathProduct π I` sends each
deck transformation `γ : π` to the unique wreath-product element satisfying
`F (γ • x) = (liftDeckHom hp f F hF γ) • F x` for all `x : E`. -/
@[expose] noncomputable def liftDeckHom (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    π →* TauCeti.WreathProduct π I where
  toFun γ := (existsUnique_wreath_deck hp f F hF γ).choose
  map_one' := ((existsUnique_wreath_deck hp f F hF 1).choose_spec.2 1 fun x i ↦ by simp).symm
  map_mul' γ₁ γ₂ := by
    let w₁ := (existsUnique_wreath_deck hp f F hF γ₁).choose
    let w₂ := (existsUnique_wreath_deck hp f F hF γ₂).choose
    have hw₁ : ∀ (x : E) (i : I), F (γ₁ • x) i = w₁.left i • F x (w₁.right⁻¹ i) :=
      (existsUnique_wreath_deck hp f F hF γ₁).choose_spec.1
    have hw₂ : ∀ (x : E) (i : I), F (γ₂ • x) i = w₂.left i • F x (w₂.right⁻¹ i) :=
      (existsUnique_wreath_deck hp f F hF γ₂).choose_spec.1
    refine ((existsUnique_wreath_deck hp f F hF (γ₁ * γ₂)).choose_spec.2 (w₁ * w₂)
      fun x i ↦ ?_).symm
    rw [mul_smul, hw₁, hw₂, TauCeti.PermutationWreathProduct.mul_left,
      SemidirectProduct.mul_right, Equiv.Perm.smul_def, mul_inv_rev,
      Equiv.Perm.mul_apply, mul_smul]

/-- Equivariance of a lift `F` with respect to `liftDeckHom`: `F (γ • x) = liftDeckHom ... γ • F x`
for all `γ : π` and `x : E`. -/
theorem liftDeckHom_smul (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (γ : π) (x : E) :
    let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
    F (γ • x) = (liftDeckHom hp f F hF γ) • F x := by
  ext i; exact (existsUnique_wreath_deck hp f F hF γ).choose_spec.1 x i

/-- Uniqueness of `liftDeckHom`: any `w : TauCeti.WreathProduct π I` satisfying
`F (γ • x) = w • F x` for all `x : E` equals `liftDeckHom hp f F hF γ`. -/
theorem liftDeckHom_unique (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (γ : π) (w : TauCeti.WreathProduct π I)
    (hw : let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
      ∀ x : E, F (γ • x) = w • F x) :
    liftDeckHom hp f F hF γ = w := by
  exact ((existsUnique_wreath_deck hp f F hF γ).choose_spec.2 w fun x i ↦ by
    simpa only [wreathMulAction_smul_apply] using DFunLike.congr_fun (hw x) i).symm

/-- Pointwise uniqueness of `liftDeckHom`: agreement `F (γ • x) = w • F x` at a single point
`x : E` already forces `liftDeckHom hp f F hF γ = w`. -/
theorem liftDeckHom_eq_of_apply (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (γ : π) (w : TauCeti.WreathProduct π I) (x : E)
    (hw : let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g); F (γ • x) = w • F x) :
    liftDeckHom hp f F hF γ = w := by
  let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  have _ := hp.isCancelSMul
  have _ := isCancelSMul_wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  exact IsCancelSMul.right_cancel _ w (F x) ((liftDeckHom_smul hp f F hF γ x).symm.trans hw)

/-- Coordinatewise deck transformation formula for `liftDeckHom`:
`(F (γ • x)) i = (liftDeckHom hp f F hF γ).left i • (F x) ((liftDeckHom hp f F hF γ).right⁻¹ i)`.
-/
theorem liftDeckHom_apply_eval (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (γ : π) (x : E) (i : I) :
    (F (γ • x)) i =
      (liftDeckHom hp f F hF γ).left i • F x ((liftDeckHom hp f F hF γ).right⁻¹ i) := by
  let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  simpa only [wreathMulAction_smul_apply] using DFunLike.congr_fun
    (liftDeckHom_smul hp f F hF γ x) i

/-- Homotopy invariance of the deck-lifting homomorphism: if `L : C(unitInterval × E, ...)` lifts
a homotopy `H : C(unitInterval × X, ...)` with endpoints `F₀` at `t = 0` and `F₁` at `t = 1`, then
`liftDeckHom hp f₀ F₀ hF₀ = liftDeckHom hp f₁ F₁ hF₁`. -/
theorem liftDeckHom_eq_of_homotopy (hp : IsQuotientCoveringMap p π)
    {f₀ f₁ : C(X, UnorderedConfigurationSpace X I)}
    {F₀ F₁ : C(E, CoveringOrbitConfigurationSpace p I)}
    {hF₀ : proj ∘ F₀ = f₀ ∘ p} {hF₁ : proj ∘ F₁ = f₁ ∘ p}
    (H : C(unitInterval × X, UnorderedConfigurationSpace X I))
    (L : C(unitInterval × E, CoveringOrbitConfigurationSpace p I))
    (hL : proj ∘ L = H ∘ Prod.map id p)
    (hL₀ : ∀ x : E, L (0, x) = F₀ x) (hL₁ : ∀ x : E, L (1, x) = F₁ x) :
    liftDeckHom hp f₀ F₀ hF₀ = liftDeckHom hp f₁ F₁ hF₁ := by
  let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  have _ := hp.toContinuousConstSMul
  have _ := continuousConstSMul_wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  refine MonoidHom.ext fun γ ↦ ?_
  let x₀ : E := Classical.arbitrary E
  let w₀ := liftDeckHom hp f₀ F₀ hF₀ γ
  let g₁ : unitInterval → CoveringOrbitConfigurationSpace p I := fun t ↦ L (t, γ • x₀)
  let g₂ : unitInterval → CoveringOrbitConfigurationSpace p I := fun t ↦ w₀ • L (t, x₀)
  have hg₁ : Continuous g₁ := L.continuous.comp (continuous_id.prodMk continuous_const)
  have hg₂ : Continuous g₂ :=
    (continuous_const_smul w₀).comp (L.continuous.comp (continuous_id.prodMk continuous_const))
  have hcomp : proj ∘ g₁ = proj ∘ g₂ := funext fun t ↦ by
    calc (g₁ t).proj = H (t, p (γ • x₀)) := congrFun hL (t, γ • x₀)
    _ = H (t, p x₀) := by rw [hp.map_smul]
    _ = (L (t, x₀)).proj := (congrFun hL (t, x₀)).symm
    _ = (g₂ t).proj := (proj_wreathSMul (fun g _ ↦ hp.map_smul g) w₀ (L (t, x₀))).symm
  have h0 : g₁ 0 = g₂ 0 := by simp only [g₁, g₂, hL₀, w₀]; exact liftDeckHom_smul hp f₀ F₀ hF₀ γ x₀
  have h1 := congrFun ((isCoveringMap_proj hp).eq_of_comp_eq hg₁ hg₂ hcomp 0 h0) 1
  simp only [g₁, g₂, hL₁] at h1
  exact (liftDeckHom_eq_of_apply hp f₁ F₁ hF₁ γ w₀ x₀ h1).symm

/-- Induced permutation homomorphism `π →* Equiv.Perm I` projecting `liftDeckHom` onto its top
symmetric-group component. -/
@[expose] noncomputable def liftPermHom (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    π →* Equiv.Perm I :=
  SemidirectProduct.rightHom.comp (liftDeckHom hp f F hF)

/-- Unfolding `liftPermHom` as the right component of `liftDeckHom`. -/
@[simp, grind =]
lemma liftPermHom_apply (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (γ : π) :
    liftPermHom hp f F hF γ = (liftDeckHom hp f F hF γ).right :=
  rfl

/-- Full coordinatewise lift formula written via `liftPermHom`:
`F (γ • x) i = (liftDeckHom hp f F hF γ).left i • F x ((liftPermHom hp f F hF γ)⁻¹ i)`. -/
theorem liftPermHom_apply_eval (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (γ : π) (x : E) (i : I) :
    (F (γ • x)) i = (liftDeckHom hp f F hF γ).left i • F x ((liftPermHom hp f F hF γ)⁻¹ i) :=
  liftDeckHom_apply_eval hp f F hF γ x i

/-- Induced left `π`-action on the index type `I` via `liftPermHom`. -/
@[expose, instance_reducible]
noncomputable def liftPermAction (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    MulAction π I :=
  MulAction.compHom I (liftPermHom hp f F hF)

/-- Evaluation of the induced `π`-action on `I`. -/
lemma liftPermAction_smul (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (γ : π) (i : I) :
    let _ := liftPermAction hp f F hF; γ • i = liftPermHom hp f F hF γ i :=
  rfl

/-- Stabilizer subgroup of `i : I` under the permutation action `liftPermAction`. -/
@[expose] noncomputable def liftPermStabilizer (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (i : I) :
    Subgroup π :=
  let _ := liftPermAction hp f F hF; MulAction.stabilizer π i

/-- Membership characterization for `liftPermStabilizer`. -/
@[simp, grind =]
theorem mem_liftPermStabilizer_iff (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (i : I) (γ : π) :
    γ ∈ liftPermStabilizer hp f F hF i ↔ liftPermHom hp f F hF γ i = i :=
  Iff.rfl

/-- Since `I` is finite, every stabilizer `liftPermStabilizer hp f F hF i` has finite index in `π`.
-/
theorem finiteIndex_liftPermStabilizer (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (i : I) :
    (liftPermStabilizer hp f F hF i).FiniteIndex := by
  let _ := liftPermAction hp f F hF
  have _ : Finite (π ⧸ liftPermStabilizer hp f F hF i) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer π i)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Orbit-stabilizer index formula: the index of `liftPermStabilizer hp f F hF i` in `π` equals
the cardinality of the `σ`-orbit of `i`. -/
theorem index_liftPermStabilizer (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (i : I) :
    let _ := liftPermAction hp f F hF
    (liftPermStabilizer hp f F hF i).index = Nat.card (MulAction.orbit π i) := by
  let _ := liftPermAction hp f F hF
  rw [liftPermStabilizer, MulAction.index_stabilizer, ← Nat.card_coe_set_eq]

/-- Restricted factor homomorphism `liftPermStabilizer hp f F hF i →* π` sending a stabilizer
element `γ` to the base factor `(liftDeckHom hp f F hF γ).left i`. -/
@[expose] noncomputable def liftFactorHom (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (i : I) :
    liftPermStabilizer hp f F hF i →* π where
  toFun γ := (liftDeckHom hp f F hF γ.val).left i
  map_one' := by simp
  map_mul' γ₁ γ₂ := by
    have hinv : (liftDeckHom hp f F hF γ₁.val).right⁻¹ i = i :=
      Equiv.Perm.inv_eq_iff_eq.mpr
          ((mem_liftPermStabilizer_iff hp f F hF i γ₁.val).mp γ₁.property).symm
    change (liftDeckHom hp f F hF (γ₁.val * γ₂.val)).left i =
      (liftDeckHom hp f F hF γ₁.val).left i * (liftDeckHom hp f F hF γ₂.val).left i
    rw [map_mul, TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def, hinv]

/-- Evaluation formula for `liftFactorHom`. -/
@[simp, grind =]
lemma liftFactorHom_apply (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (i : I) (γ : liftPermStabilizer hp f F hF i) :
    liftFactorHom hp f F hF i γ = (liftDeckHom hp f F hF γ.val).left i :=
  rfl

/-- Stabilizer equivariance on the `i`-th branch: for `γ ∈ liftPermStabilizer hp f F hF i`,
`F (γ.1 • x) i = (liftFactorHom hp f F hF i γ) • F x i`. -/
theorem liftFactorHom_smul (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (i : I) (γ : liftPermStabilizer hp f F hF i) (x : E) :
    (F (γ.val • x)) i = (liftFactorHom hp f F hF i γ) • F x i := by
  have hinv : (liftDeckHom hp f F hF γ.val).right⁻¹ i = i :=
    Equiv.Perm.inv_eq_iff_eq.mpr ((mem_liftPermStabilizer_iff hp f F hF i γ.val).mp γ.property).symm
  rw [liftDeckHom_apply_eval hp f F hF γ.val x i, hinv, liftFactorHom_apply]

private lemma smul_eval_eq_iff_liftDeckHom (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (α β γ : π) (i j : I) :
    (∀ x : E, α • F x i = γ • (β • F (γ⁻¹ • x) j)) ↔
      (liftDeckHom hp f F hF γ).right j = i ∧
        α = γ * β * (liftDeckHom hp f F hF γ⁻¹).left j := by
  have _ := hp.isCancelSMul
  have hbranch (x : E) :
      γ • (β • F (γ⁻¹ • x) j) =
        (γ * β * (liftDeckHom hp f F hF γ⁻¹).left j) •
          F x ((liftDeckHom hp f F hF γ).right j) := by
    have hinv : (liftDeckHom hp f F hF γ⁻¹).right⁻¹ j = (liftDeckHom hp f F hF γ).right j := by
      rw [← liftPermHom_apply, map_inv, inv_inv, liftPermHom_apply]
    rw [liftDeckHom_apply_eval hp f F hF γ⁻¹ x j, hinv, mul_smul, mul_smul]
  constructor
  · intro h
    let x₀ : E := Classical.arbitrary E
    have hx₀ := (h x₀).trans (hbranch x₀)
    have hproj : p (F x₀ i) = p (F x₀ ((liftDeckHom hp f F hF γ).right j)) := by
      simpa only [hp.map_smul] using congrArg p hx₀
    have hij : (liftDeckHom hp f F hF γ).right j = i := (F x₀).injective_comp hproj.symm
    rw [hij] at hx₀
    exact ⟨hij, IsCancelSMul.right_cancel _ _ (F x₀ i) hx₀⟩
  · rintro ⟨hij, rfl⟩ x
    rw [hbranch x, hij]

/-- Equivalence between the dynamical conjugacy relation `liftFactorActionRel` and the algebraic
`liftDeckHom` cocycle relation. -/
theorem liftFactorActionRel_iff_liftDeckHom (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (a b : π × I) :
    liftFactorActionRel (π := π) F a b ↔
      ∃ γ : π, (liftDeckHom hp f F hF γ).right b.2 = a.2 ∧
        a.1 = γ * b.1 * (liftDeckHom hp f F hF γ⁻¹).left b.2 :=
  exists_congr fun γ ↦ smul_eval_eq_iff_liftDeckHom hp f F hF a.1 b.1 γ a.2 b.2

/-- Algebraic lift-factor equivalence on `π × I`: `(α, i) ≈ (β, j)` iff there exists `γ : π`
with `liftPermHom hp f F hF γ j = i` and `α = γ * β * (liftDeckHom hp f F hF γ⁻¹).left j`. -/
noncomputable def liftFactorSetoid (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    Setoid (π × I) where
  r a b := ∃ γ : π, liftPermHom hp f F hF γ b.2 = a.2 ∧
    a.1 = γ * b.1 * (liftDeckHom hp f F hF γ⁻¹).left b.2
  iseqv := by
    have heq : (fun a b : π × I ↦ ∃ γ : π, liftPermHom hp f F hF γ b.2 = a.2 ∧
        a.1 = γ * b.1 * (liftDeckHom hp f F hF γ⁻¹).left b.2) =
        liftFactorActionRel (π := π) F :=
      funext₂ fun a b ↦ propext (liftFactorActionRel_iff_liftDeckHom hp f F hF a b).symm
    rw [heq]
    exact liftFactorActionRel_equivalence (π := π) F

/-- Unfolding the relation of `liftFactorSetoid`. -/
theorem liftFactorSetoid_iff (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (a b : π × I) :
    (liftFactorSetoid hp f F hF).r a b ↔
      ∃ γ : π, liftPermHom hp f F hF γ b.2 = a.2 ∧
        a.1 = γ * b.1 * (liftDeckHom hp f F hF γ⁻¹).left b.2 :=
  Iff.rfl

/-- Dynamical conjugacy `liftFactorActionRel` coincides with `liftFactorSetoid`. -/
theorem liftFactorActionRel_iff_liftFactorSetoid (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (a b : π × I) :
    liftFactorActionRel (π := π) F a b ↔ (liftFactorSetoid hp f F hF).r a b :=
  liftFactorActionRel_iff_liftDeckHom hp f F hF a b

/-- `σ`-orbit equivalence relation on the index type `I` induced by `liftPermAction`. -/
noncomputable def permOrbitSetoid (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    Setoid I :=
  let _ := liftPermAction hp f F hF; MulAction.orbitRel π I

/-- Two indices are `permOrbitSetoid`-equivalent iff one is mapped to the other by `liftPermHom`.
-/
theorem permOrbitSetoid_iff (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (i j : I) :
    (permOrbitSetoid hp f F hF).r i j ↔ ∃ γ : π, liftPermHom hp f F hF γ j = i := by
  let _ := liftPermAction hp f F hF; exact MulAction.mem_orbit_iff

/-- Twisted stabilizer conjugacy equivalence relation on `π` at index `i : I`:
`α ≈ β ↔ ∃ γ : liftPermStabilizer hp f F hF i, α = γ.1 * β * liftFactorHom hp f F hF i γ⁻¹`. -/
noncomputable def stabilizerTwistedSetoid (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (i : I) :
    Setoid π where
  r α β := ∃ γ : liftPermStabilizer hp f F hF i, α = γ.val * β * liftFactorHom hp f F hF i γ⁻¹
  iseqv :=
    { refl α := ⟨1, by simp⟩
      symm := by
        rintro α β ⟨γ, rfl⟩
        refine ⟨γ⁻¹, ?_⟩
        simp only [Subgroup.coe_inv, inv_inv, map_inv, mul_assoc, inv_mul_cancel_left,
          inv_mul_cancel, mul_one]
      trans := by
        rintro α β δ ⟨γ₁, rfl⟩ ⟨γ₂, rfl⟩
        exact ⟨γ₁ * γ₂, by simp only [Subgroup.coe_mul, mul_inv_rev, map_mul, mul_assoc]⟩ }

/-- Unfolding the relation of `stabilizerTwistedSetoid`. -/
theorem stabilizerTwistedSetoid_iff (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (i : I) (α β : π) :
    (stabilizerTwistedSetoid hp f F hF i).r α β ↔
      ∃ γ : liftPermStabilizer hp f F hF i, α = γ.val * β * liftFactorHom hp f F hF i γ⁻¹ :=
  Iff.rfl

private lemma liftFactorSetoid_same_index_iff (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (i : I) (α β : π) :
    (liftFactorSetoid hp f F hF).r (α, i) (β, i) ↔
      (stabilizerTwistedSetoid hp f F hF i).r α β :=
  ⟨fun ⟨γ, hγi, hα⟩ ↦ ⟨⟨γ, (mem_liftPermStabilizer_iff hp f F hF i γ).mpr hγi⟩, hα⟩,
    fun ⟨γ, hα⟩ ↦ ⟨γ.val, (mem_liftPermStabilizer_iff hp f F hF i γ.val).mp γ.property, hα⟩⟩

private lemma bijective_sigmaTransversalInv (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    {K : Type*} (t : K → I)
    (ht : Function.Bijective (fun k : K ↦ Quotient.mk (permOrbitSetoid hp f F hF) (t k))) :
    Function.Bijective
      (fun p_1 : Σ k : K, Quotient (stabilizerTwistedSetoid hp f F hF (t k)) ↦
        Quotient.liftOn p_1.2 (fun α ↦ Quotient.mk (liftFactorSetoid hp f F hF) (α, t p_1.1))
          fun α β hαβ ↦ Quotient.sound
            ((liftFactorSetoid_same_index_iff hp f F hF (t p_1.1) α β).mpr hαβ)) := by
  refine ⟨fun ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ h ↦ ?_, fun q ↦ ?_⟩
  · induction c₁ using Quotient.inductionOn with | h α₁ => ?_
    induction c₂ using Quotient.inductionOn with | h α₂ => ?_
    have hr : (liftFactorSetoid hp f F hF).r (α₁, t k₁) (α₂, t k₂) := Quotient.exact h
    have hhr := hr
    obtain ⟨γ, hγ, _⟩ := hhr
    have hk : k₁ = k₂ := ht.injective <| Quotient.sound
      ((permOrbitSetoid_iff hp f F hF (t k₁) (t k₂)).mpr ⟨γ, hγ⟩)
    subst hk
    exact congrArg (Sigma.mk k₁) (Quotient.sound
      ((liftFactorSetoid_same_index_iff hp f F hF (t k₁) α₁ α₂).mp hr))
  · induction q using Quotient.inductionOn with | h ai => ?_
    rcases ai with ⟨α, i⟩
    obtain ⟨k, hk⟩ := ht.surjective (Quotient.mk (permOrbitSetoid hp f F hF) i)
    obtain ⟨δ, hδ⟩ := (permOrbitSetoid_iff hp f F hF (t k) i).mp (Quotient.exact hk)
    refine ⟨⟨k, Quotient.mk (stabilizerTwistedSetoid hp f F hF (t k))
      (δ * α * (liftDeckHom hp f F hF δ⁻¹).left i)⟩, Quotient.sound ⟨δ, hδ, rfl⟩⟩

/-- Canonical `σ`-orbit decomposition along any bijection `t : K → I` selecting one representative
from each `permOrbitSetoid` class. -/
noncomputable def liftFactorQuotientEquivOfIndex (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    {K : Type*} (t : K → I)
    (ht : Function.Bijective (fun k : K ↦ Quotient.mk (permOrbitSetoid hp f F hF) (t k))) :
    Quotient (liftFactorSetoid hp f F hF) ≃
      Σ k : K, Quotient (stabilizerTwistedSetoid hp f F hF (t k)) :=
  Equiv.symm <| Equiv.ofBijective
    (fun p_1 : Σ k : K, Quotient (stabilizerTwistedSetoid hp f F hF (t k)) ↦
      Quotient.liftOn p_1.2 (fun α ↦ Quotient.mk (liftFactorSetoid hp f F hF) (α, t p_1.1))
        fun α β hαβ ↦ Quotient.sound
          ((liftFactorSetoid_same_index_iff hp f F hF (t p_1.1) α β).mpr hαβ))
    (bijective_sigmaTransversalInv hp f F hF t ht)

/-- Canonical `σ`-orbit decomposition of lift-factor equivalence classes:
`Quotient (liftFactorSetoid hp f F hF) ≃ Σ k : Quotient (permOrbitSetoid hp f F hF),
Quotient (stabilizerTwistedSetoid hp f F hF k.out)`. -/
noncomputable def liftFactorQuotientEquiv (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    Quotient (liftFactorSetoid hp f F hF) ≃
      Σ k : Quotient (permOrbitSetoid hp f F hF),
        Quotient (stabilizerTwistedSetoid hp f F hF k.out) :=
  liftFactorQuotientEquivOfIndex hp f F hF Quotient.out <|
    (Function.bijective_iff_existsUnique _).mpr fun k ↦
      ⟨k, Quotient.out_eq k, fun k' hk' ↦ (Quotient.out_eq k').symm.trans hk'⟩

/-- Canonical `σ`-orbit decomposition along an explicit finite transversal `t : Fin r → I`
intersecting each `σ`-orbit uniquely. -/
noncomputable def liftFactorQuotientEquivOfTransversal (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    {r : ℕ} (t : Fin r → I)
    (ht : Function.Bijective (fun k : Fin r ↦ Quotient.mk (permOrbitSetoid hp f F hF) (t k))) :
    Quotient (liftFactorSetoid hp f F hF) ≃
      Σ k : Fin r, Quotient (stabilizerTwistedSetoid hp f F hF (t k)) :=
  liftFactorQuotientEquivOfIndex hp f F hF t ht

private lemma enatCard_sigma_fin {r : ℕ} (β : Fin r → Type*) :
    ENat.card (Σ k : Fin r, β k) = ∑ k : Fin r, ENat.card (β k) := by
  induction r with
  | zero => simp [ENat.card_eq_zero_iff_empty]
  | succ r ih =>
    have e : (Σ k : Fin (r + 1), β k) ≃ β 0 ⊕ (Σ k : Fin r, β k.succ) :=
      { toFun := fun ⟨k, x⟩ ↦ match k with
          | ⟨0, _⟩ => Sum.inl x
          | ⟨j + 1, hj⟩ => Sum.inr ⟨⟨j, Nat.succ_lt_succ_iff.mp hj⟩, x⟩
        invFun := Sum.elim (fun x ↦ ⟨0, x⟩) (fun ⟨j, y⟩ ↦ ⟨j.succ, y⟩)
        left_inv := fun ⟨⟨k, _⟩, _⟩ ↦ by cases k <;> rfl
        right_inv := fun s ↦ by rcases s with _ | ⟨_, _⟩ <;> rfl }
    rw [ENat.card_congr e, ENat.card_sum, ih (fun j ↦ β j.succ), Fin.sum_univ_succ]

/-- Extended cardinality of the `liftFactorSetoid` quotient as a finite sum over any `σ`-orbit
transversal `t : Fin r → I`. -/
theorem enatCard_liftFactorQuotient_eq_sum_transversal (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    {r : ℕ} (t : Fin r → I)
    (ht : Function.Bijective (fun k : Fin r ↦ Quotient.mk (permOrbitSetoid hp f F hF) (t k))) :
    ENat.card (Quotient (liftFactorSetoid hp f F hF)) =
      ∑ k : Fin r, ENat.card (Quotient (stabilizerTwistedSetoid hp f F hF (t k))) := by
  rw [ENat.card_congr (liftFactorQuotientEquivOfTransversal hp f F hF t ht), enatCard_sigma_fin]

/-- Basis-free extended cardinality formula for `Quotient (liftFactorSetoid hp f F hF)` as a
`finsum` over `σ`-orbits. -/
theorem enatCard_liftFactorQuotient_eq_finsum (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    ENat.card (Quotient (liftFactorSetoid hp f F hF)) =
      ∑ᶠ k : Quotient (permOrbitSetoid hp f F hF),
        ENat.card (Quotient (stabilizerTwistedSetoid hp f F hF k.out)) := by
  have _ : Finite (Quotient (permOrbitSetoid hp f F hF)) := Quotient.finite _
  let e : Fin (Nat.card (Quotient (permOrbitSetoid hp f F hF))) ≃
      Quotient (permOrbitSetoid hp f F hF) := (Finite.equivFin _).symm
  let t := Quotient.out ∘ e
  have ht : Function.Bijective (fun k ↦ Quotient.mk (permOrbitSetoid hp f F hF) (t k)) := by
    have heq : (fun k ↦ Quotient.mk (permOrbitSetoid hp f F hF) (t k)) = ⇑e :=
      funext fun k ↦ Quotient.out_eq (e k)
    rw [heq]; exact e.bijective
  rw [enatCard_liftFactorQuotient_eq_sum_transversal hp f F hF t ht, ← finsum_eq_sum_of_fintype]
  exact finsum_comp_equiv e (f := fun k : Quotient (permOrbitSetoid hp f F hF) ↦
    ENat.card (Quotient (stabilizerTwistedSetoid hp f F hF k.out)))

end LiftHomomorphism

/-! ### Domain-authentic witnesses on the universal cover `ℝ → AddCircle (1 : ℝ)` -/

section AddCircleWitness

/-- Left translation action of `Multiplicative ℤ` on `ℝ` sending `Multiplicative.ofAdd n` to
`x ↦ (n : ℝ) + x`. -/
@[expose, instance_reducible]
def intAddCircleMulAction : MulAction (Multiplicative ℤ) ℝ where
  smul n x := ((Multiplicative.toAdd n : ℤ) : ℝ) + x
  one_smul x := by change ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) + x = x; simp
  mul_smul m n x := by
    change ((Multiplicative.toAdd (m * n) : ℤ) : ℝ) + x =
      ((Multiplicative.toAdd m : ℤ) : ℝ) + (((Multiplicative.toAdd n : ℤ) : ℝ) + x)
    simp [add_assoc]

/-- Evaluation formula for `intAddCircleMulAction`. -/
lemma intAddCircleMulAction_smul (n : Multiplicative ℤ) (x : ℝ) :
    let _ := intAddCircleMulAction
    n • x = ((Multiplicative.toAdd n : ℤ) : ℝ) + x :=
  rfl

/-- Regular `Multiplicative ℤ`-covering structure on the canonical projection
`ℝ → AddCircle (1 : ℝ)`, where `Multiplicative.ofAdd n` acts on `ℝ` by `x ↦ (n : ℝ) + x`. -/
theorem isQuotientCoveringMap_addCircle_coe :
    let _ := intAddCircleMulAction
    IsQuotientCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) (Multiplicative ℤ) := by
  let _ := intAddCircleMulAction
  have hbase := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative
  refine
    { toIsQuotientMap := hbase.toIsQuotientMap
      continuous_const_smul := fun n ↦ by
        change Continuous (fun x : ℝ ↦ ((Multiplicative.toAdd n : ℤ) : ℝ) + x); fun_prop
      apply_eq_iff_mem_orbit := fun {e₁ e₂} ↦ ?_
      disjoint := fun e ↦ ?_ }
  · rw [hbase.apply_eq_iff_mem_orbit]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, n, rfl⟩, rfl⟩
      refine ⟨Multiplicative.ofAdd n, ?_⟩
      change ((n : ℤ) : ℝ) + e₂ = (n • (1 : ℝ)) + e₂; simp [zsmul_eq_mul]
    · rintro ⟨g, rfl⟩
      refine ⟨Multiplicative.ofAdd ⟨(Multiplicative.toAdd g : ℤ) • (1 : ℝ),
        Multiplicative.toAdd g, rfl⟩, ?_⟩
      change ((Multiplicative.toAdd g : ℤ) • (1 : ℝ)) + e₂ =
        ((Multiplicative.toAdd g : ℤ) : ℝ) + e₂
      simp [zsmul_eq_mul]
  · obtain ⟨U, hU, hU'⟩ := hbase.disjoint e
    refine ⟨U, hU, fun g hg ↦ ?_⟩
    let z : Multiplicative ↥(AddSubgroup.zmultiples (1 : ℝ)) :=
      Multiplicative.ofAdd ⟨(Multiplicative.toAdd g : ℤ) • (1 : ℝ), Multiplicative.toAdd g, rfl⟩
    have hz_smul : ∀ x : ℝ, z • x = g • x := fun x ↦ by
      change ((Multiplicative.toAdd g : ℤ) • (1 : ℝ)) + x =
        ((Multiplicative.toAdd g : ℤ) : ℝ) + x; simp [zsmul_eq_mul]
    have hz1 := congrArg (fun u : Multiplicative ↥(AddSubgroup.zmultiples (1 : ℝ)) ↦
      ((Multiplicative.toAdd u : ↥(AddSubgroup.zmultiples (1 : ℝ))) : ℝ))
      (hU' z (by simpa only [hz_smul] using hg))
    change ((Multiplicative.toAdd g : ℤ) • (1 : ℝ)) = 0 at hz1
    simp only [zsmul_eq_mul, mul_one, Int.cast_eq_zero] at hz1
    exact Multiplicative.toAdd.injective hz1

private lemma addCircle_diff_one_half_ne {a b : ℝ} (h : b - a = 1 / 2) :
    (a : AddCircle (1 : ℝ)) ≠ (b : AddCircle (1 : ℝ)) := by
  intro heq
  have hzero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [← h, AddCircle.coe_sub, sub_eq_zero, heq]
  rw [AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨n, hn⟩ := hzero
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  exact absurd (Int.cast_injective h2) (by omega)

private noncomputable def descendAddCircle {E X Z : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Z] {p : E → X} {π : Type*} [Group π] [MulAction π E]
    (hp : IsQuotientCoveringMap p π) (g : C(E, Z))
    (hg : ∀ (γ : π) (x : E), g (γ • x) = g x) : {f : C(X, Z) // f ∘ p = g} := by
  let fFun : X → Z := fun x ↦ g (hp.surjective x).choose
  have hcomp : fFun ∘ p = g := funext fun x ↦ by
    obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.mp (hp.surjective (p x)).choose_spec
    exact (congrArg g hγ.symm).trans (hg γ x)
  exact ⟨⟨fFun, hp.toIsQuotientMap.continuous_iff.mpr
      (by rw [hcomp]; exact g.continuous_toFun)⟩, hcomp⟩

/-- Domain-authentic `Fin 2` lifts on the universal cover `ℝ → AddCircle (1 : ℝ)`:
- an untwisted 2-valued lift `F₀ x = ![x, x + 1 / 2]` with `liftPermHom = 1`, two `σ`-orbits,
  index-`1` stabilizer, and infinite `liftFactorSetoid` quotient (`ENat.card = ⊤`);
- the twisted 2-braid lift `F₁ x = ![x / 2, (x + 1) / 2]` whose `liftPermHom` sends generator `1`
  to `Equiv.swap 0 1`, giving a single `σ`-orbit, index-`2` stabilizer at `0`, `liftFactorHom`
  sending `2 ↦ 1`, and a singleton `liftFactorSetoid` quotient (`ENat.card = 1`). -/
theorem exists_addCircle_fin2_orbitCovering_lifts :
    let _ := intAddCircleMulAction
    let p : ℝ → AddCircle (1 : ℝ) := (↑)
    let hp := isQuotientCoveringMap_addCircle_coe
    ∃ (f₀ f₁ : C(AddCircle (1 : ℝ), UnorderedConfigurationSpace (AddCircle (1 : ℝ)) (Fin 2)))
      (F₀ F₁ : C(ℝ, CoveringOrbitConfigurationSpace p (Fin 2)))
      (hF₀ : proj ∘ F₀ = f₀ ∘ p) (hF₁ : proj ∘ F₁ = f₁ ∘ p),
      (∀ x : ℝ, (F₀ x : Fin 2 → ℝ) = ![x, x + 1 / 2]) ∧
      (∀ x : ℝ, (F₁ x : Fin 2 → ℝ) = ![x / 2, (x + 1) / 2]) ∧
      liftPermHom hp f₀ F₀ hF₀ = 1 ∧
      Nat.card (Quotient (permOrbitSetoid hp f₀ F₀ hF₀)) = 2 ∧
      (liftPermStabilizer hp f₀ F₀ hF₀ 0).index = 1 ∧
      ENat.card (Quotient (liftFactorSetoid hp f₀ F₀ hF₀)) = ⊤ ∧
      liftPermHom hp f₁ F₁ hF₁ (Multiplicative.ofAdd (1 : ℤ)) = Equiv.swap 0 1 ∧
      Nat.card (Quotient (permOrbitSetoid hp f₁ F₁ hF₁)) = 1 ∧
      (liftPermStabilizer hp f₁ F₁ hF₁ 0).index = 2 ∧
      (∃ htwo : Multiplicative.ofAdd (2 : ℤ) ∈ liftPermStabilizer hp f₁ F₁ hF₁ 0,
        liftFactorHom hp f₁ F₁ hF₁ 0 ⟨Multiplicative.ofAdd (2 : ℤ), htwo⟩ =
          Multiplicative.ofAdd (1 : ℤ)) ∧
      ENat.card (Quotient (liftFactorSetoid hp f₁ F₁ hF₁)) = 1 := by
  let _ := intAddCircleMulAction
  let _ := wreathMulAction (I := Fin 2)
    (fun (g : Multiplicative ℤ) (_ : ℝ) ↦ isQuotientCoveringMap_addCircle_coe.map_smul g)
  let p : ℝ → AddCircle (1 : ℝ) := (↑)
  let hp := isQuotientCoveringMap_addCircle_coe
  have hF₀_inj (x : ℝ) : Function.Injective (p ∘ ![x, x + 1 / 2]) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    · exact absurd hij (addCircle_diff_one_half_ne (by simp))
    · exact absurd hij.symm (addCircle_diff_one_half_ne (by simp))
  have hF₁_inj (x : ℝ) : Function.Injective (p ∘ ![x / 2, (x + 1) / 2]) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    · exact absurd hij (addCircle_diff_one_half_ne (by simp; ring))
    · exact absurd hij.symm (addCircle_diff_one_half_ne (by simp; ring))
  let F₀ : C(ℝ, CoveringOrbitConfigurationSpace p (Fin 2)) :=
    ⟨fun x ↦ ⟨![x, x + 1 / 2], hF₀_inj x⟩, continuous_iff.mpr fun i ↦ by
      simp only [mk_apply]; fin_cases i <;> fun_prop⟩
  let F₁ : C(ℝ, CoveringOrbitConfigurationSpace p (Fin 2)) :=
    ⟨fun x ↦ ⟨![x / 2, (x + 1) / 2], hF₁_inj x⟩, continuous_iff.mpr fun i ↦ by
      simp only [mk_apply]; fin_cases i <;> fun_prop⟩
  have hF₀_smul (γ : Multiplicative ℤ) (x : ℝ) :
      F₀ (γ • x) = (⟨fun _ ↦ γ, 1⟩ : TauCeti.WreathProduct (Multiplicative ℤ) (Fin 2)) • F₀ x := by
    ext i; fin_cases i <;> simp [F₀, intAddCircleMulAction_smul, add_assoc]
  let w₁ : TauCeti.WreathProduct (Multiplicative ℤ) (Fin 2) :=
    ⟨![1, Multiplicative.ofAdd (1 : ℤ)], Equiv.swap 0 1⟩
  let gen : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  have hF₁_gen (x : ℝ) : F₁ (gen • x) = w₁ • F₁ x := by
    ext i; fin_cases i
    · simp [F₁, w₁, gen, intAddCircleMulAction_smul, add_comm]
    · simp [F₁, w₁, gen, intAddCircleMulAction_smul]; ring
  have hF₁_zpow (n : ℤ) (x : ℝ) : F₁ ((gen ^ n) • x) = (w₁ ^ n) • F₁ x := by
    have hnat (k : ℕ) (y : ℝ) : F₁ ((gen ^ k) • y) = (w₁ ^ k) • F₁ y := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, hF₁_gen, ih, pow_succ', mul_smul]
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hnat k x
    · have hy := hnat k ((gen ^ (-(k : ℤ))) • x)
      rw [← zpow_natCast, ← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul] at hy
      have hmul := congrArg ((w₁ ^ (k : ℤ))⁻¹ • ·) hy
      rw [← zpow_natCast, ← mul_smul, inv_mul_cancel, one_smul, ← zpow_neg] at hmul
      exact hmul.symm
  have hF₁_smul (γ : Multiplicative ℤ) (x : ℝ) :
      F₁ (γ • x) = (w₁ ^ Multiplicative.toAdd γ) • F₁ x := by
    have hγ : γ = gen ^ Multiplicative.toAdd γ := by
      change γ = Multiplicative.ofAdd (Multiplicative.toAdd γ • (1 : ℤ)); simp
    conv_lhs => rw [hγ]; exact hF₁_zpow (Multiplicative.toAdd γ) x
  let d₀ := descendAddCircle hp ⟨proj ∘ F₀,
      (continuous_proj hp.continuous).comp F₀.continuous_toFun⟩
    fun γ x ↦ by change (F₀ (γ • x)).proj = (F₀ x).proj; rw [hF₀_smul γ x, proj_wreathSMul]
  let d₁ := descendAddCircle hp ⟨proj ∘ F₁,
      (continuous_proj hp.continuous).comp F₁.continuous_toFun⟩
    fun γ x ↦ by change (F₁ (γ • x)).proj = (F₁ x).proj; rw [hF₁_smul γ x, proj_wreathSMul]
  let f₀ := d₀.val; let f₁ := d₁.val
  have hF₀ : proj ∘ F₀ = f₀ ∘ p := d₀.property.symm
  have hF₁ : proj ∘ F₁ = f₁ ∘ p := d₁.property.symm
  have hdeck₀ (γ : Multiplicative ℤ) : liftDeckHom hp f₀ F₀ hF₀ γ = ⟨fun _ ↦ γ, 1⟩ :=
    liftDeckHom_unique hp f₀ F₀ hF₀ γ _ (hF₀_smul γ)
  have hperm₀ : liftPermHom hp f₀ F₀ hF₀ = 1 :=
    MonoidHom.ext fun γ ↦ by simp [liftPermHom_apply, hdeck₀ γ]
  have hdeck₁ (γ : Multiplicative ℤ) :
      liftDeckHom hp f₁ F₁ hF₁ γ = w₁ ^ Multiplicative.toAdd γ :=
    liftDeckHom_unique hp f₁ F₁ hF₁ γ _ (hF₁_smul γ)
  have hperm₁_gen : liftPermHom hp f₁ F₁ hF₁ gen = Equiv.swap 0 1 := by
    simp [liftPermHom_apply, hdeck₁ gen, gen, w₁]
  have horb₀_card : Nat.card (Quotient (permOrbitSetoid hp f₀ F₀ hF₀)) = 2 := by
    have heq : (permOrbitSetoid hp f₀ F₀ hF₀).r = Eq := by
      ext i j; rw [permOrbitSetoid_iff, hperm₀]; simp [eq_comm]
    let e : Quotient (permOrbitSetoid hp f₀ F₀ hF₀) ≃ Fin 2 :=
      { toFun := Quotient.lift id fun _ _ h ↦ heq ▸ h
        invFun := Quotient.mk (permOrbitSetoid hp f₀ F₀ hF₀)
        left_inv := fun q ↦ by induction q using Quotient.inductionOn with | h i => rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_fin]
  have hstab₀_idx : (liftPermStabilizer hp f₀ F₀ hF₀ 0).index = 1 := by
    have htop : liftPermStabilizer hp f₀ F₀ hF₀ 0 = ⊤ := by ext γ; simp [hperm₀]
    rw [htop, Subgroup.index_top]
  have hcard₀ : ENat.card (Quotient (liftFactorSetoid hp f₀ F₀ hF₀)) = ⊤ := by
    let ι : Multiplicative ℤ → Quotient (liftFactorSetoid hp f₀ F₀ hF₀) :=
      fun α ↦ Quotient.mk (liftFactorSetoid hp f₀ F₀ hF₀) (α, 0)
    have hι : Function.Injective ι := fun α β h ↦ by
      obtain ⟨γ, _, hα⟩ := (liftFactorSetoid_iff hp f₀ F₀ hF₀ (α, 0) (β, 0)).mp (Quotient.exact h)
      have hleft : (liftDeckHom hp f₀ F₀ hF₀ γ⁻¹).left 0 = γ⁻¹ := by rw [hdeck₀ γ⁻¹]
      rw [hleft, mul_comm γ β, mul_assoc, mul_inv_cancel, mul_one] at hα; exact hα
    have _ : Infinite (Quotient (liftFactorSetoid hp f₀ F₀ hF₀)) := Infinite.of_injective ι hι
    exact ENat.card_eq_top_of_infinite
  have horb₁_univ : let _ := liftPermAction hp f₁ F₁ hF₁
      MulAction.orbit (Multiplicative ℤ) (0 : Fin 2) = Set.univ := by
    let _ := liftPermAction hp f₁ F₁ hF₁
    ext i; simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
    fin_cases i
    · exact ⟨1, by simp [liftPermAction_smul]⟩
    · exact ⟨gen, by simp [liftPermAction_smul, hperm₁_gen]⟩
  have horb₁_card : Nat.card (Quotient (permOrbitSetoid hp f₁ F₁ hF₁)) = 1 := by
    have h0 (i : Fin 2) : Quotient.mk (permOrbitSetoid hp f₁ F₁ hF₁) i = Quotient.mk _ 0 := by
      fin_cases i; · rfl
      exact Quotient.sound ((permOrbitSetoid_iff hp f₁ F₁ hF₁ 1 0).mpr ⟨gen, by simp [hperm₁_gen]⟩)
    have _ : Subsingleton (Quotient (permOrbitSetoid hp f₁ F₁ hF₁)) := ⟨fun a b ↦ by
      induction a using Quotient.inductionOn with | h i => ?_
      induction b using Quotient.inductionOn with | h j => exact (h0 i).trans (h0 j).symm⟩
    exact Nat.card_unique
  have hstab₁_idx : (liftPermStabilizer hp f₁ F₁ hF₁ 0).index = 2 := by
    rw [index_liftPermStabilizer, horb₁_univ, Nat.card_univ, Nat.card_fin]
  have htwo : Multiplicative.ofAdd (2 : ℤ) ∈ liftPermStabilizer hp f₁ F₁ hF₁ 0 := by
    rw [mem_liftPermStabilizer_iff]; change liftPermHom hp f₁ F₁ hF₁ (gen ^ (2 : ℕ)) 0 = 0
    rw [map_pow, hperm₁_gen]; decide
  have hfactor2 : liftFactorHom hp f₁ F₁ hF₁ 0 ⟨Multiplicative.ofAdd (2 : ℤ), htwo⟩ = gen := by
    rw [liftFactorHom_apply, hdeck₁ (Multiplicative.ofAdd (2 : ℤ))]
    change ((w₁ * (w₁ * 1)) : TauCeti.WreathProduct (Multiplicative ℤ) (Fin 2)).left 0 = gen
    rw [mul_one, TauCeti.PermutationWreathProduct.mul_left]; simp [w₁, gen]
  have hcard₁ : ENat.card (Quotient (liftFactorSetoid hp f₁ F₁ hF₁)) = 1 := by
    let t : Fin 1 → Fin 2 := fun _ ↦ 0
    have hsubOrb : Subsingleton (Quotient (permOrbitSetoid hp f₁ F₁ hF₁)) :=
      (Nat.card_eq_one_iff_unique.mp horb₁_card).1
    have ht : Function.Bijective
        (fun k : Fin 1 ↦ Quotient.mk (permOrbitSetoid hp f₁ F₁ hF₁) (t k)) :=
      ⟨fun a b _ ↦ Subsingleton.elim a b, fun q ↦ ⟨0, Subsingleton.elim _ q⟩⟩
    rw [enatCard_liftFactorQuotient_eq_sum_transversal hp f₁ F₁ hF₁ t ht]
    have hsub : Subsingleton (Quotient (stabilizerTwistedSetoid hp f₁ F₁ hF₁ 0)) := by
      have h1 (α : Multiplicative ℤ) : (stabilizerTwistedSetoid hp f₁ F₁ hF₁ 0).r α 1 := by
        let n := Multiplicative.toAdd α
        let g2 : liftPermStabilizer hp f₁ F₁ hF₁ 0 := ⟨Multiplicative.ofAdd (2 : ℤ), htwo⟩
        refine ⟨g2 ^ n, ?_⟩
        rw [mul_one, Subgroup.coe_zpow, ← zpow_neg, map_zpow, hfactor2]
        have h2n : (g2 : Multiplicative ℤ) ^ n = gen ^ (2 * n) := by
          change Multiplicative.ofAdd (n • (2 : ℤ)) = Multiplicative.ofAdd ((2 * n) • (1 : ℤ))
          simp [mul_comm]
        rw [h2n, ← zpow_add]
        have hsum : 2 * n + -n = n := by ring
        rw [hsum]; change α = Multiplicative.ofAdd (n • (1 : ℤ)); simp [n]
      exact ⟨fun a b ↦ by
        induction a using Quotient.inductionOn with | h α => ?_
        induction b using Quotient.inductionOn with | h β =>
          exact (Quotient.sound (h1 α)).trans (Quotient.sound (h1 β)).symm⟩
    have heq1 : ENat.card (Quotient (stabilizerTwistedSetoid hp f₁ F₁ hF₁ 0)) = 1 :=
      ENat.card_eq_one_iff_unique.mpr
        ⟨⟨⟨Quotient.mk _ (1 : Multiplicative ℤ)⟩, fun a ↦ Subsingleton.elim a _⟩⟩
    simp [t, heq1]
  exact ⟨f₀, f₁, F₀, F₁, hF₀, hF₁, fun _ ↦ rfl, fun _ ↦ rfl, hperm₀, horb₀_card, hstab₀_idx,
    hcard₀, hperm₁_gen, horb₁_card, hstab₁_idx, ⟨htwo, hfactor2⟩, hcard₁⟩

end AddCircleWitness

end CoveringOrbitConfigurationSpace

end PaperLib.Topology
