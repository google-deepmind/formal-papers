module

public import PaperLib.ModelTheory.BackAndForth.GraphExpanded
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.ModelTheory.RelationalConfiguration.LanguageMap
public import TauCeti.Topology.Algebra.Group.Perm

import PaperLib.ModelTheory.Encoding.RelationalConfiguration.Scott

/-!
# Polish Space of First-Order Structures and the Logic Action

This module constructs the canonical topological and measurable space `StructureSpace L V` of all
first-order `L`-structures on a fixed carrier `V` (allowing both relation and function symbols of
arbitrary arity) and develops its invariant descriptive set theory under `Equiv.Perm V`:

1. **Carriers, topology, and Borel structure (`FuncAtom`, `StructureSpace`).**
   `FuncAtom L V` packages arity-tagged function symbols with argument tuples in `V`, and
   `StructureSpace L V` pairs `TauCeti.RelationalConfiguration L V` with `FuncAtom L V → V`. On
   countable Polish/Borel carriers in countable vocabularies, `StructureSpace L V` is
   second-countable, Polish, and Borel, with clopen and measurable atomic cylinders.
2. **Decoding, encoding, and relational specialization.**
   `toStructure` and `ofStructure` form `equivStructure : StructureSpace L V ≃ L.Structure V`,
   upgrading under `[L.IsRelational]` to `homeomorphRelationalConfiguration` and
   `measurableEquivRelationalConfiguration`.
3. **Logic action, carrier transport, isomorphism classes, and language reducts.**
   `Equiv.Perm V` acts jointly continuously on discrete carriers (`instContinuousSMulPerm`),
   intertwining `Equiv.inducedStructure`, carrier bijections (`mapEquiv`, `mapHomeomorph`,
   `mapMeasurableEquiv`), and language reducts (`LHom.reductStructureSpace`), with `isoSetoid`
   equal to `MulAction.orbitRel` and `S.isoClass = MulAction.orbit (Equiv.Perm V) S`.
4. **Graph-expansion embedding, Borel isomorphism classes, and analytic isomorphism.**
   `toGraphConfiguration` embeds `StructureSpace L V` equivariantly onto the `G_δ` Borel locus
   `funcGraphSet L V` in `TauCeti.RelationalConfiguration L.graphLanguage V`
   (`homeomorphFuncGraphSet`, `measurableEquivFuncGraphSet`), pulling back Borel orbits to prove
   `measurableSet_isoClass` alongside `analyticSet_setOf_isoSetoid`, witnessed on `ℕ` over
   `unaryFuncLanguage`.

## Main declarations

- `PaperLib.FirstOrder.Language.FuncAtom`, `PaperLib.FirstOrder.Language.FuncAtom.mkAtom`,
  `PaperLib.FirstOrder.Language.FuncAtom.map`,
  `PaperLib.FirstOrder.Language.FuncAtom.induction_mkAtom`
- `PaperLib.FirstOrder.Language.StructureSpace`,
  `PaperLib.FirstOrder.Language.StructureSpace.relConfig`,
  `PaperLib.FirstOrder.Language.StructureSpace.funTable`,
  `PaperLib.FirstOrder.Language.StructureSpace.relEval`,
  `PaperLib.FirstOrder.Language.StructureSpace.funEval`,
  `PaperLib.FirstOrder.Language.StructureSpace.mkSpace`
- `PaperLib.FirstOrder.Language.StructureSpace.toStructure`,
  `PaperLib.FirstOrder.Language.StructureSpace.ofStructure`,
  `PaperLib.FirstOrder.Language.StructureSpace.equivStructure`,
  `PaperLib.FirstOrder.Language.StructureSpace.homeomorphRelationalConfiguration`,
  `PaperLib.FirstOrder.Language.StructureSpace.measurableEquivRelationalConfiguration`
- `PaperLib.FirstOrder.Language.StructureSpace.mapEquiv`,
  `PaperLib.FirstOrder.Language.StructureSpace.mapHomeomorph`,
  `PaperLib.FirstOrder.Language.StructureSpace.mapMeasurableEquiv`,
  `PaperLib.FirstOrder.Language.StructureSpace.isoSetoid`,
  `PaperLib.FirstOrder.Language.StructureSpace.isoClass`,
  `PaperLib.FirstOrder.Language.LHom.reductStructureSpace`
- `PaperLib.FirstOrder.Language.StructureSpace.toGraphConfiguration`,
  `PaperLib.FirstOrder.Language.StructureSpace.funcGraphSet`,
  `PaperLib.FirstOrder.Language.StructureSpace.ofFuncGraphSet`,
  `PaperLib.FirstOrder.Language.StructureSpace.homeomorphFuncGraphSet`,
  `PaperLib.FirstOrder.Language.StructureSpace.measurableEquivFuncGraphSet`,
  `PaperLib.FirstOrder.Language.StructureSpace.measurableSet_isoClass`,
  `PaperLib.FirstOrder.Language.StructureSpace.analyticSet_setOf_isoSetoid`
- `PaperLib.FirstOrder.Language.unaryFuncLanguage`, `PaperLib.FirstOrder.Language.unaryIdSpace`,
  `PaperLib.FirstOrder.Language.unarySuccSpace`,
  `PaperLib.FirstOrder.Language.not_isoSetoid_unaryIdSpace_unarySuccSpace`,
  `PaperLib.FirstOrder.Language.unaryIdSpace_isoClass_ne_unarySuccSpace_isoClass`

## References

* Clinton Conley, Colin Jahel, Aristotelis Panagiotopoulos, *Quasi-invariant measures
  concentrating on countable structures*, arXiv:2408.07454 (2024) (source licensed under CC BY
  4.0).
-/

public section

universe u v u' v' u'' v'' w w' w''

open MeasureTheory Set Topology TauCeti
open scoped Pointwise

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language Structure

/-! ### Section 1: Function atoms and structure-space carrier -/

section FuncAtom

/-- Function-evaluation coordinate `(n, f, x)` of `L` over carrier `V`. -/
@[expose] def FuncAtom (L : Language.{u, v}) (V : Type w) : Type (max u w) :=
  Σ n, L.Functions n × (Fin n → V)

/-- Unfolding identity for `FuncAtom`. -/
theorem funcAtom_def (L : Language.{u, v}) (V : Type w) :
    FuncAtom L V = (Σ n, L.Functions n × (Fin n → V)) := rfl

namespace FuncAtom

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {X : Type w''}

/-- Construct the function atom associated with `f : L.Functions n` and `x : Fin n → V`. -/
@[expose] def mkAtom {n : ℕ} (f : L.Functions n) (x : Fin n → V) : FuncAtom L V := ⟨n, f, x⟩

/-- Unfolding identity for `FuncAtom.mkAtom`. -/
theorem mkAtom_def {n : ℕ} (f : L.Functions n) (x : Fin n → V) :
    mkAtom f x = (⟨n, f, x⟩ : FuncAtom L V) := rfl

/-- Elimination principle decomposing any `a : FuncAtom L V` as `mkAtom f x`. -/
@[elab_as_elim]
theorem induction_mkAtom {motive : FuncAtom L V → Prop}
    (h : ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → V), motive (mkAtom f x))
    (a : FuncAtom L V) : motive a := by obtain ⟨n, f, x⟩ := a; exact h f x

/-- Relabel the argument tuple of a function atom along `g : V → W`. -/
@[expose] def map (g : V → W) (a : FuncAtom L V) : FuncAtom L W := ⟨a.1, a.2.1, g ∘ a.2.2⟩

/-- Unfolding identity for `FuncAtom.map`. -/
theorem map_def (g : V → W) (a : FuncAtom L V) :
    a.map g = (⟨a.1, a.2.1, g ∘ a.2.2⟩ : FuncAtom L W) := rfl

/-- Mapping `mkAtom f x` along `g` relabels its tuple to `g ∘ x`. -/
@[simp, grind =] theorem map_mkAtom (g : V → W) {n : ℕ} (f : L.Functions n) (x : Fin n → V) :
    (mkAtom f x).map g = mkAtom f (g ∘ x) := rfl

/-- Mapping a function atom along `id` is the identity. -/
@[simp, grind =] theorem map_id (a : FuncAtom L V) : a.map id = a := rfl

/-- Mapping a function atom along `h ∘ g` composes the maps. -/
theorem map_comp (h : W → X) (g : V → W) (a : FuncAtom L V) :
    a.map (h ∘ g) = (a.map g).map h := rfl

/-- Countable function symbols over a countable carrier give countably many function atoms. -/
@[expose] instance instCountable [∀ n,
  Countable (L.Functions n)] [Countable V] : Countable (FuncAtom L V) :=
  inferInstanceAs (Countable (Σ n, L.Functions n × (Fin n → V)))

/-- Over a relational language, `FuncAtom L V` is empty. -/
@[expose] instance instIsEmpty [L.IsRelational] : IsEmpty (FuncAtom L V) :=
  ⟨fun ⟨_, f, _⟩ ↦ isEmptyElim f⟩

end FuncAtom

end FuncAtom

section StructureSpaceCarrier

/-- Space of all first-order `L`-structures on a fixed carrier `V`, represented as a relational
configuration paired with an evaluation table on `FuncAtom L V`. -/
@[expose] def StructureSpace (L : Language.{u, v}) (V : Type w) : Type (max u v w) :=
  RelationalConfiguration L V × (FuncAtom L V → V)

/-- Unfolding identity for `StructureSpace`. -/
theorem structureSpace_def (L : Language.{u, v}) (V : Type w) :
    StructureSpace L V = (RelationalConfiguration L V × (FuncAtom L V → V)) := rfl

namespace StructureSpace

variable {L : Language.{u, v}} {V : Type w}

/-- Underlying relational configuration of `S : StructureSpace L V`. -/
@[expose] def relConfig (S : StructureSpace L V) : RelationalConfiguration L V := S.1

/-- Unfolding identity for `StructureSpace.relConfig`. -/
theorem relConfig_def (S : StructureSpace L V) : S.relConfig = S.1 := rfl

/-- Underlying function-atom evaluation table of `S : StructureSpace L V`. -/
@[expose] def funTable (S : StructureSpace L V) : FuncAtom L V → V := S.2

/-- Unfolding identity for `StructureSpace.funTable`. -/
theorem funTable_def (S : StructureSpace L V) : S.funTable = S.2 := rfl

/-- Boolean truth value assigned by `S : StructureSpace L V` to `R : L.Relations n` at `x`. -/
@[expose] def relEval (S : StructureSpace L V) {n : ℕ} (R : L.Relations n) (x : Fin n → V) : Bool :=
  S.relConfig.eval (RelationalConfiguration.atom R x)

/-- Unfolding identity for `StructureSpace.relEval`. -/
theorem relEval_def (S : StructureSpace L V) {n : ℕ} (R : L.Relations n) (x : Fin n → V) :
    S.relEval R x = S.relConfig.eval (RelationalConfiguration.atom R x) := rfl

/-- Carrier value assigned by `S : StructureSpace L V` to `f : L.Functions n` at `x`. -/
@[expose] def funEval (S : StructureSpace L V) {n : ℕ} (f : L.Functions n) (x : Fin n → V) : V :=
  S.funTable (FuncAtom.mkAtom f x)

/-- Unfolding identity for `StructureSpace.funEval`. -/
theorem funEval_def (S : StructureSpace L V) {n : ℕ} (f : L.Functions n) (x : Fin n → V) :
    S.funEval f x = S.funTable (FuncAtom.mkAtom f x) := rfl

/-- Assemble an element of `StructureSpace L V` from its relational and functional coordinates. -/
@[expose] def mkSpace (c : RelationalConfiguration L V) (F : FuncAtom L V →
  V) : StructureSpace L V := (c, F)

/-- Unfolding identity for `StructureSpace.mkSpace`. -/
theorem mkSpace_def (c : RelationalConfiguration L V) (F : FuncAtom L V → V) :
    mkSpace c F = (c, F) := rfl

/-- Relational projection of `mkSpace c F`. -/
@[simp, grind =] theorem relConfig_mkSpace (c : RelationalConfiguration L V)
    (F : FuncAtom L V → V) : (mkSpace c F).relConfig = c := rfl

/-- Function-table projection of `mkSpace c F`. -/
@[simp, grind =] theorem funTable_mkSpace (c : RelationalConfiguration L V)
    (F : FuncAtom L V → V) : (mkSpace c F).funTable = F := rfl

/-- Relational evaluation of `mkSpace c F` at `R` and `x`. -/
@[simp, grind =] theorem relEval_mkSpace (c : RelationalConfiguration L V)
    (F : FuncAtom L V → V) {n : ℕ} (R : L.Relations n) (x : Fin n → V) :
    (mkSpace c F).relEval R x = c.eval (RelationalConfiguration.atom R x) := rfl

/-- Function evaluation of `mkSpace c F` at `f` and `x`. -/
@[simp, grind =] theorem funEval_mkSpace (c : RelationalConfiguration L V)
    (F : FuncAtom L V → V) {n : ℕ} (f : L.Functions n) (x : Fin n → V) :
    (mkSpace c F).funEval f x = F (FuncAtom.mkAtom f x) := rfl

/-- Reassembling `S.relConfig` and `S.funTable` recovers `S`. -/
@[simp, grind =] theorem mkSpace_relConfig_funTable (S : StructureSpace L V) :
    mkSpace S.relConfig S.funTable = S := rfl

/-- Extensionality for `StructureSpace L V` in terms of `relEval` and `funEval`. -/
@[ext] theorem ext {S T : StructureSpace L V}
    (hrel : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → V), S.relEval R x = T.relEval R x)
    (hfun : ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → V), S.funEval f x = T.funEval f x) :
    S = T := by
  refine Prod.ext (RelationalConfiguration.ext fun a ↦ ?_) (funext fun a ↦ ?_)
  · induction a using RelationalConfiguration.Atom.induction_atom with | h R x => exact hrel R x
  · induction a using FuncAtom.induction_mkAtom with | h f x => exact hfun f x

end StructureSpace

end StructureSpaceCarrier

/-! ### Section 2: Product topology, Polish structure, and Borel σ-algebra -/

namespace StructureSpace

section Topology

variable {L : Language.{u, v}} {V : Type w} [TopologicalSpace V]

/-- Product topology on `StructureSpace L V`. -/
instance instTopologicalSpace : TopologicalSpace (StructureSpace L V) :=
  inferInstanceAs (TopologicalSpace (RelationalConfiguration L V × (FuncAtom L V → V)))

/-- `StructureSpace L V` is Hausdorff whenever `V` is Hausdorff. -/
@[expose] instance instT2Space [T2Space V] : T2Space (StructureSpace L V) :=
  inferInstanceAs (T2Space (RelationalConfiguration L V × (FuncAtom L V → V)))

/-- `StructureSpace L V` is second-countable on countable second-countable carriers in countable
vocabularies. -/
@[expose] instance instSecondCountableTopology [SecondCountableTopology V] [Countable V]
    [∀ n, Countable (L.Relations n)] [∀ n, Countable (L.Functions n)] :
    SecondCountableTopology (StructureSpace L V) :=
  inferInstanceAs (SecondCountableTopology (RelationalConfiguration L V × (FuncAtom L V → V)))

/-- `StructureSpace L V` is Polish on countable Polish carriers in countable vocabularies. -/
@[expose] instance instPolishSpace [PolishSpace V] [Countable V]
    [∀ n, Countable (L.Relations n)] [∀ n, Countable (L.Functions n)] :
    PolishSpace (StructureSpace L V) :=
  inferInstanceAs (PolishSpace (RelationalConfiguration L V × (FuncAtom L V → V)))

/-- Projection `relConfig` is continuous. -/
@[fun_prop] theorem continuous_relConfig : Continuous (relConfig (L := L) (V := V)) :=
  continuous_fst

/-- Projection `funTable` is continuous. -/
@[fun_prop] theorem continuous_funTable : Continuous (funTable (L := L) (V := V)) :=
  continuous_snd

/-- Evaluating `relEval R x` is continuous. -/
@[fun_prop] theorem continuous_relEval {n : ℕ} (R : L.Relations n) (x : Fin n → V) :
    Continuous (fun S : StructureSpace L V ↦ S.relEval R x) :=
  (RelationalConfiguration.continuous_eval (RelationalConfiguration.atom R x)).comp
    continuous_relConfig

/-- Evaluating `funEval f x` is continuous. -/
@[fun_prop] theorem continuous_funEval {n : ℕ} (f : L.Functions n) (x : Fin n → V) :
    Continuous (fun S : StructureSpace L V ↦ S.funEval f x) :=
  (_root_.continuous_apply (FuncAtom.mkAtom f x)).comp continuous_funTable

/-- Continuity into `StructureSpace L V` is coordinatewise continuity of `relEval` and `funEval`. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {F : X → StructureSpace L V} :
    Continuous F ↔
      (∀ {n : ℕ} (R : L.Relations n) (x : Fin n → V), Continuous fun ω ↦ (F ω).relEval R x) ∧
      (∀ {n : ℕ} (f : L.Functions n) (x : Fin n → V), Continuous fun ω ↦ (F ω).funEval f x) := by
  change Continuous (fun ω ↦ ((F ω).relConfig, (F ω).funTable)) ↔ _
  rw [continuous_prodMk, RelationalConfiguration.continuous_iff, continuous_pi_iff]
  refine and_congr ⟨fun h {n} R x ↦ h (RelationalConfiguration.atom R x), fun h a ↦ ?_⟩
    ⟨fun h {n} f x ↦ h (FuncAtom.mkAtom f x), fun h a ↦ ?_⟩
  · induction a using RelationalConfiguration.Atom.induction_atom with | h R x => exact h R x
  · induction a using FuncAtom.induction_mkAtom with | h f x => exact h f x

/-- Basic relational cylinders `{S | S.relEval R x = b}` are clopen. -/
theorem isClopen_setOf_relEval {n : ℕ} (R : L.Relations n) (x : Fin n → V) (b : Bool) :
    IsClopen {S : StructureSpace L V | S.relEval R x = b} :=
  (isClopen_discrete {b}).preimage (continuous_relEval R x)

/-- Over a discrete carrier `V`, basic function cylinders `{S | S.funEval f x = v}` are clopen. -/
theorem isClopen_setOf_funEval [DiscreteTopology V] {n : ℕ} (f : L.Functions n)
    (x : Fin n → V) (v : V) : IsClopen {S : StructureSpace L V | S.funEval f x = v} :=
  (isClopen_discrete {v}).preimage (continuous_funEval f x)

end Topology

section Measurability

variable {L : Language.{u, v}} {V : Type w} [MeasurableSpace V]

/-- Product σ-algebra on `StructureSpace L V`. -/
instance instMeasurableSpace : MeasurableSpace (StructureSpace L V) :=
  inferInstanceAs (MeasurableSpace (RelationalConfiguration L V × (FuncAtom L V → V)))

/-- On countable second-countable Borel carriers in countable vocabularies, `StructureSpace L V` is
a Borel space. -/
@[expose] instance instBorelSpace [TopologicalSpace V] [BorelSpace V] [SecondCountableTopology V]
    [Countable V] [∀ n, Countable (L.Relations n)] [∀ n, Countable (L.Functions n)] :
    BorelSpace (StructureSpace L V) :=
  inferInstanceAs (BorelSpace (RelationalConfiguration L V × (FuncAtom L V → V)))

/-- Projection `relConfig` is measurable. -/
@[fun_prop] theorem measurable_relConfig : Measurable (relConfig (L := L) (V := V)) :=
  measurable_fst

/-- Projection `funTable` is measurable. -/
@[fun_prop] theorem measurable_funTable : Measurable (funTable (L := L) (V := V)) :=
  measurable_snd

/-- Evaluating `relEval R x` is measurable. -/
@[fun_prop] theorem measurable_relEval {n : ℕ} (R : L.Relations n) (x : Fin n → V) :
    Measurable (fun S : StructureSpace L V ↦ S.relEval R x) :=
  (RelationalConfiguration.measurable_eval (RelationalConfiguration.atom R x)).comp
    measurable_relConfig

/-- Evaluating `funEval f x` is measurable. -/
@[fun_prop] theorem measurable_funEval {n : ℕ} (f : L.Functions n) (x : Fin n → V) :
    Measurable (fun S : StructureSpace L V ↦ S.funEval f x) :=
  (measurable_pi_apply (FuncAtom.mkAtom f x)).comp measurable_funTable

/-- Measurability into `StructureSpace L V` is coordinatewise measurability of `relEval` and
`funEval`. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] {F : Ω → StructureSpace L V} :
    Measurable F ↔
      (∀ {n : ℕ} (R : L.Relations n) (x : Fin n → V), Measurable fun ω ↦ (F ω).relEval R x) ∧
      (∀ {n : ℕ} (f : L.Functions n) (x : Fin n → V), Measurable fun ω ↦ (F ω).funEval f x) := by
  have hprod : Measurable F ↔
      Measurable (fun ω ↦ (F ω).relConfig) ∧ Measurable (fun ω ↦ (F ω).funTable) :=
    ⟨fun h ↦ ⟨measurable_relConfig.comp h, measurable_funTable.comp h⟩, fun h ↦ h.1.prodMk h.2⟩
  rw [hprod, RelationalConfiguration.measurable_iff, measurable_pi_iff]
  refine and_congr ⟨fun h {n} R x ↦ h (RelationalConfiguration.atom R x), fun h a ↦ ?_⟩
    ⟨fun h {n} f x ↦ h (FuncAtom.mkAtom f x), fun h a ↦ ?_⟩
  · induction a using RelationalConfiguration.Atom.induction_atom with | h R x => exact h R x
  · induction a using FuncAtom.induction_mkAtom with | h f x => exact h f x

/-- Basic relational cylinders `{S | S.relEval R x = b}` are measurable. -/
@[measurability] theorem measurableSet_setOf_relEval {n : ℕ} (R : L.Relations n) (x : Fin n → V)
    (b : Bool) : MeasurableSet {S : StructureSpace L V | S.relEval R x = b} :=
  (measurable_relEval R x) (measurableSet_singleton b)

/-- Basic function cylinders `{S | S.funEval f x = v}` are measurable when singletons in `V` are
measurable. -/
@[measurability] theorem measurableSet_setOf_funEval [MeasurableSingletonClass V] {n : ℕ}
    (f : L.Functions n) (x : Fin n → V) (v : V) :
    MeasurableSet {S : StructureSpace L V | S.funEval f x = v} :=
  (measurable_funEval f x) (measurableSet_singleton v)

end Measurability

/-! ### Section 3: Decoding, encoding, and relational specialization -/

section StructureBridge

variable {L : Language.{u, v}} {V : Type w}

/-- Decode `S : StructureSpace L V` into an `L.Structure V` without installing a global instance. -/
@[expose, instance_reducible]
def toStructure (S : StructureSpace L V) : L.Structure V where
  funMap f x := S.funEval f x
  RelMap R x := S.relEval R x = true

/-- Function interpretation of `S.toStructure` agrees with `S.funEval`. -/
@[simp] theorem toStructure_funMap (S : StructureSpace L V) {n : ℕ} (f : L.Functions n)
    (x : Fin n → V) : @Structure.funMap L V S.toStructure n f x = S.funEval f x := rfl

/-- Relation interpretation of `S.toStructure` holds iff `S.relEval R x = true`. -/
@[simp] theorem toStructure_relMap (S : StructureSpace L V) {n : ℕ} (R : L.Relations n)
    (x : Fin n → V) : @Structure.RelMap L V S.toStructure n R x ↔ S.relEval R x = true := Iff.rfl

/-- Encode an `L`-structure on `V` as a point of `StructureSpace L V`. -/
@[expose] noncomputable def ofStructure (L : Language.{u, v}) (V : Type w) [L.Structure V] :
    StructureSpace L V :=
  mkSpace (RelationalConfiguration.ofStructure L V) (fun a ↦ Structure.funMap a.2.1 a.2.2)

/-- Unfolding identity for `StructureSpace.ofStructure`. -/
theorem ofStructure_def (L : Language.{u, v}) (V : Type w) [L.Structure V] :
    ofStructure L V =
      mkSpace (RelationalConfiguration.ofStructure L V) (fun a ↦ Structure.funMap a.2.1 a.2.2) :=
  rfl

/-- Relational projection of `ofStructure L V` is `RelationalConfiguration.ofStructure L V`. -/
@[simp, grind =] theorem relConfig_ofStructure [L.Structure V] :
    (ofStructure L V).relConfig = RelationalConfiguration.ofStructure L V := rfl

/-- Relational evaluation of `ofStructure L V` decides `Structure.RelMap R x`. -/
@[simp, grind =] theorem relEval_ofStructure [L.Structure V] {n : ℕ} (R : L.Relations n)
    (x : Fin n → V) :
    (ofStructure L V).relEval R x =
      @decide (Structure.RelMap R x) (Classical.propDecidable _) := by
  classical simp [ofStructure_def, relEval_def]

/-- Function evaluation of `ofStructure L V` evaluates `Structure.funMap f x`. -/
@[simp, grind =] theorem funEval_ofStructure [L.Structure V] {n : ℕ} (f : L.Functions n)
    (x : Fin n → V) : (ofStructure L V).funEval f x = Structure.funMap f x := rfl

/-- Encoding after decoding recovers every element of `StructureSpace L V`. -/
@[simp] theorem ofStructure_toStructure (S : StructureSpace L V) :
    @ofStructure L V S.toStructure = S := by
  ext n s x
  · classical simp [relEval_ofStructure]
  · rfl

/-- Decoding after encoding recovers every `L`-structure on `V`. -/
@[simp] theorem toStructure_ofStructure (S : L.Structure V) :
    (@ofStructure L V S).toStructure = S := by
  classical
  refine Structure.ext rfl (funext fun n ↦ funext fun R ↦ funext fun x ↦ propext (by simp))

/-- Canonical bijection between `StructureSpace L V` and `L.Structure V`. -/
noncomputable def equivStructure : StructureSpace L V ≃ L.Structure V where
  toFun := toStructure
  invFun S := @ofStructure L V S
  left_inv := ofStructure_toStructure
  right_inv := toStructure_ofStructure

/-- Forward application of `StructureSpace.equivStructure` is `toStructure`. -/
@[simp, grind =] theorem equivStructure_apply (S : StructureSpace L V) :
    equivStructure S = S.toStructure := by rfl

/-- Inverse application of `StructureSpace.equivStructure` is `ofStructure`. -/
@[simp, grind =] theorem equivStructure_symm_apply (S : L.Structure V) :
    equivStructure.symm S = @ofStructure L V S := by rfl

/-- Over a relational language, decoding `S.relConfig` coincides with `S.toStructure`. -/
@[simp] theorem toStructure_relConfig [L.IsRelational] (S : StructureSpace L V) :
    S.relConfig.toStructure = S.toStructure := by
  apply Structure.ext
  · funext n f; exact isEmptyElim f
  · funext n R x; exact propext ((RelationalConfiguration.toStructure_relMap _ R x).trans Iff.rfl)

/-- Over a relational language, `StructureSpace L V` is homeomorphic to
`RelationalConfiguration L V` via `relConfig`. -/
def homeomorphRelationalConfiguration [L.IsRelational] [TopologicalSpace V] :
    StructureSpace L V ≃ₜ RelationalConfiguration L V where
  toFun := relConfig
  invFun c := mkSpace c isEmptyElim
  left_inv _ := ext (fun _ _ ↦ rfl) (fun f _ ↦ isEmptyElim f)
  right_inv _ := rfl
  continuous_toFun := continuous_relConfig
  continuous_invFun := continuous_iff.mpr
    ⟨fun R x ↦ RelationalConfiguration.continuous_eval (RelationalConfiguration.atom R x),
      fun f _ ↦ isEmptyElim f⟩

/-- Forward application of `homeomorphRelationalConfiguration` projects to `relConfig`. -/
@[simp, grind =] theorem homeomorphRelationalConfiguration_apply [L.IsRelational]
    [TopologicalSpace V] (S : StructureSpace L V) :
    homeomorphRelationalConfiguration S = S.relConfig := by rfl

/-- Inverse application of `homeomorphRelationalConfiguration` pairs `c` with `isEmptyElim`. -/
@[simp, grind =] theorem homeomorphRelationalConfiguration_symm_apply [L.IsRelational]
    [TopologicalSpace V] (c : RelationalConfiguration L V) :
    homeomorphRelationalConfiguration.symm c = mkSpace c isEmptyElim := by rfl

/-- Over a relational language, `StructureSpace L V` is measurably equivalent to
`RelationalConfiguration L V` via `relConfig`. -/
def measurableEquivRelationalConfiguration [L.IsRelational] [MeasurableSpace V] :
    StructureSpace L V ≃ᵐ RelationalConfiguration L V where
  toFun := relConfig
  invFun c := mkSpace c isEmptyElim
  left_inv _ := ext (fun _ _ ↦ rfl) (fun f _ ↦ isEmptyElim f)
  right_inv _ := rfl
  measurable_toFun := measurable_relConfig
  measurable_invFun := measurable_iff.mpr
    ⟨fun R x ↦ RelationalConfiguration.measurable_eval (RelationalConfiguration.atom R x),
      fun f _ ↦ isEmptyElim f⟩

/-- Forward application of `measurableEquivRelationalConfiguration` projects to `relConfig`. -/
@[simp, grind =] theorem measurableEquivRelationalConfiguration_apply [L.IsRelational]
    [MeasurableSpace V] (S : StructureSpace L V) :
    measurableEquivRelationalConfiguration S = S.relConfig := by rfl

/-- Inverse application of `measurableEquivRelationalConfiguration` pairs `c` with `isEmptyElim`. -/
@[simp, grind =] theorem measurableEquivRelationalConfiguration_symm_apply [L.IsRelational]
    [MeasurableSpace V] (c : RelationalConfiguration L V) :
    measurableEquivRelationalConfiguration.symm c = mkSpace c isEmptyElim := by rfl

end StructureBridge

/-! ### Section 4: Logic action, carrier bijections, isomorphism classes, and reducts -/

section LogicActionAndTransport

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {X : Type w''}

/-- Left action of `Equiv.Perm V` on `StructureSpace L V` relabelling relations along `g.symm` and
conjugating function evaluations by `g`. -/
instance instSMulPerm : SMul (Equiv.Perm V) (StructureSpace L V) where
  smul g S := mkSpace (g • S.relConfig) (fun a ↦ g (S.funTable (a.map g.symm)))

/-- Unfolding identity for `g • S` on `StructureSpace L V`. -/
theorem smul_def (g : Equiv.Perm V) (S : StructureSpace L V) :
    g • S = mkSpace (g • S.relConfig) (fun a ↦ g (S.funTable (a.map g.symm))) := rfl

/-- Relational projection of `g • S` is `g • S.relConfig`. -/
@[simp, grind =] theorem relConfig_smul (g : Equiv.Perm V) (S : StructureSpace L V) :
    (g • S).relConfig = g • S.relConfig := rfl

/-- Evaluating `funTable` of `g • S` conjugates `S.funTable` by `g` and `FuncAtom.map g.symm`. -/
@[simp, grind =] theorem funTable_smul_apply (g : Equiv.Perm V) (S : StructureSpace L V)
    (a : FuncAtom L V) : (g • S).funTable a = g (S.funTable (a.map g.symm)) := rfl

/-- Relational evaluation of `g • S` reads `S` at `g.symm ∘ x`. -/
@[simp, grind =] theorem relEval_smul (g : Equiv.Perm V) (S : StructureSpace L V) {n : ℕ}
    (R : L.Relations n) (x : Fin n → V) : (g • S).relEval R x = S.relEval R (g.symm ∘ x) := by
  rw [smul_def, relEval_mkSpace, RelationalConfiguration.eval_perm_smul,
    RelationalConfiguration.Atom.map_atom, relEval_def]

/-- Function evaluation of `g • S` conjugates `S.funEval f` by `g`. -/
@[simp, grind =] theorem funEval_smul (g : Equiv.Perm V) (S : StructureSpace L V) {n : ℕ}
    (f : L.Functions n) (x : Fin n → V) : (g • S).funEval f x = g (S.funEval f (g.symm ∘ x)) := rfl

/-- Relabelling and conjugating by `Equiv.Perm V` defines a left `MulAction` on
`StructureSpace L V`. -/
instance instMulActionPerm : MulAction (Equiv.Perm V) (StructureSpace L V) where
  one_smul S := by ext n s x <;> simp [Equiv.Perm.one_def]
  mul_smul g h S := by ext n s x <;> simp [Equiv.Perm.mul_def, Function.comp_def]

/-- Decoding `g • S` yields `Equiv.inducedStructure g` on `S.toStructure`. -/
@[simp] theorem toStructure_smul (g : Equiv.Perm V) (S : StructureSpace L V) :
    (g • S).toStructure = @Equiv.inducedStructure L V V S.toStructure g :=
  Structure.ext rfl (funext fun n ↦ funext fun R ↦ funext fun x ↦ propext (by simp))

/-- **Joint continuity of the logic action.** When `V` is discrete, the action
`Equiv.Perm V × StructureSpace L V → StructureSpace L V` is jointly continuous. -/
@[expose] instance instContinuousSMulPerm [TopologicalSpace V] [DiscreteTopology V] :
    ContinuousSMul (Equiv.Perm V) (StructureSpace L V) where
  continuous_smul := by
    refine continuous_iff.mpr ⟨fun {n} R x ↦ ?_, fun {n} f x ↦ ?_⟩
    · simp_rw [relEval_def, relConfig_smul, RelationalConfiguration.perm_smul_def]
      exact (RelationalConfiguration.continuous_eval _).comp
        (RelationalConfiguration.continuous_uncurry_restrict.comp
          ((Equiv.Perm.isEmbedding_prodMk_coe_coe_inv.continuous.snd.comp continuous_fst).prodMk
            (continuous_relConfig.comp continuous_snd)))
    · have htuple : Continuous (fun p : Equiv.Perm V × StructureSpace L V ↦ p.1.symm ∘ x) :=
        continuous_pi fun i ↦ (Equiv.Perm.continuous_inv_apply (x i)).comp continuous_fst
      have hfev : Continuous (fun q : StructureSpace L V × (Fin n → V) ↦ q.1.funEval f q.2) :=
        continuous_prod_of_discrete_right.mpr fun y ↦ continuous_funEval f y
      exact Equiv.Perm.continuous_eval.comp
        (continuous_fst.prodMk (hfev.comp (continuous_snd.prodMk htuple)))

/-- Each permutation acts continuously on `StructureSpace L V` when `V` is discrete. -/
@[expose] instance instContinuousConstSMulPerm [TopologicalSpace V] [DiscreteTopology V] :
    ContinuousConstSMul (Equiv.Perm V) (StructureSpace L V) := inferInstance

/-- Each permutation acts measurably on `StructureSpace L V` when `V` has the discrete σ-algebra. -/
@[expose] instance instMeasurableConstSMulPerm [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    MeasurableConstSMul (Equiv.Perm V) (StructureSpace L V) where
  measurable_const_smul g := measurable_iff.mpr
    ⟨fun R x ↦ by simp_rw [relEval_smul]; exact measurable_relEval R (g.symm ∘ x),
      fun f x ↦ Measurable.of_discrete.comp (measurable_funEval f (g.symm ∘ x))⟩

/-- Covariantly transport `StructureSpace L V` to `StructureSpace L W` along `e : V ≃ W`. -/
def mapEquiv (e : V ≃ W) : StructureSpace L V ≃ StructureSpace L W where
  toFun S := mkSpace (S.relConfig.restrict e.symm) (fun a ↦ e (S.funTable (a.map e.symm)))
  invFun T := mkSpace (T.relConfig.restrict e) (fun a ↦ e.symm (T.funTable (a.map e)))
  left_inv S := by
    ext n s x
    · dsimp only
      rw [relEval_mkSpace, RelationalConfiguration.eval_restrict, relConfig_mkSpace,
        RelationalConfiguration.eval_restrict, RelationalConfiguration.Atom.map_atom,
        RelationalConfiguration.Atom.map_atom]
      have hx : e.symm ∘ e ∘ x = x := funext fun i ↦ e.symm_apply_apply (x i)
      rw [hx]; rfl
    · simp [Function.comp_def, funEval_def]
  right_inv T := by
    ext n s y
    · dsimp only
      rw [relEval_mkSpace, RelationalConfiguration.eval_restrict, relConfig_mkSpace,
        RelationalConfiguration.eval_restrict, RelationalConfiguration.Atom.map_atom,
        RelationalConfiguration.Atom.map_atom]
      have hy : e ∘ e.symm ∘ y = y := funext fun i ↦ e.apply_symm_apply (y i)
      rw [hy]; rfl
    · simp [Function.comp_def, funEval_def]

/-- Unfolding identity for `mapEquiv e S`. -/
theorem mapEquiv_apply (e : V ≃ W) (S : StructureSpace L V) :
    mapEquiv e S =
      mkSpace (S.relConfig.restrict e.symm) (fun a ↦ e (S.funTable (a.map e.symm))) := by rfl

/-- Relational evaluation of `mapEquiv e S` reads `S` at `e.symm ∘ y`. -/
@[simp, grind =] theorem relEval_mapEquiv (e : V ≃ W) (S : StructureSpace L V) {n : ℕ}
    (R : L.Relations n) (y : Fin n → W) :
    (mapEquiv e S).relEval R y = S.relEval R (e.symm ∘ y) := by
  rw [mapEquiv_apply, relEval_mkSpace, RelationalConfiguration.eval_restrict,
    RelationalConfiguration.Atom.map_atom, relEval_def]

/-- Function evaluation of `mapEquiv e S` conjugates `S.funEval f` by `e`. -/
@[simp, grind =] theorem funEval_mapEquiv (e : V ≃ W) (S : StructureSpace L V) {n : ℕ}
    (f : L.Functions n) (y : Fin n → W) :
    (mapEquiv e S).funEval f y = e (S.funEval f (e.symm ∘ y)) := by rfl

/-- Inverse of `mapEquiv e` is `mapEquiv e.symm`. -/
@[simp, grind =] theorem mapEquiv_symm (e : V ≃ W) :
    (mapEquiv (L := L) e).symm = mapEquiv e.symm := by rfl

/-- Transport along `_root_.Equiv.refl V` is the identity equivalence. -/
@[simp, grind =] theorem mapEquiv_refl :
    mapEquiv (L := L) (_root_.Equiv.refl V) = _root_.Equiv.refl (StructureSpace L V) := by
  ext S n s x <;> simp

/-- Transport along `e₁.trans e₂` is the composite of transports. -/
theorem mapEquiv_trans (e₁ : V ≃ W) (e₂ : W ≃ X) :
    mapEquiv (L := L) (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext S n s z <;> simp [Function.comp_def]

/-- `mapEquiv e` intertwines `g • S` with `e.permCongr g • mapEquiv e S`. -/
@[simp, grind =] theorem mapEquiv_smul (e : V ≃ W) (g : Equiv.Perm V) (S : StructureSpace L V) :
    mapEquiv e (g • S) = e.permCongr g • mapEquiv e S := by
  ext n s y <;> simp [Equiv.permCongr_def, Function.comp_def]

/-- Decoding `mapEquiv e S` gives `Equiv.inducedStructure e` on `S.toStructure`. -/
@[simp] theorem toStructure_mapEquiv (e : V ≃ W) (S : StructureSpace L V) :
    (mapEquiv e S).toStructure = @Equiv.inducedStructure L V W S.toStructure e :=
  Structure.ext rfl (funext fun n ↦ funext fun R ↦ funext fun y ↦ propext (by simp))

/-- `mapEquiv e` is continuous whenever the source carrier `V` is discrete. -/
@[fun_prop] theorem continuous_mapEquiv [TopologicalSpace V] [TopologicalSpace W]
    [DiscreteTopology V] (e : V ≃ W) : Continuous (mapEquiv (L := L) e) :=
  continuous_iff.mpr
    ⟨fun R y ↦ by simp_rw [relEval_mapEquiv]; exact continuous_relEval R (e.symm ∘ y),
      fun f y ↦ continuous_of_discreteTopology.comp (continuous_funEval f (e.symm ∘ y))⟩

/-- Between discrete carriers, `mapEquiv e` upgrades to a homeomorphism. -/
def mapHomeomorph [TopologicalSpace V] [TopologicalSpace W]
    [DiscreteTopology V] [DiscreteTopology W] (e : V ≃ W) :
    StructureSpace L V ≃ₜ StructureSpace L W where
  toEquiv := mapEquiv e
  continuous_toFun := continuous_mapEquiv e
  continuous_invFun := continuous_mapEquiv e.symm

/-- Coercion of `mapHomeomorph e` is `mapEquiv e`. -/
@[simp, grind =] theorem coe_mapHomeomorph [TopologicalSpace V] [TopologicalSpace W]
    [DiscreteTopology V] [DiscreteTopology W] (e : V ≃ W) :
    ⇑(mapHomeomorph (L := L) e) = mapEquiv e := by rfl

/-- Inverse of `mapHomeomorph e` is `mapHomeomorph e.symm`. -/
@[simp, grind =] theorem mapHomeomorph_symm [TopologicalSpace V] [TopologicalSpace W]
    [DiscreteTopology V] [DiscreteTopology W] (e : V ≃ W) :
    (mapHomeomorph (L := L) e).symm = mapHomeomorph e.symm := by rfl

/-- `mapEquiv e` is measurable whenever the source carrier `V` has the discrete σ-algebra. -/
@[fun_prop] theorem measurable_mapEquiv [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] (e : V ≃ W) : Measurable (mapEquiv (L := L) e) :=
  measurable_iff.mpr
    ⟨fun R y ↦ by simp_rw [relEval_mapEquiv]; exact measurable_relEval R (e.symm ∘ y),
      fun f y ↦ Measurable.of_discrete.comp (measurable_funEval f (e.symm ∘ y))⟩

/-- Between discrete measurable carriers, `mapEquiv e` upgrades to a measurable equivalence. -/
def mapMeasurableEquiv [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W] (e : V ≃ W) :
    StructureSpace L V ≃ᵐ StructureSpace L W where
  toEquiv := mapEquiv e
  measurable_toFun := measurable_mapEquiv e
  measurable_invFun := measurable_mapEquiv e.symm

/-- Coercion of `mapMeasurableEquiv e` is `mapEquiv e`. -/
@[simp, grind =] theorem coe_mapMeasurableEquiv [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W] (e : V ≃ W) :
    ⇑(mapMeasurableEquiv (L := L) e) = mapEquiv e := by rfl

/-- Inverse of `mapMeasurableEquiv e` is `mapMeasurableEquiv e.symm`. -/
@[simp, grind =] theorem mapMeasurableEquiv_symm [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W] (e : V ≃ W) :
    (mapMeasurableEquiv (L := L) e).symm = mapMeasurableEquiv e.symm := by rfl

/-- Isomorphism setoid on `StructureSpace L V`: decoded `L`-structures on `V` are isomorphic. -/
@[expose] def isoSetoid (L : Language.{u, v}) (V : Type w) : Setoid (StructureSpace L V) where
  r S T := Nonempty (@Language.Equiv L V V S.toStructure T.toStructure)
  iseqv :=
    { refl S := ⟨@Language.Equiv.refl L V S.toStructure⟩
      symm {S T} := fun ⟨e⟩ ↦ ⟨@Language.Equiv.symm L V V S.toStructure T.toStructure e⟩
      trans {S T U} := fun ⟨e₁⟩ ⟨e₂⟩ ↦
        ⟨@Language.Equiv.comp L V V S.toStructure T.toStructure V U.toStructure e₂ e₁⟩ }

/-- Unfolding characterization of `StructureSpace.isoSetoid`. -/
theorem isoSetoid_apply {S T : StructureSpace L V} :
    isoSetoid L V S T ↔ Nonempty (@Language.Equiv L V V S.toStructure T.toStructure) := Iff.rfl

private theorem toEquiv_smul_eq {S T : StructureSpace L V}
    (e : @Language.Equiv L V V S.toStructure T.toStructure) :
    (@Language.Equiv.toEquiv L V V S.toStructure T.toStructure e) • S = T := by
  let g : Equiv.Perm V := @Language.Equiv.toEquiv L V V S.toStructure T.toStructure e
  change g • S = T; ext n s x
  · rw [relEval_smul, Bool.eq_iff_iff, ← toStructure_relMap, ← toStructure_relMap]
    exact @Language.Equiv.map_rel L V V T.toStructure S.toStructure
      (@Language.Equiv.symm L V V S.toStructure T.toStructure e) n s x
  · rw [funEval_smul, ← toStructure_funMap, ← toStructure_funMap]
    have h := @Language.Equiv.map_fun L V V S.toStructure T.toStructure e n s (g.symm ∘ x)
    have hgx : (g : V → V) ∘ (g.symm ∘ x) = x := funext fun i ↦ g.apply_symm_apply (x i)
    exact h.trans (congrArg _ hgx)

/-- Relabelling `S` by `g : Equiv.Perm V` yields a structure isomorphic to `S`. -/
theorem isoSetoid_smul (g : Equiv.Perm V) (S : StructureSpace L V) : isoSetoid L V S (g • S) := by
  rw [isoSetoid_apply, toStructure_smul]; exact ⟨@Equiv.inducedStructureEquiv L V V S.toStructure g⟩

/-- Isomorphism on `StructureSpace L V` is relabelling by a permutation in `Equiv.Perm V`. -/
theorem isoSetoid_iff_exists_perm_smul_eq {S T : StructureSpace L V} :
    isoSetoid L V S T ↔ ∃ g : Equiv.Perm V, g • S = T :=
  ⟨fun ⟨e⟩ ↦ ⟨_, toEquiv_smul_eq e⟩, fun ⟨g, hg⟩ ↦ hg ▸ isoSetoid_smul g S⟩

/-- `isoSetoid L V` coincides with `MulAction.orbitRel (Equiv.Perm V) (StructureSpace L V)`. -/
theorem isoSetoid_eq_orbitRel :
    isoSetoid L V = MulAction.orbitRel (Equiv.Perm V) (StructureSpace L V) := by
  ext S T
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, ← (isoSetoid L V).comm',
    isoSetoid_iff_exists_perm_smul_eq]

/-- Carrier transport along `e : V ≃ W` preserves and reflects `isoSetoid`. -/
@[simp, grind =] theorem isoSetoid_mapEquiv_iff (e : V ≃ W) {S T : StructureSpace L V} :
    isoSetoid L W (mapEquiv e S) (mapEquiv e T) ↔ isoSetoid L V S T := by
  rw [isoSetoid_iff_exists_perm_smul_eq, isoSetoid_iff_exists_perm_smul_eq]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨e.symm.permCongr h, ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨e.permCongr g, by rw [← mapEquiv_smul, hg]⟩⟩
  apply (mapEquiv e).injective
  have hperm : e.permCongr (e.symm.permCongr h) = h := by ext y; simp [Equiv.permCongr_def]
  rw [mapEquiv_smul, hperm, hh]

/-- Isomorphism class of `S : StructureSpace L V` inside `StructureSpace L V`. -/
@[expose] def isoClass (S : StructureSpace L V) : Set (StructureSpace L V) :=
  {T | Nonempty (@Language.Equiv L V V T.toStructure S.toStructure)}

/-- Unfolding identity for `StructureSpace.isoClass`. -/
theorem isoClass_def (S : StructureSpace L V) :
    S.isoClass = {T | Nonempty (@Language.Equiv L V V T.toStructure S.toStructure)} := rfl

/-- Membership in `S.isoClass` holds iff `T.toStructure` and `S.toStructure` are isomorphic. -/
@[simp, grind =] theorem mem_isoClass_iff {S T : StructureSpace L V} :
    T ∈ S.isoClass ↔ Nonempty (@Language.Equiv L V V T.toStructure S.toStructure) := Iff.rfl

/-- `S.isoClass` coincides with the `Equiv.Perm V`-orbit of `S`. -/
theorem isoClass_eq_orbit (S : StructureSpace L V) :
    S.isoClass = MulAction.orbit (Equiv.Perm V) S := by
  ext T; rw [mem_isoClass_iff, ← isoSetoid_apply, ← (isoSetoid L V).comm',
    isoSetoid_iff_exists_perm_smul_eq, MulAction.mem_orbit_iff]

/-- Every structure `S` belongs to its own isomorphism class `S.isoClass`. -/
theorem self_mem_isoClass (S : StructureSpace L V) : S ∈ S.isoClass :=
  ⟨@Language.Equiv.refl L V S.toStructure⟩

/-- Membership in `S.isoClass` is invariant under `Equiv.Perm V`. -/
@[grind =] theorem smul_mem_isoClass_iff (g : Equiv.Perm V) {S T : StructureSpace L V} :
    g • T ∈ S.isoClass ↔ T ∈ S.isoClass := by
  rw [isoClass_eq_orbit]
  exact ⟨fun h ↦ by simpa using MulAction.mem_orbit_of_mem_orbit g⁻¹ h,
    MulAction.mem_orbit_of_mem_orbit g⟩

/-- Relabelling `S` by `g : Equiv.Perm V` preserves its isomorphism class. -/
@[simp, grind =] theorem smul_isoClass (g : Equiv.Perm V) (S : StructureSpace L V) :
    (g • S).isoClass = S.isoClass := by
  rw [isoClass_eq_orbit, isoClass_eq_orbit, MulAction.orbit_smul]

/-- Two points in `StructureSpace L V` have equal isomorphism classes iff isomorphic. -/
theorem isoClass_eq_isoClass_iff {S T : StructureSpace L V} :
    S.isoClass = T.isoClass ↔ isoSetoid L V S T := by
  refine ⟨fun h ↦ isoSetoid_apply.mpr (mem_isoClass_iff.mp (h ▸ self_mem_isoClass S)), fun h ↦ ?_⟩
  obtain ⟨g, rfl⟩ := isoSetoid_iff_exists_perm_smul_eq.mp h; exact (smul_isoClass g S).symm

end LogicActionAndTransport

end StructureSpace

section LanguageReduct

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}} {V : Type w}

/-- Pull `S : StructureSpace L' V` back along a language homomorphism `φ : L →ᴸ L'`. -/
@[expose] def LHom.reductStructureSpace (φ : L →ᴸ L') (S : StructureSpace L' V)
  : StructureSpace L V :=
  StructureSpace.mkSpace (φ.reductConfiguration S.relConfig)
    (fun a ↦ S.funTable ⟨a.1, φ.onFunction a.2.1, a.2.2⟩)

/-- Unfolding identity for `LHom.reductStructureSpace`. -/
theorem LHom.reductStructureSpace_def (φ : L →ᴸ L') (S : StructureSpace L' V) :
    LHom.reductStructureSpace φ S = StructureSpace.mkSpace (φ.reductConfiguration S.relConfig)
      (fun a ↦ S.funTable ⟨a.1, φ.onFunction a.2.1, a.2.2⟩) := rfl

/-- Relational projection of `LHom.reductStructureSpace φ S`. -/
@[simp, grind =] theorem LHom.relConfig_reductStructureSpace (φ : L →ᴸ L')
    (S : StructureSpace L' V) :
    (LHom.reductStructureSpace φ S).relConfig = φ.reductConfiguration S.relConfig := rfl

/-- Relational evaluation of `LHom.reductStructureSpace φ S` reads `φ.onRelation R`. -/
@[simp, grind =] theorem LHom.relEval_reductStructureSpace (φ : L →ᴸ L')
    (S : StructureSpace L' V) {n : ℕ} (R : L.Relations n) (x : Fin n → V) :
    (LHom.reductStructureSpace φ S).relEval R x = S.relEval (φ.onRelation R) x := by
  rw [reductStructureSpace_def, StructureSpace.relEval_mkSpace,
    _root_.FirstOrder.Language.LHom.eval_reductConfiguration,
    _root_.FirstOrder.Language.LHom.onAtom_atom, StructureSpace.relEval_def]

/-- Function evaluation of `LHom.reductStructureSpace φ S` reads `φ.onFunction f`. -/
@[simp, grind =] theorem LHom.funEval_reductStructureSpace (φ : L →ᴸ L')
    (S : StructureSpace L' V) {n : ℕ} (f : L.Functions n) (x : Fin n → V) :
    (LHom.reductStructureSpace φ S).funEval f x = S.funEval (φ.onFunction f) x := rfl

/-- Reduct along `LHom.id L` is the identity. -/
@[simp, grind =] theorem LHom.id_reductStructureSpace (S : StructureSpace L V) :
    LHom.reductStructureSpace (_root_.FirstOrder.Language.LHom.id L) S = S := by ext n s x <;> simp

/-- Reduct along a composite language map is the reverse composite of reducts. -/
theorem LHom.comp_reductStructureSpace (ψ : L' →ᴸ L'') (φ : L →ᴸ L') (S : StructureSpace L'' V) :
    LHom.reductStructureSpace (ψ.comp φ) S =
      LHom.reductStructureSpace φ (LHom.reductStructureSpace ψ S) := by
  ext n s x <;> simp

/-- Language reduct `φ.reductStructureSpace` is continuous on every topological carrier `V`. -/
@[fun_prop] theorem LHom.continuous_reductStructureSpace [TopologicalSpace V] (φ : L →ᴸ L') :
    Continuous (LHom.reductStructureSpace (V := V) φ) :=
  StructureSpace.continuous_iff.mpr
    ⟨fun R x ↦ by
        simp_rw [relEval_reductStructureSpace]; exact StructureSpace.continuous_relEval _ x,
      fun f x ↦ StructureSpace.continuous_funEval (φ.onFunction f) x⟩

/-- Language reduct `φ.reductStructureSpace` is measurable on every measurable carrier `V`. -/
@[fun_prop] theorem LHom.measurable_reductStructureSpace [MeasurableSpace V] (φ : L →ᴸ L') :
    Measurable (LHom.reductStructureSpace (V := V) φ) :=
  StructureSpace.measurable_iff.mpr
    ⟨fun R x ↦ by
        simp_rw [relEval_reductStructureSpace]; exact StructureSpace.measurable_relEval _ x,
      fun f x ↦ StructureSpace.measurable_funEval (φ.onFunction f) x⟩

/-- Language reducts are `Equiv.Perm V`-equivariant. -/
@[simp, grind =] theorem LHom.reductStructureSpace_smul (φ : L →ᴸ L') (g : Equiv.Perm V)
    (S : StructureSpace L' V) :
    LHom.reductStructureSpace φ (g • S) = g • LHom.reductStructureSpace φ S := by ext n s x <;> simp

/-- Decoding `LHom.reductStructureSpace φ S` gives Mathlib's `φ.reduct V` of `S.toStructure`. -/
@[simp] theorem LHom.toStructure_reductStructureSpace (φ : L →ᴸ L') (S : StructureSpace L' V) :
    (LHom.reductStructureSpace φ S).toStructure =
      @_root_.FirstOrder.Language.LHom.reduct L L' φ V S.toStructure :=
  Structure.ext rfl (funext fun n ↦ funext fun R ↦ funext fun x ↦ propext (by simp; rfl))

end LanguageReduct

/-! ### Section 5: Graph-expansion embedding and Borelness of individual isomorphism classes -/

namespace StructureSpace

section GraphEmbedding

variable {L : Language.{u, v}} {V : Type w}

/-- Encode `S : StructureSpace L V` as a relational configuration in `L.graphLanguage` via
`graphExpansion L V` on `S.toStructure`. -/
noncomputable def toGraphConfiguration (S : StructureSpace L V) :
    RelationalConfiguration L.graphLanguage V :=
  @RelationalConfiguration.ofStructure L.graphLanguage V (@graphExpansion L V S.toStructure)

/-- Unfolding identity for `StructureSpace.toGraphConfiguration`. -/
theorem toGraphConfiguration_def (S : StructureSpace L V) :
    S.toGraphConfiguration =
      @RelationalConfiguration.ofStructure L.graphLanguage V (@graphExpansion L V S.toStructure)
        := by
  rfl

/-- Base-relation evaluation of `S.toGraphConfiguration` equals `S.relEval R xs`. -/
@[simp, grind =] theorem eval_toGraphConfiguration_base (S : StructureSpace L V) {n : ℕ}
    (R : L.Relations n) (xs : Fin n → V) :
    S.toGraphConfiguration.eval
      (RelationalConfiguration.atom (L := L.graphLanguage) (GraphRelation.base R) xs) =
      S.relEval R xs := by
  classical
  let _ : L.Structure V := S.toStructure
  let _ : L.graphLanguage.Structure V := graphExpansion L V
  rw [toGraphConfiguration_def, RelationalConfiguration.eval_ofStructure,
    graphExpansion_relMap_base, toStructure_relMap, Bool.decide_eq_true]

/-- Function-graph evaluation of `S.toGraphConfiguration` decides `S.funEval f (Fin.init xs) =
xs (Fin.last k)`. -/
@[simp, grind =] theorem eval_toGraphConfiguration_graph (S : StructureSpace L V) {k : ℕ}
    (f : L.Functions k) (xs : Fin (k + 1) → V) :
    S.toGraphConfiguration.eval
      (RelationalConfiguration.atom (L := L.graphLanguage) (GraphRelation.graph f) xs) =
        @decide (S.funEval f (Fin.init xs) = xs (Fin.last k)) (Classical.propDecidable _) := by
  classical
  let _ : L.Structure V := S.toStructure
  let _ : L.graphLanguage.Structure V := graphExpansion L V
  rw [toGraphConfiguration_def, RelationalConfiguration.eval_ofStructure]
  exact Bool.eq_iff_iff.mpr (by simp)

/-- Decoding `S.toGraphConfiguration` recovers `graphExpansion L V` on `S.toStructure`. -/
@[simp] theorem toStructure_toGraphConfiguration (S : StructureSpace L V) :
    S.toGraphConfiguration.toStructure = @graphExpansion L V S.toStructure :=
  RelationalConfiguration.toStructure_ofStructure (@graphExpansion L V S.toStructure)

/-- Bridge to `L.GraphExpanded V` via `L.ofGraphExpanded.encodeVia`. -/
theorem toGraphConfiguration_eq_encodeVia_ofGraphExpanded (S : StructureSpace L V) :
    S.toGraphConfiguration =
      @Equiv.encodeVia L.graphLanguage (L.GraphExpanded V) V
        (@instStructureGraphExpanded L V S.toStructure) L.ofGraphExpanded := by
  classical
  let _ : L.Structure V := S.toStructure
  ext a; induction a using RelationalConfiguration.Atom.induction_atom with
  | h rel xs =>
    cases rel with
    | base R =>
      rw [eval_toGraphConfiguration_base, Equiv.eval_encodeVia]
      simp only [ofGraphExpanded_symm, relMap_graphExpanded_base, toStructure_relMap,
        Bool.decide_eq_true]; rfl
    | graph f =>
      rw [eval_toGraphConfiguration_graph, Equiv.eval_encodeVia]
      simp only [ofGraphExpanded_symm, relMap_graphExpanded_graph, toStructure_funMap]; rfl

/-- Over a discrete topological carrier `V`, `toGraphConfiguration` is continuous. -/
@[fun_prop] theorem continuous_toGraphConfiguration [TopologicalSpace V] [DiscreteTopology V] :
    Continuous (toGraphConfiguration (L := L) (V := V)) := by
  refine RelationalConfiguration.continuous_iff.mpr fun a ↦ ?_
  induction a using RelationalConfiguration.Atom.induction_atom with
  | h rel xs =>
    cases rel with
    | base R => simp_rw [eval_toGraphConfiguration_base]; exact continuous_relEval R xs
    | @graph k f =>
      simp_rw [eval_toGraphConfiguration_graph]
      exact (continuous_of_discreteTopology
        (f := fun v : V ↦ @decide (v = xs (Fin.last k)) (Classical.propDecidable _))).comp
        (continuous_funEval f (Fin.init xs))

/-- Over a discrete measurable carrier `V`, `toGraphConfiguration` is measurable. -/
@[fun_prop] theorem measurable_toGraphConfiguration [MeasurableSpace V]
    [DiscreteMeasurableSpace V] : Measurable (toGraphConfiguration (L := L) (V := V)) := by
  refine RelationalConfiguration.measurable_iff.mpr fun a ↦ ?_
  induction a using RelationalConfiguration.Atom.induction_atom with
  | h rel xs =>
    cases rel with
    | base R => simp_rw [eval_toGraphConfiguration_base]; exact measurable_relEval R xs
    | @graph k f =>
      simp_rw [eval_toGraphConfiguration_graph]
      exact (Measurable.of_discrete
        (f := fun v : V ↦ @decide (v = xs (Fin.last k)) (Classical.propDecidable _))).comp
        (measurable_funEval f (Fin.init xs))

/-- `toGraphConfiguration` is injective on every carrier `V` (including empty carriers). -/
theorem toGraphConfiguration_injective :
    Function.Injective (toGraphConfiguration (L := L) (V := V)) := by
  classical
  intro S T hST; ext n s x
  · have h := congrArg (fun c ↦ c.eval
        (RelationalConfiguration.atom (L := L.graphLanguage) (GraphRelation.base s) x)) hST
    simpa only [eval_toGraphConfiguration_base] using h
  · let y : V := S.funEval s x
    have h := congrArg (fun c ↦ c.eval
        (RelationalConfiguration.atom (L := L.graphLanguage)
          (GraphRelation.graph s) (Fin.snoc x y))) hST
    simp only [eval_toGraphConfiguration_graph, Fin.init_snoc, Fin.snoc_last] at h
    have hT : decide (T.funEval s x = y) = true := by
      convert h.symm using 2; exact (decide_eq_true (rfl : y = y)).symm
    exact (decide_eq_true_eq.mp hT).symm

/-- `toGraphConfiguration` is `Equiv.Perm V`-equivariant for the logic action. -/
@[simp, grind =] theorem toGraphConfiguration_smul (g : Equiv.Perm V) (S : StructureSpace L V) :
    (g • S).toGraphConfiguration = g • S.toGraphConfiguration := by
  classical
  ext a; induction a using RelationalConfiguration.Atom.induction_atom with
  | h rel xs =>
    rw [RelationalConfiguration.eval_perm_smul, RelationalConfiguration.Atom.map_atom]
    cases rel with
    | base R => simp
    | @graph k f =>
      rw [eval_toGraphConfiguration_graph, eval_toGraphConfiguration_graph, Bool.eq_iff_iff,
        decide_eq_true_eq, decide_eq_true_eq, funEval_smul]
      have hinit : Fin.init (g.symm ∘ xs) = g.symm ∘ Fin.init xs := rfl
      rw [hinit]
      exact ⟨fun h ↦ (g.symm_apply_eq.mpr h.symm).symm, fun h ↦ by
        have hg := congrArg (⇑g) h; simpa only [Function.comp_apply, g.apply_symm_apply] using hg⟩

/-- Configurations in `RelationalConfiguration L.graphLanguage V` where every function-graph
relation `GraphRelation.graph f` assigns a unique output `y : V` to each `x : Fin n → V`. -/
@[expose] def funcGraphSet (L : Language.{u, v}) (V : Type w) :
    Set (RelationalConfiguration L.graphLanguage V) :=
  {c | ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → V),
    ∃! y : V, c.eval
      (RelationalConfiguration.atom (L := L.graphLanguage) (GraphRelation.graph f) (Fin.snoc x y)) =
        true}

/-- Unfolding identity for `StructureSpace.funcGraphSet`. -/
theorem funcGraphSet_def (L : Language.{u, v}) (V : Type w) :
    funcGraphSet L V =
      {c | ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → V),
        ∃! y : V, c.eval
          (RelationalConfiguration.atom (L := L.graphLanguage)
            (GraphRelation.graph f) (Fin.snoc x y)) = true} := rfl

/-- Membership characterization for `funcGraphSet L V`. -/
@[grind =] theorem mem_funcGraphSet_iff {c : RelationalConfiguration L.graphLanguage V} :
    c ∈ funcGraphSet L V ↔
      ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → V),
        ∃! y : V, c.eval
          (RelationalConfiguration.atom (L := L.graphLanguage)
            (GraphRelation.graph f) (Fin.snoc x y)) = true := Iff.rfl

/-- Every `S.toGraphConfiguration` lies in `funcGraphSet L V`. -/
theorem toGraphConfiguration_mem_funcGraphSet (S : StructureSpace L V) :
    S.toGraphConfiguration ∈ funcGraphSet L V := by
  classical
  intro n f x
  refine ⟨S.funEval f x, by simp [Fin.init_snoc], fun y hy ↦ ?_⟩
  dsimp only at hy
  rw [eval_toGraphConfiguration_graph, Fin.init_snoc, Fin.snoc_last, decide_eq_true_eq] at hy
  exact hy.symm

/-- Reconstruct an element of `StructureSpace L V` from `c : funcGraphSet L V` on any carrier. -/
noncomputable def ofFuncGraphSet (c : funcGraphSet L V) : StructureSpace L V :=
  @ofStructure L V
    { funMap := fun f x ↦ Classical.choose (c.property f x).exists
      RelMap := fun R x ↦
        c.val.eval (RelationalConfiguration.atom (L := L.graphLanguage) (GraphRelation.base R) x) =
          true }

/-- Relational evaluation of `ofFuncGraphSet c` reads `GraphRelation.base R` in `c`. -/
@[simp, grind =] theorem relEval_ofFuncGraphSet (c : funcGraphSet L V) {n : ℕ}
    (R : L.Relations n) (x : Fin n → V) :
    (ofFuncGraphSet c).relEval R x =
      c.val.eval (RelationalConfiguration.atom (L :=
          L.graphLanguage) (GraphRelation.base R) x) := by
  classical
  let _ : L.Structure V :=
    { funMap := fun f x ↦ Classical.choose (c.property f x).exists
      RelMap := fun R x ↦
        c.val.eval (RelationalConfiguration.atom (L := L.graphLanguage) (GraphRelation.base R) x) =
          true }
  change (ofStructure L V).relEval R x = _; rw [relEval_ofStructure]; exact Bool.decide_eq_true

/-- `(ofFuncGraphSet c).funEval f x = y` iff the graph atom `G_f(x, y)` holds in `c`. -/
theorem funEval_ofFuncGraphSet_eq_iff (c : funcGraphSet L V) {n : ℕ}
    (f : L.Functions n) (x : Fin n → V) (y : V) :
    (ofFuncGraphSet c).funEval f x = y ↔
      c.val.eval (RelationalConfiguration.atom (L := L.graphLanguage)
        (GraphRelation.graph f) (Fin.snoc x y)) = true := by
  change Classical.choose (c.property f x).exists = y ↔ _
  have hspec := Classical.choose_spec (c.property f x).exists
  exact ⟨fun h ↦ h ▸ hspec, fun hy ↦ (c.property f x).unique hspec hy⟩

/-- Encoding `ofFuncGraphSet c` back into `L.graphLanguage` recovers `c.1`. -/
@[simp, grind =] theorem toGraphConfiguration_ofFuncGraphSet (c : funcGraphSet L V) :
    (ofFuncGraphSet c).toGraphConfiguration = c.val := by
  classical ext a; induction a using RelationalConfiguration.Atom.induction_atom with
  | h rel xs =>
    cases rel with
    | base R => simp
    | @graph k f =>
      rw [eval_toGraphConfiguration_graph, Bool.eq_iff_iff, decide_eq_true_eq,
        funEval_ofFuncGraphSet_eq_iff, Fin.snoc_init_self]

/-- Reconstructing from `S.toGraphConfiguration` recovers `S`. -/
@[simp, grind =] theorem ofFuncGraphSet_toGraphConfiguration (S : StructureSpace L V) :
    ofFuncGraphSet ⟨S.toGraphConfiguration, toGraphConfiguration_mem_funcGraphSet S⟩ = S :=
  toGraphConfiguration_injective (toGraphConfiguration_ofFuncGraphSet _)

/-- The exact image of `toGraphConfiguration` is `funcGraphSet L V` on every carrier `V`. -/
@[simp] theorem range_toGraphConfiguration :
    Set.range (toGraphConfiguration (L := L) (V := V)) = funcGraphSet L V := by
  ext c; exact ⟨fun ⟨S, hS⟩ ↦ hS ▸ toGraphConfiguration_mem_funcGraphSet S,
    fun hc ↦ ⟨ofFuncGraphSet ⟨c, hc⟩, toGraphConfiguration_ofFuncGraphSet ⟨c, hc⟩⟩⟩

private theorem funcGraphSet_eq_iInter_totality_functionality :
    funcGraphSet L V =
      (⋂ a : FuncAtom L V, ⋃ y : V,
        {c | c.eval (RelationalConfiguration.atom (L := L.graphLanguage)
          (GraphRelation.graph a.2.1) (Fin.snoc a.2.2 y)) = true}) ∩
      (⋂ (a : FuncAtom L V) (y : V) (z : V),
        {c | c.eval (RelationalConfiguration.atom (L := L.graphLanguage)
          (GraphRelation.graph a.2.1) (Fin.snoc a.2.2 y)) = true →
          c.eval (RelationalConfiguration.atom (L := L.graphLanguage)
            (GraphRelation.graph a.2.1) (Fin.snoc a.2.2 z)) = true → y = z}) := by
  ext c; simp only [mem_funcGraphSet_iff, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
  refine ⟨fun hc ↦ ⟨fun a ↦ (hc a.2.1 a.2.2).exists,
      fun a y z hy hz ↦ (hc a.2.1 a.2.2).unique hy hz⟩,
    fun ⟨htot, hfun⟩ {n} f x ↦ ?_⟩
  obtain ⟨y, hy⟩ := htot (FuncAtom.mkAtom f x)
  exact ⟨y, hy, fun z hz ↦ hfun (FuncAtom.mkAtom f x) z y hz hy⟩

private theorem functionality_clause_eq_union_of_ne (a : FuncAtom L V) {y z : V} (hyz : y ≠ z) :
    {c : RelationalConfiguration L.graphLanguage V |
      c.eval (RelationalConfiguration.atom (L := L.graphLanguage)
        (GraphRelation.graph a.2.1) (Fin.snoc a.2.2 y)) = true →
      c.eval (RelationalConfiguration.atom (L := L.graphLanguage)
        (GraphRelation.graph a.2.1) (Fin.snoc a.2.2 z)) = true → y = z} =
      {c | c.eval (RelationalConfiguration.atom (L := L.graphLanguage)
        (GraphRelation.graph a.2.1) (Fin.snoc a.2.2 y)) = false} ∪
      {c | c.eval (RelationalConfiguration.atom (L := L.graphLanguage)
        (GraphRelation.graph a.2.1) (Fin.snoc a.2.2 z)) = false} := by
  ext c; simp only [mem_ofPred_eq, mem_union]
  cases c.eval (RelationalConfiguration.atom (L := L.graphLanguage)
    (GraphRelation.graph a.2.1) (Fin.snoc a.2.2 y)) <;>
  cases c.eval (RelationalConfiguration.atom (L := L.graphLanguage)
    (GraphRelation.graph a.2.1) (Fin.snoc a.2.2 z)) <;> simp [hyz]

/-- Over a countable carrier and countable function symbols, `funcGraphSet L V` is `G_δ`. -/
theorem isGδ_funcGraphSet [Countable V] [∀ n, Countable (L.Functions n)] :
    IsGδ (funcGraphSet L V) := by
  rw [funcGraphSet_eq_iInter_totality_functionality]
  refine IsGδ.inter
    (.iInter_of_isOpen fun _ ↦ isOpen_iUnion fun _ ↦
      (RelationalConfiguration.isClopen_setOf_eval _ true).isOpen)
    (.iInter fun a ↦ .iInter fun y ↦ .iInter_of_isOpen fun z ↦ ?_)
  classical by_cases hyz : y = z
  · convert isOpen_univ using 1; ext c; simp [hyz]
  · rw [functionality_clause_eq_union_of_ne a hyz]
    exact ((RelationalConfiguration.isClopen_setOf_eval _ false).union
      (RelationalConfiguration.isClopen_setOf_eval _ false)).isOpen

/-- Over a countable carrier and countable function symbols, `funcGraphSet L V` is Borel. -/
theorem measurableSet_funcGraphSet [Countable V] [∀ n, Countable (L.Functions n)] :
    MeasurableSet (funcGraphSet L V) := by
  rw [funcGraphSet_eq_iInter_totality_functionality]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      RelationalConfiguration.measurableSet_setOf_eval _ true)
    (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun y ↦ MeasurableSet.iInter fun z ↦ ?_)
  classical by_cases hyz : y = z
  · convert MeasurableSet.univ using 1; ext c; simp [hyz]
  · rw [functionality_clause_eq_union_of_ne a hyz]
    exact (RelationalConfiguration.measurableSet_setOf_eval _ false).union
      (RelationalConfiguration.measurableSet_setOf_eval _ false)

/-- Over a discrete carrier `V`, `toGraphConfiguration` restricts to a homeomorphism onto
`funcGraphSet L V`. -/
noncomputable def homeomorphFuncGraphSet [TopologicalSpace V] [DiscreteTopology V] :
    StructureSpace L V ≃ₜ funcGraphSet L V where
  toFun S := ⟨S.toGraphConfiguration, toGraphConfiguration_mem_funcGraphSet S⟩
  invFun := ofFuncGraphSet
  left_inv := ofFuncGraphSet_toGraphConfiguration
  right_inv c := Subtype.ext (toGraphConfiguration_ofFuncGraphSet c)
  continuous_toFun := continuous_toGraphConfiguration.subtype_mk _
  continuous_invFun := continuous_iff.mpr
    ⟨fun R x ↦ by
        simp_rw [relEval_ofFuncGraphSet]
        exact (RelationalConfiguration.continuous_eval _).comp continuous_subtypeVal,
      fun f x ↦ continuous_discrete_rng.mpr fun y ↦ by
        have hpre : (fun c : funcGraphSet L V ↦ (ofFuncGraphSet c).funEval f x) ⁻¹' {y} =
            Subtype.val ⁻¹' {d : RelationalConfiguration L.graphLanguage V |
              d.eval (RelationalConfiguration.atom (L := L.graphLanguage)
                (GraphRelation.graph f) (Fin.snoc x y)) = true} := by
          ext c
          simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, funEval_ofFuncGraphSet_eq_iff]
        rw [hpre]
        exact (RelationalConfiguration.isClopen_setOf_eval _ true).isOpen.preimage
          continuous_subtypeVal⟩

/-- Coercing `homeomorphFuncGraphSet S` gives `S.toGraphConfiguration`. -/
@[simp, grind =] theorem coe_homeomorphFuncGraphSet_apply [TopologicalSpace V]
    [DiscreteTopology V] (S : StructureSpace L V) :
    (homeomorphFuncGraphSet S : RelationalConfiguration L.graphLanguage V) =
      S.toGraphConfiguration := by rfl

/-- Over a countable discrete measurable carrier `V`, `toGraphConfiguration` restricts to a
measurable equivalence onto `funcGraphSet L V`. -/
noncomputable def measurableEquivFuncGraphSet [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] : StructureSpace L V ≃ᵐ funcGraphSet L V where
  toFun S := ⟨S.toGraphConfiguration, toGraphConfiguration_mem_funcGraphSet S⟩
  invFun := ofFuncGraphSet
  left_inv := ofFuncGraphSet_toGraphConfiguration
  right_inv c := Subtype.ext (toGraphConfiguration_ofFuncGraphSet c)
  measurable_toFun := measurable_toGraphConfiguration.subtype_mk
  measurable_invFun := measurable_iff.mpr
    ⟨fun R x ↦ by
        dsimp only [Equiv.symm_mk, Equiv.coe_fn_mk]
        simp_rw [relEval_ofFuncGraphSet]
        exact (RelationalConfiguration.measurable_eval _).comp measurable_subtypeVal,
      fun f x s _ ↦ by
        dsimp only [Equiv.symm_mk, Equiv.coe_fn_mk]
        have hs : (fun c : funcGraphSet L V ↦ (ofFuncGraphSet c).funEval f x) ⁻¹' s =
            ⋃ y : s, Subtype.val ⁻¹' {d : RelationalConfiguration L.graphLanguage V |
              d.eval (RelationalConfiguration.atom (L := L.graphLanguage)
                (GraphRelation.graph f) (Fin.snoc x y.val)) = true} := by
          ext c
          simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, Subtype.exists,
            ← funEval_ofFuncGraphSet_eq_iff]
          exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, ha, heq⟩ ↦ heq ▸ ha⟩
        rw [hs]
        exact MeasurableSet.iUnion fun y ↦
          (RelationalConfiguration.measurableSet_setOf_eval _ true).preimage
            measurable_subtypeVal⟩

/-- Coercing `measurableEquivFuncGraphSet S` gives `S.toGraphConfiguration`. -/
@[simp, grind =] theorem coe_measurableEquivFuncGraphSet_apply [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (S : StructureSpace L V) :
    (measurableEquivFuncGraphSet S : RelationalConfiguration L.graphLanguage V) =
      S.toGraphConfiguration := by rfl

/-- Two structures in `StructureSpace L V` are isomorphic iff their graph configurations are. -/
theorem isoSetoid_iff_toGraphConfiguration {S T : StructureSpace L V} :
    isoSetoid L V S T ↔
      RelationalConfiguration.isoSetoid L.graphLanguage V
        S.toGraphConfiguration T.toGraphConfiguration := by
  rw [isoSetoid_iff_exists_perm_smul_eq,
    RelationalConfiguration.isoSetoid_iff_exists_perm_smul_eq]
  exact exists_congr fun g ↦ by
    rw [← toGraphConfiguration_smul, toGraphConfiguration_injective.eq_iff]

/-- Preimage of the `Equiv.Perm V`-orbit of `S.toGraphConfiguration` equals `S.isoClass`. -/
@[simp] theorem preimage_toGraphConfiguration_orbit (S : StructureSpace L V) :
    toGraphConfiguration ⁻¹' MulAction.orbit (Equiv.Perm V) S.toGraphConfiguration =
      S.isoClass := by
  ext T; simp only [mem_preimage, MulAction.mem_orbit_iff, ← toGraphConfiguration_smul,
    toGraphConfiguration_injective.eq_iff, isoClass_eq_orbit]

/-- **Borelness of individual isomorphism classes.** Over a countable discrete measurable carrier
in a countable first-order vocabulary, every `S.isoClass` in `StructureSpace L V` is Borel. -/
theorem measurableSet_isoClass [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
    [∀ n, Countable (L.Relations n)] [∀ n, Countable (L.Functions n)]
    (S : StructureSpace L V) : MeasurableSet S.isoClass := by
  have _ : ∀ n, Countable (L.graphLanguage.Relations n) := fun n ↦
    (Function.Injective.countable
      (f := fun R : L.graphLanguage.Relations n ↦ (⟨n, R⟩ : Σ k, L.graphLanguage.Relations k))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  rw [← preimage_toGraphConfiguration_orbit]
  exact (PaperLib.RelationalConfiguration.measurableSet_orbit_perm S.toGraphConfiguration).preimage
    measurable_toGraphConfiguration

/-- Every individual `Equiv.Perm V`-orbit in `StructureSpace L V` is Borel measurable. -/
theorem measurableSet_orbit_perm [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
    [∀ n, Countable (L.Relations n)] [∀ n, Countable (L.Functions n)]
    (S : StructureSpace L V) : MeasurableSet (MulAction.orbit (Equiv.Perm V) S) := by
  rw [← isoClass_eq_orbit]; exact measurableSet_isoClass S

/-- **Analyticity of the isomorphism relation.** Over a countable discrete Polish carrier in a
countable vocabulary, `{(S, T) | isoSetoid L V S T}` is an analytic subset of the product
`StructureSpace L V × StructureSpace L V`. -/
theorem analyticSet_setOf_isoSetoid [TopologicalSpace V] [DiscreteTopology V] [PolishSpace V]
    [Countable V] [∀ n, Countable (L.Relations n)] [∀ n, Countable (L.Functions n)] :
    MeasureTheory.AnalyticSet
      {p : StructureSpace L V × StructureSpace L V | isoSetoid L V p.1 p.2} := by
  let f : Equiv.Perm V × StructureSpace L V → StructureSpace L V × StructureSpace L V :=
    fun q ↦ (q.2, q.1 • q.2)
  have hf : Continuous f :=
    continuous_snd.prodMk (continuous_smul (M := Equiv.Perm V) (X := StructureSpace L V))
  have hrange : Set.range f =
      {p : StructureSpace L V × StructureSpace L V | isoSetoid L V p.1 p.2} := by
    ext ⟨S, T⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq, isoSetoid_iff_exists_perm_smul_eq]
    refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨(g, S), Prod.ext rfl hg⟩⟩
    rintro ⟨⟨g, S'⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨g, rfl⟩
  rw [← hrange]
  exact MeasureTheory.analyticSet_range_of_polishSpace hf

end GraphEmbedding

end StructureSpace

/-! ### Section 6: Concrete benchmark on `ℕ` in a unary-function language -/

section UnaryFuncBenchmark

/-- Algebraic first-order language with a single unary function symbol and no relation symbols. -/
@[expose] def unaryFuncLanguage : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

/-- The unique unary function symbol of `unaryFuncLanguage`. -/
@[expose] def unaryFuncSym : unaryFuncLanguage.Functions 1 := ()

/-- `unaryFuncLanguage` has countably many relation symbols of each arity. -/
@[expose] instance instCountableRelationsUnaryFuncLanguage (n : ℕ) :
    Countable (unaryFuncLanguage.Relations n) := inferInstanceAs (Countable Empty)

/-- `unaryFuncLanguage` has countably many function symbols of each arity. -/
@[expose] instance instCountableFunctionsUnaryFuncLanguage (n : ℕ) :
    Countable (unaryFuncLanguage.Functions n) := by
  cases n with
  | zero => exact inferInstanceAs (Countable Empty)
  | succ k =>
    cases k with
    | zero => exact inferInstanceAs (Countable Unit)
    | succ _ => exact inferInstanceAs (Countable Empty)

/-- `unaryFuncLanguage` is non-relational (`unaryFuncSym : unaryFuncLanguage.Functions 1`). -/
theorem not_isRelational_unaryFuncLanguage : ¬ unaryFuncLanguage.IsRelational :=
  fun h ↦ (h 1).false unaryFuncSym

/-- Point of `StructureSpace unaryFuncLanguage ℕ` interpreting `unaryFuncSym` as `k ↦ k`. -/
def unaryIdSpace : StructureSpace unaryFuncLanguage ℕ :=
  StructureSpace.mkSpace (RelationalConfiguration.mk fun a ↦ Empty.elim a.2.1)
    fun a ↦ match a with | ⟨1, (), x⟩ => x 0

/-- Evaluating `unaryFuncSym` in `unaryIdSpace` at `x` returns `x 0`. -/
@[simp, grind =] theorem funEval_unaryIdSpace (x : Fin 1 → ℕ) :
    unaryIdSpace.funEval unaryFuncSym x = x 0 := by rfl

/-- Point of `StructureSpace unaryFuncLanguage ℕ` interpreting `unaryFuncSym` as `k ↦ k + 1`. -/
def unarySuccSpace : StructureSpace unaryFuncLanguage ℕ :=
  StructureSpace.mkSpace (RelationalConfiguration.mk fun a ↦ Empty.elim a.2.1)
    fun a ↦ match a with | ⟨1, (), x⟩ => x 0 + 1

/-- Evaluating `unaryFuncSym` in `unarySuccSpace` at `x` returns `x 0 + 1`. -/
@[simp, grind =] theorem funEval_unarySuccSpace (x : Fin 1 → ℕ) :
    unarySuccSpace.funEval unaryFuncSym x = x 0 + 1 := by rfl

/-- `unaryIdSpace` and `unarySuccSpace` are non-isomorphic (`0` is fixed vs. fixed-point-free). -/
theorem not_isoSetoid_unaryIdSpace_unarySuccSpace :
    ¬ StructureSpace.isoSetoid unaryFuncLanguage ℕ unaryIdSpace unarySuccSpace := by
  rintro ⟨e⟩
  have h := @Language.Equiv.map_fun unaryFuncLanguage ℕ ℕ
    unaryIdSpace.toStructure unarySuccSpace.toStructure e 1 unaryFuncSym (fun _ ↦ 0)
  simp only [StructureSpace.toStructure_funMap, funEval_unaryIdSpace, Function.comp_apply,
    funEval_unarySuccSpace] at h
  omega

/-- `unaryIdSpace` and `unarySuccSpace` determine distinct, disjoint Borel isomorphism classes in
the Polish space `StructureSpace unaryFuncLanguage ℕ`. -/
theorem unaryIdSpace_isoClass_ne_unarySuccSpace_isoClass :
    PolishSpace (StructureSpace unaryFuncLanguage ℕ) ∧
      BorelSpace (StructureSpace unaryFuncLanguage ℕ) ∧
      MeasurableSet unaryIdSpace.isoClass ∧
      MeasurableSet unarySuccSpace.isoClass ∧
      Disjoint unaryIdSpace.isoClass unarySuccSpace.isoClass ∧
      unaryIdSpace.isoClass ≠ unarySuccSpace.isoClass := by
  refine ⟨inferInstance, inferInstance, StructureSpace.measurableSet_isoClass unaryIdSpace,
    StructureSpace.measurableSet_isoClass unarySuccSpace, Set.disjoint_left.mpr fun T h₁ h₂ ↦ ?_,
    fun heq ↦ not_isoSetoid_unaryIdSpace_unarySuccSpace
      (StructureSpace.isoClass_eq_isoClass_iff.mp heq)⟩
  rw [StructureSpace.mem_isoClass_iff, ← StructureSpace.isoSetoid_apply] at h₁ h₂
  exact not_isoSetoid_unaryIdSpace_unarySuccSpace
    ((StructureSpace.isoSetoid unaryFuncLanguage ℕ).trans
      ((StructureSpace.isoSetoid unaryFuncLanguage ℕ).symm h₁) h₂)

end UnaryFuncBenchmark

end PaperLib.FirstOrder.Language
