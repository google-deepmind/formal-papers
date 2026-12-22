module

public import Mathlib.ModelTheory.Semantics
public import TauCeti.ModelTheory.Infinitary.GraphTranslation.Language
public import TauCeti.SetTheory.Descriptive.BorelReducibility
public import TauCeti.Topology.MetricSpace.Polish.GDelta
public import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Polish Coding Spaces of Countable Structures and Borel Completeness

This module develops Polish and standard Borel coding spaces of first-order structures over
arbitrary single-sorted signatures `L : FirstOrder.Language.{u, v}` (carrying function symbols,
constants as `0`-ary function symbols, and relation symbols of all arities) together with the
foundational theory of Friedman–Stanley Borel completeness for structure classes and equivalence
relations.

`PaperLib.FirstOrder.Language.StructureCode L V` pairs a function-interpretation table `funCode`
with a Boolean relation-truth table `relCode`, carrying automatic `TopologicalSpace`,
`MeasurableSpace`, `SecondCountableTopology`, `PolishSpace`, `BorelSpace`, and
`StandardBorelSpace` instances on countable carriers such as `ℕ`. Permutations `Equiv.Perm V` act
continuously and measurably by relabelling, with orbit relation equal to
`PaperLib.FirstOrder.Language.structureCodeIsoSetoid L V`.

Building on `Setoid.BorelReducible` and `Setoid.BorelBireducible`, we define structure-class
universality `PaperLib.Setoid.IsBorelCompleteForStructures`, Borel-complete structure classes
`PaperLib.FirstOrder.Language.IsBorelCompleteClass`, and Borel-complete equivalence relations
`PaperLib.Setoid.IsBorelComplete`, proving full-space, relational, and universe-polymorphic
reduction characterizations, mutual Borel bireducibility, upward transfer, and the continuum lower
bound on quotient cardinalities.

## Main definitions

- `PaperLib.FirstOrder.Language.StructureCode`,
  `PaperLib.FirstOrder.Language.StructureCode.toStructure`,
  `PaperLib.FirstOrder.Language.StructureCode.ofStructure`,
  `PaperLib.FirstOrder.Language.StructureCode.equivStructure`,
  `PaperLib.Equiv.encodeStructureCode`.
- `PaperLib.FirstOrder.Language.structureCodeIsoSetoid`,
  `PaperLib.FirstOrder.Language.classIsoSetoid`,
  `PaperLib.FirstOrder.Language.IsIsoInvariantSet`,
  `PaperLib.FirstOrder.Language.LEquiv.onStructureCode`,
  `PaperLib.FirstOrder.Language.StructureCode.toGraphLanguage`.
- `PaperLib.Setoid.IsBorelCompleteForStructures`,
  `PaperLib.FirstOrder.Language.IsBorelCompleteClass`,
  `PaperLib.Setoid.IsBorelComplete`.

## Main results

- `PaperLib.FirstOrder.Language.structureCodeIsoSetoid_eq_orbitRel`,
  `PaperLib.FirstOrder.Language.borelReducible_structureCodeIsoSetoid_graphLanguage`,
  `PaperLib.FirstOrder.Language.polishSpace_subtype_of_isGδ`.
- `PaperLib.Setoid.isBorelCompleteForStructures_iff_univ`,
  `PaperLib.Setoid.isBorelCompleteForStructures_iff_relational`,
  `PaperLib.Setoid.IsBorelCompleteForStructures.borelReducible_classIsoSetoid`.
- `PaperLib.FirstOrder.Language.IsBorelCompleteClass.borelBireducible`,
  `PaperLib.FirstOrder.Language.IsBorelCompleteClass.of_borelReducible`,
  `PaperLib.FirstOrder.Language.isBorelComplete_classIsoSetoid_iff`.
- `PaperLib.Setoid.IsBorelCompleteForStructures.continuum_le_mk_quotient`,
  `PaperLib.Setoid.not_isBorelCompleteForStructures_bot_nat`,
  `PaperLib.Setoid.not_isBorelComplete_bot_nat`.

## References

- Harvey Friedman and Lee Stanley, *A Borel reductibility theory for classes of countable
  structures*, Journal of Symbolic Logic 54 (1989), no. 3, 894–914 (DOI: `10.2307/2274750`).
- Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995 (DOI: `10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`).
- Howard Becker and Alexander S. Kechris, *The Descriptive Set Theory of Polish Group Actions*,
  Cambridge University Press, 1996 (DOI: `10.1017/cbo9780511735264`).
- Su Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, 2008
  (DOI: `10.1201/9781584887942`).
* Su Gao, Feng Li, *On the Isomorphism Relation for Omnigenous Locally Finite Groups*,
  arXiv:2507.03907 (2025) (source licensed under CC BY 4.0).
-/

public section

open Cardinal Function MeasureTheory Set TopologicalSpace

universe u v u' v' w w'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-- Coding space $X_{\mathcal{L}}(V)$ of `L`-structures on carrier `V`, pairing function tables
`funCode` (with `0`-ary functions encoding constants) and Boolean relation tables `relCode`. -/
structure StructureCode (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Table of `n`-ary function interpretations `(Fin n → V) → V`. -/
  funCode : ∀ n : ℕ, L.Functions n → (Fin n → V) → V
  /-- Table of `n`-ary relation truth values `(Fin n → V) → Bool`. -/
  relCode : ∀ n : ℕ, L.Relations n → (Fin n → V) → Bool

namespace StructureCode

section TopologyAndMeasurability

variable {L : Language.{u, v}} {V : Type w}

/-- Two structure codes coincide iff they agree at every function and relation coordinate. -/
@[ext]
theorem ext {x y : StructureCode L V}
    (hfun : ∀ n (f : L.Functions n) (a : Fin n → V), x.funCode n f a = y.funCode n f a)
    (hrel : ∀ n (R : L.Relations n) (a : Fin n → V), x.relCode n R a = y.relCode n R a) :
    x = y := by
  cases x; cases y; congr
  · funext n f a; exact hfun n f a
  · funext n R a; exact hrel n R a

/-- Canonical uncurried equivalence with flat function-atom and relation-atom tables. -/
@[expose] def equivRawProd :
    StructureCode L V ≃
      ((Σ n : ℕ, L.Functions n × (Fin n → V)) → V) ×
        ((Σ n : ℕ, L.Relations n × (Fin n → V)) → Bool) where
  toFun x := (fun p ↦ x.funCode p.1 p.2.1 p.2.2, fun q ↦ x.relCode q.1 q.2.1 q.2.2)
  invFun p := ⟨fun n f a ↦ p.1 ⟨n, f, a⟩, fun n R a ↦ p.2 ⟨n, R, a⟩⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

/-- Product topology on `StructureCode L V` across all function and relation coordinates. -/
instance instTopologicalSpace [TopologicalSpace V] : TopologicalSpace (StructureCode L V) :=
  TopologicalSpace.induced equivRawProd inferInstance

/-- Product measurable space on `StructureCode L V` across all function and relation coordinates. -/
instance instMeasurableSpace [MeasurableSpace V] : MeasurableSpace (StructureCode L V) :=
  MeasurableSpace.comap equivRawProd inferInstance

/-- Evaluating a single function coordinate `(n, f, a)` on `StructureCode L V` is continuous. -/
@[fun_prop] theorem continuous_funCode_apply [TopologicalSpace V] (n : ℕ) (f : L.Functions n)
    (a : Fin n → V) : Continuous fun x : StructureCode L V ↦ x.funCode n f a :=
  ((continuous_apply (⟨n, f, a⟩ : Σ k : ℕ, L.Functions k × (Fin k → V))).comp continuous_fst).comp
    (continuous_induced_dom (f := equivRawProd (L := L) (V := V)))

/-- Evaluating a single relation coordinate `(n, R, a)` on `StructureCode L V` is continuous. -/
@[fun_prop] theorem continuous_relCode_apply [TopologicalSpace V] (n : ℕ) (R : L.Relations n)
    (a : Fin n → V) : Continuous fun x : StructureCode L V ↦ x.relCode n R a :=
  ((continuous_apply (⟨n, R, a⟩ : Σ k : ℕ, L.Relations k × (Fin k → V))).comp continuous_snd).comp
    (continuous_induced_dom (f := equivRawProd (L := L) (V := V)))

/-- A map into `StructureCode L V` is continuous iff all coordinate evaluations are continuous. -/
theorem continuous_iff [TopologicalSpace V] {Z : Type*} [TopologicalSpace Z]
    {g : Z → StructureCode L V} :
    Continuous g ↔
      (∀ n (f : L.Functions n) (a : Fin n → V), Continuous fun z ↦ (g z).funCode n f a) ∧
        (∀ n (R : L.Relations n) (a : Fin n → V), Continuous fun z ↦ (g z).relCode n R a) :=
  ⟨fun hg ↦ ⟨fun n f a ↦ (continuous_funCode_apply n f a).comp hg,
      fun n R a ↦ (continuous_relCode_apply n R a).comp hg⟩,
    fun ⟨hfun, hrel⟩ ↦ continuous_induced_rng.2 <|
      Continuous.prodMk (continuous_pi_iff.2 fun ⟨n, f, a⟩ ↦ hfun n f a)
        (continuous_pi_iff.2 fun ⟨n, R, a⟩ ↦ hrel n R a)⟩

/-- Elementary function-value cylinders in `StructureCode L V` are clopen when `V` is discrete. -/
theorem isClopen_setOf_funCode_eq [TopologicalSpace V] [DiscreteTopology V] (n : ℕ)
    (f : L.Functions n) (a : Fin n → V) (v : V) :
    IsClopen {x : StructureCode L V | x.funCode n f a = v} :=
  (isClopen_discrete {v}).preimage (continuous_funCode_apply n f a)

/-- Elementary relation-truth cylinders in `StructureCode L V` are clopen. -/
theorem isClopen_setOf_relCode_eq [TopologicalSpace V] (n : ℕ) (R : L.Relations n)
    (a : Fin n → V) (b : Bool) :
    IsClopen {x : StructureCode L V | x.relCode n R a = b} :=
  (isClopen_discrete {b}).preimage (continuous_relCode_apply n R a)

/-- Evaluating a single function coordinate `(n, f, a)` on `StructureCode L V` is measurable. -/
@[fun_prop] theorem measurable_funCode_apply [MeasurableSpace V] (n : ℕ) (f : L.Functions n)
    (a : Fin n → V) : Measurable fun x : StructureCode L V ↦ x.funCode n f a :=
  ((measurable_pi_apply (⟨n, f, a⟩ : Σ k : ℕ, L.Functions k × (Fin k → V))).comp
    measurable_fst).comp (comap_measurable (equivRawProd (L := L) (V := V)))

/-- Evaluating a single relation coordinate `(n, R, a)` on `StructureCode L V` is measurable. -/
@[fun_prop] theorem measurable_relCode_apply [MeasurableSpace V] (n : ℕ) (R : L.Relations n)
    (a : Fin n → V) : Measurable fun x : StructureCode L V ↦ x.relCode n R a :=
  ((measurable_pi_apply (⟨n, R, a⟩ : Σ k : ℕ, L.Relations k × (Fin k → V))).comp
    measurable_snd).comp (comap_measurable (equivRawProd (L := L) (V := V)))

/-- A map into `StructureCode L V` is measurable iff all coordinate evaluations are measurable. -/
theorem measurable_iff [MeasurableSpace V] {Z : Type*} [MeasurableSpace Z]
    {g : Z → StructureCode L V} :
    Measurable g ↔
      (∀ n (f : L.Functions n) (a : Fin n → V), Measurable fun z ↦ (g z).funCode n f a) ∧
        (∀ n (R : L.Relations n) (a : Fin n → V), Measurable fun z ↦ (g z).relCode n R a) := by
  refine ⟨fun hg ↦ ⟨fun n f a ↦ (measurable_funCode_apply n f a).comp hg,
    fun n R a ↦ (measurable_relCode_apply n R a).comp hg⟩, fun ⟨hfun, hrel⟩ ↦ ?_⟩
  have hcomp : Measurable ((equivRawProd (L := L) (V := V)) ∘ g) :=
    Measurable.prodMk (measurable_pi_iff.2 fun ⟨n, f, a⟩ ↦ hfun n f a)
      (measurable_pi_iff.2 fun ⟨n, R, a⟩ ↦ hrel n R a)
  rintro s ⟨t, ht, rfl⟩; exact hcomp ht

/-- Second-countability of `StructureCode L V` for countable signatures and countable carriers. -/
instance instSecondCountableTopology [∀ n, Countable (L.Functions n)]
    [∀ n, Countable (L.Relations n)] [Countable V] [TopologicalSpace V]
    [SecondCountableTopology V] : SecondCountableTopology (StructureCode L V) :=
  ((equivRawProd (L := L) (V := V)).toHomeomorphOfIsInducing ⟨rfl⟩).secondCountableTopology

/-- Polish space structure on `StructureCode L V` for countable signatures and countable Polish
carriers (in particular `V = ℕ`). -/
instance instPolishSpace [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    [Countable V] [TopologicalSpace V] [PolishSpace V] : PolishSpace (StructureCode L V) := by
  have : IsCompletelyMetrizableSpace ((Σ n : ℕ, L.Functions n × (Fin n → V)) → V) :=
    IsCompletelyMetrizableSpace.pi_countable
  have : PolishSpace ((Σ n : ℕ, L.Relations n × (Fin n → V)) → Bool) :=
    TauCeti.polishSpace_pi_of_discreteTopology
  have : PolishSpace (((Σ n : ℕ, L.Functions n × (Fin n → V)) → V) ×
      ((Σ n : ℕ, L.Relations n × (Fin n → V)) → Bool)) :=
    { toSecondCountableTopology := inferInstance
      toIsCompletelyMetrizableSpace := inferInstance }
  exact (equivRawProd (L := L) (V := V)).polishSpace_induced

/-- Borel space compatibility on `StructureCode L V` for countable signatures and countable
second-countable Borel carriers (in particular `V = ℕ`). -/
instance instBorelSpace [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    [Countable V] [TopologicalSpace V] [SecondCountableTopology V] [MeasurableSpace V]
    [BorelSpace V] : BorelSpace (StructureCode L V) :=
  ⟨(congrArg (MeasurableSpace.comap (equivRawProd (L := L) (V := V)))
      BorelSpace.measurable_eq).trans borel_comap.symm⟩

end TopologyAndMeasurability

section StructureAndAction

variable {L : Language.{u, v}} {V : Type w}

/-- Decode `x : StructureCode L V` into an explicit `L.Structure V` (not a global instance). -/
@[instance_reducible]
def toStructure (x : StructureCode L V) : L.Structure V where
  funMap f a := x.funCode _ f a
  RelMap R a := x.relCode _ R a = true

/-- Encode an `L`-structure on `V` as a point of `StructureCode L V`. -/
noncomputable def ofStructure (V : Type w) [S : L.Structure V] : StructureCode L V where
  funCode _ f a := S.funMap f a
  relCode _ R a := @decide (S.RelMap R a) (Classical.propDecidable _)

@[simp, grind =]
theorem funCode_ofStructure (V : Type w) [S : L.Structure V] (n : ℕ) (f : L.Functions n)
    (a : Fin n → V) : (ofStructure (L := L) V).funCode n f a = S.funMap f a := (rfl)

@[simp, grind =]
theorem relCode_ofStructure_eq_true (V : Type w) [S : L.Structure V] (n : ℕ) (R : L.Relations n)
    (a : Fin n → V) : (ofStructure (L := L) V).relCode n R a = true ↔ S.RelMap R a := by
  dsimp [ofStructure]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp]
theorem toStructure_funMap (x : StructureCode L V) {n : ℕ} (f : L.Functions n) (a : Fin n → V) :
    @Language.Structure.funMap L V x.toStructure n f a = x.funCode n f a := (rfl)

@[simp]
theorem toStructure_relMap (x : StructureCode L V) {n : ℕ} (R : L.Relations n) (a : Fin n → V) :
    @Language.Structure.RelMap L V x.toStructure n R a ↔ x.relCode n R a = true := Iff.rfl

@[simp]
theorem ofStructure_toStructure (x : StructureCode L V) :
    @ofStructure L V x.toStructure = x := by
  ext n s a
  · rfl
  · rw [Bool.eq_iff_iff, relCode_ofStructure_eq_true, toStructure_relMap]

@[simp]
theorem toStructure_ofStructure (V : Type w) [S : L.Structure V] :
    (ofStructure (L := L) V).toStructure = S := by
  apply Language.Structure.ext
  · funext n f a; rfl
  · funext n R a; exact propext (by simp)

/-- Canonical bijection between `StructureCode L V` and `L.Structure V`. -/
noncomputable def equivStructure : StructureCode L V ≃ L.Structure V where
  toFun := toStructure
  invFun S := @ofStructure L V S
  left_inv := ofStructure_toStructure
  right_inv S := @toStructure_ofStructure L V S

@[simp, grind =]
theorem equivStructure_apply (x : StructureCode L V) : equivStructure x = x.toStructure := (rfl)

@[simp, grind =]
theorem equivStructure_symm_apply (S : L.Structure V) :
    equivStructure.symm S = @ofStructure L V S := (rfl)

/-- Left logic action of `Equiv.Perm V` on `StructureCode L V` by vertex relabelling. -/
instance instSMulPerm : SMul (Equiv.Perm V) (StructureCode L V) where
  smul σ x :=
    { funCode := fun n f a ↦ σ (x.funCode n f (σ.symm ∘ a))
      relCode := fun n R a ↦ x.relCode n R (σ.symm ∘ a) }

@[simp, grind =]
theorem funCode_perm_smul (σ : Equiv.Perm V) (x : StructureCode L V) (n : ℕ) (f : L.Functions n)
    (a : Fin n → V) : (σ • x).funCode n f a = σ (x.funCode n f (σ.symm ∘ a)) := (rfl)

@[simp, grind =]
theorem relCode_perm_smul (σ : Equiv.Perm V) (x : StructureCode L V) (n : ℕ) (R : L.Relations n)
    (a : Fin n → V) : (σ • x).relCode n R a = x.relCode n R (σ.symm ∘ a) := (rfl)

/-- Vertex relabelling by `Equiv.Perm V` forms a left `MulAction` on `StructureCode L V`. -/
instance instMulActionPerm : MulAction (Equiv.Perm V) (StructureCode L V) where
  one_smul x := by ext <;> rfl
  mul_smul σ τ x := by ext <;> rfl

/-- When `V` is discrete, each permutation of `V` acts continuously on `StructureCode L V`. -/
instance instContinuousConstSMulPerm [TopologicalSpace V] [DiscreteTopology V] :
    ContinuousConstSMul (Equiv.Perm V) (StructureCode L V) where
  continuous_const_smul σ :=
    continuous_iff.2
      ⟨fun n f a ↦ continuous_of_discreteTopology.comp (continuous_funCode_apply n f (σ.symm ∘ a)),
        fun n R a ↦ continuous_relCode_apply n R (σ.symm ∘ a)⟩

/-- When `V` is measurably discrete, each permutation acts measurably on `StructureCode L V`. -/
instance instMeasurableConstSMulPerm [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    MeasurableConstSMul (Equiv.Perm V) (StructureCode L V) where
  measurable_const_smul σ :=
    measurable_iff.2
      ⟨fun n f a ↦ Measurable.of_discrete.comp (measurable_funCode_apply n f (σ.symm ∘ a)),
        fun n R a ↦ measurable_relCode_apply n R (σ.symm ∘ a)⟩

/-- Continuous relational graph translation into `StructureCode L.graphLanguage V`. -/
def toGraphLanguage [DecidableEq V] (x : StructureCode L V) :
    StructureCode L.graphLanguage V where
  funCode _ f := PEmpty.elim f
  relCode
    | _, .base R, xs => x.relCode _ R xs
    | _, .graph f, xs => decide (x.funCode _ f (Fin.init xs) = xs (Fin.last _))

@[simp, grind =]
theorem relCode_toGraphLanguage_base [DecidableEq V] (x : StructureCode L V) {n : ℕ}
    (R : L.Relations n) (xs : Fin n → V) :
    x.toGraphLanguage.relCode n (.base R) xs = x.relCode n R xs := (rfl)

@[simp, grind =]
theorem relCode_toGraphLanguage_graph [DecidableEq V] (x : StructureCode L V) {k : ℕ}
    (f : L.Functions k) (xs : Fin (k + 1) → V) :
    x.toGraphLanguage.relCode (k + 1) (.graph f) xs =
      decide (x.funCode k f (Fin.init xs) = xs (Fin.last k)) := (rfl)

@[simp]
theorem toStructure_toGraphLanguage [DecidableEq V] (x : StructureCode L V) :
    x.toGraphLanguage.toStructure = @graphExpansion L V x.toStructure := by
  let _ : L.Structure V := x.toStructure
  apply Language.Structure.ext
  · funext n f; exact PEmpty.elim f
  · funext n S xs
    cases S with
    | base R =>
      have h1 : @Structure.RelMap _ _ x.toGraphLanguage.toStructure n (.base R) xs ↔
          x.relCode n R xs = true := by
        rw [toStructure_relMap, relCode_toGraphLanguage_base]
      exact propext (h1.trans ((toStructure_relMap x R xs).symm.trans
        (graphExpansion_relMap_base R xs).symm))
    | graph f =>
      have h1 : @Structure.RelMap _ _ x.toGraphLanguage.toStructure _ (.graph f) xs ↔
          x.funCode _ f (Fin.init xs) = xs (Fin.last _) := by
        rw [toStructure_relMap, relCode_toGraphLanguage_graph, decide_eq_true_iff]
      exact propext (h1.trans (graphExpansion_relMap_graph f xs).symm)

/-- When `V` is discrete, relational graph translation `toGraphLanguage` is continuous. -/
@[fun_prop]
theorem continuous_toGraphLanguage [DecidableEq V] [TopologicalSpace V] [DiscreteTopology V] :
    Continuous (toGraphLanguage (L := L) (V := V)) := by
  refine continuous_iff.2 ⟨fun _ f ↦ PEmpty.elim f, fun n S xs ↦ ?_⟩
  cases S with
  | base R => exact continuous_relCode_apply n R xs
  | graph f =>
    exact (continuous_of_discreteTopology (f := fun v : V ↦ decide (v = xs (Fin.last _)))).comp
      (continuous_funCode_apply _ f (Fin.init xs))

end StructureAndAction
end StructureCode
end PaperLib.FirstOrder.Language

namespace PaperLib.Equiv
open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language
variable {L : Language.{u, v}} {M : Type w} {V : Type w'} [L.Structure M]

/-- Encode an `L`-structure `M` into `StructureCode L V` along a carrier bijection `e : M ≃ V`. -/
noncomputable def encodeStructureCode (e : M ≃ V) : StructureCode L V :=
  @StructureCode.ofStructure L V e.inducedStructure

@[simp, grind =] theorem funCode_encodeStructureCode (e : M ≃ V) (n : ℕ) (f : L.Functions n)
    (a : Fin n → V) : (encodeStructureCode (L := L) e).funCode n f a =
      e (Language.Structure.funMap f (e.symm ∘ a)) := (rfl)

@[simp, grind =] theorem relCode_encodeStructureCode_eq_true (e : M ≃ V) (n : ℕ)
    (R : L.Relations n) (a : Fin n → V) :
    (encodeStructureCode (L := L) e).relCode n R a = true ↔
      Language.Structure.RelMap R (e.symm ∘ a) := by simp [encodeStructureCode]

@[simp] theorem toStructure_encodeStructureCode (e : M ≃ V) :
    (encodeStructureCode (L := L) e).toStructure = e.inducedStructure := by
  simp [encodeStructureCode]

/-- A structure `M` is `L`-isomorphic to the decoded structure of `encodeStructureCode e`. -/
theorem nonempty_equiv_encodeStructureCode (e : M ≃ V) :
    Nonempty (@Language.Equiv L M V _ (encodeStructureCode (L := L) e).toStructure) := by
  rw [toStructure_encodeStructureCode]; exact ⟨e.inducedStructureEquiv⟩

@[simp] theorem encodeStructureCode_refl :
    encodeStructureCode (L := L) (_root_.Equiv.refl M) = StructureCode.ofStructure M := by
  ext n s a
  · rfl
  · rw [Bool.eq_iff_iff, relCode_encodeStructureCode_eq_true,
      StructureCode.relCode_ofStructure_eq_true]; rfl

end PaperLib.Equiv

namespace PaperLib.FirstOrder.Language
open _root_.FirstOrder _root_.FirstOrder.Language
section Isomorphism
variable {L : Language.{u, v}} {L' : Language.{u', v'}} {V : Type w}

/-- Permuting `StructureCode L V` by `σ` coincides with `PaperLib.Equiv.encodeStructureCode σ`. -/
theorem StructureCode.perm_smul_eq_encodeStructureCode (σ : _root_.Equiv.Perm V)
    (x : StructureCode L V) :
    σ • x = @PaperLib.Equiv.encodeStructureCode L V V x.toStructure σ := by
  ext n s a
  · rfl
  · rw [Bool.eq_iff_iff, StructureCode.relCode_perm_smul,
      @PaperLib.Equiv.relCode_encodeStructureCode_eq_true L V V x.toStructure σ n s a,
      StructureCode.toStructure_relMap]

@[simp]
theorem StructureCode.toStructure_perm_smul (σ : _root_.Equiv.Perm V) (x : StructureCode L V) :
    (σ • x).toStructure = @_root_.Equiv.inducedStructure L V V x.toStructure σ := by
  rw [StructureCode.perm_smul_eq_encodeStructureCode]
  exact @PaperLib.Equiv.toStructure_encodeStructureCode L V V x.toStructure σ

/-- Transport `StructureCode` along an equivalence of first-order languages `g : L ≃ᴸ L'`. -/
def LEquiv.onStructureCode (g : L ≃ᴸ L') : StructureCode L V ≃ StructureCode L' V where
  toFun x :=
    { funCode := fun n f' a ↦ x.funCode n (g.invLHom.onFunction f') a
      relCode := fun n R' a ↦ x.relCode n (g.invLHom.onRelation R') a }
  invFun y :=
    { funCode := fun n f a ↦ y.funCode n (g.toLHom.onFunction f) a
      relCode := fun n R a ↦ y.relCode n (g.toLHom.onRelation R) a }
  left_inv x := by
    ext n s a
    · simp only [← LHom.comp_onFunction, g.left_inv, LHom.id_onFunction, id_eq]
    · simp only [← LHom.comp_onRelation, g.left_inv, LHom.id_onRelation, id_eq]
  right_inv y := by
    ext n s a
    · simp only [← LHom.comp_onFunction, g.right_inv, LHom.id_onFunction, id_eq]
    · simp only [← LHom.comp_onRelation, g.right_inv, LHom.id_onRelation, id_eq]

@[simp, grind =]
theorem LEquiv.funCode_onStructureCode (g : L ≃ᴸ L') (x : StructureCode L V) (n : ℕ)
    (f' : L'.Functions n) (a : Fin n → V) :
    (LEquiv.onStructureCode g x).funCode n f' a = x.funCode n (g.invLHom.onFunction f') a := (rfl)

@[simp, grind =]
theorem LEquiv.relCode_onStructureCode (g : L ≃ᴸ L') (x : StructureCode L V) (n : ℕ)
    (R' : L'.Relations n) (a : Fin n → V) :
    (LEquiv.onStructureCode g x).relCode n R' a = x.relCode n (g.invLHom.onRelation R') a := (rfl)

@[simp]
theorem LEquiv.symm_onStructureCode (g : L ≃ᴸ L') :
    (LEquiv.onStructureCode g.symm : StructureCode L' V ≃ StructureCode L V) =
      (LEquiv.onStructureCode (V := V) g).symm := (rfl)

/-- Transport along `g : L ≃ᴸ L'` is continuous for any topology on `V`. -/
@[fun_prop]
theorem LEquiv.continuous_onStructureCode [TopologicalSpace V] (g : L ≃ᴸ L') :
    Continuous (LEquiv.onStructureCode (V := V) g) :=
  StructureCode.continuous_iff.2
    ⟨fun n f' a ↦ StructureCode.continuous_funCode_apply n (g.invLHom.onFunction f') a,
      fun n R' a ↦ StructureCode.continuous_relCode_apply n (g.invLHom.onRelation R') a⟩

/-- Transport along `g : L ≃ᴸ L'` is measurable for any measurable structure on `V`. -/
@[fun_prop]
theorem LEquiv.measurable_onStructureCode [MeasurableSpace V] (g : L ≃ᴸ L') :
    Measurable (LEquiv.onStructureCode (V := V) g) :=
  StructureCode.measurable_iff.2
    ⟨fun n f' a ↦ StructureCode.measurable_funCode_apply n (g.invLHom.onFunction f') a,
      fun n R' a ↦ StructureCode.measurable_relCode_apply n (g.invLHom.onRelation R') a⟩

@[simp]
theorem LEquiv.onStructureCode_perm_smul (g : L ≃ᴸ L') (σ : _root_.Equiv.Perm V)
    (x : StructureCode L V) :
    LEquiv.onStructureCode g (σ • x) = σ • LEquiv.onStructureCode g x := by ext <;> rfl

/-- Isomorphism equivalence relation on `StructureCode L V`, relating `x` and `y` precisely when
their decoded `L`-structures on `V` are isomorphic. -/
def structureCodeIsoSetoid (L : Language.{u, v}) (V : Type w) : Setoid (StructureCode L V) where
  r x y := Nonempty (@Language.Equiv L V V x.toStructure y.toStructure)
  iseqv :=
    { refl x := ⟨@Language.Equiv.refl L V x.toStructure⟩
      symm {x y} := fun ⟨φ⟩ ↦ ⟨@Language.Equiv.symm L V V x.toStructure y.toStructure φ⟩
      trans {x y z} := fun ⟨φ⟩ ⟨ψ⟩ ↦
        ⟨@Language.Equiv.comp L V V x.toStructure y.toStructure V z.toStructure ψ φ⟩ }

@[simp, grind =]
theorem structureCodeIsoSetoid_rel_iff {x y : StructureCode L V} :
    structureCodeIsoSetoid L V x y ↔
      Nonempty (@Language.Equiv L V V x.toStructure y.toStructure) := Iff.rfl

/-- Relabelling a structure code by a permutation yields an isomorphic structure code. -/
theorem structureCodeIsoSetoid_perm_smul (σ : _root_.Equiv.Perm V) (x : StructureCode L V) :
    structureCodeIsoSetoid L V x (σ • x) := by
  rw [StructureCode.perm_smul_eq_encodeStructureCode]
  exact @PaperLib.Equiv.nonempty_equiv_encodeStructureCode L V V x.toStructure σ

private theorem toEquiv_smul_eq {x y : StructureCode L V}
    (φ : @Language.Equiv L V V x.toStructure y.toStructure) :
    (@Language.Equiv.toEquiv L V V x.toStructure y.toStructure φ) • x = y := by
  let _ : L.Structure V := x.toStructure
  ext n s a
  · rw [StructureCode.funCode_perm_smul]
    let e := @Language.Equiv.toEquiv L V V x.toStructure y.toStructure φ
    have h := @Language.Equiv.map_fun L V V x.toStructure y.toStructure φ n s (e.symm ∘ a)
    have hcomp : (@DFunLike.coe _ _ _ _ φ) ∘ ⇑e.symm ∘ a = a :=
      funext fun i ↦ e.apply_symm_apply (a i)
    exact h.trans (by rw [hcomp]; rfl)
  · rw [StructureCode.relCode_perm_smul, Bool.eq_iff_iff, ← StructureCode.toStructure_relMap,
      ← StructureCode.toStructure_relMap]
    exact @Language.Equiv.map_rel L V V y.toStructure x.toStructure
      (@Language.Equiv.symm L V V x.toStructure y.toStructure φ) n s a

/-- Two codes in `StructureCode L V` are isomorphic iff one is a `Perm V`-relabelling of the
other. -/
theorem structureCodeIsoSetoid_iff_exists_perm_smul_eq {x y : StructureCode L V} :
    structureCodeIsoSetoid L V x y ↔ ∃ σ : _root_.Equiv.Perm V, σ • x = y :=
  ⟨fun ⟨φ⟩ ↦ ⟨_, toEquiv_smul_eq φ⟩, fun ⟨σ, hσ⟩ ↦ hσ ▸ structureCodeIsoSetoid_perm_smul σ x⟩

/-- Isomorphism on `StructureCode L V` coincides with `MulAction.orbitRel` of `Equiv.Perm V`. -/
theorem structureCodeIsoSetoid_eq_orbitRel :
    structureCodeIsoSetoid L V = MulAction.orbitRel (_root_.Equiv.Perm V) (StructureCode L V) := by
  ext x y
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, ← (structureCodeIsoSetoid L V).comm',
    structureCodeIsoSetoid_iff_exists_perm_smul_eq]

theorem LEquiv.structureCodeIsoSetoid_onStructureCode_iff (g : L ≃ᴸ L')
    {x y : StructureCode L V} :
    structureCodeIsoSetoid L' V (LEquiv.onStructureCode g x) (LEquiv.onStructureCode g y) ↔
      structureCodeIsoSetoid L V x y := by
  rw [structureCodeIsoSetoid_iff_exists_perm_smul_eq,
    structureCodeIsoSetoid_iff_exists_perm_smul_eq]
  refine exists_congr fun σ ↦ ?_
  rw [← LEquiv.onStructureCode_perm_smul g, (LEquiv.onStructureCode (V := V) g).injective.eq_iff]

/-- Language equivalence `g : L ≃ᴸ L'` induces Borel bireducibility of `structureCodeIsoSetoid`. -/
theorem LEquiv.borelBireducible_structureCodeIsoSetoid [MeasurableSpace V] (g : L ≃ᴸ L') :
    (structureCodeIsoSetoid L V).BorelBireducible (structureCodeIsoSetoid L' V) :=
  _root_.Setoid.borelBireducible_iff.2
    ⟨_root_.Setoid.borelReducible_iff.2 ⟨LEquiv.onStructureCode g,
        LEquiv.measurable_onStructureCode g,
        fun _ _ ↦ (LEquiv.structureCodeIsoSetoid_onStructureCode_iff g).symm⟩,
      _root_.Setoid.borelReducible_iff.2 ⟨LEquiv.onStructureCode g.symm,
        LEquiv.measurable_onStructureCode g.symm,
        fun _ _ ↦ (LEquiv.structureCodeIsoSetoid_onStructureCode_iff g.symm).symm⟩⟩

theorem structureCodeIsoSetoid_toGraphLanguage_iff [DecidableEq V] {x y : StructureCode L V} :
    structureCodeIsoSetoid L.graphLanguage V x.toGraphLanguage y.toGraphLanguage ↔
      structureCodeIsoSetoid L V x y := by
  rw [structureCodeIsoSetoid_rel_iff, structureCodeIsoSetoid_rel_iff,
    StructureCode.toStructure_toGraphLanguage, StructureCode.toStructure_toGraphLanguage]
  exact @nonempty_equiv_graphExpansion_iff L V x.toStructure V y.toStructure

/-- Each arity of `L.graphLanguage` is countable when `L` has countably many symbols per arity. -/
scoped instance instCountableRelationsGraphLanguage [∀ n, Countable (L.Functions n)]
    [∀ n, Countable (L.Relations n)] (n : ℕ) : Countable (L.graphLanguage.Relations n) := by
  cases n with
  | zero =>
    refine Function.Injective.countable
      (f := fun (S : L.GraphRelation 0) ↦ match S with | .base R => R) ?_
    rintro ⟨R₁⟩ ⟨R₂⟩ h; cases h; rfl
  | succ k =>
    refine Function.Injective.countable
      (f := fun (S : L.GraphRelation (k + 1)) ↦
        match S with | .base R => Sum.inl R | .graph f => Sum.inr f) ?_
    rintro (⟨R₁⟩ | ⟨f₁⟩) (⟨R₂⟩ | ⟨f₂⟩) h
    · exact congrArg GraphRelation.base (Sum.inl.inj h)
    · exact nomatch h
    · exact nomatch h
    · exact congrArg GraphRelation.graph (Sum.inr.inj h)

/-- Isomorphism on `StructureCode L ℕ` reduces continuously to `StructureCode L.graphLanguage ℕ`. -/
theorem borelReducible_structureCodeIsoSetoid_graphLanguage [∀ n, Countable (L.Functions n)]
    [∀ n, Countable (L.Relations n)] :
    (structureCodeIsoSetoid L ℕ).BorelReducible (structureCodeIsoSetoid L.graphLanguage ℕ) :=
  _root_.Setoid.borelReducible_iff.2
    ⟨StructureCode.toGraphLanguage, StructureCode.continuous_toGraphLanguage.measurable,
      fun _ _ ↦ structureCodeIsoSetoid_toGraphLanguage_iff.symm⟩

/-- Induced isomorphism equivalence relation on a subset `C : Set (StructureCode L V)`. -/
def classIsoSetoid (C : Set (StructureCode L V)) : Setoid C :=
  (structureCodeIsoSetoid L V).comap Subtype.val

theorem classIsoSetoid_def (C : Set (StructureCode L V)) :
    classIsoSetoid C = (structureCodeIsoSetoid L V).comap Subtype.val := (rfl)

@[simp, grind =] theorem classIsoSetoid_rel_iff {C : Set (StructureCode L V)} {x y : C} :
    classIsoSetoid C x y ↔ structureCodeIsoSetoid L V x.val y.val := Iff.rfl

/-- Inclusion `C ↪ StructureCode L V` reduces `classIsoSetoid C` to `structureCodeIsoSetoid L V`. -/
theorem borelReducible_classIsoSetoid_structureCodeIsoSetoid [MeasurableSpace V]
    (C : Set (StructureCode L V)) :
    (classIsoSetoid C).BorelReducible (structureCodeIsoSetoid L V) :=
  _root_.Setoid.borelReducible_comap measurable_subtypeVal (structureCodeIsoSetoid L V)

/-- Isomorphism on `StructureCode L V` is Borel bireducible with `classIsoSetoid Set.univ`. -/
theorem borelBireducible_structureCodeIsoSetoid_classIsoSetoid_univ [MeasurableSpace V] :
    (structureCodeIsoSetoid L V).BorelBireducible
      (classIsoSetoid (Set.univ : Set (StructureCode L V))) :=
  _root_.Setoid.borelBireducible_iff.2
    ⟨_root_.Setoid.borelReducible_iff.2
        ⟨fun x ↦ ⟨x, mem_univ x⟩, measurable_id.subtype_mk, fun _ _ ↦ Iff.rfl⟩,
      borelReducible_classIsoSetoid_structureCodeIsoSetoid Set.univ⟩

/-- A subset `C : Set (StructureCode L V)` is isomorphism-invariant if closed under isomorphism. -/
def IsIsoInvariantSet (C : Set (StructureCode L V)) : Prop :=
  ∀ ⦃x y⦄, x ∈ C → structureCodeIsoSetoid L V x y → y ∈ C

@[grind =] theorem isIsoInvariantSet_iff {C : Set (StructureCode L V)} :
    IsIsoInvariantSet C ↔ ∀ ⦃x y⦄, x ∈ C → structureCodeIsoSetoid L V x y → y ∈ C := Iff.rfl

/-- `IsIsoInvariantSet C` holds iff `C` is closed under the `Equiv.Perm V` logic action. -/
theorem isIsoInvariantSet_iff_forall_perm_smul {C : Set (StructureCode L V)} :
    IsIsoInvariantSet C ↔ ∀ (σ : _root_.Equiv.Perm V) ⦃x⦄, x ∈ C → σ • x ∈ C := by
  refine ⟨fun hC σ x hx ↦ hC hx (structureCodeIsoSetoid_perm_smul σ x), fun hC x y hx hxy ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := structureCodeIsoSetoid_iff_exists_perm_smul_eq.1 hxy; exact hC σ hx

/-- The empty set of structure codes is isomorphism-invariant. -/
theorem isIsoInvariantSet_empty : IsIsoInvariantSet (∅ : Set (StructureCode L V)) :=
  fun _ _ hx _ ↦ hx.elim

/-- The universal set `Set.univ` of structure codes is isomorphism-invariant. -/
theorem isIsoInvariantSet_univ : IsIsoInvariantSet (Set.univ : Set (StructureCode L V)) :=
  fun _ _ _ _ ↦ mem_univ _

/-- Complement of an isomorphism-invariant set is isomorphism-invariant. -/
theorem IsIsoInvariantSet.compl {C : Set (StructureCode L V)} (hC : IsIsoInvariantSet C) :
    IsIsoInvariantSet Cᶜ :=
  fun _ _ hx hxy hy ↦ hx (hC hy ((structureCodeIsoSetoid L V).symm hxy))

/-- Binary intersection of isomorphism-invariant sets is isomorphism-invariant. -/
theorem IsIsoInvariantSet.inter {C₁ C₂ : Set (StructureCode L V)} (h₁ : IsIsoInvariantSet C₁)
    (h₂ : IsIsoInvariantSet C₂) : IsIsoInvariantSet (C₁ ∩ C₂) :=
  fun _ _ hx hxy ↦ ⟨h₁ hx.1 hxy, h₂ hx.2 hxy⟩

/-- Every $G_\delta$ class `C : Set (StructureCode L V)` over a countable signature and countable
Polish carrier is Polish in the subspace topology. -/
theorem polishSpace_subtype_of_isGδ [∀ n, Countable (L.Functions n)]
    [∀ n, Countable (L.Relations n)] [Countable V] [TopologicalSpace V] [PolishSpace V]
    {C : Set (StructureCode L V)} (hC : IsGδ C) : PolishSpace C :=
  TauCeti.isGδ_iff_polishSpace.mp hC

private theorem exists_lequiv_language_zero (L : Language.{u, v})
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)] :
    ∃ (L₀ : Language.{0, 0}) (_ : ∀ n, Countable (L₀.Functions n))
      (_ : ∀ n, Countable (L₀.Relations n)), Nonempty (L ≃ᴸ L₀) := by
  choose ef hef using fun n ↦ exists_injective_nat (L.Functions n)
  choose er her using fun n ↦ exists_injective_nat (L.Relations n)
  let L₀ : Language.{0, 0} := ⟨fun n ↦ Set.range (ef n), fun n ↦ Set.range (er n)⟩
  let eF : ∀ n, L.Functions n ≃ L₀.Functions n := fun n ↦ _root_.Equiv.ofInjective (ef n) (hef n)
  let eR : ∀ n, L.Relations n ≃ L₀.Relations n := fun n ↦ _root_.Equiv.ofInjective (er n) (her n)
  refine ⟨L₀, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { toLHom := { onFunction := fun {n} ↦ eF n, onRelation := fun {n} ↦ eR n }
      invLHom := { onFunction := fun {n} ↦ (eF n).symm, onRelation := fun {n} ↦ (eR n).symm }
      left_inv := LHom.funext (funext fun n ↦ funext fun f ↦ (eF n).symm_apply_apply f)
        (funext fun n ↦ funext fun R ↦ (eR n).symm_apply_apply R)
      right_inv := LHom.funext (funext fun n ↦ funext fun f ↦ (eF n).apply_symm_apply f)
        (funext fun n ↦ funext fun R ↦ (eR n).apply_symm_apply R) }

end Isomorphism

end PaperLib.FirstOrder.Language

namespace PaperLib.Equiv
open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language

/-- Encodings of `L`-structures onto `V` are related iff the original structures are isomorphic. -/
theorem structureCodeIsoSetoid_encodeStructureCode_iff {L : Language.{u, v}} {V : Type w}
    {M : Type w'} {N : Type*} [L.Structure M] [L.Structure N] (e : M ≃ V) (f : N ≃ V) :
    structureCodeIsoSetoid L V (encodeStructureCode (L := L) e) (encodeStructureCode (L := L) f) ↔
      Nonempty (M ≃[L] N) := by
  let S := (encodeStructureCode (L := L) e).toStructure
  let T := (encodeStructureCode (L := L) f).toStructure
  obtain ⟨E⟩ := nonempty_equiv_encodeStructureCode (L := L) e
  obtain ⟨F⟩ := nonempty_equiv_encodeStructureCode (L := L) f
  rw [structureCodeIsoSetoid_rel_iff]
  exact ⟨fun ⟨g⟩ ↦ ⟨@Language.Equiv.comp L M V _ S N _
      (@Language.Equiv.comp L V V S T N _ (@Language.Equiv.symm L N V _ T F) g) E⟩,
    fun ⟨h⟩ ↦ ⟨@Language.Equiv.comp L V N S _ V T F
      (@Language.Equiv.comp L V M S _ N _ h (@Language.Equiv.symm L M V _ S E))⟩⟩

end PaperLib.Equiv

/-! ### Friedman–Stanley Borel completeness -/

namespace PaperLib.Setoid

open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language

/-- An equivalence relation `E` on `X` is **Borel complete for countable structures** if the
isomorphism relation on every Borel class `C ⊆ StructureCode L ℕ` over every countable language
`L : Language.{0, 0}` is Borel reducible to `E`. -/
def IsBorelCompleteForStructures {X : Type*} [MeasurableSpace X] (E : _root_.Setoid X) : Prop :=
  ∀ (L : _root_.FirstOrder.Language.{0, 0}) [∀ n, Countable (L.Functions n)]
    [∀ n, Countable (L.Relations n)] (C : Set (StructureCode L ℕ)),
    MeasurableSet C → (classIsoSetoid C).BorelReducible E

theorem isBorelCompleteForStructures_iff {X : Type*} [MeasurableSpace X] {E : _root_.Setoid X} :
    IsBorelCompleteForStructures E ↔
      ∀ (L : _root_.FirstOrder.Language.{0, 0}) [∀ n, Countable (L.Functions n)]
        [∀ n, Countable (L.Relations n)] (C : Set (StructureCode L ℕ)),
        MeasurableSet C → (classIsoSetoid C).BorelReducible E := Iff.rfl

/-- `IsBorelCompleteForStructures E` holds iff full-space isomorphism `structureCodeIsoSetoid L ℕ`
reduces to `E` for every countable language `L : Language.{0, 0}`. -/
theorem isBorelCompleteForStructures_iff_univ {X : Type*} [MeasurableSpace X]
    (E : _root_.Setoid X) :
    IsBorelCompleteForStructures E ↔
      ∀ (L : _root_.FirstOrder.Language.{0, 0}) [∀ n, Countable (L.Functions n)]
        [∀ n, Countable (L.Relations n)], (structureCodeIsoSetoid L ℕ).BorelReducible E := by
  refine ⟨fun hE L _ _ ↦ ?_, fun hE L _ _ C _ ↦ ?_⟩
  · have huniv := borelBireducible_structureCodeIsoSetoid_classIsoSetoid_univ (L := L) (V := ℕ)
    exact (_root_.Setoid.borelBireducible_iff.1 huniv).1.trans (hE L Set.univ MeasurableSet.univ)
  · exact (borelReducible_classIsoSetoid_structureCodeIsoSetoid C).trans (hE L)

/-- `IsBorelCompleteForStructures E` holds iff `structureCodeIsoSetoid L ℕ` reduces to `E` for
every countable **relational** language `L : Language.{0, 0}`. -/
theorem isBorelCompleteForStructures_iff_relational {X : Type*} [MeasurableSpace X]
    (E : _root_.Setoid X) :
    IsBorelCompleteForStructures E ↔
      ∀ (L : _root_.FirstOrder.Language.{0, 0}) [L.IsRelational] [∀ n, Countable (L.Relations n)],
        (structureCodeIsoSetoid L ℕ).BorelReducible E := by
  rw [isBorelCompleteForStructures_iff_univ]
  exact ⟨fun hE L _ _ ↦ hE L, fun hE L _ _ ↦
    borelReducible_structureCodeIsoSetoid_graphLanguage.trans (hE L.graphLanguage)⟩

/-- Universe-polymorphic full-space reduction from `structureCodeIsoSetoid L ℕ` to `E`. -/
theorem IsBorelCompleteForStructures.borelReducible_structureCodeIsoSetoid {X : Type*}
    [MeasurableSpace X] {E : _root_.Setoid X} (hE : IsBorelCompleteForStructures E)
    (L : Language.{u, v}) [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)] :
    (structureCodeIsoSetoid L ℕ).BorelReducible E := by
  obtain ⟨L₀, _, _, ⟨g⟩⟩ := PaperLib.FirstOrder.Language.exists_lequiv_language_zero L
  exact (_root_.Setoid.borelBireducible_iff.1
      (LEquiv.borelBireducible_structureCodeIsoSetoid g)).1.trans
    ((isBorelCompleteForStructures_iff_univ E).mp hE L₀)

/-- Universe-polymorphic class reduction: for any countable language `L : Language.{u, v}` and any
subset `C : Set (StructureCode L ℕ)`, `(classIsoSetoid C).BorelReducible E`. -/
theorem IsBorelCompleteForStructures.borelReducible_classIsoSetoid {X : Type*}
    [MeasurableSpace X] {E : _root_.Setoid X} (hE : IsBorelCompleteForStructures E)
    {L : Language.{u, v}} [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (C : Set (StructureCode L ℕ)) : (classIsoSetoid C).BorelReducible E :=
  (borelReducible_classIsoSetoid_structureCodeIsoSetoid C).trans
    (hE.borelReducible_structureCodeIsoSetoid L)

/-- Upward transfer of `IsBorelCompleteForStructures` along Borel reducibility. -/
theorem IsBorelCompleteForStructures.of_borelReducible {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {E : _root_.Setoid X} {F : _root_.Setoid Y}
    (hE : IsBorelCompleteForStructures E)
    (hEF : E.BorelReducible F) : IsBorelCompleteForStructures F :=
  fun L _ _ C hC ↦ (hE L C hC).trans hEF

/-- Invariance of `IsBorelCompleteForStructures` under Borel bireducibility. -/
theorem IsBorelCompleteForStructures.of_borelBireducible {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {E : _root_.Setoid X} {F : _root_.Setoid Y}
    (hE : IsBorelCompleteForStructures E)
    (hEF : E.BorelBireducible F) : IsBorelCompleteForStructures F :=
  hE.of_borelReducible (_root_.Setoid.borelBireducible_iff.1 hEF).1

end PaperLib.Setoid

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-- A subset `C : Set (StructureCode L ℕ)` is a **Borel-complete class** if it is Borel-measurable,
isomorphism-invariant, and `PaperLib.Setoid.IsBorelCompleteForStructures (classIsoSetoid C)`
holds. -/
def IsBorelCompleteClass {L : Language.{u, v}} (C : Set (StructureCode L ℕ)) : Prop :=
  MeasurableSet C ∧ IsIsoInvariantSet C ∧
    PaperLib.Setoid.IsBorelCompleteForStructures (classIsoSetoid C)

@[grind =]
theorem isBorelCompleteClass_iff {L : Language.{u, v}} {C : Set (StructureCode L ℕ)} :
    IsBorelCompleteClass C ↔
      MeasurableSet C ∧ IsIsoInvariantSet C ∧
        PaperLib.Setoid.IsBorelCompleteForStructures (classIsoSetoid C) :=
  Iff.rfl

/-- A Borel-complete class is Borel-measurable. -/
theorem IsBorelCompleteClass.measurableSet {L : Language.{u, v}} {C : Set (StructureCode L ℕ)}
    (hC : IsBorelCompleteClass C) :
    MeasurableSet C := hC.1

/-- A Borel-complete class is isomorphism-invariant. -/
theorem IsBorelCompleteClass.isIsoInvariantSet {L : Language.{u, v}}
    {C : Set (StructureCode L ℕ)} (hC : IsBorelCompleteClass C) : IsIsoInvariantSet C := hC.2.1

/-- The restricted isomorphism relation of a Borel-complete class is universal for countable
structure classes. -/
theorem IsBorelCompleteClass.isBorelCompleteForStructures {L : Language.{u, v}}
    {C : Set (StructureCode L ℕ)} (hC : IsBorelCompleteClass C) :
    PaperLib.Setoid.IsBorelCompleteForStructures (classIsoSetoid C) := hC.2.2

/-- For a Borel isomorphism-invariant class `C`, `IsBorelCompleteClass C` iff
`PaperLib.Setoid.IsBorelCompleteForStructures (classIsoSetoid C)`. -/
theorem isBorelCompleteClass_iff_isBorelCompleteForStructures {L : Language.{u, v}}
    {C : Set (StructureCode L ℕ)} (hmeas : MeasurableSet C) (hinv : IsIsoInvariantSet C) :
    IsBorelCompleteClass C ↔ PaperLib.Setoid.IsBorelCompleteForStructures (classIsoSetoid C) :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨hmeas, hinv, h⟩⟩

/-- Any two Borel-complete classes of countable structures have Borel-bireducible isomorphism
relations. -/
theorem IsBorelCompleteClass.borelBireducible {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    [∀ n, Countable (L₁.Functions n)] [∀ n, Countable (L₁.Relations n)]
    [∀ n, Countable (L₂.Functions n)] [∀ n, Countable (L₂.Relations n)]
    {C₁ : Set (StructureCode L₁ ℕ)} {C₂ : Set (StructureCode L₂ ℕ)}
    (h₁ : IsBorelCompleteClass C₁) (h₂ : IsBorelCompleteClass C₂) :
    (classIsoSetoid C₁).BorelBireducible (classIsoSetoid C₂) :=
  _root_.Setoid.borelBireducible_iff.2
    ⟨h₂.isBorelCompleteForStructures.borelReducible_classIsoSetoid C₁,
      h₁.isBorelCompleteForStructures.borelReducible_classIsoSetoid C₂⟩

/-- Transfer of `IsBorelCompleteClass` from `C₀` to any measurable isomorphism-invariant `C` via
Borel reducibility. -/
theorem IsBorelCompleteClass.of_borelReducible {L₀ : Language.{u, v}} {L : Language.{u', v'}}
    {C₀ : Set (StructureCode L₀ ℕ)} {C : Set (StructureCode L ℕ)}
    (hC₀ : IsBorelCompleteClass C₀) (hmeas : MeasurableSet C) (hinv : IsIsoInvariantSet C)
    (hred : (classIsoSetoid C₀).BorelReducible (classIsoSetoid C)) : IsBorelCompleteClass C :=
  ⟨hmeas, hinv, hC₀.isBorelCompleteForStructures.of_borelReducible hred⟩

/-- Constructor for `IsBorelCompleteClass C` from reductions of all countable languages
`L' : Language.{0, 0}`. -/
theorem IsBorelCompleteClass.of_univ_borelReducible {L : Language.{u, v}}
    {C : Set (StructureCode L ℕ)} (hmeas : MeasurableSet C) (hinv : IsIsoInvariantSet C)
    (hred : ∀ (L' : Language.{0, 0}) [∀ n, Countable (L'.Functions n)]
      [∀ n, Countable (L'.Relations n)],
      (structureCodeIsoSetoid L' ℕ).BorelReducible (classIsoSetoid C)) :
    IsBorelCompleteClass C :=
  ⟨hmeas, hinv, (PaperLib.Setoid.isBorelCompleteForStructures_iff_univ (classIsoSetoid C)).2 hred⟩

/-- Constructor for `IsBorelCompleteClass C` from reductions of all countable relational languages
`L' : Language.{0, 0}`. -/
theorem IsBorelCompleteClass.of_relational_borelReducible {L : Language.{u, v}}
    {C : Set (StructureCode L ℕ)} (hmeas : MeasurableSet C) (hinv : IsIsoInvariantSet C)
    (hred : ∀ (L' : Language.{0, 0}) [L'.IsRelational] [∀ n, Countable (L'.Relations n)],
      (structureCodeIsoSetoid L' ℕ).BorelReducible (classIsoSetoid C)) :
    IsBorelCompleteClass C :=
  ⟨hmeas, hinv,
    (PaperLib.Setoid.isBorelCompleteForStructures_iff_relational (classIsoSetoid C)).2 hred⟩

end PaperLib.FirstOrder.Language

namespace PaperLib.Setoid

open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language

/-- An equivalence relation `E` is **Borel complete** if it is Borel bireducible with the
isomorphism relation on some Borel-complete class of countable structures. -/
def IsBorelComplete {X : Type*} [MeasurableSpace X] (E : _root_.Setoid X) : Prop :=
  ∃ (L : _root_.FirstOrder.Language.{0, 0}) (_ : ∀ n, Countable (L.Functions n))
    (_ : ∀ n, Countable (L.Relations n)) (C : Set (StructureCode L ℕ)),
    IsBorelCompleteClass C ∧ E.BorelBireducible (classIsoSetoid C)

theorem isBorelComplete_iff {X : Type*} [MeasurableSpace X] {E : _root_.Setoid X} :
    IsBorelComplete E ↔
      ∃ (L : _root_.FirstOrder.Language.{0, 0}) (_ : ∀ n, Countable (L.Functions n))
        (_ : ∀ n, Countable (L.Relations n)) (C : Set (StructureCode L ℕ)),
        IsBorelCompleteClass C ∧ E.BorelBireducible (classIsoSetoid C) := Iff.rfl

/-- Every Borel-complete equivalence relation is Borel complete for countable structures. -/
theorem IsBorelComplete.isBorelCompleteForStructures {X : Type*} [MeasurableSpace X]
    {E : _root_.Setoid X} (hE : IsBorelComplete E) : IsBorelCompleteForStructures E := by
  obtain ⟨L, _, _, C, hC, hbi⟩ := hE
  exact hC.isBorelCompleteForStructures.of_borelReducible
    (_root_.Setoid.borelBireducible_iff.1 hbi).2

/-- Borel completeness is invariant under Borel bireducibility. -/
theorem IsBorelComplete.of_borelBireducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : _root_.Setoid X} {F : _root_.Setoid Y} (hE : IsBorelComplete E)
    (hEF : E.BorelBireducible F) : IsBorelComplete F := by
  obtain ⟨L, hF0, hR0, C, hC, hbi⟩ := hE
  exact ⟨L, hF0, hR0, C, hC, hEF.symm.trans hbi⟩

/-- Any two Borel-complete equivalence relations are Borel bireducible. -/
theorem IsBorelComplete.borelBireducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : _root_.Setoid X} {F : _root_.Setoid Y} (hE : IsBorelComplete E) (hF : IsBorelComplete F) :
    E.BorelBireducible F := by
  obtain ⟨L₁, _, _, C₁, hC₁, hbi₁⟩ := hE
  obtain ⟨L₂, _, _, C₂, hC₂, hbi₂⟩ := hF
  exact hbi₁.trans ((hC₁.borelBireducible hC₂).trans hbi₂.symm)

end PaperLib.Setoid

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-- The isomorphism relation on any Borel-complete class `C` is Borel complete. -/
theorem IsBorelCompleteClass.isBorelComplete {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {C : Set (StructureCode L ℕ)} (hC : IsBorelCompleteClass C) :
    PaperLib.Setoid.IsBorelComplete (classIsoSetoid C) := by
  obtain ⟨L₀, hF₀, hR₀, ⟨g⟩⟩ := exists_lequiv_language_zero L
  let C₀ : Set (StructureCode L₀ ℕ) := (LEquiv.onStructureCode (V := ℕ) g.symm) ⁻¹' C
  have hmeas₀ : MeasurableSet C₀ :=
    hC.measurableSet.preimage (LEquiv.measurable_onStructureCode g.symm)
  have hinv₀ : IsIsoInvariantSet C₀ := fun _ _ hx hxy ↦
    hC.isIsoInvariantSet hx ((LEquiv.structureCodeIsoSetoid_onStructureCode_iff g.symm).2 hxy)
  have hxC₀ (x : C) : LEquiv.onStructureCode g x.val ∈ C₀ := by
    change LEquiv.onStructureCode g.symm (LEquiv.onStructureCode g x.val) ∈ C
    rw [LEquiv.symm_onStructureCode g, (LEquiv.onStructureCode (V := ℕ) g).symm_apply_apply]
    exact x.property
  have hred₁ : (classIsoSetoid C).BorelReducible (classIsoSetoid C₀) :=
    _root_.Setoid.borelReducible_iff.2 ⟨fun x ↦ ⟨LEquiv.onStructureCode g x.val, hxC₀ x⟩,
      Measurable.subtype_mk
        ((LEquiv.measurable_onStructureCode g).comp measurable_subtypeVal),
      fun _ _ ↦ (LEquiv.structureCodeIsoSetoid_onStructureCode_iff g).symm⟩
  have hred₂ : (classIsoSetoid C₀).BorelReducible (classIsoSetoid C) :=
    _root_.Setoid.borelReducible_iff.2 ⟨fun z ↦ ⟨LEquiv.onStructureCode g.symm z.val, z.property⟩,
      ((LEquiv.measurable_onStructureCode g.symm).comp measurable_subtypeVal).subtype_mk,
      fun _ _ ↦ (LEquiv.structureCodeIsoSetoid_onStructureCode_iff g.symm).symm⟩
  exact ⟨L₀, hF₀, hR₀, C₀,
    ⟨hmeas₀, hinv₀, hC.isBorelCompleteForStructures.of_borelReducible hred₁⟩,
    _root_.Setoid.borelBireducible_iff.2 ⟨hred₁, hred₂⟩⟩

/-- For measurable isomorphism-invariant `C`, `PaperLib.Setoid.IsBorelComplete (classIsoSetoid C) ↔
IsBorelCompleteClass C`. -/
theorem isBorelComplete_classIsoSetoid_iff {L : Language.{u, v}} [∀ n, Countable (L.Functions n)]
    [∀ n, Countable (L.Relations n)] {C : Set (StructureCode L ℕ)} (hmeas : MeasurableSet C)
    (hinv : IsIsoInvariantSet C) :
    PaperLib.Setoid.IsBorelComplete (classIsoSetoid C) ↔ IsBorelCompleteClass C :=
  ⟨fun h ↦ ⟨hmeas, hinv, h.isBorelCompleteForStructures⟩, fun h ↦ h.isBorelComplete⟩

end PaperLib.FirstOrder.Language

namespace PaperLib.Setoid
open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language

private def nullaryCantorLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations | 0 => ℕ | _ + 1 => Empty

private instance instCountableFunctionsNullaryCantor (n : ℕ) :
    Countable (nullaryCantorLanguage.Functions n) := inferInstanceAs (Countable Empty)

private instance instCountableRelationsNullaryCantor :
    ∀ n, Countable (nullaryCantorLanguage.Relations n)
  | 0 => inferInstanceAs (Countable ℕ)
  | _ + 1 => inferInstanceAs (Countable Empty)

private noncomputable def encodeCantorNullary (ξ : ℕ → Bool) :
    StructureCode nullaryCantorLanguage ℕ where
  funCode _ f := Empty.elim f
  relCode | 0, k, _ => ξ k | _ + 1, R, _ => Empty.elim R

private theorem measurable_encodeCantorNullary : Measurable encodeCantorNullary :=
  StructureCode.measurable_iff.2 ⟨fun _ f ↦ Empty.elim f, fun n R _ ↦ by
    cases n with
    | zero => exact measurable_pi_apply R
    | succ _ => exact Empty.elim R⟩

private theorem borelReducible_bot_cantor_nullary :
    (⊥ : _root_.Setoid (ℕ → Bool)).BorelReducible
      (structureCodeIsoSetoid nullaryCantorLanguage ℕ) := by
  refine _root_.Setoid.borelReducible_iff.2
    ⟨encodeCantorNullary, measurable_encodeCantorNullary, fun ξ ζ ↦ ?_⟩
  rw [_root_.Setoid.bot_def, structureCodeIsoSetoid_iff_exists_perm_smul_eq]
  refine ⟨fun h ↦ ⟨1, by rw [h, one_smul]⟩, fun ⟨σ, hσ⟩ ↦ funext fun k ↦ ?_⟩
  exact congr_arg (fun x : StructureCode nullaryCantorLanguage ℕ ↦ x.relCode 0 k Fin.elim0) hσ

/-- Equality on Cantor space `ℕ → Bool` is Borel reducible to every `E` satisfying
`IsBorelCompleteForStructures E`. -/
theorem IsBorelCompleteForStructures.borelReducible_bot_cantor {X : Type u} [MeasurableSpace X]
    {E : _root_.Setoid X} (hE : IsBorelCompleteForStructures E) :
    (⊥ : _root_.Setoid (ℕ → Bool)).BorelReducible E :=
  borelReducible_bot_cantor_nullary.trans
    ((isBorelCompleteForStructures_iff_univ E).mp hE nullaryCantorLanguage)

/-- Every equivalence relation `E` satisfying `IsBorelCompleteForStructures E` has at least
continuum many equivalence classes (`Cardinal.continuum ≤ #(Quotient E)`). -/
theorem IsBorelCompleteForStructures.continuum_le_mk_quotient {X : Type u} [MeasurableSpace X]
    {E : _root_.Setoid X} (hE : IsBorelCompleteForStructures E) :
    Cardinal.continuum ≤ #(Quotient E) := by
  have hle := hE.borelReducible_bot_cantor.lift_mk_quotient_le
  have hcantor : #(Quotient (⊥ : _root_.Setoid (ℕ → Bool))) = Cardinal.continuum := by
    rw [Cardinal.mk_congr _root_.Setoid.quotientBotEquiv, Cardinal.mk_arrow, Cardinal.mk_bool,
      Cardinal.mk_nat]
    simpa only [Cardinal.lift_id] using Cardinal.two_power_aleph0
  simpa [hcantor] using hle

/-- Universe-lifted continuum lower bound `Cardinal.continuum ≤ Cardinal.lift.{0} #(Quotient E)`. -/
theorem IsBorelCompleteForStructures.continuum_le_lift_mk_quotient {X : Type u}
    [MeasurableSpace X] {E : _root_.Setoid X} (hE : IsBorelCompleteForStructures E) :
    Cardinal.continuum ≤ Cardinal.lift.{0} #(Quotient E) := by
  simpa using hE.continuum_le_mk_quotient

/-- Every Borel-complete equivalence relation has at least continuum many equivalence classes. -/
theorem IsBorelComplete.continuum_le_mk_quotient {X : Type u} [MeasurableSpace X]
    {E : _root_.Setoid X}
    (hE : IsBorelComplete E) : Cardinal.continuum ≤ #(Quotient E) :=
  hE.isBorelCompleteForStructures.continuum_le_mk_quotient

/-- Equality `(⊥ : Setoid ℕ)` on `ℕ` is not Borel complete for countable structures. -/
theorem not_isBorelCompleteForStructures_bot_nat :
    ¬ IsBorelCompleteForStructures (⊥ : _root_.Setoid ℕ) := by
  intro h
  have hle : Cardinal.continuum ≤ Cardinal.aleph0 := by
    simpa [Cardinal.mk_congr (_root_.Setoid.quotientBotEquiv (α := ℕ))] using
      h.continuum_le_mk_quotient
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- Equality `(⊥ : Setoid ℕ)` on `ℕ` is not Borel complete. -/
theorem not_isBorelComplete_bot_nat : ¬ IsBorelComplete (⊥ : _root_.Setoid ℕ) :=
  fun h ↦ not_isBorelCompleteForStructures_bot_nat h.isBorelCompleteForStructures

end PaperLib.Setoid
