module

public import PaperLib.SetTheory.CumulativeHierarchy.MostowskiCollapse
public import Mathlib.ModelTheory.ElementarySubstructures

import PaperLib.SetTheory.CumulativeHierarchy.Ackermann
import Mathlib.ModelTheory.Skolem

/-!
# Lévy Absoluteness, Montague–Lévy Club Reflection, and Countable Transitive Models

This module connects the von Neumann cumulative hierarchy `V_ α` on `ZFSet.{u}` to first-order model
theory in the relational language `FirstOrder.Language.setTheory` ($\mathcal{L}_\in$) whose sole
non-logical symbol is a binary membership relation symbol `FirstOrder.Language.setTheory.memSymb`.

We equip `ZFSet.{u}` with its canonical $\mathcal{L}_\in$-structure, construct the induced
substructures of arbitrary classes `M : Set ZFSet.{u}`, sets `x : ZFSet.{u}`, and cumulative stages
`V_ α`, and bridge relational membership isomorphisms `≃r` with first-order $\mathcal{L}_\in$
equivalences `≃[Language.setTheory]`. We then establish:

1. **$\Delta_0$-absoluteness across transitive classes** (`ZFSet.IsTransitiveClass`): inclusion,
   equality, extensionality, empty set, unordered pairs and singletons, binary unions,
   intersections, set differences, unions `⋃₀ x`, transitivity, and von Neumann ordinality are
   invariant between any transitive class `M : Set ZFSet.{u}` and the ambient universe `ZFSet.{u}`.
2. **Montague–Lévy club reflection** (`ZFSet.elementaryReflectingStages`): the collection of
   ordinals `α` for which `(V_ α, ∈)` is an elementary substructure of `(ZFSet, ∈)` is closed under
   nonempty bounded suprema and contains arbitrarily large limit ordinals in every universe `u`.
3. **Countable transitive elementary models and Skolem's paradox**: for any countable set
   `S : Set ZFSet.{u}` (equivalently `#S ≤ ℵ₀`), downward Löwenheim–Skolem combined with Mostowski's
   collapse yields a transitive set `M : ZFSet.{u}` of cardinality `M.card = ℵ₀` and an elementary
   embedding `j : M.toSubstructure ↪ₑ[Language.setTheory] ZFSet.{u}` with `S ⊆ Set.range j`, making
   `M.toSubstructure` elementarily equivalent to `ZFSet.{u}`.

## Main declarations

* `FirstOrder.Language.setTheoryRel`, `FirstOrder.Language.setTheory`,
  `FirstOrder.Language.setTheory.memSymb`, `FirstOrder.Language.setTheory.card_eq_one`: the purely
  relational first-order language $\mathcal{L}_\in$ with a single binary membership symbol of
  cardinality `1`.
* `ZFSet.instStructureSetTheory`, `ZFSet.classSubstructure`, `ZFSet.toSubstructure`,
  `ZFSet.stageSubstructure`, `ZFSet.classSubstructureEquivOfRelIso`,
  `ZFSet.relIsoOfClassSubstructureEquiv`, `ZFSet.relIsoEquivClassSubstructureEquiv`: canonical
  $\mathcal{L}_\in$-structure on `ZFSet.{u}`, induced substructures, and equivalence between `≃r`
  and `≃[Language.setTheory]`.
* `ZFSet.IsTransitiveClass` and `ZFSet.IsTransitiveClass.*`: transitive classes `M : Set ZFSet.{u}`
  and $\Delta_0$-absoluteness equivalences for `⊆`, `=`, `∅`, `{x, y}`, `{x}`, `x ∪ y`, `x ∩ y`,
  `x \ y`, `⋃₀ x`, `ZFSet.IsTransitive`, and `ZFSet.IsOrdinal`.
* `ZFSet.elementaryReflectingStages`, `ZFSet.isElementary_stageSubstructure_sSup`,
  `ZFSet.sSup_mem_elementaryReflectingStages`,
  `ZFSet.exists_gt_isSuccLimit_mem_elementaryReflectingStages`,
  `ZFSet.exists_gt_isSuccLimit_stageSubstructure_realize_iff`,
  `ZFSet.not_mem_elementaryReflectingStages_zero`: Montague–Lévy club reflection and limit
  elementary reflecting stages.
* `ZFSet.isExtensional_subrel_of_isElementary`,
  `ZFSet.exists_countable_transitive_elementaryEmbedding_of_mk_le_aleph0`,
  `ZFSet.exists_countable_transitive_elementaryEmbedding`,
  `ZFSet.exists_countable_transitive_elementarilyEquivalent`: countable transitive elementary models
  and Skolem's paradox.

## Source correspondence

* `def:set_theory_language_and_substructures`: `FirstOrder.Language.setTheoryRel`,
  `FirstOrder.Language.setTheory`, `FirstOrder.Language.setTheory.memSymb`,
  `FirstOrder.Language.setTheory.forall_relations`,
  `FirstOrder.Language.setTheory.relation_eq_memSymb`,
  `FirstOrder.Language.setTheory.instSubsingletonRelations`,
  `FirstOrder.Language.setTheory.instUniqueSigmaRelations`,
  `FirstOrder.Language.setTheory.instUniqueSymbols`,
  `FirstOrder.Language.setTheory.instCountableSymbols`,
  `FirstOrder.Language.setTheory.card_eq_one`, `ZFSet.instStructureSetTheory`,
  `ZFSet.relMap_setTheory_memSymb`, `ZFSet.classSubstructure`, `ZFSet.classSubstructure_def`,
  `ZFSet.relMap_substructure_memSymb`, `ZFSet.toSubstructure`, `ZFSet.toSubstructure_def`,
  `ZFSet.cardinalMk_toSubstructure`, `ZFSet.stageSubstructure`, `ZFSet.stageSubstructure_def`,
  `ZFSet.stageSubstructure_mono`,
  `ZFSet.classSubstructureEquivOfRelIso`, `ZFSet.relIsoOfClassSubstructureEquiv`,
  `ZFSet.relIsoEquivClassSubstructureEquiv`.
* `prop:levy_delta0_absoluteness`: `ZFSet.IsTransitiveClass`, `ZFSet.isTransitiveClass_iff`,
  `ZFSet.instIsTransitiveClassUniv`, `ZFSet.instIsTransitiveClassVonNeumann`,
  `ZFSet.IsTransitive.isTransitiveClass`, `ZFSet.isTransitiveClass_coe_iff`,
  `ZFSet.instIsExtensionalSubrelMem`, `ZFSet.isTransitiveClass_vonNeumann_one`,
  `ZFSet.not_isTransitiveClass_singleton_singleton_empty`,
  `ZFSet.exists_isTransitiveClass_and_exists_not_isTransitiveClass`,
  `ZFSet.IsTransitiveClass.forall_mem_imp_mem_iff_subset`,
  `ZFSet.IsTransitiveClass.forall_mem_iff_mem_iff_eq`,
  `ZFSet.IsTransitiveClass.forall_mem_notMem_iff_eq_empty`,
  `ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair`,
  `ZFSet.IsTransitiveClass.forall_mem_iff_eq_iff_eq_singleton`,
  `ZFSet.IsTransitiveClass.forall_mem_iff_mem_or_mem_iff_eq_union`,
  `ZFSet.IsTransitiveClass.forall_mem_iff_mem_and_mem_iff_eq_inter`,
  `ZFSet.IsTransitiveClass.forall_mem_iff_mem_and_notMem_iff_eq_sdiff`,
  `ZFSet.IsTransitiveClass.forall_mem_iff_exists_mem_iff_eq_sUnion`,
  `ZFSet.IsTransitiveClass.forall_mem_imp_forall_mem_iff_isTransitive`,
  `ZFSet.IsTransitiveClass.relativized_isOrdinal_iff_isOrdinal`.
* `thm:montague_levy_club_reflection`: `ZFSet.elementaryReflectingStages`,
  `ZFSet.elementaryReflectingStages_def`, `ZFSet.elementaryStageSubstructure`,
  `ZFSet.realize_formula_stageSubstructure_iff`,
  `ZFSet.realize_fin_formula_stageSubstructure_iff`,
  `ZFSet.realize_sentence_stageSubstructure_iff`,
  `ZFSet.elementarilyEquivalent_stageSubstructure`, `ZFSet.isElementary_stageSubstructure_sSup`,
  `ZFSet.sSup_mem_elementaryReflectingStages`,
  `ZFSet.exists_gt_isSuccLimit_mem_elementaryReflectingStages`,
  `ZFSet.exists_gt_isSuccLimit_stageSubstructure_realize_iff`,
  `ZFSet.cofinal_elementaryReflectingStages`, `ZFSet.not_bddAbove_elementaryReflectingStages`,
  `ZFSet.not_isElementary_bot_setTheory`, `ZFSet.not_mem_elementaryReflectingStages_zero`,
  `ZFSet.exists_mem_and_exists_notMem_elementaryReflectingStages`.
* `thm:countable_transitive_elementary_model`: `ZFSet.instInfiniteZFSet`,
  `ZFSet.aleph0_le_mk_zfset`, `ZFSet.isExtensional_subrel_of_isElementary`,
  `ZFSet.exists_countable_transitive_elementaryEmbedding_of_mk_le_aleph0`,
  `ZFSet.exists_countable_transitive_elementaryEmbedding`,
  `ZFSet.exists_countable_transitive_elementarilyEquivalent`.

## References

* Samuele Maschio, *Implicative models of intuitionistic set theory*, arXiv:2301.11740 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.Language

/-! ### The first-order language of set theory -/

/-- The arity-indexed family of relation symbols of the language of set theory, consisting of a
single binary relation symbol `mem`. -/
inductive setTheoryRel : ℕ → Type
  /-- The binary set-membership relation symbol $\dot{\in}$. -/
  | mem : setTheoryRel 2
  deriving DecidableEq

/-- The purely relational first-order language $\mathcal{L}_\in$ of set theory, with no function
symbols and a single binary relation symbol representing membership. -/
protected def setTheory : Language.{0, 0} :=
  ⟨fun _ ↦ Empty, setTheoryRel⟩
  deriving IsRelational

namespace setTheory

/-- The binary membership relation symbol $\dot{\in}$ of `FirstOrder.Language.setTheory`. -/
abbrev memSymb : Language.setTheory.Relations 2 := .mem

/-- Universal quantification over relation symbols of `Language.setTheory` reduces to `.mem`. -/
@[simp]
theorem forall_relations {P : ∀ (n) (_ : Language.setTheory.Relations n), Prop} :
    (∀ {n} (R), P n R) ↔ P 2 .mem :=
  ⟨fun h ↦ h _, fun h n R ↦ match n, R with | 2, .mem => h⟩

/-- Every binary relation symbol of `Language.setTheory` equals `memSymb`. -/
theorem relation_eq_memSymb : (R : Language.setTheory.Relations 2) → R = memSymb
  | .mem => rfl

/-- At each arity `n`, `Language.setTheory` has at most one relation symbol. -/
instance instSubsingletonRelations {n : ℕ} : Subsingleton (Language.setTheory.Relations n) :=
  ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩

/-- `Language.setTheory` has no nullary relation symbols. -/
instance instIsEmptyRelationsZero : IsEmpty (Language.setTheory.Relations 0) :=
  ⟨fun x ↦ by cases x⟩

/-- The total type of relation symbols of `Language.setTheory` has a unique element `⟨2, .mem⟩`. -/
instance instUniqueSigmaRelations : Unique (Σ n, Language.setTheory.Relations n) :=
  ⟨⟨⟨2, .mem⟩⟩, fun ⟨n, R⟩ ↦ match n, R with | 2, .mem => rfl⟩

/-- The total symbol type of `Language.setTheory` has a unique element. -/
instance instUniqueSymbols : Unique Language.setTheory.Symbols :=
  ⟨⟨Sum.inr default⟩, by
    simp only [Symbols, Sum.forall, reduceCtorEq, Sum.inr.injEq, IsEmpty.forall_iff, true_and]
    exact Unique.eq_default⟩

/-- The symbol type of `Language.setTheory` is countable. -/
instance instCountableSymbols : Countable Language.setTheory.Symbols := Finite.to_countable

/-- The cardinality of `Language.setTheory` is `1`. -/
@[simp]
theorem card_eq_one : Language.setTheory.card = 1 :=
  Cardinal.mk_eq_one Language.setTheory.Symbols

end setTheory

end FirstOrder.Language

universe u

namespace ZFSet

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal

/-! ### Canonical $\mathcal{L}_\in$-structure and induced substructures on `ZFSet` -/

/-- Canonical `Language.setTheory`-structure on `ZFSet.{u}`, interpreting `setTheory.memSymb` as
`∈`. -/
instance instStructureSetTheory : Language.setTheory.Structure ZFSet.{u} where
  RelMap | .mem, xs => xs 0 ∈ xs 1

/-- In `ZFSet.{u}`, `setTheory.memSymb` evaluates on `xs : Fin 2 → ZFSet.{u}` as `xs 0 ∈ xs 1`. -/
@[simp, grind =]
theorem relMap_setTheory_memSymb (xs : Fin 2 → ZFSet.{u}) :
    RelMap setTheory.memSymb xs ↔ xs 0 ∈ xs 1 :=
  Iff.rfl

/-- Because `Language.setTheory` is purely relational, any class `M : Set ZFSet.{u}` forms an
induced `Language.setTheory`-substructure of `ZFSet.{u}`. -/
def classSubstructure (M : Set ZFSet.{u}) : Language.setTheory.Substructure ZFSet.{u} where
  carrier := M
  fun_mem {_} f := isEmptyElim f

/-- Definitional unfolding of `ZFSet.classSubstructure`. -/
theorem classSubstructure_def (M : Set ZFSet.{u}) :
    classSubstructure M = ⟨M, fun {_} f ↦ isEmptyElim f⟩ := rfl

@[simp, grind =]
theorem mem_classSubstructure_iff {M : Set ZFSet.{u}} {x : ZFSet.{u}} :
    x ∈ classSubstructure M ↔ x ∈ M := Iff.rfl

@[simp, norm_cast]
theorem coe_classSubstructure (M : Set ZFSet.{u}) :
    (classSubstructure M : Set ZFSet.{u}) = M := rfl

@[simp]
theorem classSubstructure_le_iff {A B : Set ZFSet.{u}} :
    classSubstructure A ≤ classSubstructure B ↔ A ⊆ B := Iff.rfl

/-- `ZFSet.classSubstructure` is monotone with respect to class inclusion. -/
@[gcongr]
theorem classSubstructure_mono {A B : Set ZFSet.{u}} (h : A ⊆ B) :
    classSubstructure A ≤ classSubstructure B := h

/-- `ZFSet.classSubstructure` is injective on `Set ZFSet.{u}`. -/
theorem classSubstructure_injective : Function.Injective classSubstructure.{u} :=
  fun _ _ h ↦ congrArg SetLike.coe h

@[simp]
theorem classSubstructure_inj {A B : Set ZFSet.{u}} :
    classSubstructure A = classSubstructure B ↔ A = B := classSubstructure_injective.eq_iff

/-- Every `Language.setTheory`-substructure of `ZFSet.{u}` equals `classSubstructure` of its
carrier set. -/
@[simp]
theorem classSubstructure_coe_substructure (S : Language.setTheory.Substructure ZFSet.{u}) :
    classSubstructure (S : Set ZFSet.{u}) = S := Substructure.ext fun _ ↦ Iff.rfl

@[simp]
theorem classSubstructure_univ : classSubstructure (Set.univ : Set ZFSet.{u}) = ⊤ := rfl

@[simp]
theorem classSubstructure_empty : classSubstructure (∅ : Set ZFSet.{u}) = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ False.elim hx

/-- On any `Language.setTheory`-substructure `S` of `ZFSet.{u}`, `setTheory.memSymb` evaluates as
ambient membership. -/
@[simp, grind =]
theorem relMap_substructure_memSymb {S : Language.setTheory.Substructure ZFSet.{u}}
    (xs : Fin 2 → S) :
    RelMap setTheory.memSymb xs ↔ (xs 0 : ZFSet.{u}) ∈ (xs 1 : ZFSet.{u}) := Iff.rfl

/-- The induced `Language.setTheory`-substructure `(x, ∈)` of a ZFC set `x : ZFSet.{u}`. -/
def toSubstructure (x : ZFSet.{u}) : Language.setTheory.Substructure ZFSet.{u} :=
  classSubstructure (x : Set ZFSet.{u})

/-- Definitional unfolding of `ZFSet.toSubstructure`. -/
theorem toSubstructure_def (x : ZFSet.{u}) :
    x.toSubstructure = classSubstructure (x : Set ZFSet.{u}) := rfl

@[simp, grind =]
theorem mem_toSubstructure_iff {x y : ZFSet.{u}} : y ∈ x.toSubstructure ↔ y ∈ x := SetLike.mem_coe

@[simp]
theorem coe_toSubstructure (x : ZFSet.{u}) :
    (x.toSubstructure : Set ZFSet.{u}) = (x : Set ZFSet.{u}) := rfl

@[simp]
theorem toSubstructure_le_iff {x y : ZFSet.{u}} : x.toSubstructure ≤ y.toSubstructure ↔ x ⊆ y :=
  ZFSet.coe_subset_coe

/-- `ZFSet.toSubstructure` is monotone with respect to subset inclusion. -/
@[gcongr]
theorem toSubstructure_mono {x y : ZFSet.{u}} (h : x ⊆ y) :
    x.toSubstructure ≤ y.toSubstructure := toSubstructure_le_iff.mpr h

/-- `ZFSet.toSubstructure` is injective on `ZFSet.{u}`. -/
theorem toSubstructure_injective : Function.Injective toSubstructure.{u} :=
  fun _ _ h ↦ SetLike.coe_injective (classSubstructure_injective h)

@[simp]
theorem toSubstructure_inj {x y : ZFSet.{u}} : x.toSubstructure = y.toSubstructure ↔ x = y :=
  toSubstructure_injective.eq_iff

@[simp]
theorem toSubstructure_empty : (∅ : ZFSet.{u}).toSubstructure = ⊥ :=
  eq_bot_iff.mpr fun _ hy ↦ (notMem_empty _ (mem_toSubstructure_iff.mp hy)).elim

/-- The carrier type of `x.toSubstructure` has cardinal `Cardinal.lift.{u + 1, u} x.card`. -/
theorem cardinalMk_toSubstructure (x : ZFSet.{u}) :
    #(x.toSubstructure) = Cardinal.lift.{u + 1, u} x.card :=
  (Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ ↦ mem_toSubstructure_iff)).trans
    ZFSet.cardinalMk_coe_sort

/-- The induced `Language.setTheory`-substructure `(V_ α, ∈)` at cumulative stage `α`. -/
noncomputable def stageSubstructure (α : Ordinal.{u}) :
    Language.setTheory.Substructure ZFSet.{u} := (V_ α).toSubstructure

/-- Definitional unfolding of `ZFSet.stageSubstructure`. -/
theorem stageSubstructure_def (α : Ordinal.{u}) : stageSubstructure α = (V_ α).toSubstructure :=
  rfl

@[simp, grind =]
theorem mem_stageSubstructure_iff {α : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ stageSubstructure α ↔ x ∈ V_ α := mem_toSubstructure_iff

@[simp]
theorem coe_stageSubstructure (α : Ordinal.{u}) :
    (stageSubstructure α : Set ZFSet.{u}) = (V_ α : Set ZFSet.{u}) := rfl

@[simp]
theorem stageSubstructure_le_iff {α β : Ordinal.{u}} :
    stageSubstructure α ≤ stageSubstructure β ↔ α ≤ β :=
  toSubstructure_le_iff.trans vonNeumann_subset_vonNeumann_iff

/-- Cumulative stage substructures form a monotone family indexed by `Ordinal.{u}`. -/
theorem stageSubstructure_mono : Monotone stageSubstructure.{u} :=
  fun _ _ h ↦ stageSubstructure_le_iff.mpr h

/-- Cumulative stage substructures form a strictly monotone family indexed by `Ordinal.{u}`. -/
theorem stageSubstructure_strictMono : StrictMono stageSubstructure.{u} :=
  strictMono_of_le_iff_le fun _ _ ↦ stageSubstructure_le_iff.symm

@[simp]
theorem stageSubstructure_inj {α β : Ordinal.{u}} :
    stageSubstructure α = stageSubstructure β ↔ α = β :=
  stageSubstructure_strictMono.injective.eq_iff

@[simp]
theorem stageSubstructure_zero : stageSubstructure (0 : Ordinal.{u}) = ⊥ := by
  rw [stageSubstructure_def, vonNeumann_zero, toSubstructure_empty]

/-! ### Equivalence between membership relation isomorphisms and $\mathcal{L}_\in$-isomorphisms -/

/-- Any membership relation isomorphism between classes `A` and `B` lifts to a first-order
`Language.setTheory`-isomorphism between `classSubstructure A` and `classSubstructure B`. -/
noncomputable def classSubstructureEquivOfRelIso {A B : Set ZFSet.{u}}
    (e : Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ B)) :
    classSubstructure A ≃[Language.setTheory] classSubstructure B where
  toFun x := ⟨(e ⟨x.val, x.property⟩).val, (e ⟨x.val, x.property⟩).property⟩
  invFun y := ⟨(e.symm ⟨y.val, y.property⟩).val, (e.symm ⟨y.val, y.property⟩).property⟩
  left_inv x := Subtype.ext (congrArg Subtype.val (e.symm_apply_apply ⟨x.val, x.property⟩))
  right_inv y := Subtype.ext (congrArg Subtype.val (e.apply_symm_apply ⟨y.val, y.property⟩))
  map_fun' {_} f _ := isEmptyElim f
  map_rel' {n} R xs :=
    match n, R with
    | 2, .mem => e.map_rel_iff (a := ⟨(xs 0).val, (xs 0).property⟩) (b :=
        ⟨(xs 1).val, (xs 1).property⟩)

/-- Definitional characterization of `ZFSet.classSubstructureEquivOfRelIso`. -/
theorem classSubstructureEquivOfRelIso_def {A B : Set ZFSet.{u}}
    (e : Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ B)) :
    classSubstructureEquivOfRelIso e =
      { toFun := fun x ↦ ⟨(e ⟨x.val, x.property⟩).val, (e ⟨x.val, x.property⟩).property⟩
        invFun := fun y ↦ ⟨(e.symm ⟨y.val, y.property⟩).val, (e.symm ⟨y.val, y.property⟩).property⟩
        left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val
            (e.symm_apply_apply ⟨x.val, x.property⟩))
        right_inv := fun y ↦ Subtype.ext (congrArg Subtype.val
            (e.apply_symm_apply ⟨y.val, y.property⟩))
        map_fun' := fun {_} f _ ↦ isEmptyElim f
        map_rel' := fun {n} R xs ↦ match n, R with
          | 2, .mem => e.map_rel_iff (a := ⟨(xs 0).val, (xs 0).property⟩) (b :=
              ⟨(xs 1).val, (xs 1).property⟩) } :=
  rfl

@[simp]
theorem classSubstructureEquivOfRelIso_apply_coe {A B : Set ZFSet.{u}}
    (e : Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ B)) (x : classSubstructure A) :
    (classSubstructureEquivOfRelIso e x : ZFSet.{u}) = (e ⟨x.val, x.property⟩ : ZFSet.{u}) := rfl

@[simp]
theorem classSubstructureEquivOfRelIso_symm {A B : Set ZFSet.{u}}
    (e : Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ B)) :
    (classSubstructureEquivOfRelIso e).symm = classSubstructureEquivOfRelIso e.symm := rfl

@[simp]
theorem classSubstructureEquivOfRelIso_symm_apply_coe {A B : Set ZFSet.{u}}
    (e : Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ B)) (y : classSubstructure B) :
    ((classSubstructureEquivOfRelIso e).symm y : ZFSet.{u}) =
        (e.symm ⟨y.val, y.property⟩ : ZFSet.{u}) :=
  rfl

@[simp]
theorem classSubstructureEquivOfRelIso_refl (A : Set ZFSet.{u}) :
    classSubstructureEquivOfRelIso (RelIso.refl (Subrel (· ∈ ·) (· ∈ A))) =
      FirstOrder.Language.Equiv.refl Language.setTheory (classSubstructure A) := rfl

@[simp]
theorem classSubstructureEquivOfRelIso_trans {A B C : Set ZFSet.{u}}
    (e₁ : Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ B))
    (e₂ : Subrel (· ∈ ·) (· ∈ B) ≃r Subrel (· ∈ ·) (· ∈ C)) :
    classSubstructureEquivOfRelIso (e₁.trans e₂) =
      (classSubstructureEquivOfRelIso e₂).comp (classSubstructureEquivOfRelIso e₁) := rfl

/-- Any first-order `Language.setTheory`-isomorphism between `classSubstructure A` and
`classSubstructure B` induces a membership relation isomorphism between `A` and `B`. -/
noncomputable def relIsoOfClassSubstructureEquiv {A B : Set ZFSet.{u}}
    (e : classSubstructure A ≃[Language.setTheory] classSubstructure B) :
    Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ B) where
  toFun x := ⟨(e ⟨x.val, x.property⟩).val, (e ⟨x.val, x.property⟩).property⟩
  invFun y := ⟨(e.symm ⟨y.val, y.property⟩).val, (e.symm ⟨y.val, y.property⟩).property⟩
  left_inv x := Subtype.ext (congrArg Subtype.val (e.symm_apply_apply ⟨x.val, x.property⟩))
  right_inv y := Subtype.ext (congrArg Subtype.val (e.apply_symm_apply ⟨y.val, y.property⟩))
  map_rel_iff' {a b} := e.map_rel setTheory.memSymb ![⟨a.val, a.property⟩, ⟨b.val, b.property⟩]

/-- Definitional characterization of `ZFSet.relIsoOfClassSubstructureEquiv`. -/
theorem relIsoOfClassSubstructureEquiv_def {A B : Set ZFSet.{u}}
    (e : classSubstructure A ≃[Language.setTheory] classSubstructure B) :
    relIsoOfClassSubstructureEquiv e =
      { toFun := fun x ↦ ⟨(e ⟨x.val, x.property⟩).val, (e ⟨x.val, x.property⟩).property⟩
        invFun := fun y ↦ ⟨(e.symm ⟨y.val, y.property⟩).val, (e.symm ⟨y.val, y.property⟩).property⟩
        left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val
            (e.symm_apply_apply ⟨x.val, x.property⟩))
        right_inv := fun y ↦ Subtype.ext (congrArg Subtype.val
            (e.apply_symm_apply ⟨y.val, y.property⟩))
        map_rel_iff' := fun {a b} ↦
            e.map_rel setTheory.memSymb ![⟨a.val, a.property⟩, ⟨b.val, b.property⟩] } :=
  rfl

@[simp]
theorem relIsoOfClassSubstructureEquiv_apply_coe {A B : Set ZFSet.{u}}
    (e : classSubstructure A ≃[Language.setTheory] classSubstructure B) (x : A) :
    (relIsoOfClassSubstructureEquiv e x : ZFSet.{u}) = (e ⟨x.val, x.property⟩ : ZFSet.{u}) := rfl

@[simp]
theorem relIsoOfClassSubstructureEquiv_symm {A B : Set ZFSet.{u}}
    (e : classSubstructure A ≃[Language.setTheory] classSubstructure B) :
    (relIsoOfClassSubstructureEquiv e).symm = relIsoOfClassSubstructureEquiv e.symm := rfl

@[simp]
theorem relIsoOfClassSubstructureEquiv_symm_apply_coe {A B : Set ZFSet.{u}}
    (e : classSubstructure A ≃[Language.setTheory] classSubstructure B) (y : B) :
    ((relIsoOfClassSubstructureEquiv e).symm y : ZFSet.{u}) =
        (e.symm ⟨y.val, y.property⟩ : ZFSet.{u}) :=
  rfl

/-- Canonical bijection between membership relation isomorphisms on `A, B : Set ZFSet.{u}` and
first-order `Language.setTheory`-isomorphisms between `classSubstructure A` and
`classSubstructure B`. -/
noncomputable def relIsoEquivClassSubstructureEquiv (A B : Set ZFSet.{u}) :
    (Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ B)) ≃
      (classSubstructure A ≃[Language.setTheory] classSubstructure B) where
  toFun := classSubstructureEquivOfRelIso
  invFun := relIsoOfClassSubstructureEquiv
  left_inv _ := RelIso.ext fun _ ↦ rfl
  right_inv _ := FirstOrder.Language.Equiv.ext fun _ ↦ rfl

/-- Definitional characterization of `ZFSet.relIsoEquivClassSubstructureEquiv`. -/
theorem relIsoEquivClassSubstructureEquiv_def (A B : Set ZFSet.{u}) :
    relIsoEquivClassSubstructureEquiv A B =
      { toFun := classSubstructureEquivOfRelIso
        invFun := relIsoOfClassSubstructureEquiv
        left_inv := fun _ ↦ RelIso.ext fun _ ↦ rfl
        right_inv := fun _ ↦ FirstOrder.Language.Equiv.ext fun _ ↦ rfl } := rfl

@[simp]
theorem relIsoEquivClassSubstructureEquiv_apply {A B : Set ZFSet.{u}}
    (e : Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ B)) :
    relIsoEquivClassSubstructureEquiv A B e = classSubstructureEquivOfRelIso e := rfl

@[simp]
theorem relIsoEquivClassSubstructureEquiv_symm_apply {A B : Set ZFSet.{u}}
    (e : classSubstructure A ≃[Language.setTheory] classSubstructure B) :
    (relIsoEquivClassSubstructureEquiv A B).symm e = relIsoOfClassSubstructureEquiv e := rfl

/-! ### Transitive classes and $\Delta_0$-absoluteness -/

/-- A class `M : Set ZFSet.{u}` is *transitive* if every member of an element of `M` also belongs
to `M`. -/
class IsTransitiveClass (M : Set ZFSet.{u}) : Prop where
  /-- Elements of members of `M` belong to `M`. -/
  mem_of_mem : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ∈ x → y ∈ M

/-- Characterization of `ZFSet.IsTransitiveClass` by membership transitivity. -/
@[simp, grind =]
theorem isTransitiveClass_iff {M : Set ZFSet.{u}} :
    IsTransitiveClass M ↔ ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ∈ x → y ∈ M :=
  ⟨fun h ↦ h.mem_of_mem, fun h ↦ ⟨h⟩⟩

/-- Every element of a transitive class `M` has all of its members inside `M`. -/
theorem IsTransitiveClass.subset_of_mem {M : Set ZFSet.{u}} [IsTransitiveClass M]
    {x : ZFSet.{u}} (hx : x ∈ M) : (x : Set ZFSet.{u}) ⊆ M :=
  fun _ hy ↦ IsTransitiveClass.mem_of_mem hx hy

/-- The universal class `Set.univ : Set ZFSet.{u}` is transitive. -/
instance instIsTransitiveClassUniv : IsTransitiveClass (Set.univ : Set ZFSet.{u}) where
  mem_of_mem _ _ _ _ := trivial

/-- The empty class `∅ : Set ZFSet.{u}` is transitive. -/
instance instIsTransitiveClassEmpty : IsTransitiveClass (∅ : Set ZFSet.{u}) where
  mem_of_mem _ hx := False.elim hx

/-- Every ZFC set `T` coerced to `Set ZFSet.{u}` forms a transitive class if and only if
`T.IsTransitive`. -/
theorem isTransitiveClass_coe_iff {T : ZFSet.{u}} :
    IsTransitiveClass (T : Set ZFSet.{u}) ↔ T.IsTransitive :=
  ⟨fun h ↦ isTransitive_iff_mem_trans.mpr fun hy hx ↦ h.mem_of_mem hx hy,
    fun h ↦ ⟨fun _ hx _ hy ↦ h.mem_trans hy hx⟩⟩

/-- Every transitive ZFC set `T` induces a transitive class `(T : Set ZFSet.{u})`. -/
theorem IsTransitive.isTransitiveClass {T : ZFSet.{u}} (hT : T.IsTransitive) :
    IsTransitiveClass (T : Set ZFSet.{u}) := isTransitiveClass_coe_iff.mpr hT

/-- Every cumulative stage `V_ α` coerced to `Set ZFSet.{u}` is a transitive class. -/
instance instIsTransitiveClassVonNeumann (α : Ordinal.{u}) :
    IsTransitiveClass (V_ α : Set ZFSet.{u}) := (isTransitive_vonNeumann α).isTransitiveClass

/-- Restricting set membership `∈` to any transitive class `M` yields an extensional binary
relation. -/
instance instIsExtensionalSubrelMem (M : Set ZFSet.{u}) [IsTransitiveClass M] :
    Relation.IsExtensional (Subrel ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ M)) :=
  isExtensional_subrel_of_transitive fun _ hx _ hy ↦ IsTransitiveClass.mem_of_mem hx hy

/-- Positive benchmark: `(V_ 1 : Set ZFSet.{u})` is a transitive class. -/
theorem isTransitiveClass_vonNeumann_one :
    IsTransitiveClass (V_ (1 : Ordinal.{u}) : Set ZFSet.{u}) := inferInstance

/-- Negative benchmark: the singleton class `{ {∅} } : Set ZFSet.{u}` is not transitive. -/
theorem not_isTransitiveClass_singleton_singleton_empty :
    ¬ IsTransitiveClass ({({∅} : ZFSet.{u})} : Set ZFSet.{u}) := by
  intro h
  have hmem : (∅ : ZFSet.{u}) ∈ ({({∅} : ZFSet.{u})} : Set ZFSet.{u}) :=
    h.mem_of_mem (Set.mem_singleton ({∅} : ZFSet.{u})) (mem_singleton.mpr rfl)
  have heq : (∅ : ZFSet.{u}) = {∅} := Set.mem_singleton_iff.mp hmem
  have h0 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.mpr rfl
  rw [← heq] at h0
  exact notMem_empty (∅ : ZFSet.{u}) h0

/-- Non-vacuity and non-tautology witness for `ZFSet.IsTransitiveClass` on `Set ZFSet.{u}`. -/
theorem exists_isTransitiveClass_and_exists_not_isTransitiveClass :
    (∃ M : Set ZFSet.{u}, IsTransitiveClass M) ∧ (∃ M : Set ZFSet.{u}, ¬ IsTransitiveClass M) :=
  ⟨⟨(V_ (1 : Ordinal.{u}) : Set ZFSet.{u}), isTransitiveClass_vonNeumann_one⟩,
    ⟨{({∅} : ZFSet.{u})}, not_isTransitiveClass_singleton_singleton_empty⟩⟩

namespace IsTransitiveClass

section Absoluteness

variable {M : Set ZFSet.{u}} [IsTransitiveClass M]

/-- $\Delta_0$-absoluteness of inclusion: for `x ∈ M`, bounded inclusion over `M` is equivalent to
ambient inclusion `x ⊆ y`. -/
theorem forall_mem_imp_mem_iff_subset {x y : ZFSet.{u}} (hx : x ∈ M) :
    (∀ w ∈ M, w ∈ x → w ∈ y) ↔ x ⊆ y :=
  ⟨fun h w hwx ↦ h w (mem_of_mem hx hwx) hwx, fun h _ _ hwx ↦ h hwx⟩

/-- $\Delta_0$-absoluteness of extensional equality: for `x, y ∈ M`, having the same members inside
`M` is equivalent to `x = y`. -/
theorem forall_mem_iff_mem_iff_eq {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    (∀ w ∈ M, w ∈ x ↔ w ∈ y) ↔ x = y := by
  refine ⟨fun h ↦ subset_antisymm ?_ ?_, ?_⟩
  · exact (forall_mem_imp_mem_iff_subset hx).mp fun w hw hwx ↦ (h w hw).mp hwx
  · exact (forall_mem_imp_mem_iff_subset hy).mp fun w hw hwy ↦ (h w hw).mpr hwy
  · rintro rfl _ _
    exact Iff.rfl

/-- $\Delta_0$-absoluteness of the empty set: for `z ∈ M`, having no members in `M` is equivalent
to `z = ∅`. -/
theorem forall_mem_notMem_iff_eq_empty {z : ZFSet.{u}} (hz : z ∈ M) :
    (∀ w ∈ M, w ∉ z) ↔ z = ∅ :=
  ⟨fun h ↦ (eq_empty z).mpr fun w hwz ↦ h w (mem_of_mem hz hwz) hwz,
    fun h w _ ↦ h ▸ notMem_empty w⟩

/-- $\Delta_0$-absoluteness of unordered pairs: for `x, y, z ∈ M`, satisfying the pair membership
condition over `M` is equivalent to `z = {x, y}`. -/
theorem forall_mem_iff_eq_or_eq_iff_eq_pair {x y z : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    (∀ w ∈ M, w ∈ z ↔ w = x ∨ w = y) ↔ z = {x, y} := by
  refine ⟨fun h ↦ ZFSet.ext fun w ↦ ?_, ?_⟩
  · rw [mem_pair]
    refine ⟨fun hwz ↦ (h w (mem_of_mem hz hwz)).mp hwz, ?_⟩
    rintro (rfl | rfl)
    · exact (h w hx).mpr (Or.inl rfl)
    · exact (h w hy).mpr (Or.inr rfl)
  · rintro rfl w _
    exact mem_pair

/-- $\Delta_0$-absoluteness of singletons: for `x, z ∈ M`, satisfying the singleton membership
condition over `M` is equivalent to `z = {x}`. -/
theorem forall_mem_iff_eq_iff_eq_singleton {x z : ZFSet.{u}} (hx : x ∈ M) (hz : z ∈ M) :
    (∀ w ∈ M, w ∈ z ↔ w = x) ↔ z = {x} := by
  simpa [or_self, pair_eq_singleton] using forall_mem_iff_eq_or_eq_iff_eq_pair hx hx hz

/-- $\Delta_0$-absoluteness of binary union: for `x, y, z ∈ M`, satisfying the union membership
condition over `M` is equivalent to `z = x ∪ y`. -/
theorem forall_mem_iff_mem_or_mem_iff_eq_union {x y z : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    (∀ w ∈ M, w ∈ z ↔ w ∈ x ∨ w ∈ y) ↔ z = x ∪ y := by
  refine ⟨fun h ↦ ZFSet.ext fun w ↦ ?_, ?_⟩
  · rw [mem_union]
    refine ⟨fun hwz ↦ (h w (mem_of_mem hz hwz)).mp hwz, ?_⟩
    rintro (hwx | hwy)
    · exact (h w (mem_of_mem hx hwx)).mpr (Or.inl hwx)
    · exact (h w (mem_of_mem hy hwy)).mpr (Or.inr hwy)
  · rintro rfl w _
    exact mem_union

/-- $\Delta_0$-absoluteness of binary intersection: for `x, z ∈ M` and any `y : ZFSet.{u}`,
satisfying the intersection membership condition over `M` is equivalent to `z = x ∩ y`. -/
theorem forall_mem_iff_mem_and_mem_iff_eq_inter {x y z : ZFSet.{u}} (hx : x ∈ M) (hz : z ∈ M) :
    (∀ w ∈ M, w ∈ z ↔ w ∈ x ∧ w ∈ y) ↔ z = x ∩ y := by
  refine ⟨fun h ↦ ZFSet.ext fun w ↦ ?_, ?_⟩
  · rw [mem_inter]
    exact ⟨fun hwz ↦ (h w (mem_of_mem hz hwz)).mp hwz,
      fun hxy ↦ (h w (mem_of_mem hx hxy.1)).mpr hxy⟩
  · rintro rfl w _
    exact mem_inter

/-- $\Delta_0$-absoluteness of set difference: for `x, z ∈ M` and any `y : ZFSet.{u}`, satisfying
the set-difference membership condition over `M` is equivalent to `z = x \ y`. -/
theorem forall_mem_iff_mem_and_notMem_iff_eq_sdiff {x y z : ZFSet.{u}} (hx : x ∈ M) (hz : z ∈ M) :
    (∀ w ∈ M, w ∈ z ↔ w ∈ x ∧ w ∉ y) ↔ z = x \ y := by
  refine ⟨fun h ↦ ZFSet.ext fun w ↦ ?_, ?_⟩
  · rw [mem_sdiff]
    exact ⟨fun hwz ↦ (h w (mem_of_mem hz hwz)).mp hwz,
      fun hxy ↦ (h w (mem_of_mem hx hxy.1)).mpr hxy⟩
  · rintro rfl w _
    exact mem_sdiff

/-- $\Delta_0$-absoluteness of arbitrary union: for `x, z ∈ M`, satisfying the relativized union
condition over `M` is equivalent to `z = ⋃₀ x`. -/
theorem forall_mem_iff_exists_mem_iff_eq_sUnion {x z : ZFSet.{u}} (hx : x ∈ M) (hz : z ∈ M) :
    (∀ w ∈ M, w ∈ z ↔ ∃ u ∈ M, u ∈ x ∧ w ∈ u) ↔ z = ⋃₀ x := by
  refine ⟨fun h ↦ ZFSet.ext fun w ↦ ?_, ?_⟩
  · rw [mem_sUnion]
    refine ⟨fun hwz ↦ ?_, ?_⟩
    · obtain ⟨u, _, hux, hwu⟩ := (h w (mem_of_mem hz hwz)).mp hwz
      exact ⟨u, hux, hwu⟩
    · rintro ⟨u, hux, hwu⟩
      have huM : u ∈ M := mem_of_mem hx hux
      exact (h w (mem_of_mem huM hwu)).mpr ⟨u, huM, hux, hwu⟩
  · rintro rfl w _
    rw [mem_sUnion]
    exact ⟨fun ⟨u, hux, hwu⟩ ↦ ⟨u, mem_of_mem hx hux, hux, hwu⟩,
      fun ⟨u, _, hux, hwu⟩ ↦ ⟨u, hux, hwu⟩⟩

/-- $\Delta_0$-absoluteness of set transitivity: for `x ∈ M`, relativized transitivity inside `M`
is equivalent to `x.IsTransitive`. -/
theorem forall_mem_imp_forall_mem_iff_isTransitive {x : ZFSet.{u}} (hx : x ∈ M) :
    (∀ y ∈ M, y ∈ x → ∀ w ∈ M, w ∈ y → w ∈ x) ↔ x.IsTransitive := by
  rw [isTransitive_iff_mem_trans]
  refine ⟨fun h w y hwy hyx ↦ ?_, fun h _ _ hyx _ _ hwy ↦ h hwy hyx⟩
  have hyM : y ∈ M := mem_of_mem hx hyx
  exact h y hyM hyx w (mem_of_mem hyM hwy) hwy

/-- $\Delta_0$-absoluteness of von Neumann ordinals: for `x ∈ M`, relativized transitivity together
with relativized transitivity of membership on `x` inside `M` is equivalent to `x.IsOrdinal`. -/
theorem relativized_isOrdinal_iff_isOrdinal {x : ZFSet.{u}} (hx : x ∈ M) :
    ((∀ y ∈ M, y ∈ x → ∀ w ∈ M, w ∈ y → w ∈ x) ∧
        (∀ a ∈ M, a ∈ x → ∀ b ∈ M, b ∈ x → ∀ c ∈ M, c ∈ x → a ∈ b → b ∈ c → a ∈ c)) ↔
      x.IsOrdinal := by
  rw [isOrdinal_iff_isTrans, forall_mem_imp_forall_mem_iff_isTransitive hx]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun a b c hab hbc ↦ ?_⟩, ?_⟩
  · exact h a.val (mem_of_mem hx a.property) a.property b.val
      (mem_of_mem hx b.property) b.property c.val (mem_of_mem hx c.property) c.property
      hab hbc
  · rintro ⟨htr⟩ a _ hax b _ hbx c _ hcx hab hbc
    exact @htr ⟨a, hax⟩ ⟨b, hbx⟩ ⟨c, hcx⟩ hab hbc

end Absoluteness

end IsTransitiveClass

/-! ### Montague–Lévy club reflection theorem -/

/-- The class $C_{\mathrm{elem}} = \{\alpha \in \mathrm{Ord} \mid (V_\alpha, \in) \preceq
(V, \in)\}$ of ordinals whose cumulative stages form elementary substructures of `ZFSet.{u}`. -/
def elementaryReflectingStages : Set Ordinal.{u} :=
  {α : Ordinal.{u} | (stageSubstructure α).IsElementary}

/-- Definitional unfolding of `ZFSet.elementaryReflectingStages`. -/
theorem elementaryReflectingStages_def :
    elementaryReflectingStages.{u} = {α : Ordinal.{u} | (stageSubstructure α).IsElementary} := rfl

@[simp, grind =]
theorem mem_elementaryReflectingStages_iff {α : Ordinal.{u}} :
    α ∈ elementaryReflectingStages ↔ (stageSubstructure α).IsElementary := Iff.rfl

/-- Bundles `stageSubstructure α` as a `Language.setTheory.ElementarySubstructure ZFSet.{u}` when
`α ∈ elementaryReflectingStages`. -/
noncomputable def elementaryStageSubstructure {α : Ordinal.{u}}
    (hα : α ∈ elementaryReflectingStages) :
    Language.setTheory.ElementarySubstructure ZFSet.{u} := ⟨stageSubstructure α, hα⟩

/-- Definitional characterization of `ZFSet.elementaryStageSubstructure`. -/
theorem elementaryStageSubstructure_def {α : Ordinal.{u}} (hα : α ∈ elementaryReflectingStages) :
    elementaryStageSubstructure hα = ⟨stageSubstructure α, hα⟩ := rfl

@[simp]
theorem coe_elementaryStageSubstructure {α : Ordinal.{u}} (hα : α ∈ elementaryReflectingStages) :
    ((elementaryStageSubstructure hα : Language.setTheory.Substructure ZFSet.{u})) =
      stageSubstructure α := rfl

/-- Formula reflection for any `α ∈ elementaryReflectingStages` and index type `ι`. -/
theorem realize_formula_stageSubstructure_iff {α : Ordinal.{u}}
    (hα : α ∈ elementaryReflectingStages) {ι : Type*} (φ : Language.setTheory.Formula ι)
    (a : ι → stageSubstructure α) :
    φ.Realize a ↔ φ.Realize (((↑) : stageSubstructure α → ZFSet.{u}) ∘ a) :=
  ((elementaryStageSubstructure hα).subtype.map_formula φ a).symm

/-- Formula reflection on `Fin n`-tuples for any `α ∈ elementaryReflectingStages`. -/
theorem realize_fin_formula_stageSubstructure_iff {α : Ordinal.{u}}
    (hα : α ∈ elementaryReflectingStages) {n : ℕ} (φ : Language.setTheory.Formula (Fin n))
    (a : Fin n → stageSubstructure α) :
    φ.Realize a ↔ φ.Realize (((↑) : stageSubstructure α → ZFSet.{u}) ∘ a) :=
  realize_formula_stageSubstructure_iff hα φ a

/-- Sentence reflection for any `α ∈ elementaryReflectingStages`. -/
theorem realize_sentence_stageSubstructure_iff {α : Ordinal.{u}}
    (hα : α ∈ elementaryReflectingStages) (σ : Language.setTheory.Sentence) :
    stageSubstructure α ⊨ σ ↔ ZFSet.{u} ⊨ σ :=
  (elementaryStageSubstructure hα).realize_sentence σ

/-- Any reflecting cumulative stage `stageSubstructure α` is elementarily equivalent to
`ZFSet.{u}`. -/
theorem elementarilyEquivalent_stageSubstructure {α : Ordinal.{u}}
    (hα : α ∈ elementaryReflectingStages) :
    stageSubstructure α ≅[Language.setTheory] ZFSet.{u} :=
  (elementaryStageSubstructure hα).elementarilyEquivalent

private lemma exists_fin_upper_bound {β : Type*} [LinearOrder β] [Nonempty β] :
    ∀ {n : ℕ} (f : Fin n → β), ∃ m : β, ∀ i : Fin n, f i ≤ m
  | 0, _ => let ⟨m₀⟩ := ‹Nonempty β›; ⟨m₀, fun i ↦ Fin.elim0 i⟩
  | n + 1, f => by
    obtain ⟨m, hm⟩ := exists_fin_upper_bound (f ∘ Fin.castSucc)
    exact ⟨max m (f (Fin.last n)), Fin.lastCases (le_max_right _ _) fun i ↦
      (hm i).trans (le_max_left _ _)⟩

private lemma realize_congr_empty {n : ℕ} (φ : Language.setTheory.BoundedFormula Empty n)
    (v₁ v₂ : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    φ.Realize v₁ xs ↔ φ.Realize v₂ xs := by
  rw [Subsingleton.elim v₁ v₂]

/-- **Montague–Lévy club reflection (part 1: directed / bounded supremum closure)**: for any
nonempty bounded set `T : Set Ordinal.{u}`, if `(stageSubstructure α).IsElementary` for every
`α ∈ T`, then `(stageSubstructure (sSup T)).IsElementary`. -/
theorem isElementary_stageSubstructure_sSup {T : Set Ordinal.{u}} (hT_ne : T.Nonempty)
    (hT_bdd : BddAbove T) (hT : ∀ α ∈ T, (stageSubstructure α).IsElementary) :
    (stageSubstructure (sSup T)).IsElementary := by
  apply Substructure.isElementary_of_exists
  intro n φ x a hφ
  have hne : Nonempty T := hT_ne.to_subtype
  have hex : ∀ i : Fin n, ∃ t : T, (x i : ZFSet.{u}).rank < t.val := by
    intro i
    obtain ⟨α, hαT, hα⟩ := (lt_csSup_iff hT_bdd hT_ne).mp
      (mem_vonNeumann.mp (mem_stageSubstructure_iff.mp (x i).property))
    exact ⟨⟨α, hαT⟩, hα⟩
  choose t ht using hex
  obtain ⟨t_max, ht_max⟩ := exists_fin_upper_bound t
  let α : Ordinal.{u} := t_max.val
  have hα_le : α ≤ sSup T := le_csSup hT_bdd t_max.property
  let E : Language.setTheory.ElementarySubstructure ZFSet.{u} :=
      ⟨stageSubstructure α, hT α t_max.property⟩
  let xE : Fin n → E := fun i ↦
    ⟨(x i).val, mem_stageSubstructure_iff.mpr (mem_vonNeumann.mpr ((ht i).trans_le (ht_max i)))⟩
  have hx_eq : E.subtype ∘ xE = ((↑) : stageSubstructure (sSup T) → ZFSet.{u}) ∘ x := rfl
  have hexM : φ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xE) :=
    BoundedFormula.realize_ex.mpr ⟨a, hx_eq ▸ (realize_congr_empty φ _ _ _).mp hφ⟩
  obtain ⟨c, hc⟩ :=
    BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula φ.ex Empty.elim xE).mp hexM)
  have hcM : φ.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ Fin.snoc xE c) :=
    (E.subtype.map_boundedFormula φ Empty.elim (Fin.snoc xE c)).mpr hc
  rw [Fin.comp_snoc, hx_eq] at hcM
  exact ⟨⟨c.val, stageSubstructure_mono hα_le c.property⟩, (realize_congr_empty φ _ _ _).mp hcM⟩

/-- The collection `ZFSet.elementaryReflectingStages` is closed under nonempty bounded suprema. -/
theorem sSup_mem_elementaryReflectingStages {T : Set Ordinal.{u}} (hT_ne : T.Nonempty)
    (hT_bdd : BddAbove T) (hT : T ⊆ elementaryReflectingStages) :
    sSup T ∈ elementaryReflectingStages :=
  isElementary_stageSubstructure_sSup hT_ne hT_bdd hT

private noncomputable def witnessRankBound {n : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty (n + 1)) (xs : Fin n → ZFSet.{u}) :
    Ordinal.{u} :=
  sInf {γ : Ordinal.{u} | ∃ b : ZFSet.{u}, φ.Realize Empty.elim (Fin.snoc xs b) ∧ b.rank = γ} + 1

private lemma exists_lt_witnessRankBound {n : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty (n + 1)) (xs : Fin n → ZFSet.{u})
    {v : Empty → ZFSet.{u}} {a : ZFSet.{u}} (ha : φ.Realize v (Fin.snoc xs a)) :
    ∃ b : ZFSet.{u}, φ.Realize v (Fin.snoc xs b) ∧ b.rank < witnessRankBound φ xs := by
  rw [Subsingleton.elim v Empty.elim] at ha ⊢
  let S : Set Ordinal.{u} :=
    {γ : Ordinal.{u} | ∃ b : ZFSet.{u}, φ.Realize Empty.elim (Fin.snoc xs b) ∧ b.rank = γ}
  obtain ⟨b, hb, hrank⟩ := csInf_mem (⟨a.rank, a, ha, rfl⟩ : S.Nonempty)
  exact ⟨b, hb, hrank ▸ Order.lt_add_one_iff.mpr le_rfl⟩

private abbrev reflectingStepIndex (δ : Ordinal.{u}) : Type u :=
  Σ p : ULift.{u} (Σ n : ℕ, Language.setTheory.BoundedFormula Empty (n + 1)),
    ULift.{u} (Fin p.down.1) → Shrink.{u} (V_ δ)

private noncomputable def nextReflectingStep (δ : Ordinal.{u}) : Ordinal.{u} :=
  max (δ + 1)
    (⨆ q : reflectingStepIndex δ,
      witnessRankBound q.1.down.2 fun i ↦ ((equivShrink.{u} (V_ δ)).symm (q.2 ⟨i⟩)).val)

private lemma lt_nextReflectingStep (δ : Ordinal.{u}) : δ < nextReflectingStep δ :=
  (Order.lt_add_one_iff.mpr le_rfl).trans_le (le_max_left _ _)

private lemma witnessRankBound_le_nextReflectingStep {δ : Ordinal.{u}} {n : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty (n + 1)) (x : Fin n → stageSubstructure δ) :
    witnessRankBound φ (((↑) : stageSubstructure δ → ZFSet.{u}) ∘ x) ≤ nextReflectingStep δ := by
  let q : reflectingStepIndex δ :=
    ⟨ULift.up ⟨n, φ⟩, fun j ↦
      equivShrink.{u} (V_ δ) ⟨(x j.down).val, mem_stageSubstructure_iff.mp (x j.down).property⟩⟩
  have hfun :
      (fun i : Fin n ↦ ((equivShrink.{u} (V_ δ)).symm (q.2 ⟨i⟩)).val) =
        (((↑) : stageSubstructure δ → ZFSet.{u}) ∘ x) :=
    funext fun i ↦ congrArg Subtype.val ((equivShrink.{u} (V_ δ)).symm_apply_apply _)
  rw [← hfun]
  exact (le_ciSup Ordinal.bddAbove_of_small q).trans (le_max_right _ _)

private noncomputable def reflectingChain (β : Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => β + 1
  | k + 1 => nextReflectingStep (reflectingChain β k)

private lemma reflectingChain_strictMono (β : Ordinal.{u}) : StrictMono (reflectingChain β) :=
  strictMono_nat_of_lt_succ fun k ↦ lt_nextReflectingStep (reflectingChain β k)

/-- **Montague–Lévy club reflection (part 2: cofinal limit reflecting stages)**: for every ordinal
`β : Ordinal.{u}`, there exists a limit ordinal `α > β` in `elementaryReflectingStages`. -/
theorem exists_gt_isSuccLimit_mem_elementaryReflectingStages (β : Ordinal.{u}) :
    ∃ α : Ordinal.{u}, β < α ∧ Order.IsSuccLimit α ∧ α ∈ elementaryReflectingStages := by
  let α : Ordinal.{u} := ⨆ k : ULift.{u} ℕ, reflectingChain β k.down
  have hbdd : BddAbove (Set.range fun k : ULift.{u} ℕ ↦ reflectingChain β k.down) :=
    Ordinal.bddAbove_of_small
  have hle_sup : ∀ k : ℕ, reflectingChain β k ≤ α := fun k ↦ le_ciSup hbdd (ULift.up k)
  have hβ_lt : β < α := (Order.lt_add_one_iff.mpr le_rfl).trans_le (hle_sup 0)
  have hlim : Order.IsSuccLimit α := by
    rw [Order.isSuccLimit_iff_of_orderBot]
    refine ⟨(zero_le.trans_lt hβ_lt).ne', Order.isSuccPrelimit_of_succ_lt ?_⟩
    intro γ hγ
    obtain ⟨⟨k⟩, hk⟩ := (lt_ciSup_iff hbdd).mp hγ
    exact (Order.succ_le_of_lt hk).trans_lt
      ((lt_nextReflectingStep (reflectingChain β k)).trans_le (hle_sup (k + 1)))
  refine ⟨α, hβ_lt, hlim, Substructure.isElementary_of_exists _ ?_⟩
  intro n φ x a hφ
  have hex : ∀ i : Fin n, ∃ k : ℕ, (x i : ZFSet.{u}).rank < reflectingChain β k := by
    intro i
    obtain ⟨⟨k⟩, hk⟩ :=
      (lt_ciSup_iff hbdd).mp (mem_vonNeumann.mp (mem_stageSubstructure_iff.mp (x i).property))
    exact ⟨k, hk⟩
  choose ks hks using hex
  obtain ⟨k, hk⟩ := exists_fin_upper_bound ks
  let xk : Fin n → stageSubstructure (reflectingChain β k) := fun i ↦
    ⟨(x i).val, mem_stageSubstructure_iff.mpr <| mem_vonNeumann.mpr <|
      (hks i).trans_le ((reflectingChain_strictMono β).monotone (hk i))⟩
  obtain ⟨b, hb, hbrank⟩ :=
    exists_lt_witnessRankBound φ (((↑) : stageSubstructure α → ZFSet.{u}) ∘ x) hφ
  have hble : b.rank < α :=
    hbrank.trans_le <| (witnessRankBound_le_nextReflectingStep φ xk).trans (hle_sup (k + 1))
  exact ⟨⟨b, mem_stageSubstructure_iff.mpr (mem_vonNeumann.mpr hble)⟩, hb⟩

/-- **Montague–Lévy club reflection with explicit formula equivalence**: for every ordinal
`β : Ordinal.{u}`, there exists a limit ordinal `α > β` in `elementaryReflectingStages` at which
every `n`-ary `Language.setTheory`-formula reflects between `stageSubstructure α` and `ZFSet.{u}`.
-/
theorem exists_gt_isSuccLimit_stageSubstructure_realize_iff (β : Ordinal.{u}) :
    ∃ α : Ordinal.{u}, β < α ∧ Order.IsSuccLimit α ∧ α ∈ elementaryReflectingStages ∧
      ∀ (n : ℕ) (φ : Language.setTheory.Formula (Fin n)) (a : Fin n → stageSubstructure α),
        φ.Realize a ↔ φ.Realize (((↑) : stageSubstructure α → ZFSet.{u}) ∘ a) := by
  obtain ⟨α, hβ, hlim, hα⟩ := exists_gt_isSuccLimit_mem_elementaryReflectingStages β
  exact ⟨α, hβ, hlim, hα, fun _ φ a ↦ realize_fin_formula_stageSubstructure_iff hα φ a⟩

/-- The collection `ZFSet.elementaryReflectingStages` is cofinal in `Ordinal.{u}`. -/
theorem cofinal_elementaryReflectingStages : IsCofinal elementaryReflectingStages.{u} :=
  fun β ↦
    let ⟨α, hβ, _, hα⟩ := exists_gt_isSuccLimit_mem_elementaryReflectingStages β
    ⟨α, hα, hβ.le⟩

/-- The collection `ZFSet.elementaryReflectingStages` is unbounded above in `Ordinal.{u}`. -/
theorem not_bddAbove_elementaryReflectingStages : ¬ BddAbove elementaryReflectingStages.{u} := by
  rintro ⟨β, hβ⟩
  obtain ⟨α, hlt, _, hα⟩ := exists_gt_isSuccLimit_mem_elementaryReflectingStages β
  exact hlt.not_ge (hβ hα)

/-- The empty bottom substructure `⊥` of `ZFSet.{u}` is not elementary, since `ZFSet.{u}` is
nonempty. -/
@[simp]
theorem not_isElementary_bot_setTheory :
    ¬ (⊥ : Language.setTheory.Substructure ZFSet.{u}).IsElementary := by
  intro hbot
  let E : Language.setTheory.ElementarySubstructure ZFSet.{u} := ⟨⊥, hbot⟩
  obtain ⟨x, hx⟩ := (inferInstance : Nonempty E)
  exact mem_classSubstructure_iff.mp (classSubstructure_empty.symm ▸ (hx : x ∈ (⊥ : _)))

/-- Stage `0` does not belong to `elementaryReflectingStages`, because `V_ 0 = ∅` is empty whereas
`ZFSet.{u}` is nonempty. -/
theorem not_mem_elementaryReflectingStages_zero :
    (0 : Ordinal.{u}) ∉ elementaryReflectingStages := by
  simp

/-- Non-vacuity and non-tautology witness for `ZFSet.elementaryReflectingStages` in `Ordinal.{u}`.
-/
theorem exists_mem_and_exists_notMem_elementaryReflectingStages :
    (∃ α : Ordinal.{u}, α ∈ elementaryReflectingStages) ∧
      (∃ α : Ordinal.{u}, α ∉ elementaryReflectingStages) :=
  let ⟨α, _, _, hα⟩ := exists_gt_isSuccLimit_mem_elementaryReflectingStages (0 : Ordinal.{u})
  ⟨⟨α, hα⟩, ⟨0, not_mem_elementaryReflectingStages_zero⟩⟩

/-! ### Countable transitive elementary models and Skolem's paradox -/

/-- `ZFSet.{u}` is infinite, witnessed by Ackermann's injective coding `ℕ → ZFSet.{u}`. -/
instance instInfiniteZFSet : Infinite ZFSet.{u} :=
  Infinite.of_injective ackermann.{u} ackermann_injective

/-- The cardinal `#(ZFSet.{u})` is at least `ℵ₀`. -/
theorem aleph0_le_mk_zfset : Cardinal.aleph0 ≤ #(ZFSet.{u}) := Cardinal.aleph0_le_mk ZFSet.{u}

/-- Every elementary `Language.setTheory`-substructure `S` of `ZFSet.{u}` has an extensional
restricted membership relation `Subrel (· ∈ ·) (· ∈ S)`. -/
theorem isExtensional_subrel_of_isElementary {S : Language.setTheory.Substructure ZFSet.{u}}
    (hS : S.IsElementary) :
    Relation.IsExtensional
      (Subrel ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ (S : Set ZFSet.{u}))) := by
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ Subtype.ext <| ZFSet.ext fun d ↦ ?_⟩
  let E : Language.setTheory.ElementarySubstructure ZFSet.{u} := ⟨S, hS⟩
  let ψ : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∼(setTheory.memSymb.boundedFormula₂
        (.var (Sum.inr (Fin.last 2))) (.var (Sum.inr (Fin.castSucc 0))) ⇔
      setTheory.memSymb.boundedFormula₂
        (.var (Sum.inr (Fin.last 2))) (.var (Sum.inr (Fin.castSucc 1))))
  let x : Fin 2 → E := ![⟨a, ha⟩, ⟨b, hb⟩]
  by_contra hne
  have hψ_eval : ∀ z : ZFSet.{u},
      ψ.Realize (E.subtype ∘ Empty.elim) (Fin.snoc (E.subtype ∘ x) z) ↔ ¬ (z ∈ a ↔ z ∈ b) := by
    intro z
    rw [BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_rel₂,
      BoundedFormula.realize_rel₂]
    simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    rfl
  have hexM : ψ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ x) :=
    BoundedFormula.realize_ex.mpr ⟨d, (hψ_eval d).mpr hne⟩
  obtain ⟨c, hc⟩ :=
    BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula ψ.ex Empty.elim x).mp hexM)
  have hcM := (E.subtype.map_boundedFormula ψ Empty.elim (Fin.snoc x c)).mpr hc
  rw [Fin.comp_snoc] at hcM
  exact ((hψ_eval c.val).mp hcM) (hab ⟨c.val, c.property⟩)

/-- **Countable transitive reflection and Skolem's paradox (cardinal bound form)**: for any set
`S : Set ZFSet.{u}` with `#S ≤ ℵ₀`, there exist a transitive ZFC set `M : ZFSet.{u}` and an
elementary embedding `j : M.toSubstructure ↪ₑ[Language.setTheory] ZFSet.{u}` such that
`M.card = ℵ₀`, `S ⊆ Set.range j`, and `M.toSubstructure ≅[Language.setTheory] ZFSet.{u}`. -/
theorem exists_countable_transitive_elementaryEmbedding_of_mk_le_aleph0 {S : Set ZFSet.{u}}
    (hS : #S ≤ Cardinal.aleph0) :
    ∃ (M : ZFSet.{u}) (j : M.toSubstructure ↪ₑ[Language.setTheory] ZFSet.{u}),
      M.IsTransitive ∧ M.card = Cardinal.aleph0 ∧ S ⊆ Set.range j ∧
        (M.toSubstructure ≅[Language.setTheory] ZFSet.{u}) := by
  have hcardL :
      Cardinal.lift.{u + 1, 0} Language.setTheory.card ≤
        Cardinal.lift.{0, u + 1} (Cardinal.aleph0 : Cardinal.{u + 1}) := by
    simp [one_le_aleph0]
  obtain ⟨E, hSE, hEcard⟩ :=
    FirstOrder.Language.exists_elementarySubstructure_card_eq Language.setTheory S
      (Cardinal.aleph0 : Cardinal.{u + 1}) le_rfl (by simpa using hS) hcardL (by simp)
  rw [Cardinal.lift_id, Cardinal.lift_id] at hEcard
  let A : Set ZFSet.{u} := (E : Set ZFSet.{u})
  have hAcard : #A = (Cardinal.aleph0 : Cardinal.{u + 1}) := hEcard
  have hSmallA : Small.{u} A := by
    have : Countable A := Cardinal.mk_le_aleph0_iff.mp hAcard.le
    have : Small.{0} A := Countable.toSmall A
    exact ⟨ULift.{u} (Shrink.{0} A), ⟨(equivShrink.{0} A).trans _root_.Equiv.ulift.symm⟩⟩
  have hExtA : Relation.IsExtensional (Subrel ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ A)) :=
    isExtensional_subrel_of_isElementary E.isElementary
  let M : ZFSet.{u} := mostowskiCollapseSet.{u, u + 1} (Subrel (· ∈ ·) (· ∈ A))
  have hM_trans : M.IsTransitive := isTransitive_mostowskiCollapseSet
  have hM_card : M.card = Cardinal.aleph0 := by
    rw [card_mostowskiCollapseSet_eq, ← Cardinal.lift_inj.{u, u + 1},
      Cardinal.lift_aleph0, Cardinal.lift_mk_shrink'', hAcard]
  let π : Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ M) :=
    mostowskiCollapseRelIso.{u, u + 1} (Subrel (· ∈ ·) (· ∈ A))
  let eFO : M.toSubstructure ≃[Language.setTheory] classSubstructure A :=
    classSubstructureEquivOfRelIso π.symm
  have hA_elem : (classSubstructure A).IsElementary := by
    have hEq : classSubstructure A = (E : Language.setTheory.Substructure ZFSet.{u}) :=
      classSubstructure_coe_substructure (E : Language.setTheory.Substructure ZFSet.{u})
    exact hEq ▸ E.isElementary
  let EA : Language.setTheory.ElementarySubstructure ZFSet.{u} := ⟨classSubstructure A, hA_elem⟩
  let j : M.toSubstructure ↪ₑ[Language.setTheory] ZFSet.{u} :=
    EA.subtype.comp eFO.toElementaryEmbedding
  have hrange : S ⊆ Set.range j := by
    intro s hs
    have hsA : s ∈ A := hSE hs
    refine ⟨eFO.symm ⟨s, hsA⟩, ?_⟩
    change (eFO (eFO.symm ⟨s, hsA⟩) : ZFSet.{u}) = s
    rw [FirstOrder.Language.Equiv.apply_symm_apply]
  exact ⟨M, j, hM_trans, hM_card, hrange, j.elementarilyEquivalent⟩

/-- **Countable transitive reflection and Skolem's paradox**: for any countable set
`S : Set ZFSet.{u}`, there exist a transitive ZFC set `M : ZFSet.{u}` and an elementary embedding
`j : M.toSubstructure ↪ₑ[Language.setTheory] ZFSet.{u}` such that `M.card = ℵ₀`,
`S ⊆ Set.range j`, and `M.toSubstructure ≅[Language.setTheory] ZFSet.{u}`. -/
theorem exists_countable_transitive_elementaryEmbedding {S : Set ZFSet.{u}} (hS : S.Countable) :
    ∃ (M : ZFSet.{u}) (j : M.toSubstructure ↪ₑ[Language.setTheory] ZFSet.{u}),
      M.IsTransitive ∧ M.card = Cardinal.aleph0 ∧ S ⊆ Set.range j ∧
        (M.toSubstructure ≅[Language.setTheory] ZFSet.{u}) := by
  have : Countable S := hS.to_subtype
  exact exists_countable_transitive_elementaryEmbedding_of_mk_le_aleph0 Cardinal.mk_le_aleph0

/-- **Skolem's paradox**: in every universe `u`, there exists a countable transitive set
`M : ZFSet.{u}` (`M.card = ℵ₀`) admitting an elementary embedding into `ZFSet.{u}`, and hence
elementarily equivalent to `ZFSet.{u}` in `Language.setTheory`. -/
theorem exists_countable_transitive_elementarilyEquivalent :
    ∃ M : ZFSet.{u}, M.IsTransitive ∧ M.card = Cardinal.aleph0 ∧
      Nonempty (M.toSubstructure ↪ₑ[Language.setTheory] ZFSet.{u}) ∧
        (M.toSubstructure ≅[Language.setTheory] ZFSet.{u}) := by
  obtain ⟨M, j, htr, hcard, _, heq⟩ :=
    exists_countable_transitive_elementaryEmbedding (Set.countable_empty (α := ZFSet.{u}))
  exact ⟨M, htr, hcard, ⟨j⟩, heq⟩

end ZFSet

end
