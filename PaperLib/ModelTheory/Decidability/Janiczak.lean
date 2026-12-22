module

public import PaperLib.ModelTheory.Decidability.EffectiveProof
public import TauCeti.Computability.Inseparable
public import TauCeti.Computability.TuringDegree

import PaperLib.Computability.Primrec.NormalForm
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Janiczak's Theory, Canonical Models, and Configurations

This module defines Janiczak's first-order theory `theoryJ` of an equivalence relation with at
most one equivalence class of each finite size `n + 1` and at least `n` equivalence classes of size
at least `n`, together with its extended quantifier-elimination language `langEquivExt` and
expansion `theoryJExt`, effective enumerability of `theoryJ`, canonical countable models
`JaniczakCarrier S` establishing mutual independence of the class-size sentences `sentA n` and
satisfiability of disjoint Boolean extensions `janiczExt B C`, and finite base-`n` configurations
`JaniczakConfig n k` with their restriction and canonical construction API.

## Main declarations

- **Languages and theory**: `EquivRelSym`, `langEquiv`, `instComputableLanguageEquiv`,
  `equivAtom` (scoped `≈'`), `EquivExtRelSym`, `langEquivExt`, `langEquivToExt`,
  `structureExtOfStructure`, `classGeAt`, `classEqAt`, `formulaB`, `sentA`, `conjBits`,
  `hasClassGe`, `hasClassExact`, `j1Refl`, `j1Symm`, `j1Trans`, `j2Axiom`, `j3Axiom`, `theoryJ`,
  `theoryJExt`, `theoryJExt_reduct_spec`, `primrec_encodeSentence_sentA`, `theoryJ_isRE`,
  `janiczExt`, `model_janiczExt_iff`.
- **Countable canonical models & independence**: `JaniczakCarrier`,
  `janiczakCarrier_models_theoryJ`, `janiczakCarrier_realize_sentA_iff`,
  `janiczakCarrier_models_janiczExt`, `isSatisfiable_janiczExt`,
  `isSatisfiable_theoryJ_insert_conjBits`, `sentA_independent`, `janiczExt_models_conjBits_iff`.
- **Configurations**: `RawCfg`, `JaniczakConfig`, `JaniczakConfig.ext`,
  `JaniczakConfig.ofRelations`, `JaniczakConfig.allConfigs`, `JaniczakConfig.restrict`,
  `JaniczakConfig.classCount_le`, `JaniczakConfig.janiczakConfig_two_exact_one`.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Equivalence-Relation Languages, Formulas, and Theory `theoryJ` -/

/-- Relation symbols of the language of a single binary equivalence relation. -/
inductive EquivRelSym : ℕ → Type
  | eqv : EquivRelSym 2
  deriving DecidableEq

/-- First-order language with empty function signature and a single binary relation. -/
abbrev langEquiv : Language.{0, 0} := ⟨fun _ ↦ Empty, EquivRelSym⟩

instance instIsRelationalLangEquiv : IsRelational langEquiv := fun _ ↦ inferInstance

/-- Atomic equivalence formula `t₁ ≈' t₂` in `langEquiv`. -/
def equivAtom {α : Type*} {n : ℕ} (t₁ t₂ : langEquiv.Term (α ⊕ Fin n)) :
    langEquiv.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := langEquiv) EquivRelSym.eqv t₁ t₂
@[inherit_doc] scoped[FirstOrder] infix:50 " ≈' " => FirstOrder.Language.equivAtom

/-- Explicit computable language presentation for `langEquiv`. -/
instance instComputableLanguageEquiv : ComputableLanguage langEquiv where
  encodeFunc {n} f := Empty.elim f
  encodeFunc_injective {n} f := Empty.elim f
  encodeRel {n} r := match n, r with | 2, .eqv => 0
  encodeRel_injective {n} r₁ r₂ _ := by cases r₁; cases r₂; rfl
  computablePred_funcRange := (Computable.computablePred (p := fun _ : ℕ × ℕ ↦ (false : Bool) =
    true) (Computable.const false)).of_eq fun _ ↦ by simp
  computablePred_relRange := (Computable.computablePred (p := fun p : ℕ × ℕ ↦ p = (2, 0))
    ((Primrec.eq (α := ℕ × ℕ)).decide.to_comp.comp Computable.id (Computable.const (2, 0)))).of_eq
    fun ⟨_, _⟩ ↦ ⟨fun h ↦ by cases h; exact ⟨.eqv, rfl⟩,
      fun ⟨r, hr⟩ ↦ by cases r; exact Prod.ext rfl hr.symm⟩

@[simp] theorem encodeRel_eqv :
    ComputableLanguage.encodeRel (L := langEquiv) EquivRelSym.eqv = 0 := rfl

/-- Interpret a binary relation `E : M → M → Prop` as a `langEquiv.Structure M`. -/
@[instance_reducible]
def structureOfEquiv {M : Type*} (E : M → M → Prop) : langEquiv.Structure M where
  funMap {_} f := Empty.elim f
  RelMap | .eqv => fun x ↦ E (x 0) (x 1)

/-- The interpreted binary relation on a `langEquiv`-structure `M`. -/
def eqvRel (M : Type*) [langEquiv.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := langEquiv) EquivRelSym.eqv ![x, y]

theorem eqvRel_def (M : Type*) [langEquiv.Structure M] (x y : M) :
    eqvRel M x y = Structure.RelMap (L := langEquiv) EquivRelSym.eqv ![x, y] := rfl

@[simp, grind =] theorem realize_equivAtom {M : Type*} [langEquiv.Structure M] {α : Type*}
    {n : ℕ} (t₁ t₂ : langEquiv.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (t₁ ≈' t₂).Realize v xs ↔
      eqvRel M (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₂

@[simp] theorem eqvRel_structureOfEquiv {M : Type*} (E : M → M → Prop) (x y : M) :
    @eqvRel M (structureOfEquiv E) x y ↔ E x y := Iff.rfl

/-- Relation symbols and signature for the extended quantifier-elimination language. -/
inductive EquivExtRelSym : ℕ → Type
  | eqv : EquivExtRelSym 2 | predA (n : ℕ) : EquivExtRelSym 0 | predB (n : ℕ) : EquivExtRelSym 1
  deriving DecidableEq

/-- Extended first-order language adding predicates for `sentA` and `formulaB`. -/
abbrev langEquivExt : Language.{0, 0} := ⟨fun _ ↦ Empty, EquivExtRelSym⟩

/-- Canonical embedding of `langEquiv` into `langEquivExt`. -/
def langEquivToExt : langEquiv →ᴸ langEquivExt where
  onFunction {_} f := Empty.elim f
  onRelation {n} r := match n, r with | 2, .eqv => .eqv

/-- Injectivity of the canonical language homomorphism `langEquivToExt`. -/
theorem langEquivToExt_injective : langEquivToExt.Injective :=
  ⟨fun {_} f ↦ Empty.elim f, fun {_} r₁ r₂ _ ↦ by cases r₁; cases r₂; rfl⟩

/-- Existentially quantify the `m` trailing bound variables in a bounded formula of depth `k + m`.
-/
def exsAdd {L : Language.{0, 0}} {α : Type*} :
    ∀ {k : ℕ} (m : ℕ), L.BoundedFormula α (k + m) → L.BoundedFormula α k
  | _, 0, φ => φ | _, m + 1, φ => exsAdd m φ.ex

@[simp] theorem realize_exsAdd {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ} :
    ∀ (m : ℕ) (φ : L.BoundedFormula Empty (k + m)) (xs : Fin k → M),
      (exsAdd m φ).Realize Empty.elim xs ↔ ∃ xs' : Fin (k + m) → M,
        (∀ i : Fin k, xs' (Fin.castAdd m i) = xs i) ∧ φ.Realize Empty.elim xs'
  | 0, _, xs => ⟨fun h ↦ ⟨xs, fun _ ↦ rfl, h⟩, fun ⟨_, hxs, h⟩ ↦ (funext hxs) ▸ h⟩
  | m + 1, φ, xs => by
    rw [exsAdd, realize_exsAdd m φ.ex xs]; constructor
    · rintro ⟨xs', hxs, h⟩; obtain ⟨y, hy⟩ := BoundedFormula.realize_ex.1 h
      refine ⟨Fin.snoc xs' y, fun i ↦ ?_, hy⟩
      have hc : Fin.castAdd (m + 1) i = Fin.castSucc (Fin.castAdd m i) := rfl
      rw [hc, Fin.snoc_castSucc, hxs i]
    · rintro ⟨xs'', hxs, h⟩; refine ⟨Fin.init xs'', fun i ↦ ?_, BoundedFormula.realize_ex.2
        ⟨xs'' (Fin.last (k + m)), by simpa [Fin.snoc_init_self] using h⟩⟩
      have hc : Fin.castAdd (m + 1) i = Fin.castSucc (Fin.castAdd m i) := rfl
      rw [Fin.init, ← hc]; exact hxs i

/-- Formula asserting that variable `x` lies in an equivalence class of size at least `m`. -/
def classGeAt {k : ℕ} (x : Fin k) (m : ℕ) : langEquiv.BoundedFormula Empty k :=
  exsAdd m <|
    (((List.finRange m).map fun i ↦ (&(Fin.castAdd m x) ≈' &(Fin.natAdd k i))).foldr (· ⊓ ·) ⊤) ⊓
    (((List.finRange m).flatMap fun i ↦ (List.finRange m).filterMap fun j ↦
      if i.val < j.val then some (∼(&(Fin.natAdd k i) =' &(Fin.natAdd k j)))
      else none).foldr (· ⊓ ·) ⊤)

/-- Definitional unfolding of `classGeAt`. -/
theorem classGeAt_def {k : ℕ} (x : Fin k) (m : ℕ) :
    classGeAt x m =
      exsAdd m
        ((((List.finRange m).map fun i ↦
            (&(Fin.castAdd m x) ≈' &(Fin.natAdd k i))).foldr (· ⊓ ·) ⊤) ⊓
        (((List.finRange m).flatMap fun i ↦ (List.finRange m).filterMap fun j ↦
          if i.val < j.val then some (∼(&(Fin.natAdd k i) =' &(Fin.natAdd k j)))
          else none).foldr (· ⊓ ·) ⊤)) := rfl

/-- Formula asserting that variable `x` lies in an equivalence class of exact size `m`. -/
def classEqAt {k : ℕ} (x : Fin k) (m : ℕ) : langEquiv.BoundedFormula Empty k :=
  classGeAt x m ⊓ ∼(classGeAt x (m + 1))

/-- Unary formula `B_n(x)` asserting that `x` lies in an equivalence class of size `≥ n + 1`. -/
def formulaB (n : ℕ) : langEquiv.BoundedFormula Empty 1 := classGeAt (0 : Fin 1) (n + 1)

/-- Sentence `A_n` asserting the existence of an equivalence class of exact size `n + 1`. -/
def sentA (n : ℕ) : langEquiv.Sentence := (classEqAt (0 : Fin 1) (n + 1)).ex

/-- Conjunction of signed sentences `± A_i` (`i < n`) determined by the binary digits of `j`. -/
def conjBits (n j : ℕ) : langEquiv.Sentence :=
  ((List.range n).map fun i ↦ if j.testBit i then sentA i else ∼(sentA i)).foldr (· ⊓ ·) ⊤

/-- Semantic predicate expressing that the equivalence class of `x : M` has size at least `m`. -/
def hasClassGe (M : Type*) [langEquiv.Structure M] (x : M) (m : ℕ) : Prop :=
  ∃ f : Fin m → M, Function.Injective f ∧ ∀ i : Fin m, eqvRel M x (f i)

/-- Semantic predicate expressing that the equivalence class of `x : M` has exact size `m`. -/
def hasClassExact (M : Type*) [langEquiv.Structure M] (x : M) (m : ℕ) : Prop :=
  hasClassGe M x m ∧ ¬ hasClassGe M x (m + 1)

theorem hasClassGe_def (M : Type*) [langEquiv.Structure M] (x : M) (m : ℕ) :
    hasClassGe M x m = (∃ f : Fin m → M, Function.Injective f ∧ ∀ i, eqvRel M x (f i)) := rfl

theorem hasClassExact_def (M : Type*) [langEquiv.Structure M] (x : M) (m : ℕ) :
    hasClassExact M x m = (hasClassGe M x m ∧ ¬ hasClassGe M x (m + 1)) := rfl

private lemma realize_classGeAt_aux {M : Type*} [langEquiv.Structure M] {k : ℕ} (x : Fin k)
    (m : ℕ) (xs : Fin k → M) : (classGeAt x m).Realize Empty.elim xs ↔ hasClassGe M (xs x) m := by
  rw [classGeAt, realize_exsAdd]; constructor
  · rintro ⟨xs', hxs, hb⟩
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_foldr_inf,
      BoundedFormula.realize_foldr_inf] at hb
    refine ⟨fun i ↦ xs' (Fin.natAdd k i), fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 := hb.2 (∼(&(Fin.natAdd k i) =' &(Fin.natAdd k j))) (List.mem_flatMap.2
          ⟨i, List.mem_finRange i, List.mem_filterMap.2 ⟨j, List.mem_finRange j, by simp [hlt]⟩⟩)
        exact absurd hij (by simpa using h1)
      · have h1 := hb.2 (∼(&(Fin.natAdd k j) =' &(Fin.natAdd k i))) (List.mem_flatMap.2
          ⟨j, List.mem_finRange j, List.mem_filterMap.2 ⟨i, List.mem_finRange i, by simp [hgt]⟩⟩)
        exact absurd hij.symm (by simpa using h1)
    · have h1 := hb.1 _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
      rw [realize_equivAtom] at h1; simpa [Term.realize, hxs x] using h1
  · rintro ⟨f, hf, heqv⟩
    let xs' : Fin (k + m) → M :=
      fun p ↦ if h : p.val < k then xs ⟨p.val, h⟩ else f ⟨p.val - k, by omega⟩
    refine ⟨xs', fun i ↦ by simp [xs', i.isLt], ?_⟩
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_foldr_inf,
      BoundedFormula.realize_foldr_inf]
    refine ⟨fun _ hφ ↦ ?_, fun _ hφ ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hφ; rw [realize_equivAtom]; simpa [xs'] using heqv i
    · obtain ⟨i, _, hφ⟩ := List.mem_flatMap.1 hφ; obtain ⟨j, _, hif⟩ := List.mem_filterMap.1 hφ
      split_ifs at hif with hlt; cases hif
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual]
      intro hfeq
      have h1 : Term.realize (L := langEquiv) (Sum.elim Empty.elim xs') (&(Fin.natAdd k i)) =
          f i := by simp [xs']
      have h2 : Term.realize (L := langEquiv) (Sum.elim Empty.elim xs') (&(Fin.natAdd k j)) =
          f j := by simp [xs']
      rw [h1, h2] at hfeq; exact Nat.ne_of_lt hlt (congrArg Fin.val (hf hfeq))

@[simp] theorem realize_classGeAt {M : Type*} [langEquiv.Structure M] {k : ℕ} (x : Fin k)
    (m : ℕ) (xs : Fin k → M) : (classGeAt x m).Realize Empty.elim xs ↔ hasClassGe M (xs x) m :=
  realize_classGeAt_aux x m xs

@[simp] theorem realize_classEqAt {M : Type*} [langEquiv.Structure M] {k : ℕ} (x : Fin k)
    (m : ℕ) (xs : Fin k → M) : (classEqAt x m).Realize Empty.elim xs ↔ hasClassExact M (xs x) m :=
  by simp [classEqAt, hasClassExact]

@[simp] theorem realize_formulaB {M : Type*} [langEquiv.Structure M] (n : ℕ) (xs : Fin 1 → M) :
    (formulaB n).Realize Empty.elim xs ↔ hasClassGe M (xs 0) (n + 1) :=
  realize_classGeAt 0 (n + 1) xs

private lemma sentence_realize_iff_formula {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    (σ : L.Sentence) : (M ⊨ σ) ↔ Formula.Realize (M := M) σ Empty.elim := by
  rw [Subsingleton.elim (Empty.elim : Empty → M) default]; rfl

private lemma sentence_realize_iff_emptyElim {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    (σ : L.Sentence) : (M ⊨ σ) ↔ BoundedFormula.Realize (M := M) σ Empty.elim Fin.elim0 := by
  rw [sentence_realize_iff_formula, Subsingleton.elim (Fin.elim0 : Fin 0 → M) default]; rfl

@[simp] theorem realize_sentA {M : Type*} [langEquiv.Structure M] (n : ℕ) :
    (M ⊨ sentA n) ↔ ∃ x : M, hasClassExact M x (n + 1) := by
  rw [sentence_realize_iff_emptyElim, sentA, BoundedFormula.realize_ex]
  exact exists_congr fun x ↦ realize_classEqAt 0 (n + 1) _

@[simp] theorem realize_conjBits {M : Type*} [langEquiv.Structure M] (n j : ℕ) :
    (M ⊨ conjBits n j) ↔ ∀ i < n, (M ⊨ sentA i) ↔ j.testBit i = true := by
  rw [sentence_realize_iff_emptyElim, conjBits, BoundedFormula.realize_foldr_inf]; constructor
  · intro h i hi; have hmem := h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    cases hbit : j.testBit i <;> simp_all [← sentence_realize_iff_emptyElim]
  · intro h φ hφ; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ; rw [List.mem_range] at hi
    cases hbit : j.testBit i <;> simp [← sentence_realize_iff_emptyElim, h i hi, hbit]

/-- Reflexivity axiom for `eqvRel` in `theoryJ`. -/
def j1Refl : langEquiv.Sentence := Relations.reflexive (L := langEquiv) EquivRelSym.eqv

/-- Symmetry axiom for `eqvRel` in `theoryJ`. -/
def j1Symm : langEquiv.Sentence := Relations.symmetric (L := langEquiv) EquivRelSym.eqv

/-- Transitivity axiom for `eqvRel` in `theoryJ`. -/
def j1Trans : langEquiv.Sentence := Relations.transitive (L := langEquiv) EquivRelSym.eqv

/-- Axiom `J2 n`: at most one equivalence class has exact size `n + 1`. -/
def j2Axiom (n : ℕ) : langEquiv.Sentence :=
  (classEqAt (0 : Fin 2) (n + 1) ⟹ classEqAt (1 : Fin 2) (n + 1) ⟹ (&0 ≈' &1)).alls

/-- Axiom `J3 n`: there exist at least `n` equivalence classes of size at least `n`. -/
def j3Axiom (n : ℕ) : langEquiv.Sentence :=
  (((List.finRange n).map fun i ↦ classGeAt i n).foldr (· ⊓ ·) ⊤ ⊓
    ((List.finRange n).flatMap fun i ↦ (List.finRange n).filterMap fun j ↦
      if i.val < j.val then some (∼(&i ≈' &j)) else none).foldr (· ⊓ ·) ⊤).exs

/-- Janiczak's theory `theoryJ` in `langEquiv` axiomatized by `J1`, `J2`, and `J3`. -/
def theoryJ : langEquiv.Theory :=
  {j1Refl, j1Symm, j1Trans} ∪ Set.range j2Axiom ∪ Set.range j3Axiom

theorem theoryJ_def :
    theoryJ = {j1Refl, j1Symm, j1Trans} ∪ Set.range j2Axiom ∪ Set.range j3Axiom := rfl

@[simp] theorem realize_j1Refl {M : Type*} [langEquiv.Structure M] :
    (M ⊨ j1Refl) ↔ Std.Refl (eqvRel M) := by unfold j1Refl eqvRel; exact Relations.realize_reflexive

@[simp] theorem realize_j1Symm {M : Type*} [langEquiv.Structure M] :
    (M ⊨ j1Symm) ↔ Std.Symm (eqvRel M) := by
  unfold j1Symm eqvRel; exact Relations.realize_symmetric

@[simp] theorem realize_j1Trans {M : Type*} [langEquiv.Structure M] :
    (M ⊨ j1Trans) ↔ IsTrans M (eqvRel M) := by
  unfold j1Trans eqvRel; exact Relations.realize_transitive

@[simp] theorem realize_j2Axiom {M : Type*} [langEquiv.Structure M] (n : ℕ) :
    (M ⊨ j2Axiom n) ↔
      ∀ x y : M, hasClassExact M x (n + 1) → hasClassExact M y (n + 1) → eqvRel M x y := by
  rw [sentence_realize_iff_formula, j2Axiom, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_imp, realize_classEqAt, realize_equivAtom]
  exact ⟨fun h x y hx hy ↦ h ![x, y] hx hy, fun h xs hx hy ↦ h (xs 0) (xs 1) hx hy⟩

@[simp] theorem realize_j3Axiom {M : Type*} [langEquiv.Structure M] (n : ℕ) :
    (M ⊨ j3Axiom n) ↔ ∃ f : Fin n → M, (∀ i : Fin n, hasClassGe M (f i) n) ∧
      (∀ i j : Fin n, i.val < j.val → ¬ eqvRel M (f i) (f j)) := by
  rw [sentence_realize_iff_formula, j3Axiom, BoundedFormula.realize_exs]
  refine exists_congr fun f ↦ ?_
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_foldr_inf,
    BoundedFormula.realize_foldr_inf]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun _ hφ ↦ ?_, fun _ hφ ↦ ?_⟩⟩
  · simpa using h1 _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  · have hm : (∼(&i ≈' &j) : langEquiv.BoundedFormula Empty n) ∈ (List.finRange n).flatMap fun a ↦
        (List.finRange n).filterMap fun b ↦
          if a.val < b.val then some (∼(&a ≈' &b)) else none := List.mem_flatMap.2
      ⟨i, List.mem_finRange i, List.mem_filterMap.2 ⟨j, List.mem_finRange j, by simp [hij]⟩⟩
    simpa using h2 _ hm
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hφ; simpa using h1 i
  · obtain ⟨i, _, hφ⟩ := List.mem_flatMap.1 hφ; obtain ⟨j, _, hif⟩ := List.mem_filterMap.1 hφ
    split_ifs at hif with hij; cases hif; simpa using h2 i j hij

theorem theoryJ_model_iff {M : Type*} [langEquiv.Structure M] :
    M ⊨ theoryJ ↔ Std.Refl (eqvRel M) ∧ Std.Symm (eqvRel M) ∧ IsTrans M (eqvRel M) ∧
      (∀ n : ℕ, ∀ x y : M, hasClassExact M x (n + 1) → hasClassExact M y (n + 1) → eqvRel M x y) ∧
      (∀ n : ℕ, ∃ f : Fin n → M, (∀ i, hasClassGe M (f i) n) ∧
        (∀ i j, i.val < j.val → ¬ eqvRel M (f i) (f j))) := by
  rw [theoryJ, Theory.model_union_iff, Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_insert_iff, Theory.model_singleton_iff]
  simp only [Theory.model_iff, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    realize_j1Refl, realize_j1Symm, realize_j1Trans, realize_j2Axiom, realize_j3Axiom, and_assoc]

/-- Reflexivity of `eqvRel` in any model of `theoryJ`. -/
theorem eqvRel_refl {M : Type*} [langEquiv.Structure M] [hM : M ⊨ theoryJ] (x : M) :
    eqvRel M x x := (theoryJ_model_iff.1 hM).1.refl x

/-- Symmetry of `eqvRel` in any model of `theoryJ`. -/
theorem eqvRel_symm {M : Type*} [langEquiv.Structure M] [hM : M ⊨ theoryJ] {x y : M}
    (h : eqvRel M x y) : eqvRel M y x := (theoryJ_model_iff.1 hM).2.1.symm x y h

/-- Transitivity of `eqvRel` in any model of `theoryJ`. -/
theorem eqvRel_trans {M : Type*} [langEquiv.Structure M] [hM : M ⊨ theoryJ] {x y z : M}
    (h1 : eqvRel M x y) (h2 : eqvRel M y z) : eqvRel M x z :=
  (theoryJ_model_iff.1 hM).2.2.1.trans x y z h1 h2

/-- Every model of `theoryJ` is nonempty. -/
theorem nonempty_of_models_theoryJ (M : Type*) [langEquiv.Structure M] [hM : M ⊨ theoryJ] :
    Nonempty M := let ⟨f, _⟩ := (theoryJ_model_iff.1 hM).2.2.2.2 1; ⟨f 0⟩

/-- Downward monotonicity of `hasClassGe` in the lower size bound. -/
theorem hasClassGe_mono {M : Type*} [langEquiv.Structure M] {x : M} {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (h : hasClassGe M x m₂) : hasClassGe M x m₁ :=
  let ⟨f, hf, heqv⟩ := h
  ⟨fun i ↦ f (Fin.castLE hm i), hf.comp (Fin.castLE_injective hm), fun _ ↦ heqv _⟩

/-- Every element of a model of `theoryJ` has equivalence class size at least `1`. -/
theorem hasClassGe_one {M : Type*} [langEquiv.Structure M] [M ⊨ theoryJ] (x : M) :
    hasClassGe M x 1 := ⟨fun _ ↦ x, fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ eqvRel_refl x⟩

/-- Invariance of `hasClassGe` under `eqvRel` in models of `theoryJ`. -/
theorem hasClassGe_congr {M : Type*} [langEquiv.Structure M] [M ⊨ theoryJ] {x y : M}
    (hxy : eqvRel M x y) (m : ℕ) : hasClassGe M x m ↔ hasClassGe M y m :=
  ⟨fun ⟨f, hf, h⟩ ↦ ⟨f, hf, fun i ↦ eqvRel_trans (eqvRel_symm hxy) (h i)⟩,
   fun ⟨f, hf, h⟩ ↦ ⟨f, hf, fun i ↦ eqvRel_trans hxy (h i)⟩⟩

/-- Invariance of `hasClassExact` under `eqvRel` in models of `theoryJ`. -/
theorem hasClassExact_congr {M : Type*} [langEquiv.Structure M] [M ⊨ theoryJ] {x y : M}
    (hxy : eqvRel M x y) (m : ℕ) : hasClassExact M x m ↔ hasClassExact M y m :=
  and_congr (hasClassGe_congr hxy m) (not_congr (hasClassGe_congr hxy (m + 1)))

/-- Absence of exact class sizes `< n` implies `hasClassGe M x n`. -/
theorem hasClassGe_of_not_hasClassExact_lt {M : Type*} [langEquiv.Structure M] [M ⊨ theoryJ]
    (x : M) {n : ℕ} (hn : 1 ≤ n) (hno : ∀ s, 1 ≤ s → s < n → ¬ hasClassExact M x s) :
    hasClassGe M x n := by
  suffices ∀ m, 1 ≤ m → m ≤ n → hasClassGe M x m from this n hn le_rfl
  intro m hm hmn; induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h1 | hgt
    · obtain rfl : m = 0 := by omega
      exact hasClassGe_one x
    · have hprev := ih (by omega) (Nat.le_of_lt hmn)
      by_contra hnot; exact hno m (by omega) hmn ⟨hprev, hnot⟩

/-- An equivalence class of size `≥ U.card + 1` contains an element outside `U`. -/
theorem exists_eqv_not_mem_finset {M : Type*} [langEquiv.Structure M] {x : M}
    (U : Finset M) (hge : hasClassGe M x (U.card + 1)) : ∃ y : M, eqvRel M x y ∧ y ∉ U := by
  classical
  obtain ⟨f, hf, heqv⟩ := hge; by_contra hsub; push Not at hsub
  have hcard : (Finset.univ.image f).card ≤ U.card := Finset.card_le_card fun z hz ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hz; exact hsub (f a) (heqv a)
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- Canonical `langEquivExt`-expansion of a `langEquiv`-structure. -/
@[instance_reducible]
def structureExtOfStructure (M : Type*) [langEquiv.Structure M] : langEquivExt.Structure M where
  funMap {_} f := Empty.elim f
  RelMap
    | .eqv, xs => Structure.RelMap (L := langEquiv) EquivRelSym.eqv xs
    | .predA n, _ => M ⊨ sentA n | .predB n, xs => (formulaB n).Realize Empty.elim xs

instance instIsExpansionOn_langEquivToExt (M : Type*) [langEquiv.Structure M] :
    @LHom.IsExpansionOn langEquiv langEquivExt langEquivToExt M _ (structureExtOfStructure M) :=
  let _ := structureExtOfStructure M
  ⟨fun {_} f _ ↦ Empty.elim f, fun {_} r _ ↦ by cases r; rfl⟩

/-- Definitional expansion of `theoryJ` to `langEquivExt` fixing `predA` and `predB`. -/
def theoryJExt : langEquivExt.Theory :=
  langEquivToExt.onTheory theoryJ ∪
    Set.range (fun n ↦ BoundedFormula.rel (L := langEquivExt) (EquivExtRelSym.predA n) ![] ⇔
      langEquivToExt.onSentence (sentA n)) ∪
    Set.range (fun n ↦ (BoundedFormula.rel (L := langEquivExt) (EquivExtRelSym.predB n) ![&0] ⇔
      langEquivToExt.onBoundedFormula (formulaB n)).alls)

theorem theoryJExt_def :
    theoryJExt =
      langEquivToExt.onTheory theoryJ ∪
        Set.range (fun n ↦ BoundedFormula.rel (L := langEquivExt) (EquivExtRelSym.predA n) ![] ⇔
          langEquivToExt.onSentence (sentA n)) ∪
        Set.range (fun n ↦ (BoundedFormula.rel (L := langEquivExt)
          (EquivExtRelSym.predB n) ![&0] ⇔ langEquivToExt.onBoundedFormula (formulaB n)).alls) :=
  rfl

theorem structureExtOfStructure_models_theoryJExt {M : Type*} [langEquiv.Structure M]
    [M ⊨ theoryJ] : @Theory.Model langEquivExt M (structureExtOfStructure M) theoryJExt := by
  let _ := structureExtOfStructure M
  rw [theoryJExt, Theory.model_union_iff, Theory.model_union_iff, LHom.onTheory_model]
  refine ⟨⟨inferInstance, (Theory.model_iff _).2 fun _ ⟨n, hn⟩ ↦ ?_⟩,
    (Theory.model_iff _).2 fun _ ⟨n, hn⟩ ↦ ?_⟩
  · subst hn; rw [sentence_realize_iff_emptyElim, BoundedFormula.realize_iff]
    change Structure.RelMap (L := langEquivExt) (EquivExtRelSym.predA n) _ ↔ _
    have hL : BoundedFormula.Realize (M := M) (langEquivToExt.onSentence (sentA n))
        Empty.elim Fin.elim0 ↔ M ⊨ sentA n := by
      rw [← sentence_realize_iff_emptyElim, LHom.realize_onSentence]
    rw [hL]; rfl
  · subst hn; rw [sentence_realize_iff_formula, BoundedFormula.realize_alls]; intro xs
    rw [BoundedFormula.realize_iff, LHom.realize_onBoundedFormula]
    have hxs : (fun i : Fin 1 ↦ Term.realize (L := langEquivExt)
        (Sum.elim Empty.elim xs) (![&0] i)) = xs := funext fun i ↦ by fin_cases i; simp
    change Structure.RelMap (L := langEquivExt) (EquivExtRelSym.predB n)
      (fun i ↦ Term.realize (Sum.elim Empty.elim xs) (![&0] i)) ↔ _; rw [hxs]; rfl

/-- Any model of `theoryJExt` reduces to a `theoryJ`-model interpreting `predA` and `predB`
by `sentA` and `hasClassGe`. -/
theorem theoryJExt_reduct_spec {M : Type*} [langEquivExt.Structure M] [hM : M ⊨ theoryJExt] :
    let s := structureOfEquiv (fun x y : M ↦ Structure.RelMap (L := langEquivExt) .eqv ![x, y])
    @Theory.Model langEquiv M s theoryJ ∧
    (∀ m : ℕ, Structure.RelMap (L := langEquivExt) (M := M) (.predA m) ![] ↔
      @Sentence.Realize langEquiv M s (sentA m)) ∧
    (∀ m : ℕ, ∀ x : M, Structure.RelMap (L := langEquivExt) (.predB m) ![x] ↔
      @hasClassGe M s x (m + 1)) := by
  let s : langEquiv.Structure M :=
    structureOfEquiv (fun x y : M ↦ Structure.RelMap (L := langEquivExt) .eqv ![x, y])
  let _ : langEquiv.Structure M := s
  let _ : langEquivToExt.IsExpansionOn M :=
    ⟨fun {_} f _ ↦ Empty.elim f, fun {_} r ts ↦ by
      cases r
      have hts : ts = ![ts 0, ts 1] := by funext i; fin_cases i <;> rfl
      rw [hts]; rfl⟩
  have hJExt := hM
  rw [theoryJExt, Theory.model_union_iff, Theory.model_union_iff] at hJExt
  refine ⟨(LHom.onTheory_model langEquivToExt theoryJ).1 hJExt.1.1, fun m ↦ ?_, fun m x ↦ ?_⟩
  · have hsat := hJExt.1.2.realize_of_mem _ ⟨m, rfl⟩
    rw [Sentence.realize_iff, LHom.realize_onSentence] at hsat
    change Structure.RelMap (L := langEquivExt) (M := M) (.predA m) _ ↔ _ at hsat
    have hts : (fun i : Fin 0 ↦ Term.realize (L := langEquivExt)
        (Sum.elim (default : Empty → M) (default : Fin 0 → M)) (![] i)) = (![] : Fin 0 → M) :=
      Subsingleton.elim _ _
    simpa [hts] using hsat
  · have hsat := hJExt.2.realize_of_mem _ ⟨m, rfl⟩
    rw [sentence_realize_iff_formula, BoundedFormula.realize_alls] at hsat
    have hx := hsat ![x]
    rw [BoundedFormula.realize_iff, LHom.realize_onBoundedFormula] at hx
    have hxs : (fun i : Fin 1 ↦ Term.realize (L := langEquivExt)
        (Sum.elim Empty.elim ![x]) (![&0] i)) = ![x] := by
      funext i; fin_cases i; simp
    change Structure.RelMap (L := langEquivExt) (.predB m) _ ↔ _ at hx
    rw [hxs] at hx
    simpa [realize_formulaB] using hx

/-! ### 2. Computable Enumeration of `theoryJ` -/

private lemma primrec_list_foldr_andCode {α : Type*} [Primcodable α] {f : α → List ℕ}
    (hf : Primrec f) : Primrec fun a ↦ (f a).foldr andCode topCode :=
  Primrec.list_foldr hf (Primrec.const topCode)
    (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private def classGeCode (k x m : ℕ) : ℕ :=
  exCode^[m] (andCode
    (((List.range m).map fun i ↦
      relCode 2 0 (Encodable.encode [varCode (2 * x + 1), varCode (2 * (k + i) + 1)])).foldr
      andCode topCode)
    (((List.range m).flatMap fun i ↦ (List.range m).filterMap fun j ↦
      if i < j then some (negCode (equalCode (varCode (2 * (k + i) + 1))
        (varCode (2 * (k + j) + 1)))) else none).foldr andCode topCode))

private lemma encodeBoundedFormula_exsAdd {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] : ∀ {k : ℕ} (m : ℕ) (φ : L.BoundedFormula α (k + m)),
      encodeBoundedFormula (exsAdd m φ) = exCode^[m] (encodeBoundedFormula φ)
  | _, 0, _ => rfl
  | _, _ + 1, φ => by rw [exsAdd, encodeBoundedFormula_exsAdd _ φ.ex, encodeBoundedFormula_ex,
      Function.iterate_succ_apply]

private lemma encodeBoundedFormula_exs_aux {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      encodeBoundedFormula φ.exs = exCode^[n] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | _ + 1, φ => by rw [BoundedFormula.exs, encodeBoundedFormula_exs_aux φ.ex,
      encodeBoundedFormula_ex, Function.iterate_succ_apply]

private lemma encodeBoundedFormula_foldr_inf {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (l : List (L.BoundedFormula α k)) :
    encodeBoundedFormula (l.foldr (· ⊓ ·) ⊤) = (l.map encodeBoundedFormula).foldr andCode topCode :=
  by induction l with | nil => rfl | cons _ _ ih => simp [encodeBoundedFormula_inf, ih]

private lemma encodeBoundedFormula_classGeAt {k : ℕ} (x : Fin k) (m : ℕ) :
    encodeBoundedFormula (classGeAt x m) = classGeCode k x.val m := by
  rw [classGeAt, encodeBoundedFormula_exsAdd, encodeBoundedFormula_inf,
    encodeBoundedFormula_foldr_inf, encodeBoundedFormula_foldr_inf]
  have hfr : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have h1 : (((List.finRange m).map fun i : Fin m ↦ (&(Fin.castAdd m x) ≈' &(Fin.natAdd k i))).map
      (encodeBoundedFormula (L := langEquiv) (α := Empty))) = (List.range m).map fun i ↦
        relCode 2 0 (Encodable.encode [varCode (2 * x.val + 1), varCode (2 * (k + i) + 1)]) := by
    rw [List.map_map, ← hfr, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
    change encodeBoundedFormula (BoundedFormula.rel (L := langEquiv) EquivRelSym.eqv _) = _
    rw [encodeBoundedFormula_rel, encodeRel_eqv]; rfl
  have h2 : (((List.finRange m).flatMap fun i ↦ (List.finRange m).filterMap fun j ↦
      if i.val < j.val then some (∼(&(Fin.natAdd k i) =' &(Fin.natAdd k j))) else none).map
        (encodeBoundedFormula (L := langEquiv) (α := Empty))) =
      (List.range m).flatMap fun i ↦ (List.range m).filterMap fun j ↦
        if i < j then some (negCode (equalCode (varCode (2 * (k + i) + 1))
          (varCode (2 * (k + j) + 1)))) else none := by
    rw [← hfr, List.flatMap_map, List.map_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun i _ ↦ ?_)
    rw [List.filterMap_map, List.map_filterMap]; congr 1; funext j
    change Option.map encodeBoundedFormula (if i.val < j.val then some _ else none) =
      if i.val < j.val then some _ else none; split_ifs <;> rfl
  rw [h1, h2, classGeCode]

private lemma primrec_varOdd : Primrec fun a : ℕ ↦ varCode (2 * a + 1) :=
  primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

private lemma primrec_relPair : Primrec₂ fun a b : ℕ ↦
    relCode 2 0 (Encodable.encode ([varCode (2 * a + 1), varCode (2 * b + 1)] : List ℕ)) :=
  (primrec_relCode.comp ((Primrec.const (2, 0)).pair (Primrec.encode.comp
    (Primrec.list_cons.comp (primrec_varOdd.comp Primrec.fst)
      (Primrec.list_cons.comp (primrec_varOdd.comp Primrec.snd) (Primrec.const [])))))).to₂

private lemma primrec_neqPair : Primrec₂ fun a b : ℕ ↦
    negCode (equalCode (varCode (2 * a + 1)) (varCode (2 * b + 1))) :=
  (primrec_negCode.comp (primrec₂_equalCode.comp
    (primrec_varOdd.comp Primrec.fst) (primrec_varOdd.comp Primrec.snd))).to₂

private lemma primrec_classGeCode :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ classGeCode p.1.1 p.1.2 p.2 := by
  let hk : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  let hx : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  let hm : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.2 := Primrec.snd
  let hl1 := Primrec.list_map (Primrec.list_range.comp hm) (primrec_relPair.comp
    (hx.comp Primrec.fst) (Primrec.nat_add.comp (hk.comp Primrec.fst) Primrec.snd)).to₂
  let hl2 := Primrec.list_flatMap (Primrec.list_range.comp hm)
    (Primrec.listFilterMap (Primrec.list_range.comp (hm.comp Primrec.fst))
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.option_some.comp (primrec_neqPair.comp
          (Primrec.nat_add.comp (hk.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_add.comp (hk.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
        (Primrec.const none)).to₂).to₂
  exact Primrec.nat_iterate hm (primrec₂_andCode.comp (primrec_list_foldr_andCode hl1)
    (primrec_list_foldr_andCode hl2)) (primrec_exCode.comp Primrec.snd).to₂

/-- `n ↦ encodeSentence (sentA n)` is primitive recursive. -/
theorem primrec_encodeSentence_sentA : Primrec fun n ↦ encodeSentence (sentA n) := by
  have hc (n : ℕ) : encodeSentence (sentA n) =
      exCode (andCode (classGeCode 1 0 (n + 1)) (negCode (classGeCode 1 0 (n + 2)))) := by
    change encodeBoundedFormula (classGeAt (0 : Fin 1) (n + 1) ⊓
      ∼(classGeAt (0 : Fin 1) (n + 2))).ex = _
    rw [encodeBoundedFormula_ex, encodeBoundedFormula_inf, encodeBoundedFormula_not,
      encodeBoundedFormula_classGeAt, encodeBoundedFormula_classGeAt]; rfl
  exact (primrec_exCode.comp (primrec₂_andCode.comp
    (primrec_classGeCode.comp ((Primrec.const (1, 0)).pair Primrec.succ)) (primrec_negCode.comp
      (primrec_classGeCode.comp ((Primrec.const (1, 0)).pair
        (Primrec.succ.comp Primrec.succ)))))).of_eq fun n ↦ (hc n).symm

private lemma primrec_encodeSentence_j2Axiom : Primrec fun n ↦ encodeSentence (j2Axiom n) := by
  have hc (n : ℕ) : encodeSentence (j2Axiom n) = allCode (allCode (impCode
      (andCode (classGeCode 2 0 (n + 1)) (negCode (classGeCode 2 0 (n + 2))))
      (impCode (andCode (classGeCode 2 1 (n + 1)) (negCode (classGeCode 2 1 (n + 2))))
        (relCode 2 0 (Encodable.encode ([varCode 1, varCode 3] : List ℕ)))))) := by
    change encodeBoundedFormula ((classEqAt (0 : Fin 2) (n + 1) ⟹
      classEqAt (1 : Fin 2) (n + 1) ⟹ (&0 ≈' &1)).all.all) = _
    rw [encodeBoundedFormula_all, encodeBoundedFormula_all, encodeBoundedFormula_imp,
      encodeBoundedFormula_imp, classEqAt, classEqAt, encodeBoundedFormula_inf,
      encodeBoundedFormula_not, encodeBoundedFormula_inf, encodeBoundedFormula_not,
      encodeBoundedFormula_classGeAt, encodeBoundedFormula_classGeAt,
      encodeBoundedFormula_classGeAt, encodeBoundedFormula_classGeAt]; rfl
  exact (primrec_allCode.comp (primrec_allCode.comp (primrec₂_impCode.comp
    (primrec₂_andCode.comp (primrec_classGeCode.comp ((Primrec.const (2, 0)).pair Primrec.succ))
      (primrec_negCode.comp (primrec_classGeCode.comp ((Primrec.const (2, 0)).pair
        (Primrec.succ.comp Primrec.succ)))))
    (primrec₂_impCode.comp (primrec₂_andCode.comp (primrec_classGeCode.comp ((Primrec.const
      (2, 1)).pair Primrec.succ)) (primrec_negCode.comp (primrec_classGeCode.comp
      ((Primrec.const (2, 1)).pair (Primrec.succ.comp Primrec.succ))))) (Primrec.const (relCode 2 0
      (Encodable.encode ([varCode 1, varCode 3] : List ℕ)))))))).of_eq fun n ↦ (hc n).symm

private lemma primrec_encodeSentence_j3Axiom : Primrec fun n ↦ encodeSentence (j3Axiom n) := by
  have hc (n : ℕ) : encodeSentence (j3Axiom n) = exCode^[n] (andCode
      (((List.range n).map fun i ↦ classGeCode n i n).foldr andCode topCode)
      (((List.range n).flatMap fun i ↦ (List.range n).filterMap fun j ↦
        if i < j then some (negCode (relCode 2 0
          (Encodable.encode ([varCode (2 * i + 1), varCode (2 * j + 1)] : List ℕ))))
        else none).foldr andCode topCode)) := by
    change encodeBoundedFormula (j3Axiom n) = _
    rw [j3Axiom, encodeBoundedFormula_exs_aux, encodeBoundedFormula_inf,
      encodeBoundedFormula_foldr_inf, encodeBoundedFormula_foldr_inf]
    have hfr : (List.finRange n).map Fin.val = List.range n :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have h1 : (((List.finRange n).map fun i ↦ classGeAt i n).map
        (encodeBoundedFormula (L := langEquiv) (α := Empty))) =
        (List.range n).map fun i ↦ classGeCode n i n := by
      rw [List.map_map, ← hfr, List.map_map]
      exact List.map_congr_left fun i _ ↦ encodeBoundedFormula_classGeAt i n
    have h2 : (((List.finRange n).flatMap fun i ↦ (List.finRange n).filterMap fun j ↦
        if i.val < j.val then some (∼(&i ≈' &j)) else none).map
          (encodeBoundedFormula (L := langEquiv) (α := Empty))) =
        (List.range n).flatMap fun i ↦ (List.range n).filterMap fun j ↦
          if i < j then some (negCode (relCode 2 0
            (Encodable.encode ([varCode (2 * i + 1), varCode (2 * j + 1)] : List ℕ))))
          else none := by
      rw [← hfr, List.flatMap_map, List.map_flatMap]
      refine congrArg List.flatten (List.map_congr_left fun i _ ↦ ?_)
      rw [List.filterMap_map, List.map_filterMap]; congr 1; funext j
      change Option.map encodeBoundedFormula (if i.val < j.val then some _ else none) =
        if i.val < j.val then some _ else none; split_ifs <;> rfl
    rw [h1, h2]
  let hl1 := Primrec.list_map Primrec.list_range
    (primrec_classGeCode.comp ((Primrec.fst.pair Primrec.snd).pair Primrec.fst)).to₂
  let hl2 := Primrec.list_flatMap Primrec.list_range
    (Primrec.listFilterMap (Primrec.list_range.comp Primrec.fst)
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.option_some.comp (primrec_negCode.comp
          (primrec_relPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))
        (Primrec.const none)).to₂).to₂
  exact (Primrec.nat_iterate Primrec.id (primrec₂_andCode.comp (primrec_list_foldr_andCode hl1)
    (primrec_list_foldr_andCode hl2)) (primrec_exCode.comp Primrec.snd).to₂).of_eq fun n ↦
    (hc n).symm

/-- Janiczak's theory `theoryJ` is recursively enumerable. -/
theorem theoryJ_isRE : theoryJ.IsRE :=
  ((Theory.IsRE.of_finite (by simp : ({j1Refl, j1Symm, j1Trans} : langEquiv.Theory).Finite)).union
    (Theory.IsRE.of_computable_range primrec_encodeSentence_j2Axiom.to_comp)).union
    (Theory.IsRE.of_computable_range primrec_encodeSentence_j3Axiom.to_comp)

/-- Disjoint Boolean extension `theoryJ ∪ {sentA i | i ∈ B} ∪ {∼sentA i | i ∈ C}`. -/
def janiczExt (B C : Set ℕ) : langEquiv.Theory :=
  theoryJ ∪ (sentA '' B) ∪ ((fun i ↦ ∼(sentA i)) '' C)

theorem janiczExt_def (B C : Set ℕ) :
    janiczExt B C = theoryJ ∪ (sentA '' B) ∪ ((fun i ↦ ∼(sentA i)) '' C) := rfl

/-- Semantic characterization of models of `janiczExt B C`. -/
theorem model_janiczExt_iff (M : Type*) [langEquiv.Structure M] (B C : Set ℕ) :
    M ⊨ janiczExt B C ↔
      M ⊨ theoryJ ∧ (∀ i ∈ B, M ⊨ sentA i) ∧ (∀ i ∈ C, ¬ (M ⊨ sentA i)) := by
  rw [janiczExt_def, Theory.model_union_iff, Theory.model_union_iff, Theory.model_iff,
    Theory.model_iff]
  simp [Set.mem_image, Sentence.realize_not, and_assoc]

/-! ### 3. Countable Canonical Models, Independence, and Satisfiability -/

/-- Canonical countable model `JaniczakCarrier S` of `theoryJ` realizing `sentA n ↔ n ∈ S`. -/
abbrev JaniczakCarrier (S : Set ℕ) : Type :=
  { p : ℕ × ℕ // p.1 ∈ S ∧ p.2 < p.1 + 1 } ⊕ (ℕ × ℕ)

/-- Equivalence-class identifier for elements of `JaniczakCarrier S`. -/
def JaniczakCarrier.classId {S : Set ℕ} : JaniczakCarrier S → ℕ ⊕ ℕ
  | .inl p => .inl p.val.1 | .inr q => .inr q.1

instance instStructureJaniczakCarrier (S : Set ℕ) : langEquiv.Structure (JaniczakCarrier S) :=
  structureOfEquiv fun x y ↦ JaniczakCarrier.classId x = JaniczakCarrier.classId y

theorem janiczakCarrier_eqvRel_iff {S : Set ℕ} (x y : JaniczakCarrier S) :
    eqvRel (JaniczakCarrier S) x y ↔ JaniczakCarrier.classId x = JaniczakCarrier.classId y :=
  Iff.rfl

private lemma janiczakCarrier_hasClassGe_inl {S : Set ℕ} {k r : ℕ}
    (hk : k ∈ S ∧ r < k + 1) (m : ℕ) :
    hasClassGe (JaniczakCarrier S) (Sum.inl ⟨(k, r), hk⟩) m ↔ m ≤ k + 1 := by
  constructor
  · rintro ⟨f, hf, heqv⟩
    have hval : ∀ i : Fin m, ∃ r' : ℕ, ∃ hr' : k ∈ S ∧ r' < k + 1,
        f i = Sum.inl ⟨(k, r'), hr'⟩ := fun i ↦ by
      have hi := heqv i; rw [janiczakCarrier_eqvRel_iff] at hi
      cases hfi : f i with
      | inl p =>
        simp only [hfi, JaniczakCarrier.classId, Sum.inl.injEq] at hi
        exact ⟨p.val.2, hi ▸ p.property, by congr 1; exact Subtype.ext (Prod.ext
            (by simp [← hi]) rfl)⟩
      | inr q => simp [hfi, JaniczakCarrier.classId] at hi
    choose g hg1 hg2 using hval
    have hg' : Function.Injective (fun i ↦ (⟨g i, (hg1 i).2⟩ : Fin (k + 1))) := fun a b hab ↦
      hf (by rw [hg2 a, hg2 b]; congr 1; exact Subtype.ext (Prod.ext rfl (congrArg Fin.val hab)))
    simpa using Fintype.card_le_of_injective _ hg'
  · intro hm; refine ⟨fun i ↦ Sum.inl ⟨(k, i.val), hk.1, lt_of_lt_of_le i.isLt hm⟩,
      fun a b hab ↦ Fin.ext (congrArg (fun z : JaniczakCarrier S ↦ match z with
        | .inl p => p.val.2 | .inr _ => 0) hab), fun _ ↦ rfl⟩

private lemma janiczakCarrier_hasClassExact_inl {S : Set ℕ} {k r : ℕ}
    (hk : k ∈ S ∧ r < k + 1) (m : ℕ) :
    hasClassExact (JaniczakCarrier S) (Sum.inl ⟨(k, r), hk⟩) m ↔ m = k + 1 := by
  rw [hasClassExact_def, janiczakCarrier_hasClassGe_inl hk m,
    janiczakCarrier_hasClassGe_inl hk (m + 1)]; omega

private lemma janiczakCarrier_hasClassGe_inr {S : Set ℕ} (a b m : ℕ) :
    hasClassGe (JaniczakCarrier S) (Sum.inr (a, b)) m :=
  ⟨fun i ↦ Sum.inr (a, i.val), fun _ _ hxy ↦ Fin.ext (congrArg (fun z : JaniczakCarrier S ↦
    match z with | .inl _ => 0 | .inr q => q.2) hxy), fun _ ↦ rfl⟩

/-- Every canonical structure `JaniczakCarrier S` models Janiczak's theory `theoryJ`. -/
theorem janiczakCarrier_models_theoryJ (S : Set ℕ) : JaniczakCarrier S ⊨ theoryJ := by
  rw [theoryJ_model_iff]
  refine ⟨⟨fun _ ↦ rfl⟩, ⟨fun _ _ h ↦ h.symm⟩, ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩, ?_, ?_⟩
  · intro n x y hx hy; rcases x with ⟨⟨k₁, r₁⟩, hk₁⟩ | ⟨a₁, b₁⟩
    · rcases y with ⟨⟨k₂, r₂⟩, hk₂⟩ | ⟨a₂, b₂⟩
      · have h1 := (janiczakCarrier_hasClassExact_inl hk₁ (n + 1)).1 hx
        have h2 := (janiczakCarrier_hasClassExact_inl hk₂ (n + 1)).1 hy
        rw [janiczakCarrier_eqvRel_iff]; simp [JaniczakCarrier.classId, show k₁ = k₂ by omega]
      · exact (hy.2 (janiczakCarrier_hasClassGe_inr a₂ b₂ (n + 2))).elim
    · exact (hx.2 (janiczakCarrier_hasClassGe_inr a₁ b₁ (n + 2))).elim
  · intro n; refine ⟨fun i ↦ Sum.inr (i.val, 0), fun i ↦ janiczakCarrier_hasClassGe_inr i.val 0 n,
      fun i j hij heq ↦ ?_⟩
    rw [janiczakCarrier_eqvRel_iff] at heq
    simp only [JaniczakCarrier.classId, Sum.inr.injEq] at heq; omega

/-- In `JaniczakCarrier S`, `sentA n` holds if and only if `n ∈ S`. -/
theorem janiczakCarrier_realize_sentA_iff (S : Set ℕ) (n : ℕ) :
    (JaniczakCarrier S ⊨ sentA n) ↔ n ∈ S := by
  rw [realize_sentA]; constructor
  · rintro ⟨⟨⟨k, r⟩, hk⟩ | ⟨a, b⟩, hx⟩
    · have := (janiczakCarrier_hasClassExact_inl hk (n + 1)).1 hx
      exact (show k = n by omega) ▸ hk.1
    · exact (hx.2 (janiczakCarrier_hasClassGe_inr a b (n + 2))).elim
  · intro hn; exact ⟨Sum.inl ⟨(n, 0), hn, Nat.zero_lt_succ n⟩,
      (janiczakCarrier_hasClassExact_inl ⟨hn, Nat.zero_lt_succ n⟩ (n + 1)).2 rfl⟩

/-- `JaniczakCarrier S` models `janiczExt B C` whenever `B ⊆ S` and `Disjoint S C`. -/
theorem janiczakCarrier_models_janiczExt {S B C : Set ℕ} (hBS : B ⊆ S) (hSC : Disjoint S C) :
    JaniczakCarrier S ⊨ janiczExt B C := by
  rw [janiczExt, Theory.model_union_iff, Theory.model_union_iff]
  refine ⟨⟨janiczakCarrier_models_theoryJ S, (Theory.model_iff _).2 ?_⟩,
    (Theory.model_iff _).2 ?_⟩
  · rintro _ ⟨i, hi, rfl⟩; exact (janiczakCarrier_realize_sentA_iff S i).2 (hBS hi)
  · rintro _ ⟨i, hi, rfl⟩; rw [Sentence.realize_not, janiczakCarrier_realize_sentA_iff]
    exact Set.disjoint_right.1 hSC hi

/-- Disjoint extensions `janiczExt B C` and finite patterns `insert (conjBits n j) theoryJ` are
satisfiable. -/
theorem isSatisfiable_janiczExt {B C : Set ℕ} (hBC : Disjoint B C) :
    (janiczExt B C).IsSatisfiable :=
  @Theory.Model.isSatisfiable _ _ (JaniczakCarrier B) _ _
    (janiczakCarrier_models_janiczExt Set.Subset.rfl hBC)

theorem isSatisfiable_theoryJ_insert_conjBits (n j : ℕ) :
    (insert (conjBits n j) theoryJ).IsSatisfiable := by
  let S : Set ℕ := { i | i < n ∧ j.testBit i = true }
  have hM : JaniczakCarrier S ⊨ insert (conjBits n j) theoryJ := by
    rw [Theory.model_insert_iff]
    refine ⟨(realize_conjBits n j).2 fun i hi ↦ ?_, janiczakCarrier_models_theoryJ S⟩
    rw [janiczakCarrier_realize_sentA_iff]; simp [S, hi]
  exact @Theory.Model.isSatisfiable _ _ (JaniczakCarrier S) _ _ hM

/-- Mutual independence of the sentences `sentA` over `janiczExt B C`. -/
theorem sentA_independent {B C : Set ℕ} (hBC : Disjoint B C) {n : ℕ} (hnB : n ∉ B)
    (hnC : n ∉ C) : ¬ (janiczExt B C ⊨ᵇ sentA n) ∧ ¬ (janiczExt B C ⊨ᵇ ∼(sentA n)) := by
  refine ⟨fun h ↦ hnB ?_, fun h ↦ ?_⟩
  · have := janiczakCarrier_models_janiczExt Set.Subset.rfl hBC
    exact (janiczakCarrier_realize_sentA_iff B n).1 (h.realize_sentence (JaniczakCarrier B))
  · have := janiczakCarrier_models_janiczExt (Set.subset_insert n B)
      (Set.disjoint_insert_left.2 ⟨hnC, hBC⟩)
    have hs := h.realize_sentence (JaniczakCarrier (insert n B))
    rw [Sentence.realize_not, janiczakCarrier_realize_sentA_iff] at hs
    exact hs (Set.mem_insert n B)

/-- Exact characterization of when `janiczExt B C` entails a finite bit-pattern `conjBits n j`. -/
theorem janiczExt_models_conjBits_iff {B C : Set ℕ} (hBC : Disjoint B C) (n j : ℕ) :
    janiczExt B C ⊨ᵇ conjBits n j ↔
      ∀ i < n, (j.testBit i = true → i ∈ B) ∧ (j.testBit i = false → i ∈ C) := by
  constructor
  · intro h i hi; refine ⟨fun ht ↦ by_contra fun hni ↦ ?_, fun hf ↦ by_contra fun hni ↦ ?_⟩
    · have := janiczakCarrier_models_janiczExt Set.Subset.rfl hBC
      have hc := (realize_conjBits n j).1 (h.realize_sentence (JaniczakCarrier B)) i hi
      rw [janiczakCarrier_realize_sentA_iff] at hc; exact hni (hc.2 ht)
    · have := janiczakCarrier_models_janiczExt (Set.subset_insert i B)
        (Set.disjoint_insert_left.2 ⟨hni, hBC⟩)
      have hc := (realize_conjBits n j).1 (h.realize_sentence (JaniczakCarrier (insert i B))) i hi
      rw [janiczakCarrier_realize_sentA_iff] at hc
      have heq := hc.1 (Set.mem_insert i B); rw [hf] at heq; cases heq
  · intro h; rw [Theory.models_sentence_iff]; intro M
    have hMB :=
      M.is_model.mono ((Set.subset_union_right (s := theoryJ)).trans Set.subset_union_left)
    have hMC := M.is_model.mono Set.subset_union_right
    rw [realize_conjBits]; intro i hi; cases hbit : j.testBit i
    · exact ⟨fun ha ↦ False.elim ((Sentence.realize_not M).1
        (hMC.realize_of_mem _ ⟨i, (h i hi).2 hbit, rfl⟩) ha), fun hc ↦ by cases hc⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hMB.realize_of_mem _ ⟨i, (h i hi).1 hbit, rfl⟩⟩

/-! ### 4. Configurations, Facts 1–7, Compiler, and Quantifier Elimination -/

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun a ↦ (f a).all (p a) :=
  (Primrec.list_foldr hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
    induction f a with | nil => rfl | cons _ _ ih => simp [List.all_cons, ih]

private lemma primrec_allRange {α : Type*} [Primcodable α] {f : α → ℕ} {p : α → ℕ → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun a ↦ (List.range (f a)).all (p a) :=
  primrec_list_all (Primrec.list_range.comp hf) hp

private lemma primrec_list_filter_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).filter (p a) := by
  refine (Primrec.listFilterMap hf (Primrec.cond (hp.comp Primrec.fst Primrec.snd)
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons x l ih => simp only [List.filterMap_cons, List.filter_cons, ih]; cases p a x <;> rfl

private lemma primrec_nat_pow2 : Primrec fun n : ℕ ↦ 2 ^ n := by
  have h : ∀ n : ℕ, (Nat.rec 1 (fun _ IH ↦ 2 * IH) n : ℕ) = 2 ^ n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => change 2 * Nat.rec 1 (fun _ IH ↦ 2 * IH) n = 2 ^ (n + 1); rw [ih, pow_succ']
  exact (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)).to₂).of_eq h

private lemma testBit_eq_decide (n i : ℕ) : n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  induction i generalizing n with
  | zero => simp [Nat.testBit_zero]
  | succ _ ih => rw [Nat.testBit_succ, ih (n / 2), Nat.div_div_eq_div_mul, Nat.pow_succ']

private lemma primrec_testBit : Primrec₂ Nat.testBit :=
  (Primrec.eq.decide.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
    (primrec_nat_pow2.comp Primrec.snd)) (Primrec.const 2)) (Primrec.const 1)).to₂.of_eq
    fun n i ↦ (testBit_eq_decide n i).symm

/-- Raw 2D-list representation of a configuration `(eqMat, eMat, smallList, sizeList)`. -/
abbrev RawCfg : Type := (List (List Bool) × List (List Bool)) × (List Bool × List ℕ)

/-- Safe matrix entry lookup `l[i][j]` defaulting to `false`. -/
def rawGet (l : List (List Bool)) (i j : ℕ) : Bool := (l.getD i []).getD j false

/-- Safe class-size entry lookup `l[i]` defaulting to `0`. -/
def rawSize (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- Restrict a raw configuration matrix and size vector to the first `k` variables. -/
def rawRestrict (k : ℕ) (r : RawCfg) : RawCfg :=
  (((r.1.1.take k).map (·.take k), (r.1.2.take k).map (·.take k)), (r.2.1, r.2.2.take k))

/-- Transitivity check on raw configuration triple `(i, j, m)`. -/
def isRawValidAtM (r : RawCfg) (i j m : ℕ) : Bool :=
  (!rawGet r.1.1 i j || !rawGet r.1.1 j m || rawGet r.1.1 i m) &&
  (!rawGet r.1.2 i j || !rawGet r.1.2 j m || rawGet r.1.2 i m)

/-- Pairwise Boolean validity check on raw configuration entries `(i, j)`. -/
def isRawValidAtJ (n k : ℕ) (r : RawCfg) (i j : ℕ) : Bool :=
  (rawGet r.1.1 i j == rawGet r.1.1 j i) && (rawGet r.1.2 i j == rawGet r.1.2 j i) &&
  (!rawGet r.1.1 i j || rawGet r.1.2 i j) &&
  (!rawGet r.1.2 i j || (rawSize r.2.2 i == rawSize r.2.2 j)) &&
  (!(rawSize r.2.2 i < n && rawSize r.2.2 i == rawSize r.2.2 j) || rawGet r.1.2 i j) &&
  ((List.range k).all fun m ↦ isRawValidAtM r i j m)

/-- Per-variable Boolean validity check on raw configuration entry `i`. -/
def isRawValidAtI (n k : ℕ) (r : RawCfg) (i : ℕ) : Bool :=
  rawGet r.1.1 i i && rawGet r.1.2 i i && (1 ≤ rawSize r.2.2 i) && (rawSize r.2.2 i ≤ n) &&
  (!(rawSize r.2.2 i < n) || r.2.1.getD (rawSize r.2.2 i) false) &&
  ((List.range k).all fun j ↦ isRawValidAtJ n k r i j) &&
  (!(rawSize r.2.2 i < n) || ((List.range k).filter fun y ↦
    rawGet r.1.2 i y && ((List.range y).all fun z ↦ !rawGet r.1.1 z y)).length ≤
      rawSize r.2.2 i)

/-- Global Boolean validity check for a base-`n` raw configuration over `k` variables. -/
def isRawValid (n k : ℕ) (r : RawCfg) : Bool :=
  (r.1.1.length == k) && (r.1.1.all (·.length == k)) &&
  (r.1.2.length == k) && (r.1.2.all (·.length == k)) &&
  (r.2.1.length == n) && (r.2.2.length == k) && !(r.2.1.getD 0 false) &&
  ((List.range k).all fun i ↦ isRawValidAtI n k r i)

/-- Enumerates all lists of length `m` drawn from `l`. -/
def allListsOf {α : Type*} (l : List α) : ℕ → List (List α)
  | 0 => [ [] ] | m + 1 => l.flatMap fun a ↦ (allListsOf l m).map (a :: ·)

private lemma mem_allListsOf {α : Type*} {l : List α} {m : ℕ} {xs : List α}
    (hlen : xs.length = m) (hmem : ∀ x ∈ xs, x ∈ l) : xs ∈ allListsOf l m := by
  induction m generalizing xs with
  | zero => cases xs with | nil => simp [allListsOf] | cons _ _ => simp at hlen
  | succ m ih => cases xs with | nil => simp at hlen | cons a t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact List.mem_flatMap.2 ⟨a, hmem a (by simp),
        List.mem_map.2 ⟨t, ih hlen fun x hx ↦ hmem x (by simp [hx]), rfl⟩⟩

/-- Enumerates all valid raw configurations of base `n` over `k` variables. -/
def allRawConfigs (n k : ℕ) : List RawCfg :=
  let bMats := allListsOf (allListsOf [false, true] k) k
  let s1 := bMats.flatMap fun a ↦ bMats.map (a, ·)
  let s2 := (allListsOf [false, true] n).flatMap fun a ↦
    (allListsOf (List.range (n + 1)) k).map (a, ·)
  (s1.flatMap fun a ↦ s2.map (a, ·)).filter (isRawValid n k)

private lemma primrec_rawGet :
    Primrec fun p : (List (List Bool) × ℕ) × ℕ ↦ rawGet p.1.1 p.1.2 p.2 :=
  (Primrec.list_getD false).comp ((Primrec.list_getD ([] : List Bool)).comp
    (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) Primrec.snd

private lemma primrec_rawGet_comp {α : Type} [Primcodable α] {m : α → List (List Bool)}
    {a b : α → ℕ} (hm : Primrec m) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x ↦ rawGet (m x) (a x) (b x) := primrec_rawGet.comp ((hm.pair ha).pair hb)

private lemma primrec_rawRestrict : Primrec₂ rawRestrict := by
  have takeMap : Primrec₂ fun (k : ℕ) (m : List (List Bool)) ↦ (m.take k).map (·.take k) :=
    (Primrec.list_map (Primrec.list_take.comp Primrec.fst Primrec.snd)
      (Primrec.list_take.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact (((takeMap.comp Primrec.fst (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
    (takeMap.comp Primrec.fst (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.list_take.comp Primrec.fst
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂

private lemma primrec_isRawValidAtM :
    Primrec fun p : ((RawCfg × ℕ) × ℕ) × ℕ ↦ isRawValidAtM p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  let hr : Primrec fun p : ((RawCfg × ℕ) × ℕ) × ℕ ↦ p.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let heq := Primrec.fst.comp (Primrec.fst.comp hr)
  let he := Primrec.snd.comp (Primrec.fst.comp hr)
  let hi : Primrec fun p : ((RawCfg × ℕ) × ℕ) × ℕ ↦ p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hj : Primrec fun p : ((RawCfg × ℕ) × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  exact Primrec.and.comp (Primrec.or.comp (Primrec.or.comp (Primrec.not.comp
    (primrec_rawGet_comp heq hi hj)) (Primrec.not.comp (primrec_rawGet_comp heq hj Primrec.snd)))
    (primrec_rawGet_comp heq hi Primrec.snd)) (Primrec.or.comp (Primrec.or.comp (Primrec.not.comp
    (primrec_rawGet_comp he hi hj)) (Primrec.not.comp (primrec_rawGet_comp he hj Primrec.snd)))
    (primrec_rawGet_comp he hi Primrec.snd))

private lemma primrec_isRawValidAtJ :
    Primrec fun p : (((ℕ × ℕ) × RawCfg) × ℕ) × ℕ ↦
      isRawValidAtJ p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 := by
  let hn : Primrec fun p : (((ℕ × ℕ) × RawCfg) × ℕ) × ℕ ↦ p.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hk : Primrec fun p : (((ℕ × ℕ) × RawCfg) × ℕ) × ℕ ↦ p.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hr : Primrec fun p : (((ℕ × ℕ) × RawCfg) × ℕ) × ℕ ↦ p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let heq := Primrec.fst.comp (Primrec.fst.comp hr)
  let he := Primrec.snd.comp (Primrec.fst.comp hr)
  let hi : Primrec fun p : (((ℕ × ℕ) × RawCfg) × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  let hszI := (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp hr)) hi
  let hszJ := (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp hr)) Primrec.snd
  let hm := primrec_allRange hk (primrec_isRawValidAtM.comp ((((hr.comp Primrec.fst).pair
    (hi.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.beq.comp (primrec_rawGet_comp heq hi Primrec.snd) (primrec_rawGet_comp heq Primrec.snd
      hi)) (Primrec.beq.comp (primrec_rawGet_comp he hi Primrec.snd) (primrec_rawGet_comp he
      Primrec.snd hi))) (Primrec.or.comp (Primrec.not.comp (primrec_rawGet_comp heq hi Primrec.snd))
      (primrec_rawGet_comp he hi Primrec.snd))) (Primrec.or.comp (Primrec.not.comp
      (primrec_rawGet_comp he hi Primrec.snd)) (Primrec.beq.comp hszI hszJ)))
    (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp (Primrec.nat_lt.decide.comp hszI hn)
      (Primrec.beq.comp hszI hszJ))) (primrec_rawGet_comp he hi Primrec.snd))) hm

private lemma primrec_isRawValidAtI :
    Primrec fun p : ((ℕ × ℕ) × RawCfg) × ℕ ↦ isRawValidAtI p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  let hn : Primrec fun p : ((ℕ × ℕ) × RawCfg) × ℕ ↦ p.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let hk : Primrec fun p : ((ℕ × ℕ) × RawCfg) × ℕ ↦ p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hr : Primrec fun p : ((ℕ × ℕ) × RawCfg) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  let heq := Primrec.fst.comp (Primrec.fst.comp hr)
  let he := Primrec.snd.comp (Primrec.fst.comp hr)
  let hi : Primrec fun p : ((ℕ × ℕ) × RawCfg) × ℕ ↦ p.2 := Primrec.snd
  let hsz := (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp hr)) hi
  let hz : Primrec₂ fun (q : (((ℕ × ℕ) × RawCfg) × ℕ) × ℕ) (z : ℕ) ↦ !rawGet q.1.1.2.1.1 z q.2 :=
    (Primrec.not.comp (primrec_rawGet_comp (heq.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
      (Primrec.snd.comp Primrec.fst))).to₂
  let hy : Primrec₂ fun (p : ((ℕ × ℕ) × RawCfg) × ℕ) (y : ℕ) ↦
      rawGet p.1.2.1.2 p.2 y && ((List.range y).all fun z ↦ !rawGet p.1.2.1.1 z y) :=
    (Primrec.and.comp (primrec_rawGet_comp (he.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd)
      (primrec_allRange Primrec.snd hz)).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (primrec_rawGet_comp heq hi hi) (primrec_rawGet_comp he hi
      hi)) (Primrec.nat_le.decide.comp (Primrec.const 1) hsz)) (Primrec.nat_le.decide.comp hsz hn))
    (Primrec.or.comp (Primrec.not.comp (Primrec.nat_lt.decide.comp hsz hn))
      ((Primrec.list_getD false).comp (Primrec.fst.comp (Primrec.snd.comp hr)) hsz)))
    (primrec_allRange hk (primrec_isRawValidAtJ.comp Primrec.id).to₂))
    (Primrec.or.comp (Primrec.not.comp (Primrec.nat_lt.decide.comp hsz hn))
      (Primrec.nat_le.decide.comp (Primrec.list_length.comp
        (primrec_list_filter_bool (Primrec.list_range.comp hk) hy)) hsz))

private lemma primrec_isRawValid :
    Primrec fun p : (ℕ × ℕ) × RawCfg ↦ isRawValid p.1.1 p.1.2 p.2 := by
  let hn : Primrec fun p : (ℕ × ℕ) × RawCfg ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  let hk : Primrec fun p : (ℕ × ℕ) × RawCfg ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  let heqL : Primrec fun p : (ℕ × ℕ) × RawCfg ↦ p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let heL : Primrec fun p : (ℕ × ℕ) × RawCfg ↦ p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  let hsL : Primrec fun p : (ℕ × ℕ) × RawCfg ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let hszL : Primrec fun p : (ℕ × ℕ) × RawCfg ↦ p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let hrow {f : (ℕ × ℕ) × RawCfg → List (List Bool)} (hf : Primrec f) := primrec_list_all hf
    (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd) (hk.comp Primrec.fst)).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.beq.comp (Primrec.list_length.comp heqL) hk)
      (hrow heqL)) (Primrec.beq.comp (Primrec.list_length.comp heL) hk)) (hrow heL))
    (Primrec.beq.comp (Primrec.list_length.comp hsL) hn))
    (Primrec.beq.comp (Primrec.list_length.comp hszL) hk))
    (Primrec.not.comp ((Primrec.list_getD false).comp hsL (Primrec.const 0))))
    (primrec_allRange hk (primrec_isRawValidAtI.comp Primrec.id).to₂)

private lemma primrec₂_allListsOf {α : Type*} [Primcodable α] :
    Primrec₂ (allListsOf : List α → ℕ → List (List α)) :=
  (Primrec.nat_rec' Primrec.snd (Primrec.const [ [] ])
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst) (Primrec.list_map
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.list_cons.comp
        (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂).to₂.of_eq fun l m ↦ by
    induction m <;> simp [allListsOf, *]

private lemma primrec_prodFlat {α β : Type} [Primcodable α] [Primcodable β]
    {f : ℕ × ℕ → List α} {g : ℕ × ℕ → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun p ↦ (f p).flatMap fun a ↦ (g p).map (a, ·) :=
  Primrec.list_flatMap hf (Primrec.list_map (hg.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

private lemma primrec₂_allRawConfigs : Primrec₂ allRawConfigs := by
  have hrow : Primrec fun p : ℕ × ℕ ↦ allListsOf [false, true] p.2 :=
    primrec₂_allListsOf.comp (Primrec.const [false, true]) Primrec.snd
  have hbm : Primrec fun p : ℕ × ℕ ↦ allListsOf (allListsOf [false, true] p.2) p.2 :=
    primrec₂_allListsOf.comp hrow Primrec.snd
  have hs1 := primrec_prodFlat hbm hbm
  have hs2 := primrec_prodFlat
    (primrec₂_allListsOf.comp (Primrec.const [false, true]) Primrec.fst)
    (primrec₂_allListsOf.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) Primrec.snd)
  exact (primrec_list_filter_bool (primrec_prodFlat hs1 hs2)
    (primrec_isRawValid.comp Primrec.id).to₂).to₂.of_eq fun _ _ ↦ rfl

/-- Finite base-`n` configuration over `k` variables for quantifier elimination in `theoryJ`. -/
structure JaniczakConfig (n k : ℕ) : Type where
  /-- Underlying raw list-encoded matrix and size data. -/
  raw : RawCfg
  /-- Boolean validity invariant on `raw`. -/
  valid : isRawValid n k raw = true

namespace JaniczakConfig

/-- Equality Boolean relation induced by `C` on variable indices `Fin k`. -/
def eqRel {n k : ℕ} (C : JaniczakConfig n k) (i j : Fin k) : Bool := rawGet C.raw.1.1 i.val j.val

/-- Equivalence Boolean relation induced by `C` on variable indices `Fin k`. -/
def eRel {n k : ℕ} (C : JaniczakConfig n k) (i j : Fin k) : Bool := rawGet C.raw.1.2 i.val j.val

/-- Set of small exact class sizes in `{1, ..., n - 1}` realized according to `C`. -/
def smallSizes {n k : ℕ} (C : JaniczakConfig n k) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun i ↦ C.raw.2.1.getD i false = true

/-- Recorded capped class size in `{1, ..., n}` of variable `i : Fin k`. -/
def classSize {n k : ℕ} (C : JaniczakConfig n k) (i : Fin k) : ℕ := rawSize C.raw.2.2 i.val

instance instDecidableEqJaniczakConfig {n k : ℕ} : DecidableEq (JaniczakConfig n k) :=
  fun C₁ C₂ ↦ decidable_of_iff (C₁.raw = C₂.raw)
    ⟨fun h ↦ by cases C₁; cases C₂; cases h; rfl, fun h ↦ h ▸ rfl⟩

private lemma valid_unfold {n k : ℕ} (C : JaniczakConfig n k) :
    (C.raw.1.1.length = k ∧ ∀ x ∈ C.raw.1.1, x.length = k) ∧
    (C.raw.1.2.length = k ∧ ∀ x ∈ C.raw.1.2, x.length = k) ∧
    C.raw.2.1.length = n ∧ C.raw.2.2.length = k ∧ C.raw.2.1.getD 0 false = false ∧
    ∀ i < k, isRawValidAtI n k C.raw i = true := by
  have hv := C.valid
  simp only [isRawValid, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_range] at hv
  exact ⟨⟨hv.1.1.1.1.1.1.1, hv.1.1.1.1.1.1.2⟩, ⟨hv.1.1.1.1.1.2, hv.1.1.1.1.2⟩,
    hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2⟩

private lemma valid_I {n k : ℕ} (C : JaniczakConfig n k) (i : Fin k) :
    C.eqRel i i = true ∧ C.eRel i i = true ∧ 1 ≤ C.classSize i ∧ C.classSize i ≤ n ∧
    (C.classSize i < n → C.classSize i ∈ C.smallSizes) ∧
    (∀ j : Fin k, isRawValidAtJ n k C.raw i.val j.val = true) ∧
    (C.classSize i < n → ((List.range k).filter fun y ↦ rawGet C.raw.1.2 i.val y &&
      ((List.range y).all fun z ↦ !rawGet C.raw.1.1 z y)).length ≤ C.classSize i) := by
  have h := (valid_unfold C).2.2.2.2.2 i.val i.isLt
  simp only [isRawValidAtI, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, fun hlt ↦ Finset.mem_filter.2
    ⟨Finset.mem_Ico.2 ⟨h.1.1.1.1.2, hlt⟩, h.1.1.2.elim (fun hge ↦ (hge hlt).elim) id⟩,
    fun j ↦ h.1.2 j.val j.isLt, fun hlt ↦ h.2.elim (fun hge ↦ (hge hlt).elim) id⟩

private lemma valid_J {n k : ℕ} (C : JaniczakConfig n k) (i j : Fin k) :
    (C.eqRel i j = C.eqRel j i) ∧ (C.eRel i j = C.eRel j i) ∧
    (C.eqRel i j = true → C.eRel i j = true) ∧
    (C.eRel i j = true → C.classSize i = C.classSize j) ∧
    (C.classSize i < n → C.classSize i = C.classSize j → C.eRel i j = true) ∧
    (∀ m : Fin k, (C.eqRel i j = true → C.eqRel j m = true → C.eqRel i m = true) ∧
      (C.eRel i j = true → C.eRel j m = true → C.eRel i m = true)) := by
  have h := (valid_I C i).2.2.2.2.2.1 j
  simp only [isRawValidAtJ, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, List.all_eq_true,
    List.mem_range] at h
  refine ⟨h.1.1.1.1.1, h.1.1.1.1.2, fun h1 ↦ h.1.1.1.2.elim (by simp [eqRel] at h1; simp [h1]) id,
    fun h1 ↦ h.1.1.2.elim (by simp [eRel] at h1; simp [h1]) id,
    fun h1 h2 ↦ h.1.2.elim (fun h' ↦ (h'.elim (fun a ↦ (a h1).elim) (fun b ↦ (b h2).elim))) id,
    fun m ↦ ?_⟩
  have hm := h.2 m.val m.isLt
  simp only [isRawValidAtM, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hm
  exact ⟨fun h1 h2 ↦ hm.1.elim (·.elim (by simp [eqRel] at h1; simp [h1])
      (by simp [eqRel] at h2; simp [h2])) id,
    fun h1 h2 ↦ hm.2.elim (·.elim (by simp [eRel] at h1; simp [h1])
      (by simp [eRel] at h2; simp [h2])) id⟩

theorem eqRel_refl {n k : ℕ} (C : JaniczakConfig n k) (x : Fin k) : C.eqRel x x = true :=
  (valid_I C x).1

theorem eqRel_symm {n k : ℕ} (C : JaniczakConfig n k) (x y : Fin k) (h : C.eqRel x y = true) :
    C.eqRel y x = true := (valid_J C x y).1 ▸ h

theorem eqRel_trans {n k : ℕ} (C : JaniczakConfig n k) (x y z : Fin k)
    (h1 : C.eqRel x y = true) (h2 : C.eqRel y z = true) : C.eqRel x z = true :=
  ((valid_J C x y).2.2.2.2.2 z).1 h1 h2

theorem eRel_refl {n k : ℕ} (C : JaniczakConfig n k) (x : Fin k) : C.eRel x x = true :=
  (valid_I C x).2.1

theorem eRel_symm {n k : ℕ} (C : JaniczakConfig n k) (x y : Fin k) (h : C.eRel x y = true) :
    C.eRel y x = true := (valid_J C x y).2.1 ▸ h

theorem eRel_trans {n k : ℕ} (C : JaniczakConfig n k) (x y z : Fin k)
    (h1 : C.eRel x y = true) (h2 : C.eRel y z = true) : C.eRel x z = true :=
  ((valid_J C x y).2.2.2.2.2 z).2 h1 h2

theorem eqRel_le_eRel {n k : ℕ} (C : JaniczakConfig n k) (x y : Fin k) (h : C.eqRel x y = true) :
    C.eRel x y = true := (valid_J C x y).2.2.1 h

theorem smallSizes_sub {n k : ℕ} (C : JaniczakConfig n k) : C.smallSizes ⊆ Finset.Ico 1 n :=
  Finset.filter_subset _ _

theorem classSize_ge {n k : ℕ} (C : JaniczakConfig n k) (x : Fin k) : 1 ≤ C.classSize x :=
  (valid_I C x).2.2.1

theorem classSize_le {n k : ℕ} (C : JaniczakConfig n k) (x : Fin k) : C.classSize x ≤ n :=
  (valid_I C x).2.2.2.1

theorem classSize_mem {n k : ℕ} (C : JaniczakConfig n k) (x : Fin k) (h : C.classSize x < n) :
    C.classSize x ∈ C.smallSizes := (valid_I C x).2.2.2.2.1 h

theorem classSize_congr {n k : ℕ} (C : JaniczakConfig n k) (x y : Fin k) (h : C.eRel x y = true) :
    C.classSize x = C.classSize y := (valid_J C x y).2.2.2.1 h

theorem smallSize_unique {n k : ℕ} (C : JaniczakConfig n k) (x y : Fin k)
    (hlt : C.classSize x < n) (heq : C.classSize x = C.classSize y) : C.eRel x y = true :=
  (valid_J C x y).2.2.2.2.1 hlt heq

theorem classCount_le {n k : ℕ} (C : JaniczakConfig n k) (x : Fin k) (hlt : C.classSize x < n)
    (S : Finset (Fin k)) (hS : ∀ y ∈ S, C.eRel x y = true)
    (hneq : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → C.eqRel y z = false) : S.card ≤ C.classSize x := by
  classical
  let minRep : Fin k → Fin k := fun y ↦ (Finset.univ.filter fun z : Fin k ↦ C.eqRel z y = true).min'
    ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, C.eqRel_refl y⟩⟩
  have hrepEq (y : Fin k) : C.eqRel (minRep y) y = true := (Finset.mem_filter.1 (Finset.min'_mem
    (Finset.univ.filter fun z : Fin k ↦ C.eqRel z y = true)
    ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, C.eqRel_refl y⟩⟩)).2
  have hrepMin (y z : Fin k) (hz : z.val < (minRep y).val) : C.eqRel z y = false := by
    by_contra htf; exact (Finset.min'_le _ z (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Bool.eq_true_of_not_eq_false htf⟩)).not_gt hz
  have hinj : ∀ a ∈ S, ∀ b ∈ S, minRep a = minRep b → a = b := fun a ha b hb hab ↦ by
    by_contra hne; have h1 := C.eqRel_symm _ _ (hrepEq a); rw [hab] at h1
    have ht := C.eqRel_trans a (minRep b) b h1 (hrepEq b); rw [hneq a ha b hb hne] at ht; cases ht
  have hsub : S.image (fun y ↦ (minRep y).val) ⊆ ((List.range k).filter fun y ↦
      rawGet C.raw.1.2 x.val y && ((List.range y).all fun z ↦ !rawGet C.raw.1.1 z y)).toFinset := by
    intro m hm; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hm
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      List.all_eq_true, Bool.not_eq_true']
    refine ⟨(minRep y).isLt, C.eRel_trans x y (minRep y) (hS y hy)
      (C.eqRel_le_eRel _ _ (C.eqRel_symm _ _ (hrepEq y))), fun z hz ↦ ?_⟩
    by_contra htf; have hzy := C.eqRel_trans ⟨z, lt_trans hz (minRep y).isLt⟩ (minRep y) y
      (Bool.eq_true_of_not_eq_false htf) (hrepEq y)
    have hfalse := hrepMin y ⟨z, lt_trans hz (minRep y).isLt⟩ hz; rw [hzy] at hfalse; cases hfalse
  exact (Finset.card_image_of_injOn fun a ha b hb hab ↦ hinj a ha b hb (Fin.ext hab)).symm ▸
    (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans
      ((valid_I C x).2.2.2.2.2.2 hlt))

/-- Complete computable list of all valid configurations `JaniczakConfig n k`. -/
def allConfigs (n k : ℕ) : List (JaniczakConfig n k) :=
  (allRawConfigs n k).attach.filterMap fun ⟨r, _⟩ ↦
    if h : isRawValid n k r = true then some ⟨r, h⟩ else none

theorem mem_allConfigs {n k : ℕ} (C : JaniczakConfig n k) : C ∈ allConfigs n k := by
  have hv := valid_unfold C
  have hmem : C.raw ∈ allRawConfigs n k := by
    refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨(C.raw.1.1, C.raw.1.2), List.mem_flatMap.2
      ⟨C.raw.1.1, mem_allListsOf hv.1.1 fun x hx ↦ mem_allListsOf (hv.1.2 x hx) fun b _ ↦ by
        cases b <;> simp, List.mem_map.2 ⟨C.raw.1.2, mem_allListsOf hv.2.1.1 fun x hx ↦
        mem_allListsOf (hv.2.1.2 x hx) fun b _ ↦ by cases b <;> simp, rfl⟩⟩, List.mem_map.2
      ⟨(C.raw.2.1, C.raw.2.2), List.mem_flatMap.2 ⟨C.raw.2.1, mem_allListsOf hv.2.2.1 fun b _ ↦ by
        cases b <;> simp, List.mem_map.2 ⟨C.raw.2.2, mem_allListsOf hv.2.2.2.1 fun s hs ↦ ?_,
        rfl⟩⟩, rfl⟩⟩, C.valid⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    have hle := C.classSize_le ⟨i, by rw [← hv.2.2.2.1]; exact hi⟩
    simp only [classSize, rawSize, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some] at hle
    exact List.mem_range.2 (Nat.lt_succ_of_le hle)
  exact List.mem_filterMap.2 ⟨⟨C.raw, hmem⟩, List.mem_attach _ _, by simp [C.valid]⟩

theorem map_raw_allConfigs (n k : ℕ) :
    (allConfigs n k).map JaniczakConfig.raw = allRawConfigs n k := by
  rw [allConfigs, List.map_filterMap]
  trans (allRawConfigs n k).attach.filterMap fun x ↦ some x.val
  · congr 1; funext ⟨r, hr⟩; simp [(List.mem_filter.1 hr).2]
  · have hfm : ∀ l : List RawCfg, l.attach.filterMap (fun x ↦ some x.val) = l := fun l ↦ by
      induction l with
      | nil => rfl | cons a t ih =>
        simp only [List.attach_cons, List.filterMap_cons, List.filterMap_map]
        exact congrArg (a :: ·) ih
    exact hfm (allRawConfigs n k)

private lemma rawGet_take_map {k a b : ℕ} (m : List (List Bool)) (hk : m.length = k + 1)
    (hm : ∀ x ∈ m, x.length = k + 1) (ha : a < k) (hb : b < k) :
    rawGet ((m.take k).map (·.take k)) a b = rawGet m a b := by
  have ha1 : a < ((m.take k).map (·.take k)).length := by simp [hk]; omega
  have ha2 : a < m.length := hk ▸ Nat.lt_succ_of_lt ha
  have hb1 : b < (m[a].take k).length := by
    rw [List.length_take, hm _ (List.getElem_mem ha2)]; exact lt_min hb (Nat.lt_succ_of_lt hb)
  have hb2 : b < m[a].length := by rw [hm _ (List.getElem_mem ha2)]; exact Nat.lt_succ_of_lt hb
  simp only [rawGet, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem ha1, Option.getD_some, List.getElem_map, List.getElem_take,
    List.getElem?_eq_getElem hb1, Option.getD_some, List.getElem_take,
    List.getElem?_eq_getElem ha2, Option.getD_some, List.getElem?_eq_getElem hb2, Option.getD_some]

private lemma rawSize_take {k a : ℕ} (l : List ℕ) (hk : l.length = k + 1) (ha : a < k) :
    rawSize (l.take k) a = rawSize l a := by
  have ha1 : a < (l.take k).length := by simp [hk]; omega
  have ha2 : a < l.length := hk ▸ Nat.lt_succ_of_lt ha
  rw [rawSize, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha1, Option.getD_some,
    List.getElem_take, rawSize, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha2,
    Option.getD_some]

private lemma isRawValid_rawRestrict {n k : ℕ} {r : RawCfg} (hv : isRawValid n (k + 1) r = true) :
    isRawValid n k (rawRestrict k r) = true := by
  simp only [isRawValid, rawRestrict, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.all_eq_true, List.mem_range] at hv ⊢
  have hr1 : r.1.1.length = k + 1 := hv.1.1.1.1.1.1.1
  have hr1r : ∀ x ∈ r.1.1, x.length = k + 1 := hv.1.1.1.1.1.1.2
  have hr2 : r.1.2.length = k + 1 := hv.1.1.1.1.1.2
  have hr2r : ∀ x ∈ r.1.2, x.length = k + 1 := hv.1.1.1.1.2
  have hr4 : r.2.2.length = k + 1 := hv.1.1.2
  refine ⟨⟨⟨⟨⟨⟨⟨by simp [hr1], fun x hx ↦ ?_⟩, by simp [hr2]⟩, fun x hx ↦ ?_⟩, hv.1.1.1.2⟩,
    by simp [hr4]⟩, hv.1.2⟩, fun i hi ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; simp [hr1r y (List.mem_of_mem_take hy)]
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; simp [hr2r y (List.mem_of_mem_take hy)]
  · have hvi := hv.2 i (Nat.lt_succ_of_lt hi)
    simp only [isRawValidAtI, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.mem_range, isRawValidAtJ, isRawValidAtM, decide_eq_true_eq] at hvi ⊢
    have hfilt : ((List.range k).filter fun y ↦ rawGet ((r.1.2.take k).map (·.take k)) i y &&
        ((List.range y).all fun z ↦ !rawGet ((r.1.1.take k).map (·.take k)) z y)) =
        (List.range k).filter fun y ↦
          rawGet r.1.2 i y && ((List.range y).all fun z ↦ !rawGet r.1.1 z y) := by
      refine List.filter_congr fun y hy ↦ ?_
      rw [List.mem_range] at hy; rw [rawGet_take_map r.1.2 hr2 hr2r hi hy]; congr 1
      apply Bool.eq_iff_iff.2; simp only [List.all_eq_true, List.mem_range]
      exact ⟨fun h z hz ↦ by rw [← rawGet_take_map r.1.1 hr1 hr1r (hz.trans hy) hy]; exact h z hz,
        fun h z hz ↦ by rw [rawGet_take_map r.1.1 hr1 hr1r (hz.trans hy) hy]; exact h z hz⟩
    have hsub := ((List.range_sublist.2 (Nat.le_succ k)).filter fun y ↦
      rawGet r.1.2 i y && ((List.range y).all fun z ↦ !rawGet r.1.1 z y))
    rw [rawGet_take_map r.1.1 hr1 hr1r hi hi, rawGet_take_map r.1.2 hr2 hr2r hi hi,
      rawSize_take r.2.2 hr4 hi]
    refine ⟨⟨⟨⟨⟨⟨hvi.1.1.1.1.1.1, hvi.1.1.1.1.1.2⟩, hvi.1.1.1.1.2⟩, hvi.1.1.1.2⟩, hvi.1.1.2⟩,
      fun j hj ↦ ?_⟩, ?_⟩
    · have hvj := hvi.1.2 j (Nat.lt_succ_of_lt hj)
      rw [rawGet_take_map r.1.1 hr1 hr1r hi hj, rawGet_take_map r.1.1 hr1 hr1r hj hi,
        rawGet_take_map r.1.2 hr2 hr2r hi hj, rawGet_take_map r.1.2 hr2 hr2r hj hi,
        rawSize_take r.2.2 hr4 hj]
      refine ⟨hvj.1, fun m hm ↦ ?_⟩
      rw [rawGet_take_map r.1.1 hr1 hr1r hj hm, rawGet_take_map r.1.1 hr1 hr1r hi hm,
        rawGet_take_map r.1.2 hr2 hr2r hj hm, rawGet_take_map r.1.2 hr2 hr2r hi hm]
      exact hvj.2 m (Nat.lt_succ_of_lt hm)
    · rw [hfilt]; exact hvi.2.elim Or.inl fun h2 ↦ Or.inr (hsub.length_le.trans h2)

/-- Restrict a `(k + 1)`-variable configuration to its first `k` variables. -/
def restrict {n k : ℕ} (C : JaniczakConfig n (k + 1)) : JaniczakConfig n k :=
  ⟨rawRestrict k C.raw, by exact isRawValid_rawRestrict C.valid⟩

@[simp] theorem eqRel_restrict {n k : ℕ} (C : JaniczakConfig n (k + 1)) (i j : Fin k) :
    C.restrict.eqRel i j = C.eqRel i.castSucc j.castSucc :=
  let v := valid_unfold C; rawGet_take_map C.raw.1.1 v.1.1 v.1.2 i.isLt j.isLt

@[simp] theorem eRel_restrict {n k : ℕ} (C : JaniczakConfig n (k + 1)) (i j : Fin k) :
    C.restrict.eRel i j = C.eRel i.castSucc j.castSucc :=
  let v := valid_unfold C; rawGet_take_map C.raw.1.2 v.2.1.1 v.2.1.2 i.isLt j.isLt

@[simp] theorem smallSizes_restrict {n k : ℕ} (C : JaniczakConfig n (k + 1)) :
    C.restrict.smallSizes = C.smallSizes := rfl

@[simp] theorem classSize_restrict {n k : ℕ} (C : JaniczakConfig n (k + 1)) (i : Fin k) :
    C.restrict.classSize i = C.classSize i.castSucc :=
  rawSize_take C.raw.2.2 (valid_unfold C).2.2.2.1 i.isLt

/-- Extensionality for `JaniczakConfig` via `eqRel`, `eRel`, `smallSizes`, and `classSize`. -/
@[ext] theorem ext {n k : ℕ} {C₁ C₂ : JaniczakConfig n k}
    (heq : ∀ i j : Fin k, C₁.eqRel i j = C₂.eqRel i j)
    (he : ∀ i j : Fin k, C₁.eRel i j = C₂.eRel i j)
    (hs : C₁.smallSizes = C₂.smallSizes)
    (hsz : ∀ i : Fin k, C₁.classSize i = C₂.classSize i) : C₁ = C₂ := by
  have v₁ := valid_unfold C₁
  have v₂ := valid_unfold C₂
  have list_ext_bool (l₁ l₂ : List Bool) (hl : l₁.length = l₂.length)
      (hd : ∀ i < l₁.length, l₁.getD i false = l₂.getD i false) : l₁ = l₂ :=
    List.ext_getElem hl fun i hi₁ hi₂ ↦ by
      simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using hd i hi₁
  have mat_ext (m₁ m₂ : List (List Bool)) (hm1 : m₁.length = k ∧ ∀ r ∈ m₁, r.length = k)
      (hm2 : m₂.length = k ∧ ∀ r ∈ m₂, r.length = k)
      (hd : ∀ i j : Fin k, rawGet m₁ i.val j.val = rawGet m₂ i.val j.val) : m₁ = m₂ :=
    List.ext_getElem (hm1.1.trans hm2.1.symm) fun i hi₁ hi₂ ↦
      list_ext_bool m₁[i] m₂[i] ((hm1.2 _ (List.getElem_mem hi₁)).trans
        (hm2.2 _ (List.getElem_mem hi₂)).symm) fun j hj₁ ↦ by
        have hik : i < k := hm1.1 ▸ hi₁
        have hjk : j < k := (hm1.2 _ (List.getElem_mem hi₁)) ▸ hj₁
        simpa [rawGet, List.getD_eq_getElem?_getD, hi₁, hi₂, hj₁,
          (hm2.2 _ (List.getElem_mem hi₂)) ▸ hjk] using hd ⟨i, hik⟩ ⟨j, hjk⟩
  have hraw : C₁.raw = C₂.raw := Prod.ext
    (Prod.ext (mat_ext _ _ v₁.1 v₂.1 heq) (mat_ext _ _ v₁.2.1 v₂.2.1 he))
    (Prod.ext
      (list_ext_bool _ _ (v₁.2.2.1.trans v₂.2.2.1.symm) fun i hi ↦ by
        have hin : i < n := v₁.2.2.1 ▸ hi
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact v₁.2.2.2.2.1.trans v₂.2.2.2.2.1.symm
        · have hmem : i ∈ C₁.smallSizes ↔ i ∈ C₂.smallSizes := by rw [hs]
          simp only [smallSizes, Finset.mem_filter, Finset.mem_Ico, Nat.succ_le_of_lt hpos, hin,
            and_self, true_and] at hmem
          exact Bool.eq_iff_iff.2 hmem)
      (List.ext_getElem (v₁.2.2.2.1.trans v₂.2.2.2.1.symm) fun i hi₁ hi₂ ↦ by
        simpa [classSize, rawSize, List.getD_eq_getElem?_getD, hi₁, hi₂] using
          hsz ⟨i, v₁.2.2.2.1 ▸ hi₁⟩))
  cases C₁; cases C₂; cases hraw; rfl

section OfRelations

variable {n k : ℕ} (eqR eR : Fin k → Fin k → Bool) (S : Finset ℕ) (sz : Fin k → ℕ)
  (heq_refl : ∀ i, eqR i i = true) (heq_symm : ∀ i j, eqR i j = eqR j i)
  (heq_trans : ∀ i j m, eqR i j = true → eqR j m = true → eqR i m = true)
  (he_refl : ∀ i, eR i i = true) (he_symm : ∀ i j, eR i j = eR j i)
  (he_trans : ∀ i j m, eR i j = true → eR j m = true → eR i m = true)
  (heq_le : ∀ i j, eqR i j = true → eR i j = true)
  (hsz_ge : ∀ i, 1 ≤ sz i) (hsz_le : ∀ i, sz i ≤ n)
  (hsz_mem : ∀ i, sz i < n → sz i ∈ S)
  (hsz_congr : ∀ i j, eR i j = true → sz i = sz j)
  (hsz_uniq : ∀ i j, sz i < n → sz i = sz j → eR i j = true)
  (hcard : ∀ i, sz i < n → ∀ T : Finset (Fin k),
    (∀ j ∈ T, eR i j = true) → (∀ a ∈ T, ∀ b ∈ T, a ≠ b → eqR a b = false) → T.card ≤ sz i)

/-- Construct a `JaniczakConfig n k` directly from Boolean relations, small exact sizes, and
class-size bounds satisfying the configuration invariants. -/
def ofRelations : JaniczakConfig n k := by
  let eqMat : List (List Bool) := List.ofFn fun i : Fin k ↦ List.ofFn fun j : Fin k ↦ eqR i j
  let eMat : List (List Bool) := List.ofFn fun i : Fin k ↦ List.ofFn fun j : Fin k ↦ eR i j
  let smallList : List Bool := List.ofFn fun i : Fin n ↦ decide (0 < i.val ∧ i.val ∈ S)
  let sizeList : List ℕ := List.ofFn fun i : Fin k ↦ sz i
  let raw : RawCfg := ((eqMat, eMat), (smallList, sizeList))
  have heqMat {a b : ℕ} (ha : a < k) (hb : b < k) : rawGet eqMat a b = eqR ⟨a, ha⟩ ⟨b, hb⟩ := by
    simp [rawGet, eqMat, List.getD_eq_getElem?_getD, ha, hb]
  have heMat {a b : ℕ} (ha : a < k) (hb : b < k) : rawGet eMat a b = eR ⟨a, ha⟩ ⟨b, hb⟩ := by
    simp [rawGet, eMat, List.getD_eq_getElem?_getD, ha, hb]
  have hsmall {s : ℕ} (hs : s < n) : smallList.getD s false = decide (0 < s ∧ s ∈ S) := by
    simp [smallList, List.getD_eq_getElem?_getD, hs]
  have hszGet {a : ℕ} (ha : a < k) : rawSize sizeList a = sz ⟨a, ha⟩ := by
    simp [rawSize, sizeList, List.getD_eq_getElem?_getD, ha]
  have h0 : smallList.getD 0 false = false := by
    by_cases hn0 : n = 0
    · subst hn0; simp [smallList]
    · rw [hsmall (Nat.pos_of_ne_zero hn0)]; simp
  have hvalid : isRawValid n k raw = true := by
    simp only [isRawValid, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
      List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨by simp [raw, eqMat], fun r hr ↦ ?_⟩, by simp [raw, eMat]⟩,
      fun r hr ↦ ?_⟩, by simp [raw, smallList]⟩, by simp [raw, sizeList]⟩, h0⟩, fun i hi ↦ ?_⟩
    · rw [List.mem_ofFn] at hr; obtain ⟨_, rfl⟩ := hr; simp
    · rw [List.mem_ofFn] at hr; obtain ⟨_, rfl⟩ := hr; simp
    · simp only [isRawValidAtI, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_range, raw]
      rw [heqMat hi hi, heMat hi hi, hszGet hi]
      refine ⟨⟨⟨⟨⟨⟨heq_refl _, he_refl _⟩, hsz_ge _⟩, hsz_le _⟩, ?_⟩, fun j hj ↦ ?_⟩, ?_⟩
      · by_cases hlt : sz ⟨i, hi⟩ < n
        · refine Or.inr ?_; rw [hsmall hlt, decide_eq_true_iff]
          exact ⟨hsz_ge ⟨i, hi⟩, hsz_mem ⟨i, hi⟩ hlt⟩
        · exact Or.inl hlt
      · simp only [isRawValidAtJ, isRawValidAtM, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not,
          beq_eq_false_iff_ne, List.all_eq_true, List.mem_range]
        rw [heqMat hi hj, heqMat hj hi, heMat hi hj, heMat hj hi, hszGet hi, hszGet hj]
        refine ⟨⟨⟨⟨⟨heq_symm _ _, he_symm _ _⟩, ?_⟩, ?_⟩, ?_⟩, fun m hm ↦ ?_⟩
        · cases h1 : eqR ⟨i, hi⟩ ⟨j, hj⟩
          · exact Or.inl rfl
          · exact Or.inr (heq_le _ _ h1)
        · cases h1 : eR ⟨i, hi⟩ ⟨j, hj⟩
          · exact Or.inl rfl
          · exact Or.inr (hsz_congr _ _ h1)
        · by_cases hlt : sz ⟨i, hi⟩ < n
          · by_cases heq : sz ⟨i, hi⟩ = sz ⟨j, hj⟩
            · exact Or.inr (hsz_uniq _ _ hlt heq)
            · exact Or.inl (Or.inr heq)
          · exact Or.inl (Or.inl hlt)
        · rw [heqMat hj hm, heqMat hi hm, heMat hj hm, heMat hi hm]
          refine ⟨?_, ?_⟩
          · cases h1 : eqR ⟨i, hi⟩ ⟨j, hj⟩
            · exact Or.inl (Or.inl rfl)
            · cases h2 : eqR ⟨j, hj⟩ ⟨m, hm⟩
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr (heq_trans _ _ _ h1 h2)
          · cases h1 : eR ⟨i, hi⟩ ⟨j, hj⟩
            · exact Or.inl (Or.inl rfl)
            · cases h2 : eR ⟨j, hj⟩ ⟨m, hm⟩
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr (he_trans _ _ _ h1 h2)
      · by_cases hlt : sz ⟨i, hi⟩ < n
        · refine Or.inr ?_; classical
          let L := (List.range k).filter fun y ↦
            rawGet eMat i y && (List.range y).all fun z ↦ !rawGet eqMat z y
          have hnodup : L.Nodup := List.Nodup.filter _ List.nodup_range
          let T : Finset (Fin k) := Finset.univ.filter fun y : Fin k ↦
            eR ⟨i, hi⟩ y = true ∧ ∀ z : Fin k, z.val < y.val → eqR z y = false
          have hsub : L.toFinset ⊆ T.image Fin.val := fun y hy ↦ by
            have hyf := List.mem_filter.1 (List.mem_toFinset.1 hy)
            have hyk : y < k := List.mem_range.1 hyf.1
            have hy2 := Bool.and_eq_true_iff.1 hyf.2
            have heiy : eR ⟨i, hi⟩ ⟨y, hyk⟩ = true := by simpa [heMat hi hyk] using hy2.1
            have hall : ∀ z : Fin k, z.val < y → eqR z ⟨y, hyk⟩ = false := fun z hz ↦ by
              have hzm := (List.all_eq_true.1 hy2.2) z.val (List.mem_range.2 hz)
              simpa [heqMat z.isLt hyk] using hzm
            exact Finset.mem_image.2
              ⟨⟨y, hyk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, heiy, hall⟩, rfl⟩
          have hT : T.card ≤ sz ⟨i, hi⟩ := hcard ⟨i, hi⟩ hlt T
            (fun _ hj ↦ (Finset.mem_filter.1 hj).2.1)
            fun a ha b hb hab ↦ by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hgt'
              · exact (Finset.mem_filter.1 hb).2.2 a hlt'
              · rw [heq_symm]; exact (Finset.mem_filter.1 ha).2.2 b hgt'
          calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
            _ ≤ (T.image Fin.val).card := Finset.card_le_card hsub
            _ ≤ T.card := Finset.card_image_le
            _ ≤ sz ⟨i, hi⟩ := hT
        · exact Or.inl hlt
  exact ⟨raw, hvalid⟩

@[simp] theorem eqRel_ofRelations (i j : Fin k) :
    (ofRelations eqR eR S sz heq_refl heq_symm heq_trans he_refl he_symm he_trans heq_le hsz_ge
      hsz_le hsz_mem hsz_congr hsz_uniq hcard).eqRel i j = eqR i j := by
  simp [ofRelations, eqRel, rawGet, List.getD_eq_getElem?_getD, i.isLt, j.isLt]

@[simp] theorem eRel_ofRelations (i j : Fin k) :
    (ofRelations eqR eR S sz heq_refl heq_symm heq_trans he_refl he_symm he_trans heq_le hsz_ge
      hsz_le hsz_mem hsz_congr hsz_uniq hcard).eRel i j = eR i j := by
  simp [ofRelations, eRel, rawGet, List.getD_eq_getElem?_getD, i.isLt, j.isLt]

@[simp] theorem smallSizes_ofRelations {m : ℕ} :
    m ∈ (ofRelations eqR eR S sz heq_refl heq_symm heq_trans he_refl he_symm he_trans heq_le
      hsz_ge hsz_le hsz_mem hsz_congr hsz_uniq hcard).smallSizes ↔ 1 ≤ m ∧ m < n ∧ m ∈ S := by
  simp only [ofRelations, smallSizes, Finset.mem_filter, Finset.mem_Ico,
    List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨⟨h1, hn⟩, hget⟩
    simp only [List.getElem?_ofFn, hn, ↓reduceDIte, Option.getD_some, decide_eq_true_eq] at hget
    exact ⟨h1, hn, hget.2⟩
  · rintro ⟨h1, hn, hmS⟩
    refine ⟨⟨h1, hn⟩, ?_⟩
    simp [hn, show 0 < m from h1, hmS]

@[simp] theorem classSize_ofRelations (i : Fin k) :
    (ofRelations eqR eR S sz heq_refl heq_symm heq_trans he_refl he_symm he_trans heq_le hsz_ge
      hsz_le hsz_mem hsz_congr hsz_uniq hcard).classSize i = sz i := by
  simp [ofRelations, classSize, rawSize, List.getD_eq_getElem?_getD, i.isLt]

end OfRelations

/-- Sanity check on `JaniczakConfig 2 2`: two elements of exact class size `1` must coincide. -/
theorem janiczakConfig_two_exact_one (C : JaniczakConfig 2 2)
    (h0 : C.classSize 0 = 1) (h1 : C.classSize 1 = 1) :
    C.eRel 0 1 = true ∧ C.eqRel 0 1 = true := by
  have he : C.eRel 0 1 = true := C.smallSize_unique 0 1 (by omega) (by omega)
  refine ⟨he, ?_⟩; by_contra hne
  have h01 : C.eqRel 0 1 = false := Bool.eq_false_iff.2 hne
  have h10 : C.eqRel 1 0 = false := Bool.eq_false_iff.2 fun ht ↦ hne (C.eqRel_symm 1 0 ht)
  have hcard := C.classCount_le 0 (by omega) Finset.univ (fun y _ ↦ by
    fin_cases y
    · exact C.eRel_refl 0
    · exact he) (fun y _ z _ hyz ↦ by
    fin_cases y <;> fin_cases z
    · exact (hyz rfl).elim
    · exact h01
    · exact h10
    · exact (hyz rfl).elim)
  simp [h0] at hcard

end JaniczakConfig

end FirstOrder.Language
