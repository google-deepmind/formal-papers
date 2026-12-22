module

public import PaperLib.ModelTheory.UniversalAlgebra.PolymorphismClone
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Temporal Structures, Named Relations, and Canonical Polymorphisms over $(\mathbb{Q}; <)$

This module defines temporal relations and temporal structures over $(\mathbb{Q}; <)$, the standard
benchmark temporal relations ($\mathrm{Betw}$, $\mathrm{Cycl}$, $\mathrm{Sep}$, $X$, $T_3$, $J$,
$R^{\min}_{\le}$, $S^{\mathrm{mi}}$), order-reversal duality (`dualRel`, `dualOp`), a general
countable total-preorder realization lemma into $(\mathbb{Q}; \le)$ with prescribed values on
finitely many points, and the canonical binary temporal polymorphisms ($\min$, $\mathrm{mi}$,
$\mathrm{mx}$, $\mathrm{ll}$, $\mathrm{lex}$, $\mathrm{pp}$) together with their local-closure
inclusions modulo $\mathrm{Aut}(\mathbb{Q}; <)$:

1. **Temporal relations and structures (`IsTemporalRelation`, `IsTemporalStructure`)**: relations
   first-order definable without parameters in $(\mathbb{Q}; \le)$ (equivalently $(\mathbb{Q}; <)$),
   transfer of oligomorphicity, $\omega$-categoricity, and `HasNoAlgebraicity` to all temporal
   structures, and first-order expansions of $(\mathbb{Q}; <)$ (`IsFOExpansionOfRatLt`).
2. **Duality and named temporal relations**: `dualRel`, `dualOp`, preservation equivalence
   `isPolymorphism_dualOp_dualRel_iff`, and temporal definability of `relLt`, `relLe`, `relNe`,
   `relBetw`, `relCycl`, `relSep`, `relX`, `relT3`, `relJ`, `relRMinLe`, and `relSMi`.
3. **Countable weak-linear-order realizer and canonical operations**: `exists_rat_realizer`,
   `opMin`, `opMi`, `opMx`, `opLl`, `opLex`, and `opPp`, proving their exact weak-linear-order
   laws, prescribed normalization values, preservation of `<`, injectivity of `opLl` and `opLex`,
   and the local-closure inclusions $\mathrm{pp} \in \overline{\langle \{m\} \cup
   \mathrm{Aut}(\mathbb{Q}; <)\rangle}$ for $m \in \{\min, \mathrm{mi}, \mathrm{mx}\}$ and
   $\mathrm{lex} \in \overline{\langle \{l\} \cup \mathrm{Aut}(\mathbb{Q}; <)\rangle}$ for
   $l \in \{\mathrm{ll}, \mathrm{dual\text{-}ll}\}$.

## Main definitions

* `PaperLib.Temporal.IsTemporalRelation`, `PaperLib.Temporal.IsTemporalStructure`,
  `PaperLib.Temporal.HasStrictOrderSymbol`, `PaperLib.Temporal.IsFOExpansionOfRatLt`.
* `PaperLib.Temporal.dualRel`, `PaperLib.Temporal.dualOp`.
* `PaperLib.Temporal.relLt`, `PaperLib.Temporal.relLe`, `PaperLib.Temporal.relNe`,
  `PaperLib.Temporal.relBetw`, `PaperLib.Temporal.relCycl`, `PaperLib.Temporal.relSep`,
  `PaperLib.Temporal.relX`, `PaperLib.Temporal.relT3`, `PaperLib.Temporal.relJ`,
  `PaperLib.Temporal.relRMinLe`, `PaperLib.Temporal.relSMi`.
* `PaperLib.Temporal.opMin`, `PaperLib.Temporal.opMi`, `PaperLib.Temporal.opMx`,
  `PaperLib.Temporal.opLl`, `PaperLib.Temporal.opLex`, `PaperLib.Temporal.opPp`.

## Main results

* `PaperLib.Temporal.IsTemporalStructure.isOmegaCategorical`,
  `PaperLib.Temporal.IsTemporalStructure.hasNoAlgebraicity`: every countable-signature temporal
  structure is $\omega$-categorical and has no algebraicity.
* `PaperLib.Temporal.isPolymorphism_dualOp_dualRel_iff`: `f` preserves `R` iff `dualOp f` preserves
  `dualRel R`.
* `PaperLib.Temporal.exists_rat_realizer`: every countable total preorder with finitely many
  strictly ordered anchor points admits an order-characterizing map into `ℚ` attaining prescribed
  strictly increasing rational values on those anchors.
* `PaperLib.Temporal.opPp_mem_localClosure_opMin`,
  `PaperLib.Temporal.opPp_mem_localClosure_opMi`,
  `PaperLib.Temporal.opPp_mem_localClosure_opMx`,
  `PaperLib.Temporal.opLex_mem_localClosure_opLl`,
  `PaperLib.Temporal.opLex_mem_localClosure_dualOp_opLl`: local-closure inclusions over
  $\mathrm{Aut}(\mathbb{Q}; <)$.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2):1–41, 2009.
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Chapter 12.
-/

public section

universe u v

namespace PaperLib.Temporal

open FirstOrder FirstOrder.Language PaperLib.ModelTheory PaperLib.UniversalAlgebra

section TemporalStructures

/-- A relation `R : Set (V → ℚ)` is **temporal** if it is first-order definable without parameters
in $(\mathbb{Q}; \le)$ (equivalently in $(\mathbb{Q}; <)$). -/
@[expose] def IsTemporalRelation {V : Type*} (R : Set (V → ℚ)) : Prop :=
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  (∅ : Set ℚ).Definable Language.order R

/-- A relational structure on `ℚ` is a **temporal structure** if every relation of its signature is
temporal. -/
class IsTemporalStructure (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ] : Prop where
  /-- Every relation symbol of `L` defines a temporal relation on `ℚ`. -/
  definable_rel : ∀ {k : ℕ} (R : L.Relations k),
    IsTemporalRelation {x : Fin k → ℚ | Structure.RelMap R x}

/-- A structure on `ℚ` has a strict order symbol if some binary relation symbol of `L` is
interpreted as `<` on `ℚ`. -/
@[expose] def HasStrictOrderSymbol (L : Language.{u, v}) [L.Structure ℚ] : Prop :=
  ∃ r : L.Relations 2, ∀ x : Fin 2 → ℚ, Structure.RelMap r x ↔ x 0 < x 1

/-- A relational structure on `ℚ` is a **first-order expansion of $(\mathbb{Q}; <)$** if all of its
relations are temporal and `<` is interpreted by a binary relation symbol of `L`. -/
@[expose] def IsFOExpansionOfRatLt (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ] : Prop :=
  IsTemporalStructure L ∧ HasStrictOrderSymbol L

theorem IsTemporalStructure.hasFinitelyManyOrbits (L : Language.{u, v}) [L.IsRelational]
    [L.Structure ℚ] [htemp : IsTemporalStructure L] : HasFinitelyManyOrbits L ℚ := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact HasFinitelyManyOrbits.of_definable_relational_expansion
    isOmegaCategorical_rat_order.hasFinitelyManyOrbits htemp.definable_rel

theorem IsTemporalStructure.isOmegaCategorical (L : Language.{u, v}) [L.IsRelational]
    [L.Structure ℚ] [IsTemporalStructure L] :
    IsOmegaCategorical L ℚ := by
  have : Infinite ℚ := isOmegaCategorical_rat_order.2.1
  exact (IsTemporalStructure.hasFinitelyManyOrbits L).isOmegaCategorical

theorem IsTemporalStructure.hasNoAlgebraicity (L : Language.{u, v}) [L.IsRelational]
    [L.Structure ℚ] [htemp : IsTemporalStructure L] : HasNoAlgebraicity L ℚ := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact HasNoAlgebraicity.of_definable_relational_expansion
    isOmegaCategorical_rat_order hasNoAlgebraicity_rat_order htemp.definable_rel

end TemporalStructures

section DualityAndNamedRelations

/-- The order-reversal dual $-R = \{a \mid -a \in R\}$ of a relation on `ℚ`. -/
@[expose] def dualRel {V : Type*} (R : Set (V → ℚ)) : Set (V → ℚ) :=
  {a | (fun i => -a i) ∈ R}

theorem mem_dualRel_iff {V : Type*} {R : Set (V → ℚ)} {a : V → ℚ} :
    a ∈ dualRel R ↔ (fun i => -a i) ∈ R := Iff.rfl

/-- The order-reversal dual $(x_1, \dots, x_m) \mapsto -f(-x_1, \dots, -x_m)$ of an operation on
`ℚ`. -/
@[expose] def dualOp {J : Type*} (f : (J → ℚ) → ℚ) : (J → ℚ) → ℚ :=
  fun a => -f (fun j => -a j)

theorem dualOp_eq {J : Type*} (f : (J → ℚ) → ℚ) (a : J → ℚ) :
    dualOp f a = -f (fun j => -a j) := rfl

@[simp]
theorem dualRel_dualRel {V : Type*} (R : Set (V → ℚ)) : dualRel (dualRel R) = R := by
  ext a
  simp [dualRel]

@[simp]
theorem dualOp_dualOp {J : Type*} (f : (J → ℚ) → ℚ) : dualOp (dualOp f) = f := by
  ext a
  simp [dualOp]

/-- An operation `f` preserves `R` if and only if `dualOp f` preserves `dualRel R`. -/
theorem isPolymorphism_dualOp_dualRel_iff {m : ℕ} {V : Type*} (f : (Fin m → ℚ) → ℚ)
    (R : Set (V → ℚ)) :
    IsPolymorphism (dualOp f) (dualRel R) ↔ IsPolymorphism f R := by
  constructor
  · intro h rows hrows
    have hneg : ∀ j, (fun i => -rows j i) ∈ dualRel R := fun j => by
      simp [dualRel, hrows j]
    have hres := h (fun j i => -rows j i) hneg
    simpa [dualRel, dualOp] using hres
  · intro h rows hrows
    change (fun i => -dualOp f (fun j => rows j i)) ∈ R
    simp only [dualOp, neg_neg]
    exact h (fun j i => -rows j i) hrows

theorem isPolymorphism_dualOp_iff {m : ℕ} {V : Type*} (f : (Fin m → ℚ) → ℚ) (R : Set (V → ℚ)) :
    IsPolymorphism (dualOp f) R ↔ IsPolymorphism f (dualRel R) := by
  rw [← isPolymorphism_dualOp_dualRel_iff, dualOp_dualOp]

/-- Strict order `<` on `ℚ` as a binary relation on `Fin 2 → ℚ`. -/
@[expose] def relLt : Set (Fin 2 → ℚ) := {x | x 0 < x 1}

/-- Weak order `≤` on `ℚ` as a binary relation on `Fin 2 → ℚ`. -/
@[expose] def relLe : Set (Fin 2 → ℚ) := {x | x 0 ≤ x 1}

/-- Disequality `≠` on `ℚ` as a binary relation on `Fin 2 → ℚ`. -/
@[expose] def relNe : Set (Fin 2 → ℚ) := {x | x 0 ≠ x 1}

/-- The ternary betweenness relation $\mathrm{Betw}$ on `ℚ`. -/
@[expose] def relBetw : Set (Fin 3 → ℚ) :=
  {x | (x 0 < x 1 ∧ x 1 < x 2) ∨ (x 2 < x 1 ∧ x 1 < x 0)}

/-- The ternary cyclic ordering relation $\mathrm{Cycl}$ on `ℚ`. -/
@[expose] def relCycl : Set (Fin 3 → ℚ) :=
  {x | (x 0 < x 1 ∧ x 1 < x 2) ∨ (x 1 < x 2 ∧ x 2 < x 0) ∨ (x 2 < x 0 ∧ x 0 < x 1)}

/-- The 4-ary cyclic separation relation $\mathrm{Sep}$ on `ℚ`: `{x 0, x 1}` separates
`{x 2, x 3}` on the cyclic order of `ℚ`. -/
@[expose] def relSep : Set (Fin 4 → ℚ) :=
  {x | (x 0 < x 2 ∧ x 2 < x 1 ∧ x 1 < x 3) ∨ (x 1 < x 2 ∧ x 2 < x 0 ∧ x 0 < x 3) ∨
       (x 0 < x 3 ∧ x 3 < x 1 ∧ x 1 < x 2) ∨ (x 1 < x 3 ∧ x 3 < x 0 ∧ x 0 < x 2) ∨
       (x 2 < x 0 ∧ x 0 < x 3 ∧ x 3 < x 1) ∨ (x 2 < x 1 ∧ x 1 < x 3 ∧ x 3 < x 0) ∨
       (x 3 < x 0 ∧ x 0 < x 2 ∧ x 2 < x 1) ∨ (x 3 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 0)}

/-- The ternary minimum-pair relation $X = \{(x,y,z) \mid x=y<z \vee x=z<y \vee y=z<x\}$. -/
@[expose] def relX : Set (Fin 3 → ℚ) :=
  {x | (x 0 = x 1 ∧ x 1 < x 2) ∨ (x 0 = x 2 ∧ x 2 < x 1) ∨ (x 1 = x 2 ∧ x 2 < x 0)}

/-- The ternary relation $T_3 = \{(x,y,z) \mid x=y<z \vee x=z<y\}$. -/
@[expose] def relT3 : Set (Fin 3 → ℚ) :=
  {x | (x 0 = x 1 ∧ x 1 < x 2) ∨ (x 0 = x 2 ∧ x 2 < x 1)}

/-- The ternary relation $J = \{(a_1,a_2,a_3) \in \mathbb{Q}^3 \mid a_1 = a_2 \vee
(a_3 < a_1 \wedge a_3 < a_2)\}$. -/
@[expose] def relJ : Set (Fin 3 → ℚ) :=
  {x | x 0 = x 1 ∨ (x 2 < x 0 ∧ x 2 < x 1)}

/-- Clause-conjunction normal form of `relJ`:
$(a \ge b \vee a > c) \wedge (b \ge a \vee b > c)$. -/
theorem relJ_eq_clauses :
    relJ = {x : Fin 3 → ℚ | (x 1 ≤ x 0 ∨ x 2 < x 0) ∧ (x 0 ≤ x 1 ∨ x 2 < x 1)} := by
  ext x
  simp only [relJ, Set.mem_ofPred_eq]
  constructor
  · rintro (heq | ⟨h1, h2⟩)
    · exact ⟨Or.inl heq.ge, Or.inl heq.le⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩
  · rintro ⟨h1, h2⟩
    rcases h1 with hle1 | hlt1 <;> rcases h2 with hle2 | hlt2
    · exact Or.inl (le_antisymm hle2 hle1)
    · exact Or.inr ⟨hlt2.trans_le hle1, hlt2⟩
    · exact Or.inr ⟨hlt1, hlt1.trans_le hle2⟩
    · exact Or.inr ⟨hlt1, hlt2⟩

/-- The ternary relation $R^{\min}_{\le} = \{(x,y,z) \mid x \ge y \vee x \ge z\}$. -/
@[expose] def relRMinLe : Set (Fin 3 → ℚ) :=
  {x | x 1 ≤ x 0 ∨ x 2 ≤ x 0}

/-- The ternary relation $S^{\mathrm{mi}} = \{(x,y,z) \mid x \neq y \vee x \ge z\}$. -/
@[expose] def relSMi : Set (Fin 3 → ℚ) :=
  {x | x 0 ≠ x 1 ∨ x 2 ≤ x 0}

theorem mem_relLt_iff {x : Fin 2 → ℚ} : x ∈ relLt ↔ x 0 < x 1 := Iff.rfl
theorem mem_relLe_iff {x : Fin 2 → ℚ} : x ∈ relLe ↔ x 0 ≤ x 1 := Iff.rfl
theorem mem_relNe_iff {x : Fin 2 → ℚ} : x ∈ relNe ↔ x 0 ≠ x 1 := Iff.rfl
theorem mem_relBetw_iff {x : Fin 3 → ℚ} :
    x ∈ relBetw ↔ (x 0 < x 1 ∧ x 1 < x 2) ∨ (x 2 < x 1 ∧ x 1 < x 0) := Iff.rfl
theorem mem_relCycl_iff {x : Fin 3 → ℚ} :
    x ∈ relCycl ↔ (x 0 < x 1 ∧ x 1 < x 2) ∨ (x 1 < x 2 ∧ x 2 < x 0) ∨ (x 2 < x 0 ∧ x 0 < x 1) :=
  Iff.rfl
theorem mem_relSep_iff {x : Fin 4 → ℚ} :
    x ∈ relSep ↔ (x 0 < x 2 ∧ x 2 < x 1 ∧ x 1 < x 3) ∨ (x 1 < x 2 ∧ x 2 < x 0 ∧ x 0 < x 3) ∨
      (x 0 < x 3 ∧ x 3 < x 1 ∧ x 1 < x 2) ∨ (x 1 < x 3 ∧ x 3 < x 0 ∧ x 0 < x 2) ∨
      (x 2 < x 0 ∧ x 0 < x 3 ∧ x 3 < x 1) ∨ (x 2 < x 1 ∧ x 1 < x 3 ∧ x 3 < x 0) ∨
      (x 3 < x 0 ∧ x 0 < x 2 ∧ x 2 < x 1) ∨ (x 3 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 0) := Iff.rfl
theorem mem_relX_iff {x : Fin 3 → ℚ} :
    x ∈ relX ↔ (x 0 = x 1 ∧ x 1 < x 2) ∨ (x 0 = x 2 ∧ x 2 < x 1) ∨ (x 1 = x 2 ∧ x 2 < x 0) :=
  Iff.rfl
theorem mem_relT3_iff {x : Fin 3 → ℚ} :
    x ∈ relT3 ↔ (x 0 = x 1 ∧ x 1 < x 2) ∨ (x 0 = x 2 ∧ x 2 < x 1) := Iff.rfl
theorem mem_relJ_iff {x : Fin 3 → ℚ} :
    x ∈ relJ ↔ x 0 = x 1 ∨ (x 2 < x 0 ∧ x 2 < x 1) := Iff.rfl
theorem mem_relRMinLe_iff {x : Fin 3 → ℚ} : x ∈ relRMinLe ↔ x 1 ≤ x 0 ∨ x 2 ≤ x 0 := Iff.rfl
theorem mem_relSMi_iff {x : Fin 3 → ℚ} : x ∈ relSMi ↔ x 0 ≠ x 1 ∨ x 2 ≤ x 0 := Iff.rfl

theorem dualRel_relLt : dualRel relLt = {x : Fin 2 → ℚ | x 1 < x 0} := by
  ext x
  simp [dualRel, relLt]

theorem dualRel_relLe : dualRel relLe = {x : Fin 2 → ℚ | x 1 ≤ x 0} := by
  ext x
  simp [dualRel, relLe]

theorem dualRel_relNe : dualRel relNe = relNe := by
  ext x
  simp [dualRel, relNe]

theorem isTemporalRelation_varEq {V : Type*} (i j : V) :
    IsTemporalRelation {x : V → ℚ | x i = x j} := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  rw [IsTemporalRelation, Set.empty_definable_iff]
  exact ⟨(Term.var i).equal (Term.var j), by ext x; simp⟩

theorem isTemporalRelation_varLe {V : Type*} (i j : V) :
    IsTemporalRelation {x : V → ℚ | x i ≤ x j} := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  rw [IsTemporalRelation, Set.empty_definable_iff]
  refine ⟨leSymb.formula₂ (Term.var i) (Term.var j), ?_⟩
  ext x
  simp

theorem isTemporalRelation_varLt {V : Type*} (i j : V) :
    IsTemporalRelation {x : V → ℚ | x i < x j} := by
  have heq : {x : V → ℚ | x i < x j} =
      {x : V → ℚ | x i ≤ x j} ∩ {x : V → ℚ | x j ≤ x i}ᶜ := by
    ext x
    change x i < x j ↔ x i ≤ x j ∧ ¬(x j ≤ x i)
    exact lt_iff_le_not_ge
  rw [heq]
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact (isTemporalRelation_varLe i j).inter (isTemporalRelation_varLe j i).compl

theorem isTemporalRelation_relLt : IsTemporalRelation relLt := isTemporalRelation_varLt 0 1

theorem isTemporalRelation_relLe : IsTemporalRelation relLe := isTemporalRelation_varLe 0 1

theorem isTemporalRelation_relNe : IsTemporalRelation relNe := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact (isTemporalRelation_varEq (V := Fin 2) 0 1).compl

theorem isTemporalRelation_relBetw : IsTemporalRelation relBetw := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact ((isTemporalRelation_varLt 0 1).inter (isTemporalRelation_varLt 1 2)).union
    ((isTemporalRelation_varLt 2 1).inter (isTemporalRelation_varLt 1 0))

theorem isTemporalRelation_relCycl : IsTemporalRelation relCycl := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact ((isTemporalRelation_varLt 0 1).inter (isTemporalRelation_varLt 1 2)).union
    (((isTemporalRelation_varLt 1 2).inter (isTemporalRelation_varLt 2 0)).union
      ((isTemporalRelation_varLt 2 0).inter (isTemporalRelation_varLt 0 1)))

theorem isTemporalRelation_relSep : IsTemporalRelation relSep := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  let ch (a b c d : Fin 4) := (isTemporalRelation_varLt a b).inter
    ((isTemporalRelation_varLt b c).inter (isTemporalRelation_varLt c d))
  exact (ch 0 2 1 3).union ((ch 1 2 0 3).union ((ch 0 3 1 2).union ((ch 1 3 0 2).union
    ((ch 2 0 3 1).union ((ch 2 1 3 0).union ((ch 3 0 2 1).union (ch 3 1 2 0)))))))

theorem isTemporalRelation_relX : IsTemporalRelation relX := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact ((isTemporalRelation_varEq 0 1).inter (isTemporalRelation_varLt 1 2)).union
    (((isTemporalRelation_varEq 0 2).inter (isTemporalRelation_varLt 2 1)).union
      ((isTemporalRelation_varEq 1 2).inter (isTemporalRelation_varLt 2 0)))

theorem isTemporalRelation_relT3 : IsTemporalRelation relT3 := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact ((isTemporalRelation_varEq 0 1).inter (isTemporalRelation_varLt 1 2)).union
    ((isTemporalRelation_varEq 0 2).inter (isTemporalRelation_varLt 2 1))

theorem isTemporalRelation_relJ : IsTemporalRelation relJ := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact (isTemporalRelation_varEq 0 1).union
    ((isTemporalRelation_varLt 2 0).inter (isTemporalRelation_varLt 2 1))

theorem isTemporalRelation_relRMinLe : IsTemporalRelation relRMinLe := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact (isTemporalRelation_varLe 1 0).union (isTemporalRelation_varLe 2 0)

theorem isTemporalRelation_relSMi : IsTemporalRelation relSMi := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact (isTemporalRelation_varEq (V := Fin 3) 0 1).compl.union (isTemporalRelation_varLe 2 0)

end DualityAndNamedRelations

section PreorderRealizer

/-- Every finite strictly ordered configuration `src : Fin r → ℚ` and `dst : Fin r → ℚ` extends to
an order-automorphism `α : ℚ ≃o ℚ` with `∀ i, α (src i) = dst i`. -/
theorem exists_rat_orderIso_interpolating {r : ℕ} (src dst : Fin r → ℚ)
    (hsrc : StrictMono src) (hdst : StrictMono dst) :
    ∃ α : ℚ ≃o ℚ, ∀ i : Fin r, α (src i) = dst i := by
  classical
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  let S : Language.order.Substructure ℚ := Substructure.closure Language.order (Set.range src)
  have hS_coe : (S : Set ℚ) = Set.range src := Substructure.closure_eq_of_isRelational _ _
  have hidx : ∀ x : S, ∃ i : Fin r, src i = x.val := fun x => by
    have hx : x.val ∈ (S : Set ℚ) := x.property; rwa [hS_coe] at hx
  have hf_mono : StrictMono (fun x : S => dst (hidx x).choose) := fun u v huv =>
    hdst (hsrc.lt_iff_lt.mp (by rw [(hidx u).choose_spec, (hidx v).choose_spec]; exact huv))
  obtain ⟨g, hg⟩ := (isFraisseLimit_of_countable_nonempty_dlo ℚ).ultrahomogeneous S
    (Substructure.fg_closure (Set.finite_range src))
    (StrongHomClass.toEmbedding (OrderEmbedding.ofStrictMono _ hf_mono))
  have hIsoClass := StrongHomClass.toOrderIsoClass Language.order ℚ ℚ (ℚ ≃[Language.order] ℚ)
  refine ⟨⟨g.toEquiv, @OrderIsoClass.map_le_map_iff _ _ _ _ _ _ hIsoClass g⟩, fun i => ?_⟩
  have hiS : src i ∈ S := Substructure.subset_closure ⟨i, rfl⟩
  exact (congrFun (congrArg DFunLike.coe hg) ⟨src i, hiS⟩).symm.trans
    (congrArg dst (hsrc.injective (hidx ⟨src i, hiS⟩).choose_spec))

end PreorderRealizer

section ConstructiveRealizer

private def intToNat : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

private def natToInt (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else Int.negSucc (n / 2)

private theorem natToInt_intToNat (z : ℤ) : natToInt (intToNat z) = z := by
  cases z with
  | ofNat n => simp [intToNat, natToInt]
  | negSucc n =>
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [intToNat, natToInt, h1, h2]

private def ratToNat (q : ℚ) : ℕ := Nat.pair (intToNat q.num) q.den

private def natToRat (n : ℕ) : ℚ := ((natToInt (Nat.unpair n).1 : ℚ) / ((Nat.unpair n).2 : ℚ))

private theorem natToRat_ratToNat (q : ℚ) : natToRat (ratToNat q) = q := by
  simp [natToRat, ratToNat, Nat.unpair_pair, natToInt_intToNat, Rat.num_div_den]

private def pairRatToNat (a : Fin 2 → ℚ) : ℕ := Nat.pair (ratToNat (a 0)) (ratToNat (a 1))

private def natToPairRat (n : ℕ) : Fin 2 → ℚ :=
  ![natToRat (Nat.unpair n).1, natToRat (Nat.unpair n).2]

private theorem natToPairRat_pairRatToNat (a : Fin 2 → ℚ) :
    natToPairRat (pairRatToNat a) = a := by
  ext i; fin_cases i <;> simp [natToPairRat, pairRatToNat, Nat.unpair_pair, natToRat_ratToNat]

private def listMax? : List ℚ → Option ℚ
  | [] => none
  | q :: qs => some (match listMax? qs with | none => q | some m => max q m)

private def listMin? : List ℚ → Option ℚ
  | [] => none
  | q :: qs => some (match listMin? qs with | none => q | some m => min q m)

private theorem listMax?_eq_none_iff {l : List ℚ} : listMax? l = none ↔ l = [] := by
  cases l <;> simp [listMax?]

private theorem listMin?_eq_none_iff {l : List ℚ} : listMin? l = none ↔ l = [] := by
  cases l <;> simp [listMin?]

private theorem listMax?_spec {l : List ℚ} {m : ℚ} (h : listMax? l = some m) :
    m ∈ l ∧ ∀ q ∈ l, q ≤ m := by
  induction l generalizing m with
  | nil => simp [listMax?] at h
  | cons x xs ih =>
    simp only [listMax?, Option.some.injEq] at h
    cases hm : listMax? xs with
    | none =>
      rw [hm] at h; subst h
      have hxs : xs = [] := listMax?_eq_none_iff.mp hm
      subst hxs; exact ⟨List.mem_cons_self, fun q hq => by simp_all⟩
    | some m' =>
      rw [hm] at h; subst h; dsimp only; obtain ⟨hm'_mem, hm'_ge⟩ := ih hm
      refine ⟨?_, fun q hq => ?_⟩
      · rcases le_total x m' with hle | hle
        · rw [max_eq_right hle]; exact List.mem_cons_of_mem x hm'_mem
        · rw [max_eq_left hle]; exact List.mem_cons_self
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact le_max_left _ _
        · exact (hm'_ge q hq).trans (le_max_right _ _)

private theorem listMin?_spec {l : List ℚ} {m : ℚ} (h : listMin? l = some m) :
    m ∈ l ∧ ∀ q ∈ l, m ≤ q := by
  induction l generalizing m with
  | nil => simp [listMin?] at h
  | cons x xs ih =>
    simp only [listMin?, Option.some.injEq] at h
    cases hm : listMin? xs with
    | none =>
      rw [hm] at h; subst h
      have hxs : xs = [] := listMin?_eq_none_iff.mp hm
      subst hxs; exact ⟨List.mem_cons_self, fun q hq => by simp_all⟩
    | some m' =>
      rw [hm] at h; subst h; dsimp only; obtain ⟨hm'_mem, hm'_le⟩ := ih hm
      refine ⟨?_, fun q hq => ?_⟩
      · rcases le_total x m' with hle | hle
        · rw [min_eq_left hle]; exact List.mem_cons_self
        · rw [min_eq_right hle]; exact List.mem_cons_of_mem x hm'_mem
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hm'_le q hq)

private def pickRat {α : Type*} (leX : α → α → Bool) (t : List (α × ℚ)) (x : α) : ℚ :=
  match t.find? (fun p => leX p.1 x && leX x p.1) with
  | some p => p.2
  | none =>
    let lows := (t.filter (fun p => leX p.1 x && !leX x p.1)).map Prod.snd
    let highs := (t.filter (fun p => leX x p.1 && !leX p.1 x)).map Prod.snd
    match listMax? lows, listMin? highs with
    | none, none => 0 | some lo, none => lo + 1
    | none, some hi => hi - 1 | some lo, some hi => (lo + hi) / 2

private def realizerTable {α : Type*} (enum : ℕ → α) (leX : α → α → Bool)
    (init : List (α × ℚ)) : ℕ → List (α × ℚ)
  | 0 => init
  | n + 1 => let t := realizerTable enum leX init n; (enum n, pickRat leX t (enum n)) :: t

private def realizerFun {α : Type*} (enc : α → ℕ) (enum : ℕ → α) (leX : α → α → Bool)
    (init : List (α × ℚ)) (x : α) : ℚ :=
  pickRat leX (realizerTable enum leX init (enc x)) x

private def TableInv {α : Type*} (leX : α → α → Bool) (t : List (α × ℚ)) : Prop :=
  ∀ p ∈ t, ∀ q ∈ t, p.2 ≤ q.2 ↔ leX p.1 q.1 = true

private theorem pickRat_preserves_inv {α : Type*} (leX : α → α → Bool)
    (hrefl : ∀ x, leX x x = true)
    (htrans : ∀ {x y z}, leX x y = true → leX y z = true → leX x z = true)
    (htotal : ∀ x y, leX x y = true ∨ leX y x = true)
    {t : List (α × ℚ)} (ht : TableInv leX t) (x : α) :
    TableInv leX ((x, pickRat leX t x) :: t) := by
  have hmain : ∀ q ∈ t, (pickRat leX t x ≤ q.2 ↔ leX x q.1 = true) ∧
      (q.2 ≤ pickRat leX t x ↔ leX q.1 x = true) := by
    unfold pickRat
    cases hfind : t.find? (fun p => leX p.1 x && leX x p.1) with
    | some p =>
      have hp_mem : p ∈ t := List.mem_of_find?_eq_some hfind
      have hp_and : (leX p.1 x && leX x p.1) = true :=
        List.find?_some (p := fun q : α × ℚ => leX q.1 x && leX x q.1) hfind
      have hp_eq : leX p.1 x = true ∧ leX x p.1 = true := Bool.and_eq_true_iff.mp hp_and
      intro q hq
      exact ⟨by rw [ht p hp_mem q hq]; exact ⟨htrans hp_eq.2, htrans hp_eq.1⟩,
        by rw [ht q hq p hp_mem]; exact ⟨fun h => htrans h hp_eq.1, fun h => htrans h hp_eq.2⟩⟩
    | none =>
      have hno : ∀ p ∈ t, ¬(leX p.1 x = true ∧ leX x p.1 = true) := fun p hp ⟨h1, h2⟩ => by
        have hf := List.find?_eq_none.mp hfind p hp; simp [h1, h2] at hf
      let lows := (t.filter (fun p => leX p.1 x && !leX x p.1)).map Prod.snd
      let highs := (t.filter (fun p => leX x p.1 && !leX p.1 x)).map Prod.snd
      have hpart : ∀ q ∈ t,
          (q.2 ∈ lows ∧ leX q.1 x = true ∧ leX x q.1 = false) ∨
          (q.2 ∈ highs ∧ leX x q.1 = true ∧ leX q.1 x = false) := fun q hq => by
        rcases htotal q.1 x with hqx | hxq
        · have hnxq : leX x q.1 = false := by
            cases h : leX x q.1 with | false => rfl | true => exact False.elim (hno q hq ⟨hqx, h⟩)
          exact Or.inl ⟨List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hqx, hnxq]⟩, rfl⟩,
            hqx, hnxq⟩
        · have hnqx : leX q.1 x = false := by
            cases h : leX q.1 x with | false => rfl | true => exact False.elim (hno q hq ⟨h, hxq⟩)
          exact Or.inr ⟨List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hxq, hnqx]⟩, rfl⟩,
            hxq, hnqx⟩
      have hlow_lt_high : ∀ l ∈ lows, ∀ h ∈ highs, l < h := fun l hl h hh => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hh
        obtain ⟨hp_t, hp_f⟩ := List.mem_filter.mp hp; obtain ⟨hq_t, hq_f⟩ := List.mem_filter.mp hq
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp_f hq_f
        have hqp : leX q.1 p.1 = false := by
          cases hc : leX q.1 p.1 with
          | false => rfl
          | true => have := htrans hq_f.1 hc; rw [this] at hp_f; cases hp_f.2
        exact lt_of_le_not_ge ((ht p hp_t q hq_t).mpr (htrans hp_f.1 hq_f.1)) fun hge => by
          have := (ht q hq_t p hp_t).mp hge; rw [this] at hqp; cases hqp
      change ∀ q ∈ t,
        ((match listMax? lows, listMin? highs with
          | none, none => (0 : ℚ) | some lo, none => lo + 1
          | none, some hi => hi - 1 | some lo, some hi => (lo + hi) / 2) ≤ q.2 ↔
          leX x q.1 = true) ∧
        (q.2 ≤ (match listMax? lows, listMin? highs with
          | none, none => (0 : ℚ) | some lo, none => lo + 1
          | none, some hi => hi - 1 | some lo, some hi => (lo + hi) / 2) ↔
          leX q.1 x = true)
      cases hlo : listMax? lows with
      | none =>
        have hln : lows = [] := listMax?_eq_none_iff.mp hlo
        cases hhi : listMin? highs with
        | none =>
          have hhn : highs = [] := listMin?_eq_none_iff.mp hhi
          intro q hq; rcases hpart q hq with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp_all
        | some hi =>
          obtain ⟨_, hhi_le⟩ := listMin?_spec hhi; intro q hq
          rcases hpart q hq with ⟨hm, _⟩ | ⟨hm, hxq, hnqx⟩
          · simp [hln] at hm
          · have := hhi_le q.2 hm
            simp only [hxq, hnqx, Bool.false_eq_true, iff_true, iff_false]
            exact ⟨by linarith, by linarith⟩
      | some lo =>
        obtain ⟨hlo_mem, hlo_ge⟩ := listMax?_spec hlo
        cases hhi : listMin? highs with
        | none =>
          have hhn : highs = [] := listMin?_eq_none_iff.mp hhi; intro q hq
          rcases hpart q hq with ⟨hm, hqx, hnxq⟩ | ⟨hm, _⟩
          · have := hlo_ge q.2 hm
            simp only [hqx, hnxq, Bool.false_eq_true, iff_true, iff_false]
            exact ⟨by linarith, by linarith⟩
          · simp [hhn] at hm
        | some hi =>
          obtain ⟨hhi_mem, hhi_le⟩ := listMin?_spec hhi
          have hlt := hlow_lt_high lo hlo_mem hi hhi_mem; intro q hq
          rcases hpart q hq with ⟨hm, hqx, hnxq⟩ | ⟨hm, hxq, hnqx⟩
          · have := hlo_ge q.2 hm
            simp only [hqx, hnxq, Bool.false_eq_true, iff_true, iff_false]
            exact ⟨by linarith, by linarith⟩
          · have := hhi_le q.2 hm
            simp only [hxq, hnqx, Bool.false_eq_true, iff_true, iff_false]
            exact ⟨by linarith, by linarith⟩
  intro p hp q hq
  rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
  · simp [hrefl]
  · exact (hmain q hq).1
  · exact (hmain p hp).2
  · exact ht p hp q hq

private theorem realizerTable_inv {α : Type*} (enum : ℕ → α) (leX : α → α → Bool)
    (hrefl : ∀ x, leX x x = true)
    (htrans : ∀ {x y z}, leX x y = true → leX y z = true → leX x z = true)
    (htotal : ∀ x y, leX x y = true ∨ leX y x = true)
    {init : List (α × ℚ)} (hinit : TableInv leX init) (n : ℕ) :
    TableInv leX (realizerTable enum leX init n) := by
  induction n with
  | zero => exact hinit
  | succ n ih => exact pickRat_preserves_inv leX hrefl htrans htotal ih (enum n)

private theorem realizerTable_subset {α : Type*} (enum : ℕ → α) (leX : α → α → Bool)
    (init : List (α × ℚ)) {m n : ℕ} (hmn : m ≤ n) :
    ∀ p ∈ realizerTable enum leX init m, p ∈ realizerTable enum leX init n := by
  induction hmn with
  | refl => exact fun _ hp => hp
  | step _ ih => exact fun p hp => List.mem_cons_of_mem _ (ih p hp)

private theorem realizerFun_mem_table {α : Type*} (enc : α → ℕ) (enum : ℕ → α)
    (hinv : ∀ x, enum (enc x) = x) (leX : α → α → Bool) (init : List (α × ℚ)) (a : α) :
    (a, realizerFun enc enum leX init a) ∈ realizerTable enum leX init (enc a + 1) := by
  change (a, pickRat leX (realizerTable enum leX init (enc a)) a) ∈
    (enum (enc a), pickRat leX (realizerTable enum leX init (enc a)) (enum (enc a))) ::
      realizerTable enum leX init (enc a)
  rw [hinv a]; exact List.mem_cons_self

private theorem realizerFun_le_iff {α : Type*} (enc : α → ℕ) (enum : ℕ → α)
    (hinv : ∀ x, enum (enc x) = x) (leX : α → α → Bool)
    (hrefl : ∀ x, leX x x = true)
    (htrans : ∀ {x y z}, leX x y = true → leX y z = true → leX x z = true)
    (htotal : ∀ x y, leX x y = true ∨ leX y x = true)
    {init : List (α × ℚ)} (hinit : TableInv leX init) (a b : α) :
    realizerFun enc enum leX init a ≤ realizerFun enc enum leX init b ↔ leX a b = true :=
  realizerTable_inv enum leX hrefl htrans htotal hinit (max (enc a) (enc b) + 1)
    _ (realizerTable_subset enum leX init (Nat.succ_le_succ (le_max_left _ _)) _
      (realizerFun_mem_table enc enum hinv leX init a))
    _ (realizerTable_subset enum leX init (Nat.succ_le_succ (le_max_right _ _)) _
      (realizerFun_mem_table enc enum hinv leX init b))

private theorem realizerFun_eq_of_mem_init {α : Type*} (enc : α → ℕ) (enum : ℕ → α)
    (hinv : ∀ x, enum (enc x) = x) (leX : α → α → Bool)
    (hrefl : ∀ x, leX x x = true)
    (htrans : ∀ {x y z}, leX x y = true → leX y z = true → leX x z = true)
    (htotal : ∀ x y, leX x y = true ∨ leX y x = true)
    {init : List (α × ℚ)} (hinit : TableInv leX init) {p : α} {v : ℚ} (hpv : (p, v) ∈ init) :
    realizerFun enc enum leX init p = v := by
  have h1 := realizerFun_mem_table enc enum hinv leX init p
  have h2 := realizerTable_subset enum leX init (Nat.zero_le (enc p + 1)) _ hpv
  have hT := realizerTable_inv enum leX hrefl htrans htotal hinit (enc p + 1)
  exact le_antisymm ((hT _ h1 _ h2).mpr (hrefl p)) ((hT _ h2 _ h1).mpr (hrefl p))

/-- **Countable Weak-Linear-Order Realization Theorem.** Let `leX` be a total preorder on a
countable type `X`, and let `pts : Fin r → X` and `vals : Fin r → ℚ` satisfy
`∀ i j, i < j → leX (pts i) (pts j) ∧ ¬leX (pts j) (pts i)` and `StrictMono vals`. Then there
exists `f : X → ℚ` such that `∀ x y, f x ≤ f y ↔ leX x y` and `∀ i, f (pts i) = vals i`. -/
theorem exists_rat_realizer {X : Type*} [Countable X] (leX : X → X → Prop)
    (hrefl : ∀ x, leX x x) (htrans : ∀ {x y z}, leX x y → leX y z → leX x z)
    (htotal : ∀ x y, leX x y ∨ leX y x) {r : ℕ} (pts : Fin r → X) (vals : Fin r → ℚ)
    (hpts : ∀ {i j : Fin r}, i < j → leX (pts i) (pts j) ∧ ¬leX (pts j) (pts i))
    (hvals : StrictMono vals) :
    ∃ f : X → ℚ, (∀ x y, f x ≤ f y ↔ leX x y) ∧ ∀ i, f (pts i) = vals i := by
  classical
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨isEmptyElim, fun x => isEmptyElim x, fun i => isEmptyElim (pts i)⟩
  · obtain ⟨x₀⟩ := hNE
    let _ : Encodable X := Encodable.ofCountable X
    let leB : X → X → Bool := fun a b => decide (leX a b)
    let init : List (X × ℚ) := List.ofFn fun i => (pts i, vals i)
    have hinit : TableInv leB init := by
      intro p hp q hq
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      simp only [leB, decide_eq_true_eq]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact iff_of_true (hvals hij).le (hpts hij).1
      · exact iff_of_true le_rfl (hrefl _)
      · exact iff_of_false (not_le_of_gt (hvals hji)) (hpts hji).2
    refine ⟨realizerFun Encodable.encode (fun n => (Encodable.decode n).getD x₀) leB init,
      fun a b => ?_, fun i => ?_⟩
    · simpa [leB] using realizerFun_le_iff Encodable.encode
        (fun n => (Encodable.decode n).getD x₀) (fun x => by simp) leB
        (fun x => by simp [leB, hrefl])
        (fun h1 h2 => by simp only [leB, decide_eq_true_eq] at h1 h2 ⊢; exact htrans h1 h2)
        (fun x y => by simp only [leB, decide_eq_true_eq]; exact htotal x y) hinit a b
    · exact realizerFun_eq_of_mem_init Encodable.encode
        (fun n => (Encodable.decode n).getD x₀) (fun x => by simp) leB
        (fun x => by simp [leB, hrefl])
        (fun h1 h2 => by simp only [leB, decide_eq_true_eq] at h1 h2 ⊢; exact htrans h1 h2)
        (fun x y => by simp only [leB, decide_eq_true_eq]; exact htotal x y) hinit
        (List.mem_ofFn.mpr ⟨i, rfl⟩)

end ConstructiveRealizer

section CanonicalOperations

/-- Binary minimum operation $(x, y) \mapsto \min(x, y)$ on `ℚ`. -/
@[expose] def opMin (a : Fin 2 → ℚ) : ℚ := min (a 0) (a 1)

theorem opMin_eq (a : Fin 2 → ℚ) : opMin a = min (a 0) (a 1) := rfl

theorem isPolymorphism_opMin_relLt : IsPolymorphism opMin relLt := by
  intro rows hrows
  change min (rows 0 0) (rows 1 0) < min (rows 0 1) (rows 1 1)
  have h0 : rows 0 0 < rows 0 1 := hrows 0
  have h1 : rows 1 0 < rows 1 1 := hrows 1
  exact lt_min (lt_of_le_of_lt (min_le_left _ _) h0) (lt_of_le_of_lt (min_le_right _ _) h1)

/-- Tie-breaking rank for `mi`: `0` when `x = y`, `1` when `y < x`, and `2` when `x < y`. -/
@[expose] def miRank (a : Fin 2 → ℚ) : ℕ :=
  if a 0 = a 1 then 0 else if a 1 < a 0 then 1 else 2

theorem miRank_eq (a : Fin 2 → ℚ) :
    miRank a = if a 0 = a 1 then 0 else if a 1 < a 0 then 1 else 2 := rfl

/-- Weak linear order characterizing `opMi`: compares `min (a 0) (a 1)` first, then `miRank a`. -/
@[expose] def miPreorder (a b : Fin 2 → ℚ) : Prop :=
  min (a 0) (a 1) < min (b 0) (b 1) ∨
    (min (a 0) (a 1) = min (b 0) (b 1) ∧ miRank a ≤ miRank b)

theorem miPreorder_iff (a b : Fin 2 → ℚ) :
    miPreorder a b ↔ min (a 0) (a 1) < min (b 0) (b 1) ∨
      (min (a 0) (a 1) = min (b 0) (b 1) ∧ miRank a ≤ miRank b) := Iff.rfl

private def minRankLeB (rank : (Fin 2 → ℚ) → ℕ) (a b : Fin 2 → ℚ) : Bool :=
  decide (min (a 0) (a 1) < min (b 0) (b 1) ∨
    (min (a 0) (a 1) = min (b 0) (b 1) ∧ rank a ≤ rank b))

private theorem minRankLeB_refl (rank : (Fin 2 → ℚ) → ℕ) (a : Fin 2 → ℚ) :
    minRankLeB rank a a = true := by
  simp [minRankLeB]

private theorem minRankLeB_trans (rank : (Fin 2 → ℚ) → ℕ) {a b c : Fin 2 → ℚ}
    (hab : minRankLeB rank a b = true) (hbc : minRankLeB rank b c = true) :
    minRankLeB rank a c = true := by
  simp only [minRankLeB, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨he1, hr1⟩ <;> rcases hbc with h2 | ⟨he2, hr2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h1.trans_eq he2)
  · exact Or.inl (he1.trans_lt h2)
  · exact Or.inr ⟨he1.trans he2, hr1.trans hr2⟩

private theorem minRankLeB_total (rank : (Fin 2 → ℚ) → ℕ) (a b : Fin 2 → ℚ) :
    minRankLeB rank a b = true ∨ minRankLeB rank b a = true := by
  simp only [minRankLeB, decide_eq_true_eq]
  rcases lt_trichotomy (min (a 0) (a 1)) (min (b 0) (b 1)) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total (rank a) (rank b) with hr | hr
    · exact Or.inl (Or.inr ⟨heq, hr⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hr⟩)
  · exact Or.inr (Or.inl hgt)

private def miInit : List ((Fin 2 → ℚ) × ℚ) :=
  [(![0, 0], 0), (![1, 0], 1), (![0, 1], 2), (![1, 1], 3)]

private theorem miInit_inv : TableInv (minRankLeB miRank) miInit := by
  intro p hp q hq
  simp only [miInit, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    simp [minRankLeB, miRank] <;> norm_num

/-- Canonical binary operation $\mathrm{mi} : \mathbb{Q}^2 \to \mathbb{Q}$ satisfying both its
exact weak linear order and the normalization $\mathrm{mi}(0,0)=0$, $\mathrm{mi}(1,0)=1$,
$\mathrm{mi}(0,1)=2$, $\mathrm{mi}(1,1)=3$. -/
def opMi : (Fin 2 → ℚ) → ℚ :=
  realizerFun pairRatToNat natToPairRat (minRankLeB miRank) miInit

theorem opMi_le_iff (a b : Fin 2 → ℚ) : opMi a ≤ opMi b ↔ miPreorder a b := by
  rw [opMi, realizerFun_le_iff pairRatToNat natToPairRat natToPairRat_pairRatToNat _
    (minRankLeB_refl miRank) (minRankLeB_trans miRank) (minRankLeB_total miRank) miInit_inv]
  simp only [minRankLeB, decide_eq_true_eq, miPreorder]

theorem opMi_lt_iff (a b : Fin 2 → ℚ) :
    opMi a < opMi b ↔ miPreorder a b ∧ ¬miPreorder b a := by
  rw [lt_iff_le_not_ge, opMi_le_iff, opMi_le_iff]

@[simp] theorem opMi_zero_zero : opMi ![0, 0] = 0 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat _
    (minRankLeB_refl miRank) (minRankLeB_trans miRank) (minRankLeB_total miRank) miInit_inv
    (by simp [miInit])

@[simp] theorem opMi_one_zero : opMi ![1, 0] = 1 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat _
    (minRankLeB_refl miRank) (minRankLeB_trans miRank) (minRankLeB_total miRank) miInit_inv
    (by simp [miInit])

@[simp] theorem opMi_zero_one : opMi ![0, 1] = 2 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat _
    (minRankLeB_refl miRank) (minRankLeB_trans miRank) (minRankLeB_total miRank) miInit_inv
    (by simp [miInit])

@[simp] theorem opMi_one_one : opMi ![1, 1] = 3 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat _
    (minRankLeB_refl miRank) (minRankLeB_trans miRank) (minRankLeB_total miRank) miInit_inv
    (by simp [miInit])

theorem isPolymorphism_opMi_relLt : IsPolymorphism opMi relLt := by
  intro rows hrows
  change opMi (fun j => rows j 0) < opMi (fun j => rows j 1)
  rw [opMi_lt_iff]
  have h0 : rows 0 0 < rows 0 1 := hrows 0
  have h1 : rows 1 0 < rows 1 1 := hrows 1
  have hmin : min (rows 0 0) (rows 1 0) < min (rows 0 1) (rows 1 1) :=
    lt_min (lt_of_le_of_lt (min_le_left _ _) h0) (lt_of_le_of_lt (min_le_right _ _) h1)
  exact ⟨Or.inl hmin, fun h => by
    rcases h with hgt | ⟨heq, _⟩ <;> linarith⟩

/-- Tie-breaking rank for `mx`: `0` when `x ≠ y`, and `1` when `x = y`. -/
@[expose] def mxRank (a : Fin 2 → ℚ) : ℕ :=
  if a 0 = a 1 then 1 else 0

theorem mxRank_eq (a : Fin 2 → ℚ) : mxRank a = if a 0 = a 1 then 1 else 0 := rfl

/-- Weak linear order characterizing `opMx`: compares `min (a 0) (a 1)` first, then `mxRank a`. -/
@[expose] def mxPreorder (a b : Fin 2 → ℚ) : Prop :=
  min (a 0) (a 1) < min (b 0) (b 1) ∨
    (min (a 0) (a 1) = min (b 0) (b 1) ∧ mxRank a ≤ mxRank b)

theorem mxPreorder_iff (a b : Fin 2 → ℚ) :
    mxPreorder a b ↔ min (a 0) (a 1) < min (b 0) (b 1) ∨
      (min (a 0) (a 1) = min (b 0) (b 1) ∧ mxRank a ≤ mxRank b) := Iff.rfl

private def mxInit : List ((Fin 2 → ℚ) × ℚ) :=
  [(![1, 0], 0), (![0, 0], 1)]

private theorem mxInit_inv : TableInv (minRankLeB mxRank) mxInit := by
  intro p hp q hq
  simp only [mxInit, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [minRankLeB, mxRank]

/-- Canonical binary operation $\mathrm{mx} : \mathbb{Q}^2 \to \mathbb{Q}$ satisfying both its
exact weak linear order and the normalization $\mathrm{mx}(1,0)=0$, $\mathrm{mx}(0,0)=1$. -/
def opMx : (Fin 2 → ℚ) → ℚ :=
  realizerFun pairRatToNat natToPairRat (minRankLeB mxRank) mxInit

theorem opMx_le_iff (a b : Fin 2 → ℚ) : opMx a ≤ opMx b ↔ mxPreorder a b := by
  rw [opMx, realizerFun_le_iff pairRatToNat natToPairRat natToPairRat_pairRatToNat _
    (minRankLeB_refl mxRank) (minRankLeB_trans mxRank) (minRankLeB_total mxRank) mxInit_inv]
  simp only [minRankLeB, decide_eq_true_eq, mxPreorder]

theorem opMx_lt_iff (a b : Fin 2 → ℚ) :
    opMx a < opMx b ↔ mxPreorder a b ∧ ¬mxPreorder b a := by
  rw [lt_iff_le_not_ge, opMx_le_iff, opMx_le_iff]

@[simp] theorem opMx_one_zero : opMx ![1, 0] = 0 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat _
    (minRankLeB_refl mxRank) (minRankLeB_trans mxRank) (minRankLeB_total mxRank) mxInit_inv
    (by simp [mxInit])

@[simp] theorem opMx_zero_zero : opMx ![0, 0] = 1 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat _
    (minRankLeB_refl mxRank) (minRankLeB_trans mxRank) (minRankLeB_total mxRank) mxInit_inv
    (by simp [mxInit])

theorem isPolymorphism_opMx_relLt : IsPolymorphism opMx relLt := by
  intro rows hrows
  change opMx (fun j => rows j 0) < opMx (fun j => rows j 1)
  rw [opMx_lt_iff]
  have h0 : rows 0 0 < rows 0 1 := hrows 0
  have h1 : rows 1 0 < rows 1 1 := hrows 1
  have hmin : min (rows 0 0) (rows 1 0) < min (rows 0 1) (rows 1 1) :=
    lt_min (lt_of_le_of_lt (min_le_left _ _) h0) (lt_of_le_of_lt (min_le_right _ _) h1)
  exact ⟨Or.inl hmin, fun h => by
    rcases h with hgt | ⟨heq, _⟩ <;> linarith⟩

/-- Strict linear order characterizing `opLl` on `Fin 2 → ℚ`. -/
@[expose] def llStrictOrder (a b : Fin 2 → ℚ) : Prop :=
  (a 0 ≤ 0 ∧ a 0 < b 0) ∨
  (a 0 ≤ 0 ∧ a 0 = b 0 ∧ a 1 < b 1) ∨
  (0 < a 0 ∧ 0 < b 0 ∧ a 1 < b 1) ∨
  (0 < a 0 ∧ a 1 = b 1 ∧ a 0 < b 0)

theorem llStrictOrder_iff (a b : Fin 2 → ℚ) :
    llStrictOrder a b ↔ (a 0 ≤ 0 ∧ a 0 < b 0) ∨ (a 0 ≤ 0 ∧ a 0 = b 0 ∧ a 1 < b 1) ∨
      (0 < a 0 ∧ 0 < b 0 ∧ a 1 < b 1) ∨ (0 < a 0 ∧ a 1 = b 1 ∧ a 0 < b 0) := Iff.rfl

/-- Reflexive closure of `llStrictOrder`. -/
@[expose] def llPreorder (a b : Fin 2 → ℚ) : Prop :=
  a = b ∨ llStrictOrder a b

theorem llPreorder_iff (a b : Fin 2 → ℚ) : llPreorder a b ↔ a = b ∨ llStrictOrder a b := Iff.rfl

private theorem llStrictOrder_irrefl (a : Fin 2 → ℚ) : ¬llStrictOrder a a := by
  unfold llStrictOrder
  rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact lt_irrefl _ h

private theorem llStrictOrder_trans {a b c : Fin 2 → ℚ}
    (hab : llStrictOrder a b) (hbc : llStrictOrder b c) : llStrictOrder a c := by
  unfold llStrictOrder at hab hbc ⊢
  rcases hab with ⟨ha0, hab0⟩ | ⟨ha0, hab0, hab1⟩ | ⟨ha0, hb0, hab1⟩ | ⟨ha0, hab1, hab0⟩ <;>
    rcases hbc with ⟨hb0', hbc0⟩ | ⟨hb0', hbc0, hbc1⟩ | ⟨hb0', hc0, hbc1⟩ | ⟨hb0', hbc1, hbc0⟩
  · exact Or.inl ⟨ha0, hab0.trans hbc0⟩
  · exact Or.inl ⟨ha0, hab0.trans_eq hbc0⟩
  · exact Or.inl ⟨ha0, lt_of_le_of_lt ha0 hc0⟩
  · exact Or.inl ⟨ha0, hab0.trans hbc0⟩
  · exact Or.inl ⟨ha0, hab0.trans_lt hbc0⟩
  · exact Or.inr (Or.inl ⟨ha0, hab0.trans hbc0, hab1.trans hbc1⟩)
  · linarith
  · linarith
  · linarith
  · linarith
  · exact Or.inr (Or.inr (Or.inl ⟨ha0, hc0, hab1.trans hbc1⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨ha0, hb0.trans hbc0, hab1.trans_eq hbc1⟩))
  · have : 0 < b 0 := ha0.trans hab0; linarith
  · have : 0 < b 0 := ha0.trans hab0; linarith
  · exact Or.inr (Or.inr (Or.inl ⟨ha0, hc0, hab1.trans_lt hbc1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha0, hab1.trans hbc1, hab0.trans hbc0⟩))

private theorem llStrictOrder_trichotomy (a b : Fin 2 → ℚ) :
    a = b ∨ llStrictOrder a b ∨ llStrictOrder b a := by
  by_cases ha0 : a 0 ≤ 0 <;> by_cases hb0 : b 0 ≤ 0
  · rcases lt_trichotomy (a 0) (b 0) with h0 | h0 | h0
    · exact Or.inr (Or.inl (Or.inl ⟨ha0, h0⟩))
    · rcases lt_trichotomy (a 1) (b 1) with h1 | h1 | h1
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨ha0, h0, h1⟩)))
      · left; ext i; fin_cases i <;> assumption
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb0, h0.symm, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨hb0, h0⟩))
  · rw [not_le] at hb0
    exact Or.inr (Or.inl (Or.inl ⟨ha0, lt_of_le_of_lt ha0 hb0⟩))
  · rw [not_le] at ha0
    exact Or.inr (Or.inr (Or.inl ⟨hb0, lt_of_le_of_lt hb0 ha0⟩))
  · rw [not_le] at ha0 hb0
    rcases lt_trichotomy (a 1) (b 1) with h1 | h1 | h1
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨ha0, hb0, h1⟩))))
    · rcases lt_trichotomy (a 0) (b 0) with h0 | h0 | h0
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨ha0, h1, h0⟩))))
      · left; ext i; fin_cases i <;> assumption
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb0, h1.symm, h0⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb0, ha0, h1⟩))))

private def llLeB (a b : Fin 2 → ℚ) : Bool :=
  decide ((a 0 = b 0 ∧ a 1 = b 1) ∨
    (a 0 ≤ 0 ∧ a 0 < b 0) ∨ (a 0 ≤ 0 ∧ a 0 = b 0 ∧ a 1 < b 1) ∨
    (0 < a 0 ∧ 0 < b 0 ∧ a 1 < b 1) ∨ (0 < a 0 ∧ a 1 = b 1 ∧ a 0 < b 0))

private theorem llLeB_iff (a b : Fin 2 → ℚ) : llLeB a b = true ↔ llPreorder a b := by
  simp only [llLeB, decide_eq_true_eq, llPreorder, llStrictOrder, funext_iff, Fin.forall_fin_two]

private theorem llLeB_refl (a : Fin 2 → ℚ) : llLeB a a = true :=
  (llLeB_iff a a).mpr (Or.inl rfl)

private theorem llLeB_trans {a b c : Fin 2 → ℚ} (hab : llLeB a b = true)
    (hbc : llLeB b c = true) : llLeB a c = true := by
  rw [llLeB_iff] at hab hbc ⊢
  rcases hab with rfl | hab <;> rcases hbc with rfl | hbc
  · exact Or.inl rfl
  · exact Or.inr hbc
  · exact Or.inr hab
  · exact Or.inr (llStrictOrder_trans hab hbc)

private theorem llLeB_total (a b : Fin 2 → ℚ) : llLeB a b = true ∨ llLeB b a = true := by
  rw [llLeB_iff, llLeB_iff]
  rcases llStrictOrder_trichotomy a b with rfl | h | h
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

private def llInit : List ((Fin 2 → ℚ) × ℚ) :=
  [(![0, 0], 0), (![1, 0], 1), (![2, 0], 2), (![3, 0], 3), (![1, 1], 4)]

private theorem llInit_inv : TableInv llLeB llInit := by
  intro p hp q hq
  simp only [llInit, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp [llLeB] <;> norm_num

/-- Canonical binary injective polymorphism $\mathrm{ll} : \mathbb{Q}^2 \to \mathbb{Q}$ satisfying
both its exact order characterization and $\mathrm{ll}(0,0)=0$, $\mathrm{ll}(1,0)=1$,
$\mathrm{ll}(2,0)=2$, $\mathrm{ll}(3,0)=3$, $\mathrm{ll}(1,1)=4$. -/
def opLl : (Fin 2 → ℚ) → ℚ :=
  realizerFun pairRatToNat natToPairRat llLeB llInit

theorem opLl_le_iff (a b : Fin 2 → ℚ) : opLl a ≤ opLl b ↔ llPreorder a b :=
  (realizerFun_le_iff pairRatToNat natToPairRat natToPairRat_pairRatToNat llLeB llLeB_refl
    llLeB_trans llLeB_total llInit_inv a b).trans (llLeB_iff a b)

theorem opLl_lt_iff (a b : Fin 2 → ℚ) : opLl a < opLl b ↔ llStrictOrder a b := by
  rw [lt_iff_le_not_ge, opLl_le_iff, opLl_le_iff]
  constructor
  · rintro ⟨rfl | hab, hnot⟩
    · exact False.elim (hnot (Or.inl rfl))
    · exact hab
  · intro hab
    refine ⟨Or.inr hab, ?_⟩
    rintro (rfl | hba)
    · exact llStrictOrder_irrefl _ hab
    · exact llStrictOrder_irrefl _ (llStrictOrder_trans hab hba)

theorem injective_opLl : Function.Injective opLl := by
  intro a b hab
  rcases llStrictOrder_trichotomy a b with rfl | hlt | hgt
  · rfl
  · exact False.elim (((opLl_lt_iff a b).mpr hlt).ne hab)
  · exact False.elim (((opLl_lt_iff b a).mpr hgt).ne hab.symm)

@[simp] theorem opLl_zero_zero : opLl ![0, 0] = 0 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat llLeB llLeB_refl
    llLeB_trans llLeB_total llInit_inv (by simp [llInit])

@[simp] theorem opLl_one_zero : opLl ![1, 0] = 1 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat llLeB llLeB_refl
    llLeB_trans llLeB_total llInit_inv (by simp [llInit])

@[simp] theorem opLl_two_zero : opLl ![2, 0] = 2 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat llLeB llLeB_refl
    llLeB_trans llLeB_total llInit_inv (by simp [llInit])

@[simp] theorem opLl_three_zero : opLl ![3, 0] = 3 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat llLeB llLeB_refl
    llLeB_trans llLeB_total llInit_inv (by simp [llInit])

@[simp] theorem opLl_one_one : opLl ![1, 1] = 4 :=
  realizerFun_eq_of_mem_init pairRatToNat natToPairRat natToPairRat_pairRatToNat llLeB llLeB_refl
    llLeB_trans llLeB_total llInit_inv (by simp [llInit])

theorem isPolymorphism_opLl_relLt : IsPolymorphism opLl relLt := by
  intro rows hrows
  change opLl (fun j => rows j 0) < opLl (fun j => rows j 1)
  rw [opLl_lt_iff]
  have h0 : rows 0 0 < rows 0 1 := hrows 0
  have h1 : rows 1 0 < rows 1 1 := hrows 1
  by_cases ha : rows 0 0 ≤ 0
  · exact Or.inl ⟨ha, h0⟩
  · rw [not_le] at ha
    exact Or.inr (Or.inr (Or.inl ⟨ha, ha.trans h0, h1⟩))

/-- Lexicographic strict order on `Fin 2 → ℚ`. -/
@[expose] def lexStrictOrder (a b : Fin 2 → ℚ) : Prop :=
  a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1)

theorem lexStrictOrder_iff (a b : Fin 2 → ℚ) :
    lexStrictOrder a b ↔ a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1) := Iff.rfl

private def lexLeB (a b : Fin 2 → ℚ) : Bool :=
  decide ((a 0 = b 0 ∧ a 1 = b 1) ∨ a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1))

private theorem lexLeB_iff (a b : Fin 2 → ℚ) :
    lexLeB a b = true ↔ (a = b ∨ lexStrictOrder a b) := by
  simp only [lexLeB, decide_eq_true_eq, lexStrictOrder, funext_iff, Fin.forall_fin_two]

private theorem lexLeB_refl (a : Fin 2 → ℚ) : lexLeB a a = true :=
  (lexLeB_iff a a).mpr (Or.inl rfl)

private theorem lexLeB_trans {a b c : Fin 2 → ℚ} (hab : lexLeB a b = true)
    (hbc : lexLeB b c = true) : lexLeB a c = true := by
  rw [lexLeB_iff] at hab hbc ⊢
  rcases hab with rfl | (h0 | ⟨he0, h1⟩) <;> rcases hbc with rfl | (g0 | ⟨ge0, g1⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl g0)
  · exact Or.inr (Or.inr ⟨ge0, g1⟩)
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inl (h0.trans g0))
  · exact Or.inr (Or.inl (h0.trans_eq ge0))
  · exact Or.inr (Or.inr ⟨he0, h1⟩)
  · exact Or.inr (Or.inl (he0.trans_lt g0))
  · exact Or.inr (Or.inr ⟨he0.trans ge0, h1.trans g1⟩)

private theorem lexLeB_total (a b : Fin 2 → ℚ) : lexLeB a b = true ∨ lexLeB b a = true := by
  rw [lexLeB_iff, lexLeB_iff]
  rcases lt_trichotomy (a 0) (b 0) with h0 | h0 | h0
  · exact Or.inl (Or.inr (Or.inl h0))
  · rcases lt_trichotomy (a 1) (b 1) with h1 | h1 | h1
    · exact Or.inl (Or.inr (Or.inr ⟨h0, h1⟩))
    · left; left; ext i; fin_cases i <;> assumption
    · exact Or.inr (Or.inr (Or.inr ⟨h0.symm, h1⟩))
  · exact Or.inr (Or.inr (Or.inl h0))

/-- Canonical binary lexicographic operation $\mathrm{lex} : \mathbb{Q}^2 \to \mathbb{Q}$. -/
def opLex : (Fin 2 → ℚ) → ℚ :=
  realizerFun pairRatToNat natToPairRat lexLeB []

theorem opLex_le_iff (a b : Fin 2 → ℚ) :
    opLex a ≤ opLex b ↔ a = b ∨ lexStrictOrder a b :=
  (realizerFun_le_iff pairRatToNat natToPairRat natToPairRat_pairRatToNat lexLeB lexLeB_refl
    lexLeB_trans lexLeB_total (fun _ hp => by cases hp) a b).trans (lexLeB_iff a b)

theorem opLex_lt_iff (a b : Fin 2 → ℚ) : opLex a < opLex b ↔ lexStrictOrder a b := by
  rw [lt_iff_le_not_ge, opLex_le_iff, opLex_le_iff]
  constructor
  · rintro ⟨rfl | h, hnot⟩
    · exact False.elim (hnot (Or.inl rfl))
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | hba)
    · rcases h with h0 | ⟨_, h1⟩ <;> exact lt_irrefl _ ‹_›
    · rcases h with h0 | ⟨he0, h1⟩ <;> rcases hba with g0 | ⟨ge0, g1⟩ <;> linarith

theorem injective_opLex : Function.Injective opLex := by
  intro a b hab
  rcases lt_trichotomy (a 0) (b 0) with h0 | h0 | h0
  · exact False.elim (((opLex_lt_iff a b).mpr (Or.inl h0)).ne hab)
  · rcases lt_trichotomy (a 1) (b 1) with h1 | h1 | h1
    · exact False.elim (((opLex_lt_iff a b).mpr (Or.inr ⟨h0, h1⟩)).ne hab)
    · ext i; fin_cases i <;> assumption
    · exact False.elim (((opLex_lt_iff b a).mpr (Or.inr ⟨h0.symm, h1⟩)).ne hab.symm)
  · exact False.elim (((opLex_lt_iff b a).mpr (Or.inl h0)).ne hab.symm)

theorem isPolymorphism_opLex_relLt : IsPolymorphism opLex relLt := by
  intro rows hrows
  change opLex (fun j => rows j 0) < opLex (fun j => rows j 1)
  rw [opLex_lt_iff]
  exact Or.inl (hrows 0)

/-- Weak linear order characterizing `opPp` on `Fin 2 → ℚ`. -/
@[expose] def ppPreorder (a b : Fin 2 → ℚ) : Prop :=
  (a 0 ≤ 0 ∧ a 0 ≤ b 0) ∨ (0 < a 0 ∧ 0 < b 0 ∧ a 1 ≤ b 1)

theorem ppPreorder_iff (a b : Fin 2 → ℚ) :
    ppPreorder a b ↔ (a 0 ≤ 0 ∧ a 0 ≤ b 0) ∨ (0 < a 0 ∧ 0 < b 0 ∧ a 1 ≤ b 1) := Iff.rfl

private theorem rat_squash_bounds (q : ℚ) : -1 < q / (1 + |q|) ∧ q / (1 + |q|) < 1 := by
  have hpos : (0 : ℚ) < 1 + |q| := by positivity
  rw [lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h]; constructor <;> linarith
  · rw [abs_of_nonpos h]; constructor <;> linarith

private theorem rat_squash_le_iff (x y : ℚ) : x / (1 + |x|) ≤ y / (1 + |y|) ↔ x ≤ y := by
  have hx : (0 : ℚ) < 1 + |x| := by positivity
  have hy : (0 : ℚ) < 1 + |y| := by positivity
  rw [div_le_div_iff₀ hx hy]
  rcases le_total 0 x with h1 | h1 <;> rcases le_total 0 y with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]; constructor <;> intro h <;> nlinarith
  · rw [abs_of_nonneg h1, abs_of_nonpos h2]; constructor <;> intro h <;> nlinarith
  · rw [abs_of_nonpos h1, abs_of_nonneg h2]; constructor <;> intro h <;> nlinarith
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]; constructor <;> intro h <;> nlinarith

/-- Canonical binary operation $\mathrm{pp} : \mathbb{Q}^2 \to \mathbb{Q}$. -/
def opPp (a : Fin 2 → ℚ) : ℚ :=
  if a 0 ≤ 0 then a 0 else 2 + a 1 / (1 + |a 1|)

theorem opPp_le_iff (a b : Fin 2 → ℚ) : opPp a ≤ opPp b ↔ ppPreorder a b := by
  unfold opPp ppPreorder
  have ha1 := rat_squash_bounds (a 1)
  have hb1 := rat_squash_bounds (b 1)
  by_cases ha : a 0 ≤ 0 <;> by_cases hb : b 0 ≤ 0
  · simp only [ha, hb, ↓reduceIte, true_and, not_lt_of_ge ha, false_and, or_false]
  · simp only [ha, hb, ↓reduceIte, not_le.mp hb, true_and, not_lt_of_ge ha, false_and, or_false]
    exact iff_of_true (by linarith) (by linarith [not_le.mp hb])
  · simp only [ha, hb, ↓reduceIte, false_and, false_or, not_lt_of_ge hb, and_false]
    exact iff_of_false (by linarith) id
  · simp only [ha, hb, ↓reduceIte, not_le.mp ha, not_le.mp hb, false_and, false_or, true_and,
      add_le_add_iff_left, rat_squash_le_iff]

theorem opPp_lt_iff (a b : Fin 2 → ℚ) :
    opPp a < opPp b ↔
      (a 0 ≤ 0 ∧ a 0 < b 0) ∨ (0 < a 0 ∧ 0 < b 0 ∧ a 1 < b 1) := by
  rw [lt_iff_le_not_ge, opPp_le_iff, opPp_le_iff]
  unfold ppPreorder
  constructor
  · rintro ⟨⟨ha0, hab0⟩ | ⟨ha0, hb0, hab1⟩, hnot⟩
    · left
      refine ⟨ha0, lt_of_le_of_ne hab0 fun heq => ?_⟩
      exact hnot (Or.inl ⟨heq ▸ ha0, heq.ge⟩)
    · right
      refine ⟨ha0, hb0, lt_of_le_of_ne hab1 fun heq => ?_⟩
      exact hnot (Or.inr ⟨hb0, ha0, heq.ge⟩)
  · rintro (⟨ha0, hab0⟩ | ⟨ha0, hb0, hab1⟩)
    · refine ⟨Or.inl ⟨ha0, hab0.le⟩, ?_⟩
      rintro (⟨_, hba0⟩ | ⟨hb0', _, _⟩) <;> linarith
    · refine ⟨Or.inr ⟨ha0, hb0, hab1.le⟩, ?_⟩
      rintro (⟨hb0', _⟩ | ⟨_, _, hba1⟩) <;> linarith

theorem isPolymorphism_opPp_relLt : IsPolymorphism opPp relLt := by
  intro rows hrows
  change opPp (fun j => rows j 0) < opPp (fun j => rows j 1)
  rw [opPp_lt_iff]
  have h0 : rows 0 0 < rows 0 1 := hrows 0
  have h1 : rows 1 0 < rows 1 1 := hrows 1
  by_cases ha : rows 0 0 ≤ 0
  · exact Or.inl ⟨ha, h0⟩
  · rw [not_le] at ha
    exact Or.inr ⟨ha, ha.trans h0, h1⟩

end CanonicalOperations

section LocalClosureInclusions

/-- The graded operation family generated by a single binary operation `m` together with all
strictly monotone bijections $\mathrm{Aut}(\mathbb{Q}; <)$. -/
@[expose] def opWithOrderAut (m : (Fin 2 → ℚ) → ℚ) : OpFamily ℚ
  | 1 => {u | ∃ α : ℚ ≃o ℚ, ∀ a : Fin 1 → ℚ, u a = α (a 0)}
  | 2 => {m}
  | _ => ∅

/-- If two operations `f` and `g` induce the same weak linear order on `S^2`, then some
`β : ℚ ≃o ℚ` satisfies `β (f a) = g a` for all `a ∈ S^2`. -/
private theorem exists_orderIso_matching_on_finset {S : Finset ℚ}
    (f g : (Fin 2 → ℚ) → ℚ)
    (hord : ∀ a b : Fin 2 → ℚ, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
      (f a ≤ f b ↔ g a ≤ g b)) :
    ∃ β : ℚ ≃o ℚ, ∀ a : Fin 2 → ℚ, (∀ i, a i ∈ S) → β (f a) = g a := by
  classical
  let dom2 : Finset (Fin 2 → ℚ) := Fintype.piFinset fun _ : Fin 2 => S
  let imgF : Finset ℚ := dom2.image f
  let imgG : Finset ℚ := dom2.image g
  -- Sort `imgF` and `imgG`, or map `imgF.sort` via `f a ↦ g a`!
  let listF : List ℚ := imgF.sort (· ≤ ·)
  let r : ℕ := listF.length
  let src : Fin r → ℚ := listF.get
  have hsrc_mono : StrictMono src := by
    intro i j hij
    have hle : src i ≤ src j := List.Pairwise.rel_get_of_lt (imgF.pairwise_sort (· ≤ ·)) hij
    have hne : src i ≠ src j :=
      (List.nodup_iff_injective_get.mp (imgF.sort_nodup (· ≤ ·))).ne hij.ne
    exact lt_of_le_of_ne hle hne
  have hex_pre : ∀ k : Fin r, ∃ a ∈ dom2, f a = src k := by
    intro k
    have hmem : src k ∈ imgF := (imgF.mem_sort (· ≤ ·)).mp (List.get_mem listF k)
    exact Finset.mem_image.mp hmem
  choose pre hpre_mem hpre_eq using hex_pre
  let dst : Fin r → ℚ := fun k => g (pre k)
  have hdst_mono : StrictMono dst := by
    intro i j hij
    have hflt : f (pre i) < f (pre j) := by
      rw [hpre_eq i, hpre_eq j]
      exact hsrc_mono hij
    have hpi : ∀ c, pre i c ∈ S := Fintype.mem_piFinset.mp (hpre_mem i)
    have hpj : ∀ c, pre j c ∈ S := Fintype.mem_piFinset.mp (hpre_mem j)
    exact lt_of_le_not_ge ((hord _ _ hpi hpj).mp hflt.le)
      (mt (hord _ _ hpj hpi).mpr hflt.not_ge)
  obtain ⟨β, hβ⟩ := exists_rat_orderIso_interpolating src dst hsrc_mono hdst_mono
  refine ⟨β, fun a ha => ?_⟩
  have ha_dom : a ∈ dom2 := Fintype.mem_piFinset.mpr ha
  have hfa_mem : f a ∈ listF := (imgF.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem f ha_dom)
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hfa_mem
  have hfa_eq : f a = f (pre k) := hk.symm.trans (hpre_eq k).symm
  have hpk : ∀ c, pre k c ∈ S := Fintype.mem_piFinset.mp (hpre_mem k)
  have hga_eq : g a = dst k := le_antisymm
    ((hord _ _ ha hpk).mp hfa_eq.le)
    ((hord _ _ hpk ha).mp hfa_eq.ge)
  have hsrc_k : src k = f a := hk
  rw [← hsrc_k, hβ k, hga_eq]

private theorem comp_aut_mem_cloneGenerated (m : (Fin 2 → ℚ) → ℚ)
    (α₀ α₁ β : ℚ ≃o ℚ) :
    (fun a : Fin 2 → ℚ => β (m ![α₀ (a 0), α₁ (a 1)])) ∈
      cloneGenerated (opWithOrderAut m) 2 := by
  let C := cloneGenerated (opWithOrderAut m)
  have hC := isOpClone_cloneGenerated (opWithOrderAut m)
  have hm : m ∈ C 2 := subset_cloneGenerated (opWithOrderAut m) 2 rfl
  have hα₀ : (fun u : Fin 1 → ℚ => α₀ (u 0)) ∈ C 1 :=
    subset_cloneGenerated (opWithOrderAut m) 1 ⟨α₀, fun _ => rfl⟩
  have hα₁ : (fun u : Fin 1 → ℚ => α₁ (u 0)) ∈ C 1 :=
    subset_cloneGenerated (opWithOrderAut m) 1 ⟨α₁, fun _ => rfl⟩
  have hβ : (fun u : Fin 1 → ℚ => β (u 0)) ∈ C 1 :=
    subset_cloneGenerated (opWithOrderAut m) 1 ⟨β, fun _ => rfl⟩
  have hg₀ : (fun a : Fin 2 → ℚ => α₀ (a 0)) ∈ C 2 :=
    hC.comp_mem hα₀ fun _ => hC.proj_mem 0
  have hg₁ : (fun a : Fin 2 → ℚ => α₁ (a 1)) ∈ C 2 :=
    hC.comp_mem hα₁ fun _ => hC.proj_mem 1
  have dinner : (fun a : Fin 2 → ℚ => m (fun i => if i = 0 then α₀ (a 0) else α₁ (a 1))) ∈ C 2 := by
    refine hC.comp_mem hm fun i => ?_
    fin_cases i
    · exact hg₀
    · exact hg₁
  have houter := hC.comp_mem hβ fun _ => dinner
  convert houter using 1
  ext a
  congr 2
  ext i
  fin_cases i <;> rfl

/-- Construct two order-automorphisms `α₀, α₁ : ℚ ≃o ℚ` separating `S ∩ (-∞, 0]` into `(-∞, -2)`
and `S ∩ (0, +∞)` into `(2, +∞)` while mapping `S` into `(0, 1)`. -/
private theorem exists_pp_separating_orderIsos (S : Finset ℚ) :
    ∃ α₀ α₁ : ℚ ≃o ℚ,
      (∀ x ∈ S, x ≤ 0 → α₀ x < -2) ∧
      (∀ x ∈ S, 0 < x → 2 < α₀ x) ∧
      (∀ y ∈ S, 0 < α₁ y ∧ α₁ y < 1) := by
  classical
  let listS : List ℚ := S.sort (· ≤ ·)
  let r : ℕ := listS.length
  let src : Fin r → ℚ := listS.get
  have hsrc : StrictMono src := fun i j hij =>
    lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (S.pairwise_sort (· ≤ ·)) hij)
      ((List.nodup_iff_injective_get.mp (S.sort_nodup (· ≤ ·))).ne hij.ne)
  let dst₀ : Fin r → ℚ := fun i =>
    if src i ≤ 0 then -((r : ℚ) + 3) + (i.val : ℚ) else 3 + (i.val : ℚ)
  have hdst₀ : StrictMono dst₀ := fun i j hij => by
    have hlt_src : src i < src j := hsrc hij
    have hij_q : (i.val : ℚ) < (j.val : ℚ) := Nat.cast_lt.mpr hij
    have hi_lt_r : (i.val : ℚ) < (r : ℚ) := Nat.cast_lt.mpr i.isLt
    dsimp [dst₀]; split_ifs <;> linarith
  let dst₁ : Fin r → ℚ := fun i => ((i.val : ℚ) + 1) / ((r : ℚ) + 2)
  have hdst₁ : StrictMono dst₁ := fun i j hij => by
    have hpos : (0 : ℚ) < (r : ℚ) + 2 := by positivity
    exact (div_lt_div_iff_of_pos_right hpos).mpr (by exact_mod_cast Nat.add_lt_add_right hij 1)
  obtain ⟨α₀, hα₀⟩ := exists_rat_orderIso_interpolating src dst₀ hsrc hdst₀
  obtain ⟨α₁, hα₁⟩ := exists_rat_orderIso_interpolating src dst₁ hsrc hdst₁
  refine ⟨α₀, α₁, ?_, ?_, ?_⟩
  · intro x hx hx0
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ((S.mem_sort (· ≤ ·)).mpr hx)
    have h1 : α₀ (src i) = dst₀ i := hα₀ i
    have hi_lt_r : (i.val : ℚ) < (r : ℚ) := Nat.cast_lt.mpr i.isLt
    rw [h1]; dsimp only [dst₀, src, listS]; split_ifs; linarith
  · intro x hx hx0
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ((S.mem_sort (· ≤ ·)).mpr hx)
    have h1 : α₀ (src i) = dst₀ i := hα₀ i
    have : (0 : ℚ) ≤ (i.val : ℚ) := Nat.cast_nonneg _
    rw [h1]; dsimp only [dst₀, src, listS]; split_ifs <;> linarith
  · intro y hy
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ((S.mem_sort (· ≤ ·)).mpr hy)
    have h1 : α₁ (src i) = dst₁ i := hα₁ i
    have hpos : (0 : ℚ) < (r : ℚ) + 2 := by positivity
    have hi_lt : (i.val : ℚ) + 1 < (r : ℚ) + 2 := by
      have : (i.val : ℚ) < (r : ℚ) := Nat.cast_lt.mpr i.isLt; linarith
    rw [h1]; exact ⟨div_pos (by positivity) hpos, (div_lt_one hpos).mpr hi_lt⟩

private theorem opPp_mem_localClosure_of_min_order (m : (Fin 2 → ℚ) → ℚ)
    (hsame : ∀ a b : Fin 2 → ℚ, a 0 ≠ a 1 → b 0 ≠ b 1 → (a 0 < a 1 ↔ b 0 < b 1) →
      (m a ≤ m b ↔ min (a 0) (a 1) ≤ min (b 0) (b 1)))
    (hlt : ∀ a b : Fin 2 → ℚ, min (a 0) (a 1) < min (b 0) (b 1) → m a < m b) :
    opPp ∈ localClosure (opWithOrderAut m) 2 := by
  intro S
  obtain ⟨α₀, α₁, hle₀, hgt₀, h₁⟩ := exists_pp_separating_orderIsos S
  let f : (Fin 2 → ℚ) → ℚ := fun a => m ![α₀ (a 0), α₁ (a 1)]
  have hord : ∀ a b : Fin 2 → ℚ, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
      (f a ≤ f b ↔ opPp a ≤ opPp b) := by
    intro a b ha hb
    rw [opPp_le_iff]
    unfold ppPreorder f
    have ha1 := h₁ (a 1) (ha 1)
    have hb1 := h₁ (b 1) (hb 1)
    by_cases ha0 : a 0 ≤ 0 <;> by_cases hb0 : b 0 ≤ 0
    · have ha_lt : α₀ (a 0) < α₁ (a 1) := by linarith [hle₀ (a 0) (ha 0) ha0]
      have hb_lt : α₀ (b 0) < α₁ (b 1) := by linarith [hle₀ (b 0) (hb 0) hb0]
      rw [hsame ![α₀ (a 0), α₁ (a 1)] ![α₀ (b 0), α₁ (b 1)]
        ha_lt.ne hb_lt.ne (iff_of_true ha_lt hb_lt)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        min_eq_left ha_lt.le, min_eq_left hb_lt.le, α₀.le_iff_le]
      exact ⟨fun h => Or.inl ⟨ha0, h⟩, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _, _⟩ <;> linarith⟩
    · rw [not_le] at hb0
      have ha_lt : α₀ (a 0) < α₁ (a 1) := by linarith [hle₀ (a 0) (ha 0) ha0]
      have hb_gt : α₁ (b 1) < α₀ (b 0) := by linarith [hgt₀ (b 0) (hb 0) hb0]
      have hm_lt : m ![α₀ (a 0), α₁ (a 1)] < m ![α₀ (b 0), α₁ (b 1)] := hlt _ _ (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          min_eq_left ha_lt.le, min_eq_right hb_gt.le]
        linarith [hle₀ (a 0) (ha 0) ha0])
      exact iff_of_true hm_lt.le (Or.inl ⟨ha0, le_of_lt (lt_of_le_of_lt ha0 hb0)⟩)
    · rw [not_le] at ha0
      have ha_gt : α₁ (a 1) < α₀ (a 0) := by linarith [hgt₀ (a 0) (ha 0) ha0]
      have hb_lt : α₀ (b 0) < α₁ (b 1) := by linarith [hle₀ (b 0) (hb 0) hb0]
      have hm_gt : m ![α₀ (b 0), α₁ (b 1)] < m ![α₀ (a 0), α₁ (a 1)] := hlt _ _ (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          min_eq_right ha_gt.le, min_eq_left hb_lt.le]
        linarith [hle₀ (b 0) (hb 0) hb0])
      exact iff_of_false (not_le_of_gt hm_gt) (by rintro (⟨h, _⟩ | ⟨_, h, _⟩) <;> linarith)
    · rw [not_le] at ha0 hb0
      have ha_gt : α₁ (a 1) < α₀ (a 0) := by linarith [hgt₀ (a 0) (ha 0) ha0]
      have hb_gt : α₁ (b 1) < α₀ (b 0) := by linarith [hgt₀ (b 0) (hb 0) hb0]
      rw [hsame ![α₀ (a 0), α₁ (a 1)] ![α₀ (b 0), α₁ (b 1)]
        ha_gt.ne' hb_gt.ne' (iff_of_false ha_gt.not_gt hb_gt.not_gt)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        min_eq_right ha_gt.le, min_eq_right hb_gt.le, α₁.le_iff_le]
      exact ⟨fun h => Or.inr ⟨ha0, hb0, h⟩,
        fun h => by rcases h with ⟨h, _⟩ | ⟨_, _, h⟩ <;> linarith⟩
  obtain ⟨β, hβ⟩ := exists_orderIso_matching_on_finset f opPp hord
  exact ⟨fun a => β (m ![α₀ (a 0), α₁ (a 1)]), comp_aut_mem_cloneGenerated m α₀ α₁ β, hβ⟩

/-- $\mathrm{pp} \in \overline{\langle \{\min\} \cup \mathrm{Aut}(\mathbb{Q}; <) \rangle}$. -/
theorem opPp_mem_localClosure_opMin :
    opPp ∈ localClosure (opWithOrderAut opMin) 2 :=
  opPp_mem_localClosure_of_min_order opMin (fun _ _ _ _ _ => Iff.rfl) (fun _ _ h => h)

/-- $\mathrm{pp} \in \overline{\langle \{\mathrm{mi}\} \cup
\mathrm{Aut}(\mathbb{Q}; <) \rangle}$. -/
theorem opPp_mem_localClosure_opMi :
    opPp ∈ localClosure (opWithOrderAut opMi) 2 :=
  opPp_mem_localClosure_of_min_order opMi
    (fun a b ha hb hiff => by
      rw [opMi_le_iff]; unfold miPreorder miRank
      have hrank : (if a 0 = a 1 then 0 else if a 1 < a 0 then 1 else 2) =
          (if b 0 = b 1 then 0 else if b 1 < b 0 then 1 else 2) := by
        simp only [ha, hb, ↓reduceIte]
        by_cases h1 : a 0 < a 1
        · have h2 := hiff.mp h1; simp [h1.not_gt, h2.not_gt]
        · have h2 : ¬b 0 < b 1 := mt hiff.mpr h1
          have h1' : a 1 < a 0 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm ha)
          have h2' : b 1 < b 0 := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hb)
          simp [h1', h2']
      rw [hrank]; simp [le_iff_lt_or_eq])
    (fun a b hlt => (opMi_lt_iff a b).mpr
      ⟨Or.inl hlt, fun h => by rcases h with hgt | ⟨heq, _⟩ <;> linarith⟩)

/-- $\mathrm{pp} \in \overline{\langle \{\mathrm{mx}\} \cup
\mathrm{Aut}(\mathbb{Q}; <) \rangle}$. -/
theorem opPp_mem_localClosure_opMx :
    opPp ∈ localClosure (opWithOrderAut opMx) 2 :=
  opPp_mem_localClosure_of_min_order opMx
    (fun a b ha hb _ => by
      rw [opMx_le_iff]; unfold mxPreorder mxRank
      simp [ha, hb, le_iff_lt_or_eq])
    (fun a b hlt => (opMx_lt_iff a b).mpr
      ⟨Or.inl hlt, fun h => by rcases h with hgt | ⟨heq, _⟩ <;> linarith⟩)

/-- $\mathrm{lex} \in \overline{\langle \{\mathrm{ll}\} \cup
\mathrm{Aut}(\mathbb{Q}; <) \rangle}$. -/
theorem opLex_mem_localClosure_opLl :
    opLex ∈ localClosure (opWithOrderAut opLl) 2 := by
  intro S
  let bound : ℚ := (insert (0 : ℚ) S).max' (Finset.insert_nonempty 0 S)
  let α₀ : ℚ ≃o ℚ := OrderIso.addRight (-bound)
  let α₁ : ℚ ≃o ℚ := OrderIso.refl ℚ
  have hle_zero : ∀ x ∈ S, α₀ x ≤ 0 := fun x hx => by
    have : x ≤ bound := Finset.le_max' _ x (Finset.mem_insert_of_mem hx)
    change x + (-bound) ≤ 0; linarith
  have hord : ∀ a b : Fin 2 → ℚ, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
      (opLl ![α₀ (a 0), α₁ (a 1)] ≤ opLl ![α₀ (b 0), α₁ (b 1)] ↔ opLex a ≤ opLex b) := by
    intro a b ha hb
    rw [opLl_le_iff, opLex_le_iff]
    unfold llPreorder llStrictOrder lexStrictOrder
    have ha0 := hle_zero (a 0) (ha 0); have hb0 := hle_zero (b 0) (hb 0)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp [α₁]
    constructor
    · rintro (heq | ⟨_, h0⟩ | ⟨_, h0, h1⟩ | ⟨hpos, _, _⟩ | ⟨hpos, _, _⟩)
      · exact Or.inl (funext fun i => by
          fin_cases i <;> [exact α₀.injective (congrFun heq 0); exact congrFun heq 1])
      · exact Or.inr (Or.inl (α₀.lt_iff_lt.mp h0))
      · exact Or.inr (Or.inr ⟨α₀.injective h0, h1⟩)
      · linarith
      · linarith
    · rintro (rfl | h0 | ⟨he0, h1⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨ha0, α₀.lt_iff_lt.mpr h0⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨ha0, congrArg α₀ he0, h1⟩))
  obtain ⟨β, hβ⟩ := exists_orderIso_matching_on_finset (fun a => opLl ![α₀ (a 0), α₁ (a 1)])
    opLex hord
  exact ⟨fun a => β (opLl ![α₀ (a 0), α₁ (a 1)]), comp_aut_mem_cloneGenerated opLl α₀ α₁ β, hβ⟩

theorem dualOp_mem_cloneGenerated_opWithOrderAut (m : (Fin 2 → ℚ) → ℚ) {k : ℕ}
    {f : (Fin k → ℚ) → ℚ} (hf : f ∈ cloneGenerated (opWithOrderAut m) k) :
    dualOp f ∈ cloneGenerated (opWithOrderAut (dualOp m)) k := by
  let C : OpFamily ℚ := fun n => {h | dualOp h ∈ cloneGenerated (opWithOrderAut (dualOp m)) n}
  have hGen := isOpClone_cloneGenerated (opWithOrderAut (dualOp m))
  have hC : IsOpClone C := {
    proj_mem := fun {r} i => by
      have heq : dualOp (fun a : Fin r → ℚ => a i) = fun a => a i :=
        funext fun _ => by simp [dualOp]
      change dualOp (fun a : Fin r → ℚ => a i) ∈ cloneGenerated (opWithOrderAut (dualOp m)) r
      rw [heq]; exact hGen.proj_mem i
    comp_mem := fun {r s u gs} hu hgs => by
      have heq : dualOp (fun a : Fin s → ℚ => u (fun j => gs j a)) =
          fun a => dualOp u (fun j => dualOp (gs j) a) := funext fun _ => by simp [dualOp]
      change dualOp (fun a : Fin s → ℚ => u (fun j => gs j a)) ∈
        cloneGenerated (opWithOrderAut (dualOp m)) s
      rw [heq]; exact hGen.comp_mem hu hgs
  }
  have hsub : ∀ n, opWithOrderAut m n ⊆ C n := fun n u hu => by
    match n with
    | 1 =>
      rcases hu with ⟨α, hα⟩
      let dI : ℚ ≃o ℚ := ⟨(Equiv.neg ℚ).trans (α.toEquiv.trans (Equiv.neg ℚ)), @fun x y => by simp⟩
      exact subset_cloneGenerated (opWithOrderAut (dualOp m)) 1
        ⟨dI, fun a => by simp [dualOp, hα, dI]⟩
    | 2 => have hum : u = m := hu; rw [hum]; exact subset_cloneGenerated _ 2 rfl
    | 0 | _ + 3 => exact False.elim hu
  exact cloneGenerated_minimal hC hsub k hf

theorem dualOp_mem_localClosure_opWithOrderAut (m : (Fin 2 → ℚ) → ℚ) {k : ℕ}
    {g : (Fin k → ℚ) → ℚ} (hg : g ∈ localClosure (opWithOrderAut m) k) :
    dualOp g ∈ localClosure (opWithOrderAut (dualOp m)) k := by
  classical
  intro S
  obtain ⟨f, hf_mem, hf_eq⟩ := hg (S.image Neg.neg)
  refine ⟨dualOp f, dualOp_mem_cloneGenerated_opWithOrderAut m hf_mem, fun a ha => ?_⟩
  dsimp [dualOp]; rw [hf_eq (fun j => -a j) fun j => Finset.mem_image_of_mem Neg.neg (ha j)]

theorem dualOp_opPp_mem_localClosure_dualOp_opMin :
    dualOp opPp ∈ localClosure (opWithOrderAut (dualOp opMin)) 2 :=
  dualOp_mem_localClosure_opWithOrderAut opMin opPp_mem_localClosure_opMin

theorem dualOp_opPp_mem_localClosure_dualOp_opMi :
    dualOp opPp ∈ localClosure (opWithOrderAut (dualOp opMi)) 2 :=
  dualOp_mem_localClosure_opWithOrderAut opMi opPp_mem_localClosure_opMi

theorem dualOp_opPp_mem_localClosure_dualOp_opMx :
    dualOp opPp ∈ localClosure (opWithOrderAut (dualOp opMx)) 2 :=
  dualOp_mem_localClosure_opWithOrderAut opMx opPp_mem_localClosure_opMx

/-- $\mathrm{lex} \in \overline{\langle \{\mathrm{dual\text{-}ll}\} \cup
\mathrm{Aut}(\mathbb{Q}; <) \rangle}$. -/
theorem opLex_mem_localClosure_dualOp_opLl :
    opLex ∈ localClosure (opWithOrderAut (dualOp opLl)) 2 := by
  intro S
  obtain ⟨f, hf_mem, hf_eq⟩ :=
    dualOp_mem_localClosure_opWithOrderAut opLl opLex_mem_localClosure_opLl S
  have hord : ∀ a b : Fin 2 → ℚ, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
      (dualOp opLex a ≤ dualOp opLex b ↔ opLex a ≤ opLex b) := fun a b _ _ => by
    dsimp [dualOp]; rw [neg_le_neg_iff, opLex_le_iff, opLex_le_iff]; unfold lexStrictOrder
    constructor
    · rintro (heq | h0 | ⟨he0, h1⟩)
      · exact Or.inl (funext fun i => neg_inj.mp (congrFun heq i).symm)
      · exact Or.inr (Or.inl (neg_lt_neg_iff.mp h0))
      · exact Or.inr (Or.inr ⟨neg_inj.mp he0.symm, neg_lt_neg_iff.mp h1⟩)
    · rintro (rfl | h0 | ⟨he0, h1⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (neg_lt_neg_iff.mpr h0))
      · exact Or.inr (Or.inr ⟨congrArg Neg.neg he0.symm, neg_lt_neg_iff.mpr h1⟩)
  obtain ⟨β, hβ⟩ := exists_orderIso_matching_on_finset (dualOp opLex) opLex hord
  have hGen := isOpClone_cloneGenerated (opWithOrderAut (dualOp opLl))
  have hβ_mem : (fun u : Fin 1 → ℚ => β (u 0)) ∈ cloneGenerated (opWithOrderAut (dualOp opLl)) 1 :=
    subset_cloneGenerated _ 1 ⟨β, fun _ => rfl⟩
  refine ⟨fun a => β (f a), hGen.comp_mem hβ_mem (fun _ => hf_mem), fun a ha => ?_⟩
  dsimp only; rw [hf_eq a ha, hβ a ha]

-- Non-vacuity check: `opMi`, `opMx`, and `opLl` are distinct binary polymorphisms of `<` on `ℚ`.
example : IsPolymorphism opMi relLt ∧ IsPolymorphism opMx relLt ∧
    IsPolymorphism opLl relLt ∧ Function.Injective opLl ∧ opMi ≠ opMx := by
  refine ⟨isPolymorphism_opMi_relLt, isPolymorphism_opMx_relLt,
    isPolymorphism_opLl_relLt, injective_opLl, fun h => ?_⟩
  have h00 : opMi ![0, 0] = opMx ![0, 0] := congrFun h ![0, 0]; simp at h00

end LocalClosureInclusions

end PaperLib.Temporal
