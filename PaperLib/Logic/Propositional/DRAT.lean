module

public import PaperLib.Combinatorics.BooleanFunction.CNFFormula

/-!
# Unit Propagation, RUP, RAT, DRAT, and Trusted-Addition DRAT-T Proof Systems

This module develops clausal proof systems over finite Boolean hypercubes `Fin k → Bool` built
directly on `BooleanFunction.Literal k` and `BooleanFunction.evalClause`:

1. **CNF formulas and clause-set satisfaction (`SatisfiesCNF`, `IsCNFSatisfiable`,
   `IsCNFUnsatisfiable`, `SatisfiesClauseSet`)**: truth-assignment satisfaction for lists and sets
   of clauses, structural simplification rules (`satisfiesCNF_nil`, `satisfiesCNF_cons`,
   `satisfiesCNF_append`, `satisfiesCNF_erase`), and unsatisfiability from the empty clause
   (`isCNFUnsatisfiable_of_empty_mem`).
2. **Unit propagation and Reverse Unit Propagation (`UnitDerives`, `IsRUP`)**: inductive unit
   resolution from a clause set (`UnitDerives.sound`, `UnitDerives.mono`,
   `UnitDerives.empty_of_forall_negate`), RUP clauses via refutation of negated-literal unit
   assumptions, semantic entailment (`IsRUP.entails`, `IsRUP.satisfiesCNF_cons`), and membership
   and tautology closure (`isRUP_of_mem`, `isRUP_of_tautology`).
3. **Resolution Asymmetric Tautologies (`IsRATOn`, `IsRAT`)**: pivot-based RAT condition checking
   `IsRUP F (C ∪ D.erase l.negate)` across all clauses `D ∈ F` containing `l.negate`, inclusion of
   `IsRUP` and pure-literal clauses (`isRAT_of_isRUP`, `isRATOn_of_pure`), and equisatisfiability
   preservation (`IsRAT.preserves_satisfiable`, `IsRAT.isCNFSatisfiable_cons_iff`) by flipping
   `l.var` to `l.polarity` via `Function.update`.
4. **DRAT, DRUP-T, and DRAT-T proof certificates (`DRATTStep`, `applyDRATTStep`, `applyDRATT`,
   `trustedClauses`, `ValidDRAT`, `ValidDRUPT`, `ValidDRATT`)**:
   - Refutation soundness of standard DRAT (`ValidDRAT.preserves_satisfiable`,
     `ValidDRAT.unsat_of_empty_mem`);
   - Assignment-preserving soundness and exhaustive solution enumeration for DRUP-T with arbitrary
     interleaved trusted blocking clauses (`ValidDRUPT.preserves_satisfies_append_trusted`,
     `ValidDRUPT.unsat_append_trusted_of_empty_mem`, `ValidDRUPT.exhaustive_enumeration`);
   - Soundness and exhaustive solution enumeration for DRAT-T when trusted clauses precede RAT
     additions (`ValidDRATT.unsat_append_trusted_of_initial`,
     `ValidDRATT.exhaustive_enumeration_of_initial`).
5. **Non-vacuity and sharpness witnesses**: strict separation of `IsRAT` from `IsRUP` on `Fin 2`,
   concrete `ValidDRAT` refutation and `ValidDRUPT` exhaustive enumeration on `Fin 1`, and a
   sharpness counterexample on `Fin 1` showing that an unrestricted `IsRAT` addition before a
   `trusted` step in `ValidDRATT` can derive `∅` even when `F ++ trustedClauses P` is satisfiable.

## Main declarations

- `PropositionalLogic.SatisfiesCNF`, `PropositionalLogic.IsCNFSatisfiable`,
  `PropositionalLogic.IsCNFUnsatisfiable`, `PropositionalLogic.SatisfiesClauseSet`,
  `PropositionalLogic.isCNFUnsatisfiable_of_empty_mem`.
- `PropositionalLogic.UnitDerives`, `PropositionalLogic.UnitDerives.sound`,
  `PropositionalLogic.UnitDerives.mono`, `PropositionalLogic.IsRUP`,
  `PropositionalLogic.IsRUP.entails`, `PropositionalLogic.isRUP_of_mem`,
  `PropositionalLogic.isRUP_of_tautology`.
- `PropositionalLogic.IsRATOn`, `PropositionalLogic.IsRAT`, `PropositionalLogic.isRAT_of_isRUP`,
  `PropositionalLogic.isRATOn_of_pure`, `PropositionalLogic.IsRAT.preserves_satisfiable`,
  `PropositionalLogic.IsRAT.isCNFSatisfiable_cons_iff`.
- `PropositionalLogic.DRATTStep`, `PropositionalLogic.applyDRATTStep`,
  `PropositionalLogic.applyDRATT`, `PropositionalLogic.trustedClauses`,
  `PropositionalLogic.ValidDRAT`, `PropositionalLogic.ValidDRUPT`,
  `PropositionalLogic.ValidDRATT`.
- `PropositionalLogic.ValidDRAT.preserves_satisfiable`,
  `PropositionalLogic.ValidDRAT.unsat_of_empty_mem`,
  `PropositionalLogic.ValidDRUPT.preserves_satisfies_append_trusted`,
  `PropositionalLogic.ValidDRUPT.unsat_append_trusted_of_empty_mem`,
  `PropositionalLogic.ValidDRUPT.exhaustive_enumeration`,
  `PropositionalLogic.ValidDRATT.unsat_append_trusted_of_initial`,
  `PropositionalLogic.ValidDRATT.exhaustive_enumeration_of_initial`.
- `PropositionalLogic.isRAT_and_not_isRUP_pure_finTwo`,
  `PropositionalLogic.validDRAT_and_unsat_contradictory_finOne`,
  `PropositionalLogic.validDRUPT_exhaustive_enumeration_finOne`,
  `PropositionalLogic.validDRATT_sharpness_trusted_after_rat_finOne`.

## References

* Curtis Bright, Amadou Keita, Brett Stevens (2025), Orthogonal Latin Squares of Order Ten with
  Two Relations: A SAT Investigation, arXiv:2509.09633 (CC-BY-4.0) — originating paper whose
  exhaustive-enumeration certificate setup motivated the DRUP-T/DRAT-T layer.
* Nathan Wetzler, Marijn J. H. Heule, Warren A. Hunt Jr. (2014), DRAT-trim: Efficient Checking
  and Trimming Using Expressive Clausal Proofs, SAT 2014 (LNCS 8561) — foundational DRAT proof
  system paper.
* Evgeny Goldberg, Yakov Novikov (2003), Verification of Proofs of Unsatisfiability for CNF
  Formulas, DATE 2003; Matti Järvisalo, Marijn J. H. Heule, Armin Biere (2012), Inprocessing
  Rules, IJCAR 2012 — RUP and RAT criteria.
* Related mechanization: Coq: Luís Cruz-Filipe, Marijn J. H. Heule, Warren A. Hunt Jr., Matt
  Kaufmann, Peter Schneider-Kamp (2017), Efficient Certified RAT Verification (CADE 2017)
* Related mechanization: Isabelle/HOL: Peter Lammich (2020), Efficient Verified (UN)SAT
  Certificate Checking (JAR 2020 / AFP GRAT)
-/

@[expose] public section

namespace PropositionalLogic

open BooleanFunction (Literal evalClause evalClause_eq_true_iff evalClause_eq_false_iff
  evalClause_empty evalClause_insert evalClause_union)

/-! ### CNF formulas, clause sets, satisfiability, and unsatisfiability -/

section CNFSemantics

variable {k : ℕ}

/-- A Boolean assignment `x : Fin k → Bool` satisfies a CNF formula `F` (modeled as a list of
disjunctive clauses `Finset (BooleanFunction.Literal k)`) when every clause `C ∈ F` evaluates to
`true` at `x`. -/
def SatisfiesCNF (F : List (Finset (Literal k))) (x : Fin k → Bool) : Prop :=
  ∀ C ∈ F, evalClause C x = true

/-- Definitional unfolding of `PropositionalLogic.SatisfiesCNF`. -/
lemma satisfiesCNF_def (F : List (Finset (Literal k))) (x : Fin k → Bool) :
    SatisfiesCNF F x = ∀ C ∈ F, evalClause C x = true := rfl

/-- Clausewise characterization of `PropositionalLogic.SatisfiesCNF`. -/
lemma satisfiesCNF_iff {F : List (Finset (Literal k))} {x : Fin k → Bool} :
    SatisfiesCNF F x ↔ ∀ C ∈ F, evalClause C x = true := Iff.rfl

/-- Every Boolean assignment satisfies the empty CNF formula `[]`. -/
@[simp, grind =]
theorem satisfiesCNF_nil (x : Fin k → Bool) :
    SatisfiesCNF ([] : List (Finset (Literal k))) x :=
  fun _ h ↦ nomatch h

/-- Satisfaction of a prepended clause list `C :: F` splits into `evalClause C x = true` and
`SatisfiesCNF F x`. -/
@[simp, grind =]
theorem satisfiesCNF_cons (C : Finset (Literal k)) (F : List (Finset (Literal k)))
    (x : Fin k → Bool) :
    SatisfiesCNF (C :: F) x ↔ evalClause C x = true ∧ SatisfiesCNF F x :=
  List.forall_mem_cons

/-- Satisfaction of a concatenated CNF formula `F₁ ++ F₂` splits into satisfaction of `F₁` and
satisfaction of `F₂`. -/
@[simp, grind =]
theorem satisfiesCNF_append (F₁ F₂ : List (Finset (Literal k))) (x : Fin k → Bool) :
    SatisfiesCNF (F₁ ++ F₂) x ↔ SatisfiesCNF F₁ x ∧ SatisfiesCNF F₂ x :=
  List.forall_mem_append

/-- Erasing a clause `C` from a CNF list `F` preserves satisfaction under any assignment `x`. -/
theorem satisfiesCNF_erase {F : List (Finset (Literal k))} {x : Fin k → Bool}
    (h : SatisfiesCNF F x) (C : Finset (Literal k)) :
    SatisfiesCNF (F.erase C) x :=
  fun D hD ↦ h D (List.mem_of_mem_erase hD)

/-- Monotonicity of `SatisfiesCNF` with respect to clause inclusion: if every clause of `F₁`
appears in `F₂`, any model of `F₂` satisfies `F₁`. -/
theorem SatisfiesCNF.mono {F₁ F₂ : List (Finset (Literal k))} {x : Fin k → Bool}
    (hsub : ∀ C ∈ F₁, C ∈ F₂) (h : SatisfiesCNF F₂ x) :
    SatisfiesCNF F₁ x :=
  fun C hC ↦ h C (hsub C hC)

/-- A CNF formula `F` is satisfiable when at least one assignment `x : Fin k → Bool` satisfies `F`.
-/
def IsCNFSatisfiable (F : List (Finset (Literal k))) : Prop :=
  ∃ x : Fin k → Bool, SatisfiesCNF F x

/-- Definitional unfolding of `PropositionalLogic.IsCNFSatisfiable`. -/
lemma isCNFSatisfiable_def (F : List (Finset (Literal k))) :
    IsCNFSatisfiable F = ∃ x : Fin k → Bool, SatisfiesCNF F x := rfl

/-- Characterization of `IsCNFSatisfiable F` by existence of a satisfying assignment. -/
@[simp, grind =]
lemma isCNFSatisfiable_iff {F : List (Finset (Literal k))} :
    IsCNFSatisfiable F ↔ ∃ x : Fin k → Bool, SatisfiesCNF F x := Iff.rfl

/-- A CNF formula `F` is unsatisfiable when no assignment `x : Fin k → Bool` satisfies `F`. -/
def IsCNFUnsatisfiable (F : List (Finset (Literal k))) : Prop :=
  ¬ IsCNFSatisfiable F

/-- Definitional unfolding of `PropositionalLogic.IsCNFUnsatisfiable`. -/
lemma isCNFUnsatisfiable_def (F : List (Finset (Literal k))) :
    IsCNFUnsatisfiable F = ¬ IsCNFSatisfiable F := rfl

/-- Characterization of `IsCNFUnsatisfiable F` as negation of `IsCNFSatisfiable F`. -/
lemma isCNFUnsatisfiable_iff {F : List (Finset (Literal k))} :
    IsCNFUnsatisfiable F ↔ ¬ IsCNFSatisfiable F := Iff.rfl

/-- Universal characterization of `IsCNFUnsatisfiable F`: every assignment falsifies `F`. -/
lemma isCNFUnsatisfiable_iff_forall_not {F : List (Finset (Literal k))} :
    IsCNFUnsatisfiable F ↔ ∀ x : Fin k → Bool, ¬ SatisfiesCNF F x :=
  not_exists

/-- Any CNF formula `F` containing the empty clause `∅` is unsatisfiable. -/
theorem isCNFUnsatisfiable_of_empty_mem {F : List (Finset (Literal k))} (hempty : ∅ ∈ F) :
    IsCNFUnsatisfiable F := by
  rintro ⟨x, hx⟩
  have hfalse : evalClause (∅ : Finset (Literal k)) x = true := hx ∅ hempty
  simp at hfalse

/-- A Boolean assignment `x : Fin k → Bool` satisfies a set of clauses `S` when every clause
`C ∈ S` evaluates to `true` at `x`. -/
def SatisfiesClauseSet (S : Set (Finset (Literal k))) (x : Fin k → Bool) : Prop :=
  ∀ C ∈ S, evalClause C x = true

/-- Definitional unfolding of `PropositionalLogic.SatisfiesClauseSet`. -/
lemma satisfiesClauseSet_def (S : Set (Finset (Literal k))) (x : Fin k → Bool) :
    SatisfiesClauseSet S x = ∀ C ∈ S, evalClause C x = true := rfl

/-- Characterization of `SatisfiesClauseSet S x` by clausewise evaluation to `true`. -/
lemma satisfiesClauseSet_iff {S : Set (Finset (Literal k))} {x : Fin k → Bool} :
    SatisfiesClauseSet S x ↔ ∀ C ∈ S, evalClause C x = true := Iff.rfl

/-- Every assignment satisfies the empty clause set `∅`. -/
@[simp, grind =]
theorem satisfiesClauseSet_empty (x : Fin k → Bool) :
    SatisfiesClauseSet (∅ : Set (Finset (Literal k))) x :=
  fun _ h ↦ nomatch h

/-- Satisfaction of a union `S₁ ∪ S₂` of clause sets splits into a conjunction. -/
@[simp, grind =]
theorem satisfiesClauseSet_union (S₁ S₂ : Set (Finset (Literal k))) (x : Fin k → Bool) :
    SatisfiesClauseSet (S₁ ∪ S₂) x ↔ SatisfiesClauseSet S₁ x ∧ SatisfiesClauseSet S₂ x :=
  ⟨fun h ↦ ⟨fun C hC ↦ h C (Or.inl hC), fun C hC ↦ h C (Or.inr hC)⟩,
    fun ⟨h₁, h₂⟩ C hC ↦ hC.elim (h₁ C) (h₂ C)⟩

/-- Satisfaction of the clause set `{D | D ∈ F}` agrees with `SatisfiesCNF F`. -/
@[simp, grind =]
theorem satisfiesClauseSet_setOf_mem (F : List (Finset (Literal k))) (x : Fin k → Bool) :
    SatisfiesClauseSet {D | D ∈ F} x ↔ SatisfiesCNF F x := Iff.rfl

end CNFSemantics

/-! ### Unit propagation (`UnitDerives`) and Reverse Unit Propagation (`IsRUP`) -/

section UnitPropagationAndRUP

variable {k : ℕ}

/-- Clauses derivable from a clause set `S` by unit propagation (iterated unit resolution): every
clause in `S` is derivable, and deriving a unit clause `{l}` together with a clause `C` containing
`l.negate` derives `C.erase l.negate`. -/
inductive UnitDerives (S : Set (Finset (Literal k))) : Finset (Literal k) → Prop
  | mem {C : Finset (Literal k)} : C ∈ S → UnitDerives S C
  | unit_resolve {l : Literal k} {C : Finset (Literal k)} :
      UnitDerives S {l} → UnitDerives S C → l.negate ∈ C → UnitDerives S (C.erase l.negate)

/-- Soundness of unit propagation: every clause `C` derivable from `S` via `UnitDerives` evaluates
to `true` under every assignment satisfying `S`. -/
theorem UnitDerives.sound {S : Set (Finset (Literal k))} {C : Finset (Literal k)}
    (h : UnitDerives S C) :
    ∀ x : Fin k → Bool, SatisfiesClauseSet S x → evalClause C x = true := by
  induction h with
  | mem hC =>
    exact fun x hx ↦ hx _ hC
  | @unit_resolve l D _ _ _ ihl ihD =>
    intro x hx
    have hl : l.eval x = true := by
      have hunit := ihl x hx
      rw [evalClause_eq_true_iff] at hunit
      obtain ⟨m, hm, hmeval⟩ := hunit
      rwa [Finset.mem_singleton.mp hm] at hmeval
    obtain ⟨m, hmD, hmeval⟩ := evalClause_eq_true_iff.mp (ihD x hx)
    have hm_ne : m ≠ l.negate := by
      intro hmeq
      rw [hmeq, Literal.eval_negate, hl] at hmeval
      exact Bool.noConfusion hmeval
    exact evalClause_eq_true_iff.mpr ⟨m, Finset.mem_erase.mpr ⟨hm_ne, hmD⟩, hmeval⟩

/-- Monotonicity of unit propagation with respect to inclusion of clause sets. -/
theorem UnitDerives.mono {S T : Set (Finset (Literal k))} {C : Finset (Literal k)}
    (hST : S ⊆ T) (h : UnitDerives S C) :
    UnitDerives T C := by
  induction h with
  | mem hC => exact .mem (hST hC)
  | unit_resolve _ _ hmem ihl ihC => exact .unit_resolve ihl ihC hmem

/-- If `A` is unit-derivable from `S` and `{l.negate}` is unit-derivable from `S` for every literal
`l ∈ A`, then the empty clause `∅` is unit-derivable from `S`. -/
theorem UnitDerives.empty_of_forall_negate {S : Set (Finset (Literal k))}
    {A : Finset (Literal k)} (hA : UnitDerives S A)
    (hunits : ∀ l ∈ A, UnitDerives S {l.negate}) :
    UnitDerives S ∅ := by
  suffices ∀ n (B : Finset (Literal k)), B.card = n → UnitDerives S B →
      (∀ l ∈ B, UnitDerives S {l.negate}) → UnitDerives S ∅ from
    this A.card A rfl hA hunits
  intro n
  induction n with
  | zero =>
    intro B hcard hB _
    rwa [Finset.card_eq_zero.mp hcard] at hB
  | succ n ih =>
    intro B hcard hB hBunits
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hstep : UnitDerives S (B.erase a) := by
      have ha_neg : a.negate.negate ∈ B := by simpa using ha
      simpa using UnitDerives.unit_resolve (hBunits a ha) hB ha_neg
    have hcard' : (B.erase a).card = n := by
      rw [Finset.card_erase_of_mem ha, hcard, Nat.add_sub_cancel]
    exact ih (B.erase a) hcard' hstep fun l hl ↦ hBunits l (Finset.mem_of_mem_erase hl)

/-- Clause `C` has the Reverse Unit Propagation (`IsRUP`) property with respect to CNF formula `F`
when unit propagation from the clauses of `F` together with all negated-literal unit clauses
`{l.negate}` (`l ∈ C`) derives the empty clause `∅`. -/
def IsRUP (F : List (Finset (Literal k))) (C : Finset (Literal k)) : Prop :=
  UnitDerives ({D | D ∈ F} ∪ {D | ∃ l ∈ C, D = {l.negate}}) ∅

/-- Definitional unfolding of `PropositionalLogic.IsRUP`. -/
lemma isRUP_def (F : List (Finset (Literal k))) (C : Finset (Literal k)) :
    IsRUP F C = UnitDerives ({D | D ∈ F} ∪ {D | ∃ l ∈ C, D = {l.negate}}) ∅ := rfl

/-- Characterization of `IsRUP F C` via `UnitDerives` of `∅`. -/
lemma isRUP_iff {F : List (Finset (Literal k))} {C : Finset (Literal k)} :
    IsRUP F C ↔ UnitDerives ({D | D ∈ F} ∪ {D | ∃ l ∈ C, D = {l.negate}}) ∅ := Iff.rfl

/-- Semantic soundness of Reverse Unit Propagation: if `IsRUP F C` holds, then `F` logically
entails `C` (`evalClause C x = true` for every model `x` of `F`). -/
theorem IsRUP.entails {F : List (Finset (Literal k))} {C : Finset (Literal k)}
    (h : IsRUP F C) (x : Fin k → Bool) (hx : SatisfiesCNF F x) :
    evalClause C x = true := by
  cases hC : evalClause C x
  · exfalso
    have hfalse := evalClause_eq_false_iff.mp hC
    have hsat : SatisfiesClauseSet ({D | D ∈ F} ∪ {D | ∃ l ∈ C, D = {l.negate}}) x := by
      rw [satisfiesClauseSet_union, satisfiesClauseSet_setOf_mem]
      refine ⟨hx, ?_⟩
      rintro D ⟨l, hlC, rfl⟩
      rw [evalClause_eq_true_iff]
      exact ⟨l.negate, Finset.mem_singleton_self _, by simp [hfalse l hlC]⟩
    have hempty := h.sound x hsat
    simp at hempty
  · rfl

/-- Adding an `IsRUP` clause `C` preserves any satisfying assignment `x` of `F`. -/
theorem IsRUP.satisfiesCNF_cons {F : List (Finset (Literal k))} {C : Finset (Literal k)}
    {x : Fin k → Bool} (h : IsRUP F C) (hx : SatisfiesCNF F x) :
    SatisfiesCNF (C :: F) x :=
  (PropositionalLogic.satisfiesCNF_cons C F x).mpr ⟨h.entails x hx, hx⟩

/-- Equivalence of `SatisfiesCNF (C :: F) x` and `SatisfiesCNF F x` when `IsRUP F C`. -/
theorem IsRUP.satisfiesCNF_cons_iff {F : List (Finset (Literal k))} {C : Finset (Literal k)}
    {x : Fin k → Bool} (h : IsRUP F C) :
    SatisfiesCNF (C :: F) x ↔ SatisfiesCNF F x :=
  ⟨fun hx ↦ ((PropositionalLogic.satisfiesCNF_cons C F x).mp hx).2, h.satisfiesCNF_cons⟩

/-- Monotonicity of `IsRUP` in both the CNF clause list and the target clause (subsumption). -/
theorem IsRUP.mono {F₁ F₂ : List (Finset (Literal k))} {C₁ C₂ : Finset (Literal k)}
    (hF : ∀ D ∈ F₁, D ∈ F₂) (hC : C₁ ⊆ C₂) (h : IsRUP F₁ C₁) :
    IsRUP F₂ C₂ := by
  refine UnitDerives.mono ?_ h
  rintro D (hDF | ⟨l, hl, rfl⟩)
  · exact Or.inl (hF D hDF)
  · exact Or.inr ⟨l, hC hl, rfl⟩

/-- Every clause `C` already belonging to `F` satisfies `IsRUP F C`. -/
theorem isRUP_of_mem {F : List (Finset (Literal k))} {C : Finset (Literal k)} (hC : C ∈ F) :
    IsRUP F C :=
  UnitDerives.empty_of_forall_negate (.mem (Or.inl hC))
    fun l hl ↦ .mem (Or.inr ⟨l, hl, rfl⟩)

/-- Every tautological clause containing a complementary literal pair `l` and `l.negate` satisfies
`IsRUP F C` with respect to any CNF formula `F`. -/
theorem isRUP_of_tautology (F : List (Finset (Literal k))) {C : Finset (Literal k)}
    {l : Literal k} (hl : l ∈ C) (hnl : l.negate ∈ C) :
    IsRUP F C := by
  rw [isRUP_iff]
  have h₁ : UnitDerives ({D | D ∈ F} ∪ {D | ∃ m ∈ C, D = {m.negate}}) {l.negate} :=
    .mem (Or.inr ⟨l, hl, rfl⟩)
  have h₂ : UnitDerives ({D | D ∈ F} ∪ {D | ∃ m ∈ C, D = {m.negate}}) {l} := by
    have hnn : UnitDerives ({D | D ∈ F} ∪ {D | ∃ m ∈ C, D = {m.negate}}) {l.negate.negate} :=
      .mem (Or.inr ⟨l.negate, hnl, rfl⟩)
    rwa [Literal.negate_negate] at hnn
  simpa using UnitDerives.unit_resolve h₂ h₁ (Finset.mem_singleton_self l.negate)

end UnitPropagationAndRUP

/-! ### Resolution Asymmetric Tautologies (`IsRATOn`, `IsRAT`) -/

section RAT

variable {k : ℕ}

/-- Clause `C` is a Resolution Asymmetric Tautology on pivot literal `l` with respect to `F` when
`l ∈ C` and for every clause `D ∈ F` containing `l.negate`, the resolvent `C ∪ D.erase l.negate`
satisfies `IsRUP F`. -/
def IsRATOn (F : List (Finset (Literal k))) (C : Finset (Literal k)) (l : Literal k) : Prop :=
  l ∈ C ∧ ∀ D ∈ F, l.negate ∈ D → IsRUP F (C ∪ D.erase l.negate)

/-- Definitional unfolding of `PropositionalLogic.IsRATOn`. -/
lemma isRATOn_def (F : List (Finset (Literal k))) (C : Finset (Literal k)) (l : Literal k) :
    IsRATOn F C l = (l ∈ C ∧ ∀ D ∈ F, l.negate ∈ D → IsRUP F (C ∪ D.erase l.negate)) := rfl

/-- Characterization of `IsRATOn F C l` by membership `l ∈ C` and RUP resolvents. -/
@[simp, grind =]
lemma isRATOn_iff {F : List (Finset (Literal k))} {C : Finset (Literal k)} {l : Literal k} :
    IsRATOn F C l ↔ l ∈ C ∧ ∀ D ∈ F, l.negate ∈ D → IsRUP F (C ∪ D.erase l.negate) := Iff.rfl

/-- Clause `C` is a Resolution Asymmetric Tautology (`IsRAT`) with respect to `F` when `C` is
either an `IsRUP` consequence of `F` or satisfies `IsRATOn F C l` for some pivot literal `l`. -/
def IsRAT (F : List (Finset (Literal k))) (C : Finset (Literal k)) : Prop :=
  IsRUP F C ∨ ∃ l, IsRATOn F C l

/-- Definitional unfolding of `PropositionalLogic.IsRAT`. -/
lemma isRAT_def (F : List (Finset (Literal k))) (C : Finset (Literal k)) :
    IsRAT F C = (IsRUP F C ∨ ∃ l, IsRATOn F C l) := rfl

/-- Characterization of `IsRAT F C` as `IsRUP F C ∨ ∃ l, IsRATOn F C l`. -/
lemma isRAT_iff {F : List (Finset (Literal k))} {C : Finset (Literal k)} :
    IsRAT F C ↔ IsRUP F C ∨ ∃ l, IsRATOn F C l := Iff.rfl

/-- Every `IsRUP` clause is also an `IsRAT` clause. -/
theorem isRAT_of_isRUP {F : List (Finset (Literal k))} {C : Finset (Literal k)}
    (h : IsRUP F C) : IsRAT F C :=
  Or.inl h

/-- Any clause satisfying `IsRATOn F C l` for a pivot `l` satisfies `IsRAT F C`. -/
theorem IsRATOn.isRAT {F : List (Finset (Literal k))} {C : Finset (Literal k)} {l : Literal k}
    (h : IsRATOn F C l) : IsRAT F C :=
  Or.inr ⟨l, h⟩

/-- Pure-literal rule for `IsRATOn`: if `l ∈ C` and `l.negate` appears in no clause of `F`, then
`IsRATOn F C l` holds vacuously across resolvents. -/
theorem isRATOn_of_pure {F : List (Finset (Literal k))} {C : Finset (Literal k)} {l : Literal k}
    (hl : l ∈ C) (hpure : ∀ D ∈ F, l.negate ∉ D) :
    IsRATOn F C l :=
  ⟨hl, fun D hDF hmem ↦ (hpure D hDF hmem).elim⟩

/-- Pure-literal rule for `IsRAT`: if `l ∈ C` and `l.negate` appears in no clause of `F`, then
`IsRAT F C` holds. -/
theorem isRAT_of_pure {F : List (Finset (Literal k))} {C : Finset (Literal k)} {l : Literal k}
    (hl : l ∈ C) (hpure : ∀ D ∈ F, l.negate ∉ D) :
    IsRAT F C :=
  (isRATOn_of_pure hl hpure).isRAT

private lemma eval_update_polarity_of_ne_negate {x : Fin k → Bool} {l m : Literal k}
    (hne : m ≠ l.negate) (hm : m.eval x = true) :
    m.eval (Function.update x l.var l.polarity) = true := by
  by_cases hvar : m.var = l.var
  · rcases Literal.eq_or_eq_negate_of_var_eq hvar with rfl | rfl
    · simp
    · exact (hne rfl).elim
  · rw [Literal.eval_eq_true_iff] at hm ⊢
    rwa [Function.update_of_ne hvar]

/-- Equisatisfiability soundness of RAT addition: if `IsRAT F C` holds and `F` has a satisfying
assignment `x`, then `C :: F` also has a satisfying assignment `x'` (obtained by flipping `l.var`
to `l.polarity` when `x` falsifies `C`). -/
theorem IsRAT.preserves_satisfiable {F : List (Finset (Literal k))} {C : Finset (Literal k)}
    (h : IsRAT F C) :
    (∃ x : Fin k → Bool, SatisfiesCNF F x) → ∃ x' : Fin k → Bool, SatisfiesCNF (C :: F) x' := by
  rintro ⟨x, hx⟩
  rcases h with hRUP | ⟨l, hlC, hres⟩
  · exact ⟨x, hRUP.satisfiesCNF_cons hx⟩
  · cases hCx : evalClause C x
    · let x' : Fin k → Bool := Function.update x l.var l.polarity
      refine ⟨x', (satisfiesCNF_cons C F x').mpr ⟨?_, fun D hDF ↦ ?_⟩⟩
      · exact evalClause_eq_true_iff.mpr ⟨l, hlC, by simp [x']⟩
      · by_cases hnegD : l.negate ∈ D
        · have hres_true : evalClause (C ∪ D.erase l.negate) x = true :=
            (hres D hDF hnegD).entails x hx
          rw [evalClause_union, hCx, Bool.false_or] at hres_true
          obtain ⟨m, hmErase, hmeval⟩ := evalClause_eq_true_iff.mp hres_true
          obtain ⟨hm_ne, hmD⟩ := Finset.mem_erase.mp hmErase
          exact evalClause_eq_true_iff.mpr
            ⟨m, hmD, eval_update_polarity_of_ne_negate hm_ne hmeval⟩
        · obtain ⟨m, hmD, hmeval⟩ := evalClause_eq_true_iff.mp (hx D hDF)
          have hm_ne : m ≠ l.negate := fun hmeq ↦ hnegD (hmeq ▸ hmD)
          exact evalClause_eq_true_iff.mpr
            ⟨m, hmD, eval_update_polarity_of_ne_negate hm_ne hmeval⟩
    · exact ⟨x, (satisfiesCNF_cons C F x).mpr ⟨hCx, hx⟩⟩

/-- Adding an `IsRAT` clause `C` preserves CNF satisfiability (`IsCNFSatisfiable`). -/
theorem IsRAT.isCNFSatisfiable_cons_iff {F : List (Finset (Literal k))} {C : Finset (Literal k)}
    (h : IsRAT F C) :
    IsCNFSatisfiable (C :: F) ↔ IsCNFSatisfiable F :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, ((satisfiesCNF_cons C F x).mp hx).2⟩, h.preserves_satisfiable⟩

end RAT

/-! ### DRAT, DRUP-T, and DRAT-T proof certificates and exhaustive enumeration -/

section DRATAndDRATT

variable {k : ℕ}

/-- A single step in a DRAT or trusted-addition DRAT-T certificate over `k` Boolean variables:
redundant clause addition (`add`), clause deletion (`del`), or trusted blocking-clause addition
(`trusted`). -/
inductive DRATTStep (k : ℕ) where
  | add (C : Finset (Literal k))
  | del (C : Finset (Literal k))
  | trusted (C : Finset (Literal k))
  deriving DecidableEq

/-- Execute a single `DRATTStep` on an active clause list `F`: `add C` and `trusted C` prepend `C`,
and `del C` erases `C` from `F`. -/
def applyDRATTStep (F : List (Finset (Literal k))) :
    DRATTStep k → List (Finset (Literal k))
  | .add C => C :: F
  | .del C => F.erase C
  | .trusted C => C :: F

/-- Evaluating `applyDRATTStep` on `DRATTStep.add C` prepends `C` to `F`. -/
@[simp, grind =]
lemma applyDRATTStep_add (F : List (Finset (Literal k))) (C : Finset (Literal k)) :
    applyDRATTStep F (.add C) = C :: F := rfl

/-- Evaluating `applyDRATTStep` on `DRATTStep.del C` erases `C` from `F`. -/
@[simp, grind =]
lemma applyDRATTStep_del (F : List (Finset (Literal k))) (C : Finset (Literal k)) :
    applyDRATTStep F (.del C) = F.erase C := rfl

/-- Evaluating `applyDRATTStep` on `DRATTStep.trusted C` prepends `C` to `F`. -/
@[simp, grind =]
lemma applyDRATTStep_trusted (F : List (Finset (Literal k))) (C : Finset (Literal k)) :
    applyDRATTStep F (.trusted C) = C :: F := rfl

/-- Execute a sequence `P` of `DRATTStep` steps left-to-right starting from CNF formula `F`. -/
def applyDRATT (F : List (Finset (Literal k))) :
    List (DRATTStep k) → List (Finset (Literal k))
  | [] => F
  | s :: P => applyDRATT (applyDRATTStep F s) P

/-- Applying the empty proof `[]` leaves `F` unchanged. -/
@[simp, grind =]
lemma applyDRATT_nil (F : List (Finset (Literal k))) :
    applyDRATT F [] = F := rfl

/-- Applying `s :: P` executes `s` on `F` and then executes `P`. -/
@[simp, grind =]
lemma applyDRATT_cons (F : List (Finset (Literal k))) (s : DRATTStep k)
    (P : List (DRATTStep k)) :
    applyDRATT F (s :: P) = applyDRATT (applyDRATTStep F s) P := rfl

/-- Executing a concatenated proof `P₁ ++ P₂` composes `applyDRATT` sequentially. -/
@[simp, grind =]
theorem applyDRATT_append (F : List (Finset (Literal k))) (P₁ P₂ : List (DRATTStep k)) :
    applyDRATT F (P₁ ++ P₂) = applyDRATT (applyDRATT F P₁) P₂ := by
  induction P₁ generalizing F with
  | nil => rfl
  | cons s P₁ ih => exact ih (applyDRATTStep F s)

/-- Satisfaction after applying a block `T.map DRATTStep.trusted` of initial trusted additions is
equivalent to satisfaction of `F ++ T`. -/
theorem satisfiesCNF_applyDRATT_map_trusted (F T : List (Finset (Literal k)))
    (x : Fin k → Bool) :
    SatisfiesCNF (applyDRATT F (T.map DRATTStep.trusted)) x ↔ SatisfiesCNF (F ++ T) x := by
  induction T generalizing F with
  | nil => simp
  | cons C T ih =>
    simp only [List.map_cons, applyDRATT_cons, applyDRATTStep_trusted, ih, satisfiesCNF_append,
      satisfiesCNF_cons]
    tauto

/-- Extract the list of clauses introduced via `DRATTStep.trusted` along `P`, in order. -/
def trustedClauses : List (DRATTStep k) → List (Finset (Literal k))
  | [] => []
  | .add _ :: P => trustedClauses P
  | .del _ :: P => trustedClauses P
  | .trusted C :: P => C :: trustedClauses P

/-- The empty proof introduces no trusted clauses. -/
@[simp, grind =]
lemma trustedClauses_nil : trustedClauses ([] : List (DRATTStep k)) = [] := rfl

/-- An `add` step contributes no trusted clause. -/
@[simp, grind =]
lemma trustedClauses_add (C : Finset (Literal k)) (P : List (DRATTStep k)) :
    trustedClauses (.add C :: P) = trustedClauses P := rfl

/-- A `del` step contributes no trusted clause. -/
@[simp, grind =]
lemma trustedClauses_del (C : Finset (Literal k)) (P : List (DRATTStep k)) :
    trustedClauses (.del C :: P) = trustedClauses P := rfl

/-- A `trusted C` step prepends `C` to the extracted trusted clauses. -/
@[simp, grind =]
lemma trustedClauses_trusted (C : Finset (Literal k)) (P : List (DRATTStep k)) :
    trustedClauses (.trusted C :: P) = C :: trustedClauses P := rfl

/-- `trustedClauses` distributes over proof concatenation `P₁ ++ P₂`. -/
@[simp, grind =]
theorem trustedClauses_append (P₁ P₂ : List (DRATTStep k)) :
    trustedClauses (P₁ ++ P₂) = trustedClauses P₁ ++ trustedClauses P₂ := by
  induction P₁ with
  | nil => rfl
  | cons s P₁ ih => cases s <;> simp [ih]

/-- Extracting trusted clauses from `T.map DRATTStep.trusted` recovers `T`. -/
@[simp, grind =]
theorem trustedClauses_map_trusted (T : List (Finset (Literal k))) :
    trustedClauses (T.map DRATTStep.trusted) = T := by
  induction T with
  | nil => rfl
  | cons C T ih => simp [ih]

/-- Validity of a standard DRAT proof `P` starting from active clause list `F`: no `trusted` steps
may occur, and every `add C` step must satisfy `IsRAT` with respect to the current clause list. -/
def ValidDRAT (F : List (Finset (Literal k))) : List (DRATTStep k) → Prop
  | [] => True
  | .add C :: P => IsRAT F C ∧ ValidDRAT (C :: F) P
  | .del C :: P => ValidDRAT (F.erase C) P
  | .trusted _ :: _ => False

/-- The empty step sequence is a valid DRAT proof from any clause list `F`. -/
@[simp]
lemma validDRAT_nil (F : List (Finset (Literal k))) : ValidDRAT F [] := trivial

/-- Step rule for `ValidDRAT` on `DRATTStep.add C`. -/
@[simp, grind =]
lemma validDRAT_add (F : List (Finset (Literal k))) (C : Finset (Literal k))
    (P : List (DRATTStep k)) :
    ValidDRAT F (.add C :: P) ↔ IsRAT F C ∧ ValidDRAT (C :: F) P := Iff.rfl

/-- Step rule for `ValidDRAT` on `DRATTStep.del C`. -/
@[simp, grind =]
lemma validDRAT_del (F : List (Finset (Literal k))) (C : Finset (Literal k))
    (P : List (DRATTStep k)) :
    ValidDRAT F (.del C :: P) ↔ ValidDRAT (F.erase C) P := Iff.rfl

/-- Standard DRAT proofs forbid `DRATTStep.trusted` steps. -/
@[simp]
lemma validDRAT_trusted (F : List (Finset (Literal k))) (C : Finset (Literal k))
    (P : List (DRATTStep k)) :
    ¬ ValidDRAT F (.trusted C :: P) := id

/-- Validity of a DRUP-T proof `P` (RUP additions, deletions, and trusted additions) starting from
active clause list `F`: every `add C` step satisfies `IsRUP` with respect to the current active
clauses, while `del C` and `trusted C` steps are unrestricted. -/
def ValidDRUPT (F : List (Finset (Literal k))) : List (DRATTStep k) → Prop
  | [] => True
  | .add C :: P => IsRUP F C ∧ ValidDRUPT (C :: F) P
  | .del C :: P => ValidDRUPT (F.erase C) P
  | .trusted C :: P => ValidDRUPT (C :: F) P

/-- The empty step sequence is a valid DRUP-T proof from any clause list `F`. -/
@[simp]
lemma validDRUPT_nil (F : List (Finset (Literal k))) : ValidDRUPT F [] := trivial

/-- Step rule for `ValidDRUPT` on `DRATTStep.add C`. -/
@[simp, grind =]
lemma validDRUPT_add (F : List (Finset (Literal k))) (C : Finset (Literal k))
    (P : List (DRATTStep k)) :
    ValidDRUPT F (.add C :: P) ↔ IsRUP F C ∧ ValidDRUPT (C :: F) P := Iff.rfl

/-- Step rule for `ValidDRUPT` on `DRATTStep.del C`. -/
@[simp, grind =]
lemma validDRUPT_del (F : List (Finset (Literal k))) (C : Finset (Literal k))
    (P : List (DRATTStep k)) :
    ValidDRUPT F (.del C :: P) ↔ ValidDRUPT (F.erase C) P := Iff.rfl

/-- Step rule for `ValidDRUPT` on `DRATTStep.trusted C`. -/
@[simp, grind =]
lemma validDRUPT_trusted (F : List (Finset (Literal k))) (C : Finset (Literal k))
    (P : List (DRATTStep k)) :
    ValidDRUPT F (.trusted C :: P) ↔ ValidDRUPT (C :: F) P := Iff.rfl

/-- Validity of a DRAT-T proof `P` (RAT additions, deletions, and trusted additions) starting from
active clause list `F`: every `add C` step satisfies `IsRAT` with respect to the current active
clauses, while `del C` and `trusted C` steps are unrestricted. -/
def ValidDRATT (F : List (Finset (Literal k))) : List (DRATTStep k) → Prop
  | [] => True
  | .add C :: P => IsRAT F C ∧ ValidDRATT (C :: F) P
  | .del C :: P => ValidDRATT (F.erase C) P
  | .trusted C :: P => ValidDRATT (C :: F) P

/-- The empty step sequence is a valid DRAT-T proof from any clause list `F`. -/
@[simp]
lemma validDRATT_nil (F : List (Finset (Literal k))) : ValidDRATT F [] := trivial

/-- Step rule for `ValidDRATT` on `DRATTStep.add C`. -/
@[simp, grind =]
lemma validDRATT_add (F : List (Finset (Literal k))) (C : Finset (Literal k))
    (P : List (DRATTStep k)) :
    ValidDRATT F (.add C :: P) ↔ IsRAT F C ∧ ValidDRATT (C :: F) P := Iff.rfl

/-- Step rule for `ValidDRATT` on `DRATTStep.del C`. -/
@[simp, grind =]
lemma validDRATT_del (F : List (Finset (Literal k))) (C : Finset (Literal k))
    (P : List (DRATTStep k)) :
    ValidDRATT F (.del C :: P) ↔ ValidDRATT (F.erase C) P := Iff.rfl

/-- Step rule for `ValidDRATT` on `DRATTStep.trusted C`. -/
@[simp, grind =]
lemma validDRATT_trusted (F : List (Finset (Literal k))) (C : Finset (Literal k))
    (P : List (DRATTStep k)) :
    ValidDRATT F (.trusted C :: P) ↔ ValidDRATT (C :: F) P := Iff.rfl

/-- Every valid DRAT proof is a valid DRAT-T proof with `trustedClauses P = []`. -/
theorem ValidDRAT.validDRATT {F : List (Finset (Literal k))} {P : List (DRATTStep k)}
    (hP : ValidDRAT F P) : ValidDRATT F P := by
  induction P generalizing F with
  | nil => trivial
  | cons s P ih =>
    cases s with
    | add C => exact ⟨hP.1, ih hP.2⟩
    | del C => exact ih hP
    | trusted _ => exact hP.elim

/-- Every valid DRAT proof introduces no trusted clauses. -/
theorem ValidDRAT.trustedClauses_eq_nil {F : List (Finset (Literal k))} {P : List (DRATTStep k)}
    (hP : ValidDRAT F P) : trustedClauses P = [] := by
  induction P generalizing F with
  | nil => rfl
  | cons s P ih =>
    cases s with
    | add _ => exact ih hP.2
    | del _ => exact ih hP
    | trusted _ => exact hP.elim

/-- Every valid DRUP-T proof is also a valid DRAT-T proof. -/
theorem ValidDRUPT.validDRATT {F : List (Finset (Literal k))} {P : List (DRATTStep k)}
    (hP : ValidDRUPT F P) : ValidDRATT F P := by
  induction P generalizing F with
  | nil => trivial
  | cons s P ih =>
    cases s with
    | add C => exact ⟨isRAT_of_isRUP hP.1, ih hP.2⟩
    | del C => exact ih hP
    | trusted C => exact ih hP

/-- Concatenation rule for `ValidDRATT`. -/
@[simp]
theorem validDRATT_append (F : List (Finset (Literal k))) (P₁ P₂ : List (DRATTStep k)) :
    ValidDRATT F (P₁ ++ P₂) ↔ ValidDRATT F P₁ ∧ ValidDRATT (applyDRATT F P₁) P₂ := by
  induction P₁ generalizing F with
  | nil => simp
  | cons s P₁ ih =>
    cases s <;> simp [ih, and_assoc]

/-- Prefixing any valid DRAT proof `P'` after a block `T.map DRATTStep.trusted` of initial trusted
clauses yields a valid DRAT-T proof from `F`. -/
theorem validDRATT_of_initial {F T : List (Finset (Literal k))} {P' : List (DRATTStep k)}
    (hDRAT : ValidDRAT (applyDRATT F (T.map DRATTStep.trusted)) P') :
    ValidDRATT F (T.map DRATTStep.trusted ++ P') := by
  rw [validDRATT_append]
  refine ⟨?_, hDRAT.validDRATT⟩
  clear hDRAT
  induction T generalizing F with
  | nil => trivial
  | cons _ _ ih => exact ih

/-- Equisatisfiability preservation for `ValidDRAT`: if `ValidDRAT F P` holds and `F` is
satisfiable, then `applyDRATT F P` is satisfiable. -/
theorem ValidDRAT.preserves_satisfiable {F : List (Finset (Literal k))}
    {P : List (DRATTStep k)} (hP : ValidDRAT F P) :
    (∃ x : Fin k → Bool, SatisfiesCNF F x) →
      ∃ x' : Fin k → Bool, SatisfiesCNF (applyDRATT F P) x' := by
  induction P generalizing F with
  | nil => exact id
  | cons s P ih =>
    cases s with
    | add C => exact fun hsat ↦ ih hP.2 (hP.1.preserves_satisfiable hsat)
    | del C => exact fun ⟨x, hx⟩ ↦ ih hP ⟨x, satisfiesCNF_erase hx C⟩
    | trusted _ => exact hP.elim

/-- Refutation soundness of `ValidDRAT`: if a valid DRAT proof `P` from `F` produces an active
clause list containing the empty clause `∅`, then `F` is unsatisfiable. -/
theorem ValidDRAT.unsat_of_empty_mem {F : List (Finset (Literal k))}
    {P : List (DRATTStep k)} (hP : ValidDRAT F P) (hempty : ∅ ∈ applyDRATT F P) :
    IsCNFUnsatisfiable F :=
  fun hsat ↦ isCNFUnsatisfiable_of_empty_mem hempty (hP.preserves_satisfiable hsat)

/-- Assignment-preserving soundness of `ValidDRUPT`: any assignment `x` satisfying both `F` and
all `trustedClauses P` satisfies the resulting active clause list `applyDRATT F P`. -/
theorem ValidDRUPT.preserves_satisfies_append_trusted {F : List (Finset (Literal k))}
    {P : List (DRATTStep k)} {x : Fin k → Bool} (hP : ValidDRUPT F P)
    (hx : SatisfiesCNF (F ++ trustedClauses P) x) :
    SatisfiesCNF (applyDRATT F P) x := by
  induction P generalizing F with
  | nil => simpa using hx
  | cons s P ih =>
    rw [satisfiesCNF_append] at hx
    rcases hx with ⟨hxF, hxT⟩
    cases s with
    | add C =>
      exact ih hP.2 ((satisfiesCNF_append (C :: F) (trustedClauses P) x).mpr
        ⟨hP.1.satisfiesCNF_cons hxF, hxT⟩)
    | del C =>
      exact ih hP ((satisfiesCNF_append (F.erase C) (trustedClauses P) x).mpr
        ⟨satisfiesCNF_erase hxF C, hxT⟩)
    | trusted C =>
      rw [trustedClauses_trusted, satisfiesCNF_cons] at hxT
      exact ih hP ((satisfiesCNF_append (C :: F) (trustedClauses P) x).mpr
        ⟨(satisfiesCNF_cons C F x).mpr ⟨hxT.1, hxF⟩, hxT.2⟩)

/-- Refutation soundness of `ValidDRUPT`: if `ValidDRUPT F P` derives `∅ ∈ applyDRATT F P`, then
`F ++ trustedClauses P` is unsatisfiable. -/
theorem ValidDRUPT.unsat_append_trusted_of_empty_mem {F : List (Finset (Literal k))}
    {P : List (DRATTStep k)} (hP : ValidDRUPT F P) (hempty : ∅ ∈ applyDRATT F P) :
    IsCNFUnsatisfiable (F ++ trustedClauses P) :=
  fun ⟨x, hx⟩ ↦ isCNFUnsatisfiable_of_empty_mem hempty
    ⟨x, hP.preserves_satisfies_append_trusted hx⟩

/-- Exhaustive solution enumeration via `ValidDRUPT`: if `ValidDRUPT F P` derives `∅` and every
model `x` of `F` falsifying any trusted blocking clause `C ∈ trustedClauses P` belongs to a target
set `S`, then every model `x` of `F` belongs to `S`. -/
theorem ValidDRUPT.exhaustive_enumeration {F : List (Finset (Literal k))}
    {P : List (DRATTStep k)} {S : Set (Fin k → Bool)} (hP : ValidDRUPT F P)
    (hempty : ∅ ∈ applyDRATT F P)
    (hblock : ∀ C ∈ trustedClauses P, ∀ x, SatisfiesCNF F x → evalClause C x = false → x ∈ S) :
    ∀ x : Fin k → Bool, SatisfiesCNF F x → x ∈ S := by
  intro x hxF
  have hnotT : ¬ SatisfiesCNF (trustedClauses P) x := fun hxT ↦
    hP.unsat_append_trusted_of_empty_mem hempty
      ⟨x, (satisfiesCNF_append F (trustedClauses P) x).mpr ⟨hxF, hxT⟩⟩
  rw [satisfiesCNF_iff] at hnotT
  push Not at hnotT
  obtain ⟨C, hC, hne⟩ := hnotT
  exact hblock C hC x hxF (Bool.eq_false_iff.mpr hne)

/-- Initial-trusted soundness for DRAT-T: if `P = T.map DRATTStep.trusted ++ P'` consists of an
initial block of trusted additions followed by a standard DRAT proof `P'` deriving `∅`, then
`F ++ T` is unsatisfiable. -/
theorem ValidDRATT.unsat_append_trusted_of_initial {F T : List (Finset (Literal k))}
    {P P' : List (DRATTStep k)} (hP : P = T.map DRATTStep.trusted ++ P')
    (hDRAT : ValidDRAT (applyDRATT F (T.map DRATTStep.trusted)) P')
    (hempty : ∅ ∈ applyDRATT F P) :
    IsCNFUnsatisfiable (F ++ T) := by
  rw [hP, applyDRATT_append] at hempty
  have hunsat := hDRAT.unsat_of_empty_mem hempty
  rintro ⟨x, hx⟩
  exact hunsat ⟨x, (satisfiesCNF_applyDRATT_map_trusted F T x).mpr hx⟩

/-- Initial-trusted exhaustive solution enumeration for DRAT-T: if
`P = T.map DRATTStep.trusted ++ P'` adds all trusted blocking clauses `T` before a valid DRAT
suffix `P'` deriving `∅`, and every model of `F` falsifying a clause in `T` lies in `S`, then
every model of `F` lies in `S`. -/
theorem ValidDRATT.exhaustive_enumeration_of_initial {F T : List (Finset (Literal k))}
    {P P' : List (DRATTStep k)} {S : Set (Fin k → Bool)}
    (hP : P = T.map DRATTStep.trusted ++ P')
    (hDRAT : ValidDRAT (applyDRATT F (T.map DRATTStep.trusted)) P')
    (hempty : ∅ ∈ applyDRATT F P)
    (hblock : ∀ C ∈ T, ∀ x, SatisfiesCNF F x → evalClause C x = false → x ∈ S) :
    ∀ x : Fin k → Bool, SatisfiesCNF F x → x ∈ S := by
  intro x hxF
  have hunsat := ValidDRATT.unsat_append_trusted_of_initial hP hDRAT hempty
  have hnotT : ¬ SatisfiesCNF T x := fun hxT ↦
    hunsat ⟨x, (satisfiesCNF_append F T x).mpr ⟨hxF, hxT⟩⟩
  rw [satisfiesCNF_iff] at hnotT
  push Not at hnotT
  obtain ⟨C, hC, hne⟩ := hnotT
  exact hblock C hC x hxF (Bool.eq_false_iff.mpr hne)

end DRATAndDRATT

/-! ### Non-vacuity, separation, and sharpness witnesses -/

section Witnesses

private lemma isRUP_empty_of_complementary_units {k : ℕ} {F : List (Finset (Literal k))}
    (l : Literal k) (hpos : {l} ∈ F) (hneg : {l.negate} ∈ F) :
    IsRUP F ∅ := by
  rw [isRUP_iff]
  have h₁ : UnitDerives ({D | D ∈ F} ∪ {D | ∃ m ∈ (∅ : Finset (Literal k)), D = {m.negate}})
      {l} := .mem (Or.inl hpos)
  have h₂ : UnitDerives ({D | D ∈ F} ∪ {D | ∃ m ∈ (∅ : Finset (Literal k)), D = {m.negate}})
      {l.negate} := .mem (Or.inl hneg)
  simpa using UnitDerives.unit_resolve h₁ h₂ (Finset.mem_singleton_self l.negate)

/-- Strict separation of `IsRAT` from `IsRUP` on `Fin 2`: relative to `F = [{mk 1 true}]`, the
pure-literal unit clause `C = {mk 0 true}` satisfies `IsRAT F C` but not `IsRUP F C`. -/
theorem isRAT_and_not_isRUP_pure_finTwo :
    let F : List (Finset (Literal 2)) := [{Literal.mk 1 true}]
    let C : Finset (Literal 2) := {Literal.mk 0 true}
    IsRAT F C ∧ ¬ IsRUP F C := by
  dsimp only
  refine ⟨isRAT_of_pure (Finset.mem_singleton_self _) ?_, fun hRUP ↦ ?_⟩
  · intro D hD hmem
    simp only [List.mem_singleton] at hD
    subst hD
    simp only [Finset.mem_singleton, Literal.negate_def, Literal.ext_iff] at hmem
    exact Fin.zero_ne_one hmem.1
  · let x : Fin 2 → Bool := fun i ↦ i == 1
    have hx : SatisfiesCNF [{Literal.mk 1 true}] x := by
      rw [satisfiesCNF_cons]
      exact ⟨evalClause_eq_true_iff.mpr ⟨Literal.mk 1 true, Finset.mem_singleton_self _, rfl⟩,
        satisfiesCNF_nil x⟩
    have hCx := hRUP.entails x hx
    rw [evalClause_eq_true_iff] at hCx
    obtain ⟨l, hl, hleval⟩ := hCx
    rw [Finset.mem_singleton] at hl
    subst hl
    exact Bool.noConfusion hleval

/-- Existential witness on `Fin 2` separating `IsRAT` from `IsRUP` on a satisfiable CNF formula. -/
theorem exists_isRAT_and_not_isRUP_finTwo :
    ∃ (F : List (Finset (Literal 2))) (C : Finset (Literal 2)),
      IsCNFSatisfiable F ∧ IsRAT F C ∧ ¬ IsRUP F C :=
  ⟨[{Literal.mk 1 true}], {Literal.mk 0 true},
    ⟨fun _ ↦ true, by simp [evalClause_eq_true_iff]⟩,
    isRAT_and_not_isRUP_pure_finTwo.1, isRAT_and_not_isRUP_pure_finTwo.2⟩

/-- Concrete `ValidDRAT` refutation on `Fin 1` of the contradictory unit pair
`[{mk 0 true}, {mk 0 false}]`, deriving `∅` in one `add ∅` step and certifying unsatisfiability. -/
theorem validDRAT_and_unsat_contradictory_finOne :
    let F : List (Finset (Literal 1)) := [{Literal.mk 0 true}, {Literal.mk 0 false}]
    let P : List (DRATTStep 1) := [.add ∅]
    ValidDRAT F P ∧ ∅ ∈ applyDRATT F P ∧ IsCNFUnsatisfiable F := by
  dsimp only
  have hRUP : IsRUP [{Literal.mk (0 : Fin 1) true}, {Literal.mk 0 false}] ∅ :=
    isRUP_empty_of_complementary_units (Literal.mk (0 : Fin 1) true)
      (by simp) (by simp [Literal.negate_def])
  have hValid : ValidDRAT [{Literal.mk (0 : Fin 1) true}, {Literal.mk 0 false}] [.add ∅] :=
    ⟨isRAT_of_isRUP hRUP, trivial⟩
  have hempty : ∅ ∈ applyDRATT [{Literal.mk (0 : Fin 1) true}, {Literal.mk 0 false}] [.add ∅] := by
    simp
  exact ⟨hValid, hempty, hValid.unsat_of_empty_mem hempty⟩

/-- Concrete `ValidDRUPT` exhaustive enumeration witness on `Fin 1`: starting from `F = []`,
blocking both assignments via `.trusted {mk 0 true}` and `.trusted {mk 0 false}` and deriving `∅`
certifies via `ValidDRUPT.exhaustive_enumeration` that every `x : Fin 1 → Bool` equals either
`fun _ ↦ false` or `fun _ ↦ true`. -/
theorem validDRUPT_exhaustive_enumeration_finOne :
    let P : List (DRATTStep 1) :=
      [.trusted {Literal.mk 0 true}, .trusted {Literal.mk 0 false}, .add ∅]
    let S : Set (Fin 1 → Bool) := {fun _ ↦ false, fun _ ↦ true}
    ValidDRUPT [] P ∧ ∅ ∈ applyDRATT [] P ∧ ∀ x : Fin 1 → Bool, x ∈ S := by
  dsimp only
  let P : List (DRATTStep 1) :=
    [.trusted {Literal.mk 0 true}, .trusted {Literal.mk 0 false}, .add ∅]
  let S : Set (Fin 1 → Bool) := {fun _ ↦ false, fun _ ↦ true}
  have hRUP : IsRUP [{Literal.mk (0 : Fin 1) false}, {Literal.mk 0 true}] ∅ :=
    isRUP_empty_of_complementary_units (Literal.mk (0 : Fin 1) true)
      (by simp) (by simp [Literal.negate_def])
  have hValid : ValidDRUPT [] P := by
    simp only [P, validDRUPT_trusted, validDRUPT_add, validDRUPT_nil, and_true]
    exact hRUP
  have hempty : ∅ ∈ applyDRATT [] P := by simp [P]
  refine ⟨hValid, hempty, fun x ↦ hValid.exhaustive_enumeration hempty ?_ x (satisfiesCNF_nil x)⟩
  intro C hC y _ hfalse
  simp only [P, trustedClauses_trusted, trustedClauses_add, trustedClauses_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · have hy0 : y 0 = false := by
      have h := evalClause_eq_false_iff.mp hfalse
        (Literal.mk (0 : Fin 1) true) (Finset.mem_singleton_self _)
      simpa using h
    exact Or.inl (funext fun i ↦ Subsingleton.elim i 0 ▸ hy0)
  · have hy0 : y 0 = true := by
      have h := evalClause_eq_false_iff.mp hfalse
        (Literal.mk (0 : Fin 1) false) (Finset.mem_singleton_self _)
      simpa using h
    exact Or.inr (funext fun i ↦ Subsingleton.elim i 0 ▸ hy0)

/-- Sharpness counterexample for `ValidDRATT` on `Fin 1`: when an `IsRAT` step `.add {mk 0 true}`
precedes `.trusted {mk 0 false}` starting from `F = []`, the certificate
`P = [.add {mk 0 true}, .trusted {mk 0 false}, .add ∅]` satisfies `ValidDRATT [] P` and derives
`∅`, yet `[] ++ trustedClauses P` remains satisfiable (at `fun _ ↦ false`), demonstrating that
either `ValidDRUPT` or initial placement of trusted clauses is essential for soundness of
trusted-clause refutation and exhaustive enumeration. -/
theorem validDRATT_sharpness_trusted_after_rat_finOne :
    let P : List (DRATTStep 1) :=
      [.add {Literal.mk 0 true}, .trusted {Literal.mk 0 false}, .add ∅]
    ValidDRATT [] P ∧ ∅ ∈ applyDRATT [] P ∧ IsCNFSatisfiable ([] ++ trustedClauses P) := by
  dsimp only
  have hRAT₁ : IsRAT ([] : List (Finset (Literal 1))) {Literal.mk 0 true} :=
    isRAT_of_pure (Finset.mem_singleton_self _) (fun _ h ↦ nomatch h)
  have hRUP₂ : IsRUP [{Literal.mk (0 : Fin 1) false}, {Literal.mk 0 true}] ∅ :=
    isRUP_empty_of_complementary_units (Literal.mk (0 : Fin 1) true)
      (by simp) (by simp [Literal.negate_def])
  refine ⟨⟨hRAT₁, isRAT_of_isRUP hRUP₂, trivial⟩, by simp, ⟨fun _ ↦ false, ?_⟩⟩
  simp [evalClause_eq_true_iff]

end Witnesses

end PropositionalLogic
