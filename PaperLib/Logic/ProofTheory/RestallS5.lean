module

public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
# Restall's Hypersequent Calculus for Classical Propositional Modal Logic $\mathbf{S5}$

This module formalizes Greg Restall's hypersequent calculus for classical propositional modal
logic $\mathbf{S5}$ over a universe-polymorphic atom type `P : Type u`: syntax, $\mathbf{S5}$
Kripke semantics, computable finite-world evaluation, Restall's cut-free and cut-enabled calculi,
derived structural rules, soundness, cut-free completeness via finite subset-maximal unprovable
hypersequents, semantic cut admissibility, universe invariance, and computable decidability.

## References

* Greg Restall (2007), Proofnets for S5: Sequents and Circuits for Modal Logic, in Logic
  Colloquium 2005 (Lecture Notes in Logic 28, pp. 151-172), Cambridge University Press — primary
  source for Restall's S5 hypersequent calculus, omitted from module docstring and blank in
  annotations JSONL.
* Arnon Avron (1996), The method of hypersequents in the proof theory of propositional
  non-classical logics, in Logic: From Foundations to Applications (pp. 1-32), Oxford University
  Press — standard foundational reference for hypersequent calculi.
* Yaroslav Petrukhin, *Essence and accident modalities meet Belnapian truth values*,
  arXiv:2610.08323 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace RestallS5

universe u w

/-! ### Modal Syntax, Kripke Semantics, Subformulas, and Sequents -/

/-- Formulas of classical propositional modal logic over atom type `P`. -/
inductive Formula (P : Type u) : Type u
  /-- Atomic proposition `p`. -/
  | var (p : P) : Formula P
  /-- Classical negation `¬ A`. -/
  | non (A : Formula P) : Formula P
  /-- Conjunction `A ∧ B`. -/
  | and (A B : Formula P) : Formula P
  /-- Disjunction `A ∨ B`. -/
  | or (A B : Formula P) : Formula P
  /-- Material implication `A → B`. -/
  | imp (A B : Formula P) : Formula P
  /-- Necessity `□ A`. -/
  | box (A : Formula P) : Formula P
  /-- Possibility `◇ A`. -/
  | dia (A : Formula P) : Formula P
  deriving DecidableEq

namespace Formula

section Syntax

variable {P : Type u}

/-- Inhabited instance using `default` atom. -/
instance [Inhabited P] : Inhabited (Formula P) := ⟨.var default⟩

/-- Nontriviality of formulas whenever `P` is nonempty. -/
instance [Nonempty P] : Nontrivial (Formula P) :=
  let ⟨p⟩ := ‹Nonempty P›; ⟨⟨.var p, .non (.var p), by rintro ⟨⟩⟩⟩

/-- Total Boolean evaluation in an $\mathbf{S5}$ universal model `(W, val)` at `w : W`. -/
noncomputable def eval {W : Type w} (val : P → W → Bool) (w : W) : Formula P → Bool
  | .var p => val p w
  | .non A => !A.eval val w
  | .and A B => A.eval val w && B.eval val w
  | .or A B => A.eval val w || B.eval val w
  | .imp A B => !A.eval val w || B.eval val w
  | .box A => by classical exact decide (∀ y : W, A.eval val y = true)
  | .dia A => by classical exact decide (∃ y : W, A.eval val y = true)

section Eval

variable {W : Type w} (val : P → W → Bool) (w : W)

lemma eval_def (A : Formula P) :
    A.eval val w = match A with
      | .var p => val p w | .non B => !B.eval val w
      | .and B C => B.eval val w && C.eval val w
      | .or B C => B.eval val w || C.eval val w
      | .imp B C => !B.eval val w || C.eval val w
      | .box B => by classical exact decide (∀ y : W, B.eval val y = true)
      | .dia B => by classical exact decide (∃ y : W, B.eval val y = true) := by cases A <;> rfl

@[simp, grind =] theorem eval_var (p : P) : (var p).eval val w = val p w := by rfl

@[simp, grind =] theorem eval_non (A : Formula P) : (non A).eval val w = !A.eval val w := by rfl

@[simp, grind =] theorem eval_and (A B : Formula P) :
    (and A B).eval val w = (A.eval val w && B.eval val w) := by rfl

@[simp, grind =] theorem eval_or (A B : Formula P) :
    (or A B).eval val w = (A.eval val w || B.eval val w) := by rfl

@[simp, grind =] theorem eval_imp (A B : Formula P) :
    (imp A B).eval val w = (!A.eval val w || B.eval val w) := by rfl

@[simp, grind =] theorem eval_box_eq_true (A : Formula P) :
    (box A).eval val w = true ↔ ∀ y : W, A.eval val y = true := by rw [eval_def]; simp

@[simp, grind =] theorem eval_dia_eq_true (A : Formula P) :
    (dia A).eval val w = true ↔ ∃ y : W, A.eval val y = true := by rw [eval_def]; simp

theorem eval_box_eq_false (A : Formula P) :
    (box A).eval val w = false ↔ ∃ y : W, A.eval val y = false := by
  rw [Bool.eq_false_iff, ne_eq, eval_box_eq_true]; push Not
  exact exists_congr fun _ ↦ Bool.eq_false_iff.symm

theorem eval_dia_eq_false (A : Formula P) :
    (dia A).eval val w = false ↔ ∀ y : W, A.eval val y = false := by
  rw [Bool.eq_false_iff, ne_eq, eval_dia_eq_true]; push Not
  exact forall_congr' fun _ ↦ Bool.eq_false_iff.symm

end Eval

/-- Computable modal evaluation over an explicit list `worlds` of world labels. -/
def evalMem {U : Type*} (mem : P → U → Bool) (worlds : List U) (u : U) : Formula P → Bool
  | .var p => mem p u | .non A => !A.evalMem mem worlds u
  | .and A B => A.evalMem mem worlds u && B.evalMem mem worlds u
  | .or A B => A.evalMem mem worlds u || B.evalMem mem worlds u
  | .imp A B => !A.evalMem mem worlds u || B.evalMem mem worlds u
  | .box A => worlds.all fun y ↦ A.evalMem mem worlds y
  | .dia A => worlds.any fun y ↦ A.evalMem mem worlds y

lemma evalMem_def {U : Type*} (mem : P → U → Bool) (worlds : List U) (u : U) (A : Formula P) :
    A.evalMem mem worlds u = match A with
      | .var p => mem p u | .non B => !B.evalMem mem worlds u
      | .and B C => B.evalMem mem worlds u && C.evalMem mem worlds u
      | .or B C => B.evalMem mem worlds u || C.evalMem mem worlds u
      | .imp B C => !B.evalMem mem worlds u || C.evalMem mem worlds u
      | .box B => worlds.all fun y ↦ B.evalMem mem worlds y
      | .dia B => worlds.any fun y ↦ B.evalMem mem worlds y := by cases A <;> rfl

/-- Computable list-based evaluation agrees with `Formula.eval` on `{u // u ∈ worlds}`. -/
theorem evalMem_eq_eval {U : Type*} (mem : P → U → Bool) (worlds : List U)
    (w : {u : U // u ∈ worlds}) (A : Formula P) :
    A.evalMem mem worlds w.val = A.eval (fun p (y : {u : U // u ∈ worlds}) ↦ mem p y.val) w := by
  induction A generalizing w with
  | var p => rfl
  | non A ih => simp [evalMem, ih w]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB => simp [evalMem, ihA w, ihB w]
  | box A ih =>
    apply Bool.eq_iff_iff.mpr; simp only [evalMem, List.all_eq_true, eval_box_eq_true]
    exact ⟨fun h y ↦ (ih y).symm.trans (h y.val y.property), fun h y hy ↦ (ih ⟨y, hy⟩).trans (h ⟨y,
      hy⟩)⟩
  | dia A ih =>
    apply Bool.eq_iff_iff.mpr; simp only [evalMem, List.any_eq_true, eval_dia_eq_true]
    exact ⟨fun ⟨y, hy, he⟩ ↦ ⟨⟨y, hy⟩, (ih ⟨y, hy⟩).symm.trans he⟩,
      fun ⟨y, he⟩ ↦ ⟨y.val, y.property, (ih y).trans he⟩⟩

section SubformulasAndVars

variable [DecidableEq P]

/-- Finite set of syntactic subformulas of `A : Formula P`. -/
def subformulas : Formula P → Finset (Formula P)
  | .var p => {.var p}
  | .non A => insert (.non A) A.subformulas
  | .and A B => insert (.and A B) (A.subformulas ∪ B.subformulas)
  | .or A B => insert (.or A B) (A.subformulas ∪ B.subformulas)
  | .imp A B => insert (.imp A B) (A.subformulas ∪ B.subformulas)
  | .box A => insert (.box A) A.subformulas
  | .dia A => insert (.dia A) A.subformulas

@[simp] theorem subformulas_var (p : P) : (var p).subformulas = {.var p} := by rfl

@[simp] theorem subformulas_non (A : Formula P) :
    (non A).subformulas = insert (.non A) A.subformulas := by rfl

@[simp] theorem subformulas_and (A B : Formula P) :
    (and A B).subformulas = insert (.and A B) (A.subformulas ∪ B.subformulas) := by rfl

@[simp] theorem subformulas_or (A B : Formula P) :
    (or A B).subformulas = insert (.or A B) (A.subformulas ∪ B.subformulas) := by rfl

@[simp] theorem subformulas_imp (A B : Formula P) :
    (imp A B).subformulas = insert (.imp A B) (A.subformulas ∪ B.subformulas) := by rfl

@[simp] theorem subformulas_box (A : Formula P) :
    (box A).subformulas = insert (.box A) A.subformulas := by rfl

@[simp] theorem subformulas_dia (A : Formula P) :
    (dia A).subformulas = insert (.dia A) A.subformulas := by rfl

@[simp] theorem self_mem_subformulas (A : Formula P) : A ∈ A.subformulas := by cases A <;> simp

/-- Subformula closure is transitive across subformulas. -/
theorem subformulas_subset_of_mem {A B : Formula P} (h : A ∈ B.subformulas) :
    A.subformulas ⊆ B.subformulas := by
  induction B with
  | var p => simp only [subformulas_var, Finset.mem_singleton] at h; exact h ▸ Finset.Subset.rfl
  | non B ih | box B ih | dia B ih =>
    simp only [subformulas_non, subformulas_box, subformulas_dia, Finset.mem_insert] at h ⊢
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | and B C ihB ihC | or B C ihB ihC | imp B C ihB ihC =>
    simp only [subformulas_and, subformulas_or, subformulas_imp, Finset.mem_insert,
      Finset.mem_union] at h ⊢
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ihB h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihC h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- Finite set of propositional variables occurring in `A : Formula P`. -/
def vars : Formula P → Finset P
  | .var p => {p} | .non A | .box A | .dia A => A.vars
  | .and A B | .or A B | .imp A B => A.vars ∪ B.vars

@[simp, grind =] theorem vars_var (p : P) : (var p).vars = {p} := by rfl

@[simp, grind =] theorem vars_non (A : Formula P) : (non A).vars = A.vars := by rfl

@[simp, grind =] theorem vars_and (A B : Formula P) : (and A B).vars = A.vars ∪ B.vars := by rfl

@[simp, grind =] theorem vars_or (A B : Formula P) : (or A B).vars = A.vars ∪ B.vars := by rfl

@[simp, grind =] theorem vars_imp (A B : Formula P) : (imp A B).vars = A.vars ∪ B.vars := by rfl

@[simp, grind =] theorem vars_box (A : Formula P) : (box A).vars = A.vars := by rfl

@[simp, grind =] theorem vars_dia (A : Formula P) : (dia A).vars = A.vars := by rfl

end SubformulasAndVars
end Syntax
end Formula

/-- Two-sided multiset sequent `ant ⇒ suc`. -/
@[ext] structure Sequent (F : Type u) : Type u where
  /-- Antecedent multiset of formulas. -/
  ant : Multiset F
  /-- Succedent multiset of formulas. -/
  suc : Multiset F
  deriving DecidableEq

/-- Empty sequent inhabited instance. -/
instance {F : Type u} : Inhabited (Sequent F) := ⟨⟨0, 0⟩⟩

/-- Hypersequent: a finite multiset of two-sided sequents. -/
abbrev Hypersequent (F : Type u) : Type u := Multiset (Sequent F)

section HypersequentClosures

variable {P : Type u} [DecidableEq P]

/-- Finite set of all subformulas occurring in `H : Hypersequent (Formula P)`. -/
def Hypersequent.subformulas (H : Hypersequent (Formula P)) : Finset (Formula P) :=
  H.toFinset.biUnion fun S ↦
    S.ant.toFinset.biUnion Formula.subformulas ∪ S.suc.toFinset.biUnion Formula.subformulas

/-- Every antecedent formula of a sequent in `H` lies in `H.subformulas`. -/
theorem Hypersequent.mem_subformulas_of_ant {H : Hypersequent (Formula P)}
    {S : Sequent (Formula P)} {A : Formula P} (hS : S ∈ H) (hA : A ∈ S.ant) :
    A ∈ H.subformulas :=
  Finset.mem_biUnion.mpr ⟨S, Multiset.mem_toFinset.mpr hS, Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨A, Multiset.mem_toFinset.mpr hA, A.self_mem_subformulas⟩)⟩

/-- Every succedent formula of a sequent in `H` lies in `H.subformulas`. -/
theorem Hypersequent.mem_subformulas_of_suc {H : Hypersequent (Formula P)}
    {S : Sequent (Formula P)} {A : Formula P} (hS : S ∈ H) (hA : A ∈ S.suc) :
    A ∈ H.subformulas :=
  Finset.mem_biUnion.mpr ⟨S, Multiset.mem_toFinset.mpr hS, Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨A, Multiset.mem_toFinset.mpr hA, A.self_mem_subformulas⟩)⟩

/-- Finite set of propositional variables occurring in `H : Hypersequent (Formula P)`. -/
def Hypersequent.vars (H : Hypersequent (Formula P)) : Finset P :=
  H.toFinset.biUnion fun S ↦
    S.ant.toFinset.biUnion Formula.vars ∪ S.suc.toFinset.biUnion Formula.vars

/-- Variable support of any antecedent formula in `H` is contained in `H.vars`. -/
theorem Hypersequent.vars_subset_of_ant {H : Hypersequent (Formula P)}
    {S : Sequent (Formula P)} {A : Formula P} (hS : S ∈ H) (hA : A ∈ S.ant) :
    A.vars ⊆ H.vars := fun _ hp ↦
  Finset.mem_biUnion.mpr ⟨S, Multiset.mem_toFinset.mpr hS, Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨A, Multiset.mem_toFinset.mpr hA, hp⟩)⟩

/-- Variable support of any succedent formula in `H` is contained in `H.vars`. -/
theorem Hypersequent.vars_subset_of_suc {H : Hypersequent (Formula P)}
    {S : Sequent (Formula P)} {A : Formula P} (hS : S ∈ H) (hA : A ∈ S.suc) :
    A.vars ⊆ H.vars := fun _ hp ↦
  Finset.mem_biUnion.mpr ⟨S, Multiset.mem_toFinset.mpr hS, Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨A, Multiset.mem_toFinset.mpr hA, hp⟩)⟩

end HypersequentClosures

section Semantics

variable {P : Type u}

/-- Local satisfaction of a sequent `S` at world `w` in `(W, val)`. -/
def Sequent.HoldsAt {W : Type w} (val : P → W → Bool) (w : W) (S : Sequent (Formula P)) :
    Prop := (∀ A ∈ S.ant, A.eval val w = true) → ∃ B ∈ S.suc, B.eval val w = true

lemma Sequent.holdsAt_def {W : Type w} (val : P → W → Bool) (w : W) (S : Sequent (Formula P)) :
    S.HoldsAt val w =
      ((∀ A ∈ S.ant, A.eval val w = true) → ∃ B ∈ S.suc, B.eval val w = true) := by rfl

theorem Sequent.holdsAt_iff {W : Type w} {val : P → W → Bool} {w : W}
    {S : Sequent (Formula P)} : S.HoldsAt val w ↔
      ((∀ A ∈ S.ant, A.eval val w = true) → ∃ B ∈ S.suc, B.eval val w = true) := by rfl

/-- Global satisfaction of a sequent `S` across all worlds of `(W, val)`. -/
def Sequent.HoldsIn {W : Type w} (val : P → W → Bool) (S : Sequent (Formula P)) : Prop :=
  ∀ w : W, S.HoldsAt val w

theorem Sequent.holdsIn_iff {W : Type w} {val : P → W → Bool}
    {S : Sequent (Formula P)} : S.HoldsIn val ↔ ∀ w : W, S.HoldsAt val w := by rfl

/-- Disjunctive satisfaction of a hypersequent `H` in `(W, val)`. -/
def Hypersequent.HoldsIn {W : Type w} (val : P → W → Bool) (H : Hypersequent (Formula P)) :
    Prop := ∃ S ∈ H, S.HoldsIn val

theorem Hypersequent.holdsIn_iff {W : Type w} {val : P → W → Bool}
    {H : Hypersequent (Formula P)} : H.HoldsIn val ↔ ∃ S ∈ H, S.HoldsIn val := by rfl

/-- Universal $\mathbf{S5}$ validity of `H` across all nonempty world types in universe `u`. -/
def Hypersequent.Valid (H : Hypersequent (Formula P)) : Prop :=
  ∀ (W : Type u) [Nonempty W] (val : P → W → Bool), H.HoldsIn val

theorem Hypersequent.valid_iff {H : Hypersequent (Formula P)} :
    H.Valid ↔ ∀ (W : Type u) [Nonempty W] (val : P → W → Bool), H.HoldsIn val := by rfl

/-- Universal $\mathbf{S5}$ validity of a formula `A`. -/
def Formula.Valid (A : Formula P) : Prop :=
  Hypersequent.Valid ({⟨0, {A}⟩} : Hypersequent (Formula P))

lemma Formula.valid_def (A : Formula P) :
    A.Valid = Hypersequent.Valid ({⟨0, {A}⟩} : Hypersequent (Formula P)) := by rfl

/-- Formula validity holds iff `A` evaluates to `true` everywhere in every nonempty model. -/
theorem Formula.valid_iff (A : Formula P) : A.Valid ↔
    ∀ (W : Type u) [Nonempty W] (val : P → W → Bool) (w : W), A.eval val w = true := by
  simp [Formula.Valid, Hypersequent.Valid, Hypersequent.holdsIn_iff,
    Sequent.holdsIn_iff, Sequent.holdsAt_iff]

/-- Sequent entailment `Γ ⇒ Δ` in $\mathbf{S5}$. -/
def Formula.Entails (Γ Δ : Multiset (Formula P)) : Prop :=
  Hypersequent.Valid ({⟨Γ, Δ⟩} : Hypersequent (Formula P))

lemma Formula.entails_def (Γ Δ : Multiset (Formula P)) :
    Formula.Entails Γ Δ = Hypersequent.Valid ({⟨Γ, Δ⟩} : Hypersequent (Formula P)) := by rfl

theorem Formula.entails_iff (Γ Δ : Multiset (Formula P)) :
    Formula.Entails Γ Δ ↔ Hypersequent.Valid ({⟨Γ, Δ⟩} : Hypersequent (Formula P)) := by rfl

/-- Any valid hypersequent is nonempty. -/
theorem Hypersequent.ne_zero_of_valid {H : Hypersequent (Formula P)} (h : H.Valid) : H ≠ 0 := by
  intro h0; subst h0
  obtain ⟨S, hS, _⟩ := h (ULift.{u} Unit) (fun _ _ ↦ false)
  exact Multiset.notMem_zero S hS

end Semantics

@[local simp] private lemma holdsIn_singleton_zero_singleton {P : Type u} {W : Type w}
    (val : P → W → Bool) (A : Formula P) :
    Hypersequent.HoldsIn val ({⟨0, {A}⟩} : Hypersequent (Formula P)) ↔
      ∀ w : W, A.eval val w = true := by
  simp [Hypersequent.holdsIn_iff, Sequent.holdsIn_iff, Sequent.holdsAt_iff]

/-! ### Restall's Hypersequent Calculus and Derived Cut-Free Rules -/

/-- Derivation trees in Restall's hypersequent calculus for $\mathbf{S5}$, parametrized by
`withCut : Bool` controlling availability of the cut rule. -/
inductive Deriv {P : Type u} (withCut : Bool) : Hypersequent (Formula P) → Type u
  /-- Atomic identity axiom `p ⇒ p`. -/
  | ax (p : P) : Deriv withCut {⟨{.var p}, {.var p}⟩}
  /-- External weakening `H₁ ⊢ H₁ + H₂`. -/
  | ew {H₁ : Hypersequent (Formula P)} (H₂ : Hypersequent (Formula P)) :
      Deriv withCut H₁ → Deriv withCut (H₁ + H₂)
  /-- Internal left contraction. -/
  | icL (A : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨A ::ₘ A ::ₘ Γ, Δ⟩ ::ₘ H) → Deriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Internal right contraction. -/
  | icR (A : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨Γ, A ::ₘ A ::ₘ Δ⟩ ::ₘ H) → Deriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H)
  /-- Multiplicative cut rule (enabled when `withCut = true`). -/
  | cut (hcut : withCut = true) (A : Formula P) {Γ Δ Θ Λ : Multiset (Formula P)}
      {H G : Hypersequent (Formula P)} :
      Deriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) → Deriv withCut (⟨A ::ₘ Θ, Λ⟩ ::ₘ G) →
      Deriv withCut (⟨Γ + Θ, Δ + Λ⟩ ::ₘ (H + G))
  /-- Sequent merging rule `⟨Γ, Δ⟩ | ⟨Θ, Λ⟩ | H ⊢ ⟨Γ + Θ, Δ + Λ⟩ | H`. -/
  | merge {Γ Δ Θ Λ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨Γ, Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ H) → Deriv withCut (⟨Γ + Θ, Δ + Λ⟩ ::ₘ H)
  /-- Left negation rule. -/
  | nonL (A : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) → Deriv withCut (⟨.non A ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Right negation rule. -/
  | nonR (A : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) → Deriv withCut (⟨Γ, .non A ::ₘ Δ⟩ ::ₘ H)
  /-- Left conjunction rule. -/
  | andL (A B : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨A ::ₘ B ::ₘ Γ, Δ⟩ ::ₘ H) → Deriv withCut (⟨.and A B ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Multiplicative right conjunction rule. -/
  | andR (A B : Formula P) {Γ Δ Θ Λ : Multiset (Formula P)} {H G : Hypersequent (Formula P)} :
      Deriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) → Deriv withCut (⟨Θ, B ::ₘ Λ⟩ ::ₘ G) →
      Deriv withCut (⟨Γ + Θ, .and A B ::ₘ (Δ + Λ)⟩ ::ₘ (H + G))
  /-- Multiplicative left disjunction rule. -/
  | orL (A B : Formula P) {Γ Δ Θ Λ : Multiset (Formula P)} {H G : Hypersequent (Formula P)} :
      Deriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) → Deriv withCut (⟨B ::ₘ Θ, Λ⟩ ::ₘ G) →
      Deriv withCut (⟨.or A B ::ₘ (Γ + Θ), Δ + Λ⟩ ::ₘ (H + G))
  /-- Right disjunction rule. -/
  | orR (A B : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨Γ, A ::ₘ B ::ₘ Δ⟩ ::ₘ H) → Deriv withCut (⟨Γ, .or A B ::ₘ Δ⟩ ::ₘ H)
  /-- Multiplicative left implication rule. -/
  | impL (A B : Formula P) {Γ Δ Θ Λ : Multiset (Formula P)} {H G : Hypersequent (Formula P)} :
      Deriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) → Deriv withCut (⟨B ::ₘ Θ, Λ⟩ ::ₘ G) →
      Deriv withCut (⟨.imp A B ::ₘ (Γ + Θ), Δ + Λ⟩ ::ₘ (H + G))
  /-- Right implication rule. -/
  | impR (A B : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨A ::ₘ Γ, B ::ₘ Δ⟩ ::ₘ H) → Deriv withCut (⟨Γ, .imp A B ::ₘ Δ⟩ ::ₘ H)
  /-- Left necessity rule splitting out `□ A ⇒`. -/
  | boxL (A : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) → Deriv withCut (⟨{.box A}, 0⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ H)
  /-- Right necessity rule on an isolated succedent singleton. -/
  | boxR (A : Formula P) {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨0, {A}⟩ ::ₘ H) → Deriv withCut (⟨0, {.box A}⟩ ::ₘ H)
  /-- Left possibility rule on an isolated antecedent singleton. -/
  | diaL (A : Formula P) {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨{A}, 0⟩ ::ₘ H) → Deriv withCut (⟨{.dia A}, 0⟩ ::ₘ H)
  /-- Right possibility rule splitting out `⇒ ◇ A`. -/
  | diaR (A : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
      Deriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) → Deriv withCut (⟨0, {.dia A}⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ H)

/-- Provability of a hypersequent `H` in Restall's calculus with cut parameter `withCut`. -/
def Proves {P : Type u} (withCut : Bool) (H : Hypersequent (Formula P)) : Prop :=
  Nonempty (Deriv withCut H)

lemma proves_def {P : Type u} (withCut : Bool) (H : Hypersequent (Formula P)) :
    Proves withCut H = Nonempty (Deriv withCut H) := by rfl

theorem proves_iff {P : Type u} {withCut : Bool}
    {H : Hypersequent (Formula P)} : Proves withCut H ↔ Nonempty (Deriv withCut H) := by rfl

namespace Deriv

variable {P : Type u} {w : Bool}

private def cast {H₁ H₂ : Hypersequent (Formula P)} (h : H₁ = H₂) (d : Deriv w H₁) :
    Deriv w H₂ := h ▸ d

/-- Derived cut-free internal left weakening via external weakening and `merge`. -/
def iwL (A : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)}
    (d : Deriv w (⟨Γ, Δ⟩ ::ₘ H)) : Deriv w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) := by
  have d₁ : Deriv w (⟨{A}, 0⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ H) :=
    cast (by rw [Multiset.add_comm, Multiset.singleton_add]) (d.ew {⟨{A}, 0⟩})
  exact cast (by rw [Multiset.singleton_add, Multiset.zero_add]) d₁.merge

/-- Derived cut-free internal right weakening via external weakening and `merge`. -/
def iwR (A : Formula P) {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)}
    (d : Deriv w (⟨Γ, Δ⟩ ::ₘ H)) : Deriv w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) := by
  have d₁ : Deriv w (⟨0, {A}⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ H) :=
    cast (by rw [Multiset.add_comm, Multiset.singleton_add]) (d.ew {⟨0, {A}⟩})
  exact cast (by rw [Multiset.zero_add, Multiset.singleton_add]) d₁.merge

private lemma coe_cons_eq (a : Formula P) (l : List (Formula P)) :
    (↑(a :: l) : Multiset (Formula P)) = a ::ₘ ↑l := rfl

private lemma cons_singleton_swap (a b : Formula P) :
    (a ::ₘ {b} : Multiset (Formula P)) = b ::ₘ {a} := Multiset.cons_swap a b 0

private def icLList : ∀ (l : List (Formula P)) {Γ Δ : Multiset (Formula P)}
    {H : Hypersequent (Formula P)},
    Deriv w (⟨(l : Multiset (Formula P)) + (l : Multiset (Formula P)) + Γ, Δ⟩ ::ₘ H) →
    Deriv w (⟨(l : Multiset (Formula P)) + Γ, Δ⟩ ::ₘ H)
  | [], _, _, _, d => cast (by simp) d
  | a :: l, Γ, Δ, H, d => by
    have d₁ : Deriv w
        (⟨a ::ₘ a ::ₘ ((l : Multiset _) + (l : Multiset _) + Γ), Δ⟩ ::ₘ H) :=
      cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons,
        Multiset.cons_add, Multiset.cons_add]) d
    have d₂ : Deriv w (⟨(l : Multiset _) + (l : Multiset _) + (a ::ₘ Γ), Δ⟩ ::ₘ H) :=
      cast (by rw [Multiset.add_cons]) (d₁.icL a)
    exact cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons]) (icLList l d₂)

private def icRList : ∀ (l : List (Formula P)) {Γ Δ : Multiset (Formula P)}
    {H : Hypersequent (Formula P)},
    Deriv w (⟨Γ, (l : Multiset (Formula P)) + (l : Multiset (Formula P)) + Δ⟩ ::ₘ H) →
    Deriv w (⟨Γ, (l : Multiset (Formula P)) + Δ⟩ ::ₘ H)
  | [], _, _, _, d => cast (by simp) d
  | a :: l, Γ, Δ, H, d => by
    have d₁ : Deriv w
        (⟨Γ, a ::ₘ a ::ₘ ((l : Multiset _) + (l : Multiset _) + Δ)⟩ ::ₘ H) :=
      cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons,
        Multiset.cons_add, Multiset.cons_add]) d
    have d₂ : Deriv w (⟨Γ, (l : Multiset _) + (l : Multiset _) + (a ::ₘ Δ)⟩ ::ₘ H) :=
      cast (by rw [Multiset.add_cons]) (d₁.icR a)
    exact cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons]) (icRList l d₂)

/-- Derived cut-free external contraction `S | S | H ⊢ S | H`. -/
noncomputable def ec {S : Sequent (Formula P)} {H : Hypersequent (Formula P)}
    (d : Deriv w (S ::ₘ S ::ₘ H)) : Deriv w (S ::ₘ H) := by
  rcases S with ⟨Γ, Δ⟩
  have d₁ : Deriv w (⟨(Γ.toList : Multiset _) + (Γ.toList : Multiset _) + 0,
      (Δ.toList : Multiset _) + (Δ.toList : Multiset _) + 0⟩ ::ₘ H) :=
    cast (by simp [Multiset.coe_toList]) d.merge
  exact cast (by simp [Multiset.coe_toList]) (icRList Δ.toList (icLList Γ.toList d₁))

/-- Derived cut-free generalized identity axiom `{A ⇒ A}` for arbitrary formulas `A`. -/
def axGen : ∀ (A : Formula P), Deriv w {⟨{A}, {A}⟩}
  | .var p => .ax p
  | .non A => by
    have d₁ : Deriv w (⟨A ::ₘ {.non A}, 0⟩ ::ₘ 0) :=
      cast (by rw [cons_singleton_swap]) ((axGen A).nonL A)
    exact d₁.nonR A
  | .and A B => by
    have d₁ : Deriv w (⟨A ::ₘ B ::ₘ 0, {.and A B}⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) ((axGen A).andR A B (axGen B))
    exact d₁.andL A B
  | .or A B => by
    have d₁ : Deriv w (⟨{.or A B}, A ::ₘ B ::ₘ 0⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) ((axGen A).orL A B (axGen B))
    exact d₁.orR A B
  | .imp A B => by
    have d₁ : Deriv w (⟨A ::ₘ {.imp A B}, B ::ₘ 0⟩ ::ₘ 0) :=
      cast (by simp [cons_singleton_swap]) ((axGen A).impL A B (axGen B))
    exact d₁.impR A B
  | .box A => by
    have d₁ : Deriv w (⟨0, {A}⟩ ::ₘ ⟨{.box A}, 0⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap]) ((axGen A).boxL A)
    exact cast (by simp) (d₁.boxR A).merge
  | .dia A => by
    have d₁ : Deriv w (⟨{A}, 0⟩ ::ₘ ⟨0, {.dia A}⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap]) ((axGen A).diaR A)
    exact cast (by simp) (d₁.diaL A).merge

/-- Any cut-free derivation embeds into the calculus with cut. -/
def weakenCut {H : Hypersequent (Formula P)} : Deriv false H → Deriv true H
  | .ax p => .ax p | .ew H₂ d => .ew H₂ d.weakenCut
  | .icL A d => .icL A d.weakenCut | .icR A d => .icR A d.weakenCut
  | .cut h _ _ _ => Bool.noConfusion h | .merge d => .merge d.weakenCut
  | .nonL A d => .nonL A d.weakenCut | .nonR A d => .nonR A d.weakenCut
  | .andL A B d => .andL A B d.weakenCut
  | .andR A B d₁ d₂ => .andR A B d₁.weakenCut d₂.weakenCut
  | .orL A B d₁ d₂ => .orL A B d₁.weakenCut d₂.weakenCut | .orR A B d => .orR A B d.weakenCut
  | .impL A B d₁ d₂ => .impL A B d₁.weakenCut d₂.weakenCut
  | .impR A B d => .impR A B d.weakenCut | .boxL A d => .boxL A d.weakenCut
  | .boxR A d => .boxR A d.weakenCut | .diaL A d => .diaL A d.weakenCut
  | .diaR A d => .diaR A d.weakenCut

end Deriv

/-- Cut-free provability implies provability with cut. -/
theorem Proves.weakenCut {P : Type u} {H : Hypersequent (Formula P)} :
    Proves false H → Proves true H := fun ⟨d⟩ ↦ ⟨d.weakenCut⟩

/-- Non-invertibility of `merge`: `{p ⇒ p}` is $\mathbf{S5}$-valid, whereas
`{p ⇒ | ⇒ p}` fails in a two-world model. -/
theorem merge_not_invertible {P : Type u} (p : P) :
    Hypersequent.Valid ({⟨{.var p}, {.var p}⟩} : Hypersequent (Formula P)) ∧
      ¬ Hypersequent.Valid ({⟨{.var p}, 0⟩, ⟨0, {.var p}⟩} : Hypersequent (Formula P)) := by
  refine ⟨fun W _ val ↦ ⟨_, Multiset.mem_singleton_self _, fun w h ↦
    ⟨.var p, Multiset.mem_singleton_self _, h (.var p) (Multiset.mem_singleton_self _)⟩⟩, ?_⟩
  intro hv; obtain ⟨S, hS, hholds⟩ := hv (ULift.{u} Bool) (fun _ x ↦ x.down)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hS
  rcases hS with rfl | rfl
  · obtain ⟨B, hB, _⟩ := hholds ⟨true⟩ (by simp); exact Multiset.notMem_zero B hB
  · obtain ⟨B, hB, hev⟩ := hholds ⟨false⟩ (by simp)
    rw [Multiset.mem_singleton] at hB; subst hB; simp at hev

section ProvesHelpers

variable {P : Type u}

private lemma proves_ec_mem {w : Bool} {S : Sequent (Formula P)} {H : Hypersequent (Formula P)}
    (hS : S ∈ H) (h : Proves w (S ::ₘ H)) : Proves w H := by
  obtain ⟨H', rfl⟩ := Multiset.exists_cons_of_mem hS; obtain ⟨d⟩ := h; exact ⟨d.ec⟩

private lemma proves_icL_mem {w : Bool} {A : Formula P} {Γ Δ : Multiset (Formula P)}
    {H : Hypersequent (Formula P)} (hA : A ∈ Γ) :
    Proves w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) → Proves w (⟨Γ, Δ⟩ ::ₘ H) := by
  rintro ⟨d⟩; obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hA; exact ⟨d.icL A⟩

private lemma proves_icR_mem {w : Bool} {A : Formula P} {Γ Δ : Multiset (Formula P)}
    {H : Hypersequent (Formula P)} (hA : A ∈ Δ) :
    Proves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) → Proves w (⟨Γ, Δ⟩ ::ₘ H) := by
  rintro ⟨d⟩; obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hA; exact ⟨d.icR A⟩

private lemma proves_iwLMultiset {w : Bool} (L : Multiset (Formula P))
    {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
    Proves w (⟨Γ, Δ⟩ ::ₘ H) → Proves w (⟨L + Γ, Δ⟩ ::ₘ H) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    intro h; obtain ⟨d⟩ := ih h; exact ⟨Deriv.cast (by simp [Multiset.cons_add]) (d.iwL a)⟩

private lemma proves_iwRMultiset {w : Bool} (L : Multiset (Formula P))
    {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)} :
    Proves w (⟨Γ, Δ⟩ ::ₘ H) → Proves w (⟨Γ, L + Δ⟩ ::ₘ H) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    intro h; obtain ⟨d⟩ := ih h; exact ⟨Deriv.cast (by simp [Multiset.cons_add]) (d.iwR a)⟩

private lemma proves_icL_add {w : Bool} (L : Multiset (Formula P))
    {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)}
    (h : Proves w (⟨L + L + Γ, Δ⟩ ::ₘ H)) : Proves w (⟨L + Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d⟩ := h
  have d₁ : Deriv w (⟨(L.toList : Multiset _) + (L.toList : Multiset _) + Γ, Δ⟩ ::ₘ H) :=
    Deriv.cast (by simp [Multiset.coe_toList]) d
  exact ⟨Deriv.cast (by simp [Multiset.coe_toList]) (Deriv.icLList L.toList d₁)⟩

private lemma proves_icR_add {w : Bool} (L : Multiset (Formula P))
    {Γ Δ : Multiset (Formula P)} {H : Hypersequent (Formula P)}
    (h : Proves w (⟨Γ, L + L + Δ⟩ ::ₘ H)) : Proves w (⟨Γ, L + Δ⟩ ::ₘ H) := by
  obtain ⟨d⟩ := h
  have d₁ : Deriv w (⟨Γ, (L.toList : Multiset _) + (L.toList : Multiset _) + Δ⟩ ::ₘ H) :=
    Deriv.cast (by simp [Multiset.coe_toList]) d
  exact ⟨Deriv.cast (by simp [Multiset.coe_toList]) (Deriv.icRList L.toList d₁)⟩

private lemma proves_ecAdd {w : Bool} {L H : Hypersequent (Formula P)} (hsub : ∀ S ∈ L, S ∈ H) :
    Proves w (L + H) → Proves w H := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons S L ih =>
    intro h
    exact ih (fun T hT ↦ hsub T (Multiset.mem_cons_of_mem hT))
      (proves_ec_mem (Multiset.mem_add.mpr (Or.inr (hsub S (Multiset.mem_cons_self S L))))
        (by rwa [← Multiset.cons_add]))

private lemma proves_of_subHyper {w : Bool} {H₁ H₂ : Hypersequent (Formula P)}
    (hsub : ∀ S₁ ∈ H₁, ∃ S₂ ∈ H₂, S₁.ant ≤ S₂.ant ∧ S₁.suc ≤ S₂.suc)
    (hp : Proves w H₁) : Proves w H₂ := by
  classical
  let f : Sequent (Formula P) → Sequent (Formula P) := fun S ↦
    if h : ∃ S₂ ∈ H₂, S.ant ≤ S₂.ant ∧ S.suc ≤ S₂.suc then Classical.choose h else S
  have hstep : ∀ (L G : Hypersequent (Formula P)),
      (∀ S ∈ L, S.ant ≤ (f S).ant ∧ S.suc ≤ (f S).suc) →
      Proves w (L + G) → Proves w (L.map f + G) := by
    intro L; induction L using Multiset.induction_on with
    | empty => intro G _ h; simpa using h
    | cons S L ih =>
      intro G hle h
      obtain ⟨L₁, hL₁⟩ := Multiset.le_iff_exists_add.mp (hle S (Multiset.mem_cons_self S L)).1
      obtain ⟨L₂, hL₂⟩ := Multiset.le_iff_exists_add.mp (hle S (Multiset.mem_cons_self S L)).2
      rw [Multiset.cons_add] at h
      have h₁ := proves_iwRMultiset L₂ (proves_iwLMultiset L₁ h)
      rw [add_comm L₁, ← hL₁, add_comm L₂, ← hL₂, ← Multiset.add_cons] at h₁
      simpa [Multiset.add_cons, Multiset.cons_add] using
        ih (f S ::ₘ G) (fun T hT ↦ hle T (Multiset.mem_cons_of_mem hT)) h₁
  have hf : ∀ S ∈ H₁, f S ∈ H₂ ∧ S.ant ≤ (f S).ant ∧ S.suc ≤ (f S).suc := fun S hS ↦ by
    dsimp [f]; split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd (hsub S hS) h
  obtain ⟨dmap⟩ := (by
    simpa using hstep H₁ 0 (fun S hS ↦ (hf S hS).2) (by simpa using hp) : Proves w (H₁.map f))
  refine proves_ecAdd (L := H₁.map f) (fun S hS ↦ ?_) ⟨dmap.ew H₂⟩
  obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.mp hS; exact (hf T hT).1

private lemma proves_bin_contract {w : Bool} {H : Hypersequent (Formula P)}
    {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula P)}
    (h : Proves w (⟨Γ₁ + Γ₁ + Γ₂, Δ₁ + Δ₁ + Δ₂⟩ ::ₘ (H + H))) :
    Proves w (⟨Γ₁ + Γ₂, Δ₁ + Δ₂⟩ ::ₘ H) := by
  rw [← Multiset.cons_add, Multiset.add_comm _ H] at h
  exact proves_icR_add Δ₁ (proves_icL_add Γ₁ (proves_ecAdd (L := H)
    (fun _ ↦ Multiset.mem_cons_of_mem) h))

private lemma proves_andR_add {w : Bool} (A B : Formula P) {Γ Δ : Multiset (Formula P)}
    {H : Hypersequent (Formula P)} (h₁ : Proves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : Proves w (⟨Γ, B ::ₘ Δ⟩ ::ₘ H)) : Proves w (⟨Γ, .and A B ::ₘ Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂
  have h₃ : Proves w (⟨Γ + Γ + 0, Δ + Δ + {.and A B}⟩ ::ₘ (H + H)) := by
    have h' : Proves w _ := ⟨d₁.andR A B d₂⟩
    rwa [Multiset.add_zero (Γ + Γ), Multiset.add_comm (Δ + Δ), Multiset.singleton_add]
  have h₄ := proves_bin_contract h₃
  rwa [Multiset.add_zero Γ, Multiset.add_comm Δ, Multiset.singleton_add] at h₄

private lemma proves_orL_add {w : Bool} (A B : Formula P) {Γ Δ : Multiset (Formula P)}
    {H : Hypersequent (Formula P)} (h₁ : Proves w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : Proves w (⟨B ::ₘ Γ, Δ⟩ ::ₘ H)) : Proves w (⟨.or A B ::ₘ Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂
  have h₃ : Proves w (⟨Γ + Γ + {.or A B}, Δ + Δ + 0⟩ ::ₘ (H + H)) := by
    have h' : Proves w _ := ⟨d₁.orL A B d₂⟩
    rwa [Multiset.add_comm (Γ + Γ), Multiset.singleton_add, Multiset.add_zero (Δ + Δ)]
  have h₄ := proves_bin_contract h₃
  rwa [Multiset.add_comm Γ, Multiset.singleton_add, Multiset.add_zero Δ] at h₄

private lemma proves_impL_add {w : Bool} (A B : Formula P) {Γ Δ : Multiset (Formula P)}
    {H : Hypersequent (Formula P)} (h₁ : Proves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : Proves w (⟨B ::ₘ Γ, Δ⟩ ::ₘ H)) : Proves w (⟨.imp A B ::ₘ Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂
  have h₃ : Proves w (⟨Γ + Γ + {.imp A B}, Δ + Δ + 0⟩ ::ₘ (H + H)) := by
    have h' : Proves w _ := ⟨d₁.impL A B d₂⟩
    rwa [Multiset.add_comm (Γ + Γ), Multiset.singleton_add, Multiset.add_zero (Δ + Δ)]
  have h₄ := proves_bin_contract h₃
  rwa [Multiset.add_comm Γ, Multiset.singleton_add, Multiset.add_zero Δ] at h₄

private lemma proves_boxL_mem {w : Bool} {A : Formula P} {Γ Δ Θ Λ : Multiset (Formula P)}
    {H : Hypersequent (Formula P)} (hS : ⟨Γ, Δ⟩ ∈ H) (hA : .box A ∈ Γ)
    (hT : ⟨Θ, Λ⟩ ∈ H) (h : Proves w (⟨A ::ₘ Θ, Λ⟩ ::ₘ H)) : Proves w H := by
  obtain ⟨d⟩ := h; obtain ⟨H', hHeq⟩ := Multiset.exists_cons_of_mem hS
  have h₁ : Proves w (⟨{.box A} + Γ, 0 + Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ H') := by
    have d₁ := d.boxL A
    rw [hHeq, Multiset.cons_swap (Sequent.mk Θ Λ) (Sequent.mk Γ Δ) H'] at d₁; exact ⟨d₁.merge⟩
  rw [Multiset.singleton_add, Multiset.zero_add] at h₁
  have h₂ := proves_icL_mem hA h₁
  rw [Multiset.cons_swap (Sequent.mk Γ Δ) (Sequent.mk Θ Λ) H', ← hHeq] at h₂
  exact proves_ec_mem hT h₂

private lemma proves_diaR_mem {w : Bool} {A : Formula P} {Γ Δ Θ Λ : Multiset (Formula P)}
    {H : Hypersequent (Formula P)} (hS : ⟨Γ, Δ⟩ ∈ H) (hA : .dia A ∈ Δ)
    (hT : ⟨Θ, Λ⟩ ∈ H) (h : Proves w (⟨Θ, A ::ₘ Λ⟩ ::ₘ H)) : Proves w H := by
  obtain ⟨d⟩ := h; obtain ⟨H', hHeq⟩ := Multiset.exists_cons_of_mem hS
  have h₁ : Proves w (⟨0 + Γ, {.dia A} + Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ H') := by
    have d₁ := d.diaR A
    rw [hHeq, Multiset.cons_swap (Sequent.mk Θ Λ) (Sequent.mk Γ Δ) H'] at d₁; exact ⟨d₁.merge⟩
  rw [Multiset.zero_add, Multiset.singleton_add] at h₁
  have h₂ := proves_icR_mem hA h₁
  rw [Multiset.cons_swap (Sequent.mk Γ Δ) (Sequent.mk Θ Λ) H', ← hHeq] at h₂
  exact proves_ec_mem hT h₂

end ProvesHelpers

/-! ### Soundness -/

section Soundness

variable {P : Type u}

private lemma holdsIn_cons {W : Type w} (val : P → W → Bool) (S : Sequent (Formula P))
    (H : Hypersequent (Formula P)) :
    Hypersequent.HoldsIn val (S ::ₘ H) ↔ S.HoldsIn val ∨ H.HoldsIn val := by
  simp [Hypersequent.holdsIn_iff]

private lemma holdsIn_add {W : Type w} (val : P → W → Bool) (H₁ H₂ : Hypersequent (Formula P)) :
    Hypersequent.HoldsIn val (H₁ + H₂) ↔ H₁.HoldsIn val ∨ H₂.HoldsIn val := by
  simp [Hypersequent.holdsIn_iff, Multiset.mem_add, or_and_right, exists_or]

private lemma sound_step1 {W : Type w} {val : P → W → Bool} {S₁ S₂ : Sequent (Formula P)}
    {H : Hypersequent (Formula P)} (ih : Hypersequent.HoldsIn val (S₁ ::ₘ H))
    (f : S₁.HoldsIn val → S₂.HoldsIn val) : Hypersequent.HoldsIn val (S₂ ::ₘ H) := by
  rw [holdsIn_cons] at ih ⊢; exact ih.imp_left f

private lemma sound_split2 {W : Type w} {val : P → W → Bool} {S₁ S₂ S : Sequent (Formula P)}
    {H G : Hypersequent (Formula P)} (h₁ : Hypersequent.HoldsIn val (S₁ ::ₘ H))
    (h₂ : Hypersequent.HoldsIn val (S₂ ::ₘ G))
    (f : S₁.HoldsIn val → S₂.HoldsIn val → S.HoldsIn val) :
    Hypersequent.HoldsIn val (S ::ₘ (H + G)) := by
  rw [holdsIn_cons] at h₁ h₂; rw [holdsIn_cons, holdsIn_add]
  rcases h₁ with h₁ | hH₁; swap; · exact Or.inr (Or.inl hH₁)
  rcases h₂ with h₂ | hH₂; swap; · exact Or.inr (Or.inr hH₂)
  exact Or.inl (f h₁ h₂)

/-- Soundness in an arbitrary $\mathbf{S5}$ valuation `(W, val)` in universe `w`. -/
theorem Deriv.sound_in {W : Type w} (val : P → W → Bool) {withCut : Bool}
    {H : Hypersequent (Formula P)} (d : Deriv withCut H) : H.HoldsIn val := by
  induction d with
  | ax p =>
    exact ⟨_, Multiset.mem_singleton_self _, fun w h ↦
      ⟨.var p, Multiset.mem_singleton_self _, h _ (Multiset.mem_singleton_self _)⟩⟩
  | ew H₂ _ ih => exact (holdsIn_add val _ H₂).mpr (Or.inl ih)
  | icL A _ ih =>
    exact sound_step1 ih fun h w hw ↦ h w fun X hX ↦
      (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ hw _ (Multiset.mem_cons_self _ _)) (hw X)
  | icR A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_; obtain ⟨B, hB, hb⟩ := h w hw
    exact ⟨B, (Multiset.mem_cons.mp hB).elim (fun e ↦ e ▸ Multiset.mem_cons_self _ _) id, hb⟩
  | cut _ A _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    obtain ⟨B, hB, hb⟩ := h₁ w fun X hX ↦ hw X (Multiset.mem_add.mpr (Or.inl hX))
    rcases Multiset.mem_cons.mp hB with rfl | hB
    · obtain ⟨C, hC, hc⟩ := h₂ w fun X hX ↦ (Multiset.mem_cons.mp hX).elim
        (fun e ↦ e ▸ hb) (fun h ↦ hw X (Multiset.mem_add.mpr (Or.inr h)))
      exact ⟨C, Multiset.mem_add.mpr (Or.inr hC), hc⟩
    · exact ⟨B, Multiset.mem_add.mpr (Or.inl hB), hb⟩
  | merge _ ih =>
    rw [holdsIn_cons, holdsIn_cons] at ih; rw [holdsIn_cons]
    rcases ih with h₁ | h₂ | hH
    · refine Or.inl fun w hw ↦ ?_
      obtain ⟨B, hB, hb⟩ := h₁ w fun X hX ↦ hw X (Multiset.mem_add.mpr (Or.inl hX))
      exact ⟨B, Multiset.mem_add.mpr (Or.inl hB), hb⟩
    · refine Or.inl fun w hw ↦ ?_
      obtain ⟨B, hB, hb⟩ := h₂ w fun X hX ↦ hw X (Multiset.mem_add.mpr (Or.inr hX))
      exact ⟨B, Multiset.mem_add.mpr (Or.inr hB), hb⟩
    · exact Or.inr hH
  | nonL A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨B, hB, hb⟩ := h w fun X hX ↦ hw X (Multiset.mem_cons_of_mem hX)
    rcases Multiset.mem_cons.mp hB with rfl | hB
    · have hnon := hw (.non B) (Multiset.mem_cons_self _ _); simp [hb] at hnon
    · exact ⟨B, hB, hb⟩
  | nonR A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    by_cases hA : A.eval val w = true
    · obtain ⟨B, hB, hb⟩ := h w fun X hX ↦ (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ hA) (hw X)
      exact ⟨B, Multiset.mem_cons_of_mem hB, hb⟩
    · exact ⟨.non A, Multiset.mem_cons_self _ _, by simp [hA]⟩
  | andL A B _ ih =>
    refine sound_step1 ih fun h w hw ↦ h w fun X hX ↦ ?_
    have ha := hw (.and A B) (Multiset.mem_cons_self _ _)
    simp only [Formula.eval_and, Bool.and_eq_true] at ha
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact ha.1
    · exact (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ ha.2)
        fun h ↦ hw X (Multiset.mem_cons_of_mem h)
  | andR A B _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    obtain ⟨X, hX, hx⟩ := h₁ w fun Z hZ ↦ hw Z (Multiset.mem_add.mpr (Or.inl hZ))
    obtain ⟨Y, hY, hy⟩ := h₂ w fun Z hZ ↦ hw Z (Multiset.mem_add.mpr (Or.inr hZ))
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · rcases Multiset.mem_cons.mp hY with rfl | hY
      · exact ⟨.and X Y, Multiset.mem_cons_self _ _, by simp [hx, hy]⟩
      · exact ⟨Y, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hY)), hy⟩
    · exact ⟨X, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hX)), hx⟩
  | orL A B _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    have ho := hw (.or A B) (Multiset.mem_cons_self _ _)
    simp only [Formula.eval_or, Bool.or_eq_true] at ho
    rcases ho with hA | hB
    · obtain ⟨X, hX, hx⟩ := h₁ w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hA)
        fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
      exact ⟨X, Multiset.mem_add.mpr (Or.inl hX), hx⟩
    · obtain ⟨Y, hY, hy⟩ := h₂ w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hB)
        fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
      exact ⟨Y, Multiset.mem_add.mpr (Or.inr hY), hy⟩
  | orR A B _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_; obtain ⟨C, hC, hc⟩ := h w hw
    rcases Multiset.mem_cons.mp hC with rfl | hC
    · exact ⟨.or C B, Multiset.mem_cons_self _ _, by simp [hc]⟩
    · rcases Multiset.mem_cons.mp hC with rfl | hC
      · exact ⟨.or A C, Multiset.mem_cons_self _ _, by simp [hc]⟩
      · exact ⟨C, Multiset.mem_cons_of_mem hC, hc⟩
  | impL A B _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    have hi := hw (.imp A B) (Multiset.mem_cons_self _ _)
    simp only [Formula.eval_imp, Bool.or_eq_true, Bool.not_eq_true'] at hi
    obtain ⟨X, hX, hx⟩ := h₁ w fun Z hZ ↦
      hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hZ)))
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · rcases hi with hA | hB
      · simp [hA] at hx
      · obtain ⟨Y, hY, hy⟩ := h₂ w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hB)
          fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
        exact ⟨Y, Multiset.mem_add.mpr (Or.inr hY), hy⟩
    · exact ⟨X, Multiset.mem_add.mpr (Or.inl hX), hx⟩
  | impR A B _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    by_cases hA : A.eval val w = true
    · obtain ⟨C, hC, hc⟩ := h w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hA) (hw Z)
      rcases Multiset.mem_cons.mp hC with rfl | hC
      · exact ⟨.imp A C, Multiset.mem_cons_self _ _, by simp [hc]⟩
      · exact ⟨C, Multiset.mem_cons_of_mem hC, hc⟩
    · exact ⟨.imp A B, Multiset.mem_cons_self _ _, by simp [hA]⟩
  | boxL A _ ih =>
    rw [holdsIn_cons] at ih; rw [holdsIn_cons, holdsIn_cons]
    rcases ih with h | hH; swap; · exact Or.inr (Or.inr hH)
    classical by_cases hall : ∀ y : W, A.eval val y = true
    · exact Or.inr (Or.inl fun w hw ↦ h w fun Z hZ ↦
        (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hall w) (hw Z))
    · push Not at hall; obtain ⟨y₀, hy₀⟩ := hall
      refine Or.inl fun w hw ↦ False.elim (hy₀ ?_)
      exact (Formula.eval_box_eq_true _ _ _).mp (hw (.box A) (Multiset.mem_singleton_self _)) y₀
  | boxR A _ ih =>
    refine sound_step1 ih fun h _ _ ↦ ?_
    refine ⟨.box A, Multiset.mem_singleton_self _, (Formula.eval_box_eq_true _ _ _).mpr fun y ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := h y fun Z hZ ↦ False.elim (Multiset.notMem_zero Z hZ)
    rw [Multiset.mem_singleton] at hB; exact hB ▸ hb
  | diaL A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨y, hy⟩ := (Formula.eval_dia_eq_true _ _ _).mp
      (hw (.dia A) (Multiset.mem_singleton_self _))
    obtain ⟨B, hB, _⟩ := h y fun Z hZ ↦ (Multiset.mem_singleton.mp hZ) ▸ hy
    exact False.elim (Multiset.notMem_zero B hB)
  | diaR A _ ih =>
    rw [holdsIn_cons] at ih; rw [holdsIn_cons, holdsIn_cons]
    rcases ih with h | hH; swap; · exact Or.inr (Or.inr hH)
    classical by_cases hex : ∃ y : W, A.eval val y = true
    · obtain ⟨y₀, hy₀⟩ := hex
      exact Or.inl fun _ _ ↦ ⟨.dia A, Multiset.mem_singleton_self _,
        (Formula.eval_dia_eq_true _ _ _).mpr ⟨y₀, hy₀⟩⟩
    · refine Or.inr (Or.inl fun w hw ↦ ?_)
      obtain ⟨B, hB, hb⟩ := h w hw
      rcases Multiset.mem_cons.mp hB with rfl | hB
      · exact False.elim (hex ⟨w, hb⟩)
      · exact ⟨B, hB, hb⟩

/-- Soundness of Restall's calculus with respect to universal $\mathbf{S5}$ validity. -/
theorem Deriv.sound {withCut : Bool} {H : Hypersequent (Formula P)} (d : Deriv withCut H) :
    H.Valid := fun _ _ val ↦ d.sound_in val

/-- Provability implies universal $\mathbf{S5}$ validity. -/
theorem Proves.sound {withCut : Bool} {H : Hypersequent (Formula P)} (h : Proves withCut H) :
    H.Valid := let ⟨d⟩ := h; d.sound

/-- The empty hypersequent is not derivable (with or without cut). -/
theorem not_proves_empty (withCut : Bool) : ¬ Proves withCut (0 : Hypersequent (Formula P)) :=
  fun h ↦ Hypersequent.ne_zero_of_valid h.sound rfl

end Soundness

/-! ### Cut-Free Completeness and Cut Admissibility -/

section Completeness

variable {P : Type u}

private lemma mem_subformulas_of_mem [DecidableEq P] {H : Hypersequent (Formula P)}
    {A C : Formula P} (hC : C ∈ H.subformulas) (hAC : A ∈ C.subformulas) :
    A ∈ H.subformulas := by
  simp only [Hypersequent.subformulas, Finset.mem_biUnion, Finset.mem_union,
    Multiset.mem_toFinset] at hC ⊢
  obtain ⟨S, hS, ⟨X, hX, hCX⟩ | ⟨X, hX, hCX⟩⟩ := hC
  · exact ⟨S, hS, Or.inl ⟨X, hX, Formula.subformulas_subset_of_mem hCX hAC⟩⟩
  · exact ⟨S, hS, Or.inr ⟨X, hX, Formula.subformulas_subset_of_mem hCX hAC⟩⟩

/-- Cut-free completeness: every $\mathbf{S5}$-valid hypersequent has a cut-free derivation. -/
theorem Hypersequent.Valid.cutFreeProves {H : Hypersequent (Formula P)} (hvalid : H.Valid) :
    Proves false H := by
  classical
  have : DecidableEq P := Classical.decEq P; by_contra hunp
  have hHne : H ≠ 0 := Hypersequent.ne_zero_of_valid hvalid
  let SF : Finset (Formula P) := H.subformulas
  let Pairs := SF.powerset ×ˢ SF.powerset
  let seqOf : Finset (Formula P) × Finset (Formula P) → Sequent (Formula P) :=
    fun q ↦ ⟨q.1.val, q.2.val⟩
  let hypOf : Finset (Finset (Formula P) × Finset (Formula P)) → Hypersequent (Formula P) :=
    fun M ↦ M.val.map seqOf
  let M₀ := H.toFinset.image fun S ↦ (S.ant.toFinset, S.suc.toFinset)
  have hM₀_sub : M₀ ⊆ Pairs := fun q hq ↦ by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq; have hS' := Multiset.mem_toFinset.mp hS
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr fun A hA ↦ Hypersequent.mem_subformulas_of_ant hS'
        (Multiset.mem_toFinset.mp hA),
       Finset.mem_powerset.mpr fun B hB ↦ Hypersequent.mem_subformulas_of_suc hS'
        (Multiset.mem_toFinset.mp hB)⟩
  have hM₀_ne : M₀.Nonempty :=
    let ⟨S, hS⟩ := Multiset.exists_mem_of_ne_zero hHne
    ⟨_, Finset.mem_image.mpr ⟨S, Multiset.mem_toFinset.mpr hS, rfl⟩⟩
  have hM₀_unp : ¬ Proves false (hypOf M₀) := fun hp ↦ hunp <| proves_of_subHyper (fun S₁ hS₁ ↦ by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hS₁
    obtain ⟨S, hS, hqeq⟩ := Finset.mem_image.mp (Finset.mem_def.mp hq)
    exact ⟨S, Multiset.mem_toFinset.mp hS,
      hqeq ▸ Multiset.dedup_le S.ant, hqeq ▸ Multiset.dedup_le S.suc⟩) hp
  let cands := Pairs.powerset.filter fun M ↦ M₀ ⊆ M ∧ ¬ Proves false (hypOf M)
  obtain ⟨M, hMcands, hMcard⟩ := Finset.exists_max_image cands Finset.card
    ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM₀_sub, Finset.Subset.rfl, hM₀_unp⟩⟩
  rcases Finset.mem_filter.mp hMcands with ⟨hMsub, hM₀M, hMunp⟩
  rw [Finset.mem_powerset] at hMsub
  have hmem_of : ∀ q ∈ Pairs, ¬ Proves false (seqOf q ::ₘ hypOf M) → q ∈ M := fun q hq hnp ↦ by
    by_contra hqM
    have hins : insert q M ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset_iff.mpr ⟨hq, hMsub⟩), hM₀M.trans (Finset.subset_insert q M), fun hp ↦
      hnp (by rwa [show hypOf (insert q M) = seqOf q ::ₘ hypOf M from by
        simp [hypOf, Finset.insert_val_of_notMem hqM]] at hp)⟩
    have hle := hMcard _ hins; rw [Finset.card_insert_of_notMem hqM] at hle; omega
  have seqOf_mem : ∀ {q}, q ∈ M → seqOf q ∈ hypOf M :=
    fun {q} hq ↦ Multiset.mem_map.mpr ⟨q, hq, rfl⟩
  have hsub_pair : ∀ {q}, q ∈ M → q.1 ⊆ SF ∧ q.2 ⊆ SF := fun hq ↦
    ⟨Finset.mem_powerset.mp (Finset.mem_product.mp (hMsub hq)).1,
     Finset.mem_powerset.mp (Finset.mem_product.mp (hMsub hq)).2⟩
  let W : Type u := {q : Finset (Formula P) × Finset (Formula P) //
    q ∈ M ∧ ∀ r ∈ M, q.1 ⊆ r.1 → q.2 ⊆ r.2 → r = q}
  have hextend : ∀ q ∈ M, ∃ w : W, q.1 ⊆ w.val.1 ∧ q.2 ⊆ w.val.2 := fun q hq ↦ by
    obtain ⟨w, hw, hwmax⟩ := Finset.exists_max_image (M.filter fun r ↦ q.1 ⊆ r.1 ∧ q.2 ⊆ r.2)
      (fun r ↦ r.1.card + r.2.card)
      ⟨q, Finset.mem_filter.mpr ⟨hq, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    rw [Finset.mem_filter] at hw; refine ⟨⟨w, hw.1, fun r hr h₁ h₂ ↦ ?_⟩, hw.2⟩
    have hcard := hwmax r (Finset.mem_filter.mpr ⟨hr, hw.2.1.trans h₁, hw.2.2.trans h₂⟩)
    exact Prod.ext
      (Finset.eq_of_subset_of_card_le h₁ (by have := Finset.card_le_card h₂; omega)).symm
      (Finset.eq_of_subset_of_card_le h₂ (by have := Finset.card_le_card h₁; omega)).symm
  have hdisj : ∀ (w : W) (A : Formula P), A ∈ w.val.1 → A ∈ w.val.2 → False := fun w A h₁ h₂ ↦
    hMunp <| proves_of_subHyper (fun S₁ hS₁ ↦ by
      rw [Multiset.mem_singleton] at hS₁; subst hS₁
      exact ⟨seqOf w.val, seqOf_mem w.property.1, Multiset.singleton_le.mpr h₁,
        Multiset.singleton_le.mpr h₂⟩) ⟨Deriv.axGen A⟩
  have hcloseL : ∀ (w : W) {A : Formula P}, A ∈ SF →
      (Proves false (⟨A ::ₘ w.val.1.val, w.val.2.val⟩ ::ₘ hypOf M) → False) → A ∈ w.val.1 := by
    intro w A hASF hnp; by_contra hAn
    have hins := hmem_of (insert A w.val.1, w.val.2) (Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hASF, (hsub_pair w.property.1).1⟩),
       Finset.mem_powerset.mpr (hsub_pair w.property.1).2⟩) fun hp ↦ hnp (by
      rwa [show seqOf (insert A w.val.1, w.val.2) = ⟨A ::ₘ w.val.1.val, w.val.2.val⟩ from by
        simp [seqOf, Finset.insert_val_of_notMem hAn]] at hp)
    have hmem : A ∈ (insert A w.val.1, w.val.2).1 := Finset.mem_insert_self _ _
    rw [w.property.2 _ hins (Finset.subset_insert _ _) Finset.Subset.rfl] at hmem; exact hAn hmem
  have hcloseR : ∀ (w : W) {A : Formula P}, A ∈ SF →
      (Proves false (⟨w.val.1.val, A ::ₘ w.val.2.val⟩ ::ₘ hypOf M) → False) → A ∈ w.val.2 := by
    intro w A hASF hnp; by_contra hAn
    have hins := hmem_of (w.val.1, insert A w.val.2) (Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (hsub_pair w.property.1).1,
       Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hASF, (hsub_pair w.property.1).2⟩)⟩)
      fun hp ↦ hnp (by
      rwa [show seqOf (w.val.1, insert A w.val.2) = ⟨w.val.1.val, A ::ₘ w.val.2.val⟩ from by
        simp [seqOf, Finset.insert_val_of_notMem hAn]] at hp)
    have hmem : A ∈ (w.val.1, insert A w.val.2).2 := Finset.mem_insert_self _ _
    rw [w.property.2 _ hins Finset.Subset.rfl (Finset.subset_insert _ _)] at hmem; exact hAn hmem
  have hSFL : ∀ {w : W} {C A : Formula P}, C ∈ w.val.1 → A ∈ C.subformulas → A ∈ SF :=
    fun {w _ _} hc ha ↦ mem_subformulas_of_mem ((hsub_pair w.property.1).1 hc) ha
  have hSFR : ∀ {w : W} {C A : Formula P}, C ∈ w.val.2 → A ∈ C.subformulas → A ∈ SF :=
    fun {w _ _} hc ha ↦ mem_subformulas_of_mem ((hsub_pair w.property.1).2 hc) ha
  have closeL' : ∀ {w : W} {C A : Formula P}, C ∈ w.val.1 → A ∈ C.subformulas →
      (Deriv false (⟨A ::ₘ w.val.1.val, w.val.2.val⟩ ::ₘ hypOf M) →
        Proves false (⟨C ::ₘ w.val.1.val, w.val.2.val⟩ ::ₘ hypOf M)) → A ∈ w.val.1 :=
    fun {w _ _} hc ha f ↦ hcloseL w (hSFL hc ha) fun ⟨d⟩ ↦
      hMunp (proves_ec_mem (seqOf_mem w.property.1) (proves_icL_mem hc (f d)))
  have closeR' : ∀ {w : W} {C A : Formula P}, C ∈ w.val.2 → A ∈ C.subformulas →
      (Deriv false (⟨w.val.1.val, A ::ₘ w.val.2.val⟩ ::ₘ hypOf M) →
        Proves false (⟨w.val.1.val, C ::ₘ w.val.2.val⟩ ::ₘ hypOf M)) → A ∈ w.val.2 :=
    fun {w _ _} hc ha f ↦ hcloseR w (hSFR hc ha) fun ⟨d⟩ ↦
      hMunp (proves_ec_mem (seqOf_mem w.property.1) (proves_icR_mem hc (f d)))
  let val : P → W → Bool := fun p w ↦ decide (.var p ∈ w.val.1)
  have htruth : ∀ (C : Formula P) (w : W),
      (C ∈ w.val.1 → C.eval val w = true) ∧ (C ∈ w.val.2 → C.eval val w = false) := by
    intro C; induction C with
    | var p =>
      intro w
      exact ⟨fun h ↦ by simp [val, h], fun h ↦ decide_eq_false fun h₁ ↦ hdisj w (.var p) h₁ h⟩
    | non A ih =>
      intro w; refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
      · simp [(ih w).2 (hcloseR w (hSFL h₁ (by simp)) fun ⟨d⟩ ↦
          hMunp (proves_ec_mem (seqOf_mem w.property.1) (proves_icL_mem h₁ ⟨d.nonL A⟩)))]
      · simp [(ih w).1 (hcloseL w (hSFR h₂ (by simp)) fun ⟨d⟩ ↦
          hMunp (proves_ec_mem (seqOf_mem w.property.1) (proves_icR_mem h₂ ⟨d.nonR A⟩)))]
    | and A B ihA ihB =>
      intro w; refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
      · have hA : A ∈ w.val.1 := closeL' h₁ (by simp) fun d ↦ ⟨Deriv.andL A B
          (Deriv.cast (by rw [Multiset.cons_swap A B]) (d.iwL B))⟩
        have hB : B ∈ w.val.1 := closeL' h₁ (by simp) fun d ↦ ⟨(d.iwL A).andL A B⟩
        simp [(ihA w).1 hA, (ihB w).1 hB]
      · by_contra hne
        exact hMunp (proves_ec_mem (seqOf_mem w.property.1) (proves_icR_mem h₂ (proves_andR_add A B
          (Classical.byContradiction fun np ↦
            hne (by simp [(ihA w).2 (hcloseR w (hSFR h₂ (by simp)) np)]))
          (Classical.byContradiction fun np ↦
            hne (by simp [(ihB w).2 (hcloseR w (hSFR h₂ (by simp)) np)])))))
    | or A B ihA ihB =>
      intro w; refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
      · by_contra hne
        exact hMunp (proves_ec_mem (seqOf_mem w.property.1) (proves_icL_mem h₁ (proves_orL_add A B
          (Classical.byContradiction fun np ↦
            hne (by simp [(ihA w).1 (hcloseL w (hSFL h₁ (by simp)) np)]))
          (Classical.byContradiction fun np ↦
            hne (by simp [(ihB w).1 (hcloseL w (hSFL h₁ (by simp)) np)])))))
      · have hA : A ∈ w.val.2 := closeR' h₂ (by simp) fun d ↦ ⟨Deriv.orR A B
          (Deriv.cast (by rw [Multiset.cons_swap A B]) (d.iwR B))⟩
        have hB : B ∈ w.val.2 := closeR' h₂ (by simp) fun d ↦ ⟨(d.iwR A).orR A B⟩
        simp [(ihA w).2 hA, (ihB w).2 hB]
    | imp A B ihA ihB =>
      intro w; refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
      · by_contra hne
        exact hMunp (proves_ec_mem (seqOf_mem w.property.1) (proves_icL_mem h₁ (proves_impL_add A B
          (Classical.byContradiction fun np ↦
            hne (by simp [(ihA w).2 (hcloseR w (hSFL h₁ (by simp)) np)]))
          (Classical.byContradiction fun np ↦
            hne (by simp [(ihB w).1 (hcloseL w (hSFL h₁ (by simp)) np)])))))
      · have hA := hcloseL w (hSFR h₂ (by simp)) fun ⟨d⟩ ↦
          hMunp (proves_ec_mem (seqOf_mem w.property.1) (proves_icR_mem h₂ ⟨(d.iwR B).impR A B⟩))
        have hB : B ∈ w.val.2 := closeR' h₂ (by simp) fun d ↦ ⟨(d.iwL A).impR A B⟩
        simp [(ihA w).1 hA, (ihB w).2 hB]
    | box A ih =>
      intro w; refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
      · exact (Formula.eval_box_eq_true _ _ _).mpr fun y ↦ (ih y).1
          (hcloseL y (hSFL h₁ (by simp)) fun h ↦
            hMunp (proves_boxL_mem (seqOf_mem w.property.1) h₁ (seqOf_mem y.property.1) h))
      · have hmem := hmem_of (∅, {A}) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
          (Finset.empty_subset _), Finset.mem_powerset.mpr
          (Finset.singleton_subset_iff.mpr (hSFR h₂ (by simp)))⟩) fun ⟨d⟩ ↦ hMunp (by
            obtain ⟨H', hHeq⟩ := Multiset.exists_cons_of_mem (seqOf_mem w.property.1)
            have d₁ : Deriv false (⟨0, {.box A}⟩ ::ₘ seqOf w.val ::ₘ H') :=
              Deriv.cast (by rw [← hHeq]) (d.boxR A)
            have d₂ : Deriv false (⟨w.val.1.val, .box A ::ₘ w.val.2.val⟩ ::ₘ H') :=
              Deriv.cast (by simp) d₁.merge
            have h₃ := proves_icR_mem h₂ ⟨d₂⟩
            rwa [← hHeq] at h₃)
        obtain ⟨y, _, hy₂⟩ := hextend _ hmem
        exact (Formula.eval_box_eq_false _ _ _).mpr
          ⟨y, (ih y).2 (hy₂ (Finset.mem_singleton_self A))⟩
    | dia A ih =>
      intro w; refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
      · have hmem := hmem_of ({A}, ∅) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
          (Finset.singleton_subset_iff.mpr (hSFL h₁ (by simp))),
          Finset.mem_powerset.mpr (Finset.empty_subset _)⟩) fun ⟨d⟩ ↦ hMunp (by
            obtain ⟨H', hHeq⟩ := Multiset.exists_cons_of_mem (seqOf_mem w.property.1)
            have d₁ : Deriv false (⟨{.dia A}, 0⟩ ::ₘ seqOf w.val ::ₘ H') :=
              Deriv.cast (by rw [← hHeq]) (d.diaL A)
            have d₂ : Deriv false (⟨.dia A ::ₘ w.val.1.val, w.val.2.val⟩ ::ₘ H') :=
              Deriv.cast (by simp) d₁.merge
            have h₃ := proves_icL_mem h₁ ⟨d₂⟩
            rwa [← hHeq] at h₃)
        obtain ⟨y, hy₁, _⟩ := hextend _ hmem
        exact (Formula.eval_dia_eq_true _ _ _).mpr
          ⟨y, (ih y).1 (hy₁ (Finset.mem_singleton_self A))⟩
      · exact (Formula.eval_dia_eq_false _ _ _).mpr fun y ↦ (ih y).2
          (hcloseR y (hSFR h₂ (by simp)) fun h ↦
            hMunp (proves_diaR_mem (seqOf_mem w.property.1) h₂ (seqOf_mem y.property.1) h))
  have : Nonempty W := let ⟨q₀, hq₀⟩ := hM₀_ne; let ⟨w, _⟩ := hextend q₀ (hM₀M hq₀); ⟨w⟩
  obtain ⟨S, hS, hholds⟩ := hvalid W val
  obtain ⟨w, hw₁, hw₂⟩ :=
    hextend _ (hM₀M (Finset.mem_image.mpr ⟨S, Multiset.mem_toFinset.mpr hS, rfl⟩))
  obtain ⟨B, hB, hev⟩ := hholds w fun A hA ↦ (htruth A w).1 (hw₁ (Multiset.mem_toFinset.mpr hA))
  have hBfalse := (htruth B w).2 (hw₂ (Multiset.mem_toFinset.mpr hB))
  rw [hev] at hBfalse; exact Bool.noConfusion hBfalse

/-- Cut-free completeness for valid single formulas. -/
theorem Formula.Valid.cutFreeProves {A : Formula P} (h : A.Valid) : Proves false {⟨0, {A}⟩} :=
  Hypersequent.Valid.cutFreeProves h

/-- Semantic cut admissibility: every derivation with cut can be replaced by a cut-free one. -/
theorem Proves.cut_admissible {H : Hypersequent (Formula P)} (h : Proves true H) :
    Proves false H := h.sound.cutFreeProves

/-- Soundness and completeness of Restall's calculus (both with and without cut). -/
theorem proves_iff_valid (withCut : Bool) (H : Hypersequent (Formula P)) :
    Proves withCut H ↔ H.Valid :=
  ⟨Proves.sound, fun hv ↦ match withCut with
    | false => hv.cutFreeProves | true => hv.cutFreeProves.weakenCut⟩

/-- Soundness and completeness specialized to single formulas. -/
theorem proves_singleton_iff_valid (withCut : Bool) (A : Formula P) :
    Proves withCut ({⟨0, {A}⟩} : Hypersequent (Formula P)) ↔ A.Valid :=
  proves_iff_valid withCut {⟨0, {A}⟩}

end Completeness

/-! ### Finite-World Collapse, Universe Invariance, and Computable Decidability -/

section CollapseAndDecidability

variable {P : Type u}

private lemma fold_and_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.fold (· && ·) true f = true ↔ ∀ x ∈ s, f x = true := by
  have : DecidableEq α := Classical.decEq α
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Bool.and_eq_true, Finset.forall_mem_insert]
    exact and_congr_right fun _ ↦ ih

private lemma fold_or_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.fold (· || ·) false f = true ↔ ∃ x ∈ s, f x = true := by
  have : DecidableEq α := Classical.decEq α
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Bool.or_eq_true, Finset.exists_mem_insert]
    exact or_congr_right ih

private lemma eval_of_surjective {W₁ W₂ : Type*} (f : W₁ → W₂)
    (hf : Function.Surjective f) (val₂ : P → W₂ → Bool) (A : Formula P) (x : W₁) :
    A.eval (fun p y ↦ val₂ p (f y)) x = A.eval val₂ (f x) := by
  induction A generalizing x with
  | var p => rfl
  | non A ih => simp [ih x]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB => simp [ihA x, ihB x]
  | box A ih =>
    apply Bool.eq_iff_iff.mpr; simp only [Formula.eval_box_eq_true]
    exact ⟨fun h y₂ ↦ let ⟨y₁, hy⟩ := hf y₂; hy ▸ (ih y₁).symm.trans (h y₁),
      fun h y₁ ↦ (ih y₁).trans (h (f y₁))⟩
  | dia A ih =>
    apply Bool.eq_iff_iff.mpr; simp only [Formula.eval_dia_eq_true]
    exact ⟨fun ⟨y₁, hy₁⟩ ↦ ⟨f y₁, (ih y₁).symm.trans hy₁⟩,
      fun ⟨y₂, hy₂⟩ ↦ let ⟨y₁, hy⟩ := hf y₂; ⟨y₁, (ih y₁).trans (hy ▸ hy₂)⟩⟩

private lemma holdsIn_of_surjective {W₁ W₂ : Type*} (f : W₁ → W₂)
    (hf : Function.Surjective f) (val₂ : P → W₂ → Bool) (H : Hypersequent (Formula P)) :
    H.HoldsIn (fun p y ↦ val₂ p (f y)) ↔ H.HoldsIn val₂ := by
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ⟨fun h y₂ ↦ ?_, fun h y₁ hA ↦ ?_⟩
  · obtain ⟨y₁, rfl⟩ := hf y₂; intro hA
    obtain ⟨B, hB, he⟩ := h y₁ fun A hAm ↦ (eval_of_surjective f hf val₂ A y₁).trans (hA A hAm)
    exact ⟨B, hB, (eval_of_surjective f hf val₂ B y₁).symm.trans he⟩
  · obtain ⟨B, hB, he⟩ := h (f y₁) fun A hAm ↦
      (eval_of_surjective f hf val₂ A y₁).symm.trans (hA A hAm)
    exact ⟨B, hB, (eval_of_surjective f hf val₂ B y₁).trans he⟩

private theorem collapse_to_finset [DecidableEq P] {W : Type w} [Nonempty W]
    (val : P → W → Bool) (H : Hypersequent (Formula P)) :
    ∃ K : Finset (Finset P), K.Nonempty ∧ K ⊆ H.vars.powerset ∧
      (H.HoldsIn val ↔ H.HoldsIn fun p (u : {x : Finset P // x ∈ K}) ↦ decide (p ∈ u.val)) := by
  classical
  let φ : W → Finset P := fun x ↦ H.vars.filter fun p ↦ val p x = true
  let K : Finset (Finset P) := H.vars.powerset.filter fun u ↦ ∃ x : W, φ x = u
  have hφ_K : ∀ x : W, φ x ∈ K := fun x ↦
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x, rfl⟩
  let val' : P → {x : Finset P // x ∈ K} → Bool := fun p u ↦ decide (p ∈ u.val)
  have heval : ∀ (A : Formula P), A.vars ⊆ H.vars → ∀ x : W,
      A.eval val x = A.eval val' ⟨φ x, hφ_K x⟩ := by
    intro A hAvars x
    induction A generalizing x with
    | var p => simp [val', φ, hAvars (Finset.mem_singleton_self p)]
    | non A ih => simp [ih hAvars x]
    | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
      simp only [Formula.vars_and, Formula.vars_or, Formula.vars_imp,
        Finset.union_subset_iff] at hAvars
      simp [ihA hAvars.1 x, ihB hAvars.2 x]
    | box A ih =>
      apply Bool.eq_iff_iff.mpr; simp only [Formula.eval_box_eq_true]
      refine ⟨fun h y ↦ ?_, fun h y ↦ (ih hAvars y).trans (h ⟨φ y, hφ_K y⟩)⟩
      obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp y.property).2
      have hy : y = ⟨φ x₀, hφ_K x₀⟩ := Subtype.ext hx₀.symm; rw [hy, ← ih hAvars x₀]; exact h x₀
    | dia A ih =>
      apply Bool.eq_iff_iff.mpr; simp only [Formula.eval_dia_eq_true]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨⟨φ y, hφ_K y⟩, (ih hAvars y).symm.trans hy⟩, fun ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp y.property).2
      have hy_eq : y = ⟨φ x₀, hφ_K x₀⟩ := Subtype.ext hx₀.symm
      exact ⟨x₀, (ih hAvars x₀).trans (hy_eq ▸ hy)⟩
  obtain ⟨w₀⟩ := ‹Nonempty W›
  refine ⟨K, ⟨φ w₀, hφ_K w₀⟩, Finset.filter_subset _ _, exists_congr fun S ↦
    and_congr_right fun hS ↦ ⟨fun h y hA ↦ ?_, fun h x hA ↦ ?_⟩⟩
  · obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp y.property).2
    have hy : y = ⟨φ x₀, hφ_K x₀⟩ := Subtype.ext hx₀.symm; rw [hy] at hA ⊢
    obtain ⟨B, hB, he⟩ := h x₀ fun A hAm ↦
      (heval A (Hypersequent.vars_subset_of_ant hS hAm) x₀).trans (hA A hAm)
    exact ⟨B, hB, (heval B (Hypersequent.vars_subset_of_suc hS hB) x₀).symm.trans he⟩
  · obtain ⟨B, hB, he⟩ := h ⟨φ x, hφ_K x⟩ fun A hAm ↦
      (heval A (Hypersequent.vars_subset_of_ant hS hAm) x).symm.trans (hA A hAm)
    exact ⟨B, hB, (heval B (Hypersequent.vars_subset_of_suc hS hB) x).trans he⟩

/-- Universe invariance of hypersequent validity across arbitrary world universes `Type w`. -/
theorem Hypersequent.valid_iff_forall_univ (H : Hypersequent (Formula P)) :
    H.Valid ↔ ∀ (W : Type w) [Nonempty W] (val : P → W → Bool), H.HoldsIn val := by
  classical
  have : DecidableEq P := Classical.decEq P
  constructor
  · intro h W _ val
    obtain ⟨K, ⟨u₀, hu₀⟩, _, hiff⟩ := collapse_to_finset val H
    have : Nonempty {x : Finset P // x ∈ K} := ⟨⟨u₀, hu₀⟩⟩
    exact hiff.mpr (h {x : Finset P // x ∈ K} _)
  · intro h W₀ _ val₀
    obtain ⟨K, hKne, _, hiff⟩ := collapse_to_finset val₀ H
    let e := K.equivFin; let W' := ULift.{w, 0} (Fin K.card)
    have : Nonempty W' := ⟨⟨⟨0, Finset.Nonempty.card_pos hKne⟩⟩⟩
    let f : W' → {x : Finset P // x ∈ K} := fun x ↦ e.symm x.down
    exact hiff.mpr ((holdsIn_of_surjective f (fun y ↦ ⟨⟨e y⟩, e.symm_apply_apply y⟩) _ H).mp
      (h W' _))

/-- Universe invariance of single-formula validity across arbitrary world universes `Type w`. -/
theorem Formula.valid_iff_forall_univ (A : Formula P) :
    A.Valid ↔ ∀ (W : Type w) [Nonempty W] (val : P → W → Bool) (w : W), A.eval val w = true := by
  rw [Formula.valid_def, Hypersequent.valid_iff_forall_univ.{u, w}]; simp

private def evalFinset {U : Type*} (mem : P → U → Bool) (worlds : Finset U) (u : U) :
    Formula P → Bool
  | .var p => mem p u | .non A => !evalFinset mem worlds u A
  | .and A B => evalFinset mem worlds u A && evalFinset mem worlds u B
  | .or A B => evalFinset mem worlds u A || evalFinset mem worlds u B
  | .imp A B => !evalFinset mem worlds u A || evalFinset mem worlds u B
  | .box A => worlds.fold (· && ·) true fun y ↦ evalFinset mem worlds y A
  | .dia A => worlds.fold (· || ·) false fun y ↦ evalFinset mem worlds y A

private lemma evalFinset_eq_eval {U : Type*} (mem : P → U → Bool) (worlds : Finset U)
    (w : {u : U // u ∈ worlds}) (A : Formula P) :
    evalFinset mem worlds w.val A = A.eval (fun p (y : {u : U // u ∈ worlds}) ↦ mem p y.val) w := by
  induction A generalizing w with
  | var p => rfl
  | non A ih => simp [evalFinset, ih w]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB => simp [evalFinset, ihA w, ihB w]
  | box A ih =>
    apply Bool.eq_iff_iff.mpr; simp only [evalFinset, fold_and_eq_true, Formula.eval_box_eq_true]
    exact ⟨fun h y ↦ (ih y).symm.trans (h y.val y.property), fun h y hy ↦ (ih ⟨y, hy⟩).trans (h ⟨y,
      hy⟩)⟩
  | dia A ih =>
    apply Bool.eq_iff_iff.mpr; simp only [evalFinset, fold_or_eq_true, Formula.eval_dia_eq_true]
    exact ⟨fun ⟨y, hy, he⟩ ↦ ⟨⟨y, hy⟩, (ih ⟨y, hy⟩).symm.trans he⟩,
      fun ⟨y, he⟩ ↦ ⟨y.val, y.property, (ih y).trans he⟩⟩

section Decidability

variable [DecidableEq P]

private def hyperHoldsFinset (H : Hypersequent (Formula P)) (K : Finset (Finset P)) : Bool :=
  let mem : P → Finset P → Bool := fun p u ↦ decide (p ∈ u)
  H.toFinset.fold (· || ·) false fun S ↦ K.fold (· && ·) true fun u ↦
    !(S.ant.toFinset.fold (· && ·) true fun A ↦ evalFinset mem K u A) ||
      (S.suc.toFinset.fold (· || ·) false fun B ↦ evalFinset mem K u B)

private lemma hyperHoldsFinset_eq_true_iff (H : Hypersequent (Formula P))
    (K : Finset (Finset P)) :
    hyperHoldsFinset H K = true ↔
      H.HoldsIn (fun p (u : {x : Finset P // x ∈ K}) ↦ decide (p ∈ u.val)) := by
  simp only [hyperHoldsFinset, fold_or_eq_true, fold_and_eq_true, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, Multiset.mem_toFinset, Hypersequent.holdsIn_iff,
    Sequent.holdsIn_iff, Sequent.holdsAt_iff]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ⟨fun h y hA ↦ ?_, fun h u hu ↦ ?_⟩
  · rcases h y.val y.property with hnot | ⟨B, hB, he⟩
    · exact Bool.noConfusion (hnot.symm.trans ((fold_and_eq_true _ _).mpr fun A hAm ↦
        (evalFinset_eq_eval _ K y A).trans (hA A (Multiset.mem_toFinset.mp hAm))))
    · exact ⟨B, hB, (evalFinset_eq_eval _ K y B).symm.trans he⟩
  · by_cases hA : S.ant.toFinset.fold (· && ·) true
        (fun A ↦ evalFinset (fun p x ↦ decide (p ∈ x)) K u A) = true
    · rw [fold_and_eq_true] at hA
      obtain ⟨B, hB, he⟩ := h ⟨u, hu⟩ fun A hAm ↦
        (evalFinset_eq_eval _ K ⟨u, hu⟩ A).symm.trans (hA A (Multiset.mem_toFinset.mpr hAm))
      exact Or.inr ⟨B, hB, (evalFinset_eq_eval _ K ⟨u, hu⟩ B).trans he⟩
    · exact Or.inl (Bool.eq_false_iff.mpr hA)

/-- Computable decision procedure for $\mathbf{S5}$ hypersequent validity. -/
def decideHyper (H : Hypersequent (Formula P)) : Bool :=
  (H.vars.powerset.powerset.filter Finset.Nonempty).fold (· && ·) true (hyperHoldsFinset H)

/-- Computable decision procedure for $\mathbf{S5}$ formula validity. -/
def decideFormula (A : Formula P) : Bool :=
  decideHyper ({⟨0, {A}⟩} : Hypersequent (Formula P))

lemma decideFormula_def (A : Formula P) :
    decideFormula A = decideHyper ({⟨0, {A}⟩} : Hypersequent (Formula P)) := by rfl

/-- Correctness of `RestallS5.decideHyper` with respect to `Hypersequent.Valid`. -/
theorem decideHyper_eq_true_iff (H : Hypersequent (Formula P)) :
    decideHyper H = true ↔ H.Valid := by
  rw [decideHyper, fold_and_eq_true]; constructor
  · intro h W _ val
    obtain ⟨K, hKne, hKsub, hiff⟩ := collapse_to_finset val H
    exact hiff.mpr ((hyperHoldsFinset_eq_true_iff H K).mp
      (h K (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKsub, hKne⟩)))
  · intro h K hK
    obtain ⟨u₀, hu₀⟩ := (Finset.mem_filter.mp hK).2
    have : Nonempty {x : Finset P // x ∈ K} := ⟨⟨u₀, hu₀⟩⟩
    exact (hyperHoldsFinset_eq_true_iff H K).mpr (h {x : Finset P // x ∈ K} _)

/-- Correctness of `RestallS5.decideFormula` with respect to `Formula.Valid`. -/
theorem decideFormula_eq_true_iff (A : Formula P) :
    decideFormula A = true ↔ A.Valid := decideHyper_eq_true_iff _

/-- Computable decidability of $\mathbf{S5}$ hypersequent validity. -/
instance instDecidableHyperValid (H : Hypersequent (Formula P)) : Decidable H.Valid :=
  decidable_of_iff (decideHyper H = true) (decideHyper_eq_true_iff H)

/-- Decidability of hypersequent provability (with or without cut). -/
instance instDecidableHyperProves (w : Bool) (H : Hypersequent (Formula P)) :
    Decidable (Proves w H) := decidable_of_iff H.Valid (proves_iff_valid w H).symm

/-- Computable decidability of $\mathbf{S5}$ formula validity. -/
instance instDecidableFormulaValid (A : Formula P) : Decidable A.Valid :=
  decidable_of_iff (decideFormula A = true) (decideFormula_eq_true_iff A)

/-- Decidability of single-formula provability (with or without cut). -/
instance instDecidableFormulaProves (w : Bool) (A : Formula P) :
    Decidable (Proves w ({⟨0, {A}⟩} : Hypersequent (Formula P))) :=
  decidable_of_iff A.Valid (proves_singleton_iff_valid w A).symm

end Decidability
end CollapseAndDecidability

/-! ### Canonical $\mathbf{S5}$ Examples and Non-Vacuity -/

section Examples

variable {P : Type u}

/-- Cut-free derivation of the modal $\mathrm{T}$ schema `□ A → A`. -/
theorem proves_axiomT (A : Formula P) :
    Proves false ({⟨0, {.imp (.box A) A}⟩} : Hypersequent (Formula P)) := by
  refine ⟨Deriv.impR (.box A) A ?_⟩
  have d₁ : Deriv false (⟨{.box A}, 0⟩ ::ₘ ⟨0, {A}⟩ ::ₘ 0) :=
    Deriv.cast (by simp) ((Deriv.axGen A).boxL A)
  exact Deriv.cast (by simp) d₁.merge

/-- Cut-free derivation of the modal $5$ schema `◇ A → □ ◇ A`. -/
theorem proves_axiom5 (A : Formula P) :
    Proves false ({⟨0, {.imp (.dia A) (.box (.dia A))}⟩} : Hypersequent (Formula P)) := by
  refine ⟨Deriv.impR (.dia A) (.box (.dia A)) ?_⟩
  have d₁ : Deriv false (⟨0, {.dia A}⟩ ::ₘ ⟨{A}, 0⟩ ::ₘ 0) :=
    Deriv.cast (by simp) ((Deriv.axGen A).diaR A)
  have d₂ : Deriv false (⟨0, {.dia A}⟩ ::ₘ ⟨{.dia A}, 0⟩ ::ₘ 0) :=
    Deriv.cast (by rw [Multiset.cons_swap]) ((Deriv.cast (by rw [Multiset.cons_swap]) d₁).diaL A)
  have d₃ : Deriv false (⟨{.dia A}, 0⟩ ::ₘ ⟨0, {.box (.dia A)}⟩ ::ₘ 0) :=
    Deriv.cast (by rw [Multiset.cons_swap]) (d₂.boxR (.dia A))
  exact Deriv.cast (by simp) d₃.merge

/-- Countermodel showing `p → □ p` is not $\mathbf{S5}$-valid. -/
theorem not_valid_necessitation (p : P) : ¬ Formula.Valid (.imp (.var p) (.box (.var p))) := by
  intro hv; rw [Formula.valid_iff] at hv
  have h := hv (ULift.{u} Bool) (fun _ x ↦ x.down) ⟨true⟩
  simp only [Formula.eval_imp, Formula.eval_var, Bool.not_true, Bool.false_or,
    Formula.eval_box_eq_true] at h
  exact Bool.noConfusion (h ⟨false⟩)

/-- Non-vacuity witness: there exists a valid $\mathbf{S5}$ formula over any nonempty atom type. -/
theorem exists_valid_formula [Nonempty P] : ∃ A : Formula P, A.Valid :=
  let ⟨p⟩ := ‹Nonempty P›; ⟨.imp (.box (.var p)) (.var p), (proves_axiomT (.var p)).sound⟩

/-- Non-triviality witness: there exists an invalid formula over any nonempty atom type. -/
theorem exists_invalid_formula [Nonempty P] : ∃ A : Formula P, ¬ A.Valid :=
  let ⟨p⟩ := ‹Nonempty P›; ⟨.imp (.var p) (.box (.var p)), not_valid_necessitation p⟩

end Examples

end RestallS5
