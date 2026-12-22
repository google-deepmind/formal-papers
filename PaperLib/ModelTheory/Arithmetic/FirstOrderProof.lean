/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Satisfiability
public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.ModelTheory.Syntax.BoundedOperations

/-!
# Hilbert-Style First-Order Proof Calculus Compatibility and `substBound` Helpers

This module provides `substBound`-based variable weakening/substitution (`weakenLast`, `substLast`,
`impOfFin`), the inductive logical axiom classifier `IsLogicalAxiom`, linear proof sequences
(`HilbertProofStep`, `HilbertProofSeq`), and derived rules factored onto the canonical Hilbert
calculus `FirstOrder.Language.Theory.Provable` from
`PaperLib.ModelTheory.Decidability.ProofSystem`.

## Main declarations

- `PaperLib.FirstOrder.Language.BoundedFormula`: `substBound_id`, `substBound_substBound`,
  `weakenLast`, `substLast`, `impOfFin`, realization laws, and bridge lemmas
  (`weakenLast_eq_liftAt`, `substLast_eq_substIdxLast`, `impOfFin_eq_foldr_imp`).
- `PaperLib.FirstOrder.Language.IsLogicalAxiom`: propositional (`propK`, `propS`, `propDN`),
  quantifier (`allDist`, `allVac`, `allNonempty`, `allInst`), and equality (`eqRefl`, `eqSymm`,
  `eqTrans`, `eqFunc`, `eqRel`) schemas; `onLHom`, `realize`.
- `PaperLib.FirstOrder.Language.Theory`: `HilbertProves` (defined as
  `FirstOrder.Language.Theory.Provable`), `HilbertProofStep`, `HilbertProofSeq`,
  `hilbertProves_iff_exists_proofSeq`, `IsSyntacticallyConsistent`, derived rules,
  `hilbertProves_iff_exists_finset_subset`, `HilbertProves.sound`, `HilbertProves.models`,
  `IsSatisfiable.isSyntacticallyConsistent`, `isSyntacticallyConsistent_iff_isSatisfiable`, and
  `hilbertProves_iff_models`.

## References

- K. Gödel, *Die Vollständigkeit der Axiome des logischen Funktionenkalküls* (1930),
  doi:10.1007/bf01696781.
- L. Henkin, *The completeness of the first-order functional calculus* (doi:10.2307/2267044).
- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed. (doi:10.1016/c2009-0-22107-6).
- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990 (ISBN 9780444880543).
- D. Hilbert and P. Bernays, *Grundlagen der Mathematik I* (doi:10.1007/978-3-642-86894-8).
* Alexei Lisitsa, *Stable Andrews-Curtis trivialization of AK(3) revisited. A case study using
  automated deduction*, arXiv:2501.18601 (2025) (CC BY 4.0).
-/

public section

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ### 1. Bound-Variable Weakening, Last-Variable Substitution, and Iterated Implication -/

namespace BoundedFormula

open PaperLib.FirstOrder.BoundedFormula
  (substBound substBound_raw_rel substBound_imp substBound_all realize_substBound)

section SubstHelpers

variable {L : Language} {α : Type*}

private lemma substBound_equal {n m : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin m)) : substBound (.equal t₁ t₂) σ =
    .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
      (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl

private lemma substBound_rel {n m l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin m)) : substBound (.rel R ts) σ =
    .rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl

private lemma term_subst_var {β : Type*} (t : L.Term β) : t.subst Term.var = t := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.subst, ih]

private lemma term_subst_subst {β γ δ : Type*} (t : L.Term β) (σ : β → L.Term γ)
    (τ : γ → L.Term δ) : (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.subst, ih]

private lemma term_relabel_eq_subst {β γ : Type*} (t : L.Term β) (g : β → γ) :
    t.relabel g = t.subst (Term.var ∘ g) := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.relabel, Term.subst, ih]

private lemma term_relabel_subst {β γ δ : Type*} (t : L.Term β) (g : β → γ)
    (σ : γ → L.Term δ) : (t.relabel g).subst σ = t.subst (σ ∘ g) := by
  rw [term_relabel_eq_subst, term_subst_subst]; rfl

private lemma term_subst_relabel {β γ δ : Type*} (t : L.Term β) (σ : β → L.Term γ)
    (g : γ → δ) : (t.subst σ).relabel g = t.subst (fun x ↦ (σ x).relabel g) := by
  simp only [term_relabel_eq_subst, term_subst_subst]

/-- Substituting the identity bound-variable assignment leaves a bounded formula unchanged. -/
@[simp]
theorem substBound_id {n : ℕ} (φ : L.BoundedFormula α n) :
    substBound φ (fun i : Fin n ↦ Term.var (.inr i)) = φ := by
  have hv : ∀ k, Sum.elim (Term.var ∘ Sum.inl) (fun i : Fin k ↦ Term.var (.inr i)) =
      (Term.var : α ⊕ Fin k → L.Term (α ⊕ Fin k)) := fun _ ↦ by ext (_ | _) <;> rfl
  induction φ with
  | falsum => rfl
  | @equal k _ _ => rw [substBound_equal, hv k, term_subst_var, term_subst_var]
  | @rel k _ _ _ => simp only [substBound_rel, hv k, term_subst_var]
  | imp _ _ ih₁ ih₂ => rw [substBound_imp, ih₁, ih₂]
  | @all k _ ih =>
    rw [substBound_all]
    have hsnoc : PaperLib.FirstOrder.BoundedFormula.liftBoundSubst
        (fun i : Fin k ↦ (Term.var (.inr i) : L.Term (α ⊕ Fin k))) =
        (fun i : Fin (k + 1) ↦ Term.var (.inr i)) := by
      funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Term.relabel]) i
    rw [hsnoc, ih]

/-- Composition law for simultaneous bound-variable substitution
`PaperLib.FirstOrder.BoundedFormula.substBound`. -/
theorem substBound_substBound {n m l : ℕ} (φ : L.BoundedFormula α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) (τ : Fin m → L.Term (α ⊕ Fin l)) :
    substBound (substBound φ σ) τ =
      substBound φ (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) := by
  have hc : ∀ {k m l} (σ : Fin k → L.Term (α ⊕ Fin m)) (τ : Fin m → L.Term (α ⊕ Fin l)),
      (fun x : α ⊕ Fin k ↦
        (Sum.elim (Term.var ∘ Sum.inl) σ x).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) =
      Sum.elim (Term.var ∘ Sum.inl)
        (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) := fun _ _ ↦ by ext (_ | _) <;> rfl
  induction φ generalizing m l with
  | falsum => rfl
  | equal _ _ => simp only [substBound_equal, term_subst_subst, hc]
  | rel _ _ => simp only [substBound_rel, term_subst_subst, hc]
  | imp _ _ ih₁ ih₂ => simp only [substBound_imp, ih₁, ih₂]
  | @all _ _ ih =>
    simp only [substBound_all, ih]; congr 2; funext i
    refine Fin.lastCases (by simp [PaperLib.FirstOrder.BoundedFormula.liftBoundSubst, Term.subst])
      (fun _ ↦ ?_) i
    simp only [PaperLib.FirstOrder.BoundedFormula.liftBoundSubst, Fin.snoc_castSucc,
      term_relabel_subst, term_subst_relabel]
    congr 1; funext x; cases x with | inl _ => rfl | inr _ => simp [Sum.map]

/-- Weakens `φ : L.BoundedFormula α k` to arity `k + 1` by adjoining an unused last variable. -/
@[expose]
def weakenLast {k : ℕ} (φ : L.BoundedFormula α k) : L.BoundedFormula α (k + 1) :=
  substBound φ (fun i : Fin k ↦ &(Fin.castSucc i))

/-- Definitional equation unfolding `BoundedFormula.weakenLast`. -/
theorem weakenLast_def {k : ℕ} (φ : L.BoundedFormula α k) :
    weakenLast φ = substBound φ (fun i : Fin k ↦ &(Fin.castSucc i)) := rfl

/-- Realization of `BoundedFormula.weakenLast` drops the last bound variable. -/
@[simp, grind =]
theorem realize_weakenLast {M : Type*} [L.Structure M] {k : ℕ} (φ : L.BoundedFormula α k)
    (v : α → M) (xs : Fin (k + 1) → M) :
    (weakenLast φ).Realize v xs ↔ φ.Realize v (xs ∘ Fin.castSucc) := by
  rw [weakenLast_def, realize_substBound]; rfl

@[simp, grind =] theorem weakenLast_falsum {k : ℕ} :
    weakenLast (⊥ : L.BoundedFormula α k) = (⊥ : L.BoundedFormula α (k + 1)) := rfl

@[simp, grind =] theorem weakenLast_imp {k : ℕ} (φ ψ : L.BoundedFormula α k) :
    weakenLast (φ ⟹ ψ) = weakenLast φ ⟹ weakenLast ψ := rfl

@[simp, grind =] theorem weakenLast_not {k : ℕ} (φ : L.BoundedFormula α k) :
    weakenLast (∼φ) = ∼(weakenLast φ) := rfl

private lemma substBound_liftAt_aux :
    ∀ {k m : ℕ}, m ≤ k → ∀ (φ : L.BoundedFormula α k),
      substBound φ (fun i : Fin k ↦
        &(if (i : ℕ) < m then Fin.castAdd 1 i else Fin.addNat i 1)) = φ.liftAt 1 m := by
  intro k m hm φ
  have hterm : ∀ {k m : ℕ} (t : L.Term (α ⊕ Fin k)),
      t.subst (Sum.elim (Term.var ∘ Sum.inl) (fun i : Fin k ↦
        &(if (i : ℕ) < m then Fin.castAdd 1 i else Fin.addNat i 1))) = t.liftAt 1 m := by
    intro k m t
    rw [Term.liftAt, term_relabel_eq_subst]; congr 1; funext x
    cases x with | inl _ => rfl | inr _ => rfl
  induction φ generalizing m with
  | falsum => rfl
  | equal _ _ =>
    simp only [substBound_equal, _root_.FirstOrder.Language.BoundedFormula.liftAt,
      _root_.FirstOrder.Language.BoundedFormula.mapTermRel]
    rw [hterm, hterm]
  | rel _ _ =>
    simp only [substBound_rel, _root_.FirstOrder.Language.BoundedFormula.liftAt,
      _root_.FirstOrder.Language.BoundedFormula.mapTermRel]
    congr 1; funext i; exact hterm _
  | imp _ _ ih₁ ih₂ =>
    simp only [substBound_imp, _root_.FirstOrder.Language.BoundedFormula.liftAt,
      _root_.FirstOrder.Language.BoundedFormula.mapTermRel] at ih₁ ih₂ ⊢
    exact congrArg₂ _root_.FirstOrder.Language.BoundedFormula.imp (ih₁ hm) (ih₂ hm)
  | @all k φ ih =>
    change (substBound φ _).all =
      ((φ.liftAt 1 m).castLE (by omega)).all
    rw [_root_.FirstOrder.Language.BoundedFormula.castLE_rfl, ← ih (hm.trans (Nat.le_succ k))]
    congr 2; funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hnot : ¬ ((Fin.last k : ℕ) < m) := by simp; omega
      simp only [PaperLib.FirstOrder.BoundedFormula.liftBoundSubst_last, hnot, ↓reduceIte]
      rfl
    · simp only [PaperLib.FirstOrder.BoundedFormula.liftBoundSubst_castSucc, Fin.val_castSucc]
      split_ifs <;> rfl

/-- `BoundedFormula.weakenLast` agrees with Mathlib's `BoundedFormula.liftAt 1 k`. -/
theorem weakenLast_eq_liftAt {k : ℕ} (φ : L.BoundedFormula α k) :
    weakenLast φ = φ.liftAt 1 k := by
  rw [weakenLast_def, ← substBound_liftAt_aux le_rfl φ]
  congr 1; funext i; simp [i.isLt]; rfl

/-- Substitutes `t` for the last bound variable (`Fin.last k`) of `φ`. -/
@[expose]
def substLast {k : ℕ} (φ : L.BoundedFormula α (k + 1)) (t : L.Term (α ⊕ Fin k)) :
    L.BoundedFormula α k :=
  substBound φ (Fin.snoc (fun i : Fin k ↦ &i) t)

/-- Definitional equation unfolding `BoundedFormula.substLast`. -/
theorem substLast_def {k : ℕ} (φ : L.BoundedFormula α (k + 1)) (t : L.Term (α ⊕ Fin k)) :
    substLast φ t = substBound φ (Fin.snoc (fun i : Fin k ↦ &i) t) := rfl

/-- Realization of `BoundedFormula.substLast` evaluates the last bound variable at `t`. -/
@[simp, grind =]
theorem realize_substLast {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula α (k + 1)) (t : L.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (substLast φ t).Realize v xs ↔ φ.Realize v (Fin.snoc xs (t.realize (Sum.elim v xs))) := by
  rw [substLast_def, realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize v) ?_)
  funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

@[simp, grind =] theorem substLast_falsum {k : ℕ} (t : L.Term (α ⊕ Fin k)) :
    substLast (⊥ : L.BoundedFormula α (k + 1)) t = (⊥ : L.BoundedFormula α k) := rfl

@[simp, grind =] theorem substLast_imp {k : ℕ} (φ ψ : L.BoundedFormula α (k + 1))
    (t : L.Term (α ⊕ Fin k)) : substLast (φ ⟹ ψ) t = substLast φ t ⟹ substLast ψ t := rfl

@[simp, grind =] theorem substLast_not {k : ℕ} (φ : L.BoundedFormula α (k + 1))
    (t : L.Term (α ⊕ Fin k)) : substLast (∼φ) t = ∼(substLast φ t) := rfl

/-- Substituting any term for the fresh last bound variable of `weakenLast φ` recovers `φ`. -/
@[simp, grind =]
theorem substLast_weakenLast {k : ℕ} (φ : L.BoundedFormula α k) (t : L.Term (α ⊕ Fin k)) :
    substLast (weakenLast φ) t = φ := by
  rw [weakenLast_def, substLast_def, substBound_substBound]
  simp [Term.subst]

private lemma substIdx_eq_substBound {k : ℕ} (u : L.Term (Empty ⊕ Fin k)) :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : L.BoundedFormula Empty (n + 1)),
      _root_.FirstOrder.Language.BoundedFormula.substIdx hk φ u =
        substBound φ (fun i : Fin (n + 1) ↦
          _root_.FirstOrder.Language.substIdxVar hk u (.inr i)) := by
  intro n hk φ
  have helim : ∀ {n : ℕ} (hk : k ≤ n),
      Sum.elim (Term.var ∘ Sum.inl)
        (fun i : Fin (n + 1) ↦ _root_.FirstOrder.Language.substIdxVar hk u (.inr i)) =
        _root_.FirstOrder.Language.substIdxVar hk u := fun _ ↦ by
    funext x; rcases x with e | _
    · exact e.elim
    · rfl
  have hgen : ∀ (m : ℕ) (ψ : L.BoundedFormula Empty m) (n : ℕ) (hm : m = n + 1) (hk : k ≤ n),
      _root_.FirstOrder.Language.BoundedFormula.substIdx hk (hm ▸ ψ) u =
        substBound (hm ▸ ψ) (fun i : Fin (n + 1) ↦
          _root_.FirstOrder.Language.substIdxVar hk u (.inr i)) := by
    intro m ψ; induction ψ with
    | falsum =>
      intro n hm _; cases hm
      simp only [show (BoundedFormula.falsum : L.BoundedFormula Empty _) = ⊥ from rfl,
        PaperLib.FirstOrder.BoundedFormula.substBound_falsum]
      exact _root_.FirstOrder.Language.BoundedFormula.substIdx_falsum _ u
    | equal _ _ =>
      intro n hm hk; subst hm
      simp only [_root_.FirstOrder.Language.BoundedFormula.substIdx_equal,
        _root_.FirstOrder.Language.Term.substIdx, substBound_equal, helim hk]
    | rel _ _ =>
      intro n hm hk; subst hm
      simp only [_root_.FirstOrder.Language.BoundedFormula.substIdx_rel,
        _root_.FirstOrder.Language.Term.substIdx, substBound_rel, helim hk]
    | imp _ _ ih₁ ih₂ =>
      intro n hm hk; subst hm
      simp only [_root_.FirstOrder.Language.BoundedFormula.substIdx_imp, substBound_imp,
        ih₁ n rfl hk, ih₂ n rfl hk]
    | all _ ih =>
      intro n hm hk; subst hm
      simp only [_root_.FirstOrder.Language.BoundedFormula.substIdx_all, substBound_all]
      rw [ih (n + 1) rfl (hk.trans (Nat.le_succ n))]; congr 2; funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [_root_.FirstOrder.Language.substIdxVar,
          PaperLib.FirstOrder.BoundedFormula.liftBoundSubst_last]
        split_ifs with h1 h2
        · exfalso; simp at h1; omega
        · exfalso; simp at h2; omega
        · exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by simp))
      · simp only [PaperLib.FirstOrder.BoundedFormula.liftBoundSubst_castSucc,
          _root_.FirstOrder.Language.substIdxVar, Fin.val_castSucc]
        split_ifs with hlt heq
        · rfl
        · rw [Term.relabel_relabel]; congr 2; ext x; cases x <;> rfl
        · rfl
  exact hgen (n + 1) φ n rfl hk

/-- `BoundedFormula.substLast` on closed-free-variable formulas agrees with `substIdxLast`. -/
theorem substLast_eq_substIdxLast {k : ℕ} (φ : L.BoundedFormula Empty (k + 1))
    (t : L.Term (Empty ⊕ Fin k)) :
    substLast φ t = _root_.FirstOrder.Language.BoundedFormula.substIdxLast φ t := by
  rw [substLast_def, _root_.FirstOrder.Language.BoundedFormula.substIdxLast_def,
    substIdx_eq_substBound t le_rfl φ]
  congr 1; funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last, _root_.FirstOrder.Language.substIdxVar]
    split_ifs with hlt heq
    · exfalso; simp at hlt
    · rw [term_relabel_eq_subst]
      have hid : (Term.var ∘ Sum.map id (Fin.castLE (le_refl k)) :
          Empty ⊕ Fin k → L.Term (Empty ⊕ Fin k)) = Term.var := by
        funext x; cases x <;> rfl
      rw [hid, term_subst_var]
    · exfalso; simp at heq
  · simp [Fin.snoc_castSucc, _root_.FirstOrder.Language.substIdxVar, j.isLt]

/-- Right-nested iterated implication `(φs 0 ⟹ φs 1 ⟹ ⋯ ⟹ ψ)` over a finite tuple of
formulas. -/
@[expose]
def impOfFin {k : ℕ} :
    ∀ {n : ℕ}, (Fin n → L.BoundedFormula α k) → L.BoundedFormula α k → L.BoundedFormula α k
  | 0, _, ψ => ψ
  | _ + 1, φs, ψ => φs 0 ⟹ impOfFin (fun i ↦ φs i.succ) ψ

@[simp, grind =] theorem impOfFin_zero {k : ℕ} (φs : Fin 0 → L.BoundedFormula α k)
    (ψ : L.BoundedFormula α k) : impOfFin φs ψ = ψ := rfl

@[simp, grind =] theorem impOfFin_succ {k n : ℕ} (φs : Fin (n + 1) → L.BoundedFormula α k)
    (ψ : L.BoundedFormula α k) :
    impOfFin φs ψ = (φs 0 ⟹ impOfFin (fun i ↦ φs i.succ) ψ) := rfl

/-- Realization of `BoundedFormula.impOfFin`. -/
@[simp, grind =]
theorem realize_impOfFin {M : Type*} [L.Structure M] {k n : ℕ}
    (φs : Fin n → L.BoundedFormula α k) (ψ : L.BoundedFormula α k) (v : α → M) (xs : Fin k → M) :
    (impOfFin φs ψ).Realize v xs ↔ (∀ i, (φs i).Realize v xs) → ψ.Realize v xs := by
  induction n with
  | zero => exact ⟨fun h _ ↦ h, fun h ↦ h finZeroElim⟩
  | succ _ ih =>
    simp only [impOfFin_succ, _root_.FirstOrder.Language.BoundedFormula.realize_imp, ih]
    exact ⟨fun h hall ↦ h (hall 0) (fun i ↦ hall i.succ), fun h h0 hs ↦ h (Fin.cases h0 hs)⟩

/-- `impOfFin` agrees with `List.foldr BoundedFormula.imp` over `List.ofFn`. -/
theorem impOfFin_eq_foldr_imp {k n : ℕ} (φs : Fin n → L.BoundedFormula α k)
    (ψ : L.BoundedFormula α k) :
    impOfFin φs ψ = (List.ofFn φs).foldr _root_.FirstOrder.Language.BoundedFormula.imp ψ := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [impOfFin_succ, List.ofFn_succ, ih]

end SubstHelpers

end BoundedFormula

section LHomSubst

open PaperLib.FirstOrder.BoundedFormula (substBound substBound_imp substBound_all)

variable {L L' : Language} (g : L →ᴸ L')

private lemma onTerm_relabel {α β : Type*} (t : L.Term α) (f : α → β) :
    g.onTerm (t.relabel f) = (g.onTerm t).relabel f := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.relabel, LHom.onTerm, ih]

private lemma onTerm_subst {α β : Type*} (t : L.Term α) (σ : α → L.Term β) :
    g.onTerm (t.subst σ) = (g.onTerm t).subst (fun x ↦ g.onTerm (σ x)) := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.subst, LHom.onTerm, ih]

private lemma onBoundedFormula_substBound {α : Type*} {n m : ℕ} (φ : L.BoundedFormula α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    g.onBoundedFormula (substBound φ σ) =
      substBound (g.onBoundedFormula φ) (fun i ↦ g.onTerm (σ i)) := by
  have hc : ∀ {k m} (σ : Fin k → L.Term (α ⊕ Fin m)),
      (fun x : α ⊕ Fin k ↦ g.onTerm (Sum.elim (Term.var ∘ Sum.inl) σ x)) =
      Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ g.onTerm (σ i)) := fun _ ↦ by ext (_ | _) <;> rfl
  induction φ generalizing m with
  | falsum => rfl
  | equal _ _ =>
    simp only [BoundedFormula.substBound_equal, LHom.onBoundedFormula, Term.bdEqual, onTerm_subst,
      hc]
  | rel _ _ =>
    simp only [BoundedFormula.substBound_rel, LHom.onBoundedFormula, Relations.boundedFormula,
      Function.comp_def, onTerm_subst]
    congr 1; funext _; congr 1; funext x; cases x <;> rfl
  | imp _ _ ih₁ ih₂ => simp only [substBound_imp, LHom.onBoundedFormula, ih₁, ih₂]
  | @all _ _ ih =>
    simp only [substBound_all, LHom.onBoundedFormula, ih]; congr 2; funext i
    exact Fin.lastCases (by simp [PaperLib.FirstOrder.BoundedFormula.liftBoundSubst, LHom.onTerm])
      (fun _ ↦ by simp [PaperLib.FirstOrder.BoundedFormula.liftBoundSubst, onTerm_relabel]) i

private lemma onBoundedFormula_weakenLast {α : Type*} {k : ℕ} (φ : L.BoundedFormula α k) :
    g.onBoundedFormula (BoundedFormula.weakenLast φ) =
      BoundedFormula.weakenLast (g.onBoundedFormula φ) := by
  simpa [BoundedFormula.weakenLast_def, LHom.onTerm] using
    onBoundedFormula_substBound g φ (fun i : Fin k ↦ &(Fin.castSucc i))

private lemma onBoundedFormula_substLast {α : Type*} {k : ℕ}
    (φ : L.BoundedFormula α (k + 1)) (t : L.Term (α ⊕ Fin k)) :
    g.onBoundedFormula (BoundedFormula.substLast φ t) =
      BoundedFormula.substLast (g.onBoundedFormula φ) (g.onTerm t) := by
  rw [BoundedFormula.substLast_def, BoundedFormula.substLast_def, onBoundedFormula_substBound]
  congr 1; funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [LHom.onTerm]) i

private lemma onBoundedFormula_impOfFin {α : Type*} {k n : ℕ}
    (φs : Fin n → L.BoundedFormula α k) (ψ : L.BoundedFormula α k) :
    g.onBoundedFormula (BoundedFormula.impOfFin φs ψ) =
      BoundedFormula.impOfFin (fun i ↦ g.onBoundedFormula (φs i)) (g.onBoundedFormula ψ) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [BoundedFormula.impOfFin_succ, LHom.onBoundedFormula, ih]

end LHomSubst

/-! ### 2. Logical Axiom Schemas, Canonical Provability Wrapper, and Proof Sequences -/

/-- Hilbert-style first-order logical axiom schemas on `L.BoundedFormula Empty k`: propositional
(`propK`, `propS`, `propDN`), quantifier (`allDist`, `allVac`, `allNonempty`, `allInst`), and
equality (`eqRefl`, `eqSymm`, `eqTrans`, `eqFunc`, `eqRel`). -/
inductive IsLogicalAxiom {L : Language} : ∀ {k : ℕ}, L.BoundedFormula Empty k → Prop
  | propK {k : ℕ} (φ ψ : L.BoundedFormula Empty k) : IsLogicalAxiom (φ ⟹ ψ ⟹ φ)
  | propS {k : ℕ} (φ ψ χ : L.BoundedFormula Empty k) :
      IsLogicalAxiom ((φ ⟹ ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ φ ⟹ χ)
  | propDN {k : ℕ} (φ : L.BoundedFormula Empty k) : IsLogicalAxiom (∼∼φ ⟹ φ)
  | allDist {k : ℕ} (φ ψ : L.BoundedFormula Empty (k + 1)) :
      IsLogicalAxiom ((∀' (φ ⟹ ψ)) ⟹ (∀' φ) ⟹ ∀' ψ)
  | allVac {k : ℕ} (φ : L.BoundedFormula Empty k) :
      IsLogicalAxiom (φ ⟹ ∀' BoundedFormula.weakenLast φ)
  | allNonempty {k : ℕ} (φ : L.BoundedFormula Empty k) :
      IsLogicalAxiom ((∀' BoundedFormula.weakenLast φ) ⟹ φ)
  | allInst {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (t : L.Term (Empty ⊕ Fin k)) :
      IsLogicalAxiom ((∀' φ) ⟹ BoundedFormula.substLast φ t)
  | eqRefl {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) : IsLogicalAxiom (t =' t)
  | eqSymm {k : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin k)) : IsLogicalAxiom ((t₁ =' t₂) ⟹ t₂ =' t₁)
  | eqTrans {k : ℕ} (t₁ t₂ t₃ : L.Term (Empty ⊕ Fin k)) :
      IsLogicalAxiom ((t₁ =' t₂) ⟹ (t₂ =' t₃) ⟹ t₁ =' t₃)
  | eqFunc {k n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term (Empty ⊕ Fin k)) :
      IsLogicalAxiom
        (BoundedFormula.impOfFin (fun i ↦ ts₁ i =' ts₂ i) (Term.func f ts₁ =' Term.func f ts₂))
  | eqRel {k n : ℕ} (R : L.Relations n) (ts₁ ts₂ : Fin n → L.Term (Empty ⊕ Fin k)) :
      IsLogicalAxiom
        (BoundedFormula.impOfFin (fun i ↦ ts₁ i =' ts₂ i)
          (_root_.FirstOrder.Language.BoundedFormula.rel R ts₁ ⟹
            _root_.FirstOrder.Language.BoundedFormula.rel R ts₂))

/-- Language homomorphisms preserve `IsLogicalAxiom`. -/
theorem IsLogicalAxiom.onLHom {L L' : Language} (g : L →ᴸ L') {k : ℕ}
    {φ : L.BoundedFormula Empty k} (h : IsLogicalAxiom φ) :
    IsLogicalAxiom (g.onBoundedFormula φ) := by
  cases h with
  | propK _ _ => exact .propK _ _
  | propS _ _ _ => exact .propS _ _ _
  | propDN _ => exact .propDN _
  | allDist _ _ => exact .allDist _ _
  | allVac _ => simpa [LHom.onBoundedFormula, onBoundedFormula_weakenLast] using .allVac _
  | allNonempty _ => simpa [LHom.onBoundedFormula, onBoundedFormula_weakenLast] using .allNonempty _
  | allInst _ _ => simpa [LHom.onBoundedFormula, onBoundedFormula_substLast] using .allInst _ _
  | eqRefl _ => exact .eqRefl _
  | eqSymm _ _ => exact .eqSymm _ _
  | eqTrans _ _ _ => exact .eqTrans _ _ _
  | eqFunc f ts₁ ts₂ =>
    simpa only [onBoundedFormula_impOfFin, Term.bdEqual, LHom.onBoundedFormula, LHom.onTerm] using
      IsLogicalAxiom.eqFunc (g.onFunction f) (fun i ↦ g.onTerm (ts₁ i)) (fun i ↦ g.onTerm (ts₂ i))
  | eqRel R ts₁ ts₂ =>
    simpa only [onBoundedFormula_impOfFin, Term.bdEqual, LHom.onBoundedFormula,
      Relations.boundedFormula, Function.comp_def] using
      IsLogicalAxiom.eqRel (g.onRelation R) (fun i ↦ g.onTerm (ts₁ i)) (fun i ↦ g.onTerm (ts₂ i))

namespace Theory

/-- Hilbert-style first-order provability of `φ : L.BoundedFormula Empty k` from `T : L.Theory`,
factored directly onto the canonical calculus `_root_.FirstOrder.Language.Theory.Provable`. -/
@[expose]
def HilbertProves {L : Language} (T : L.Theory) {k : ℕ} (φ : L.BoundedFormula Empty k) : Prop :=
  _root_.FirstOrder.Language.Theory.Provable T φ

namespace HilbertProves

/-- Theory-axiom rule for `HilbertProves`. -/
theorem ax {L : Language} {T : L.Theory} {σ : L.Sentence} (h : σ ∈ T) : HilbertProves T σ :=
  _root_.FirstOrder.Language.Theory.Provable.ax h

/-- Logical-axiom rule for `HilbertProves`. -/
theorem logicAx {L : Language} {T : L.Theory} {k : ℕ} {φ : L.BoundedFormula Empty k}
    (h : IsLogicalAxiom φ) : HilbertProves T φ := by
  cases h with
  | propK φ ψ => exact _root_.FirstOrder.Language.Theory.Provable.propK φ ψ
  | propS φ ψ χ => exact _root_.FirstOrder.Language.Theory.Provable.propS φ ψ χ
  | propDN φ => exact _root_.FirstOrder.Language.Theory.Provable.propDNE φ
  | allDist φ ψ => exact _root_.FirstOrder.Language.Theory.Provable.allDist φ ψ
  | allVac φ =>
    rw [BoundedFormula.weakenLast_eq_liftAt]
    exact _root_.FirstOrder.Language.Theory.Provable.allVac φ
  | allNonempty φ =>
    rw [BoundedFormula.weakenLast_eq_liftAt]
    exact _root_.FirstOrder.Language.Theory.Provable.allNonempty φ
  | allInst φ t =>
    rw [BoundedFormula.substLast_eq_substIdxLast]
    exact _root_.FirstOrder.Language.Theory.Provable.allInst φ t
  | eqRefl t => exact _root_.FirstOrder.Language.Theory.Provable.eqRefl t
  | eqSymm t₁ t₂ => exact _root_.FirstOrder.Language.Theory.Provable.eqSymm t₁ t₂
  | eqTrans t₁ t₂ t₃ => exact _root_.FirstOrder.Language.Theory.Provable.eqTrans t₁ t₂ t₃
  | eqFunc f ts₁ ts₂ =>
    rw [BoundedFormula.impOfFin_eq_foldr_imp]
    exact _root_.FirstOrder.Language.Theory.Provable.funcCong f ts₁ ts₂
  | eqRel R ts₁ ts₂ =>
    rw [BoundedFormula.impOfFin_eq_foldr_imp]
    exact _root_.FirstOrder.Language.Theory.Provable.relCong R ts₁ ts₂

/-- Modus ponens rule for `HilbertProves`. -/
theorem mp {L : Language} {T : L.Theory} {k : ℕ} {φ ψ : L.BoundedFormula Empty k}
    (h₁ : HilbertProves T (φ ⟹ ψ)) (h₂ : HilbertProves T φ) : HilbertProves T ψ :=
  _root_.FirstOrder.Language.Theory.Provable.mp h₁ h₂

/-- Universal generalization rule for `HilbertProves`. -/
theorem gen {L : Language} {T : L.Theory} {k : ℕ} {φ : L.BoundedFormula Empty (k + 1)}
    (h : HilbertProves T φ) : HilbertProves T (∀' φ) :=
  _root_.FirstOrder.Language.Theory.Provable.gen h

/-- Bound-variable weakening rule for `HilbertProves`. -/
theorem weaken {L : Language} {T : L.Theory} {k : ℕ} {φ : L.BoundedFormula Empty k}
    (h : HilbertProves T φ) : HilbertProves T (BoundedFormula.weakenLast φ) := by
  rw [BoundedFormula.weakenLast_eq_liftAt]
  exact _root_.FirstOrder.Language.Theory.Provable.weaken h

private lemma motive_cast {L : Language} {T : L.Theory}
    {motive : ∀ {k : ℕ} (φ : L.BoundedFormula Empty k), HilbertProves T φ → Prop}
    {k : ℕ} {φ₁ φ₂ : L.BoundedFormula Empty k} (heq : φ₁ = φ₂)
    {h₁ : HilbertProves T φ₁} {h₂ : HilbertProves T φ₂}
    (hm : motive φ₁ h₁) : motive φ₂ h₂ := by
  subst heq; exact hm

/-- Induction principle matching the five-rule presentation of `HilbertProves`. -/
@[induction_eliminator]
theorem ind {L : Language} {T : L.Theory}
    {motive : ∀ {k : ℕ} (φ : L.BoundedFormula Empty k), HilbertProves T φ → Prop}
    (ax : ∀ {σ : L.Sentence} (h : σ ∈ T), motive σ (HilbertProves.ax h))
    (logicAx : ∀ {k : ℕ} {φ : L.BoundedFormula Empty k} (h : IsLogicalAxiom φ),
      motive φ (HilbertProves.logicAx h))
    (mp : ∀ {k : ℕ} {φ ψ : L.BoundedFormula Empty k}
      (h₁ : HilbertProves T (φ ⟹ ψ)) (h₂ : HilbertProves T φ),
      motive (φ ⟹ ψ) h₁ → motive φ h₂ → motive ψ (HilbertProves.mp h₁ h₂))
    (gen : ∀ {k : ℕ} {φ : L.BoundedFormula Empty (k + 1)} (h : HilbertProves T φ),
      motive φ h → motive (∀' φ) (HilbertProves.gen h))
    (weaken : ∀ {k : ℕ} {φ : L.BoundedFormula Empty k} (h : HilbertProves T φ),
      motive φ h → motive (BoundedFormula.weakenLast φ) (HilbertProves.weaken h))
    {k : ℕ} {φ : L.BoundedFormula Empty k} (h : HilbertProves T φ) : motive φ h := by
  induction h with
  | ax hmem => exact ax hmem
  | propK φ ψ => exact logicAx (.propK φ ψ)
  | propS φ ψ χ => exact logicAx (.propS φ ψ χ)
  | propDNE φ => exact logicAx (.propDN φ)
  | allInst φ t =>
    exact motive_cast (congrArg _ (BoundedFormula.substLast_eq_substIdxLast φ t))
      (logicAx (.allInst φ t))
  | allDist φ ψ => exact logicAx (.allDist φ ψ)
  | allVac φ =>
    exact motive_cast (congrArg (φ ⟹ ·) (congrArg _ (BoundedFormula.weakenLast_eq_liftAt φ)))
      (logicAx (.allVac φ))
  | allNonempty φ =>
    exact motive_cast (congrArg (· ⟹ φ) (congrArg _ (BoundedFormula.weakenLast_eq_liftAt φ)))
      (logicAx (.allNonempty φ))
  | eqRefl t => exact logicAx (.eqRefl t)
  | eqSymm t₁ t₂ => exact logicAx (.eqSymm t₁ t₂)
  | eqTrans t₁ t₂ t₃ => exact logicAx (.eqTrans t₁ t₂ t₃)
  | funcCong f ts₁ ts₂ =>
    exact motive_cast (BoundedFormula.impOfFin_eq_foldr_imp _ _) (logicAx (.eqFunc f ts₁ ts₂))
  | relCong R ts₁ ts₂ =>
    exact motive_cast (BoundedFormula.impOfFin_eq_foldr_imp _ _) (logicAx (.eqRel R ts₁ ts₂))
  | mp h₁ h₂ ih₁ ih₂ => exact mp h₁ h₂ ih₁ ih₂
  | gen h ih => exact gen h ih
  | weaken h ih => exact motive_cast (BoundedFormula.weakenLast_eq_liftAt _) (weaken h ih)

end HilbertProves

/-- Validity condition for step `i` in a linear Hilbert proof sequence over `T`. -/
@[expose]
def HilbertProofStep {L : Language} (T : L.Theory)
    (seq : List ((k : ℕ) × L.BoundedFormula Empty k)) (i : ℕ) (hi : i < seq.length) : Prop :=
  (∃ σ ∈ T, seq[i] = ⟨0, σ⟩) ∨
  IsLogicalAxiom seq[i].2 ∨
  (∃ (j₁ j₂ : Fin i) (k : ℕ) (φ ψ : L.BoundedFormula Empty k),
    seq[j₁.val]'(j₁.isLt.trans hi) = ⟨k, φ ⟹ ψ⟩ ∧
    seq[j₂.val]'(j₂.isLt.trans hi) = ⟨k, φ⟩ ∧ seq[i] = ⟨k, ψ⟩) ∨
  (∃ (j : Fin i) (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)),
    seq[j.val]'(j.isLt.trans hi) = ⟨k + 1, φ⟩ ∧ seq[i] = ⟨k, ∀' φ⟩) ∨
  (∃ (j : Fin i) (k : ℕ) (φ : L.BoundedFormula Empty k),
    seq[j.val]'(j.isLt.trans hi) = ⟨k, φ⟩ ∧ seq[i] = ⟨k + 1, BoundedFormula.weakenLast φ⟩)

/-- Definitional equation unfolding `Theory.HilbertProofStep`. -/
theorem hilbertProofStep_def {L : Language} (T : L.Theory)
    (seq : List ((k : ℕ) × L.BoundedFormula Empty k)) (i : ℕ) (hi : i < seq.length) :
    HilbertProofStep T seq i hi =
      ((∃ σ ∈ T, seq[i] = ⟨0, σ⟩) ∨ IsLogicalAxiom seq[i].2 ∨
      (∃ (j₁ j₂ : Fin i) (k : ℕ) (φ ψ : L.BoundedFormula Empty k),
        seq[j₁.val]'(j₁.isLt.trans hi) = ⟨k, φ ⟹ ψ⟩ ∧
        seq[j₂.val]'(j₂.isLt.trans hi) = ⟨k, φ⟩ ∧ seq[i] = ⟨k, ψ⟩) ∨
      (∃ (j : Fin i) (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)),
        seq[j.val]'(j.isLt.trans hi) = ⟨k + 1, φ⟩ ∧ seq[i] = ⟨k, ∀' φ⟩) ∨
      (∃ (j : Fin i) (k : ℕ) (φ : L.BoundedFormula Empty k),
        seq[j.val]'(j.isLt.trans hi) = ⟨k, φ⟩ ∧ seq[i] = ⟨k + 1, BoundedFormula.weakenLast φ⟩)) :=
  rfl

/-- A finite list `seq` is a valid linear Hilbert proof sequence from `T` if every entry
`seq[i]` satisfies `HilbertProofStep T seq i`. -/
@[expose]
def HilbertProofSeq {L : Language} (T : L.Theory)
    (seq : List ((k : ℕ) × L.BoundedFormula Empty k)) : Prop :=
  ∀ i (hi : i < seq.length), HilbertProofStep T seq i hi

/-- Definitional equation unfolding `Theory.HilbertProofSeq`. -/
theorem hilbertProofSeq_def {L : Language} (T : L.Theory)
    (seq : List ((k : ℕ) × L.BoundedFormula Empty k)) :
    HilbertProofSeq T seq = ∀ i (hi : i < seq.length), HilbertProofStep T seq i hi := rfl

/-- Characterization of `Theory.HilbertProofSeq`. -/
@[grind =]
theorem hilbertProofSeq_iff {L : Language} {T : L.Theory}
    {seq : List ((k : ℕ) × L.BoundedFormula Empty k)} :
    HilbertProofSeq T seq ↔ ∀ i (hi : i < seq.length), HilbertProofStep T seq i hi := Iff.rfl

private lemma hilbertProofStep_shift {L : Language} {T : L.Theory}
    {s₁ s₂ : List ((k : ℕ) × L.BoundedFormula Empty k)} {shift i : ℕ}
    (hi : i < s₁.length) (hi' : shift + i < s₂.length)
    (hget : ∀ j (hj : j ≤ i), s₂[shift + j]'(by omega) = s₁[j]'(by omega))
    (hstep : HilbertProofStep T s₁ i hi) :
    HilbertProofStep T s₂ (shift + i) hi' := by
  have heq : s₂[shift + i]'hi' = s₁[i]'hi := hget i le_rfl
  rcases hstep with ⟨σ, hσ, h⟩ | hlog |
    ⟨j₁, j₂, k, φ, ψ, h1, h2, h3⟩ | ⟨j, k, φ, h1, h2⟩ | ⟨j, k, φ, h1, h2⟩
  · exact Or.inl ⟨σ, hσ, heq.trans h⟩
  · exact Or.inr (Or.inl (by rw [heq]; exact hlog))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨shift + j₁.val, by omega⟩, ⟨shift + j₂.val, by omega⟩, k, φ, ψ,
      (hget j₁.val j₁.isLt.le).trans h1, (hget j₂.val j₂.isLt.le).trans h2, heq.trans h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨shift + j.val, by omega⟩, k, φ,
      (hget j.val j.isLt.le).trans h1, heq.trans h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨shift + j.val, by omega⟩, k, φ,
      (hget j.val j.isLt.le).trans h1, heq.trans h2⟩)))

private lemma hilbertProofSeq_append {L : Language} {T : L.Theory}
    {s₁ s₂ : List ((k : ℕ) × L.BoundedFormula Empty k)}
    (h₁ : HilbertProofSeq T s₁) (h₂ : HilbertProofSeq T s₂) :
    HilbertProofSeq T (s₁ ++ s₂) := by
  intro i hi
  by_cases hlt : i < s₁.length
  · simpa using hilbertProofStep_shift (s₂ := s₁ ++ s₂) (shift := 0) hlt (by simpa using hi)
      (fun j hj ↦ by simpa using List.getElem_append_left (lt_of_le_of_lt hj hlt)) (h₁ i hlt)
  · have hge : s₁.length ≤ i := Nat.le_of_not_lt hlt
    have hi₂ : i - s₁.length < s₂.length := by simp only [List.length_append] at hi; omega
    simpa [Nat.add_sub_of_le hge] using hilbertProofStep_shift (s₂ := s₁ ++ s₂) (shift := s₁.length)
      hi₂ (by simp only [List.length_append]; omega)
      (fun j _ ↦ by simp [List.getElem_append_right (Nat.le_add_right s₁.length j)])
      (h₂ (i - s₁.length) hi₂)

private lemma hilbertProofSeq_concat {L : Language} {T : L.Theory}
    {s : List ((k : ℕ) × L.BoundedFormula Empty k)}
    {x : (k : ℕ) × L.BoundedFormula Empty k} (hs : HilbertProofSeq T s)
    (hx : HilbertProofStep T (s ++ [x]) s.length (by simp)) :
    HilbertProofSeq T (s ++ [x]) := by
  intro i hi
  by_cases hlt : i < s.length
  · simpa using hilbertProofStep_shift (s₂ := s ++ [x]) (shift := 0) hlt (by simpa using hi)
      (fun j hj ↦ by simpa using List.getElem_append_left (lt_of_le_of_lt hj hlt)) (hs i hlt)
  · obtain rfl : i = s.length := by
      simp only [List.length_append, List.length_singleton] at hi; omega
    exact hx

/-- Inductive Hilbert provability coincides with appearance in a valid linear Hilbert proof
sequence `Theory.HilbertProofSeq`. -/
theorem hilbertProves_iff_exists_proofSeq {L : Language} {T : L.Theory} {k : ℕ}
    {φ : L.BoundedFormula Empty k} :
    HilbertProves T φ ↔ ∃ seq, HilbertProofSeq T seq ∧ ⟨k, φ⟩ ∈ seq := by
  constructor
  · intro h
    induction h with
    | ax hσ =>
      refine ⟨[⟨0, _⟩], fun i hi ↦ Or.inl ⟨_, hσ, ?_⟩, List.mem_singleton_self _⟩
      obtain rfl : i = 0 := by simp at hi; omega
      rfl
    | logicAx hlog =>
      refine ⟨[⟨_, _⟩], fun i hi ↦ Or.inr (Or.inl ?_), List.mem_singleton_self _⟩
      obtain rfl : i = 0 := by simp at hi; omega
      exact hlog
    | @mp k φ ψ _ _ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁, hm₁⟩ := ih₁; obtain ⟨s₂, hs₂, hm₂⟩ := ih₂
      obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hm₁
      obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hm₂
      refine ⟨(s₁ ++ s₂) ++ [⟨k, ψ⟩], hilbertProofSeq_concat (hilbertProofSeq_append hs₁ hs₂) ?_,
        by simp⟩
      refine Or.inr (Or.inr (Or.inl
        ⟨⟨i₁, by simp; omega⟩, ⟨s₁.length + i₂, by simp; omega⟩, k, φ, ψ, ?_, ?_, by simp⟩))
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi₁, hget₁]
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (Nat.le_add_right _ _)]
        simpa using hget₂
    | @gen k φ _ ih =>
      obtain ⟨s, hs, hm⟩ := ih; obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
      refine ⟨s ++ [⟨k, ∀' φ⟩], hilbertProofSeq_concat hs ?_, by simp⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, k, φ,
        by rw [List.getElem_append_left hi, hget], by simp⟩)))
    | @weaken k φ _ ih =>
      obtain ⟨s, hs, hm⟩ := ih; obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
      refine ⟨s ++ [⟨k + 1, BoundedFormula.weakenLast φ⟩], hilbertProofSeq_concat hs ?_, by simp⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i, hi⟩, k, φ,
        by rw [List.getElem_append_left hi, hget], by simp⟩)))
  · rintro ⟨seq, hseq, hmem⟩
    have hstep : ∀ i (hi : i < seq.length), HilbertProves T seq[i].2 := fun i ↦ by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        rcases hseq i hi with ⟨σ, hσ, heq⟩ | hlog |
          ⟨j₁, j₂, k, φ, ψ, h1, h2, h3⟩ | ⟨j, k, φ, h1, h2⟩ | ⟨j, k, φ, h1, h2⟩
        · rw [heq]; exact .ax hσ
        · exact .logicAx hlog
        · have hp₁ : HilbertProves T (φ ⟹ ψ) := by
            have := ih j₁.val j₁.isLt (j₁.isLt.trans hi); rwa [h1] at this
          have hp₂ : HilbertProves T φ := by
            have := ih j₂.val j₂.isLt (j₂.isLt.trans hi); rwa [h2] at this
          rw [h3]; exact .mp hp₁ hp₂
        · have hp : HilbertProves T φ := by
            have := ih j.val j.isLt (j.isLt.trans hi); rwa [h1] at this
          rw [h2]; exact .gen hp
        · have hp : HilbertProves T φ := by
            have := ih j.val j.isLt (j.isLt.trans hi); rwa [h1] at this
          rw [h2]; exact .weaken hp
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have h := hstep i hi; rwa [hget] at h

/-! ### 3. Syntactic Consistency, Derived Rules, and Completeness Delegations -/

/-- A first-order theory `T` is *syntactically consistent* if it does not prove `⊥`. -/
@[expose]
def IsSyntacticallyConsistent {L : Language} (T : L.Theory) : Prop :=
  ¬ HilbertProves T (⊥ : L.Sentence)

/-- Definitional equation unfolding `Theory.IsSyntacticallyConsistent`. -/
theorem isSyntacticallyConsistent_def {L : Language} (T : L.Theory) :
    IsSyntacticallyConsistent T = ¬ HilbertProves T (⊥ : L.Sentence) := rfl

/-- Characterization of `Theory.IsSyntacticallyConsistent`. -/
@[grind =]
theorem isSyntacticallyConsistent_iff {L : Language} {T : L.Theory} :
    IsSyntacticallyConsistent T ↔ ¬ HilbertProves T (⊥ : L.Sentence) := Iff.rfl

namespace HilbertProves

section DerivedRules

variable {L : Language} {T T' : L.Theory} {k : ℕ}

/-- Monotonicity of Hilbert provability under theory inclusion. -/
theorem mono (hsub : T ⊆ T') {φ : L.BoundedFormula Empty k} (h : HilbertProves T φ) :
    HilbertProves T' φ :=
  _root_.FirstOrder.Language.Theory.Provable.mono hsub h

/-- Language-homomorphism functoriality of `Theory.HilbertProves`. -/
theorem onLHom {L' : Language} (g : L →ᴸ L') {φ : L.BoundedFormula Empty k}
    (h : HilbertProves T φ) :
    HilbertProves (g.onTheory T) (g.onBoundedFormula φ) := by
  induction h with
  | ax hσ => exact .ax ⟨_, hσ, rfl⟩
  | logicAx hlog => exact .logicAx (hlog.onLHom g)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen _ ih => exact .gen ih
  | weaken _ ih => rw [onBoundedFormula_weakenLast]; exact .weaken ih

/-- Identity tautology `φ ⟹ φ`. -/
theorem id (φ : L.BoundedFormula Empty k) : HilbertProves T (φ ⟹ φ) :=
  _root_.FirstOrder.Language.Theory.Provable.imp_refl φ

/-- Transitivity (hypothetical syllogism) for provable implications. -/
theorem imp_trans {φ ψ χ : L.BoundedFormula Empty k}
    (h₁ : HilbertProves T (φ ⟹ ψ)) (h₂ : HilbertProves T (ψ ⟹ χ)) :
    HilbertProves T (φ ⟹ χ) :=
  _root_.FirstOrder.Language.Theory.Provable.imp_trans h₁ h₂

private theorem syllogism (φ ψ χ : L.BoundedFormula Empty k) :
    HilbertProves T ((ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ φ ⟹ χ) :=
  imp_trans (.logicAx (.propK (ψ ⟹ χ) φ)) (.logicAx (.propS φ ψ χ))

private theorem imp_mp_right {φ ψ χ : L.BoundedFormula Empty k}
    (h₁ : HilbertProves T (φ ⟹ ψ ⟹ χ)) (h₂ : HilbertProves T ψ) :
    HilbertProves T (φ ⟹ χ) :=
  .mp (.mp (.logicAx (.propS φ ψ χ)) h₁) (.mp (.logicAx (.propK ψ φ)) h₂)

private theorem imp_swap (φ ψ χ : L.BoundedFormula Empty k) :
    HilbertProves T ((φ ⟹ ψ ⟹ χ) ⟹ ψ ⟹ φ ⟹ χ) :=
  imp_mp_right (imp_trans (.logicAx (.propS φ ψ χ)) (syllogism ψ (φ ⟹ ψ) (φ ⟹ χ)))
    (.logicAx (.propK ψ φ))

/-- Ex falso quodlibet: `⊥ ⟹ φ`. -/
theorem efq (φ : L.BoundedFormula Empty k) : HilbertProves T (⊥ ⟹ φ) :=
  _root_.FirstOrder.Language.Theory.Provable.efq φ

/-- Double-negation elimination: `T ⊢ ∼∼φ` implies `T ⊢ φ`. -/
theorem not_not_elim {φ : L.BoundedFormula Empty k} (h : HilbertProves T (∼∼φ)) :
    HilbertProves T φ := .mp (.logicAx (.propDN φ)) h

/-- Proof by contradiction: `T ⊢ ∼φ ⟹ ⊥` implies `T ⊢ φ`. -/
theorem by_contra {φ : L.BoundedFormula Empty k} (h : HilbertProves T (∼φ ⟹ ⊥)) :
    HilbertProves T φ := not_not_elim h

/-- Double-negation introduction: `T ⊢ φ` implies `T ⊢ ∼∼φ`. -/
theorem not_not_intro {φ : L.BoundedFormula Empty k} (h : HilbertProves T φ) :
    HilbertProves T (∼∼φ) := .mp (.mp (imp_swap (∼φ) φ ⊥) (id (∼φ))) h

/-- Contraposition: `T ⊢ φ ⟹ ψ` implies `T ⊢ ∼ψ ⟹ ∼φ`. -/
theorem contrapose {φ ψ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⟹ ψ)) :
    HilbertProves T (∼ψ ⟹ ∼φ) :=
  .mp (.mp (imp_swap (ψ ⟹ ⊥) (φ ⟹ ψ) (φ ⟹ ⊥)) (syllogism φ ψ ⊥)) h

/-- Conjunction introduction: `T ⊢ φ` and `T ⊢ ψ` imply `T ⊢ φ ⊓ ψ`. -/
theorem and_intro {φ ψ : L.BoundedFormula Empty k}
    (hφ : HilbertProves T φ) (hψ : HilbertProves T ψ) : HilbertProves T (φ ⊓ ψ) :=
  .mp (.mp (imp_swap (φ ⟹ ∼ψ) ψ ⊥)
    (.mp (.mp (imp_swap (φ ⟹ ∼ψ) φ (∼ψ)) (id (φ ⟹ ∼ψ))) hφ)) hψ

/-- Left conjunction elimination: `T ⊢ φ ⊓ ψ` implies `T ⊢ φ`. -/
theorem and_left {φ ψ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⊓ ψ)) :
    HilbertProves T φ :=
  not_not_elim (imp_trans (.mp (syllogism φ ⊥ (∼ψ)) (efq (∼ψ))) h)

/-- Right conjunction elimination: `T ⊢ φ ⊓ ψ` implies `T ⊢ ψ`. -/
theorem and_right {φ ψ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⊓ ψ)) :
    HilbertProves T ψ := not_not_elim (imp_trans (.logicAx (.propK (∼ψ) φ)) h)

/-- Left disjunction introduction: `T ⊢ φ` implies `T ⊢ φ ⊔ ψ`. -/
theorem or_inl {φ ψ : L.BoundedFormula Empty k} (hφ : HilbertProves T φ) :
    HilbertProves T (φ ⊔ ψ) :=
  .mp (.mp (imp_swap (∼φ) φ ψ) (.mp (syllogism φ ⊥ ψ) (efq ψ))) hφ

/-- Right disjunction introduction: `T ⊢ ψ` implies `T ⊢ φ ⊔ ψ`. -/
theorem or_inr {φ ψ : L.BoundedFormula Empty k} (hψ : HilbertProves T ψ) :
    HilbertProves T (φ ⊔ ψ) := .mp (.logicAx (.propK ψ (∼φ))) hψ

/-- Disjunction elimination: `T ⊢ φ ⊔ ψ`, `T ⊢ φ ⟹ χ`, and `T ⊢ ψ ⟹ χ` imply `T ⊢ χ`. -/
theorem or_elim {φ ψ χ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⊔ ψ))
    (hφ : HilbertProves T (φ ⟹ χ)) (hψ : HilbertProves T (ψ ⟹ χ)) : HilbertProves T χ :=
  not_not_elim (.mp (.mp (.logicAx (.propS (∼χ) χ ⊥)) (id (∼χ)))
    (imp_trans (contrapose hφ) (imp_trans h hψ)))

/-- Biconditional introduction: `T ⊢ φ ⟹ ψ` and `T ⊢ ψ ⟹ φ` imply `T ⊢ φ ⇔ ψ`. -/
theorem iff_intro {φ ψ : L.BoundedFormula Empty k}
    (h₁ : HilbertProves T (φ ⟹ ψ)) (h₂ : HilbertProves T (ψ ⟹ φ)) : HilbertProves T (φ ⇔ ψ) :=
  and_intro h₁ h₂

/-- Forward elimination for biconditionals. -/
theorem iff_mp {φ ψ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⇔ ψ)) :
    HilbertProves T (φ ⟹ ψ) := and_left h

/-- Backward elimination for biconditionals. -/
theorem iff_mpr {φ ψ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⇔ ψ)) :
    HilbertProves T (ψ ⟹ φ) := and_right h

/-- Universal instantiation: `T ⊢ ∀' φ` implies `T ⊢ substLast φ t`. -/
theorem all_inst {φ : L.BoundedFormula Empty (k + 1)} (t : L.Term (Empty ⊕ Fin k))
    (h : HilbertProves T (∀' φ)) : HilbertProves T (BoundedFormula.substLast φ t) :=
  .mp (.logicAx (.allInst φ t)) h

/-- Existential introduction: `T ⊢ substLast φ t` implies `T ⊢ ∃' φ`. -/
theorem ex_intro {φ : L.BoundedFormula Empty (k + 1)} (t : L.Term (Empty ⊕ Fin k))
    (h : HilbertProves T (BoundedFormula.substLast φ t)) : HilbertProves T (∃' φ) :=
  .mp (.mp (imp_swap (∀' ∼φ) (BoundedFormula.substLast φ t) ⊥) (.logicAx (.allInst (∼φ) t))) h

/-- Existential elimination: `T ⊢ ∃' φ` and `T ⊢ φ ⟹ weakenLast ψ` imply `T ⊢ ψ`. -/
theorem ex_elim {φ : L.BoundedFormula Empty (k + 1)} {ψ : L.BoundedFormula Empty k}
    (hex : HilbertProves T (∃' φ)) (himp : HilbertProves T (φ ⟹ BoundedFormula.weakenLast ψ)) :
    HilbertProves T ψ :=
  not_not_elim (imp_trans (imp_trans (.logicAx (.allVac (∼ψ)))
    (.mp (.logicAx (.allDist _ _)) (.gen (contrapose himp)))) hex)

/-- **Deduction Theorem**: if `insert σ T` proves `τ`, then `T` proves `σ ⟹ τ`. -/
theorem deduction {σ τ : L.Sentence} (h : HilbertProves (insert σ T) τ) :
    HilbertProves T (σ ⟹ τ) :=
  (_root_.FirstOrder.Language.Theory.provable_imp_iff_provable_insert T σ τ).mpr h

/-- **Deduction Theorem (biconditional form)**: `(insert σ T)` proves `τ` iff `T` proves
`σ ⟹ τ`. -/
theorem deduction_iff {σ τ : L.Sentence} :
    HilbertProves (insert σ T) τ ↔ HilbertProves T (σ ⟹ τ) :=
  (_root_.FirstOrder.Language.Theory.provable_imp_iff_provable_insert T σ τ).symm

end DerivedRules

end HilbertProves

/-- **Syntactic Compactness**: a bounded formula is provable from `T` iff it is provable from a
finite subtheory `Δ ⊆ T`. -/
theorem hilbertProves_iff_exists_finset_subset {L : Language} {T : L.Theory} {k : ℕ}
    {φ : L.BoundedFormula Empty k} :
    HilbertProves T φ ↔
      ∃ Δ : Finset L.Sentence, (Δ : L.Theory) ⊆ T ∧ HilbertProves (Δ : L.Theory) φ :=
  ⟨fun h ↦ _root_.FirstOrder.Language.Theory.exists_finset_provable h,
    fun ⟨_, hΔ, hp⟩ ↦ hp.mono hΔ⟩

/-- **Soundness Theorem**: every bounded formula provable from `T` holds at every tuple in every
nonempty model `M ⊨ T`. -/
theorem HilbertProves.sound {L : Language} {T : L.Theory} {k : ℕ}
    {φ : L.BoundedFormula Empty k} (h : HilbertProves T φ)
    (M : Type*) [L.Structure M] [Nonempty M] [M ⊨ T] (xs : Fin k → M) :
    φ.Realize Empty.elim xs :=
  _root_.FirstOrder.Language.Theory.Provable.sound h M xs

/-- **Soundness for sentences**: every sentence provable from `T` is semantically entailed by
`T`. -/
theorem HilbertProves.models {L : Language} {T : L.Theory} {σ : L.Sentence}
    (h : HilbertProves T σ) : T ⊨ᵇ σ :=
  _root_.FirstOrder.Language.Theory.Provable.models h

/-- Every satisfiable theory is syntactically consistent. -/
theorem IsSatisfiable.isSyntacticallyConsistent {L : Language} {T : L.Theory}
    (h : T.IsSatisfiable) : IsSyntacticallyConsistent T :=
  (_root_.FirstOrder.Language.Theory.isSatisfiable_iff_not_provable_bot T).mp h

/-- **Gödel's Completeness Theorem (satisfiability form)**: a first-order theory `T` over an
arbitrary language `L` is syntactically consistent if and only if it is satisfiable. -/
theorem isSyntacticallyConsistent_iff_isSatisfiable {L : Language} {T : L.Theory} :
    IsSyntacticallyConsistent T ↔ T.IsSatisfiable :=
  (_root_.FirstOrder.Language.Theory.isSatisfiable_iff_not_provable_bot T).symm

/-- **Gödel's Completeness Theorem**: a sentence `σ` is provable from a first-order theory `T`
in the Hilbert calculus if and only if `T` semantically entails `σ`. -/
theorem hilbertProves_iff_models {L : Language} {T : L.Theory} {σ : L.Sentence} :
    HilbertProves T σ ↔ T ⊨ᵇ σ :=
  _root_.FirstOrder.Language.Theory.provable_iff_models T σ

end Theory

/-- Every logical axiom `IsLogicalAxiom φ` is realized at every tuple in every nonempty
`L`-structure `M`. -/
theorem IsLogicalAxiom.realize {L : Language} {M : Type*} [L.Structure M] [Nonempty M] {k : ℕ}
    {φ : L.BoundedFormula Empty k} (h : IsLogicalAxiom φ) (xs : Fin k → M) :
    φ.Realize Empty.elim xs := by
  have hmod : M ⊨ (∅ : L.Theory) := by
    rw [_root_.FirstOrder.Language.Theory.model_iff]
    simp
  exact @Theory.HilbertProves.sound L ∅ k φ (Theory.HilbertProves.logicAx h) M _ _ hmod xs

/-! ### 4. Non-Vacuity and Sharpness Witnesses over `Language.empty` -/

open _root_.FirstOrder.Language.Theory (isSatisfiable_empty) in
example : Theory.HilbertProves (∅ : Language.empty.Theory) (⊤ : Language.empty.Sentence) ∧
    ¬ Theory.HilbertProves (∅ : Language.empty.Theory) (⊥ : Language.empty.Sentence) :=
  ⟨Theory.HilbertProves.id ⊥,
    Theory.IsSatisfiable.isSyntacticallyConsistent (isSatisfiable_empty Language.empty)⟩

open _root_.FirstOrder.Language.Theory (isSatisfiable_empty) in
example : Theory.IsSyntacticallyConsistent (∅ : Language.empty.Theory) ∧
    ¬ Theory.IsSyntacticallyConsistent ({(⊥ : Language.empty.Sentence)} : Language.empty.Theory) :=
  ⟨Theory.IsSatisfiable.isSyntacticallyConsistent (isSatisfiable_empty Language.empty),
    fun h ↦ h (.ax (Set.mem_singleton _))⟩

example : IsLogicalAxiom ((⊥ : Language.empty.Sentence) ⟹ ⊥ ⟹ ⊥) ∧
    IsLogicalAxiom ((∀' BoundedFormula.weakenLast (⊥ : Language.empty.Sentence)) ⟹ ⊥) ∧
    ¬ IsLogicalAxiom (⊥ : Language.empty.Sentence) := by
  refine ⟨.propK ⊥ ⊥, .allNonempty ⊥, fun h ↦ ?_⟩
  let : Language.empty.Structure Unit := ⟨fun f ↦ f.elim, fun r ↦ r.elim⟩
  exact h.realize (M := Unit) finZeroElim

end PaperLib.FirstOrder.Language
