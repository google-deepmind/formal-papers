module

public import PaperLib.ModelTheory.Semantics.Locality

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Iterated Quantification, Bound Substitution, and Symbol Footprints for Bounded Formulas

This module provides reusable syntactic and semantic operations on first-order bounded formulas
(`FirstOrder.Language.BoundedFormula`) under standard Lean axioms: iterated existential block
quantification over trailing bound variables, simultaneous substitution of terms into bound
variables, and convenience wrappers for finite function/relation symbol footprints together with
sublanguage preimage existence along language homomorphisms (factored onto the canonical
definitions and theorems in `PaperLib.ModelTheory.Semantics.Locality`).

## Main definitions

* `PaperLib.FirstOrder.BoundedFormula.exsK`: existentially quantifies the trailing `l` bound
  variables of a bounded formula in `L.BoundedFormula α (m + l)`.
* `PaperLib.FirstOrder.BoundedFormula.liftBoundSubst`,
  `PaperLib.FirstOrder.BoundedFormula.substBound`: simultaneous substitution of a tuple
  `Fin m → L.Term (α ⊕ Fin n)` into the `m` bound variables of `L.BoundedFormula α m`.
* `PaperLib.FirstOrder.BoundedFormula.functionsIn`,
  `PaperLib.FirstOrder.BoundedFormula.relationsIn`: abbreviations for the canonical symbol
  footprints from `PaperLib.ModelTheory.Semantics.Locality`.

## Main results

* `PaperLib.FirstOrder.BoundedFormula.realize_exsK`: semantic characterization of `exsK` via
  `Fin.append`.
* `PaperLib.FirstOrder.BoundedFormula.realize_substBound`: semantic realization of `substBound`.
* `PaperLib.FirstOrder.BoundedFormula.functionsIn_finite`,
  `PaperLib.FirstOrder.BoundedFormula.relationsIn_finite`: finiteness of symbol footprints.
* `PaperLib.FirstOrder.LHom.exists_eq_onBoundedFormula_of_subset_range`,
  `PaperLib.FirstOrder.LHom.exists_eq_onFormula_of_subset_range`,
  `PaperLib.FirstOrder.LHom.exists_eq_onSentence_of_subset_range`: preimage existence along a
  language homomorphism covering a formula's symbol footprint.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press, 2001, Chapter 2.
* D. Marker, *Model Theory: An Introduction*, Springer, 2002, Chapter 1.
* Sohei Ito, Makoto Tatsuta, *Truth Predicate of Inductive Definitions and Logical Complexity of
  Infinite-Descent Proofs*, arXiv:2603.04015 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v u' v' w z

namespace PaperLib.FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language

namespace BoundedFormula

/-- Iterated existential quantification over the trailing `l` bound variables of a bounded formula
`φ : L.BoundedFormula α (m + l)`. -/
@[expose]
def exsK {L : Language.{u, v}} {α : Type w} :
    ∀ (l : ℕ) {m : ℕ}, L.BoundedFormula α (m + l) → L.BoundedFormula α m
  | 0, _, φ => φ
  | l + 1, _, φ => exsK l (∃' φ)

@[simp]
theorem exsK_zero {L : Language.{u, v}} {α : Type w} {m : ℕ}
    (φ : L.BoundedFormula α (m + 0)) : exsK 0 φ = φ := rfl

@[simp]
theorem exsK_succ {L : Language.{u, v}} {α : Type w} (l : ℕ) {m : ℕ}
    (φ : L.BoundedFormula α (m + (l + 1))) :
    exsK (l + 1) φ = exsK l (∃' φ) := rfl

private lemma fin_append_zero {M : Type z} {m : ℕ} (xs : Fin m → M) (ρ : Fin 0 → M) :
    (Fin.append xs ρ : Fin (m + 0) → M) = xs := by
  ext i
  have hi : i = Fin.castAdd 0 (⟨i.val, i.isLt⟩ : Fin m) := Fin.ext rfl
  rw [hi, Fin.append_left]
  exact congrArg xs (Fin.ext rfl)

private lemma fin_snoc_append {M : Type z} {m l : ℕ} (xs : Fin m → M) (ρ : Fin l → M) (a : M) :
    (Fin.snoc (Fin.append xs ρ) a : Fin ((m + l) + 1) → M) =
      (Fin.append xs (Fin.snoc ρ a) : Fin (m + (l + 1)) → M) := by
  ext i
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
  · let j : Fin (m + l) := ⟨i.val, hlt⟩
    have hij : i = j.castSucc := Fin.ext rfl
    have hsnoc : Fin.snoc (α := fun _ ↦ M) (Fin.append xs ρ) a i = Fin.append xs ρ j := by
      rw [hij]; exact @Fin.snoc_castSucc (m + l) (fun _ ↦ M) a (Fin.append xs ρ) j
    rw [hsnoc]
    by_cases him : i.val < m
    · let k : Fin m := ⟨i.val, him⟩
      have hj_eq : j = Fin.castAdd l k := Fin.ext rfl
      have hi_eq : (i : Fin (m + (l + 1))) = Fin.castAdd (l + 1) k := Fin.ext rfl
      rw [hj_eq, hi_eq, Fin.append_left, Fin.append_left]
    · let k : Fin l := ⟨i.val - m, by omega⟩
      have hj_eq : j = Fin.natAdd m k := Fin.ext (by dsimp [j, k]; omega)
      have hi_eq : (i : Fin (m + (l + 1))) = Fin.natAdd m k.castSucc :=
        Fin.ext (by dsimp [k]; omega)
      rw [hj_eq, hi_eq, Fin.append_right, Fin.append_right]
      exact (@Fin.snoc_castSucc l (fun _ ↦ M) a ρ k).symm
  · have hi_last : i = Fin.last (m + l) := Fin.ext heq
    have hi_nat : (i : Fin (m + (l + 1))) = Fin.natAdd m (Fin.last l) :=
      Fin.ext (by simp [heq])
    have hlhs : Fin.snoc (α := fun _ ↦ M) (Fin.append xs ρ) a i = a := by
      rw [hi_last]; exact @Fin.snoc_last (m + l) (fun _ ↦ M) a (Fin.append xs ρ)
    have hrhs : (Fin.append xs (Fin.snoc ρ a) : Fin (m + (l + 1)) → M) i = a := by
      rw [hi_nat, Fin.append_right]; exact @Fin.snoc_last l (fun _ ↦ M) a ρ
    exact hlhs.trans hrhs.symm

/-- Realizing `exsK l φ` under `(v, xs)` is equivalent to realizing `φ` under
`(v, Fin.append xs ρ)` for some `ρ : Fin l → M`. -/
theorem realize_exsK {L : Language.{u, v}} {M : Type z} [L.Structure M] {α : Type w}
    (l : ℕ) {m : ℕ} (φ : L.BoundedFormula α (m + l)) (v : α → M) (xs : Fin m → M) :
    (exsK l φ).Realize v xs ↔ ∃ ρ : Fin l → M, φ.Realize v (Fin.append xs ρ) := by
  induction l with
  | zero =>
    simp only [exsK_zero]
    exact ⟨fun h ↦ ⟨Fin.elim0, by rwa [fin_append_zero]⟩,
      fun ⟨ρ, h⟩ ↦ by rwa [fin_append_zero] at h⟩
  | succ l ih =>
    rw [exsK_succ, ih (∃' φ)]
    simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex, fin_snoc_append]
    exact ⟨fun ⟨ρ₀, a, h⟩ ↦ ⟨Fin.snoc ρ₀ a, h⟩,
      fun ⟨ρ, h⟩ ↦ ⟨Fin.init ρ, ρ (Fin.last l), by rwa [Fin.snoc_init_self]⟩⟩

/-- Lifts a bound-variable term substitution `σ : Fin m → L.Term (α ⊕ Fin n)` under one universal
quantifier to `Fin (m + 1) → L.Term (α ⊕ Fin (n + 1))`. -/
@[expose]
def liftBoundSubst {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (σ : Fin m → L.Term (α ⊕ Fin n)) : Fin (m + 1) → L.Term (α ⊕ Fin (n + 1)) :=
  Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc))
    (Term.var (Sum.inr (Fin.last n)))

@[simp]
theorem liftBoundSubst_castSucc {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (σ : Fin m → L.Term (α ⊕ Fin n)) (i : Fin m) :
    liftBoundSubst σ i.castSucc = (σ i).relabel (Sum.map id Fin.castSucc) :=
  Fin.snoc_castSucc _ _ _

@[simp]
theorem liftBoundSubst_last {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (σ : Fin m → L.Term (α ⊕ Fin n)) :
    liftBoundSubst σ (Fin.last m) = Term.var (Sum.inr (Fin.last n)) :=
  Fin.snoc_last _ _

/-- Simultaneous substitution of `σ : Fin m → L.Term (α ⊕ Fin n)` for the `m` bound variables of
`φ : L.BoundedFormula α m`. -/
@[expose]
def substBound {L : Language.{u, v}} {α : Type w} :
    ∀ {m n : ℕ}, L.BoundedFormula α m → (Fin m → L.Term (α ⊕ Fin n)) → L.BoundedFormula α n
  | _, _, .falsum, _ => .falsum
  | _, _, .equal t₁ t₂, σ =>
    .equal (t₁.subst (Sum.elim (fun a ↦ .var (.inl a)) σ))
      (t₂.subst (Sum.elim (fun a ↦ .var (.inl a)) σ))
  | _, _, .rel R ts, σ =>
    .rel R (fun i ↦ (ts i).subst (Sum.elim (fun a ↦ .var (.inl a)) σ))
  | _, _, .imp φ₁ φ₂, σ => .imp (substBound φ₁ σ) (substBound φ₂ σ)
  | _, _, .all φ, σ => .all (substBound φ (liftBoundSubst σ))

@[simp]
theorem substBound_falsum {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (σ : Fin m → L.Term (α ⊕ Fin n)) :
    substBound (⊥ : L.BoundedFormula α m) σ = ⊥ := rfl

@[simp]
theorem substBound_equal {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin m)) (σ : Fin m → L.Term (α ⊕ Fin n)) :
    substBound (t₁.bdEqual t₂) σ =
      (t₁.subst (Sum.elim (fun a ↦ .var (.inl a)) σ)).bdEqual
        (t₂.subst (Sum.elim (fun a ↦ .var (.inl a)) σ)) := rfl

theorem substBound_raw_rel {L : Language.{u, v}} {α : Type w} {m n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m)) (σ : Fin m → L.Term (α ⊕ Fin n)) :
    substBound (_root_.FirstOrder.Language.BoundedFormula.rel R ts) σ =
      _root_.FirstOrder.Language.BoundedFormula.rel R
        (fun i ↦ (ts i).subst (Sum.elim (fun a ↦ .var (.inl a)) σ)) := rfl

@[simp]
theorem substBound_rel {L : Language.{u, v}} {α : Type w} {m n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m)) (σ : Fin m → L.Term (α ⊕ Fin n)) :
    substBound (Relations.boundedFormula R ts) σ =
      Relations.boundedFormula R (fun i ↦ (ts i).subst (Sum.elim (fun a ↦ .var (.inl a)) σ)) := rfl

@[simp]
theorem substBound_imp {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α m) (σ : Fin m → L.Term (α ⊕ Fin n)) :
    substBound (φ₁.imp φ₂) σ = (substBound φ₁ σ).imp (substBound φ₂ σ) := rfl

@[simp]
theorem substBound_all {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (φ : L.BoundedFormula α (m + 1)) (σ : Fin m → L.Term (α ⊕ Fin n)) :
    substBound φ.all σ = (substBound φ (liftBoundSubst σ)).all := rfl

@[simp]
theorem substBound_not {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (φ : L.BoundedFormula α m) (σ : Fin m → L.Term (α ⊕ Fin n)) :
    substBound (∼φ) σ = ∼(substBound φ σ) := rfl

@[simp]
theorem substBound_inf {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α m) (σ : Fin m → L.Term (α ⊕ Fin n)) :
    substBound (φ₁ ⊓ φ₂) σ = substBound φ₁ σ ⊓ substBound φ₂ σ := rfl

@[simp]
theorem substBound_sup {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α m) (σ : Fin m → L.Term (α ⊕ Fin n)) :
    substBound (φ₁ ⊔ φ₂) σ = substBound φ₁ σ ⊔ substBound φ₂ σ := rfl

@[simp]
theorem substBound_ex {L : Language.{u, v}} {α : Type w} {m n : ℕ}
    (φ : L.BoundedFormula α (m + 1)) (σ : Fin m → L.Term (α ⊕ Fin n)) :
    substBound (∃' φ) σ = ∃' (substBound φ (liftBoundSubst σ)) := rfl

private lemma realize_term_subst_sumElim {L : Language.{u, v}} {M : Type z} [L.Structure M]
    {α : Type w} {m n : ℕ} (t : L.Term (α ⊕ Fin m)) (σ : Fin m → L.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (t.subst (Sum.elim (fun a ↦ .var (.inl a)) σ)).realize (Sum.elim v xs) =
      t.realize (Sum.elim v (fun i ↦ (σ i).realize (Sum.elim v xs))) := by
  rw [Term.realize_subst]
  congr 1
  ext x
  cases x <;> rfl

private lemma realize_liftBoundSubst {L : Language.{u, v}} {M : Type z} [L.Structure M]
    {α : Type w} {m n : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) (a : M) :
    (fun i ↦ (liftBoundSubst σ i).realize (Sum.elim v (Fin.snoc xs a))) =
      Fin.snoc (fun i ↦ (σ i).realize (Sum.elim v xs)) a := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [liftBoundSubst]
  · simp only [liftBoundSubst, Fin.snoc_castSucc, Term.realize_relabel]
    congr 1
    ext x
    rcases x with _ | k
    · rfl
    · exact @Fin.snoc_castSucc n (fun _ ↦ M) a xs k

/-- Semantic realization of `substBound`: realizing `substBound φ σ` under `(v, xs)` agrees with
realizing `φ` under `(v, fun i ↦ (σ i).realize (Sum.elim v xs))`. -/
@[simp]
theorem realize_substBound {L : Language.{u, v}} {M : Type z} [L.Structure M] {α : Type w}
    {m n : ℕ} (φ : L.BoundedFormula α m) (σ : Fin m → L.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (substBound φ σ).Realize v xs ↔
      φ.Realize v (fun i ↦ (σ i).realize (Sum.elim v xs)) := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [substBound, _root_.FirstOrder.Language.BoundedFormula.Realize,
      realize_term_subst_sumElim]
  | rel R ts =>
    simp only [substBound, _root_.FirstOrder.Language.BoundedFormula.Realize,
      realize_term_subst_sumElim]
  | imp _ _ ih₁ ih₂ =>
    simp only [substBound_imp, _root_.FirstOrder.Language.BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [substBound_all, _root_.FirstOrder.Language.BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    rw [ih (liftBoundSubst σ) (Fin.snoc xs a), realize_liftBoundSubst]

/-- The set of function symbols occurring in a bounded formula `φ : L.BoundedFormula α n`. -/
abbrev functionsIn {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α n) : Set (Σ k, L.Functions k) :=
  _root_.FirstOrder.Language.BoundedFormula.functionsIn φ

/-- The set of relation symbols occurring in a bounded formula `φ : L.BoundedFormula α n`. -/
abbrev relationsIn {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α n) : Set (Σ k, L.Relations k) :=
  _root_.FirstOrder.Language.BoundedFormula.relationsIn φ

/-- Every bounded formula contains only finitely many function symbols. -/
theorem functionsIn_finite {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α n) : (functionsIn φ).Finite :=
  _root_.FirstOrder.Language.BoundedFormula.finite_functionsIn φ

/-- Every bounded formula contains only finitely many relation symbols. -/
theorem relationsIn_finite {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α n) : (relationsIn φ).Finite :=
  _root_.FirstOrder.Language.BoundedFormula.finite_relationsIn φ

end BoundedFormula

namespace LHom

/-- Any bounded formula `φ : L.BoundedFormula α n` whose function and relation symbols lie in the
image of `ι : L₀ →ᴸ L` lifts to some `φ₀ : L₀.BoundedFormula α n` with
`ι.onBoundedFormula φ₀ = φ`. -/
theorem exists_eq_onBoundedFormula_of_subset_range {L₀ : Language.{u, v}} {L : Language.{u', v'}}
    (ι : L₀ →ᴸ L) {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n)
    (hF : ∀ s ∈ BoundedFormula.functionsIn φ,
      ∃ s₀ : Σ k, L₀.Functions k, (⟨s₀.1, ι.onFunction s₀.2⟩ : Σ k, L.Functions k) = s)
    (hR : ∀ s ∈ BoundedFormula.relationsIn φ,
      ∃ s₀ : Σ k, L₀.Relations k, (⟨s₀.1, ι.onRelation s₀.2⟩ : Σ k, L.Relations k) = s) :
    ∃ φ₀ : L₀.BoundedFormula α n, ι.onBoundedFormula φ₀ = φ :=
  _root_.FirstOrder.Language.LHom.exists_eq_onBoundedFormula_of_subset_range ι φ
    (fun _ hs ↦ hF _ hs) (fun _ hs ↦ hR _ hs)

/-- Formula specialization of `exists_eq_onBoundedFormula_of_subset_range`. -/
theorem exists_eq_onFormula_of_subset_range {L₀ : Language.{u, v}} {L : Language.{u', v'}}
    (ι : L₀ →ᴸ L) {α : Type w} (φ : L.Formula α)
    (hF : ∀ s ∈ BoundedFormula.functionsIn φ,
      ∃ s₀ : Σ k, L₀.Functions k, (⟨s₀.1, ι.onFunction s₀.2⟩ : Σ k, L.Functions k) = s)
    (hR : ∀ s ∈ BoundedFormula.relationsIn φ,
      ∃ s₀ : Σ k, L₀.Relations k, (⟨s₀.1, ι.onRelation s₀.2⟩ : Σ k, L.Relations k) = s) :
    ∃ φ₀ : L₀.Formula α, ι.onFormula φ₀ = φ :=
  exists_eq_onBoundedFormula_of_subset_range ι φ hF hR

/-- Sentence specialization of `exists_eq_onBoundedFormula_of_subset_range`. -/
theorem exists_eq_onSentence_of_subset_range {L₀ : Language.{u, v}} {L : Language.{u', v'}}
    (ι : L₀ →ᴸ L) (A : L.Sentence)
    (hF : ∀ s ∈ BoundedFormula.functionsIn A,
      ∃ s₀ : Σ k, L₀.Functions k, (⟨s₀.1, ι.onFunction s₀.2⟩ : Σ k, L.Functions k) = s)
    (hR : ∀ s ∈ BoundedFormula.relationsIn A,
      ∃ s₀ : Σ k, L₀.Relations k, (⟨s₀.1, ι.onRelation s₀.2⟩ : Σ k, L.Relations k) = s) :
    ∃ A₀ : L₀.Sentence, ι.onSentence A₀ = A :=
  _root_.FirstOrder.Language.LHom.exists_eq_onSentence_of_subset_range ι A
    (fun _ hs ↦ hF _ hs) (fun _ hs ↦ hR _ hs)

end LHom

end PaperLib.FirstOrder
