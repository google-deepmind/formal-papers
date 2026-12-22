module

public import Mathlib.ModelTheory.Satisfiability

import Mathlib.Order.Zorn

/-!
# Hilbert-Style First-Order Proof System and Gödel's Completeness Theorem

A standard Hilbert-style deductive calculus `FirstOrder.Language.Theory.Provable` for first-order
logic with equality on `L.BoundedFormula Empty n` over an arbitrary first-order language
`L : Language.{u, v}`, together with de Bruijn variable substitution (`BoundedFormula.substIdx`,
`BoundedFormula.substIdxLast`), soundness (`Theory.Provable.models`), the deduction theorem
(`Theory.provable_imp_iff_provable_insert`), finite support (`Theory.exists_finset_provable`),
Henkin's model-existence construction (`Theory.isSatisfiable_of_not_provable_bot`), and
Gödel's Soundness and Completeness Theorem (`Theory.provable_iff_models`).

## Main declarations

- `FirstOrder.Language.Term.substIdx`, `FirstOrder.Language.BoundedFormula.substIdx`,
  `FirstOrder.Language.BoundedFormula.substIdxLast`,
  `FirstOrder.Language.BoundedFormula.realize_substIdxLast`,
  `FirstOrder.Language.BoundedFormula.liftSentence`: de Bruijn variable substitution and iterated
  sentence lifting.
- `FirstOrder.Language.Theory.Provable`, `FirstOrder.Language.Theory.Provable.mono`,
`FirstOrder.Language.Theory.Provable.models`, `FirstOrder.Language.Theory.exists_finset_provable`,
`FirstOrder.Language.Theory.provable_imp_iff_provable_insert`: Hilbert-style first-order proof
system, soundness, finite support, and the deduction theorem.
- `FirstOrder.Language.Theory.isSatisfiable_of_not_provable_bot`,
  `FirstOrder.Language.Theory.isSatisfiable_iff_not_provable_bot`,
  `FirstOrder.Language.Theory.provable_iff_models`: Henkin model existence and Gödel's
  Completeness Theorem.
- Non-vacuity and separation witnesses: `Theory.provable_top`, `Theory.not_provable_bot_empty`,
  `Theory.provable_singleton_bot`.

## References

* Stefan Hetzl, Jannik Vierling, *Induction and Skolemization in saturation theorem proving*,
  arXiv:2105.07734 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u u' v

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. De Bruijn Substitution and Sentence Lifting -/

section Substitution

variable {L : Language.{u, v}}

/-- Variable map substituting `u : L.Term (Empty ⊕ Fin k)` for bound variable `k ≤ n` inside
scope `n + 1` and decrementing bound variables `> k` by `1`. -/
@[expose]
def substIdxVar {k n : ℕ} (hk : k ≤ n) (u : L.Term (Empty ⊕ Fin k)) :
    Empty ⊕ Fin (n + 1) → L.Term (Empty ⊕ Fin n)
  | .inl e => e.elim
  | .inr i =>
    if hlt : i.val < k then Term.var (.inr ⟨i.val, by omega⟩)
    else if _ : i.val = k then u.relabel (Sum.map id (Fin.castLE hk))
    else Term.var (.inr ⟨i.val - 1, by omega⟩)

/-- Substitute `u : L.Term (Empty ⊕ Fin k)` for bound variable `k ≤ n` inside a term. -/
@[expose]
def Term.substIdx {k n : ℕ} (hk : k ≤ n) (t : L.Term (Empty ⊕ Fin (n + 1)))
    (u : L.Term (Empty ⊕ Fin k)) : L.Term (Empty ⊕ Fin n) :=
  t.subst (substIdxVar hk u)

/-- Substitute `u : L.Term (Empty ⊕ Fin k)` for bound variable `k ≤ n` inside a bounded formula. -/
@[expose]
def BoundedFormula.substIdx {k : ℕ} :
    ∀ {n : ℕ}, k ≤ n → L.BoundedFormula Empty (n + 1) → L.Term (Empty ⊕ Fin k) →
      L.BoundedFormula Empty n
  | _, _, .falsum, _ => .falsum
  | _, hk, .equal t₁ t₂, u => .equal (t₁.substIdx hk u) (t₂.substIdx hk u)
  | _, hk, .rel R ts, u => .rel R fun i ↦ (ts i).substIdx hk u
  | _, hk, .imp φ₁ φ₂, u => (φ₁.substIdx hk u).imp (φ₂.substIdx hk u)
  | _, hk, .all φ, u => (φ.substIdx (hk.trans (Nat.le_succ _)) u).all

/-- Substitute `u : L.Term (Empty ⊕ Fin k)` for the outermost bound variable `Fin.last k` in a
bounded formula `φ : L.BoundedFormula Empty (k + 1)`. -/
@[expose]
def BoundedFormula.substIdxLast {k : ℕ} (φ : L.BoundedFormula Empty (k + 1))
    (u : L.Term (Empty ⊕ Fin k)) : L.BoundedFormula Empty k :=
  φ.substIdx le_rfl u

/-- Definitional equation unfolding `BoundedFormula.substIdxLast`. -/
theorem BoundedFormula.substIdxLast_def {k : ℕ} (φ : L.BoundedFormula Empty (k + 1))
    (u : L.Term (Empty ⊕ Fin k)) : φ.substIdxLast u = φ.substIdx le_rfl u := rfl

/-- Alias for `BoundedFormula.substIdxLast` substituting `u` for the outermost bound variable. -/
abbrev BoundedFormula.substLast {k : ℕ} (φ : L.BoundedFormula Empty (k + 1))
    (u : L.Term (Empty ⊕ Fin k)) : L.BoundedFormula Empty k := φ.substIdxLast u

@[simp]
theorem Term.substIdx_var_inr {k n : ℕ} (hk : k ≤ n) (i : Fin (n + 1))
    (u : L.Term (Empty ⊕ Fin k)) :
    (Term.var (.inr i) : L.Term (Empty ⊕ Fin (n + 1))).substIdx hk u =
      if hlt : i.val < k then Term.var (.inr ⟨i.val, by omega⟩)
      else if _ : i.val = k then u.relabel (Sum.map id (Fin.castLE hk))
      else Term.var (.inr ⟨i.val - 1, by omega⟩) := rfl

@[simp]
theorem Term.substIdx_func {k n m : ℕ} (hk : k ≤ n) (f : L.Functions m)
    (ts : Fin m → L.Term (Empty ⊕ Fin (n + 1))) (u : L.Term (Empty ⊕ Fin k)) :
    (Term.func f ts).substIdx hk u = Term.func f fun i ↦ (ts i).substIdx hk u := rfl

@[simp]
theorem BoundedFormula.substIdx_falsum {k n : ℕ} (hk : k ≤ n) (u : L.Term (Empty ⊕ Fin k)) :
    (BoundedFormula.falsum : L.BoundedFormula Empty (n + 1)).substIdx hk u = .falsum := by
  simp [BoundedFormula.substIdx]

@[simp]
theorem BoundedFormula.substIdx_equal {k n : ℕ} (hk : k ≤ n)
    (t₁ t₂ : L.Term (Empty ⊕ Fin (n + 1))) (u : L.Term (Empty ⊕ Fin k)) :
    (BoundedFormula.equal t₁ t₂).substIdx hk u = .equal (t₁.substIdx hk u) (t₂.substIdx hk u) := by
  simp [BoundedFormula.substIdx]

@[simp]
theorem BoundedFormula.substIdx_rel {k n m : ℕ} (hk : k ≤ n)
    (R : L.Relations m) (ts : Fin m → L.Term (Empty ⊕ Fin (n + 1)))
    (u : L.Term (Empty ⊕ Fin k)) :
    (BoundedFormula.rel R ts).substIdx hk u = .rel R fun i ↦ (ts i).substIdx hk u := by
  simp [BoundedFormula.substIdx]

@[simp]
theorem BoundedFormula.substIdx_imp {k n : ℕ} (hk : k ≤ n)
    (φ₁ φ₂ : L.BoundedFormula Empty (n + 1)) (u : L.Term (Empty ⊕ Fin k)) :
    (φ₁.imp φ₂).substIdx hk u = (φ₁.substIdx hk u).imp (φ₂.substIdx hk u) := by
  simp [BoundedFormula.substIdx]

@[simp]
theorem BoundedFormula.substIdx_all {k n : ℕ} (hk : k ≤ n)
    (φ : L.BoundedFormula Empty (n + 1 + 1)) (u : L.Term (Empty ⊕ Fin k)) :
    φ.all.substIdx hk u = (φ.substIdx (hk.trans (Nat.le_succ _)) u).all := by
  simp [BoundedFormula.substIdx]

private def insertAt {M : Type*} {k n : ℕ} (_ : k ≤ n) (xs : Fin n → M) (a : M) :
    Fin (n + 1) → M := fun i ↦
  if hlt : i.val < k then xs ⟨i.val, by omega⟩
  else if _ : i.val = k then a
  else xs ⟨i.val - 1, by omega⟩

private lemma snoc_insertAt {M : Type*} {k n : ℕ} (hk : k ≤ n) (xs : Fin n → M) (a b : M) :
    Fin.snoc (insertAt hk xs a) b = insertAt (hk.trans (Nat.le_succ n)) (Fin.snoc xs b) a := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have h1 : ¬ ((Fin.last (n + 1)).val < k) := by simp; omega
    have h2 : ¬ ((Fin.last (n + 1)).val = k) := by simp; omega
    simp only [Fin.snoc_last, insertAt, h1, h2, ↓reduceDIte]
    have hlast : (⟨(Fin.last (n + 1)).val - 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp)
    rw [hlast, Fin.snoc_last]
  · simp only [Fin.snoc_castSucc, insertAt, Fin.val_castSucc]
    have hj := j.isLt
    split_ifs with hlt heq
    · have hcast : (⟨j.val, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨j.val, by omega⟩ := rfl
      rw [hcast, Fin.snoc_castSucc]
    · rfl
    · have hcast : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨j.val - 1, by omega⟩ := rfl
      rw [hcast, Fin.snoc_castSucc]

private lemma realize_substIdxTerm {M : Type*} [L.Structure M] {k n : ℕ} (hk : k ≤ n)
    (u : L.Term (Empty ⊕ Fin k)) (t : L.Term (Empty ⊕ Fin (n + 1))) (xs : Fin n → M) :
    (t.substIdx hk u).realize (Sum.elim Empty.elim xs) =
      t.realize (Sum.elim Empty.elim
        (insertAt hk xs (u.realize (Sum.elim Empty.elim (xs ∘ Fin.castLE hk))))) := by
  rw [Term.substIdx, Term.realize_subst]
  congr 1; ext x; rcases x with e | i; · exact e.elim
  simp only [Sum.elim_inr, substIdxVar, insertAt]
  split_ifs with hlt heq
  · rfl
  · rw [Term.realize_relabel, Sum.elim_comp_map]; rfl
  · rfl

private lemma realize_substIdx {M : Type*} [L.Structure M] {k : ℕ}
    (u : L.Term (Empty ⊕ Fin k)) :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : L.BoundedFormula Empty (n + 1)) (xs : Fin n → M),
      (φ.substIdx hk u).Realize Empty.elim xs ↔
        φ.Realize Empty.elim
          (insertAt hk xs (u.realize (Sum.elim Empty.elim (xs ∘ Fin.castLE hk)))) := by
  intro n hk φ
  have hgen : ∀ (m : ℕ) (ψ : L.BoundedFormula Empty m) (n : ℕ) (hm : m = n + 1) (hk : k ≤ n)
      (xs : Fin n → M),
      ((hm ▸ ψ).substIdx hk u).Realize Empty.elim xs ↔
        (hm ▸ ψ).Realize Empty.elim
          (insertAt hk xs (u.realize (Sum.elim Empty.elim (xs ∘ Fin.castLE hk)))) := by
    intro m ψ
    induction ψ with
    | falsum => intro n hm hk xs; subst hm; simp [BoundedFormula.Realize]
    | equal t₁ t₂ =>
      intro n hm hk xs; subst hm
      simp only [BoundedFormula.substIdx_equal, BoundedFormula.Realize, realize_substIdxTerm]
    | rel R ts =>
      intro n hm hk xs; subst hm
      simp only [BoundedFormula.substIdx_rel, BoundedFormula.Realize]
      exact iff_of_eq (congrArg (Structure.RelMap R)
        (funext fun i ↦ realize_substIdxTerm hk u (ts i) xs))
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro n hm hk xs; subst hm
      simp only [BoundedFormula.substIdx_imp, BoundedFormula.realize_imp,
        ih₁ n rfl hk, ih₂ n rfl hk]
    | all ψ ih =>
      intro n hm hk xs; subst hm
      simp only [BoundedFormula.substIdx_all, BoundedFormula.realize_all]
      refine forall_congr' fun b ↦ ?_
      rw [ih (n + 1) rfl (hk.trans (Nat.le_succ n)) (Fin.snoc xs b)]
      have hcomp : Fin.snoc xs b ∘ Fin.castLE (hk.trans (Nat.le_succ n)) = xs ∘ Fin.castLE hk := by
        ext i
        have hc : Fin.castLE (hk.trans (Nat.le_succ n)) i = Fin.castSucc (Fin.castLE hk i) := rfl
        simp only [Function.comp_apply, hc, Fin.snoc_castSucc]
      rw [hcomp, snoc_insertAt]
  exact hgen (n + 1) φ n rfl hk

/-- Semantic evaluation of `BoundedFormula.substIdxLast φ u`: replacing the outermost bound variable
by `u` corresponds to extending the assignment `xs` by the value of `u`. -/
@[simp]
theorem BoundedFormula.realize_substIdxLast {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (u : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substIdxLast u).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (Fin.snoc xs (u.realize (Sum.elim Empty.elim xs))) := by
  rw [substIdxLast, realize_substIdx]
  have hcomp : xs ∘ Fin.castLE le_rfl = xs := by ext i; rfl
  rw [hcomp]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [insertAt]
  · simp [insertAt, j.isLt]

alias BoundedFormula.realize_substLast := BoundedFormula.realize_substIdxLast

/-- Iterated lifting of a sentence `σ : L.Sentence` to bound-variable level `n`. -/
@[expose]
def BoundedFormula.liftSentence : ∀ (n : ℕ), L.Sentence → L.BoundedFormula Empty n
  | 0, σ => σ
  | n + 1, σ => (liftSentence n σ).liftAt 1 n

@[simp]
theorem BoundedFormula.liftSentence_zero (σ : L.Sentence) :
    BoundedFormula.liftSentence 0 σ = σ := rfl

@[simp]
theorem BoundedFormula.liftSentence_succ (n : ℕ) (σ : L.Sentence) :
    BoundedFormula.liftSentence (n + 1) σ = (BoundedFormula.liftSentence n σ).liftAt 1 n := rfl

/-- Realization of `liftSentence n σ` does not depend on the bound-variable assignment `xs`. -/
@[simp]
theorem BoundedFormula.realize_liftSentence {M : Type*} [L.Structure M] (n : ℕ)
    (σ : L.Sentence) (xs : Fin n → M) :
    (BoundedFormula.liftSentence n σ).Realize Empty.elim xs ↔ M ⊨ σ := by
  induction n with
  | zero =>
    have hv : (default : Empty → M) = Empty.elim := funext fun e ↦ e.elim
    have hxs : xs = default := funext fun i ↦ i.elim0
    rw [liftSentence_zero, hxs]; simp only [Sentence.Realize, Formula.Realize, hv]
  | succ n ih => rw [liftSentence_succ, BoundedFormula.realize_liftAt_one_self, ih]

end Substitution

/-! ### 2. Hilbert-Style First-Order Proof System -/

namespace Theory

/-- Standard Hilbert-style first-order derivability `T ⊢ φ` with equality on bounded formulas
`L.BoundedFormula Empty n` over an arbitrary first-order language `L`. -/
inductive Provable {L : Language.{u, v}} (T : L.Theory) :
    ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | ax {σ : L.Sentence} (h : σ ∈ T) : Provable T σ
  | propK {n : ℕ} (φ ψ : L.BoundedFormula Empty n) : Provable T (φ ⟹ (ψ ⟹ φ))
  | propS {n : ℕ} (φ ψ χ : L.BoundedFormula Empty n) :
      Provable T ((φ ⟹ (ψ ⟹ χ)) ⟹ ((φ ⟹ ψ) ⟹ (φ ⟹ χ)))
  | propDNE {n : ℕ} (φ : L.BoundedFormula Empty n) : Provable T (φ.not.not ⟹ φ)
  | allInst {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) (t : L.Term (Empty ⊕ Fin n)) :
      Provable T (φ.all ⟹ φ.substIdxLast t)
  | allDist {n : ℕ} (φ ψ : L.BoundedFormula Empty (n + 1)) :
      Provable T ((φ ⟹ ψ).all ⟹ (φ.all ⟹ ψ.all))
  | allVac {n : ℕ} (φ : L.BoundedFormula Empty n) :
      Provable T (φ ⟹ (φ.liftAt 1 n).all)
  | allNonempty {n : ℕ} (φ : L.BoundedFormula Empty n) :
      Provable T ((φ.liftAt 1 n).all ⟹ φ)
  | eqRefl {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : Provable T (t.bdEqual t)
  | eqSymm {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
      Provable T (t₁.bdEqual t₂ ⟹ t₂.bdEqual t₁)
  | eqTrans {n : ℕ} (t₁ t₂ t₃ : L.Term (Empty ⊕ Fin n)) :
      Provable T (t₁.bdEqual t₂ ⟹ (t₂.bdEqual t₃ ⟹ t₁.bdEqual t₃))
  | funcCong {n m : ℕ} (f : L.Functions m) (ts₁ ts₂ : Fin m → L.Term (Empty ⊕ Fin n)) :
      Provable T ((List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr BoundedFormula.imp
        ((Term.func f ts₁).bdEqual (Term.func f ts₂)))
  | relCong {n m : ℕ} (R : L.Relations m) (ts₁ ts₂ : Fin m → L.Term (Empty ⊕ Fin n)) :
      Provable T ((List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr BoundedFormula.imp
        ((BoundedFormula.rel R ts₁) ⟹ (BoundedFormula.rel R ts₂)))
  | mp {n : ℕ} {φ ψ : L.BoundedFormula Empty n}
      (h₁ : Provable T (φ ⟹ ψ)) (h₂ : Provable T φ) : Provable T ψ
  | gen {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} (h : Provable T φ) : Provable T φ.all
  | weaken {n : ℕ} {φ : L.BoundedFormula Empty n} (h : Provable T φ) :
      Provable T (φ.liftAt 1 n)

section BasicCalculus

variable {L : Language.{u, v}} {T T' : L.Theory}

/-- Monotonicity of Hilbert derivability in the theory `T`. -/
theorem Provable.mono (hsub : T ⊆ T') {n : ℕ} {φ : L.BoundedFormula Empty n}
    (h : Provable T φ) : Provable T' φ := by
  induction h with
  | ax hmem => exact .ax (hsub hmem)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen _ ih => exact .gen ih
  | weaken _ ih => exact .weaken ih
  | _ => constructor!

/-- Finite support (compactness of derivations): every proof uses only finitely many axioms of `T`.
-/
theorem exists_finset_provable {n : ℕ} {φ : L.BoundedFormula Empty n} (h : Provable T φ) :
    ∃ F : Finset L.Sentence, (F : L.Theory) ⊆ T ∧ Provable (F : L.Theory) φ := by
  classical
  induction h with
  | @ax σ hmem => exact ⟨{σ}, by simpa using hmem, .ax (by simp)⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hp₁⟩ := ih₁; obtain ⟨F₂, hF₂, hp₂⟩ := ih₂
    exact ⟨F₁ ∪ F₂, by simp [Set.union_subset_iff, hF₁, hF₂],
      .mp (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | gen _ ih => obtain ⟨F, hF, hp⟩ := ih; exact ⟨F, hF, .gen hp⟩
  | weaken _ ih => obtain ⟨F, hF, hp⟩ := ih; exact ⟨F, hF, .weaken hp⟩
  | _ => exact ⟨∅, by simp, by constructor!⟩

/-- **Soundness Theorem**: every bounded formula provable from `T` holds at every tuple in every
nonempty model `M ⊨ T`. -/
theorem Provable.sound {n : ℕ} {φ : L.BoundedFormula Empty n} (h : Provable T φ)
    (M : Type*) [L.Structure M] [Nonempty M] [M ⊨ T] (xs : Fin n → M) :
    φ.Realize Empty.elim xs := by
  induction h with
  | @ax σ hmem =>
    have hM : M ⊨ σ := realize_sentence_of_mem T hmem
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) xs] using hM
  | propK _ _ => simp only [BoundedFormula.realize_imp]; intro h _; exact h
  | propS _ _ _ => simp only [BoundedFormula.realize_imp]; tauto
  | propDNE _ => simp
  | allInst φ t =>
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_substIdxLast]
    intro hall; exact hall _
  | allDist _ _ =>
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all]
    exact fun h₁ h₂ a ↦ h₁ a (h₂ a)
  | allVac _ =>
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_liftAt_one_self]
    intro hφ a
    have hcomp : Fin.snoc xs a ∘ Fin.castSucc = xs := funext fun i ↦ by simp
    rwa [hcomp]
  | allNonempty _ =>
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_liftAt_one_self]
    intro hall; obtain ⟨a⟩ := (inferInstance : Nonempty M)
    have hcomp : Fin.snoc xs a ∘ Fin.castSucc = xs := funext fun i ↦ by simp
    simpa [hcomp] using hall a
  | eqRefl _ => simp
  | eqSymm _ _ => simp [eq_comm]
  | eqTrans _ _ _ =>
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
    exact Eq.trans
  | funcCong f ts₁ ts₂ =>
    rw [BoundedFormula.realize_foldr_imp]; intro heq
    simp only [BoundedFormula.realize_bdEqual, Term.realize_func]; congr 1; ext i
    simpa only [BoundedFormula.realize_bdEqual] using
      heq ((ts₁ i).bdEqual (ts₂ i)) (List.mem_ofFn.2 ⟨i, rfl⟩)
  | relCong R ts₁ ts₂ =>
    rw [BoundedFormula.realize_foldr_imp]; intro heq
    simp only [BoundedFormula.Realize]
    have hts : (fun i ↦ (ts₁ i).realize (Sum.elim Empty.elim xs)) =
        (fun i ↦ (ts₂ i).realize (Sum.elim Empty.elim xs)) := funext fun i ↦ by
      simpa only [BoundedFormula.realize_bdEqual] using
        heq ((ts₁ i).bdEqual (ts₂ i)) (List.mem_ofFn.2 ⟨i, rfl⟩)
    rw [hts]; exact id
  | mp _ _ ih₁ ih₂ => exact ih₁ xs (ih₂ xs)
  | gen _ ih => simp only [BoundedFormula.realize_all]; exact fun a ↦ ih (Fin.snoc xs a)
  | weaken _ ih => rw [BoundedFormula.realize_liftAt_one_self]; exact ih (xs ∘ Fin.castSucc)

/-- **Soundness of the Hilbert calculus**: every derivable bounded formula is semantically
entailed by `T`. -/
theorem Provable.models {n : ℕ} {φ : L.BoundedFormula Empty n} (h : Provable T φ) : T ⊨ᵇ φ :=
  fun M v xs ↦ by
    have hv : v = Empty.elim := funext fun e ↦ e.elim
    subst hv; exact h.sound M xs

/-- Reflexivity of implication `T ⊢ φ ⟹ φ`. -/
theorem Provable.imp_refl {n : ℕ} (φ : L.BoundedFormula Empty n) : Provable T (φ ⟹ φ) :=
  .mp (.mp (.propS φ (φ ⟹ φ) φ) (.propK φ (φ ⟹ φ))) (.propK φ φ)

/-- Transitivity of implication. -/
theorem Provable.imp_trans {n : ℕ} {φ ψ χ : L.BoundedFormula Empty n}
    (h₁ : Provable T (φ ⟹ ψ)) (h₂ : Provable T (ψ ⟹ χ)) : Provable T (φ ⟹ χ) :=
  .mp (.mp (.propS φ ψ χ) (.mp (.propK (ψ ⟹ χ) φ) h₂)) h₁

/-- Ex falso quodlibet: `T ⊢ ⊥ ⟹ φ`. -/
theorem Provable.efq {n : ℕ} (φ : L.BoundedFormula Empty n) : Provable T (⊥ ⟹ φ) :=
  .imp_trans (.propK (⊥ : L.BoundedFormula Empty n) φ.not) (.propDNE φ)

private lemma provable_imp_liftSentence_of_insert {σ : L.Sentence} :
    ∀ {n : ℕ} {φ : L.BoundedFormula Empty n},
      Provable (insert σ T) φ → Provable T (BoundedFormula.liftSentence n σ ⟹ φ) := by
  intro n φ h
  induction h with
  | @ax τ hmem =>
    rcases Set.mem_insert_iff.1 hmem with rfl | hT
    · exact Provable.imp_refl τ
    · exact .mp (.propK τ σ) (.ax hT)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.propS _ _ _) ih₁) ih₂
  | @gen m ψ _ ih =>
    exact Provable.imp_trans (.allVac (BoundedFormula.liftSentence m σ))
      (.mp (.allDist _ _) (.gen ih))
  | weaken _ ih => exact .weaken ih
  | _ => exact .mp (.propK _ _) (by constructor!)

/-- **Deduction Theorem** for sentences: `insert σ T ⊢ τ` if and only if `T ⊢ σ ⟹ τ`. -/
theorem provable_imp_iff_provable_insert (T : L.Theory) (σ τ : L.Sentence) :
    Provable T (σ ⟹ τ) ↔ Provable (insert σ T) τ :=
  ⟨fun h ↦ .mp (h.mono (Set.subset_insert σ T)) (.ax (Set.mem_insert σ T)),
    provable_imp_liftSentence_of_insert⟩

/-- Classical proof by contradiction: if `insert (∼σ) T ⊢ ⊥`, then `T ⊢ σ`. -/
theorem Provable.by_contra {σ : L.Sentence} (h : Provable (insert σ.not T) (⊥ : L.Sentence)) :
    Provable T σ :=
  .mp (.propDNE σ) ((provable_imp_iff_provable_insert T σ.not ⊥).2 h)

/-- Truth `⊤` is provable in every theory `T`. -/
theorem provable_top (T : L.Theory) : Provable T (⊤ : L.Sentence) := Provable.imp_refl ⊥

/-- The empty theory does not prove `⊥`. -/
theorem not_provable_bot_empty (L : Language.{u, v}) :
    ¬ Provable (∅ : L.Theory) (⊥ : L.Sentence) := fun h ↦ by
  obtain ⟨M⟩ := isSatisfiable_empty L
  exact h.models M Empty.elim default

/-- The inconsistent singleton theory `{⊥}` proves every sentence `σ`. -/
theorem provable_singleton_bot (L : Language.{u, v}) (σ : L.Sentence) :
    Provable ({⊥} : L.Theory) σ := .mp (Provable.efq σ) (.ax (Set.mem_singleton ⊥))

end BasicCalculus

/-! ### 3. Unified Constant Replacement and Henkin Completeness -/

section HenkinCompleteness

variable {L : Language.{u, v}}

private def substConstsTerm {L' : Language.{u', v}} {α : Type (max u v)}
    (φL : L →ᴸ L') (fc : α → Option L'.Constants) {k : ℕ} :
    L[[α]].Term (Empty ⊕ Fin k) → L'.Term (Empty ⊕ Fin (k + 1))
  | .var (.inl e) => e.elim
  | .var (.inr i) => Term.var (.inr i.succ)
  | .func (.inl f) ts => Term.func (φL.onFunction f) fun i ↦ substConstsTerm φL fc (ts i)
  | .func (l := 0) (.inr a) _ =>
    match fc a with | none => Term.var (.inr 0) | some b => Term.func b ![]
  | .func (l := _ + 1) (.inr e) _ => e.elim

private def substConsts {L' : Language.{u', v}} {α : Type (max u v)}
    (φL : L →ᴸ L') (fc : α → Option L'.Constants) :
    ∀ {k : ℕ}, L[[α]].BoundedFormula Empty k → L'.BoundedFormula Empty (k + 1)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (substConstsTerm φL fc t₁) (substConstsTerm φL fc t₂)
  | _, .rel (.inl R) ts => .rel (φL.onRelation R) fun i ↦ substConstsTerm φL fc (ts i)
  | _, .rel (.inr r) _ => r.elim
  | _, .imp φ₁ φ₂ => (substConsts φL fc φ₁).imp (substConsts φL fc φ₂)
  | _, .all φ => (substConsts φL fc φ).all

private lemma substConstsTerm_relabel_castLE {L' : Language.{u', v}} {α : Type (max u v)}
    (φL : L →ᴸ L') (fc : α → Option L'.Constants) {k m : ℕ} (h : k ≤ m)
    (t : L[[α]].Term (Empty ⊕ Fin k)) :
    substConstsTerm φL fc (t.relabel (Sum.map id (Fin.castLE h))) =
      (substConstsTerm φL fc t).relabel (Sum.map id (Fin.castLE (Nat.add_le_add_right h 1))) := by
  induction t with
  | var x => rcases x with e | i; · exact e.elim
             rfl
  | func f ts ih =>
    rcases f with f | f
    · simp only [Term.relabel, substConstsTerm]; congr 1; ext i; exact ih i
    · rename_i ar; cases ar with
      | zero =>
        simp only [Term.relabel, substConstsTerm]
        cases fc f with
        | none => rfl
        | some b => simp only [Term.relabel]; congr 1; ext i; exact i.elim0
      | succ _ => exact f.elim

private lemma substConstsTerm_substIdx {L' : Language.{u', v}} {α : Type (max u v)}
    (φL : L →ᴸ L') (fc : α → Option L'.Constants) {k n : ℕ} (hk : k ≤ n)
    (u : L[[α]].Term (Empty ⊕ Fin k)) (t : L[[α]].Term (Empty ⊕ Fin (n + 1))) :
    substConstsTerm φL fc (t.substIdx hk u) =
      (substConstsTerm φL fc t).substIdx (Nat.add_le_add_right hk 1) (substConstsTerm φL fc u) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp only [Term.substIdx, Term.subst, substIdxVar]
    split_ifs with hlt heq
    · have h1 : i.succ.val < k + 1 := by simp; omega
      simp only [substConstsTerm, Term.subst, substIdxVar, h1, ↓reduceDIte]; rfl
    · have h2 : i.succ.val = k + 1 := by simp; omega
      simp only [substConstsTerm, Term.subst, substIdxVar, h2, lt_irrefl, ↓reduceDIte]
      exact substConstsTerm_relabel_castLE φL fc hk u
    · have h1 : ¬ (i.succ.val < k + 1) := by simp; omega
      have h2 : ¬ (i.succ.val = k + 1) := by simp; omega
      simp only [substConstsTerm, Term.subst, substIdxVar, h1, h2, ↓reduceDIte]
      congr 2; apply Fin.ext; dsimp; omega
  | func f ts ih =>
    rcases f with f | f
    · change Term.func (φL.onFunction f) _ = Term.func (φL.onFunction f) _
      congr 1; funext i; exact ih i
    · rename_i ar; cases ar with
      | zero =>
        simp only [Term.substIdx, Term.subst, substConstsTerm]
        cases fc f with
        | none =>
          simp only [Term.subst, substIdxVar, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]; rfl
        | some b => simp only [Term.subst]; congr 1; funext i; exact i.elim0
      | succ _ => exact f.elim

private lemma substConsts_substIdx {L' : Language.{u', v}} {α : Type (max u v)}
    (φL : L →ᴸ L') (fc : α → Option L'.Constants) {k : ℕ} (u : L[[α]].Term (Empty ⊕ Fin k)) :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : L[[α]].BoundedFormula Empty (n + 1)),
      substConsts φL fc (φ.substIdx hk u) =
        (substConsts φL fc φ).substIdx (Nat.add_le_add_right hk 1) (substConstsTerm φL fc u) := by
  intro n hk φ
  have hgen : ∀ (m : ℕ) (ψ : L[[α]].BoundedFormula Empty m) (n : ℕ) (hm : m = n + 1) (hk : k ≤ n),
      substConsts φL fc ((hm ▸ ψ).substIdx hk u) =
        (substConsts φL fc (hm ▸ ψ)).substIdx (Nat.add_le_add_right hk 1)
          (substConstsTerm φL fc u) := by
    intro m ψ; induction ψ with
    | falsum => intro n hm hk; subst hm; simp [substConsts]
    | equal t₁ t₂ =>
      intro n hm hk; subst hm
      simp only [BoundedFormula.substIdx_equal, substConsts, substConstsTerm_substIdx]
    | rel R ts =>
      intro n hm hk; subst hm; dsimp only
      rw [BoundedFormula.substIdx_rel]; rcases R with R | R
      · simp only [substConsts, BoundedFormula.substIdx_rel]
        congr 1; funext i; exact substConstsTerm_substIdx φL fc hk u (ts i)
      · exact R.elim
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro n hm hk; subst hm
      simp only [BoundedFormula.substIdx_imp, substConsts, ih₁ n rfl hk, ih₂ n rfl hk]
    | all ψ ih =>
      intro n hm hk; subst hm
      simp only [BoundedFormula.substIdx_all, substConsts]
      exact congrArg BoundedFormula.all (ih (n + 1) rfl (hk.trans (Nat.le_succ n)))
  exact hgen (n + 1) φ n rfl hk

private lemma substConstsTerm_liftAt {L' : Language.{u', v}} {α : Type (max u v)}
    (φL : L →ᴸ L') (fc : α → Option L'.Constants) {k m : ℕ}
    (t : L[[α]].Term (Empty ⊕ Fin k)) :
    substConstsTerm φL fc (t.liftAt 1 m) = (substConstsTerm φL fc t).liftAt 1 (m + 1) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp only [Term.liftAt, Term.relabel, Sum.map_inr, substConstsTerm]
    split_ifs with h1 h2 h3
    · rfl
    · simp at h2; omega
    · simp at h3; omega
    · rfl
  | func f ts ih =>
    rcases f with f | f
    · simp only [Term.liftAt, Term.relabel, substConstsTerm]; congr 1; ext i; exact ih i
    · rename_i ar; cases ar with
      | zero =>
        simp only [Term.liftAt, Term.relabel, substConstsTerm]
        cases fc f with
        | none =>
          simp only [Term.relabel, Sum.map_inr, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]; rfl
        | some b => simp only [Term.relabel]; congr 1; ext i; exact i.elim0
      | succ _ => exact f.elim

private lemma substConsts_liftAt {L' : Language.{u', v}} {α : Type (max u v)}
    (φL : L →ᴸ L') (fc : α → Option L'.Constants) {k : ℕ}
    (φ : L[[α]].BoundedFormula Empty k) (m : ℕ) :
    substConsts φL fc (φ.liftAt 1 m) = (substConsts φL fc φ).liftAt 1 (m + 1) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, substConsts,
      substConstsTerm_liftAt]
  | rel R ts =>
    rcases R with R | R
    · change BoundedFormula.rel (φL.onRelation R) _ = BoundedFormula.rel (φL.onRelation R) _
      congr 1; funext i; exact substConstsTerm_liftAt φL fc (ts i)
    · exact R.elim
  | imp φ₁ φ₂ ih₁ ih₂ => exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all φ ih =>
    have hcast : ∀ {a b : ℕ} (h : a = b) (h' : a ≤ b) (ψ : L[[α]].BoundedFormula Empty a),
        substConsts φL fc (ψ.castLE h') =
          (substConsts φL fc ψ).castLE (Nat.add_le_add_right h' 1) := by
      intro a b h _ _; subst h; simp
    change (substConsts φL fc ((φ.liftAt 1 m).castLE _)).all = _
    rw [hcast (by omega), ih]; rfl

private lemma substConsts_foldr_imp {L' : Language.{u', v}} {α : Type (max u v)}
    (φL : L →ᴸ L') (fc : α → Option L'.Constants) {k : ℕ}
    (l : List (L[[α]].BoundedFormula Empty k)) (ψ : L[[α]].BoundedFormula Empty k) :
    substConsts φL fc (l.foldr BoundedFormula.imp ψ) =
      (l.map (substConsts φL fc)).foldr BoundedFormula.imp (substConsts φL fc ψ) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, List.map_cons, substConsts, ih]

private lemma provable_substConsts {L' : Language.{u', v}} {α : Type (max u v)}
    (φL : L →ᴸ L') (fc : α → Option L'.Constants) {T : L[[α]].Theory} {T' : L'.Theory}
    (hax : ∀ σ ∈ T, Provable T' (substConsts φL fc σ))
    {k : ℕ} {φ : L[[α]].BoundedFormula Empty k} (h : Provable T φ) :
    Provable T' (substConsts φL fc φ) := by
  induction h with
  | ax hmem => exact hax _ hmem
  | propK φ ψ => exact .propK _ _
  | propS φ ψ χ => exact .propS _ _ _
  | propDNE φ => exact .propDNE _
  | allInst φ t =>
    change Provable T' ((substConsts φL fc φ).all ⟹ substConsts φL fc (φ.substIdx le_rfl t))
    rw [substConsts_substIdx]; exact .allInst _ _
  | allDist φ ψ => exact .allDist _ _
  | allVac φ =>
    change Provable T' (substConsts φL fc φ ⟹ (substConsts φL fc (φ.liftAt 1 _)).all)
    rw [substConsts_liftAt]; exact .allVac _
  | allNonempty φ =>
    change Provable T' ((substConsts φL fc (φ.liftAt 1 _)).all ⟹ substConsts φL fc φ)
    rw [substConsts_liftAt]; exact .allNonempty _
  | eqRefl t => exact .eqRefl _
  | eqSymm t₁ t₂ => exact .eqSymm _ _
  | eqTrans t₁ t₂ t₃ => exact .eqTrans _ _ _
  | @funcCong n m f ts₁ ts₂ =>
    rw [substConsts_foldr_imp, List.map_ofFn]
    rcases f with f | f
    · exact .funcCong (φL.onFunction f) (fun i ↦ substConstsTerm φL fc (ts₁ i))
        (fun i ↦ substConstsTerm φL fc (ts₂ i))
    · cases m with
      | zero =>
        simp only [List.ofFn_zero, List.foldr_nil, substConsts, Term.bdEqual, substConstsTerm]
        exact .eqRefl _
      | succ _ => exact f.elim
  | relCong R ts₁ ts₂ =>
    rcases R with R | R
    · rw [substConsts_foldr_imp, List.map_ofFn]
      exact .relCong (φL.onRelation R) (fun i ↦ substConstsTerm φL fc (ts₁ i))
        (fun i ↦ substConstsTerm φL fc (ts₂ i))
    · exact R.elim
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen _ ih => exact .gen ih
  | weaken _ ih => rw [substConsts_liftAt]; exact .weaken ih

/-! #### Occurrence predicate, constant generalization, and constant erasure -/

private def occursConstTerm {α : Type (max u v)} (c : α) {k : ℕ} :
    L[[α]].Term (Empty ⊕ Fin k) → Prop
  | .var _ => False
  | .func (.inl _) ts => ∃ i, occursConstTerm c (ts i)
  | .func (l := 0) (.inr a) _ => a = c
  | .func (l := _ + 1) (.inr e) _ => e.elim

private def occursConst {α : Type (max u v)} (c : α) :
    ∀ {k : ℕ}, L[[α]].BoundedFormula Empty k → Prop
  | _, .falsum => False
  | _, .equal t₁ t₂ => occursConstTerm c t₁ ∨ occursConstTerm c t₂
  | _, .rel _ ts => ∃ i, occursConstTerm c (ts i)
  | _, .imp φ₁ φ₂ => occursConst c φ₁ ∨ occursConst c φ₂
  | _, .all φ => occursConst c φ

private def constTerm {α : Type (max u v)} (c : α) {k : ℕ} :
    L[[α]].Term (Empty ⊕ Fin k) :=
  Term.func (L := L[[α]]) (l := 0) (Sum.inr c) ![]

private def replaceConstFc {α : Type (max u v)} [DecidableEq α] (c : α) (a : α) :
    Option L[[α]].Constants :=
  if a = c then none else some (Sum.inr a)

private lemma replaceConstTerm_of_not_occurs {α : Type (max u v)} [DecidableEq α] {c : α}
    {k : ℕ} {t : L[[α]].Term (Empty ⊕ Fin k)} (hc : ¬ occursConstTerm c t) :
    substConstsTerm (L := L) (L.lhomWithConstants α) (replaceConstFc (L := L) c) t =
      t.liftAt 1 0 := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp [substConstsTerm, Term.liftAt, Term.relabel]
  | func f ts ih =>
    rcases f with f | f
    · change Term.func (L := L[[α]]) (Sum.inl f) _ = Term.func (L := L[[α]]) (Sum.inl f) _
      congr 1; funext i; exact ih i fun h ↦ hc ⟨i, h⟩
    · rename_i ar; cases ar with
      | zero =>
        change α at f
        have hne : f ≠ c := hc
        simp only [Term.liftAt, Term.relabel, substConstsTerm, replaceConstFc, hne, ↓reduceIte]
        congr 1; funext i; exact i.elim0
      | succ _ => exact f.elim

private lemma replaceConst_of_not_occurs {α : Type (max u v)} [DecidableEq α] {c : α}
    {k : ℕ} {φ : L[[α]].BoundedFormula Empty k} (hc : ¬ occursConst c φ) :
    substConsts (L := L) (L.lhomWithConstants α) (replaceConstFc (L := L) c) φ =
      φ.liftAt 1 0 := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [substConsts, BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [replaceConstTerm_of_not_occurs (fun h ↦ hc (.inl h)),
      replaceConstTerm_of_not_occurs (fun h ↦ hc (.inr h))]
  | rel R ts =>
    rcases R with R | R
    · change BoundedFormula.rel (L := L[[α]]) (Sum.inl R) _ =
        BoundedFormula.rel (L := L[[α]]) (Sum.inl R) _
      congr 1; funext i; exact replaceConstTerm_of_not_occurs fun h ↦ hc ⟨i, h⟩
    · exact R.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    exact congrArg₂ BoundedFormula.imp (ih₁ fun h ↦ hc (.inl h)) (ih₂ fun h ↦ hc (.inr h))
  | all φ ih =>
    have hcast : (φ.liftAt 1 0).castLE (by omega) = φ.liftAt 1 0 := BoundedFormula.castLE_rfl _ _
    change (substConsts (L := L) (L.lhomWithConstants α) (replaceConstFc (L := L) c) φ).all =
      ((φ.liftAt 1 0).castLE _).all
    rw [ih hc, hcast]

private lemma replaceConstTerm_substIdx_const {α : Type (max u v)} [DecidableEq α] {c : α}
    {n : ℕ} {t : L[[α]].Term (Empty ⊕ Fin (n + 1))} (hc : ¬ occursConstTerm c t) :
    substConstsTerm (L := L) (L.lhomWithConstants α) (replaceConstFc (L := L) c)
      (t.substIdx (Nat.zero_le n) (constTerm (L := L) c : L[[α]].Term (Empty ⊕ Fin 0))) = t := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp only [Term.substIdx, Term.subst, substIdxVar, Nat.not_lt_zero, ↓reduceDIte]
    split_ifs with heq
    · simp only [constTerm, Term.relabel, substConstsTerm, replaceConstFc, ↓reduceIte]
      congr 2; exact Fin.ext heq.symm
    · simp only [substConstsTerm]; congr 2; apply Fin.ext; dsimp; omega
  | func f ts ih =>
    rcases f with f | f
    · change Term.func (L := L[[α]]) (Sum.inl f) _ = Term.func (L := L[[α]]) (Sum.inl f) _
      congr 1; funext i; exact ih i fun h ↦ hc ⟨i, h⟩
    · rename_i ar; cases ar with
      | zero =>
        change α at f
        have hne : f ≠ c := hc
        simp only [Term.substIdx, Term.subst, substConstsTerm, replaceConstFc, hne, ↓reduceIte]
        congr 1; funext i; exact i.elim0
      | succ _ => exact f.elim

private lemma replaceConst_substIdx_const {α : Type (max u v)} [DecidableEq α] {c : α}
    {n : ℕ} {φ : L[[α]].BoundedFormula Empty (n + 1)} (hc : ¬ occursConst c φ) :
    substConsts (L := L) (L.lhomWithConstants α) (replaceConstFc (L := L) c)
      (φ.substIdx (Nat.zero_le n) (constTerm (L := L) c : L[[α]].Term (Empty ⊕ Fin 0))) = φ := by
  have hgen : ∀ (m : ℕ) (ψ : L[[α]].BoundedFormula Empty m) (n : ℕ) (hm : m = n + 1),
      ¬ occursConst (L := L) c (hm ▸ ψ) →
      substConsts (L := L) (L.lhomWithConstants α) (replaceConstFc (L := L) c)
        (BoundedFormula.substIdx (L := L[[α]]) (Nat.zero_le n) (hm ▸ ψ)
          (constTerm (L := L) c : L[[α]].Term (Empty ⊕ Fin 0))) = hm ▸ ψ := by
    intro m ψ; induction ψ with
    | falsum => intro n hm _; subst hm; simp [substConsts]
    | equal t₁ t₂ =>
      intro n hm hψ; subst hm
      simp only [BoundedFormula.substIdx_equal, substConsts]
      rw [replaceConstTerm_substIdx_const fun e ↦ hψ (.inl e),
        replaceConstTerm_substIdx_const fun e ↦ hψ (.inr e)]
    | rel R ts =>
      intro n hm hψ; subst hm
      rw [BoundedFormula.substIdx_rel]; rcases R with R | R
      · change BoundedFormula.rel (L := L[[α]]) (Sum.inl R) _ =
          BoundedFormula.rel (L := L[[α]]) (Sum.inl R) _
        congr 1; funext i; exact replaceConstTerm_substIdx_const fun e ↦ hψ ⟨i, e⟩
      · exact R.elim
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro n hm hψ; subst hm
      simp only [BoundedFormula.substIdx_imp, substConsts]
      exact congrArg₂ BoundedFormula.imp
        (ih₁ n rfl fun e ↦ hψ (.inl e)) (ih₂ n rfl fun e ↦ hψ (.inr e))
    | all ψ ih =>
      intro n hm hψ; subst hm
      simp only [BoundedFormula.substIdx_all, substConsts]
      exact congrArg BoundedFormula.all (ih (n + 1) rfl hψ)
  exact hgen (n + 1) φ n rfl hc

private lemma not_provable_bot_insert_henkin {α : Type (max u v)} {c : α}
    {T : L[[α]].Theory} (hT : ∀ σ ∈ T, ¬ occursConst c σ)
    {φ : L[[α]].BoundedFormula Empty 1} (hφ : ¬ occursConst c φ)
    (hcons : ¬ Provable T (⊥ : L[[α]].Sentence)) :
    ¬ Provable (insert (φ.substIdxLast (constTerm c) ⟹ φ.all) T) (⊥ : L[[α]].Sentence) := by
  classical
  intro hbot
  have himp : Provable T ((φ.substIdxLast (constTerm c) ⟹ φ.all) ⟹ ⊥) :=
    (provable_imp_iff_provable_insert T _ ⊥).2 hbot
  have hsubst : Provable T (φ.substIdxLast (constTerm c)) :=
    Provable.by_contra <|
      .mp (himp.mono (Set.subset_insert _ _))
        (Provable.imp_trans (.ax (Set.mem_insert _ _)) (Provable.efq φ.all))
  have hnotall : Provable T (φ.all ⟹ ⊥) :=
    (provable_imp_iff_provable_insert T φ.all ⊥).2 <|
      .mp (himp.mono (Set.subset_insert _ _))
        (.mp (.propK φ.all _) (.ax (Set.mem_insert _ _)))
  have hrep : Provable T φ := by
    have hax : ∀ σ ∈ T, Provable T (substConsts (L.lhomWithConstants α) (replaceConstFc c) σ) :=
      fun σ hσ ↦ by rw [replaceConst_of_not_occurs (hT σ hσ)]; exact .weaken (.ax hσ)
    have := provable_substConsts (L.lhomWithConstants α) (replaceConstFc c) hax hsubst
    rwa [BoundedFormula.substIdxLast, replaceConst_substIdx_const hφ] at this
  exact hcons (.mp hnotall (.gen hrep))

private lemma eraseConstsTerm_onTerm {α : Type (max u v)} {k : ℕ}
    (t : L.Term (Empty ⊕ Fin k)) :
    substConstsTerm (LHom.id L) (fun _ : α ↦ (none : Option L.Constants))
      ((L.lhomWithConstants α).onTerm t) = t.liftAt 1 0 := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp [LHom.onTerm, substConstsTerm, Term.liftAt, Term.relabel]
  | func f ts ih =>
    change Term.func f _ = Term.func f _
    congr 1; funext i; exact ih i

private lemma eraseConsts_onBoundedFormula {α : Type (max u v)} {k : ℕ}
    (φ : L.BoundedFormula Empty k) :
    substConsts (LHom.id L) (fun _ : α ↦ (none : Option L.Constants))
      ((L.lhomWithConstants α).onBoundedFormula φ) = φ.liftAt 1 0 := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change BoundedFormula.equal _ _ = BoundedFormula.equal _ _
    rw [eraseConstsTerm_onTerm, eraseConstsTerm_onTerm]
  | rel R ts =>
    change BoundedFormula.rel R _ = BoundedFormula.rel R _
    congr 1; funext i; exact eraseConstsTerm_onTerm (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ => exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all φ ih =>
    have hcast : (φ.liftAt 1 0).castLE (by omega) = φ.liftAt 1 0 := BoundedFormula.castLE_rfl _ _
    change (substConsts (LHom.id L) (fun _ : α ↦ none) _).all = ((φ.liftAt 1 0).castLE _).all
    rw [ih, hcast]

private lemma not_provable_bot_onTheory_withConstants {α : Type (max u v)} {T : L.Theory}
    (hcons : ¬ Provable T (⊥ : L.Sentence)) :
    ¬ Provable ((L.lhomWithConstants α).onTheory T) (⊥ : L[[α]].Sentence) := by
  intro hbot
  have hax : ∀ σ ∈ (L.lhomWithConstants α).onTheory T,
      Provable T (substConsts (LHom.id L) (fun _ : α ↦ (none : Option L.Constants)) σ) := by
    rintro _ ⟨τ, hτ, rfl⟩
    change Provable T (substConsts (LHom.id L) (fun _ : α ↦ none)
      ((L.lhomWithConstants α).onBoundedFormula τ))
    rw [eraseConsts_onBoundedFormula]; exact .weaken (.ax hτ)
  have h1 : Provable T (⊥ : L.BoundedFormula Empty 1) :=
    provable_substConsts (LHom.id L) (fun _ : α ↦ none) hax hbot
  exact hcons (.mp (.allNonempty (⊥ : L.Sentence)) (.gen h1))

/-! #### Tower of Henkin witness constants -/

private def HenkinConst (L : Language.{u, v}) : ℕ → Type (max u v)
  | 0 => PEmpty
  | k + 1 => HenkinConst L k ⊕ (L[[HenkinConst L k]]).BoundedFormula Empty 1

private def henkinEmb : ∀ {k m : ℕ}, k ≤ m → HenkinConst L k → HenkinConst L m
  | _, 0, h, x => (Nat.le_zero.1 h ▸ x)
  | k, m + 1, h, x =>
    if hkm : k ≤ m then (Sum.inl (henkinEmb hkm x) : HenkinConst L (m + 1))
    else (show k = m + 1 by omega) ▸ x

private def henkinStage (L : Language.{u, v}) : Type (max u v) :=
  Σ k : ℕ, (L[[HenkinConst L k]]).BoundedFormula Empty 1

private def toHenkinStage : ∀ {k : ℕ}, HenkinConst L k → henkinStage L
  | 0, x => PEmpty.elim x
  | _ + 1, Sum.inl x => toHenkinStage x
  | k + 1, Sum.inr φ => ⟨k, φ⟩

private lemma toHenkinStage_stage_lt : ∀ {k : ℕ} (x : HenkinConst L k),
    (toHenkinStage x).1 < k
  | 0, x => PEmpty.elim x
  | _ + 1, Sum.inl x => Nat.lt_succ_of_lt (toHenkinStage_stage_lt x)
  | _ + 1, Sum.inr _ => Nat.lt_succ_self _

private lemma toHenkinStage_henkinEmb {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (x : HenkinConst L k₁) :
    toHenkinStage (henkinEmb h x) = toHenkinStage x := by
  induction k₂ with
  | zero => cases Nat.le_zero.1 h; rfl
  | succ k₂ ih =>
    by_cases hk : k₁ ≤ k₂
    · simp only [henkinEmb, hk, ↓reduceDIte, toHenkinStage]; exact ih hk
    · obtain rfl : k₁ = k₂ + 1 := by omega
      simp only [henkinEmb, hk, ↓reduceDIte]

private def henkinLHom (k : ℕ) : L[[HenkinConst L k]] →ᴸ L[[henkinStage L]] :=
  LHom.sumMap (LHom.id L) (LHom.constantsOnMap toHenkinStage)

private lemma not_occursConstTerm_henkinLHom {k : ℕ} {c : henkinStage L} (hc : k ≤ c.1)
    {n : ℕ} (t : L[[HenkinConst L k]].Term (Empty ⊕ Fin n)) :
    ¬ occursConstTerm (L := L) c ((henkinLHom k).onTerm t) := by
  induction t with
  | var _ => exact id
  | func f ts ih =>
    rcases f with f | f
    · rintro ⟨i, hi⟩; exact ih i hi
    · rename_i ar; cases ar with
      | zero =>
        intro heq; have hlt := toHenkinStage_stage_lt f
        change toHenkinStage f = c at heq; rw [heq] at hlt; omega
      | succ _ => exact f.elim

private lemma not_occursConst_henkinLHom {k : ℕ} {c : henkinStage L} (hc : k ≤ c.1)
    {n : ℕ} (φ : L[[HenkinConst L k]].BoundedFormula Empty n) :
    ¬ occursConst (L := L) c ((henkinLHom k).onBoundedFormula φ) := by
  induction φ with
  | falsum => exact id
  | equal t₁ t₂ => rintro (h | h) <;> exact not_occursConstTerm_henkinLHom hc _ h
  | rel _ ts => rintro ⟨i, hi⟩; exact not_occursConstTerm_henkinLHom hc _ hi
  | imp _ _ ih₁ ih₂ => rintro (h | h); · exact ih₁ h
                       exact ih₂ h
  | all _ ih => exact ih

private lemma not_occursConst_lhomWithConstants {α : Type (max u v)} (c : α)
    {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ¬ occursConst c ((L.lhomWithConstants α).onBoundedFormula φ) := by
  have hterm : ∀ {m : ℕ} (t : L.Term (Empty ⊕ Fin m)),
      ¬ occursConstTerm c ((L.lhomWithConstants α).onTerm t) := by
    intro m t; induction t with
    | var _ => exact id
    | func _ _ ih => rintro ⟨i, hi⟩; exact ih i hi
  induction φ with
  | falsum => exact id
  | equal t₁ t₂ => rintro (h | h) <;> exact hterm _ h
  | rel _ ts => rintro ⟨i, hi⟩; exact hterm _ hi
  | imp _ _ ih₁ ih₂ => rintro (h | h); · exact ih₁ h
                       exact ih₂ h
  | all _ ih => exact ih

private def henkinAxiom (s : henkinStage L) : L[[henkinStage L]].Sentence :=
  let φ := (henkinLHom s.1).onBoundedFormula s.2
  φ.substIdxLast (constTerm s) ⟹ φ.all

private lemma not_occursConstTerm_substIdx_of {α : Type (max u v)} {c : α} {k n : ℕ} (hk : k ≤ n)
    {u : L[[α]].Term (Empty ⊕ Fin k)} {t : L[[α]].Term (Empty ⊕ Fin (n + 1))}
    (hu : ¬ occursConstTerm c u) (ht : ¬ occursConstTerm c t) :
    ¬ occursConstTerm c (t.substIdx hk u) := by
  have hrel : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (w : L[[α]].Term (Empty ⊕ Fin m₁)),
      ¬ occursConstTerm c w → ¬ occursConstTerm c (w.relabel (Sum.map id (Fin.castLE h))) := by
    intro m₁ m₂ h w hw; induction w with
    | var _ => exact id
    | func f ts ih =>
      rcases f with f | f
      · rintro ⟨i, hi⟩; exact ih i (fun hi' ↦ hw ⟨i, hi'⟩) hi
      · rename_i ar; cases ar with | zero => exact hw | succ _ => exact f.elim
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp only [Term.substIdx, Term.subst, substIdxVar]
    split_ifs; · exact id
    · exact hrel hk u hu
    · exact id
  | func f ts ih =>
    rcases f with f | f
    · rintro ⟨i, hi⟩; exact ih i (fun hi' ↦ ht ⟨i, hi'⟩) hi
    · rename_i ar; cases ar with | zero => exact ht | succ _ => exact f.elim

private lemma not_occursConst_substIdx_of {α : Type (max u v)} {c : α} {k : ℕ}
    {u : L[[α]].Term (Empty ⊕ Fin k)} (hu : ¬ occursConstTerm c u) :
    ∀ {n : ℕ} (hk : k ≤ n) {φ : L[[α]].BoundedFormula Empty (n + 1)},
      ¬ occursConst c φ → ¬ occursConst c (φ.substIdx hk u) := by
  intro n hk φ
  have hgen : ∀ (m : ℕ) (ψ : L[[α]].BoundedFormula Empty m) (n : ℕ) (hm : m = n + 1) (hk : k ≤ n),
      ¬ occursConst (L := L) c (hm ▸ ψ) →
      ¬ occursConst (L := L) c (BoundedFormula.substIdx (L := L[[α]]) hk (hm ▸ ψ) u) := by
    intro m ψ; induction ψ with
    | falsum => intro n hm hk _ hc; subst hm; rw [BoundedFormula.substIdx_falsum] at hc; exact hc
    | equal t₁ t₂ =>
      intro n hm hk hψ hc; subst hm; rw [BoundedFormula.substIdx_equal] at hc
      rcases hc with hc | hc
      · exact not_occursConstTerm_substIdx_of hk hu (fun e ↦ hψ (.inl e)) hc
      · exact not_occursConstTerm_substIdx_of hk hu (fun e ↦ hψ (.inr e)) hc
    | rel R ts =>
      intro n hm hk hψ hc; subst hm; rw [BoundedFormula.substIdx_rel] at hc
      obtain ⟨i, hi⟩ := hc; exact not_occursConstTerm_substIdx_of hk hu (fun e ↦ hψ ⟨i, e⟩) hi
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro n hm hk hψ hc; subst hm; rw [BoundedFormula.substIdx_imp] at hc
      rcases hc with hc | hc
      · exact ih₁ n rfl hk (fun e ↦ hψ (.inl e)) hc
      · exact ih₂ n rfl hk (fun e ↦ hψ (.inr e)) hc
    | all ψ ih =>
      intro n hm hk hψ hc; subst hm; rw [BoundedFormula.substIdx_all] at hc
      exact ih (n + 1) rfl (hk.trans (Nat.le_succ n)) hψ hc
  exact hgen (n + 1) φ n rfl hk

private lemma not_provable_bot_union_henkin_finset {T : L.Theory}
    (hcons : ¬ Provable T (⊥ : L.Sentence)) (F : Finset (henkinStage L)) :
    ¬ Provable ((L.lhomWithConstants (henkinStage L)).onTheory T ∪
      (henkinAxiom '' (F : Set (henkinStage L)))) (⊥ : L[[henkinStage L]].Sentence) := by
  classical
  induction hcard : F.card generalizing F with
  | zero =>
    obtain rfl : F = ∅ := Finset.card_eq_zero.1 hcard
    simpa using not_provable_bot_onTheory_withConstants (α := henkinStage L) hcons
  | succ n ih =>
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨s, hsF, hs⟩ := Finset.exists_mem_eq_sup F hne (fun x ↦ x.1)
    have hmax : ∀ s' ∈ F, s'.1 ≤ s.1 := fun s' hs' ↦ hs ▸ Finset.le_sup hs'
    have hcard' : (F.erase s).card = n := by have := Finset.card_erase_of_mem hsF; omega
    have hno : ∀ σ ∈ (L.lhomWithConstants (henkinStage L)).onTheory T ∪
        (henkinAxiom '' ((F.erase s : Finset (henkinStage L)) : Set (henkinStage L))),
        ¬ occursConst s σ := by
      rintro σ (⟨τ, _, rfl⟩ | ⟨s', hs'F', rfl⟩)
      · exact not_occursConst_lhomWithConstants s τ
      · rw [Finset.mem_coe, Finset.mem_erase] at hs'F'
        have hφ := not_occursConst_henkinLHom (hmax s' hs'F'.2) s'.2
        have hu : ¬ occursConstTerm (L := L) s
            (constTerm s' : L[[henkinStage L]].Term (Empty ⊕ Fin 0)) := hs'F'.1
        rintro (h | h)
        · exact not_occursConst_substIdx_of hu le_rfl hφ h
        · exact hφ h
    have hsub : (L.lhomWithConstants (henkinStage L)).onTheory T ∪
        (henkinAxiom '' (F : Set (henkinStage L))) ⊆
        insert (henkinAxiom s) ((L.lhomWithConstants (henkinStage L)).onTheory T ∪
          (henkinAxiom '' ((F.erase s : Finset (henkinStage L)) : Set (henkinStage L)))) := by
      rintro σ (hT | ⟨s', hs'F, rfl⟩)
      · exact Set.mem_insert_of_mem _ (.inl hT)
      · by_cases heq : s' = s
        · subst heq; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (.inr ⟨s', Finset.mem_erase.2 ⟨heq, hs'F⟩, rfl⟩)
    intro hbot
    exact not_provable_bot_insert_henkin hno
      (not_occursConst_henkinLHom le_rfl s.2) (ih (F.erase s) hcard') (hbot.mono hsub)

private lemma not_provable_bot_henkinTheory {T : L.Theory}
    (hcons : ¬ Provable T (⊥ : L.Sentence)) :
    ¬ Provable ((L.lhomWithConstants (henkinStage L)).onTheory T ∪
      Set.range (henkinAxiom (L := L))) (⊥ : L[[henkinStage L]].Sentence) := by
  classical
  intro hbot
  obtain ⟨G, hGsub, hGbot⟩ := exists_finset_provable hbot
  have hexF : ∀ H : Finset L[[henkinStage L]].Sentence,
      (H : Set L[[henkinStage L]].Sentence) ⊆
        (L.lhomWithConstants (henkinStage L)).onTheory T ∪ Set.range (henkinAxiom (L := L)) →
      ∃ F : Finset (henkinStage L), (H : Set L[[henkinStage L]].Sentence) ⊆
        (L.lhomWithConstants (henkinStage L)).onTheory T ∪
          (henkinAxiom '' (F : Set (henkinStage L))) := by
    intro H
    induction H using Finset.induction_on with
    | empty => intro _; exact ⟨∅, by simp⟩
    | @insert a H _ ih =>
      intro hH
      obtain ⟨F, hF⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert a H)).trans hH)
      rcases hH (Finset.mem_coe.2 (Finset.mem_insert_self a H)) with haT | ⟨s, hs⟩
      · exact ⟨F, by simp [Set.insert_subset_iff, haT, hF]⟩
      · refine ⟨insert s F, ?_⟩
        simp only [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨.inr ⟨s, Set.mem_insert s _, hs⟩,
          hF.trans (Set.union_subset_union_right _ (Set.image_mono (Set.subset_insert s _)))⟩
  obtain ⟨F, hF⟩ := hexF G hGsub
  exact not_provable_bot_union_henkin_finset hcons F (hGbot.mono hF)

/-! #### Pulling a bounded formula in `L[[henkinStage L]]` back to some finite stage `k` -/

private lemma henkinLHom_emb_onTerm {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {m : ℕ}
    (u : L[[HenkinConst L k₁]].Term (Empty ⊕ Fin m)) :
    (henkinLHom k₂).onTerm
      ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap (henkinEmb h))).onTerm u) =
      (henkinLHom k₁).onTerm u := by
  induction u with
  | var _ => rfl
  | func g us ih =>
    rcases g with g | g
    · change Term.func (L := L[[henkinStage L]]) (Sum.inl g) _ =
        Term.func (L := L[[henkinStage L]]) (Sum.inl g) _
      congr 1; funext i; exact ih i
    · rename_i ar; cases ar with
      | zero =>
        change HenkinConst L k₁ at g
        change Term.func (L := L[[henkinStage L]]) (l := 0)
            (Sum.inr (toHenkinStage (henkinEmb h g))) _ =
          Term.func (L := L[[henkinStage L]]) (l := 0) (Sum.inr (toHenkinStage g)) _
        rw [toHenkinStage_henkinEmb]; congr 1; funext j; exact j.elim0
      | succ _ => exact g.elim

private lemma henkinLHom_emb_onBoundedFormula {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {m : ℕ}
    (ψ : L[[HenkinConst L k₁]].BoundedFormula Empty m) :
    (henkinLHom k₂).onBoundedFormula
      ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap (henkinEmb h))).onBoundedFormula ψ) =
      (henkinLHom k₁).onBoundedFormula ψ := by
  induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change BoundedFormula.equal _ _ = BoundedFormula.equal _ _
    rw [henkinLHom_emb_onTerm, henkinLHom_emb_onTerm]
  | rel R ts =>
    rcases R with R | R
    · change BoundedFormula.rel (L := L[[henkinStage L]]) (Sum.inl R) _ =
        BoundedFormula.rel (L := L[[henkinStage L]]) (Sum.inl R) _
      congr 1; funext i; exact henkinLHom_emb_onTerm h (ts i)
    · exact R.elim
  | imp ψ₁ ψ₂ ih₁ ih₂ => exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all ψ ih => exact congrArg BoundedFormula.all ih

private lemma exists_stage_term {n : ℕ} (t : L[[henkinStage L]].Term (Empty ⊕ Fin n)) :
    ∃ (k : ℕ) (t₀ : L[[HenkinConst L k]].Term (Empty ⊕ Fin n)),
      (henkinLHom k).onTerm t₀ = t := by
  induction t with
  | var x => exact ⟨0, Term.var x, rfl⟩
  | func f ts ih =>
    rcases f with f | f
    · choose ks ts₀ hts₀ using ih
      let K := Finset.univ.sup ks
      have hle : ∀ i, ks i ≤ K := fun i ↦ Finset.le_sup (Finset.mem_univ i)
      refine ⟨K, Term.func (Sum.inl f) fun i ↦
        (LHom.sumMap (LHom.id L) (LHom.constantsOnMap (henkinEmb (hle i)))).onTerm (ts₀ i), ?_⟩
      change Term.func (L := L[[henkinStage L]]) (Sum.inl f) _ =
        Term.func (L := L[[henkinStage L]]) (Sum.inl f) _
      congr 1; funext i; exact (henkinLHom_emb_onTerm (hle i) (ts₀ i)).trans (hts₀ i)
    · rename_i ar; cases ar with
      | zero =>
        let c₀ : (Language.constantsOn (HenkinConst L (f.1 + 1))).Functions 0 :=
          (Sum.inr f.2 : HenkinConst L (f.1 + 1))
        refine ⟨f.1 + 1,
          Term.func (L := L[[HenkinConst L (f.1 + 1)]]) (l := 0) (Sum.inr c₀) ![], ?_⟩
        change Term.func (L := L[[henkinStage L]]) (l := 0)
          (Sum.inr (toHenkinStage (k := f.1 + 1) (Sum.inr f.2))) _ = _
        congr 1; funext i; exact i.elim0
      | succ _ => exact f.elim

private lemma exists_stage_formula : ∀ {n : ℕ} (φ : L[[henkinStage L]].BoundedFormula Empty n),
    ∃ (k : ℕ) (φ₀ : L[[HenkinConst L k]].BoundedFormula Empty n),
      (henkinLHom k).onBoundedFormula φ₀ = φ := by
  intro n φ; induction φ with
  | falsum => exact ⟨0, .falsum, rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨k₁, u₁, hu₁⟩ := exists_stage_term t₁; obtain ⟨k₂, u₂, hu₂⟩ := exists_stage_term t₂
    refine ⟨max k₁ k₂, BoundedFormula.equal
      ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap
        (henkinEmb (L := L) (le_max_left k₁ k₂)))).onTerm u₁)
      ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap
        (henkinEmb (L := L) (le_max_right k₁ k₂)))).onTerm u₂), ?_⟩
    change BoundedFormula.equal _ _ = BoundedFormula.equal _ _
    rw [henkinLHom_emb_onTerm, henkinLHom_emb_onTerm, hu₁, hu₂]
  | rel R ts =>
    rcases R with R | R
    · choose ks ts₀ hts₀ using fun i ↦ exists_stage_term (ts i)
      let K := Finset.univ.sup ks
      have hle : ∀ i, ks i ≤ K := fun i ↦ Finset.le_sup (Finset.mem_univ i)
      refine ⟨K, BoundedFormula.rel (Sum.inl R) fun i ↦
        (LHom.sumMap (LHom.id L) (LHom.constantsOnMap (henkinEmb (hle i)))).onTerm (ts₀ i), ?_⟩
      change BoundedFormula.rel (L := L[[henkinStage L]]) (Sum.inl R) _ =
        BoundedFormula.rel (L := L[[henkinStage L]]) (Sum.inl R) _
      congr 1; funext i; exact (henkinLHom_emb_onTerm (hle i) (ts₀ i)).trans (hts₀ i)
    · exact R.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨k₁, ψ₁, hψ₁⟩ := ih₁; obtain ⟨k₂, ψ₂, hψ₂⟩ := ih₂
    refine ⟨max k₁ k₂, BoundedFormula.imp
      ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap
        (henkinEmb (L := L) (le_max_left k₁ k₂)))).onBoundedFormula ψ₁)
      ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap
        (henkinEmb (L := L) (le_max_right k₁ k₂)))).onBoundedFormula ψ₂), ?_⟩
    change BoundedFormula.imp _ _ = BoundedFormula.imp _ _
    rw [henkinLHom_emb_onBoundedFormula, henkinLHom_emb_onBoundedFormula, hψ₁, hψ₂]
  | all φ ih => obtain ⟨k, ψ, hψ⟩ := ih; exact ⟨k, ψ.all, congrArg BoundedFormula.all hψ⟩

/-! #### Lindenbaum's Maximal Consistent Extension -/

private lemma exists_complete_consistent {L' : Language.{u', v}} {T : L'.Theory}
    (hcons : ¬ Provable T (⊥ : L'.Sentence)) :
    ∃ M : L'.Theory, T ⊆ M ∧ ¬ Provable M (⊥ : L'.Sentence) ∧
      (∀ σ : L'.Sentence, Provable M σ ∨ Provable M σ.not) := by
  let S : Set L'.Theory := { U : L'.Theory | T ⊆ U ∧ ¬ Provable U (⊥ : L'.Sentence) }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ U ∈ c, U ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun U hU ↦ Set.subset_sUnion_of_mem hU⟩
    · obtain ⟨U₀, hU₀⟩ := hne; exact (hcS hU₀).1.trans (Set.subset_sUnion_of_mem hU₀)
    · intro hbot
      obtain ⟨F, hFsub, hFbot⟩ := exists_finset_provable hbot
      have hFmem : ∀ H : Finset L'.Sentence, (H : L'.Theory) ⊆ ⋃₀ c →
          ∃ U ∈ c, (H : L'.Theory) ⊆ U := by
        classical
        intro H; induction H using Finset.induction_on with
        | empty => intro _; obtain ⟨U₀, hU₀⟩ := hne; exact ⟨U₀, hU₀, by simp⟩
        | @insert a H _ ih =>
          intro hH
          obtain ⟨U₁, hU₁, hHU₁⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert a H)).trans hH)
          obtain ⟨U₂, hU₂, haU₂⟩ :=
            Set.mem_sUnion.1 (hH (Finset.mem_coe.2 (Finset.mem_insert_self a H)))
          rcases hc.total hU₁ hU₂ with h12 | h21
          · exact ⟨U₂, hU₂, by simp [Set.insert_subset_iff, haU₂, hHU₁.trans h12]⟩
          · exact ⟨U₁, hU₁, by simp [Set.insert_subset_iff, h21 haU₂, hHU₁]⟩
      obtain ⟨U, hUc, hFU⟩ := hFmem F hFsub
      exact (hcS hUc).2 (hFbot.mono hFU)
  obtain ⟨M, hTM, hMmax⟩ := zorn_subset_nonempty S hchain T ⟨Set.Subset.rfl, hcons⟩
  refine ⟨M, hTM, hMmax.prop.2, fun σ ↦ ?_⟩
  by_cases hbot : Provable (insert σ M) (⊥ : L'.Sentence)
  · exact .inr ((provable_imp_iff_provable_insert M σ ⊥).2 hbot)
  · have heq := hMmax.eq_of_subset ⟨hTM.trans (Set.subset_insert σ M), hbot⟩ (Set.subset_insert σ M)
    exact .inl (.ax (heq ▸ Set.mem_insert σ M))

/-! #### Term Model Construction and Truth Lemma -/

private def closedTermLift {L' : Language.{u', v}} (t : L'.Term Empty) :
    L'.Term (Empty ⊕ Fin 0) :=
  t.relabel (Sum.map id Fin.elim0 ∘ Sum.inl)

private def substEnvVar {L' : Language.{u', v}} {n d : ℕ} (ts : Fin n → L'.Term Empty) :
    Empty ⊕ Fin (n + d) → L'.Term (Empty ⊕ Fin d)
  | .inl e => e.elim
  | .inr i =>
    if h : i.val < n then (ts ⟨i.val, h⟩).relabel (Sum.map id Fin.elim0 ∘ Sum.inl)
    else Term.var (.inr ⟨i.val - n, by omega⟩)

private def substEnvTerm {L' : Language.{u', v}} {n d : ℕ} (ts : Fin n → L'.Term Empty)
    (t : L'.Term (Empty ⊕ Fin (n + d))) : L'.Term (Empty ⊕ Fin d) :=
  t.subst (substEnvVar ts)

private def substEnv {L' : Language.{u', v}} {n : ℕ} (ts : Fin n → L'.Term Empty) :
    ∀ {d : ℕ}, L'.BoundedFormula Empty (n + d) → L'.BoundedFormula Empty d
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (substEnvTerm ts t₁) (substEnvTerm ts t₂)
  | _, .rel R us => .rel R fun i ↦ substEnvTerm ts (us i)
  | _, .imp φ₁ φ₂ => (substEnv ts φ₁).imp (substEnv ts φ₂)
  | _, .all φ => (substEnv ts φ).all

private lemma substIdxTerm_relabel_empty {L' : Language.{u', v}} {k n : ℕ} (hk : k ≤ n)
    (u : L'.Term (Empty ⊕ Fin k)) (w : L'.Term Empty) :
    (w.relabel (Sum.map id Fin.elim0 ∘ Sum.inl : Empty → Empty ⊕ Fin (n + 1))).substIdx hk u =
      w.relabel (Sum.map id Fin.elim0 ∘ Sum.inl : Empty → Empty ⊕ Fin n) := by
  induction w with
  | var e => exact e.elim
  | func f ws ih => simp only [Term.relabel, Term.substIdx_func, ih]

private lemma substEnvTerm_snoc {L' : Language.{u', v}} {n d : ℕ}
    (ts : Fin n → L'.Term Empty) (u : L'.Term Empty)
    (t : L'.Term (Empty ⊕ Fin (n + 1 + d))) :
    (substEnvTerm (n := n) (d := d + 1) ts
      (t.relabel (Sum.map id (Fin.castLE (by omega))))).substIdx (Nat.zero_le d)
        (closedTermLift u) =
      substEnvTerm (n := n + 1) (d := d) (Fin.snoc ts u) t := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp only [Term.relabel, Sum.map_inr, substEnvTerm, Term.subst, substEnvVar, Fin.val_castLE]
    by_cases hlt : i.val < n
    · have hlt' : i.val < n + 1 := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      rw [substIdxTerm_relabel_empty]
      have hi : (⟨i.val, hlt'⟩ : Fin (n + 1)) = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
      rw [hi, Fin.snoc_castSucc]
    · by_cases hlt' : i.val < n + 1
      · simp only [hlt, hlt', ↓reduceDIte]
        have hi : (⟨i.val, hlt'⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
        rw [hi, Fin.snoc_last]
        simp only [Term.substIdx, Term.subst, substIdxVar, Nat.not_lt_zero, ↓reduceDIte]
        have h0 : i.val - n = 0 := by omega
        simp only [h0, ↓reduceDIte, closedTermLift, Term.relabel_relabel]
        rfl
      · simp only [hlt, hlt', ↓reduceDIte, Term.substIdx, Term.subst, substIdxVar,
          Nat.not_lt_zero, ↓reduceDIte]
        have hne : i.val - n ≠ 0 := by omega
        simp only [hne, ↓reduceDIte]
        congr 2
  | func f us ih =>
    simp only [Term.relabel, substEnvTerm, Term.subst, Term.substIdx_func]
    congr 1; ext i; exact ih i

private lemma substEnv_snoc_zero {L' : Language.{u', v}} {n : ℕ}
    (ts : Fin n → L'.Term Empty) (u : L'.Term Empty)
    (φ : L'.BoundedFormula Empty (n + 1)) :
    (substEnv (d := 1) ts φ).substIdxLast (closedTermLift u) =
      substEnv (d := 0) (Fin.snoc ts u) φ := by
  have hgen : ∀ (m : ℕ) (ψ : L'.BoundedFormula Empty m) (d : ℕ) (hm : m = n + 1 + d),
      (substEnv (n := n) (d := d + 1) ts ((hm ▸ ψ).castLE (by omega))).substIdx (Nat.zero_le d)
        (closedTermLift u) =
        substEnv (n := n + 1) (d := d) (Fin.snoc ts u) (hm ▸ ψ) := by
    intro m ψ; induction ψ with
    | falsum => intro d hm; subst hm; simp [substEnv]
    | equal t₁ t₂ =>
      intro d hm; subst hm
      simp only [BoundedFormula.castLE, substEnv, BoundedFormula.substIdx_equal, substEnvTerm_snoc]
    | rel R us =>
      intro d hm; subst hm
      simp only [BoundedFormula.castLE, substEnv, BoundedFormula.substIdx_rel, Function.comp_apply,
        substEnvTerm_snoc]
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro d hm; subst hm
      simp only [BoundedFormula.castLE, substEnv, BoundedFormula.substIdx_imp]
      exact congrArg₂ BoundedFormula.imp (ih₁ d rfl) (ih₂ d rfl)
    | all ψ ih =>
      intro d hm; subst hm
      simp only [BoundedFormula.castLE, substEnv, BoundedFormula.substIdx_all]
      exact congrArg BoundedFormula.all (ih (d + 1) rfl)
  simpa [BoundedFormula.substIdxLast] using hgen (n + 1) φ 0 rfl

private lemma substEnv_zero {L' : Language.{u', v}} (σ : L'.Sentence) :
    substEnv (n := 0) (d := 0) (default : Fin 0 → L'.Term Empty) σ = σ := by
  have hterm : ∀ (d : ℕ) (t : L'.Term (Empty ⊕ Fin (0 + d))),
      substEnvTerm (n := 0) (d := d) (default : Fin 0 → L'.Term Empty) t =
        t.relabel (Sum.map id (Fin.castLE (Nat.zero_add d).le)) := by
    intro d t; induction t with
    | var x =>
      rcases x with e | i; · exact e.elim
      simp only [substEnvTerm, Term.subst, substEnvVar, Nat.not_lt_zero, ↓reduceDIte,
        Nat.sub_zero, Term.relabel, Sum.map_inr]
      rfl
    | func f us ih =>
      simp only [substEnvTerm, Term.subst, Term.relabel]; congr 1; ext i; exact ih i
  have hgen : ∀ (m : ℕ) (ψ : L'.BoundedFormula Empty m) (d : ℕ) (hm : m = 0 + d),
      substEnv (n := 0) (d := d) (default : Fin 0 → L'.Term Empty) (hm ▸ ψ) =
        (hm ▸ ψ).castLE (Nat.zero_add d).le := by
    intro m ψ; induction ψ with
    | falsum => intro d hm; subst hm; simp [substEnv]
    | equal t₁ t₂ => intro d hm; subst hm; simp only [substEnv, BoundedFormula.castLE, hterm]
    | rel R us =>
      intro d hm; subst hm
      simp only [substEnv, BoundedFormula.castLE]
      congr 1; funext i; exact hterm d (us i)
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro d hm; subst hm
      simp only [substEnv, BoundedFormula.castLE, ih₁ d rfl, ih₂ d rfl]
    | all ψ ih =>
      intro d hm; subst hm
      simp only [substEnv, BoundedFormula.castLE, ih (d + 1) rfl]
  simpa using hgen 0 σ 0 rfl

private lemma provable_foldr_imp_mp {L' : Language.{u', v}} {M : L'.Theory}
    {l : List L'.Sentence} {ψ : L'.Sentence}
    (h : Provable M (l.foldr BoundedFormula.imp ψ))
    (hl : ∀ φ ∈ l, Provable M φ) : Provable M ψ := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    exact ih (.mp h (hl a (List.mem_cons_self ..))) fun φ hφ ↦ hl φ (List.mem_cons_of_mem a hφ)

private def termSetoid {L' : Language.{u', v}} (M : L'.Theory) : Setoid (L'.Term Empty) where
  r t₁ t₂ := Provable M ((closedTermLift t₁).bdEqual (closedTermLift t₂))
  iseqv :=
    { refl := fun _ ↦ .eqRefl _
      symm := fun h ↦ .mp (.eqSymm _ _) h
      trans := fun h₁ h₂ ↦ .mp (.mp (.eqTrans _ _ _) h₁) h₂ }

@[instance_reducible]
private noncomputable def termModelStructure {L' : Language.{u', v}} (M : L'.Theory) :
    L'.Structure (Quotient (termSetoid M)) where
  funMap f xs := Quotient.mk (termSetoid M) (Term.func f fun i ↦ Quotient.out (xs i))
  RelMap R xs := Provable M (BoundedFormula.rel R fun i ↦ closedTermLift (Quotient.out (xs i)))

private lemma termModel_funMap_mk {L' : Language.{u', v}} (M : L'.Theory) {m : ℕ}
    (f : L'.Functions m) (ts : Fin m → L'.Term Empty) :
    @Structure.funMap L' (Quotient (termSetoid M)) (termModelStructure M) m f
      (fun i ↦ Quotient.mk (termSetoid M) (ts i)) =
      Quotient.mk (termSetoid M) (Term.func f ts) := by
  apply Quotient.sound
  let us : Fin m → L'.Term (Empty ⊕ Fin 0) :=
    fun i ↦ closedTermLift (Quotient.out (Quotient.mk (termSetoid M) (ts i)))
  let vs : Fin m → L'.Term (Empty ⊕ Fin 0) := fun i ↦ closedTermLift (ts i)
  change Provable M ((Term.func f us).bdEqual (Term.func f vs))
  refine provable_foldr_imp_mp (.funcCong f us vs) fun φ hφ ↦ ?_
  rw [List.mem_ofFn] at hφ; obtain ⟨i, rfl⟩ := hφ
  exact Quotient.exact (Quotient.out_eq (Quotient.mk (termSetoid M) (ts i)))

private lemma termModel_relMap_mk {L' : Language.{u', v}} (M : L'.Theory) {m : ℕ}
    (R : L'.Relations m) (ts : Fin m → L'.Term Empty) :
    @Structure.RelMap L' (Quotient (termSetoid M)) (termModelStructure M) m R
      (fun i ↦ Quotient.mk (termSetoid M) (ts i)) ↔
      Provable M (BoundedFormula.rel R fun i ↦ closedTermLift (ts i)) := by
  change Provable M (BoundedFormula.rel R fun i ↦
      closedTermLift (Quotient.out (Quotient.mk (termSetoid M) (ts i)))) ↔ _
  constructor
  · intro h; refine .mp (provable_foldr_imp_mp (.relCong R _ _) fun φ hφ ↦ ?_) h
    rw [List.mem_ofFn] at hφ; obtain ⟨i, rfl⟩ := hφ
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (termSetoid M) (ts i)))
  · intro h; refine .mp (provable_foldr_imp_mp (.relCong R _ _) fun φ hφ ↦ ?_) h
    rw [List.mem_ofFn] at hφ; obtain ⟨i, rfl⟩ := hφ
    exact .mp (.eqSymm _ _) (Quotient.exact (Quotient.out_eq (Quotient.mk (termSetoid M) (ts i))))

private lemma termModel_realize_term {L' : Language.{u', v}} (M : L'.Theory) {n : ℕ}
    (ts : Fin n → L'.Term Empty) (t : L'.Term (Empty ⊕ Fin n)) :
    @Term.realize L' (Quotient (termSetoid M)) (termModelStructure M) _
      (Sum.elim Empty.elim fun i ↦ Quotient.mk (termSetoid M) (ts i)) t =
      Quotient.mk (termSetoid M) (t.subst (Sum.elim Empty.elim ts)) := by
  induction t with
  | var x => rcases x with e | i; · exact e.elim
             rfl
  | func f us ih =>
    simp only [Term.realize_func, Term.subst, ih]
    exact termModel_funMap_mk M f fun i ↦ (us i).subst (Sum.elim Empty.elim ts)

private lemma closedTermLift_subst_eq_substEnvTerm {L' : Language.{u', v}} {n : ℕ}
    (ts : Fin n → L'.Term Empty) (t : L'.Term (Empty ⊕ Fin n)) :
    closedTermLift (t.subst (Sum.elim Empty.elim ts)) = substEnvTerm (d := 0) ts t := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp [closedTermLift, substEnvTerm, substEnvVar, i.isLt]
  | func f us ih =>
    simp only [closedTermLift, Term.subst, Term.relabel, substEnvTerm]; congr 1; ext i; exact ih i

private lemma termModel_truth {M : L[[henkinStage L]].Theory}
    (hcons : ¬ Provable M (⊥ : L[[henkinStage L]].Sentence))
    (hcomp : ∀ σ : L[[henkinStage L]].Sentence, Provable M σ ∨ Provable M σ.not)
    (hhenkin : ∀ s : henkinStage L, henkinAxiom s ∈ M) :
    ∀ {n : ℕ} (φ : L[[henkinStage L]].BoundedFormula Empty n)
      (ts : Fin n → L[[henkinStage L]].Term Empty),
      @BoundedFormula.Realize _ (Quotient (termSetoid M)) (termModelStructure M) _ _ φ
        Empty.elim (fun i ↦ Quotient.mk (termSetoid M) (ts i)) ↔
        Provable M (substEnv (d := 0) ts φ) := by
  let _ : L[[henkinStage L]].Structure (Quotient (termSetoid M)) := termModelStructure M
  intro n φ; induction φ with
  | falsum => intro ts; exact ⟨False.elim, fun h ↦ by simp only [substEnv] at h; exact hcons h⟩
  | equal t₁ t₂ =>
    intro ts
    simp only [BoundedFormula.Realize, substEnv, termModel_realize_term, Quotient.eq]
    change Provable M (BoundedFormula.equal (closedTermLift _) (closedTermLift _)) ↔ _
    rw [closedTermLift_subst_eq_substEnvTerm, closedTermLift_subst_eq_substEnvTerm]
  | rel R us =>
    intro ts
    simp only [BoundedFormula.Realize, substEnv, termModel_realize_term]
    rw [termModel_relMap_mk]; simp only [closedTermLift_subst_eq_substEnvTerm]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ts; simp only [BoundedFormula.realize_imp, substEnv, ih₁, ih₂]
    refine ⟨fun h ↦ ?_, fun h h₁ ↦ .mp h h₁⟩
    rcases hcomp (substEnv (d := 0) ts φ₁) with h₁ | hnot
    · exact .mp (.propK _ _) (h h₁)
    · exact Provable.imp_trans hnot (Provable.efq _)
  | @all n φ ih =>
    intro ts; simp only [BoundedFormula.realize_all, substEnv]
    constructor
    · intro hall
      let ψ : L[[henkinStage L]].BoundedFormula Empty 1 := substEnv (d := 1) ts φ
      obtain ⟨k, ψ₀, hψ₀⟩ := exists_stage_formula ψ
      let s : henkinStage L := ⟨k, ψ₀⟩
      have hax : Provable M (ψ.substIdxLast (constTerm s) ⟹ ψ.all) := by
        simpa only [henkinAxiom, s, hψ₀] using Provable.ax (hhenkin s)
      let cClosed : L[[henkinStage L]].Term Empty :=
        Term.func (L := L[[henkinStage L]]) (l := 0) (Sum.inr s) ![]
      let ts' : Fin (n + 1) → L[[henkinStage L]].Term Empty := Fin.snoc ts cClosed
      have hinst : @BoundedFormula.Realize _ (Quotient (termSetoid M)) (termModelStructure M) _ _ φ
          Empty.elim (fun i ↦ Quotient.mk (termSetoid M) (ts' i)) := by
        have heq : (fun i ↦ Quotient.mk (termSetoid M) (ts' i)) =
            Fin.snoc (fun i ↦ Quotient.mk (termSetoid M) (ts i))
              (Quotient.mk (termSetoid M) cClosed) := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [ts']
        rw [heq]; exact hall (Quotient.mk (termSetoid M) cClosed)
      have hprov : Provable M (substEnv (d := 0) ts' φ) := (ih ts').1 hinst
      rw [← substEnv_snoc_zero ts cClosed φ] at hprov
      have hconst : closedTermLift cClosed =
          (constTerm s : L[[henkinStage L]].Term (Empty ⊕ Fin 0)) := by
        simp only [closedTermLift, cClosed, constTerm, Term.relabel]
        congr 1; ext i; exact i.elim0
      rw [hconst] at hprov; exact .mp hax hprov
    · intro hall a
      obtain ⟨u, rfl⟩ := Quotient.exists_rep a
      let ts' : Fin (n + 1) → L[[henkinStage L]].Term Empty := Fin.snoc ts u
      have heq : Fin.snoc (fun i ↦ Quotient.mk (termSetoid M) (ts i))
          (Quotient.mk (termSetoid M) u) = (fun i ↦ Quotient.mk (termSetoid M) (ts' i)) := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [ts']
      rw [heq, ih ts', ← substEnv_snoc_zero ts u φ]
      exact .mp (.allInst _ _) hall

/-- **Henkin's Model Existence Theorem**: every syntactically consistent first-order theory `T`
(`¬ Provable T ⊥`) is satisfiable (`T.IsSatisfiable`). -/
theorem isSatisfiable_of_not_provable_bot {T : L.Theory}
    (hcons : ¬ Provable T (⊥ : L.Sentence)) : T.IsSatisfiable := by
  let TH : L[[henkinStage L]].Theory :=
    (L.lhomWithConstants (henkinStage L)).onTheory T ∪ Set.range (henkinAxiom (L := L))
  obtain ⟨M, hTHM, hMcons, hMcomp⟩ :=
    exists_complete_consistent (not_provable_bot_henkinTheory hcons)
  let D := Quotient (termSetoid M)
  let _ : L[[henkinStage L]].Structure D := termModelStructure M
  have hne : Nonempty D :=
    ⟨Quotient.mk (termSetoid M)
      (Term.func (L := L[[henkinStage L]]) (l := 0) (Sum.inr (⟨0, .falsum⟩ : henkinStage L)) ![])⟩
  have hM_mod : D ⊨ M := by
    rw [Theory.model_iff]; intro σ hσ
    let d0 : Fin 0 → L[[henkinStage L]].Term Empty := default
    have ht := (termModel_truth hMcons hMcomp
      (fun s ↦ hTHM (.inr ⟨s, rfl⟩)) σ d0).2 (by rw [substEnv_zero]; exact .ax hσ)
    have hv : (default : Empty → D) = Empty.elim := funext fun e ↦ e.elim
    have hxs : (default : Fin 0 → D) = (fun i ↦ Quotient.mk (termSetoid M) (d0 i)) :=
      funext fun i ↦ i.elim0
    simpa only [Sentence.Realize, Formula.Realize, hv, hxs] using ht
  have hT_mod : D ⊨ (L.lhomWithConstants (henkinStage L)).onTheory T :=
    Model.mono hM_mod (Set.subset_union_left.trans hTHM)
  exact isSatisfiable_of_isSatisfiable_onTheory (L.lhomWithConstants (henkinStage L))
    (Model.isSatisfiable D)

/-- A first-order theory `T` is satisfiable if and only if it is syntactically consistent. -/
theorem isSatisfiable_iff_not_provable_bot (T : L.Theory) :
    T.IsSatisfiable ↔ ¬ Provable T (⊥ : L.Sentence) :=
  ⟨fun ⟨M⟩ hbot ↦ hbot.models M Empty.elim default, isSatisfiable_of_not_provable_bot⟩

/-- **Gödel's Soundness and Completeness Theorem**: a first-order sentence `σ` is derivable from
a theory `T` in the Hilbert calculus if and only if `T` semantically entails `σ`. -/
theorem provable_iff_models (T : L.Theory) (σ : L.Sentence) :
    Provable T σ ↔ T ⊨ᵇ σ := by
  refine ⟨Provable.models, fun hmod ↦ ?_⟩
  rw [models_iff_not_satisfiable, Set.union_singleton, isSatisfiable_iff_not_provable_bot,
    Classical.not_not] at hmod
  exact Provable.by_contra hmod

end HenkinCompleteness

end Theory

end FirstOrder.Language
