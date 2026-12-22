module

public import PaperLib.ModelTheory.SequentialTheory.HierarchyCoding
public import PaperLib.ModelTheory.SequentialTheory.TheoryR

import PaperLib.ModelTheory.SequentialTheory.Sequential
import PaperLib.ModelTheory.Decidability.EffectiveProof
import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
import TauCeti.Computability.RE
import TauCeti.ModelTheory.Semantics

/-!
# Kripke–Platek Set Theory $\mathsf{KP}$, Internal Satisfaction, and Lévy Partial Truth

This module formalizes Kripke–Platek set theory without Infinity and with
$\Pi_1^{\mathrm{Levy}}$-Foundation (`FirstOrder.SetTheory.kripkePlatekTheory`, $\mathsf{KP}$),
establishes its effective enumerability (`kripkePlatekTheory_isRE`), soundness in the hereditarily
finite sets $H_{\aleph_0} = V_\omega$, and nontriviality separation, and derives bound-variable
substitution closure, $\Sigma_1^{\mathrm{Levy}}$-$\in$-induction, and
$\Sigma_1^{\mathrm{Levy}}$-Collection in arbitrary models of $\mathsf{KP}$. Set-theoretic
formulas, transitive-closure containment, finite-ordinal arithmetic interpreting $\mathsf{Q}$ and
$\mathsf{R}$, internal set satisfaction $\mathrm{Sat}_{\mathrm{set}}$, and
$\Sigma_n^{\mathrm{Levy}}$ partial truth predicates are developed in
`PaperLib.ModelTheory.SequentialTheory.KripkePlatekSat`.

## Main declarations

- `FirstOrder.SetTheory.kpExtensionality`, `kpEmptySet`, `kpPairing`, `kpUnion`,
  `kpSeparationSentence`, `kpCollectionSentence`, `kpFoundationSentence`, `kripkePlatekTheory`:
  axiomatization of $\mathsf{KP}$ without Infinity and with $\Pi_1^{\mathrm{Levy}}$-Foundation.
- `FirstOrder.SetTheory.kripkePlatekTheory_isRE`,
  `FirstOrder.SetTheory.hereditarilyFinite_models_kripkePlatekTheory`,
  `FirstOrder.SetTheory.kripkePlatekTheory_isSatisfiable`,
  `FirstOrder.SetTheory.exists_nontrivial_not_models_kripkePlatekTheory`: RE axiomatization,
  model in $V_\omega = H_{\aleph_0}$, and `[Nontrivial]` countermodel on `Fin 2`.
- `FirstOrder.SetTheory.isLevyDelta0_substBound`, `isLevySigma_substBound`, `isLevyPi_substBound`:
  closure of the Lévy hierarchy under bound-variable substitution.
- `FirstOrder.SetTheory.kp_ext`, `kp_empty`, `kp_upair`, `kp_union`, `kp_binUnion`, `kp_succ`,
  `kp_sep`, `kp_coll`, `kp_found`, `mem_irrefl`, `mem_asym`,
  `FirstOrder.SetTheory.sigma1_induction_of_models_kripkePlatekTheory`,
  `FirstOrder.SetTheory.sigma1_collection_of_models_kripkePlatekTheory`: derived set-theoretic
  principles, $\Sigma_1^{\mathrm{Levy}}$-$\in$-induction, and $\Sigma_1^{\mathrm{Levy}}$-Collection.
-/

@[expose] public section

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula

section Helpers

private lemma fin_snoc_default1 {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_map {α β : Type*} (f : α → β) {n : ℕ} (p : Fin n → α) (x : α) :
    f ∘ Fin.snoc p x = Fin.snoc (f ∘ p) (f x) := by
  ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst1 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 1)
    (t : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 2)
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma snoc_comp_remove1 {M : Type*} {k : ℕ} (p : Fin k → M) (a b z : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc p a) b) z ∘
      fun i : Fin (k + 2) ↦ if i.val < k + 1 then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc p a) z := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun r ↦ ?_) j) i
  simp

private lemma snoc_comp_remove2 {M : Type*} {k : ℕ} (p : Fin k → M) (a b x y : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) b) x) y ∘
      fun i : Fin (k + 3) ↦ if i.val < k + 1 then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc (Fin.snoc p a) x) y := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases ?_ (fun r ↦ Fin.lastCases (by simp)
    (fun q ↦ by simp) r) j) i
  have h2 : (Fin.last (k + 1)).castSucc.succ = (Fin.last (k + 2)).castSucc := rfl
  simp [h2]

private lemma snoc_comp_remove0 {M : Type*} {k : ℕ} (p : Fin k → M) (x y : M) :
    (Fin.snoc (Fin.snoc p x) y ∘
      fun i : Fin (k + 1) ↦ if i.val < k then Fin.castSucc i else i.succ) =
      Fin.snoc p y := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ by simp [j.isLt]) i

end Helpers

/-! ### 1. Kripke–Platek Set Theory $\mathsf{KP}$ -/

section KPAxioms

/-- Atomic membership formula `t₁ ∈ t₂` in `Language.setTheory`. -/
def memFormula {α : Type*} {k : ℕ} (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin k)) :
    Language.setTheory.BoundedFormula α k :=
  BoundedFormula.rel Language.setTheory.memSymb ![t₁, t₂]

theorem memFormula_def {α : Type*} {k : ℕ} (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin k)) :
    memFormula t₁ t₂ = BoundedFormula.rel Language.setTheory.memSymb ![t₁, t₂] := rfl

@[simp, grind =]
theorem realize_memFormula {α M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (memFormula t₁ t₂).Realize v xs ↔
      Structure.RelMap Language.setTheory.memSymb
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  change Structure.RelMap Language.setTheory.memSymb
    (fun i ↦ (![t₁, t₂] i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap Language.setTheory.memSymb) ?_)
  ext i; fin_cases i <;> rfl

theorem isLevyDelta0_memFormula {α : Type*} {k : ℕ}
    (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin k)) : (memFormula t₁ t₂).IsLevyDelta0 :=
  .rel Language.setTheory.memSymb ![t₁, t₂]

/-- Extensionality axiom of $\mathsf{KP}$: `∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y`. -/
def kpExtensionality : Language.setTheory.Sentence :=
  ∀' ∀' ((∀' (memFormula (&2) (&0) ⇔ memFormula (&2) (&1))) ⟹ (&0 =' &1))

theorem kpExtensionality_def :
    kpExtensionality =
      ∀' ∀' ((∀' (memFormula (&2) (&0) ⇔ memFormula (&2) (&1))) ⟹ (&0 =' &1)) := rfl

/-- Empty Set axiom of $\mathsf{KP}$: `∃ x, ∀ y, y ∉ x`. -/
def kpEmptySet : Language.setTheory.Sentence :=
  ∃' ∀' ∼(memFormula (&1) (&0))

theorem kpEmptySet_def : kpEmptySet = ∃' ∀' ∼(memFormula (&1) (&0)) := rfl

/-- Pairing axiom of $\mathsf{KP}$: `∀ x y, ∃ p, ∀ z, z ∈ p ↔ z = x ∨ z = y`. -/
def kpPairing : Language.setTheory.Sentence :=
  ∀' ∀' ∃' ∀' (memFormula (&3) (&2) ⇔ ((&3 =' &0) ⊔ (&3 =' &1)))

theorem kpPairing_def :
    kpPairing = ∀' ∀' ∃' ∀' (memFormula (&3) (&2) ⇔ ((&3 =' &0) ⊔ (&3 =' &1))) := rfl

/-- Union axiom of $\mathsf{KP}$: `∀ x, ∃ u, ∀ z, z ∈ u ↔ ∃ y ∈ x, z ∈ y`. -/
def kpUnion : Language.setTheory.Sentence :=
  ∀' ∃' ∀' (memFormula (&2) (&1) ⇔ ∃' (memFormula (&3) (&0) ⊓ memFormula (&2) (&3)))

theorem kpUnion_def :
    kpUnion = ∀' ∃' ∀' (memFormula (&2) (&1) ⇔
      ∃' (memFormula (&3) (&0) ⊓ memFormula (&2) (&3))) := rfl

/-- $\Delta_0^{\mathrm{Levy}}$-Separation axiom instance for `φ` with `k` extra parameters,
bounding set `&k`, and element variable `&(k + 1)`. -/
def kpSeparationSentence (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) : Language.setTheory.Sentence :=
  (∀' ∃' ∀' (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.last (k + 1)))) ⇔
    (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.castSucc (Fin.last k)))) ⊓
      φ.liftAt 1 (k + 1)))).alls

theorem kpSeparationSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    kpSeparationSentence k φ =
      (∀' ∃' ∀' (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.last (k + 1)))) ⇔
        (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.castSucc (Fin.last k)))) ⊓
          φ.liftAt 1 (k + 1)))).alls := rfl

/-- $\Delta_0^{\mathrm{Levy}}$-Collection axiom instance for `φ` with `k` extra parameters,
domain set `&k`, input `&(k + 1)`, and output `&(k + 2)`. -/
def kpCollectionSentence (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) : Language.setTheory.Sentence :=
  (∀' (bdAllMem (&(Fin.last k)) (∃' φ) ⟹
    ∃' (bdAllMem (&(Fin.castSucc (Fin.last k)))
      (bdExMem (&(Fin.castSucc (Fin.last (k + 1)))) (φ.liftAt 1 (k + 1)))))).alls

theorem kpCollectionSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    kpCollectionSentence k φ =
      (∀' (bdAllMem (&(Fin.last k)) (∃' φ) ⟹
        ∃' (bdAllMem (&(Fin.castSucc (Fin.last k)))
          (bdExMem (&(Fin.castSucc (Fin.last (k + 1)))) (φ.liftAt 1 (k + 1)))))).alls := rfl

/-- $\Pi_1^{\mathrm{Levy}}$-Foundation axiom instance for `φ` with `k` extra parameters and
target variable `&k`. -/
def kpFoundationSentence (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 1)) : Language.setTheory.Sentence :=
  ((∃' φ) ⟹ ∃' (φ ⊓ bdAllMem (&(Fin.last k)) (∼(φ.liftAt 1 k)))).alls

theorem kpFoundationSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    kpFoundationSentence k φ =
      ((∃' φ) ⟹ ∃' (φ ⊓ bdAllMem (&(Fin.last k)) (∼(φ.liftAt 1 k)))).alls := rfl

/-- Kripke–Platek set theory $\mathsf{KP}$ without Infinity and with
$\Pi_1^{\mathrm{Levy}}$-Foundation. -/
def kripkePlatekTheory : Language.setTheory.Theory :=
  ({kpExtensionality, kpEmptySet, kpPairing, kpUnion} : Set Language.setTheory.Sentence) ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
      φ.IsLevyDelta0 ∧ σ = kpSeparationSentence k φ} ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)),
      φ.IsLevyDelta0 ∧ σ = kpCollectionSentence k φ} ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 1)),
      φ.IsLevyPi 1 ∧ σ = kpFoundationSentence k φ}

theorem kripkePlatekTheory_def :
    kripkePlatekTheory =
      ({kpExtensionality, kpEmptySet, kpPairing, kpUnion} : Set Language.setTheory.Sentence) ∪
        {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
          φ.IsLevyDelta0 ∧ σ = kpSeparationSentence k φ} ∪
        {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)),
          φ.IsLevyDelta0 ∧ σ = kpCollectionSentence k φ} ∪
        {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 1)),
          φ.IsLevyPi 1 ∧ σ = kpFoundationSentence k φ} := rfl

end KPAxioms

section KPRealizeHelpers

private lemma realize_kpExtensionality_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpExtensionality) ↔
      ∀ x y : M, (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] ↔
        Structure.RelMap Language.setTheory.memSymb ![z, y]) → x = y := by
  rw [kpExtensionality_def]
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_memFormula,
    BoundedFormula.realize_bdEqual, fin_snoc_default1, fin_snoc_single, fin_snoc_pair,
    realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

private lemma realize_kpEmptySet_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpEmptySet) ↔
      ∃ x : M, ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  rw [kpEmptySet_def]
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_not, realize_memFormula,
    fin_snoc_default1, fin_snoc_single, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one]

private lemma realize_kpPairing_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpPairing) ↔
      ∀ x y : M, ∃ p : M, ∀ z : M,
        Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = x ∨ z = y := by
  rw [kpPairing_def]
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_memFormula, fin_snoc_default1, fin_snoc_single,
    fin_snoc_pair, fin_snoc_triple, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

private lemma realize_kpUnion_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpUnion) ↔
      ∀ x : M, ∃ u : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔
        ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
          Structure.RelMap Language.setTheory.memSymb ![z, y] := by
  rw [kpUnion_def]
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_memFormula, fin_snoc_default1, fin_snoc_single, fin_snoc_pair, fin_snoc_triple,
    realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

private lemma realize_kpSeparationSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    (M ⊨ kpSeparationSentence k φ) ↔
      ∀ (p : Fin k → M) (a : M), ∃ b : M, ∀ z : M,
        Structure.RelMap Language.setTheory.memSymb ![z, b] ↔
          Structure.RelMap Language.setTheory.memSymb ![z, a] ∧
            φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) z) := by
  rw [kpSeparationSentence_def, Sentence.realize_alls]
  refine forall_congr' fun p ↦ ?_
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memFormula, realize_bvar_M, Fin.snoc_last,
    Fin.snoc_castSucc, realize_liftAt_one (Nat.le_succ (k + 1)), snoc_comp_remove1]

private lemma realize_kpCollectionSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    (M ⊨ kpCollectionSentence k φ) ↔
      ∀ (p : Fin k → M) (a : M),
        (∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
          ∃ y : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y)) →
        ∃ b : M, ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
          ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, b] ∧
            φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) := by
  rw [kpCollectionSentence_def, Sentence.realize_alls]
  refine forall_congr' fun p ↦ ?_
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_bdAllMem,
    BoundedFormula.realize_ex, realize_bdExMem, realize_bvar_M, Fin.snoc_last,
    Fin.snoc_castSucc, realize_liftAt_one (show k + 1 ≤ k + 3 by omega), snoc_comp_remove2]

private lemma realize_kpFoundationSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    (M ⊨ kpFoundationSentence k φ) ↔
      ∀ p : Fin k → M, (∃ x : M, φ.Realize Empty.elim (Fin.snoc p x)) →
        ∃ x : M, φ.Realize Empty.elim (Fin.snoc p x) ∧
          ∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
            ¬ φ.Realize Empty.elim (Fin.snoc p y) := by
  rw [kpFoundationSentence_def, Sentence.realize_alls]
  refine forall_congr' fun p ↦ ?_
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllMem, BoundedFormula.realize_not, realize_bvar_M, Fin.snoc_last,
    realize_liftAt_one (Nat.le_succ k), snoc_comp_remove0]

end KPRealizeHelpers

section KPRecursiveEnumerable

private lemma primrec_unpair1 : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair

private lemma primrec_unpair2 : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair

private lemma list_getD_range_map {α : Type*} (f : ℕ → α) (d : α) (c x : ℕ) :
    ((List.range c).map f).getD x d = if x < c then f x else d := by
  by_cases hx : x < c <;> simp [hx, List.getD_eq_getElem?_getD]

private def iffCode (c₁ c₂ : ℕ) : ℕ := andCode (impCode c₁ c₂) (impCode c₂ c₁)

private lemma primrec₂_iffCode : Primrec₂ iffCode :=
  primrec₂_andCode.comp (primrec₂_impCode.comp Primrec.fst Primrec.snd)
    (primrec₂_impCode.comp Primrec.snd Primrec.fst)

private def setVarCode (j : ℕ) : ℕ := varCode (2 * j + 1)

private lemma primrec_setVarCode : Primrec setVarCode :=
  primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

private def setMemCode (c₁ c₂ : ℕ) : ℕ := relCode 2 0 (Encodable.encode [c₁, c₂])

private lemma primrec₂_setMemCode : Primrec₂ setMemCode :=
  (primrec_relCode.comp (((Primrec.const 2).pair (Primrec.const 0)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma encodeBoundedFormula_memFormula {k : ℕ}
    (t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (memFormula t₁ t₂) = setMemCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [memFormula_def, encodeBoundedFormula_rel, encodeRel_setTheory_memSymb]
  rfl

private def setBdAllMemCode (j k body : ℕ) : ℕ :=
  allCode (impCode (setMemCode (setVarCode k) (setVarCode j)) body)

private lemma primrec_setBdAllMemCode :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ setBdAllMemCode q.1.1 q.1.2 q.2 :=
  primrec_allCode.comp (primrec₂_impCode.comp (primrec₂_setMemCode.comp
    (primrec_setVarCode.comp (Primrec.snd.comp Primrec.fst))
    (primrec_setVarCode.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)

private def setBdExMemCode (j k body : ℕ) : ℕ :=
  negCode (setBdAllMemCode j k (negCode body))

private lemma primrec_setBdExMemCode :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ setBdExMemCode q.1.1 q.1.2 q.2 :=
  primrec_negCode.comp (primrec_setBdAllMemCode.comp (Primrec.fst.pair
    (primrec_negCode.comp Primrec.snd)))

private lemma encodeBoundedFormula_bdAllMem_bvar {k : ℕ} (j : Fin k)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    encodeBoundedFormula (bdAllMem (&j) ψ) =
      setBdAllMemCode j.val k (encodeBoundedFormula ψ) := by
  rw [bdAllMem_def, encodeBoundedFormula_all, encodeBoundedFormula_imp,
    encodeBoundedFormula_rel, encodeRel_setTheory_memSymb]
  rfl

private lemma encodeBoundedFormula_bdExMem_bvar {k : ℕ} (j : Fin k)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    encodeBoundedFormula (bdExMem (&j) ψ) =
      setBdExMemCode j.val k (encodeBoundedFormula ψ) := by
  rw [bdExMem_def, encodeBoundedFormula_not, encodeBoundedFormula_bdAllMem_bvar,
    encodeBoundedFormula_not]
  rfl

private def allsCode (k c : ℕ) : ℕ := Nat.rec c (fun _ acc ↦ allCode acc) k

private lemma primrec₂_allsCode : Primrec₂ allsCode :=
  (Primrec.nat_rec' Primrec.fst Primrec.snd
    (primrec_allCode.comp (Primrec.snd.comp Primrec.snd)).to₂).to₂

private lemma encodeBoundedFormula_alls :
    ∀ {k : ℕ} (φ : Language.setTheory.BoundedFormula Empty k),
      encodeBoundedFormula φ.alls = allsCode k (encodeBoundedFormula φ)
  | 0, _ => rfl
  | k + 1, φ => by
    have hind : ∀ (m c : ℕ), allsCode m (allCode c) = allCode (allsCode m c) := fun m c ↦ by
      induction m with
      | zero => rfl
      | succ m ih => exact congrArg allCode ih
    change encodeBoundedFormula φ.all.alls = allCode (allsCode k (encodeBoundedFormula φ))
    rw [encodeBoundedFormula_alls φ.all, encodeBoundedFormula_all, hind]

private def liftAtSetTermCode (m c : ℕ) : ℕ :=
  match c.unpair.1 with
  | 0 => if c.unpair.2 % 2 = 1 then
      varCode (if c.unpair.2 / 2 < m then c.unpair.2 else 2 * (c.unpair.2 / 2 + 1) + 1)
    else c
  | _ => c

private lemma primrec₂_liftAtSetTermCode : Primrec₂ liftAtSetTermCode := by
  have htag := primrec_unpair1.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hbody := primrec_unpair2.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hdiv := Primrec.nat_div.comp hbody (Primrec.const 2)
  have hbranch := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hbody (Primrec.const 2)) (Primrec.const 1))
    (primrec_varCode.comp (Primrec.ite (Primrec.nat_lt.comp hdiv Primrec.fst) hbody
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hdiv)))))
    Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hbranch Primrec.snd).to₂.of_eq
    fun m c ↦ by rcases h : c.unpair.1 with _ | _ <;> simp [liftAtSetTermCode, h]

private lemma liftAtSetTermCode_encodeTerm {k m : ℕ}
    (t : Language.setTheory.Term (Empty ⊕ Fin k)) :
    liftAtSetTermCode m (encodeTerm t) = encodeTerm (t.liftAt 1 m) := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rw [liftAtSetTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]
      have ho : Encodable.encode (Sum.inr i : Empty ⊕ Fin k) = 2 * i.val + 1 := rfl
      simp only [ho, Nat.mul_add_mod_self_left, Nat.mod_succ, ↓reduceIte,
        show (2 * i.val + 1) / 2 = i.val by omega, Term.liftAt, Term.relabel, Sum.map_inr]
      split_ifs <;> rfl
  | func f _ => exact f.elim

private def liftAtSetFormulaCode (m c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (liftAtSetTermCode m body.unpair.1) (liftAtSetTermCode m body.unpair.2)
  | 2 => relCode body.unpair.1 body.unpair.2.unpair.1
      (Encodable.encode ((Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2).map
        (liftAtSetTermCode m)))
  | 3 => impCode
      (if _ : body.unpair.1 < c then liftAtSetFormulaCode m body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then liftAtSetFormulaCode m body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then liftAtSetFormulaCode m body else 0)
  | _ => c
termination_by c

private lemma primrec₂_liftAtSetFormulaCode : Primrec₂ liftAtSetFormulaCode := by
  have hm : Primrec fun p : ℕ × List ℕ ↦ p.1 := Primrec.fst
  have hc : Primrec fun p : ℕ × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := primrec_unpair1.comp hc
  have hbody := primrec_unpair2.comp hc
  have hb1 := primrec_unpair1.comp hbody
  have hb2 := primrec_unpair2.comp hbody
  have heq := primrec₂_equalCode.comp (primrec₂_liftAtSetTermCode.comp hm hb1)
    (primrec₂_liftAtSetTermCode.comp hm hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (primrec_unpair2.comp hb2)
  have hmap := Primrec.list_map hl
    (primrec₂_liftAtSetTermCode.comp (hm.comp Primrec.fst) Primrec.snd).to₂
  have hrel := primrec_relCode.comp
    ((hb1.pair (primrec_unpair1.comp hb2)).pair (Primrec.encode.comp hmap))
  have himp := primrec₂_impCode.comp
    ((Primrec.list_getD 0).comp Primrec.snd hb1) ((Primrec.list_getD 0).comp Primrec.snd hb2)
  have hall := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd hbody)
  have hstep : Primrec₂ fun (m : ℕ) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 0 then hist.length
        else if hist.length.unpair.1 = 1 then
          equalCode (liftAtSetTermCode m hist.length.unpair.2.unpair.1)
            (liftAtSetTermCode m hist.length.unpair.2.unpair.2)
        else if hist.length.unpair.1 = 2 then
          relCode hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1
            (Encodable.encode ((Denumerable.ofNat (List ℕ)
              hist.length.unpair.2.unpair.2.unpair.2).map (liftAtSetTermCode m)))
        else if hist.length.unpair.1 = 3 then
          impCode (hist.getD hist.length.unpair.2.unpair.1 0)
            (hist.getD hist.length.unpair.2.unpair.2 0)
        else if hist.length.unpair.1 = 4 then
          allCode (hist.getD hist.length.unpair.2 0)
        else hist.length) :=
    (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hc
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heq
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrel
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himp
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hall hc)))))).to₂
  refine Primrec.nat_strong_rec liftAtSetFormulaCode hstep fun m c ↦ ?_
  conv_rhs => rw [liftAtSetFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq, list_getD_range_map]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;> simp

private lemma liftAtSetFormulaCode_encodeBoundedFormula {k m : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty k) :
    liftAtSetFormulaCode m (encodeBoundedFormula φ) = encodeBoundedFormula (φ.liftAt 1 m) := by
  induction φ with
  | falsum =>
    rw [liftAtSetFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]; rfl
  | equal t₁ t₂ =>
    rw [liftAtSetFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    dsimp only
    rw [Nat.unpair_pair, liftAtSetTermCode_encodeTerm, liftAtSetTermCode_encodeTerm]; rfl
  | rel R ts =>
    rw [liftAtSetFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    dsimp only; simp only [Nat.unpair_pair, Denumerable.ofNat_encode, BoundedFormula.liftAt,
      mapTermRel, id_eq, encodeBoundedFormula_rel, List.map_ofFn]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ liftAtSetTermCode_encodeTerm (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [liftAtSetFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte, ih₁, ih₂]; rfl
  | all φ ih =>
    rw [liftAtSetFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    dsimp only
    have hlt := lt_allCode (encodeBoundedFormula φ)
    simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, ih, BoundedFormula.liftAt, mapTermRel, encodeBoundedFormula_all,
      encodeBoundedFormula_castLE]

private def kpSepSchemaCode (k c : ℕ) : ℕ :=
  allsCode k (allCode (exCode (allCode (iffCode
    (setMemCode (setVarCode (k + 2)) (setVarCode (k + 1)))
    (andCode (setMemCode (setVarCode (k + 2)) (setVarCode k))
      (liftAtSetFormulaCode (k + 1) c))))))

private def kpCollSchemaCode (k c : ℕ) : ℕ :=
  allsCode k (allCode (impCode (setBdAllMemCode k (k + 1) (exCode c))
    (exCode (setBdAllMemCode k (k + 2) (setBdExMemCode (k + 1) (k + 3)
      (liftAtSetFormulaCode (k + 1) c))))))

private def kpFoundSchemaCode (k c : ℕ) : ℕ :=
  allsCode k (impCode (exCode c)
    (exCode (andCode c (setBdAllMemCode k (k + 1) (negCode (liftAtSetFormulaCode k c))))))

private lemma primrec₂_kpSepSchemaCode : Primrec₂ kpSepSchemaCode :=
  let a := Primrec.fst (α := ℕ) (β := ℕ)
  let s (n : ℕ) := primrec_setVarCode.comp (Primrec.nat_add.comp a (Primrec.const n))
  (primrec₂_allsCode.comp a (primrec_allCode.comp (primrec_exCode.comp (primrec_allCode.comp
    (primrec₂_iffCode.comp (primrec₂_setMemCode.comp (s 2) (s 1))
      (primrec₂_andCode.comp (primrec₂_setMemCode.comp (s 2) (primrec_setVarCode.comp a))
        (primrec₂_liftAtSetFormulaCode.comp (Primrec.succ.comp a) Primrec.snd))))))).to₂

private lemma primrec₂_kpCollSchemaCode : Primrec₂ kpCollSchemaCode :=
  let a := Primrec.fst (α := ℕ) (β := ℕ)
  let b := Primrec.snd (α := ℕ) (β := ℕ)
  (primrec₂_allsCode.comp a (primrec_allCode.comp (primrec₂_impCode.comp
    (primrec_setBdAllMemCode.comp ((a.pair (Primrec.succ.comp a)).pair (primrec_exCode.comp b)))
    (primrec_exCode.comp (primrec_setBdAllMemCode.comp ((a.pair (Primrec.nat_add.comp a
      (Primrec.const 2))).pair (primrec_setBdExMemCode.comp (((Primrec.succ.comp a).pair
        (Primrec.nat_add.comp a (Primrec.const 3))).pair
        (primrec₂_liftAtSetFormulaCode.comp (Primrec.succ.comp a) b))))))))).to₂

private lemma primrec₂_kpFoundSchemaCode : Primrec₂ kpFoundSchemaCode :=
  let a := Primrec.fst (α := ℕ) (β := ℕ)
  let b := Primrec.snd (α := ℕ) (β := ℕ)
  (primrec₂_allsCode.comp a (primrec₂_impCode.comp (primrec_exCode.comp b)
    (primrec_exCode.comp (primrec₂_andCode.comp b (primrec_setBdAllMemCode.comp
      ((a.pair (Primrec.succ.comp a)).pair (primrec_negCode.comp
        (primrec₂_liftAtSetFormulaCode.comp a b)))))))).to₂

private lemma kpSepSchemaCode_eq (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    kpSepSchemaCode k (encodeBoundedFormula φ) = encodeSentence (kpSeparationSentence k φ) := by
  simp only [kpSepSchemaCode, kpSeparationSentence_def, encodeSentence_def, encodeFormula_def,
    encodeBoundedFormula_alls, encodeBoundedFormula_all, encodeBoundedFormula_ex,
    iffCode, BoundedFormula.iff, encodeBoundedFormula_inf, encodeBoundedFormula_imp,
    encodeBoundedFormula_memFormula, liftAtSetFormulaCode_encodeBoundedFormula]
  rfl

private lemma kpCollSchemaCode_eq (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    kpCollSchemaCode k (encodeBoundedFormula φ) = encodeSentence (kpCollectionSentence k φ) := by
  simp only [kpCollSchemaCode, kpCollectionSentence_def, encodeSentence_def, encodeFormula_def,
    encodeBoundedFormula_alls, encodeBoundedFormula_all, encodeBoundedFormula_imp,
    encodeBoundedFormula_bdAllMem_bvar, encodeBoundedFormula_ex,
    encodeBoundedFormula_bdExMem_bvar, liftAtSetFormulaCode_encodeBoundedFormula]
  rfl

private lemma kpFoundSchemaCode_eq (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    kpFoundSchemaCode k (encodeBoundedFormula φ) = encodeSentence (kpFoundationSentence k φ) := by
  simp only [kpFoundSchemaCode, kpFoundationSentence_def, encodeSentence_def, encodeFormula_def,
    encodeBoundedFormula_alls, encodeBoundedFormula_imp, encodeBoundedFormula_ex,
    encodeBoundedFormula_inf, encodeBoundedFormula_bdAllMem_bvar, encodeBoundedFormula_not,
    liftAtSetFormulaCode_encodeBoundedFormula]
  rfl

private lemma rePred_schema {r : ℕ}
    (P : ∀ k : ℕ, Language.setTheory.BoundedFormula Empty (k + r) → Prop)
    (f : ∀ k : ℕ, Language.setTheory.BoundedFormula Empty (k + r) → Language.setTheory.Sentence)
    (code : ℕ → ℕ → ℕ) (hcode : Primrec₂ code)
    (hcode_eq : ∀ k (φ : Language.setTheory.BoundedFormula Empty (k + r)),
      code k (encodeBoundedFormula φ) = encodeSentence (f k φ))
    (g : ℕ → ℕ → Bool) (hg : Computable₂ g)
    (hg_iff : ∀ k (φ : Language.setTheory.BoundedFormula Empty (k + r)),
      g (k + r) (encodeBoundedFormula φ) = true ↔ P k φ) :
    Theory.IsRE {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + r)),
      P k φ ∧ σ = f k φ} := by
  classical
  have hvalid := computablePred_isBoundedFormulaCode Language.setTheory
  have hpred : ComputablePred fun p : ℕ × ℕ ↦
      (isBoundedFormulaCode Language.setTheory (p.2.unpair.1 + r) p.2.unpair.2 ∧
        g (p.2.unpair.1 + r) p.2.unpair.2 = true) ∧
        code p.2.unpair.1 p.2.unpair.2 = p.1 := by
    have hk : Computable fun p : ℕ × ℕ ↦ p.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hc : Computable fun p : ℕ × ℕ ↦ p.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have hkr : Computable fun p : ℕ × ℕ ↦ p.2.unpair.1 + r :=
      Primrec.nat_add.to_comp.comp hk (Computable.const r)
    have hp1 : ComputablePred fun p : ℕ × ℕ ↦
        isBoundedFormulaCode Language.setTheory (p.2.unpair.1 + r) p.2.unpair.2 :=
      Computable.computablePred (hvalid.decide.comp (hkr.pair hc))
    have hp2 : ComputablePred fun p : ℕ × ℕ ↦ g (p.2.unpair.1 + r) p.2.unpair.2 = true :=
      Computable.computablePred (hg.comp hkr hc)
    have hp3 : ComputablePred fun p : ℕ × ℕ ↦ code p.2.unpair.1 p.2.unpair.2 = p.1 :=
      Computable.computablePred (Primrec.eq.decide.to_comp.comp
        (hcode.to_comp.comp hk hc) Computable.fst)
    exact Computable.computablePred ((Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp hp1.decide hp2.decide) hp3.decide).of_eq fun _ ↦ by simp)
  refine (ComputablePred.rePred_exists (p := fun c w ↦
      (isBoundedFormulaCode Language.setTheory (w.unpair.1 + r) w.unpair.2 ∧
        g (w.unpair.1 + r) w.unpair.2 = true) ∧
        code w.unpair.1 w.unpair.2 = c) hpred).of_eq fun c ↦ ?_
  rw [theoryCodes_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨⟨φ, hφ⟩, hgp⟩, hceq⟩
    refine ⟨f w.unpair.1 φ, ⟨w.unpair.1, φ, (hg_iff _ φ).1 (hφ ▸ hgp), rfl⟩, ?_⟩
    rw [← hcode_eq, hφ, hceq]
  · rintro ⟨_, ⟨k, φ, hP, rfl⟩, rfl⟩
    refine ⟨Nat.pair k (encodeBoundedFormula φ), ⟨?_, ?_⟩, ?_⟩
    · simp only [Nat.unpair_pair]; exact ⟨φ, rfl⟩
    · simp only [Nat.unpair_pair]; exact (hg_iff k φ).2 hP
    · simp only [Nat.unpair_pair, hcode_eq]

/-- Kripke–Platek set theory `kripkePlatekTheory` is recursively enumerable (`Theory.IsRE`). -/
theorem kripkePlatekTheory_isRE : kripkePlatekTheory.IsRE := by
  rw [kripkePlatekTheory_def]
  have hfin : Theory.IsRE ({kpExtensionality, kpEmptySet, kpPairing, kpUnion} :
      Set Language.setTheory.Sentence) :=
    Theory.IsRE.of_finite (by simp)
  have hsep := rePred_schema (fun _ φ ↦ φ.IsLevyDelta0) kpSeparationSentence kpSepSchemaCode
    primrec₂_kpSepSchemaCode kpSepSchemaCode_eq (fun k c ↦ decide (levySigmaDepthCode k c = 0))
    (Primrec.eq.decide.comp (Primrec.fst.comp primrec₂_levyDepthCode) (Primrec.const 0)).to_comp
    fun k φ ↦ by simp [BoundedFormula.levySigmaDepth_eq_zero_iff]
  have hcoll := rePred_schema (fun _ φ ↦ φ.IsLevyDelta0) kpCollectionSentence kpCollSchemaCode
    primrec₂_kpCollSchemaCode kpCollSchemaCode_eq (fun k c ↦ decide (levySigmaDepthCode k c = 0))
    (Primrec.eq.decide.comp (Primrec.fst.comp primrec₂_levyDepthCode) (Primrec.const 0)).to_comp
    fun k φ ↦ by simp [BoundedFormula.levySigmaDepth_eq_zero_iff]
  have hfound := rePred_schema (fun _ φ ↦ φ.IsLevyPi 1) kpFoundationSentence kpFoundSchemaCode
    primrec₂_kpFoundSchemaCode kpFoundSchemaCode_eq (fun k c ↦ decide (levyPiDepthCode k c ≤ 1))
    (Primrec.nat_le.decide.comp (Primrec.snd.comp primrec₂_levyDepthCode) (Primrec.const 1)).to_comp
    fun k φ ↦ by simp [BoundedFormula.isLevyPi_iff]
  exact ((hfin.union hsep).union hcoll).union hfound

end KPRecursiveEnumerable

section KPModelAndCountermodel

universe u

/-- **$\Delta_0^{\mathrm{Levy}}$-absoluteness for transitive classes**: realization of any
`IsLevyDelta0` formula is invariant between `ZFSet.classSubstructure M` and `ZFSet`. -/
theorem realize_isLevyDelta0_classSubstructure_iff {M : Set ZFSet.{u}} [ZFSet.IsTransitiveClass M]
    {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty k} (hφ : φ.IsLevyDelta0)
    (xs : Fin k → ZFSet.classSubstructure M) :
    φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (fun i ↦ (xs i : ZFSet.{u})) := by
  induction hφ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) ↔
      t₁.realize (Sum.elim Empty.elim fun i ↦ (xs i : ZFSet.{u})) =
        t₂.realize (Sum.elim Empty.elim fun i ↦ (xs i : ZFSet.{u}))
    cases t₁ with
    | var x₁ => cases x₁ with
      | inl e => exact e.elim
      | inr i₁ => cases t₂ with
        | var x₂ => cases x₂ with
          | inl e => exact e.elim
          | inr i₂ => exact Subtype.coe_inj.symm
        | func f _ => exact f.elim
    | func f _ => exact f.elim
  | rel R ts =>
    cases R with
    | mem =>
      change Structure.RelMap Language.setTheory.memSymb
          (fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) ↔
        Structure.RelMap Language.setTheory.memSymb
          (fun i ↦ (ts i).realize (Sum.elim Empty.elim fun i ↦ (xs i : ZFSet.{u})))
      rw [ZFSet.relMap_substructure_memSymb, ZFSet.relMap_setTheory_memSymb]
      have hsub : ∀ (t : Language.setTheory.Term (Empty ⊕ Fin _)),
          ((t.realize (Sum.elim Empty.elim xs) : ZFSet.classSubstructure M) : ZFSet.{u}) =
            t.realize (Sum.elim Empty.elim fun i ↦ (xs i : ZFSet.{u})) := fun t ↦ by
        cases t with
        | var x => rcases x with e | _ <;> [exact e.elim; rfl]
        | func f _ => exact f.elim
      rw [hsub (ts 0), hsub (ts 1)]
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.realize_imp, ih₁, ih₂]
  | @bdAllMem _ t ψ _ ih =>
    simp only [BoundedFormula.realize_bdAllMem, ZFSet.relMap_substructure_memSymb,
      ZFSet.relMap_setTheory_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht : ((t.realize (Sum.elim Empty.elim xs) : ZFSet.classSubstructure M) : ZFSet.{u}) =
        t.realize (Sum.elim Empty.elim (fun i ↦ (xs i : ZFSet.{u}))) := by
      cases t with
      | var x => rcases x with e | _ <;> [exact e.elim; rfl]
      | func f _ => exact f.elim
    have htm : t.realize (Sum.elim Empty.elim fun i ↦ (xs i : ZFSet.{u})) ∈ M := by
      cases t with
      | var x =>
        rcases x with e | i
        · exact e.elim
        · change (xs i : ZFSet.{u}) ∈ M; exact (xs i).property
      | func f _ => exact f.elim
    rw [ht]
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · have hxM : x ∈ M := ZFSet.IsTransitiveClass.mem_of_mem htm hx
      have hsnoc : (fun i ↦ ((@Fin.snoc _ (fun _ ↦ ZFSet.classSubstructure M) xs ⟨x, hxM⟩ i :
          ZFSet.classSubstructure M) : ZFSet.{u})) = Fin.snoc (fun i ↦ (xs i : ZFSet.{u})) x :=
        funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
      exact (congrArg (ψ.Realize Empty.elim) hsnoc).mp
        ((ih (Fin.snoc xs ⟨x, hxM⟩)).1 (h ⟨x, hxM⟩ hx))
    · have hsnoc : (fun i ↦ ((@Fin.snoc _ (fun _ ↦ ZFSet.classSubstructure M) xs x i :
          ZFSet.classSubstructure M) : ZFSet.{u})) =
          Fin.snoc (fun i ↦ (xs i : ZFSet.{u})) (x : ZFSet.{u}) :=
        funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
      exact (ih (Fin.snoc xs x)).2
        ((congrArg (ψ.Realize Empty.elim) hsnoc).mpr (h (x : ZFSet.{u}) hx))

/-- The hereditarily finite sets $H_{\aleph_0} = V_\omega$ form a standard model of
`kripkePlatekTheory`. -/
theorem hereditarilyFinite_models_kripkePlatekTheory :
    (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) ⊨ kripkePlatekTheory := by
  let M := ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})
  have hM_eq : (M : Set ZFSet.{0}) = (ZFSet.hereditarilyLt Cardinal.aleph0 : Set ZFSet.{0}) := by
    change ((ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0}) : ZFSet.{0}) : Set ZFSet.{0}) = _
    rw [ZFSet.hereditarilyLt_aleph0]
  have mem_M_iff : ∀ z : ZFSet.{0}, z ∈ M ↔ z ∈ ZFSet.hereditarilyLt Cardinal.aleph0 := fun z ↦ by
    change z ∈ (M : Set ZFSet.{0}) ↔ _
    rw [hM_eq]; rfl
  have instTrans : ZFSet.IsTransitiveClass (M : Set ZFSet.{0}) :=
    ZFSet.instIsTransitiveClassVonNeumann _
  rw [kripkePlatekTheory_def, Theory.model_iff]
  rintro σ ((((h | ⟨k, φ, hφ, rfl⟩) | ⟨k, φ, hφ, rfl⟩) | ⟨k, φ, _, rfl⟩))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · rw [realize_kpExtensionality_iff]; intro x y hxy
      refine Subtype.ext (ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
      · have hzM : z ∈ M := ZFSet.IsTransitiveClass.mem_of_mem x.property hz
        exact (hxy ⟨z, hzM⟩).1 hz
      · have hzM : z ∈ M := ZFSet.IsTransitiveClass.mem_of_mem y.property hz
        exact (hxy ⟨z, hzM⟩).2 hz
    · rw [realize_kpEmptySet_iff]
      exact ⟨⟨∅, (mem_M_iff ∅).2 (ZFSet.empty_mem_hereditarilyLt le_rfl)⟩,
        fun y hy ↦ ZFSet.notMem_empty y.val hy⟩
    · rw [realize_kpPairing_iff]; intro x y
      refine ⟨⟨{x.val, y.val}, (mem_M_iff _).2 (ZFSet.upair_mem_hereditarilyLt le_rfl
        ((mem_M_iff _).1 x.property) ((mem_M_iff _).1 y.property))⟩, fun z ↦ ?_⟩
      change z.val ∈ ({x.val, y.val} : ZFSet.{0}) ↔ z = x ∨ z = y
      rw [ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]
    · rw [realize_kpUnion_iff]; intro x
      refine ⟨⟨ZFSet.sUnion x.val, (mem_M_iff _).2 (ZFSet.sUnion_mem_hereditarilyLt
        ((mem_M_iff _).1 x.property))⟩, fun z ↦ ?_⟩
      change z.val ∈ ZFSet.sUnion x.val ↔ ∃ y : M, y.val ∈ x.val ∧ z.val ∈ y.val
      rw [ZFSet.mem_sUnion]
      exact ⟨fun ⟨y, hyx, hzy⟩ ↦ ⟨⟨y, ZFSet.IsTransitiveClass.mem_of_mem x.property hyx⟩, hyx, hzy⟩,
        fun ⟨y, hyx, hzy⟩ ↦ ⟨y.val, hyx, hzy⟩⟩
  · rw [realize_kpSeparationSentence_iff]; intro p a
    let S : ZFSet.{0} := a.val.sep fun z ↦ φ.Realize Empty.elim
      (Fin.snoc (Fin.snoc (fun i ↦ (p i : ZFSet.{0})) a.val) z)
    have hSM : S ∈ M :=
        (mem_M_iff _).2 (ZFSet.sep_mem_hereditarilyLt _ ((mem_M_iff _).1 a.property))
    refine ⟨⟨S, hSM⟩, fun z ↦ ?_⟩
    let xs : Fin (k + 2) → M := Fin.snoc (Fin.snoc p a) z
    change z.val ∈ S ↔ z.val ∈ a.val ∧ φ.Realize Empty.elim xs
    rw [ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ ?_
    have hzM : (fun i : Fin (k + 2) ↦ (xs i : ZFSet.{0})) =
        Fin.snoc (Fin.snoc (fun i ↦ (p i : ZFSet.{0})) a.val) z.val := by
      funext i; dsimp only [xs]
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    exact (@realize_isLevyDelta0_classSubstructure_iff (M : Set ZFSet.{0}) _ _ φ hφ xs).trans
      (by rw [hzM]) |>.symm
  · rw [realize_kpCollectionSentence_iff]; intro p a hcol
    classical
    choose f hf using fun x : {x : ZFSet.{0} // x ∈ a.val} ↦
      hcol ⟨x.val, ZFSet.IsTransitiveClass.mem_of_mem a.property x.property⟩ x.property
    let b : ZFSet.{0} := ZFSet.range fun x : {x : ZFSet.{0} // x ∈ a.val} ↦ (f x).val
    have hb_eq : ∀ z : ZFSet.{0}, z ∈ b ↔ ∃ x : {x : ZFSet.{0} // x ∈ a.val},
        (f x).val = z := fun z ↦ ZFSet.mem_range
    have hbM : b ∈ M := by
      rw [mem_M_iff, ZFSet.mem_hereditarilyLt_iff_hereditarily Cardinal.isRegular_aleph0]
      refine ZFSet.hereditarily_iff_transitiveClosure.2 ⟨?_, fun z hz ↦ ?_⟩
      · have hle : b.card ≤ a.val.card := by
          have hle1 : Cardinal.lift.{1, 0} b.card ≤
              Cardinal.mk {x : ZFSet.{0} // x ∈ a.val} := by
            rw [← ZFSet.cardinalMk_coe_sort]
            have hsub : (b : Set ZFSet.{0}) ⊆
                Set.range fun x : {x : ZFSet.{0} // x ∈ a.val} ↦ (f x).val := by
              intro z hz; exact (hb_eq z).1 hz
            exact (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le
          have hle2 : Cardinal.mk {x : ZFSet.{0} // x ∈ a.val} = Cardinal.lift.{1, 0} a.val.card :=
            ZFSet.cardinalMk_coe_sort
          rw [hle2, Cardinal.lift_le] at hle1; exact hle1
        exact hle.trans_lt (ZFSet.card_lt_of_mem_hereditarilyLt ((mem_M_iff _).1 a.property))
      · rcases ZFSet.mem_transitiveClosure_iff_mem_or.1 hz with hz | ⟨w, hw, hzw⟩
        · obtain ⟨x, rfl⟩ := (hb_eq z).1 hz
          exact ZFSet.card_lt_of_mem_hereditarilyLt ((mem_M_iff (f x).val).1 (f x).property)
        · obtain ⟨x, rfl⟩ := (hb_eq w).1 hw
          have hfx_tc : (f x).val.transitiveClosure.card < Cardinal.aleph0 :=
            ZFSet.mem_hereditarilyLt_iff.1 ((mem_M_iff (f x).val).1 (f x).property)
          exact (ZFSet.card_mono ((ZFSet.isTransitive_transitiveClosure _).subset_of_mem
            hzw)).trans_lt hfx_tc
    refine ⟨⟨b, hbM⟩, fun x hxa ↦ ?_⟩
    have hfx := hf ⟨x.val, hxa⟩
    refine ⟨f ⟨x.val, hxa⟩, (hb_eq _).2 ⟨⟨x.val, hxa⟩, rfl⟩, ?_⟩
    simpa [show (⟨x.val, ZFSet.IsTransitiveClass.mem_of_mem a.property hxa⟩ : M) =
        x from Subtype.ext rfl]
      using hfx
  · rw [realize_kpFoundationSentence_iff]; intro p ⟨x, hx⟩
    let S : Set ZFSet.{0} := {z : ZFSet.{0} | ∃ hz : z ∈ M,
      φ.Realize Empty.elim (Fin.snoc p ⟨z, hz⟩)}
    have hS : S.Nonempty := ⟨x.val, x.property, hx⟩
    let m := WellFounded.min ZFSet.mem_wf S hS
    have hm : m ∈ S := WellFounded.min_mem ZFSet.mem_wf S hS
    obtain ⟨hmM, hφm⟩ := hm
    refine ⟨⟨m, hmM⟩, hφm, fun y hyx hφy ↦ ?_⟩
    exact WellFounded.not_lt_min ZFSet.mem_wf S ⟨y.property, hφy⟩ hyx

/-- Kripke–Platek set theory `kripkePlatekTheory` is satisfiable (modeled on
`H_{ℵ₀} = V_ω`). -/
theorem kripkePlatekTheory_isSatisfiable : kripkePlatekTheory.IsSatisfiable := by
  have _ : Nonempty (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) :=
    ⟨⟨∅, by
      change (∅ : ZFSet.{0}) ∈ ((ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0}) : ZFSet.{0}) :
        Set ZFSet.{0})
      rw [← ZFSet.hereditarilyLt_aleph0]
      exact ZFSet.empty_mem_hereditarilyLt le_rfl⟩⟩
  have _ := hereditarilyFinite_models_kripkePlatekTheory
  exact Theory.Model.isSatisfiable (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0}))

/-- Negative `[Nontrivial]` witness: `Fin 2` equipped with the empty membership relation fails
`kripkePlatekTheory` (Extensionality). -/
theorem exists_nontrivial_not_models_kripkePlatekTheory :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.setTheory.Structure M),
      ¬ (M ⊨ kripkePlatekTheory) := by
  let _ : Language.setTheory.Structure (Fin 2) := ⟨fun f _ ↦ f.elim, fun _ _ ↦ False⟩
  refine ⟨Fin 2, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hext := (realize_kpExtensionality_iff (Fin 2)).1
    (@Theory.realize_sentence_of_mem Language.setTheory (Fin 2) _ kripkePlatekTheory h
      kpExtensionality (by simp [kripkePlatekTheory_def]))
  have h01 : (0 : Fin 2) = 1 := hext 0 1 fun _ ↦ Iff.rfl
  exact absurd h01 (by decide)

end KPModelAndCountermodel

/-! ### 2. Set-Theoretic Infrastructure in Models of $\mathsf{KP}$ -/

section LevySubstBound

private lemma substBound_bdAllMem {α : Type*} {m n : ℕ}
    (t : Language.setTheory.Term (α ⊕ Fin n)) (φ : Language.setTheory.BoundedFormula α (n + 1))
    (σ : Fin n → Language.setTheory.Term (α ⊕ Fin m)) :
    (bdAllMem t φ).substBound σ =
      bdAllMem (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBound (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (&(Fin.last m)))) := by
  simp only [bdAllMem_def, substBound, BoundedFormula.all.injEq, BoundedFormula.imp.injEq]
  refine ⟨congrArg (BoundedFormula.rel Language.setTheory.memSymb) (funext fun i ↦ ?_), rfl⟩
  fin_cases i
  · simp [Term.subst, Fin.snoc_last]
  · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    cases t with
    | var x =>
      rcases x with a | j
      · rfl
      · change (Term.var (Sum.inr j.castSucc)).subst _ = _
        simp [Term.subst, Fin.snoc_castSucc]
    | func f _ => exact f.elim

/-- Substitution of bound variables in `Language.setTheory` preserves `IsLevyDelta0`. -/
theorem isLevyDelta0_substBound {α : Type*} {n m : ℕ}
    {φ : Language.setTheory.BoundedFormula α n} (hφ : φ.IsLevyDelta0)
    (σ : Fin n → Language.setTheory.Term (α ⊕ Fin m)) :
    (φ.substBound σ).IsLevyDelta0 := by
  induction hφ generalizing m with
  | falsum => change (falsum : Language.setTheory.BoundedFormula α m).IsLevyDelta0; exact .falsum
  | equal _ _ => exact .equal _ _
  | rel R _ => exact .rel R _
  | imp _ _ ih₁ ih₂ => exact (ih₁ σ).imp (ih₂ σ)
  | bdAllMem t _ ih => rw [substBound_bdAllMem]; exact .bdAllMem _ (ih _)

private lemma levyDepth_substBound_le {α : Type*} {n m : ℕ}
    (φ : Language.setTheory.BoundedFormula α n)
    (σ : Fin n → Language.setTheory.Term (α ⊕ Fin m)) :
    levySigmaDepth (φ.substBound σ) ≤ levySigmaDepth φ ∧
      levyPiDepth (φ.substBound σ) ≤ levyPiDepth φ := by
  induction φ generalizing m with
  | falsum | equal _ _ | rel _ _ =>
    exact ⟨by simp [substBound, levySigmaDepth_of_isLevyDelta0 .falsum,
      levySigmaDepth_of_isLevyDelta0 (.equal _ _), levySigmaDepth_of_isLevyDelta0 (.rel _ _)],
      by simp [substBound, levyPiDepth_of_isLevyDelta0 .falsum,
      levyPiDepth_of_isLevyDelta0 (.equal _ _), levyPiDepth_of_isLevyDelta0 (.rel _ _)]⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [substBound, levySigmaDepth_imp, levyPiDepth_imp]
    have h₁ := ih₁ σ; have h₂ := ih₂ σ
    exact ⟨max_le_max h₁.2 h₂.1, max_le_max h₁.1 h₂.2⟩
  | all θ ih =>
    by_cases h0 : θ.all.IsLevyDelta0
    · have hs := isLevyDelta0_substBound h0 σ
      rw [levySigmaDepth_of_isLevyDelta0 hs, levyPiDepth_of_isLevyDelta0 hs]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · let σ' : Fin (_ + 1) → Language.setTheory.Term (α ⊕ Fin (m + 1)) :=
        Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last m))
      have hih := ih σ'
      change levySigmaDepth (θ.substBound σ').all ≤ _ ∧ levyPiDepth (θ.substBound σ').all ≤ _
      by_cases hs0 : (θ.substBound σ').all.IsLevyDelta0
      · rw [levySigmaDepth_of_isLevyDelta0 hs0, levyPiDepth_of_isLevyDelta0 hs0]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · rw [levySigmaDepth_all_of_not h0, levyPiDepth_all_of_not h0,
          levySigmaDepth_all_of_not hs0, levyPiDepth_all_of_not hs0]
        exact ⟨by omega, by omega⟩

/-- Substitution of bound variables in `Language.setTheory` preserves `IsLevySigma`. -/
theorem isLevySigma_substBound {α : Type*} {n m l : ℕ}
    {φ : Language.setTheory.BoundedFormula α n} (hφ : φ.IsLevySigma l)
    (σ : Fin n → Language.setTheory.Term (α ⊕ Fin m)) :
    (φ.substBound σ).IsLevySigma l :=
  (levyDepth_substBound_le φ σ).1.trans hφ

/-- Substitution of bound variables in `Language.setTheory` preserves `IsLevyPi`. -/
theorem isLevyPi_substBound {α : Type*} {n m l : ℕ}
    {φ : Language.setTheory.BoundedFormula α n} (hφ : φ.IsLevyPi l)
    (σ : Fin n → Language.setTheory.Term (α ⊕ Fin m)) :
    (φ.substBound σ).IsLevyPi l :=
  (levyDepth_substBound_le φ σ).2.trans hφ

end LevySubstBound

section KPModelInfrastructure

private abbrev memM {M : Type*} [Language.setTheory.Structure M] (x y : M) : Prop :=
  Structure.RelMap Language.setTheory.memSymb ![x, y]

/-- Extensionality in any model of `kripkePlatekTheory`. -/
theorem kp_ext {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    {x y : M} (h : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, y]) : x = y :=
  (realize_kpExtensionality_iff M).1 (Theory.realize_sentence_of_mem kripkePlatekTheory
    (by simp [kripkePlatekTheory_def])) x y h

/-- Existence of an empty set in any model of `kripkePlatekTheory`. -/
theorem kp_empty {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory] :
    ∃ e : M, ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, e] :=
  (realize_kpEmptySet_iff M).1 (Theory.realize_sentence_of_mem kripkePlatekTheory
    (by simp [kripkePlatekTheory_def]))

/-- Unordered pairing in any model of `kripkePlatekTheory`. -/
theorem kp_upair {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    (x y : M) : ∃ p : M, ∀ z : M,
      Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = x ∨ z = y :=
  (realize_kpPairing_iff M).1 (Theory.realize_sentence_of_mem kripkePlatekTheory
    (by simp [kripkePlatekTheory_def])) x y

/-- Arbitrary union in any model of `kripkePlatekTheory`. -/
theorem kp_union {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    (x : M) : ∃ u : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔
      ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
        Structure.RelMap Language.setTheory.memSymb ![z, y] :=
  (realize_kpUnion_iff M).1 (Theory.realize_sentence_of_mem kripkePlatekTheory
    (by simp [kripkePlatekTheory_def])) x

/-- Binary union `x ∪ y` in any model of `kripkePlatekTheory`. -/
theorem kp_binUnion {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    (x y : M) : ∃ u : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, x] ∨
        Structure.RelMap Language.setTheory.memSymb ![z, y] := by
  obtain ⟨p, hp⟩ := kp_upair x y
  obtain ⟨u, hu⟩ := kp_union p
  refine ⟨u, fun z ↦ (hu z).trans ⟨fun ⟨w, hw, hzw⟩ ↦ ?_, fun h ↦ ?_⟩⟩
  · rcases (hp w).1 hw with rfl | rfl <;> [exact Or.inl hzw; exact Or.inr hzw]
  · rcases h with hz | hz
    · exact ⟨x, (hp x).2 (Or.inl rfl), hz⟩
    · exact ⟨y, (hp y).2 (Or.inr rfl), hz⟩

/-- Set-theoretic successor `x ∪ {x}` in any model of `kripkePlatekTheory`. -/
theorem kp_succ {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    (x : M) : ∃ s : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, s] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, x] ∨ z = x := by
  obtain ⟨sg, hsg⟩ := kp_upair x x
  obtain ⟨s, hs⟩ := kp_binUnion x sg
  exact ⟨s, fun z ↦ (hs z).trans (or_congr_right ((hsg z).trans (iff_of_eq (or_self _))))⟩

/-- $\Delta_0^{\mathrm{Levy}}$-Separation in any model of `kripkePlatekTheory`. -/
theorem kp_sep {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty (k + 2)} (hφ : φ.IsLevyDelta0)
    (p : Fin k → M) (a : M) :
    ∃ b : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, b] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, a] ∧
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) z) :=
  (realize_kpSeparationSentence_iff M k φ).1 (Theory.realize_sentence_of_mem kripkePlatekTheory
    (Or.inl (Or.inl (Or.inr ⟨k, φ, hφ, rfl⟩)))) p a

/-- $\Delta_0^{\mathrm{Levy}}$-Collection in any model of `kripkePlatekTheory`. -/
theorem kp_coll {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty (k + 3)} (hφ : φ.IsLevyDelta0)
    (p : Fin k → M) (a : M)
    (h : ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
      ∃ y : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y)) :
    ∃ b : M, ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
      ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, b] ∧
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) :=
  (realize_kpCollectionSentence_iff M k φ).1 (Theory.realize_sentence_of_mem kripkePlatekTheory
    (Or.inl (Or.inr ⟨k, φ, hφ, rfl⟩))) p a h

/-- $\Pi_1^{\mathrm{Levy}}$-Foundation in any model of `kripkePlatekTheory`. -/
theorem kp_found {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty (k + 1)} (hφ : φ.IsLevyPi 1)
    (p : Fin k → M) (hex : ∃ x : M, φ.Realize Empty.elim (Fin.snoc p x)) :
    ∃ x : M, φ.Realize Empty.elim (Fin.snoc p x) ∧
      ∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
        ¬ φ.Realize Empty.elim (Fin.snoc p y) :=
  (realize_kpFoundationSentence_iff M k φ).1 (Theory.realize_sentence_of_mem kripkePlatekTheory
    (Or.inr ⟨k, φ, hφ, rfl⟩)) p hex

/-- **$\Sigma_1^{\mathrm{Levy}}$-$\in$-induction** in any model of `kripkePlatekTheory`. -/
theorem sigma1_induction_of_models_kripkePlatekTheory (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty (k + 1)}
    (hφ : φ.IsLevySigma 1) (p : Fin k → M)
    (hind : ∀ x : M, (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
        φ.Realize Empty.elim (Fin.snoc p y)) → φ.Realize Empty.elim (Fin.snoc p x)) :
    ∀ x : M, φ.Realize Empty.elim (Fin.snoc p x) := by
  intro x
  by_contra hnx
  obtain ⟨m, hnm, hmin⟩ := kp_found ((isLevyPi_not_iff 1 φ).2 hφ) p ⟨x, by simpa using hnx⟩
  simp only [BoundedFormula.realize_not, not_not] at hnm hmin
  exact hnm (hind m hmin)

/-- Irreflexivity of `∈` in any model of `kripkePlatekTheory`. -/
theorem mem_irrefl {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    (x : M) : ¬ Structure.RelMap Language.setTheory.memSymb ![x, x] := by
  intro hxx
  let φ : Language.setTheory.BoundedFormula Empty 2 := (&0 =' &1)
  have hpi : φ.IsLevyPi 1 := (IsLevyDelta0.equal _ _).isLevyPi 1
  obtain ⟨m, hm, hmin⟩ := kp_found hpi ![x] ⟨x, rfl⟩
  simp only [φ, BoundedFormula.realize_bdEqual, fin_snoc_single, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hm hmin
  rw [hm] at hxx
  exact hmin m hxx hm

/-- Asymmetry of `∈` in any model of `kripkePlatekTheory`. -/
theorem mem_asym {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    {x y : M} (hxy : Structure.RelMap Language.setTheory.memSymb ![x, y]) :
    ¬ Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  intro hyx
  let φ : Language.setTheory.BoundedFormula Empty 3 := (&2 =' &0) ⊔ (&2 =' &1)
  have hpi : φ.IsLevyPi 1 := ((IsLevyDelta0.equal _ _).sup (IsLevyDelta0.equal _ _)).isLevyPi 1
  obtain ⟨m, hm, hmin⟩ := kp_found hpi ![x, y] ⟨x, by simp [φ]⟩
  simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, fin_snoc_pair,
    realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hm hmin
  rcases hm with rfl | rfl
  · exact hmin y hyx (Or.inr rfl)
  · exact hmin x hxy (Or.inl rfl)

private lemma realize_liftAt_snoc_self {M : Type*} [Language.setTheory.Structure M] {m : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty m) (xs : Fin m → M) (w : M) :
    (φ.liftAt 1 m).Realize Empty.elim (Fin.snoc xs w) ↔ φ.Realize Empty.elim xs := by
  rw [realize_liftAt_one (le_refl m)]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))
  simp only [Function.comp_apply, i.isLt, ↓reduceIte, Fin.snoc_castSucc]

private lemma levyNormalForm_aux (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] :
    ∀ {m : ℕ} (φ : Language.setTheory.BoundedFormula Empty m),
      (φ.IsLevySigma 1 → ∃ δ : Language.setTheory.BoundedFormula Empty (m + 1),
        δ.IsLevyDelta0 ∧ ∀ xs : Fin m → M,
          φ.Realize Empty.elim xs ↔ ∃ w : M, δ.Realize Empty.elim (Fin.snoc xs w)) ∧
      (φ.IsLevyPi 1 → ∃ δ : Language.setTheory.BoundedFormula Empty (m + 1),
        δ.IsLevyDelta0 ∧ ∀ xs : Fin m → M,
          φ.Realize Empty.elim xs ↔ ∀ w : M, δ.Realize Empty.elim (Fin.snoc xs w))
  | m, .falsum =>
    ⟨fun _ ↦ ⟨⊥, .falsum, fun _ ↦ ⟨fun h ↦ False.elim h, fun ⟨_, h⟩ ↦ h⟩⟩,
     fun _ ↦ ⟨⊥, .falsum, fun _ ↦
       ⟨fun h ↦ False.elim h, fun h ↦ let ⟨e, _⟩ := kp_empty (M := M); h e⟩⟩⟩
  | m, .equal t₁ t₂ =>
    ⟨fun _ ↦ ⟨(equal t₁ t₂).liftAt 1 m, (IsLevyDelta0.equal _ _).liftAt_of_le le_rfl,
        fun xs ↦ ⟨fun h ↦ let ⟨e, _⟩ := kp_empty (M := M);
          ⟨e, (realize_liftAt_snoc_self _ xs e).2 h⟩,
          fun ⟨w, hw⟩ ↦ (realize_liftAt_snoc_self _ xs w).1 hw⟩⟩,
     fun _ ↦ ⟨(equal t₁ t₂).liftAt 1 m, (IsLevyDelta0.equal _ _).liftAt_of_le le_rfl,
        fun xs ↦ ⟨fun h w ↦ (realize_liftAt_snoc_self _ xs w).2 h,
          fun h ↦ let ⟨e, _⟩ := kp_empty (M := M);
            (realize_liftAt_snoc_self _ xs e).1 (h e)⟩⟩⟩
  | m, .rel R ts =>
    ⟨fun _ ↦ ⟨(rel R ts).liftAt 1 m, (IsLevyDelta0.rel R ts).liftAt_of_le le_rfl,
        fun xs ↦ ⟨fun h ↦ let ⟨e, _⟩ := kp_empty (M := M);
          ⟨e, (realize_liftAt_snoc_self _ xs e).2 h⟩,
          fun ⟨w, hw⟩ ↦ (realize_liftAt_snoc_self _ xs w).1 hw⟩⟩,
     fun _ ↦ ⟨(rel R ts).liftAt 1 m, (IsLevyDelta0.rel R ts).liftAt_of_le le_rfl,
        fun xs ↦ ⟨fun h w ↦ (realize_liftAt_snoc_self _ xs w).2 h,
          fun h ↦ let ⟨e, _⟩ := kp_empty (M := M);
            (realize_liftAt_snoc_self _ xs e).1 (h e)⟩⟩⟩
  | m, .imp φ₁ φ₂ => by
    have ih₁ := levyNormalForm_aux M φ₁
    have ih₂ := levyNormalForm_aux M φ₂
    refine ⟨fun hs ↦ ?_, fun hp ↦ ?_⟩
    · have h1 : φ₁.IsLevyPi 1 := by
        simp only [isLevySigma_iff, levySigmaDepth_imp, max_le_iff] at hs; exact hs.1
      have h2 : φ₂.IsLevySigma 1 := by
        simp only [isLevySigma_iff, levySigmaDepth_imp, max_le_iff] at hs; exact hs.2
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih₁.2 h1
      obtain ⟨δ₂, hδ₂, h₂⟩ := ih₂.1 h2
      refine ⟨(∼δ₁) ⊔ δ₂, hδ₁.not.sup hδ₂, fun xs ↦ ?_⟩
      simp only [BoundedFormula.realize_imp, h₁ xs, h₂ xs, BoundedFormula.realize_sup,
        BoundedFormula.realize_not]
      refine ⟨fun himp ↦ ?_, fun ⟨w, hw⟩ hfa ↦ ?_⟩
      · by_cases hall : ∀ w : M, δ₁.Realize Empty.elim (Fin.snoc xs w)
        · obtain ⟨w, hw⟩ := himp hall; exact ⟨w, Or.inr hw⟩
        · push Not at hall; obtain ⟨w, hw⟩ := hall; exact ⟨w, Or.inl hw⟩
      · rcases hw with hnw | hw
        · exact absurd (hfa w) hnw
        · exact ⟨w, hw⟩
    · have h1 : φ₁.IsLevySigma 1 := by
        simp only [isLevyPi_iff, levyPiDepth_imp, max_le_iff] at hp; exact hp.1
      have h2 : φ₂.IsLevyPi 1 := by
        simp only [isLevyPi_iff, levyPiDepth_imp, max_le_iff] at hp; exact hp.2
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih₁.1 h1
      obtain ⟨δ₂, hδ₂, h₂⟩ := ih₂.2 h2
      let σ₁ : Fin (m + 1) → Language.setTheory.Term (Empty ⊕ Fin (m + 3)) :=
        Fin.snoc (fun i : Fin m ↦ &(i.castSucc.castSucc.castSucc)) (&(Fin.last (m + 1)).castSucc)
      let σ₂ : Fin (m + 1) → Language.setTheory.Term (Empty ⊕ Fin (m + 3)) :=
        Fin.snoc (fun i : Fin m ↦ &(i.castSucc.castSucc.castSucc)) (&(Fin.last (m + 2)))
      let δ : Language.setTheory.BoundedFormula Empty (m + 1) :=
        bdAllMem (&(Fin.last m)) (bdAllMem (&(Fin.last m).castSucc)
          ((δ₁.substBound σ₁) ⟹ (δ₂.substBound σ₂)))
      refine ⟨δ, .bdAllMem _ (.bdAllMem _ ((isLevyDelta0_substBound hδ₁ σ₁).imp
        (isLevyDelta0_substBound hδ₂ σ₂))), fun xs ↦ ?_⟩
      have hreal (w w₁ w₂ : M) :
          ((δ₁.substBound σ₁) ⟹ (δ₂.substBound σ₂)).Realize Empty.elim
            (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) w₂) ↔
          (δ₁.Realize Empty.elim (Fin.snoc xs w₁) → δ₂.Realize Empty.elim (Fin.snoc xs w₂)) := by
        simp only [BoundedFormula.realize_imp, realize_substBound]
        have hsn1 : (fun i : Fin (m + 1) ↦ (σ₁ i).realize (Sum.elim Empty.elim
            (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) w₂))) = Fin.snoc xs w₁ := by
          funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
            simp [σ₁, Fin.snoc_castSucc, Fin.snoc_last]
        have hsn2 : (fun i : Fin (m + 1) ↦ (σ₂ i).realize (Sum.elim Empty.elim
            (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) w₂))) = Fin.snoc xs w₂ := by
          funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
            simp [σ₂, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsn1, hsn2]
      simp only [BoundedFormula.realize_imp, h₁ xs, h₂ xs, δ, realize_bdAllMem,
        realize_bvar_M, Fin.snoc_castSucc, Fin.snoc_last, hreal]
      refine ⟨fun h w w₁ _ w₂ _ hw₁ ↦ h ⟨w₁, hw₁⟩ w₂, fun h ⟨w₁, hw₁⟩ w₂ ↦ ?_⟩
      obtain ⟨p, hp⟩ := kp_upair w₁ w₂
      exact h p w₁ ((hp w₁).2 (Or.inl rfl)) w₂ ((hp w₂).2 (Or.inr rfl)) hw₁
  | m, .all θ => by
    have ih := levyNormalForm_aux M θ
    refine ⟨fun hs ↦ ?_, fun hp ↦ ?_⟩
    · by_cases h0 : θ.all.IsLevyDelta0
      · exact ⟨θ.all.liftAt 1 m, h0.liftAt_of_le le_rfl, fun xs ↦
          ⟨fun h ↦ let ⟨e, _⟩ := kp_empty (M := M);
            ⟨e, (realize_liftAt_snoc_self _ xs e).2 h⟩,
           fun ⟨w, hw⟩ ↦ (realize_liftAt_snoc_self _ xs w).1 hw⟩⟩
      · rw [isLevySigma_iff, levySigmaDepth_all_of_not h0] at hs; omega
    · by_cases h0 : θ.all.IsLevyDelta0
      · exact ⟨θ.all.liftAt 1 m, h0.liftAt_of_le le_rfl, fun xs ↦
          ⟨fun h w ↦ (realize_liftAt_snoc_self _ xs w).2 h,
           fun h ↦ let ⟨e, _⟩ := kp_empty (M := M);
             (realize_liftAt_snoc_self _ xs e).1 (h e)⟩⟩
      · have hθ : θ.IsLevyPi 1 := by
          rw [isLevyPi_iff, levyPiDepth_all_of_not h0] at hp
          rw [isLevyPi_iff]; omega
        obtain ⟨δ₀, hδ₀, h₀⟩ := ih.2 hθ
        let σ : Fin (m + 2) → Language.setTheory.Term (Empty ⊕ Fin (m + 3)) :=
          Fin.snoc (Fin.snoc (fun i : Fin m ↦ &(i.castSucc.castSucc.castSucc))
            (&(Fin.last (m + 1)).castSucc)) (&(Fin.last (m + 2)))
        let δ : Language.setTheory.BoundedFormula Empty (m + 1) :=
          bdAllMem (&(Fin.last m)) (bdAllMem (&(Fin.last m).castSucc) (δ₀.substBound σ))
        refine ⟨δ, .bdAllMem _ (.bdAllMem _ (isLevyDelta0_substBound hδ₀ σ)), fun xs ↦ ?_⟩
        have hreal (w x u : M) :
            (δ₀.substBound σ).Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc xs w) x) u) ↔
            δ₀.Realize Empty.elim (Fin.snoc (Fin.snoc xs x) u) := by
          rw [realize_substBound]
          refine iff_of_eq (congrArg (δ₀.Realize Empty.elim) (funext fun i ↦ ?_))
          refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i <;>
            simp [σ, Fin.snoc_castSucc, Fin.snoc_last]
        simp only [BoundedFormula.realize_all, h₀, δ, realize_bdAllMem, realize_bvar_M,
          Fin.snoc_castSucc, Fin.snoc_last, hreal]
        refine ⟨fun h w x _ u _ ↦ h x u, fun h x u ↦ ?_⟩
        obtain ⟨p, hp⟩ := kp_upair x u
        exact h p x ((hp x).2 (Or.inl rfl)) u ((hp u).2 (Or.inr rfl))

/-- **$\Sigma_1^{\mathrm{Levy}}$-Collection** in any model of `kripkePlatekTheory`. -/
theorem sigma1_collection_of_models_kripkePlatekTheory (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty (k + 3)}
    (hφ : φ.IsLevySigma 1) (p : Fin k → M) (a : M)
    (h : ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
      ∃ y : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y)) :
    ∃ b : M, ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
      ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, b] ∧
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) := by
  obtain ⟨δ, hδ, hiff⟩ := (levyNormalForm_aux M φ).1 hφ
  let σ : Fin (k + 4) → Language.setTheory.Term (Empty ⊕ Fin (k + 5)) :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc.castSucc.castSucc))
      (&(Fin.last k).castSucc.castSucc.castSucc.castSucc))
      (&(Fin.last (k + 1)).castSucc.castSucc.castSucc))
      (&(Fin.last (k + 3)).castSucc))
      (&(Fin.last (k + 4)))
  let ψ : Language.setTheory.BoundedFormula Empty (k + 3) :=
    bdExMem (&(Fin.last (k + 2))) (bdExMem (&(Fin.last (k + 2)).castSucc) (δ.substBound σ))
  have hψ : ψ.IsLevyDelta0 := .bdExMem _ (.bdExMem _ (isLevyDelta0_substBound hδ σ))
  have hreal (x z y w : M) :
      (δ.substBound σ).Realize Empty.elim
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) x) z) y) w) ↔
      δ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) w) := by
    rw [realize_substBound]
    refine iff_of_eq (congrArg (δ.Realize Empty.elim) (funext fun i ↦ ?_))
    refine Fin.lastCases ?_ (Fin.lastCases ?_
      (Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_))) i <;>
      simp [σ, Fin.snoc_castSucc, Fin.snoc_last]
  have hcol : ∀ x : M, memM x a →
      ∃ z : M, ψ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) z) := by
    intro x hxa
    obtain ⟨y, hy⟩ := h x hxa
    obtain ⟨w, hw⟩ := (hiff _).1 hy
    obtain ⟨z, hz⟩ := kp_upair y w
    refine ⟨z, ?_⟩
    simp only [ψ, realize_bdExMem, realize_bvar_M, Fin.snoc_castSucc, Fin.snoc_last, hreal]
    exact ⟨y, (hz y).2 (Or.inl rfl), w, (hz w).2 (Or.inr rfl), hw⟩
  obtain ⟨B, hB⟩ := kp_coll hψ p a hcol
  obtain ⟨b, hb⟩ := kp_union B
  refine ⟨b, fun x hxa ↦ ?_⟩
  obtain ⟨z, hzB, hψz⟩ := hB x hxa
  simp only [ψ, realize_bdExMem, realize_bvar_M, Fin.snoc_castSucc, Fin.snoc_last, hreal] at hψz
  obtain ⟨y, hyz, w, _, hδw⟩ := hψz
  exact ⟨y, (hb y).2 ⟨z, hzB, hyz⟩, (hiff _).2 ⟨w, hδw⟩⟩

end KPModelInfrastructure

end FirstOrder.SetTheory

