module

public import Mathlib.ModelTheory.Satisfiability
public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.ModelTheory.SequentialTheory.FirstOrderZFC
public import PaperLib.SetTheory.CumulativeHierarchy.VonNeumannModels
public import PaperLib.SetTheory.InnerModel.Constructible
public import PaperLib.SetTheory.FineStructureDeterminacy.JensenOrder

import Mathlib.ModelTheory.Encoding
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.ModelExistence.CountableModel
import TauCeti.ModelTheory.Semantics

/-!
# Models of $\mathsf{ZFC}$, Constructible Universe $L$, Well-Ordering Schema, and Countable Models

This module bridges `FirstOrder.SetTheory.ZFC.zfcTheory` with cumulative-stage and inner-model
set theory, together with downward Löwenheim–Skolem:

1. **Semantic equivalence on `ZFSet` substructures**:
   `ZFSet.satisfiesZFC_iff_models_zfcTheory` identifies `M.SatisfiesZFC` with
   `M.toSubstructure ⊨ FirstOrder.SetTheory.ZFC.zfcTheory`, with Grothendieck-universe and
   universe-lifted von Neumann soundness (`models_zfcTheory_of_isGrothendieckUniverse`,
   `vonNeumann_univ_models_zfcTheory`, `models_zfcCollectionSentence_of_isGrothendieckUniverse`)
   and negative witnesses at $V_\omega$ and $V_{\omega + \omega}$.
2. **Inner models of $\mathsf{ZFC}$ and $L$**:
   `ZFClass.IsInnerModelZFC.models_zfcTheory` and `ZFSet.constructibleClass_models_zfcTheory`
   prove that every inner model of $\mathsf{ZFC}$ — in particular Gödel's constructible universe
   $L$ — models `zfcTheory`.
3. **First-order well-ordering schema and countable models**:
   `FirstOrder.SetTheory.strictLinearOrderSentence`, `FirstOrder.SetTheory.wellOrderLeastSentence`,
   and `FirstOrder.SetTheory.wellOrderTheory` axiomatize strict well-ordering schemas in
   $\mathcal{L}_\in$. Using `ZFSet.phiGlobalWL`, `ZFSet.constructibleClass_models_wellOrder_schema`
   and `ZFSet.constructibleClass_wellOrder_and_zfc` prove that $L$ satisfies both `zfcTheory` and
   the full well-ordering schema for $<_L$. Applying the downward Löwenheim–Skolem theorem yields
   `FirstOrder.SetTheory.exists_countable_zfc_model_with_wellOrder`,
   `FirstOrder.SetTheory.ZFC.zfcTheory_isSatisfiable`, and
   `FirstOrder.SetTheory.ZFC.not_provable_bot_zfcTheory`.

All theorems are proved using standard Lean axioms.

## References

* Tapani Hyttinen, Jouko Väänänen, *On highly equivalent non-isomorphic countable models of
  arithmetic and set theory*, arXiv:2208.13052 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u w

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula ZFC

section Helpers

private lemma fin_snoc_eq_ite {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) xs a i = if h : i.val < n then xs ⟨i.val, h⟩ else a :=
  Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc, j.isLt]) i

private lemma realize_bvar_M {L : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : L.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma snoc_comp_remove_last2 {M : Type*} {k : ℕ} (p : Fin k → M) (a z : M) :
    (Fin.snoc (Fin.snoc p a) z ∘
      fun i : Fin (k + 1) ↦ if i.val < k then Fin.castSucc i else i.succ) =
      Fin.snoc p z := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ by simp [j.isLt]) i

private def liftEmptyBFL {L : Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula Empty n → L.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
      .equal (t₁.relabel (Sum.map Empty.elim id)) (t₂.relabel (Sum.map Empty.elim id))
  | _, .rel R ts => .rel R (fun i ↦ (ts i).relabel (Sum.map Empty.elim id))
  | _, .imp φ₁ φ₂ => (liftEmptyBFL φ₁).imp (liftEmptyBFL φ₂)
  | _, .all φ => (liftEmptyBFL φ).all

private lemma realize_liftEmptyBFL {L : Language} {α M : Type*} [L.Structure M] :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (v : α → M) (xs : Fin n → M),
      (liftEmptyBFL φ).Realize v xs ↔ φ.Realize Empty.elim xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
      simp only [liftEmptyBFL, BoundedFormula.Realize, Term.realize_relabel]
      have hcomp : Sum.elim v xs ∘ Sum.map Empty.elim id = Sum.elim Empty.elim xs :=
        funext fun | .inl e => e.elim | .inr _ => rfl
      rw [hcomp]
  | _, .rel R ts, v, xs => by
      simp only [liftEmptyBFL, BoundedFormula.Realize, Term.realize_relabel]
      have hcomp : Sum.elim v xs ∘ Sum.map Empty.elim id = Sum.elim Empty.elim xs :=
        funext fun | .inl e => e.elim | .inr _ => rfl
      rw [hcomp]
  | _, .imp φ₁ φ₂, v, xs => by
      simp only [liftEmptyBFL, BoundedFormula.Realize, realize_liftEmptyBFL]
  | _, .all φ, v, xs => by
      simp only [liftEmptyBFL, BoundedFormula.realize_all]
      exact forall_congr' fun a ↦ realize_liftEmptyBFL φ v (Fin.snoc xs a)

private def substBoundL {L : Language} {α : Type*} {m : ℕ} :
    ∀ {n : ℕ}, L.BoundedFormula α n → (Fin n → L.Term (α ⊕ Fin m)) → L.BoundedFormula α m
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, σ =>
      .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, .rel R ts, σ => .rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, .imp φ₁ φ₂, σ => (substBoundL φ₁ σ).imp (substBoundL φ₂ σ)
  | n, .all φ, σ =>
      (substBoundL φ (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last m))))).all

private lemma realize_substBoundL {L : Language} {α M : Type*} [L.Structure M] :
    ∀ {n m : ℕ} (φ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m))
      (v : α → M) (xs : Fin m → M),
      (substBoundL φ σ).Realize v xs ↔ φ.Realize v (fun i ↦ (σ i).realize (Sum.elim v xs))
  | _, _, .falsum, _, _, _ => Iff.rfl
  | _, _, .equal t₁ t₂, σ, v, xs => by
      simp only [substBoundL, BoundedFormula.Realize, Term.realize_subst]
      rw [show (fun x : α ⊕ Fin _ ↦
          (Sum.elim (Term.var ∘ Sum.inl) σ x).realize (Sum.elim v xs)) =
          Sum.elim v (fun i ↦ (σ i).realize (Sum.elim v xs)) by ext (_ | _) <;> rfl]
  | _, _, .rel R ts, σ, v, xs => by
      simp only [substBoundL, BoundedFormula.Realize, Term.realize_subst]
      rw [show (fun x : α ⊕ Fin _ ↦
          (Sum.elim (Term.var ∘ Sum.inl) σ x).realize (Sum.elim v xs)) =
          Sum.elim v (fun i ↦ (σ i).realize (Sum.elim v xs)) by ext (_ | _) <;> rfl]
  | _, _, .imp φ₁ φ₂, σ, v, xs => by
      simp only [substBoundL, BoundedFormula.Realize, realize_substBoundL]
  | _, _, .all φ, σ, v, xs => by
      simp only [substBoundL, BoundedFormula.realize_all]
      refine forall_congr' fun a ↦ (realize_substBoundL φ _ v (Fin.snoc xs a)).trans
        (iff_of_eq (congrArg (φ.Realize v) ?_))
      refine funext (Fin.lastCases (by simp) fun i ↦ ?_)
      simp only [Fin.snoc_castSucc, Term.realize_relabel]
      exact congrArg (Term.realize · (σ i)) (funext fun | .inl _ => rfl | .inr _ => by simp)

private lemma realize_subst2_setTheory {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 2)
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (setSubstBound φ ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_setSubstBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

end Helpers

/-! ### 1. First-Order Well-Ordering Schema Sentences and Theory -/

section WellOrderSchema

/-- First-order sentence expressing that a 2-ary formula `r : Language.setTheory.BoundedFormula
Empty 2` defines a strict linear order (irreflexive, transitive, trichotomous). -/
def strictLinearOrderSentence (r : Language.setTheory.BoundedFormula Empty 2) :
    Language.setTheory.Sentence :=
  (∀' ∼(setSubstBound r ![&0, &0])) ⊓
  (∀' ∀' ∀' ((setSubstBound r ![&0, &1] ⊓ setSubstBound r ![&1, &2]) ⟹
    setSubstBound r ![&0, &2])) ⊓
  (∀' ∀' (setSubstBound r ![&0, &1] ⊔ (&0 =' &1) ⊔ setSubstBound r ![&1, &0]))

theorem strictLinearOrderSentence_def (r : Language.setTheory.BoundedFormula Empty 2) :
    strictLinearOrderSentence r =
      (∀' ∼(setSubstBound r ![&0, &0])) ⊓
      (∀' ∀' ∀' ((setSubstBound r ![&0, &1] ⊓ setSubstBound r ![&1, &2]) ⟹
        setSubstBound r ![&0, &2])) ⊓
      (∀' ∀' (setSubstBound r ![&0, &1] ⊔ (&0 =' &1) ⊔ setSubstBound r ![&1, &0])) := by rfl

/-- Realization characterization of `strictLinearOrderSentence`. -/
theorem realize_strictLinearOrderSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (r : Language.setTheory.BoundedFormula Empty 2) :
    (M ⊨ strictLinearOrderSentence r) ↔
      (∀ x : M, ¬ r.Realize Empty.elim ![x, x]) ∧
      (∀ x y z : M, r.Realize Empty.elim ![x, y] → r.Realize Empty.elim ![y, z] →
        r.Realize Empty.elim ![x, z]) ∧
      (∀ x y : M, r.Realize Empty.elim ![x, y] ∨ x = y ∨ r.Realize Empty.elim ![y, x]) := by
  rw [strictLinearOrderSentence_def]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_subst2_setTheory, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
    and_imp, and_assoc, or_assoc]

/-- First-order least-element schema sentence for relation formula `r` and predicate formula `ψ`
with `k` parameters: every nonempty `ψ`-definable subset has an `r`-minimal element. -/
def wellOrderLeastSentence (k : ℕ) (r : Language.setTheory.BoundedFormula Empty 2)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) : Language.setTheory.Sentence :=
  ((∃' ψ) ⟹ ∃' (ψ ⊓ ∀' (ψ.liftAt 1 k ⟹
    ∼(setSubstBound r ![&(Fin.last (k + 1)), &(Fin.last k).castSucc])))).alls

theorem wellOrderLeastSentence_def (k : ℕ) (r : Language.setTheory.BoundedFormula Empty 2)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    wellOrderLeastSentence k r ψ =
      ((∃' ψ) ⟹ ∃' (ψ ⊓ ∀' (ψ.liftAt 1 k ⟹
        ∼(setSubstBound r ![&(Fin.last (k + 1)), &(Fin.last k).castSucc])))).alls := by rfl

/-- Realization characterization of `wellOrderLeastSentence`. -/
theorem realize_wellOrderLeastSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (k : ℕ) (r : Language.setTheory.BoundedFormula Empty 2)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    (M ⊨ wellOrderLeastSentence k r ψ) ↔
      ∀ p : Fin k → M, (∃ x : M, ψ.Realize Empty.elim (Fin.snoc p x)) →
        ∃ x₀ : M, ψ.Realize Empty.elim (Fin.snoc p x₀) ∧
          ∀ y : M, ψ.Realize Empty.elim (Fin.snoc p y) → ¬ r.Realize Empty.elim ![y, x₀] := by
  rw [wellOrderLeastSentence_def, Sentence.realize_alls]
  refine forall_congr' fun p ↦ ?_
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_not, realize_subst2_setTheory,
    realize_bvar_M, Fin.snoc_last, Fin.snoc_castSucc, realize_liftAt_one (Nat.le_succ k),
    snoc_comp_remove_last2]

/-- First-order theory axiomatizing that `r : Language.setTheory.BoundedFormula Empty 2` is a
strict linear order satisfying the first-order definable least-element schema. -/
def wellOrderTheory (r : Language.setTheory.BoundedFormula Empty 2) : Language.setTheory.Theory :=
  insert (strictLinearOrderSentence r)
    {σ | ∃ (k : ℕ) (ψ : Language.setTheory.BoundedFormula Empty (k + 1)),
      σ = wellOrderLeastSentence k r ψ}

theorem wellOrderTheory_def (r : Language.setTheory.BoundedFormula Empty 2) :
    wellOrderTheory r =
      insert (strictLinearOrderSentence r)
        {σ | ∃ (k : ℕ) (ψ : Language.setTheory.BoundedFormula Empty (k + 1)),
          σ = wellOrderLeastSentence k r ψ} := by rfl

theorem mem_wellOrderTheory_iff (r : Language.setTheory.BoundedFormula Empty 2)
    (σ : Language.setTheory.Sentence) :
    σ ∈ wellOrderTheory r ↔
      σ = strictLinearOrderSentence r ∨
      ∃ (k : ℕ) (ψ : Language.setTheory.BoundedFormula Empty (k + 1)),
        σ = wellOrderLeastSentence k r ψ := by
  simp only [wellOrderTheory_def, Set.mem_insert_iff, Set.mem_ofPred_eq]

@[simp] theorem strictLinearOrderSentence_mem_wellOrderTheory
    (r : Language.setTheory.BoundedFormula Empty 2) :
    strictLinearOrderSentence r ∈ wellOrderTheory r :=
  (mem_wellOrderTheory_iff r _).2 (Or.inl rfl)

@[simp] theorem wellOrderLeastSentence_mem_wellOrderTheory (k : ℕ)
    (r : Language.setTheory.BoundedFormula Empty 2)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    wellOrderLeastSentence k r ψ ∈ wellOrderTheory r :=
  (mem_wellOrderTheory_iff r _).2 (Or.inr ⟨k, ψ, rfl⟩)

theorem realize_wellOrderTheory_iff (M : Type*) [Language.setTheory.Structure M]
    (r : Language.setTheory.BoundedFormula Empty 2) :
    (M ⊨ wellOrderTheory r) ↔
      (M ⊨ strictLinearOrderSentence r) ∧
      ∀ (k : ℕ) (ψ : Language.setTheory.BoundedFormula Empty (k + 1)),
        M ⊨ wellOrderLeastSentence k r ψ := by
  simp only [Theory.model_iff, mem_wellOrderTheory_iff]
  exact ⟨fun h ↦ ⟨h _ (Or.inl rfl), fun k ψ ↦ h _ (Or.inr ⟨k, ψ, rfl⟩)⟩,
    fun ⟨h1, h2⟩ σ hσ ↦ by rcases hσ with rfl | ⟨k, ψ, rfl⟩ <;> [exact h1; exact h2 k ψ]⟩

end WellOrderSchema

end FirstOrder.SetTheory

/-! ### 2. Semantic Equivalence on `ZFSet` and Negative Stage Witnesses -/

namespace ZFSet

open FirstOrder FirstOrder.Language FirstOrder.SetTheory FirstOrder.SetTheory.ZFC BoundedFormula

private lemma relKuratowskiPair_iff_realize_zfcPairFormula {M : ZFSet.{u}}
    (y z p : M.toSubstructure) :
    RelKuratowskiPair M p.val y.val z.val ↔ zfcPairFormula.Realize Empty.elim ![y, z, p] := by
  rw [relKuratowskiPair_def, realize_zfcPairFormula_iff]
  simp only [relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Subtype.ext_iff]
  exact ⟨fun ⟨s, hsM, t, htM, hs, ht, hp⟩ ↦
      ⟨⟨s, hsM⟩, ⟨t, htM⟩, fun w ↦ hs w.val w.property, fun w ↦ ht w.val w.property, fun w ↦ hp
          w.val w.property⟩,
    fun ⟨s, t, hs, ht, hp⟩ ↦
      ⟨s.val, s.property, t.val, t.property, fun w hw ↦ hs ⟨w, hw⟩, fun w hw ↦ ht ⟨w, hw⟩, fun w
          hw ↦ hp ⟨w, hw⟩⟩⟩

private lemma sep_formula_of_bounded {M : ZFSet.{u}} (hsep : SatisfiesZFCAxiom M .separation)
    {k : ℕ} (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    M.toSubstructure ⊨ zfcSeparationSentence k φ := by
  rw [realize_zfcSeparationSentence_iff]
  intro p a
  let σ : Fin (k + 2) → Language.setTheory.Term (Fin (k + 2) ⊕ Fin 0) :=
    Fin.snoc (Fin.snoc (fun i : Fin k ↦ Term.var (.inl i.succ.succ))
      (Term.var (.inl (0 : Fin (k + 1)).succ))) (Term.var (.inl (0 : Fin (k + 2))))
  let φ' : Language.setTheory.Formula (Fin (k + 2)) := substBoundL (liftEmptyBFL φ) σ
  obtain ⟨b, hb⟩ := hsep (k + 1) φ' a (Fin.cons a p)
  refine ⟨b, fun z ↦ (hb z).trans (and_congr Iff.rfl ?_)⟩
  simp only [φ', Formula.Realize, realize_substBoundL, realize_liftEmptyBFL]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))
  refine Fin.lastCases (by simp [σ]) (fun j ↦ Fin.lastCases (by simp [σ]) (fun r ↦ ?_) j) i
  simp [σ, Fin.snoc_castSucc]

private lemma rep_formula_of_bounded {M : ZFSet.{u}} (hrep : SatisfiesZFCAxiom M .replacement)
    (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    M.toSubstructure ⊨ zfcReplacementSentence k φ := by
  rw [realize_zfcReplacementSentence_iff]
  intro p a huniq
  let σ : Fin (k + 3) → Language.setTheory.Term (Fin (k + 3) ⊕ Fin 0) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun i : Fin k ↦ Term.var (.inl i.succ.succ.succ))
      (Term.var (.inl (0 : Fin (k + 1)).succ.succ))) (Term.var (.inl (0 : Fin (k + 3)))))
      (Term.var (.inl (0 : Fin (k + 2)).succ))
  let φ' : Language.setTheory.Formula (Fin (k + 3)) := substBoundL (liftEmptyBFL φ) σ
  have hreal : ∀ x y : M.toSubstructure,
      φ'.Realize (Fin.cons x (Fin.cons y (Fin.cons a p))) ↔
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) := fun x y ↦ by
    simp only [φ', Formula.Realize, realize_substBoundL, realize_liftEmptyBFL]
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))
    refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_
      (fun r ↦ Fin.lastCases ?_ (fun q ↦ ?_) r) j) i
    · simp [σ]
    · simp [σ]
    · simp only [σ, Fin.snoc_last, Fin.snoc_castSucc, Term.realize_var, Sum.elim_inl]
      rfl
    · simp [σ, Fin.snoc_castSucc]
  obtain ⟨b, hb⟩ := hrep (k + 1) φ' a (Fin.cons a p) fun x hx y₁ y₂ h1 h2 ↦
    huniq x hx y₁ y₂ ((hreal x y₁).1 h1) ((hreal x y₂).1 h2)
  refine ⟨b, fun y ↦ (hb y).trans (exists_congr fun x ↦
    and_congr Iff.rfl (hreal x y))⟩

private lemma sep_satisfies_of_zfcTheory {M : ZFSet.{u}}
    (hsep : ∀ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
      M.toSubstructure ⊨ zfcSeparationSentence k φ) :
    SatisfiesZFCAxiom M .separation := by
  intro n φ a p
  let g : Fin (n + 1) → Empty ⊕ Fin (n + 2) :=
    Fin.cases (Sum.inr (Fin.last (n + 1))) (fun i ↦ Sum.inr i.castSucc.castSucc)
  let φ' : Language.setTheory.BoundedFormula Empty (n + 2) := BoundedFormula.relabel g φ
  obtain ⟨b, hb⟩ := (realize_zfcSeparationSentence_iff M.toSubstructure n φ').1 (hsep n φ') p a
  refine ⟨b, fun z ↦ (hb z).trans (and_congr Iff.rfl ?_)⟩
  simp only [φ', BoundedFormula.realize_relabel, Formula.Realize]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext fun i ↦ ?_)
    (Subsingleton.elim _ _))
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [g, Fin.castAdd_zero, Fin.cast_refl, id_eq, Function.comp_apply, Fin.cases_zero,
      Sum.elim_inr, Fin.snoc_last, Fin.cons_zero]
  · simp only [g, Fin.castAdd_zero, Fin.cast_refl, id_eq, Function.comp_apply, Fin.cases_succ,
      Sum.elim_inr, Fin.snoc_castSucc, Fin.cons_succ]

private lemma rep_satisfies_of_zfcTheory {M : ZFSet.{u}}
    (hrep : ∀ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)),
      M.toSubstructure ⊨ zfcReplacementSentence k φ) :
    SatisfiesZFCAxiom M .replacement := by
  intro n φ a p huniq
  let g : Fin (n + 2) → Empty ⊕ Fin (n + 3) :=
    Fin.cases (Sum.inr (Fin.last (n + 1)).castSucc)
      (Fin.cases (Sum.inr (Fin.last (n + 2))) (fun i ↦ Sum.inr i.castSucc.castSucc.castSucc))
  let φ' : Language.setTheory.BoundedFormula Empty (n + 3) := BoundedFormula.relabel g φ
  have hreal : ∀ x y : M.toSubstructure,
      φ'.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) ↔
        φ.Realize (Fin.cons x (Fin.cons y p)) := fun x y ↦ by
    simp only [φ', BoundedFormula.realize_relabel, Formula.Realize]
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext fun i ↦ ?_)
      (Subsingleton.elim _ _))
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun r ↦ ?_) j) i
    · simp only [g, Fin.castAdd_zero, Fin.cast_refl, id_eq, Function.comp_apply, Fin.cases_zero,
        Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero]
    · simp only [g, Fin.castAdd_zero, Fin.cast_refl, id_eq, Function.comp_apply, Fin.cases_succ,
        Fin.cases_zero, Sum.elim_inr, Fin.snoc_last, Fin.cons_succ, Fin.cons_zero]
    · simp only [g, Fin.castAdd_zero, Fin.cast_refl, id_eq, Function.comp_apply, Fin.cases_succ,
        Sum.elim_inr, Fin.snoc_castSucc, Fin.cons_succ]
  obtain ⟨b, hb⟩ := (realize_zfcReplacementSentence_iff M.toSubstructure n φ').1
    (hrep n φ') p a fun x hx y₁ y₂ h1 h2 ↦
      huniq x hx y₁ y₂ ((hreal x y₁).1 h1) ((hreal x y₂).1 h2)
  exact ⟨b, fun y ↦ (hb y).trans (exists_congr fun x ↦ and_congr Iff.rfl (hreal x y))⟩

/-- Semantic equivalence on sets `M : ZFSet.{u}`: `M.SatisfiesZFC` holds if and only if
`M.toSubstructure` models the first-order theory `FirstOrder.SetTheory.ZFC.zfcTheory`. -/
theorem satisfiesZFC_iff_models_zfcTheory (M : ZFSet.{u}) :
    M.SatisfiesZFC ↔ M.toSubstructure ⊨ FirstOrder.SetTheory.ZFC.zfcTheory := by
  simp only [satisfiesZFC_iff, Theory.model_iff, mem_zfcTheory_iff]
  constructor
  · intro h ax hax
    rcases hax with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, φ, rfl⟩ | ⟨k, φ, rfl⟩
    · rw [realize_zfcExtensionality_iff]
      intro x y hxy
      exact Subtype.ext (h .extensionality x.val x.property y.val y.property fun z hz ↦ hxy ⟨z, hz⟩)
    · rw [realize_zfcEmptySet_iff]
      obtain ⟨I, hIM, ⟨e, heM, _, he⟩, _⟩ := h .infinity
      exact ⟨⟨e, heM⟩, fun y ↦ he y.val y.property⟩
    · rw [realize_zfcPairing_iff]
      intro x y
      obtain ⟨p, hpM, hp⟩ := h .pairing x.val x.property y.val y.property
      exact ⟨⟨p, hpM⟩, fun z ↦
        (hp z.val z.property).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩
    · rw [realize_zfcUnion_iff]
      intro x
      obtain ⟨u, huM, hu⟩ := h .union x.val x.property
      exact ⟨⟨u, huM⟩, fun z ↦ (hu z.val z.property).trans
        ⟨fun ⟨y, hyM, hyx, hzy⟩ ↦ ⟨⟨y, hyM⟩, hyx, hzy⟩, fun ⟨y, hyx, hzy⟩ ↦ ⟨y.val, y.property,
            hyx, hzy⟩⟩⟩
    · rw [realize_zfcFoundation_iff]
      intro x ⟨y₀, hy₀⟩
      obtain ⟨y, hyM, hyx, hymin⟩ := h .foundation x.val x.property ⟨y₀.val, y₀.property, hy₀⟩
      exact ⟨⟨y, hyM⟩, hyx, fun z ↦ hymin z.val z.property⟩
    · rw [realize_zfcPowerset_iff]
      intro x
      obtain ⟨p, hpM, hp⟩ := h .powerset x.val x.property
      exact ⟨⟨p, hpM⟩, fun z ↦ (hp z.val z.property).trans
        ⟨fun hsub w ↦ hsub w.val w.property, fun hsub w hw ↦ hsub ⟨w, hw⟩⟩⟩
    · rw [realize_zfcInfinity_iff]
      obtain ⟨I, hIM, ⟨e, heM, heI, heEmpty⟩, hstep⟩ := h .infinity
      refine ⟨⟨I, hIM⟩, ⟨⟨e, heM⟩, heI, fun z ↦ heEmpty z.val z.property⟩, fun x hx ↦ ?_⟩
      obtain ⟨s, hsM, hsI, hs⟩ := hstep x.val x.property hx
      exact ⟨⟨s, hsM⟩, hsI, fun z ↦
        (hs z.val z.property).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
    · rw [realize_zfcChoice_iff]
      intro x hx
      obtain ⟨f, hfM, h1, h2, h3⟩ := h .choice x.val x.property fun y hyM hyx ↦
        let ⟨z, hzy⟩ := hx ⟨y, hyM⟩ hyx; ⟨z.val, z.property, hzy⟩
      refine ⟨⟨f, hfM⟩, fun p hp ↦ ?_, fun y hy ↦ ?_, fun y z₁ z₂ p₁ p₂ hp₁ hp₂ h1' h2' ↦ ?_⟩
      · obtain ⟨y, hyM, hyx, z, hzM, hzy, hpair⟩ := h1 p.val p.property hp
        exact ⟨⟨y, hyM⟩, hyx, ⟨z, hzM⟩, hzy,
          (relKuratowskiPair_iff_realize_zfcPairFormula ⟨y, hyM⟩ ⟨z, hzM⟩ p).1 hpair⟩
      · obtain ⟨z, hzM, hzy, p, hpM, hpf, hpair⟩ := h2 y.val y.property hy
        exact ⟨⟨z, hzM⟩, hzy, ⟨p, hpM⟩, hpf,
          (relKuratowskiPair_iff_realize_zfcPairFormula y ⟨z, hzM⟩ ⟨p, hpM⟩).1 hpair⟩
      · exact Subtype.ext (h3 y.val y.property z₁.val z₁.property z₂.val z₂.property p₁.val
          p₁.property p₂.val p₂.property hp₁ hp₂
          ((relKuratowskiPair_iff_realize_zfcPairFormula y z₁ p₁).2 h1')
          ((relKuratowskiPair_iff_realize_zfcPairFormula y z₂ p₂).2 h2'))
    · exact sep_formula_of_bounded (h .separation) φ
    · exact rep_formula_of_bounded (h .replacement) k φ
  · intro h ax
    cases ax with
    | extensionality =>
      intro x hx y hy hxy
      exact congrArg Subtype.val ((realize_zfcExtensionality_iff _).1
        (h _ (Or.inl (Or.inl rfl))) ⟨x, hx⟩ ⟨y, hy⟩ fun z ↦ hxy z.val z.property)
    | foundation =>
      intro x hx ⟨y₀, hy₀M, hy₀⟩
      obtain ⟨y, hyx, hymin⟩ := (realize_zfcFoundation_iff _).1
        (h _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) ⟨x, hx⟩ ⟨⟨y₀, hy₀M⟩, hy₀⟩
      exact ⟨y.val, y.property, hyx, fun z hzM ↦ hymin ⟨z, hzM⟩⟩
    | pairing =>
      intro x hx y hy
      obtain ⟨p, hp⟩ := (realize_zfcPairing_iff _).1
        (h _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))) ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨p.val, p.property, fun z hzM ↦
        (hp ⟨z, hzM⟩).trans (or_congr Subtype.ext_iff Subtype.ext_iff)⟩
    | union =>
      intro x hx
      obtain ⟨u, hu⟩ := (realize_zfcUnion_iff _).1
        (h _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) ⟨x, hx⟩
      exact ⟨u.val, u.property, fun z hzM ↦ (hu ⟨z, hzM⟩).trans
        ⟨fun ⟨y, hyx, hzy⟩ ↦ ⟨y.val, y.property, hyx, hzy⟩, fun ⟨y, hyM, hyx, hzy⟩ ↦ ⟨⟨y, hyM⟩,
            hyx, hzy⟩⟩⟩
    | powerset =>
      intro x hx
      obtain ⟨p, hp⟩ := (realize_zfcPowerset_iff _).1
        (h _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) ⟨x, hx⟩
      exact ⟨p.val, p.property, fun z hzM ↦ (hp ⟨z, hzM⟩).trans
        ⟨fun hsub w hw ↦ hsub ⟨w, hw⟩, fun hsub w ↦ hsub w.val w.property⟩⟩
    | infinity =>
      obtain ⟨I, ⟨e, heI, he⟩, hstep⟩ := (realize_zfcInfinity_iff _).1
        (h _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      refine ⟨I.val, I.property, ⟨e.val, e.property, heI, fun z hzM ↦ he ⟨z, hzM⟩⟩, fun x hxM hxI
          ↦ ?_⟩
      obtain ⟨s, hsI, hs⟩ := hstep ⟨x, hxM⟩ hxI
      exact ⟨s.val, s.property, hsI, fun z hzM ↦ (hs ⟨z, hzM⟩).trans
          (or_congr Iff.rfl Subtype.ext_iff)⟩
    | separation =>
      exact sep_satisfies_of_zfcTheory fun k φ ↦ h _ (Or.inr (Or.inl ⟨k, φ, rfl⟩))
    | replacement =>
      exact rep_satisfies_of_zfcTheory fun k φ ↦ h _ (Or.inr (Or.inr ⟨k, φ, rfl⟩))
    | choice =>
      intro x hx hne
      obtain ⟨f, h1, h2, h3⟩ := (realize_zfcChoice_iff _).1
        (h _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
        ⟨x, hx⟩ fun y hy ↦ let ⟨z, hzM, hzy⟩ := hne y.val y.property hy; ⟨⟨z, hzM⟩, hzy⟩
      refine ⟨f.val, f.property, fun p hpM hpf ↦ ?_, fun y hyM hyx ↦ ?_,
        fun y hyM z₁ hz₁M z₂ hz₂M p₁ hp₁M p₂ hp₂M hp₁f hp₂f h1' h2' ↦ ?_⟩
      · obtain ⟨y, hyx, z, hzy, hp⟩ := h1 ⟨p, hpM⟩ hpf
        exact ⟨y.val, y.property, hyx, z.val, z.property, hzy,
          (relKuratowskiPair_iff_realize_zfcPairFormula y z ⟨p, hpM⟩).2 hp⟩
      · obtain ⟨z, hzy, p, hpf, hp⟩ := h2 ⟨y, hyM⟩ hyx
        exact ⟨z.val, z.property, hzy, p.val, p.property, hpf,
          (relKuratowskiPair_iff_realize_zfcPairFormula ⟨y, hyM⟩ z p).2 hp⟩
      · exact congrArg Subtype.val (h3 ⟨y, hyM⟩ ⟨z₁, hz₁M⟩ ⟨z₂, hz₂M⟩ ⟨p₁, hp₁M⟩ ⟨p₂, hp₂M⟩
          hp₁f hp₂f
          ((relKuratowskiPair_iff_realize_zfcPairFormula ⟨y, hyM⟩ ⟨z₁, hz₁M⟩ ⟨p₁, hp₁M⟩).1 h1')
          ((relKuratowskiPair_iff_realize_zfcPairFormula ⟨y, hyM⟩ ⟨z₂, hz₂M⟩ ⟨p₂, hp₂M⟩).1 h2'))

/-- Uncountable Grothendieck universes (`ZFSet.omega ∈ U`) model
`FirstOrder.SetTheory.ZFC.zfcTheory` as induced `Language.setTheory`-substructures. -/
theorem models_zfcTheory_of_isGrothendieckUniverse {U : ZFSet.{u}}
    [ZFSet.IsGrothendieckUniverse U] (hω : ZFSet.omega.{u} ∈ U) :
    U.toSubstructure ⊨ FirstOrder.SetTheory.ZFC.zfcTheory :=
  (satisfiesZFC_iff_models_zfcTheory U).1
    (ZFSet.satisfiesZFC_of_isGrothendieckUniverse_of_omega_mem hω)

/-- Unconditionally in `ZFSet.{u + 1}`, the universe-lifted stage `V_ (Ordinal.univ.{u, u + 1})`
models `FirstOrder.SetTheory.ZFC.zfcTheory`. -/
theorem vonNeumann_univ_models_zfcTheory :
    (ZFSet.vonNeumann Ordinal.univ.{u, u + 1}).toSubstructure ⊨
      FirstOrder.SetTheory.ZFC.zfcTheory :=
  models_zfcTheory_of_isGrothendieckUniverse ZFSet.omega_mem_vonNeumann_univ

/-- Every Grothendieck universe models the full first-order Collection schema
`FirstOrder.SetTheory.ZFC.zfcCollectionSentence`. -/
theorem models_zfcCollectionSentence_of_isGrothendieckUniverse {U : ZFSet.{u}}
    [ZFSet.IsGrothendieckUniverse U] (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    U.toSubstructure ⊨ FirstOrder.SetTheory.ZFC.zfcCollectionSentence k φ := by
  classical
  rw [realize_zfcCollectionSentence_iff]; intro p a hcol
  let P (x : ZFSet.{u}) : Prop := ∃ hx : x ∈ U, ∃ y : U.toSubstructure,
    φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) ⟨x, hx⟩) y)
  let g : ZFSet.{u} → ZFSet.{u} := fun x ↦ if h : P x then (Classical.choose h.2).val else ∅
  let b : ZFSet.{u} := @ZFSet.image g (Classical.allZFSetDefinable _) a.val
  have hbU : b ∈ U := by
    refine @ZFSet.IsGrothendieckUniverse.image_mem U _ g
        (Classical.allZFSetDefinable _) a.val a.property
      fun x hxa ↦ ?_
    have hxU : x ∈ U := ZFSet.IsGrothendieckUniverse.isTransitive.mem_trans hxa a.property
    obtain ⟨y, hy⟩ := hcol ⟨x, hxU⟩ hxa; have hPx : P x := ⟨hxU, y, hy⟩
    simp only [g, hPx, ↓reduceDIte]; exact (Classical.choose hPx.2).property
  refine ⟨⟨b, hbU⟩, fun x hxa ↦ ?_⟩
  obtain ⟨y, hy⟩ := hcol x hxa; have hPx : P x.val := ⟨x.property, y, hy⟩
  refine ⟨Classical.choose hPx.2, ?_, Classical.choose_spec hPx.2⟩
  simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, b,
    @ZFSet.mem_image g (Classical.allZFSetDefinable _)]
  exact ⟨x.val, hxa, by simp only [g, hPx, ↓reduceDIte]⟩

/-- Sharpness negative witness: $V_\omega$ fails `zfcInfinity`. -/
theorem not_models_zfcInfinity_vonNeumann_omega0 :
    ¬ ((V_ Ordinal.omega0.{u}).toSubstructure ⊨ FirstOrder.SetTheory.ZFC.zfcInfinity) := by
  intro hinf
  rw [realize_zfcInfinity_iff] at hinf
  rcases hinf with ⟨I, ⟨e, heI, he⟩, hstep⟩
  refine ZFSet.not_satisfiesZFCAxiom_vonNeumann_omega0_infinity.{u} ?_
  simp only [relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one] at heI he hstep
  refine ⟨I.val, I.property, ⟨e.val, e.property, heI, fun z hz hze ↦ he ⟨z, hz⟩ hze⟩, fun x hx hxI
      ↦ ?_⟩
  obtain ⟨s, hsI, hs⟩ := hstep ⟨x, hx⟩ hxI
  exact ⟨s.val, s.property, hsI, fun z hz ↦ by simpa only [Subtype.ext_iff] using hs ⟨z, hz⟩⟩

/-- Sharpness negative witness: $V_\omega$ fails `zfcTheory`. -/
theorem not_models_zfcTheory_vonNeumann_omega0 :
    ¬ ((V_ Ordinal.omega0.{u}).toSubstructure ⊨ FirstOrder.SetTheory.ZFC.zfcTheory) := fun h ↦
  not_satisfiesZ_vonNeumann_omega0 ((satisfiesZFC_iff_models_zfcTheory _).2 h).satisfiesZ

/-- Sharpness negative witness: $V_{\omega + \omega}$ models $\mathrm{ZC}$ but fails
`zfcTheory`. -/
theorem not_models_zfcTheory_vonNeumann_omega0_add_omega0 :
    ¬ ((V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})).toSubstructure ⊨
      FirstOrder.SetTheory.ZFC.zfcTheory) := fun h ↦
  satisfiesZC_and_not_satisfiesZFC_vonNeumann_omega0_add_omega0.2
    ((satisfiesZFC_iff_models_zfcTheory _).2 h)

end ZFSet

/-! ### 3. Inner Models of $\mathsf{ZFC}$ and Gödel's Constructible Universe $L$ -/

namespace ZFClass

open FirstOrder FirstOrder.Language FirstOrder.SetTheory FirstOrder.SetTheory.ZFC BoundedFormula

private lemma realize_zfcPairFormula_classSubstructure_iff {M : ZFClass.{u}}
    (htr : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    (y z p : ZFSet.classSubstructure (M : Set ZFSet.{u})) :
    zfcPairFormula.Realize Empty.elim ![y, z, p] ↔ p.val = ZFSet.pair y.val z.val := by
  rw [realize_zfcPairFormula_iff]
  simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Subtype.ext_iff]
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hs_eq : s.val = ({y.val} : ZFSet.{u}) := ZFSet.ext fun w ↦ by
      rw [ZFSet.mem_singleton]
      exact ⟨fun hw ↦ (hs ⟨w, htr.mem_of_mem s.property hw⟩).1 hw, fun hwy ↦ hwy ▸ (hs y).2 rfl⟩
    have ht_eq : t.val = ({y.val, z.val} : ZFSet.{u}) := ZFSet.ext fun w ↦ by
      rw [ZFSet.mem_pair]
      exact ⟨fun hw ↦ (ht ⟨w, htr.mem_of_mem t.property hw⟩).1 hw, fun h ↦
        h.elim (fun hwy ↦ hwy ▸ (ht y).2 (Or.inl rfl)) (fun hwz ↦ hwz ▸ (ht z).2 (Or.inr rfl))⟩
    exact ZFSet.ext fun w ↦ by
      rw [ZFSet.pair, ZFSet.mem_pair, ← hs_eq, ← ht_eq]
      exact ⟨fun hw ↦ (hp ⟨w, htr.mem_of_mem p.property hw⟩).1 hw, fun h ↦
        h.elim (fun hws ↦ hws ▸ (hp s).2 (Or.inl rfl)) (fun hwt ↦ hwt ▸ (hp t).2 (Or.inr rfl))⟩
  · intro hp_eq
    refine ⟨⟨{y.val}, hrud.singleton_mem y.property⟩, ⟨{y.val, z.val}, hrud.upair_mem y.property
        z.property⟩,
      fun w ↦ ZFSet.mem_singleton, fun w ↦ ZFSet.mem_pair, fun w ↦ ?_⟩
    rw [hp_eq, ZFSet.pair, ZFSet.mem_pair]

private def substSetToClass {M : ZFClass.{u}} {n m : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty n)
    (σ : Fin n → Language.set.Term (M ⊕ Fin m)) :
    Language.set.BoundedFormula M m :=
  FirstOrder.SetTheory.substBoundL
    (FirstOrder.SetTheory.liftEmptyBFL (setTheoryToSet.onBoundedFormula φ)) σ

private lemma realize_substSetToClass {M : ZFClass.{u}} {n m : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty n)
    (σ : Fin n → Language.set.Term (M ⊕ Fin m)) (xs : Fin m → M) :
    (substSetToClass φ σ).Realize id xs ↔
      φ.Realize Empty.elim (fun i ↦
        (⟨((σ i).realize (Sum.elim id xs)).val, ((σ i).realize (Sum.elim id xs)).property⟩ :
          ZFSet.classSubstructure (M : Set ZFSet.{u}))) := by
  simp only [substSetToClass, FirstOrder.SetTheory.realize_substBoundL,
    FirstOrder.SetTheory.realize_liftEmptyBFL]
  have h := (realize_onBoundedFormula_setTheoryToSet_classSubstructure M φ Empty.elim
    (fun i ↦ (σ i).realize (Sum.elim id xs))).symm
  convert h using 2

/-- Every inner model of $\mathsf{ZFC}$ (`M.IsInnerModelZFC`) satisfies `zfcTheory` as an
induced substructure `ZFSet.classSubstructure (M : Set ZFSet.{u})`. -/
theorem IsInnerModelZFC.models_zfcTheory {M : ZFClass.{u}} (hM : M.IsInnerModelZFC) :
    ZFSet.classSubstructure (M : Set ZFSet.{u}) ⊨ FirstOrder.SetTheory.ZFC.zfcTheory := by
  have htr := hM.isInnerModel.isTransitiveClass
  have hrud := hM.isInnerModel.isRudimentaryClosed
  have hcomp := hM.isInnerModel.satisfiesComprehension
  rw [Theory.model_iff]
  intro ax hax
  rw [mem_zfcTheory_iff] at hax
  rcases hax with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, φ, rfl⟩ | ⟨k, φ, rfl⟩
  · rw [realize_zfcExtensionality_iff]
    intro x y hxy
    exact Subtype.ext (ZFSet.ext fun z ↦ ⟨fun hzx ↦ (hxy ⟨z, htr.mem_of_mem x.property hzx⟩).1 hzx,
      fun hzy ↦ (hxy ⟨z, htr.mem_of_mem y.property hzy⟩).2 hzy⟩)
  · rw [realize_zfcEmptySet_iff]
    exact ⟨⟨∅, hrud.empty_mem⟩, fun y hy ↦ ZFSet.notMem_empty y.val hy⟩
  · rw [realize_zfcPairing_iff]
    intro x y
    refine ⟨⟨{x.val, y.val}, hrud.upair_mem x.property y.property⟩, fun z ↦ ?_⟩
    simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZFSet.mem_pair, Subtype.ext_iff]
  · rw [realize_zfcUnion_iff]
    intro x
    refine ⟨⟨x.val.sUnion, hrud.sUnion_mem x.property⟩, fun z ↦ ?_⟩
    simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZFSet.mem_sUnion]
    exact ⟨fun ⟨y, hyx, hzy⟩ ↦ ⟨⟨y, htr.mem_of_mem x.property hyx⟩, hyx, hzy⟩,
      fun ⟨y, hyx, hzy⟩ ↦ ⟨y.val, hyx, hzy⟩⟩
  · rw [realize_zfcFoundation_iff]
    intro x ⟨y₀, hy₀⟩
    rw [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one] at hy₀
    obtain ⟨y, hyx, hymin⟩ := ZFSet.mem_wf.has_min {z : ZFSet.{u} | z ∈ x.val} ⟨y₀.val, hy₀⟩
    refine ⟨⟨y, htr.mem_of_mem x.property hyx⟩, hyx, fun z hzy hzx ↦ ?_⟩
    rw [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one] at hzy hzx
    exact hymin z hzx hzy
  · rw [realize_zfcPowerset_iff]
    intro x
    refine ⟨⟨x.val.powerset.sep
        (· ∈ M), hM.isInnerModel.satisfiesPowerset x.val x.property⟩, fun z ↦ ?_⟩
    simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZFSet.mem_sep, ZFSet.mem_powerset]
    exact ⟨fun hsub w hwz ↦ hsub.1 hwz,
      fun hsub ↦ ⟨fun w hwz ↦ hsub ⟨w, htr.mem_of_mem z.property hwz⟩ hwz, z.property⟩⟩
  · rw [realize_zfcInfinity_iff]
    refine ⟨⟨ZFSet.omega, hrud.omega_mem⟩, ⟨⟨∅, hrud.empty_mem⟩, ZFSet.omega_zero,
      fun z hz ↦ ZFSet.notMem_empty z.val hz⟩, fun x hx ↦ ?_⟩
    refine ⟨⟨insert x.val x.val, hrud.succ_mem x.property⟩, ZFSet.omega_succ hx, fun z ↦ ?_⟩
    simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZFSet.mem_insert_iff, Subtype.ext_iff, or_comm]
  · rw [realize_zfcChoice_iff]
    intro x hx
    have h0 : (∅ : ZFSet.{u}) ∉ x.val := fun h0x ↦
      let ⟨z, hz⟩ := hx ⟨∅, htr.mem_of_mem x.property h0x⟩ h0x; ZFSet.notMem_empty z.val hz
    obtain ⟨c, hcM, hcFunc, hcSub⟩ := hM.satisfiesChoice x.val x.property h0
    refine ⟨⟨c, hcM⟩, fun p hp ↦ ?_, fun y hy ↦ ?_, fun y z₁ z₂ p₁ p₂ hp₁ hp₂ h1' h2' ↦ ?_⟩
    · rw [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
      obtain ⟨y, hyx, z, _, hpeq⟩ := ZFSet.mem_prod.mp (hcFunc.1 hp)
      have hyM : y ∈ M := htr.mem_of_mem x.property hyx
      have hzy : z ∈ y := hcSub y hyx z (hpeq ▸ hp)
      have hzM : z ∈ M := htr.mem_of_mem hyM hzy
      exact ⟨⟨y, hyM⟩, hyx, ⟨z, hzM⟩, hzy,
        (realize_zfcPairFormula_classSubstructure_iff htr hrud ⟨y, hyM⟩ ⟨z, hzM⟩ p).2 hpeq⟩
    · rw [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one] at hy
      obtain ⟨z, hpz, _⟩ := hcFunc.2 y.val hy
      have hzy : z ∈ y.val := hcSub y.val hy z hpz
      have hzM : z ∈ M := htr.mem_of_mem y.property hzy
      have hpM : ZFSet.pair y.val z ∈ M := htr.mem_of_mem hcM hpz
      exact ⟨⟨z, hzM⟩, hzy, ⟨ZFSet.pair y.val z, hpM⟩, hpz,
        (realize_zfcPairFormula_classSubstructure_iff htr hrud y ⟨z, hzM⟩
          ⟨ZFSet.pair y.val z, hpM⟩).2 rfl⟩
    · rw [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one] at hp₁ hp₂
      have hp₁_eq := (realize_zfcPairFormula_classSubstructure_iff htr hrud y z₁ p₁).1 h1'
      have hp₂_eq := (realize_zfcPairFormula_classSubstructure_iff htr hrud y z₂ p₂).1 h2'
      have hyx : y.val ∈ x.val := (ZFSet.pair_mem_prod.mp (hcFunc.1 (hp₁_eq ▸ hp₁))).1
      exact Subtype.ext ((hcFunc.2 y.val hyx).unique (hp₁_eq ▸ hp₁) (hp₂_eq ▸ hp₂))
  · rw [realize_zfcSeparationSentence_iff]
    intro p a
    let σ : Fin (k + 2) → Language.set.Term (M ⊕ Fin 1) :=
      Fin.snoc (Fin.snoc (fun i : Fin k ↦ Term.var (.inl ⟨(p i).val, (p i).property⟩))
        (Term.var (.inl ⟨a.val, a.property⟩))) (Term.var (.inr 0))
    let ψ := substSetToClass φ σ
    have hψ : ∀ z : ZFSet.classSubstructure (M : Set ZFSet.{u}),
        ψ.Realize id ![⟨z.val, z.property⟩] ↔ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) z) := by
      intro z
      refine (realize_substSetToClass φ σ ![⟨z.val, z.property⟩]).trans (iff_of_eq (congrArg _ ?_))
      ext i
      refine Fin.lastCases (by simp [σ]) (fun j ↦ Fin.lastCases (by simp [σ]) (fun r ↦ ?_) j) i
      simp [σ, Fin.snoc_castSucc]
    refine ⟨⟨_, hcomp.sep_boundedFormula_mem a.property ψ⟩, fun z ↦ ?_⟩
    simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZFSet.mem_sep]
    exact ⟨fun ⟨hza, _, hzψ⟩ ↦ ⟨hza, (hψ z).1 hzψ⟩, fun ⟨hza, hzφ⟩ ↦ ⟨hza, z.property,
        (hψ z).2 hzφ⟩⟩
  · rw [realize_zfcReplacementSentence_iff]
    intro p a huniq
    let σ : Fin (k + 3) → Language.set.Term (M ⊕ Fin 2) :=
      Fin.snoc (Fin.snoc (Fin.snoc (fun i : Fin k ↦ Term.var (.inl ⟨(p i).val, (p i).property⟩))
        (Term.var (.inl ⟨a.val, a.property⟩))) (Term.var (.inr 0))) (Term.var (.inr 1))
    let ψ₂ := substSetToClass φ σ
    have hψ₂ : ∀ x y : ZFSet.classSubstructure (M : Set ZFSet.{u}),
        ψ₂.Realize id ![⟨x.val, x.property⟩, ⟨y.val, y.property⟩] ↔
          φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) := by
      intro x y
      refine (realize_substSetToClass φ σ ![⟨x.val, x.property⟩, ⟨y.val, y.property⟩]).trans
        (iff_of_eq (congrArg _ ?_))
      ext i
      refine Fin.lastCases (by simp [σ]) (fun j ↦ Fin.lastCases (by simp [σ])
        (fun r ↦ Fin.lastCases (by simp [σ]) (fun q ↦ ?_) r) j) i
      simp [σ, Fin.snoc_castSucc]
    let a' : ZFSet.{u} := a.val.sep (fun z ↦ ∃ hz : z ∈ M, ψ₂.ex.Realize id ![⟨z, hz⟩])
    have ha'M : a' ∈ M := hcomp.sep_boundedFormula_mem a.property ψ₂.ex
    have hdom : ∀ x : M, x.val ∈ a' → ∃! y : M, ψ₂.Realize id ![x, y] := by
      intro x hx
      obtain ⟨hxa, _, hex⟩ := ZFSet.mem_sep.mp hx
      rw [BoundedFormula.realize_ex] at hex
      obtain ⟨y, hy⟩ := hex
      rw [show Fin.snoc ![x] y = ![x, y] from funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)] at hy
      refine ⟨y, hy, fun y' hy' ↦ ?_⟩
      exact Subtype.ext (congrArg Subtype.val
          (huniq ⟨x.val, x.property⟩ hxa ⟨y'.val, y'.property⟩ ⟨y.val, y.property⟩
        ((hψ₂ ⟨x.val, x.property⟩ ⟨y'.val, y'.property⟩).1 hy')
            ((hψ₂ ⟨x.val, x.property⟩ ⟨y.val, y.property⟩).1 hy)))
    obtain ⟨b, hbM, hb⟩ := satisfiesReplacement_iff_boundedFormula.mp
      hM.isInnerModel.satisfiesReplacement a' ha'M ψ₂ hdom
    refine ⟨⟨b, hbM⟩, fun y ↦ ?_⟩
    simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      hb y.val]
    constructor
    · rintro ⟨_, x, hxa', hxy⟩
      obtain ⟨hxa, _, _⟩ := ZFSet.mem_sep.mp hxa'
      exact ⟨⟨x.val, x.property⟩, hxa, (hψ₂ ⟨x.val, x.property⟩ y).1 hxy⟩
    · rintro ⟨x, hxa, hxy⟩
      have hxy' : ψ₂.Realize id ![⟨x.val, x.property⟩, ⟨y.val, y.property⟩] := (hψ₂ x y).2 hxy
      have hex : ψ₂.ex.Realize id ![(⟨x.val, x.property⟩ : M)] := by
        rw [BoundedFormula.realize_ex]
        refine ⟨(⟨y.val, y.property⟩ : M), ?_⟩
        convert hxy' using 2
        exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      exact ⟨y.property, ⟨x.val, x.property⟩, ZFSet.mem_sep.mpr ⟨hxa, x.property, hex⟩, hxy'⟩

end ZFClass

namespace ZFSet

open FirstOrder FirstOrder.Language FirstOrder.SetTheory FirstOrder.SetTheory.ZFC

private lemma realize_phiGlobalWL_classSubstructure_iff
    (x y : ZFSet.classSubstructure (ZFSet.constructibleClass.{u} : Set ZFSet.{u})) :
    (setToSetTheory.onBoundedFormula ZFSet.phiGlobalWL.{u}).Realize Empty.elim ![x, y] ↔
      ZFSet.phiGlobalWL.{u}.Realize Empty.elim
        ![(⟨x.val, x.property⟩ : ZFSet.constructibleClass.{u}), ⟨y.val, y.property⟩] := by
  have h := realize_onBoundedFormula_setToSetTheory_classSubstructure
    ZFSet.constructibleClass.{u} ZFSet.phiGlobalWL.{u} Empty.elim
    ![(⟨x.val, x.property⟩ : ZFSet.constructibleClass.{u}), ⟨y.val, y.property⟩]
  convert h using 2
  exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

private lemma isWellOrder_phiGlobalWL_classSubstructure :
    IsWellOrder (ZFSet.classSubstructure (ZFSet.constructibleClass.{u} : Set ZFSet.{u}))
      (fun x y ↦
        (setToSetTheory.onBoundedFormula ZFSet.phiGlobalWL.{u}).Realize Empty.elim ![x, y]) := by
  let f : ZFSet.classSubstructure (ZFSet.constructibleClass.{u} : Set ZFSet.{u}) →
      ZFSet.constructibleClass.{u} := fun x ↦ ⟨x.val, x.property⟩
  have hfinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)
  have hwo := ZFSet.isWellOrder_phiGlobalWL_constructibleClass.{u}
  refine @IsWellOrder.mk _ _ ⟨fun x y hxy hyx ↦ ?_⟩
    (Subrelation.wf (fun {a b} h ↦ (realize_phiGlobalWL_classSubstructure_iff a b).1 h)
      (InvImage.wf f hwo.wf))
  exact hfinj (hwo.trichotomous (f x) (f y)
    (fun h ↦ hxy ((realize_phiGlobalWL_classSubstructure_iff x y).2 h))
    (fun h ↦ hyx ((realize_phiGlobalWL_classSubstructure_iff y x).2 h)))

/-- Gödel's constructible universe $L$ (`ZFSet.constructibleClass`) models `zfcTheory`. -/
theorem constructibleClass_models_zfcTheory :
    ZFSet.classSubstructure (ZFSet.constructibleClass.{u} : Set ZFSet.{u}) ⊨
      FirstOrder.SetTheory.ZFC.zfcTheory :=
  ZFSet.isInnerModelZFC_constructibleClass_aux.models_zfcTheory

/-- Gödel's constructible universe $L$ models the full first-order well-ordering schema
`wellOrderTheory` for the translated parameter-free global well-order formula
`setToSetTheory.onBoundedFormula phiGlobalWL.{u}`. -/
theorem constructibleClass_models_wellOrder_schema :
    ZFSet.classSubstructure (ZFSet.constructibleClass.{u} : Set ZFSet.{u}) ⊨
      FirstOrder.SetTheory.wellOrderTheory
        (FirstOrder.SetTheory.setToSetTheory.onBoundedFormula ZFSet.phiGlobalWL.{u}) := by
  let r := FirstOrder.SetTheory.setToSetTheory.onBoundedFormula ZFSet.phiGlobalWL.{u}
  have hwo : IsWellOrder
      (ZFSet.classSubstructure (ZFSet.constructibleClass.{u} : Set ZFSet.{u}))
      (fun x y ↦ r.Realize Empty.elim ![x, y]) := isWellOrder_phiGlobalWL_classSubstructure.{u}
  change ZFSet.classSubstructure (ZFSet.constructibleClass.{u} : Set ZFSet.{u}) ⊨
    FirstOrder.SetTheory.wellOrderTheory r
  rw [realize_wellOrderTheory_iff]
  refine ⟨(realize_strictLinearOrderSentence_iff _ r).2
    ⟨fun x ↦ Std.Irrefl.irrefl (r := fun a b ↦ r.Realize Empty.elim ![a, b]) x,
     fun x y z ↦ IsTrans.trans (r := fun a b ↦ r.Realize Empty.elim ![a, b]) x y z,
     fun x y ↦ ?_⟩, fun k ψ ↦ (realize_wellOrderLeastSentence_iff _ k r ψ).2 fun p ⟨x, hx⟩ ↦ ?_⟩
  · by_cases hxy : r.Realize Empty.elim ![x, y]
    · exact Or.inl hxy
    · by_cases hyx : r.Realize Empty.elim ![y, x]
      · exact Or.inr (Or.inr hyx)
      · exact Or.inr (Or.inl (hwo.trichotomous x y hxy hyx))
  · exact hwo.wf.has_min {y | ψ.Realize Empty.elim (Fin.snoc p y)} ⟨x, hx⟩

/-- Gödel's constructible universe $L$ simultaneously models `zfcTheory` and `wellOrderTheory`
for the translated formula `setToSetTheory.onBoundedFormula ZFSet.phiGlobalWL.{u}`, which defines a
true `IsWellOrder` on `ZFSet.classSubstructure (ZFSet.constructibleClass.{u} : Set ZFSet.{u})`. -/
theorem constructibleClass_wellOrder_and_zfc :
    (ZFSet.classSubstructure (ZFSet.constructibleClass.{u} : Set ZFSet.{u}) ⊨
      FirstOrder.SetTheory.ZFC.zfcTheory ∪
        FirstOrder.SetTheory.wellOrderTheory
          (FirstOrder.SetTheory.setToSetTheory.onBoundedFormula ZFSet.phiGlobalWL.{u})) ∧
    IsWellOrder (ZFSet.classSubstructure (ZFSet.constructibleClass.{u} : Set ZFSet.{u}))
      (fun x y ↦
        (FirstOrder.SetTheory.setToSetTheory.onBoundedFormula ZFSet.phiGlobalWL.{u}).Realize
          Empty.elim ![x, y]) :=
  ⟨Theory.model_union_iff.2 ⟨constructibleClass_models_zfcTheory,
    constructibleClass_models_wellOrder_schema⟩, isWellOrder_phiGlobalWL_classSubstructure⟩

end ZFSet

/-! ### 4. Countable Models with Parameter-Free Well-Ordering and Satisfiability -/

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language ZFC

/-- Existence of a countable, nonempty `Language.setTheory`-structure in any universe `Type w`
modeling both `zfcTheory` and `wellOrderTheory r` for a parameter-free binary formula `r`. -/
theorem exists_countable_zfc_model_with_wellOrder :
    ∃ (M : Type w) (_ : Language.setTheory.Structure M)
      (r : Language.setTheory.BoundedFormula Empty 2),
      Countable M ∧ Nonempty M ∧ (M ⊨ zfcTheory) ∧ (M ⊨ wellOrderTheory r) := by
  let r : Language.setTheory.BoundedFormula Empty 2 :=
    setToSetTheory.onBoundedFormula ZFSet.phiGlobalWL.{0}
  let T : Language.setTheory.Theory := zfcTheory ∪ wellOrderTheory r
  let M₀ := ZFSet.classSubstructure (ZFSet.constructibleClass.{0} : Set ZFSet.{0})
  have hM₀_ne : Nonempty M₀ := ⟨⟨∅, ZFSet.empty_mem_constructibleClass⟩⟩
  have hM₀ : M₀ ⊨ T := ZFSet.constructibleClass_wellOrder_and_zfc.{0}.1
  have hT_count : (BoundedFormula.toOmega '' T).Countable := (Set.to_countable T).image _
  obtain ⟨N, _, hNcount, hNne, hNT⟩ := Theoryω.Model.exists_countable_model.{0, 0, 1, w}
    hT_count (Theoryω.model_image_toOmega_iff.2 hM₀)
  have hN_fo : N ⊨ T := Theoryω.model_image_toOmega_iff.1 hNT
  obtain ⟨hNzfc, hNwo⟩ := Theory.model_union_iff.1 hN_fo
  exact ⟨N, inferInstance, r, hNcount, hNne, hNzfc, hNwo⟩

namespace ZFC

/-- Consistency (satisfiability) of `FirstOrder.SetTheory.ZFC.zfcTheory`. -/
theorem zfcTheory_isSatisfiable : zfcTheory.IsSatisfiable := by
  obtain ⟨M, _, _, _, hMne, hMzfc, _⟩ := exists_countable_zfc_model_with_wellOrder.{0}
  exact Theory.Model.isSatisfiable M

/-- Syntactic consistency of `FirstOrder.SetTheory.ZFC.zfcTheory` (`¬ zfcTheory.Provable ⊥`). -/
theorem not_provable_bot_zfcTheory :
    ¬ zfcTheory.Provable (⊥ : Language.setTheory.Sentence) :=
  (Theory.isSatisfiable_iff_not_provable_bot zfcTheory).mp zfcTheory_isSatisfiable

end ZFC

end FirstOrder.SetTheory
