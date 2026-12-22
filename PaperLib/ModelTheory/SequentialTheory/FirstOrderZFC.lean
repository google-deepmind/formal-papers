module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.SequentialTheory.Hierarchy
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection
public import PaperLib.SetTheory.InnerModel.Defs

import Mathlib.Tactic.FinCases
import PaperLib.ModelTheory.Decidability.EffectiveProof
import TauCeti.Computability.RE
import TauCeti.ModelTheory.Semantics

/-!
# First-Order Language Equivalence and Axiomatization of $\mathsf{ZFC}$

This module establishes the canonical isomorphism between `FirstOrder.Language.set` and
`FirstOrder.Language.setTheory` ($\mathcal{L}_\in$) and develops
`FirstOrder.SetTheory.ZFC.zfcTheory`:

1. **Language equivalence (`Language.set` vs `Language.setTheory`)**: `setToSetTheory`,
   `setTheoryToSet`, `setEquivSetTheory`, `IsExpansionOn` compatibility, and realization transport
   across `ZFSet`, `ZFClass`, `ZFSet.classSubstructure`, and arbitrary structures.
2. **Formula combinators**: `setMemFormula`, `setBdAllMem`, `setBdExMem`, `setSubstBound`, and
   `zfcPairFormula` (Kuratowski ordered pair) with full realization characterizations.
3. **First-order $\mathsf{ZFC}$ axioms (`ZFC.zfcTheory`)**: `zfcExtensionality`, `zfcEmptySet`,
   `zfcPairing`, `zfcUnion`, `zfcFoundation`, `zfcPowerset`, `zfcInfinity`,
   `zfcSeparationSentence`, `zfcCollectionSentence`, `zfcReplacementSentence`, `zfcChoice`, and
   `zfcTheory`, realization equivalences, derived rules (`zfc_ext` through `zfc_mem_asym`), the
   finite nontrivial negative witness `exists_nontrivial_not_models_zfcTheory`, and recursive
   enumerability `zfcTheory_isRE`.

All theorems are proved using standard Lean axioms.

## References

* Tapani Hyttinen, Jouko Väänänen, *On highly equivalent non-isomorphic countable models of
  arithmetic and set theory*, arXiv:2208.13052 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula

section Helpers

private lemma fin_snoc_default1 {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma snoc_comp_remove1 {M : Type*} {k : ℕ} (p : Fin k → M) (a b z : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc p a) b) z ∘
      fun i : Fin (k + 2) ↦ if i.val < k + 1 then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc p a) z := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) i

private lemma snoc_comp_remove2_left {M : Type*} {k : ℕ} (p : Fin k → M) (a x y₁ y₂ : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y₁) y₂ ∘
      fun i : Fin (k + 3) ↦ if i.val < k + 2 then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc (Fin.snoc p a) x) y₂ := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp)
    (fun r ↦ Fin.lastCases (by simp) (fun q ↦ ?_) r) j) i
  have hq : q.val < k + 2 := by omega
  simp [hq, Fin.snoc_castSucc]

private lemma snoc_comp_remove2 {M : Type*} {k : ℕ} (p : Fin k → M) (a b x y : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) b) x) y ∘
      fun i : Fin (k + 3) ↦ if i.val < k + 1 then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc (Fin.snoc p a) x) y := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases ?_ (fun r ↦ Fin.lastCases (by simp)
    (fun _ ↦ by simp) r) j) i
  have h2 : (Fin.last (k + 1)).castSucc.succ = (Fin.last (k + 2)).castSucc := rfl
  simp [h2]

private lemma fin_snoc_eq_ite {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) xs a i = if h : i.val < n then xs ⟨i.val, h⟩ else a :=
  Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc, j.isLt]) i

private lemma sumElim_snoc_comp_castSucc_set {α M : Type*} {k : ℕ}
    (v : α → M) (xs : Fin k → M) (x : M) :
    Sum.elim v (Fin.snoc xs x) ∘ Sum.map id Fin.castSucc = Sum.elim v xs :=
  funext fun | .inl _ => rfl | .inr i => @Fin.snoc_castSucc k (fun _ ↦ M) x xs i

end Helpers

/-! ### 1. Language Equivalence Between `Language.set` and `Language.setTheory` -/

section LanguageEquiv

/-- Canonical language homomorphism from `FirstOrder.Language.set` to
`FirstOrder.Language.setTheory`. -/
def setToSetTheory : Language.set →ᴸ Language.setTheory where
  onFunction _ f := f.elim
  onRelation | _, .mem => .mem

theorem setToSetTheory_def :
    setToSetTheory = ⟨fun _ f ↦ f.elim, fun | _, .mem => .mem⟩ := by rfl

/-- Canonical language homomorphism from `FirstOrder.Language.setTheory` to
`FirstOrder.Language.set`. -/
def setTheoryToSet : Language.setTheory →ᴸ Language.set where
  onFunction _ f := f.elim
  onRelation | _, .mem => .mem

theorem setTheoryToSet_def :
    setTheoryToSet = ⟨fun _ f ↦ f.elim, fun | _, .mem => .mem⟩ := by rfl

@[simp] theorem setToSetTheory_onRelation :
    setToSetTheory.onRelation FirstOrder.Language.memSymb = Language.setTheory.memSymb := by rfl

@[simp] theorem setTheoryToSet_onRelation :
    setTheoryToSet.onRelation Language.setTheory.memSymb = FirstOrder.Language.memSymb := by rfl

@[simp] theorem setToSetTheory_comp_setTheoryToSet :
    setToSetTheory.comp setTheoryToSet = LHom.id Language.setTheory := by
  ext _ x; · exact x.elim
  · cases x; rfl

@[simp] theorem setTheoryToSet_comp_setToSetTheory :
    setTheoryToSet.comp setToSetTheory = LHom.id Language.set := by
  ext _ x; · exact x.elim
  · cases x; rfl

theorem setToSetTheory_injective : setToSetTheory.Injective :=
  ⟨fun {n} x _ _ ↦ x.elim, fun {n} R₁ R₂ _ ↦ by cases R₁; cases R₂; rfl⟩

theorem setTheoryToSet_injective : setTheoryToSet.Injective :=
  ⟨fun {n} x _ _ ↦ x.elim, fun {n} R₁ R₂ _ ↦ by cases R₁; cases R₂; rfl⟩

/-- Canonical equivalence `FirstOrder.Language.set ≃ᴸ FirstOrder.Language.setTheory`. -/
def setEquivSetTheory : Language.set ≃ᴸ Language.setTheory where
  toLHom := setToSetTheory
  invLHom := setTheoryToSet
  left_inv := setTheoryToSet_comp_setToSetTheory
  right_inv := setToSetTheory_comp_setTheoryToSet

theorem setEquivSetTheory_def :
    setEquivSetTheory = ⟨setToSetTheory, setTheoryToSet,
      setTheoryToSet_comp_setToSetTheory, setToSetTheory_comp_setTheoryToSet⟩ := by rfl

@[simp] theorem setEquivSetTheory_toLHom : setEquivSetTheory.toLHom = setToSetTheory := by rfl

@[simp] theorem setEquivSetTheory_invLHom : setEquivSetTheory.invLHom = setTheoryToSet := by rfl

/-- `setToSetTheory` is an expansion on any type whose `set` and `setTheory` membership
interpretations agree. -/
theorem isExpansionOn_setToSetTheory_of_relMap {M : Type*}
    [Language.Structure Language.set M] [Language.Structure Language.setTheory M]
    (hrel : ∀ x y : M, Structure.RelMap Language.setTheory.memSymb ![x, y] ↔
      Structure.RelMap FirstOrder.Language.memSymb ![x, y]) :
    setToSetTheory.IsExpansionOn M := by
  refine ⟨fun f _ ↦ f.elim, fun {n} R xs ↦ ?_⟩
  cases R
  have hxs : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hxs, setToSetTheory_onRelation]; exact propext (hrel (xs 0) (xs 1))

/-- `setTheoryToSet` is an expansion on any type whose `set` and `setTheory` membership
interpretations agree. -/
theorem isExpansionOn_setTheoryToSet_of_relMap {M : Type*}
    [Language.Structure Language.set M] [Language.Structure Language.setTheory M]
    (hrel : ∀ x y : M, Structure.RelMap FirstOrder.Language.memSymb ![x, y] ↔
      Structure.RelMap Language.setTheory.memSymb ![x, y]) :
    setTheoryToSet.IsExpansionOn M := by
  refine ⟨fun f _ ↦ f.elim, fun {n} R xs ↦ ?_⟩
  cases R
  have hxs : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hxs, setTheoryToSet_onRelation]; exact propext (hrel (xs 0) (xs 1))

instance instIsExpansionOnSetToSetTheoryZFSet : setToSetTheory.IsExpansionOn ZFSet.{u} :=
  isExpansionOn_setToSetTheory_of_relMap fun _ _ ↦ Iff.rfl

instance instIsExpansionOnSetTheoryToSetZFSet : setTheoryToSet.IsExpansionOn ZFSet.{u} :=
  isExpansionOn_setTheoryToSet_of_relMap fun _ _ ↦ Iff.rfl

/-- Realization of `setToSetTheory.onBoundedFormula φ` equals realization of `φ` on any compatible
structure. -/
theorem realize_onBoundedFormula_setToSetTheory {α M : Type*} {n : ℕ}
    [Language.Structure Language.set M] [Language.Structure Language.setTheory M]
    [setToSetTheory.IsExpansionOn M] (φ : Language.set.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (setToSetTheory.onBoundedFormula φ).Realize v xs ↔ φ.Realize v xs :=
  LHom.realize_onBoundedFormula setToSetTheory φ

/-- Realization of `setTheoryToSet.onBoundedFormula φ` equals realization of `φ` on any compatible
structure. -/
theorem realize_onBoundedFormula_setTheoryToSet {α M : Type*} {n : ℕ}
    [Language.Structure Language.set M] [Language.Structure Language.setTheory M]
    [setTheoryToSet.IsExpansionOn M] (φ : Language.setTheory.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (setTheoryToSet.onBoundedFormula φ).Realize v xs ↔ φ.Realize v xs :=
  LHom.realize_onBoundedFormula setTheoryToSet φ

/-- Realization of `setToSetTheory.onSentence σ` equals realization of `σ` on any compatible
structure. -/
theorem realize_onSentence_setToSetTheory {M : Type*}
    [Language.Structure Language.set M] [Language.Structure Language.setTheory M]
    [setToSetTheory.IsExpansionOn M] (σ : Language.set.Sentence) :
    M ⊨ setToSetTheory.onSentence σ ↔ M ⊨ σ :=
  LHom.realize_onBoundedFormula setToSetTheory σ

/-- Realization of `setTheoryToSet.onSentence σ` equals realization of `σ` on any compatible
structure. -/
theorem realize_onSentence_setTheoryToSet {M : Type*}
    [Language.Structure Language.set M] [Language.Structure Language.setTheory M]
    [setTheoryToSet.IsExpansionOn M] (σ : Language.setTheory.Sentence) :
    M ⊨ setTheoryToSet.onSentence σ ↔ M ⊨ σ :=
  LHom.realize_onBoundedFormula setTheoryToSet σ

private lemma setToSetTheory_onBoundedFormula_setTheoryToSet {α : Type*} {n : ℕ}
    (φ : Language.setTheory.BoundedFormula α n) :
    setToSetTheory.onBoundedFormula (setTheoryToSet.onBoundedFormula φ) = φ := by
  change (setToSetTheory.onBoundedFormula ∘ setTheoryToSet.onBoundedFormula) φ = φ
  rw [← LHom.comp_onBoundedFormula, setToSetTheory_comp_setTheoryToSet, LHom.id_onBoundedFormula]
  rfl

/-- Transport of bounded formula realization from `M : ZFClass.{u}` (`Language.set`) to
`ZFSet.classSubstructure (M : Set ZFSet.{u})` (`Language.setTheory`). -/
theorem realize_onBoundedFormula_setToSetTheory_classSubstructure (M : ZFClass.{u})
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (setToSetTheory.onBoundedFormula φ).Realize
        (fun a ↦ (⟨(v a).val, (v a).property⟩ : ZFSet.classSubstructure (M : Set ZFSet.{u})))
        (fun i ↦ ⟨(xs i).val, (xs i).property⟩) ↔ φ.Realize v xs := by
  let _ : Language.set.Structure (ZFSet.classSubstructure (M : Set ZFSet.{u})) :=
    setToSetTheory.reduct (ZFSet.classSubstructure (M : Set ZFSet.{u}))
  let e : M ≃[Language.set] ZFSet.classSubstructure (M : Set ZFSet.{u}) :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩, invFun := fun y ↦ ⟨y.val, y.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_fun' := fun f _ ↦ f.elim,
      map_rel' := fun {n} R _ ↦ match n, R with | 2, .mem => Iff.rfl }
  exact (LHom.realize_onBoundedFormula setToSetTheory φ).trans
    (StrongHomClass.realize_boundedFormula (g := e) φ)

/-- Transport of bounded formula realization from `ZFSet.classSubstructure (M : Set ZFSet.{u})`
(`Language.setTheory`) to `M : ZFClass.{u}` (`Language.set`). -/
theorem realize_onBoundedFormula_setTheoryToSet_classSubstructure (M : ZFClass.{u})
    {α : Type*} {n : ℕ} (φ : Language.setTheory.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    φ.Realize
        (fun a ↦ (⟨(v a).val, (v a).property⟩ : ZFSet.classSubstructure (M : Set ZFSet.{u})))
        (fun i ↦ ⟨(xs i).val, (xs i).property⟩) ↔
      (setTheoryToSet.onBoundedFormula φ).Realize v xs := by
  have h := realize_onBoundedFormula_setToSetTheory_classSubstructure M
    (setTheoryToSet.onBoundedFormula φ) v xs
  rwa [setToSetTheory_onBoundedFormula_setTheoryToSet] at h

/-- Sentence realization equivalence between `ZFSet.classSubstructure (M : Set ZFSet.{u})` and
`M : ZFClass.{u}` along `setToSetTheory`. -/
theorem realize_setToSetTheory_classSubstructure_iff (M : ZFClass.{u})
    (σ : Language.set.Sentence) :
    ZFSet.classSubstructure (M : Set ZFSet.{u}) ⊨ setToSetTheory.onSentence σ ↔ M ⊨ σ := by
  change BoundedFormula.Realize (setToSetTheory.onBoundedFormula σ) default default ↔
    BoundedFormula.Realize σ default default
  have h := realize_onBoundedFormula_setToSetTheory_classSubstructure M σ Empty.elim Fin.elim0
  simpa only [
    Subsingleton.elim (default : Empty → ZFSet.classSubstructure (M : Set ZFSet.{u}))
      (fun a ↦ ⟨(Empty.elim a : M).val, (Empty.elim a : M).property⟩),
    Subsingleton.elim (default : Fin 0 → ZFSet.classSubstructure (M : Set ZFSet.{u}))
      (fun i ↦ ⟨(Fin.elim0 i : M).val, (Fin.elim0 i : M).property⟩),
    Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using h

/-- Sentence realization equivalence between `ZFSet.classSubstructure (M : Set ZFSet.{u})` and
`M : ZFClass.{u}` along `setTheoryToSet`. -/
theorem realize_setTheoryToSet_classSubstructure_iff (M : ZFClass.{u})
    (σ : Language.setTheory.Sentence) :
    ZFSet.classSubstructure (M : Set ZFSet.{u}) ⊨ σ ↔ M ⊨ setTheoryToSet.onSentence σ := by
  have h := realize_setToSetTheory_classSubstructure_iff M (setTheoryToSet.onSentence σ)
  have hid : setToSetTheory.onSentence (setTheoryToSet.onSentence σ) = σ :=
    setToSetTheory_onBoundedFormula_setTheoryToSet σ
  rwa [hid] at h

end LanguageEquiv

/-! ### 2. Membership, Bounded-Quantifier, and Substitution Combinators -/

section FormulaCombinators

/-- Atomic membership formula `t₁ ∈ t₂` in `Language.setTheory`. -/
def setMemFormula {α : Type*} {k : ℕ} (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin k)) :
    Language.setTheory.BoundedFormula α k :=
  BoundedFormula.rel Language.setTheory.memSymb ![t₁, t₂]

theorem setMemFormula_def {α : Type*} {k : ℕ} (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin k)) :
    setMemFormula t₁ t₂ = BoundedFormula.rel Language.setTheory.memSymb ![t₁, t₂] := by rfl

/-- Realization characterization of `setMemFormula`. -/
@[simp, grind =] theorem realize_setMemFormula {α M : Type*} [Language.setTheory.Structure M]
    {k : ℕ} (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (setMemFormula t₁ t₂).Realize v xs ↔
      Structure.RelMap Language.setTheory.memSymb
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  rw [setMemFormula_def]
  change Structure.RelMap Language.setTheory.memSymb
    (fun i ↦ (![t₁, t₂] i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap Language.setTheory.memSymb) ?_)
  ext i; fin_cases i <;> rfl

/-- Bounded universal quantification `(∀ v_k ∈ t) φ` in `Language.setTheory`. -/
def setBdAllMem {α : Type*} {k : ℕ} (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) :
    Language.setTheory.BoundedFormula α k :=
  ∀' (setMemFormula (&(Fin.last k)) (t.relabel (Sum.map id Fin.castSucc)) ⟹ φ)

theorem setBdAllMem_def {α : Type*} {k : ℕ} (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) : setBdAllMem t φ =
    ∀' (setMemFormula (&(Fin.last k)) (t.relabel (Sum.map id Fin.castSucc)) ⟹ φ) := by rfl

/-- Realization characterization of `setBdAllMem`. -/
@[simp, grind =] theorem realize_setBdAllMem {α M : Type*} [Language.setTheory.Structure M]
    {k : ℕ} (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) (v : α → M) (xs : Fin k → M) :
    (setBdAllMem t φ).Realize v xs ↔
      ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, t.realize (Sum.elim v xs)] →
        φ.Realize v (Fin.snoc xs x) := by
  rw [setBdAllMem_def]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_setMemFormula,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_relabel,
    sumElim_snoc_comp_castSucc_set]

/-- Bounded existential quantification `(∃ v_k ∈ t) φ` in `Language.setTheory`. -/
def setBdExMem {α : Type*} {k : ℕ} (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) :
    Language.setTheory.BoundedFormula α k := ∼(setBdAllMem t (∼φ))

theorem setBdExMem_def {α : Type*} {k : ℕ} (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) :
    setBdExMem t φ = ∼(setBdAllMem t (∼φ)) := by rfl

/-- Realization characterization of `setBdExMem`. -/
@[simp, grind =] theorem realize_setBdExMem {α M : Type*} [Language.setTheory.Structure M]
    {k : ℕ} (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) (v : α → M) (xs : Fin k → M) :
    (setBdExMem t φ).Realize v xs ↔
      ∃ x : M, Structure.RelMap Language.setTheory.memSymb ![x, t.realize (Sum.elim v xs)] ∧
        φ.Realize v (Fin.snoc xs x) := by
  rw [setBdExMem_def]; simp

/-- Simultaneously substitutes terms `σ : Fin n → Language.setTheory.Term (α ⊕ Fin m)` for the `n`
bound variables of `φ : Language.setTheory.BoundedFormula α n`. -/
def setSubstBound {α : Type*} {m : ℕ} :
    ∀ {n : ℕ}, Language.setTheory.BoundedFormula α n →
      (Fin n → Language.setTheory.Term (α ⊕ Fin m)) → Language.setTheory.BoundedFormula α m
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, σ =>
      .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, .rel R ts, σ => .rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, .imp φ₁ φ₂, σ => (setSubstBound φ₁ σ).imp (setSubstBound φ₂ σ)
  | n, .all φ, σ =>
      (setSubstBound φ (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last m))))).all

/-- Realization characterization of `setSubstBound`. -/
@[simp, grind =] theorem realize_setSubstBound {α M : Type*} [Language.setTheory.Structure M]
    {n m : ℕ} (φ : Language.setTheory.BoundedFormula α n)
    (σ : Fin n → Language.setTheory.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin m → M) :
    (setSubstBound φ σ).Realize v xs ↔
      φ.Realize v (fun i ↦ (σ i).realize (Sum.elim v xs)) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [setSubstBound, BoundedFormula.Realize, Term.realize_subst]
    rw [show (fun x : α ⊕ Fin _ ↦
        (Sum.elim (Term.var ∘ Sum.inl) σ x).realize (Sum.elim v xs)) =
        Sum.elim v (fun i ↦ (σ i).realize (Sum.elim v xs)) by ext (_ | _) <;> rfl]
  | rel R ts =>
    simp only [setSubstBound, BoundedFormula.Realize, Term.realize_subst]
    rw [show (fun x : α ⊕ Fin _ ↦
        (Sum.elim (Term.var ∘ Sum.inl) σ x).realize (Sum.elim v xs)) =
        Sum.elim v (fun i ↦ (σ i).realize (Sum.elim v xs)) by ext (_ | _) <;> rfl]
  | imp φ₁ φ₂ ih₁ ih₂ => simp only [setSubstBound, BoundedFormula.Realize, ih₁, ih₂]
  | @all l φ ih =>
    simp only [setSubstBound, BoundedFormula.Realize]
    refine forall_congr' fun a ↦ (ih _ _).trans (iff_of_eq (congrArg (φ.Realize v) ?_))
    refine funext (Fin.lastCases (by simp) fun i ↦ ?_)
    simp only [Fin.snoc_castSucc, Term.realize_relabel]
    exact congrArg (Term.realize · (σ i)) (funext fun | .inl _ => rfl | .inr _ => by simp)

private lemma realize_subst3 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (setSubstBound φ ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_setSubstBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

/-- Kuratowski ordered-pair formula `zfcPairFormula` with variables `(a, b, p)` expressing
`p = {{a}, {a, b}}` in `Language.setTheory`. -/
def zfcPairFormula : Language.setTheory.BoundedFormula Empty 3 :=
  setBdExMem (&2) (setBdExMem (&2) (
    (setMemFormula (&0) (&3) ⊓ setBdAllMem (&3) (&5 =' &0)) ⊓
    (setMemFormula (&0) (&4) ⊓ setMemFormula (&1) (&4) ⊓
      setBdAllMem (&4) ((&5 =' &0) ⊔ (&5 =' &1))) ⊓
    setBdAllMem (&2) ((&5 =' &3) ⊔ (&5 =' &4))))

theorem zfcPairFormula_def : zfcPairFormula =
    setBdExMem (&2) (setBdExMem (&2) (
      (setMemFormula (&0) (&3) ⊓ setBdAllMem (&3) (&5 =' &0)) ⊓
      (setMemFormula (&0) (&4) ⊓ setMemFormula (&1) (&4) ⊓
        setBdAllMem (&4) ((&5 =' &0) ⊔ (&5 =' &1))) ⊓
      setBdAllMem (&2) ((&5 =' &3) ⊔ (&5 =' &4)))) := by rfl

/-- Realization characterization of `zfcPairFormula`. -/
@[simp, grind =] theorem realize_zfcPairFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a b p : M) :
    zfcPairFormula.Realize Empty.elim ![a, b, p] ↔
      ∃ s t : M,
        (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, s] ↔ w = a) ∧
        (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, t] ↔ w = a ∨ w = b) ∧
        (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, p] ↔ w = s ∨ w = t) := by
  rw [zfcPairFormula_def]
  simp only [realize_setBdExMem, BoundedFormula.realize_inf, realize_setMemFormula,
    realize_setBdAllMem, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod,
    Nat.reduceLT, dite_true, dite_false]
  constructor
  · rintro ⟨s, hsp, t, htp, ⟨⟨has, hs⟩, ⟨⟨hat, hbt⟩, ht⟩⟩, hp⟩
    refine ⟨s, t, fun w ↦ ⟨fun hws ↦ hs w hws, fun hwa ↦ hwa ▸ has⟩,
      fun w ↦ ⟨fun hwt ↦ ht w hwt, fun h ↦ h.elim (· ▸ hat) (· ▸ hbt)⟩,
      fun w ↦ ⟨fun hwp ↦ hp w hwp, fun h ↦ h.elim (· ▸ hsp) (· ▸ htp)⟩⟩
  · rintro ⟨s, t, hs, ht, hp⟩
    exact ⟨s, (hp s).2 (Or.inl rfl), t, (hp t).2 (Or.inr rfl),
      ⟨⟨(hs a).2 rfl, fun w hw ↦ (hs w).1 hw⟩,
        ⟨⟨(ht a).2 (Or.inl rfl), (ht b).2 (Or.inr rfl)⟩, fun w hw ↦ (ht w).1 hw⟩⟩,
      fun w hw ↦ (hp w).1 hw⟩

end FormulaCombinators

/-! ### 3. First-Order Axioms and Theory of $\mathsf{ZFC}$ -/

namespace ZFC

section ZFCAxioms

/-- Axiom of Extensionality of $\mathsf{ZFC}$: `∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y`. -/
def zfcExtensionality : Language.setTheory.Sentence :=
  ∀' ∀' ((∀' (setMemFormula (&2) (&0) ⇔ setMemFormula (&2) (&1))) ⟹ (&0 =' &1))

theorem zfcExtensionality_def : zfcExtensionality =
    ∀' ∀' ((∀' (setMemFormula (&2) (&0) ⇔ setMemFormula (&2) (&1))) ⟹ (&0 =' &1)) := by rfl

/-- Axiom of Empty Set of $\mathsf{ZFC}$: `∃ x, ∀ y, y ∉ x`. -/
def zfcEmptySet : Language.setTheory.Sentence := ∃' ∀' ∼(setMemFormula (&1) (&0))

theorem zfcEmptySet_def : zfcEmptySet = ∃' ∀' ∼(setMemFormula (&1) (&0)) := by rfl

/-- Axiom of Pairing of $\mathsf{ZFC}$: `∀ x y, ∃ p, ∀ z, z ∈ p ↔ z = x ∨ z = y`. -/
def zfcPairing : Language.setTheory.Sentence :=
  ∀' ∀' ∃' ∀' (setMemFormula (&3) (&2) ⇔ ((&3 =' &0) ⊔ (&3 =' &1)))

theorem zfcPairing_def :
    zfcPairing = ∀' ∀' ∃' ∀' (setMemFormula (&3) (&2) ⇔ ((&3 =' &0) ⊔ (&3 =' &1))) := by rfl

/-- Axiom of Union of $\mathsf{ZFC}$: `∀ x, ∃ u, ∀ z, z ∈ u ↔ ∃ y ∈ x, z ∈ y`. -/
def zfcUnion : Language.setTheory.Sentence :=
  ∀' ∃' ∀' (setMemFormula (&2) (&1) ⇔ ∃' (setMemFormula (&3) (&0) ⊓ setMemFormula (&2) (&3)))

theorem zfcUnion_def : zfcUnion =
    ∀' ∃' ∀' (setMemFormula (&2) (&1) ⇔
      ∃' (setMemFormula (&3) (&0) ⊓ setMemFormula (&2) (&3))) := by rfl

/-- Axiom of Foundation (Regularity) of $\mathsf{ZFC}$. -/
def zfcFoundation : Language.setTheory.Sentence :=
  ∀' ((∃' (setMemFormula (&1) (&0))) ⟹
    ∃' (setMemFormula (&1) (&0) ⊓ setBdAllMem (&1) (∼(setMemFormula (&2) (&0)))))

theorem zfcFoundation_def : zfcFoundation =
    ∀' ((∃' (setMemFormula (&1) (&0))) ⟹
      ∃' (setMemFormula (&1) (&0) ⊓ setBdAllMem (&1) (∼(setMemFormula (&2) (&0))))) := by rfl

/-- Axiom of Power Set of $\mathsf{ZFC}$. -/
def zfcPowerset : Language.setTheory.Sentence :=
  ∀' ∃' ∀' (setMemFormula (&2) (&1) ⇔ setBdAllMem (&2) (setMemFormula (&3) (&0)))

theorem zfcPowerset_def : zfcPowerset =
    ∀' ∃' ∀' (setMemFormula (&2) (&1) ⇔ setBdAllMem (&2) (setMemFormula (&3) (&0))) := by rfl

/-- Axiom of Infinity of $\mathsf{ZFC}$. -/
def zfcInfinity : Language.setTheory.Sentence :=
  ∃' ((setBdExMem (&0) (setBdAllMem (&1) ⊥)) ⊓ setBdAllMem (&0) (setBdExMem (&0)
    (∀' (setMemFormula (&3) (&2) ⇔ (setMemFormula (&3) (&1) ⊔ (&3 =' &1))))))

theorem zfcInfinity_def : zfcInfinity =
    ∃' ((setBdExMem (&0) (setBdAllMem (&1) ⊥)) ⊓ setBdAllMem (&0) (setBdExMem (&0)
      (∀' (setMemFormula (&3) (&2) ⇔ (setMemFormula (&3) (&1) ⊔ (&3 =' &1)))))) := by rfl

/-- Full first-order Separation schema instance of $\mathsf{ZFC}$ for `φ` with `k` extra
parameters, bounding set `&k`, and element variable `&(k + 1)`. -/
def zfcSeparationSentence (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) : Language.setTheory.Sentence :=
  (∀' ∃' ∀' (setMemFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.last (k + 1)))) ⇔
    (setMemFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.castSucc (Fin.last k)))) ⊓
      φ.liftAt 1 (k + 1)))).alls

theorem zfcSeparationSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) : zfcSeparationSentence k φ =
    (∀' ∃' ∀' (setMemFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.last (k + 1)))) ⇔
      (setMemFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.castSucc (Fin.last k)))) ⊓
        φ.liftAt 1 (k + 1)))).alls := by rfl

/-- Full first-order Collection schema instance of $\mathsf{ZFC}$ for `φ` with `k` extra
parameters, bounding set `&k`, input `&(k + 1)`, and witness `&(k + 2)`. -/
def zfcCollectionSentence (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) : Language.setTheory.Sentence :=
  (∀' (setBdAllMem (&(Fin.last k)) (∃' φ) ⟹
    ∃' (setBdAllMem (&(Fin.castSucc (Fin.last k)))
      (setBdExMem (&(Fin.castSucc (Fin.last (k + 1)))) (φ.liftAt 1 (k + 1)))))).alls

theorem zfcCollectionSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) : zfcCollectionSentence k φ =
    (∀' (setBdAllMem (&(Fin.last k)) (∃' φ) ⟹
      ∃' (setBdAllMem (&(Fin.castSucc (Fin.last k)))
        (setBdExMem (&(Fin.castSucc (Fin.last (k + 1)))) (φ.liftAt 1 (k + 1)))))).alls := by
  rfl

/-- Full first-order Replacement schema instance of $\mathsf{ZFC}$ for `φ` with `k` extra
parameters, domain set `&k`, input `&(k + 1)`, and output `&(k + 2)`. -/
def zfcReplacementSentence (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) : Language.setTheory.Sentence :=
  (∀' ((setBdAllMem (&(Fin.last k)) (∀' ∀' (φ.liftAt 1 (k + 3) ⟹ φ.liftAt 1 (k + 2) ⟹
      (&(Fin.last (k + 2)).castSucc =' &(Fin.last (k + 3)))))) ⟹
    ∃' ∀' (setMemFormula (&(Fin.last (k + 2))) (&(Fin.last (k + 1)).castSucc) ⇔
      setBdExMem (&(Fin.last k).castSucc.castSucc) (setSubstBound φ
        (Fin.snoc (Fin.snoc (fun i : Fin (k + 1) ↦ &(i.castSucc.castSucc.castSucc))
          (&(Fin.last (k + 3)))) (&(Fin.last (k + 2)).castSucc)))))).alls

theorem zfcReplacementSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) : zfcReplacementSentence k φ =
    (∀' ((setBdAllMem (&(Fin.last k)) (∀' ∀' (φ.liftAt 1 (k + 3) ⟹ φ.liftAt 1 (k + 2) ⟹
        (&(Fin.last (k + 2)).castSucc =' &(Fin.last (k + 3)))))) ⟹
      ∃' ∀' (setMemFormula (&(Fin.last (k + 2))) (&(Fin.last (k + 1)).castSucc) ⇔
        setBdExMem (&(Fin.last k).castSucc.castSucc) (setSubstBound φ
          (Fin.snoc (Fin.snoc (fun i : Fin (k + 1) ↦ &(i.castSucc.castSucc.castSucc))
            (&(Fin.last (k + 3)))) (&(Fin.last (k + 2)).castSucc)))))).alls := by rfl

/-- Axiom of Choice of $\mathsf{ZFC}$ (every family of nonempty sets has a Kuratowski-pair choice
function). -/
def zfcChoice : Language.setTheory.Sentence :=
  ∀' ((setBdAllMem (&0) (∃' (setMemFormula (&2) (&1)))) ⟹
    ∃' (setBdAllMem (&1) (setBdExMem (&0) (setBdExMem (&3)
        (setSubstBound zfcPairFormula ![&3, &4, &2]))) ⊓
      setBdAllMem (&0) (setBdExMem (&2) (setBdExMem (&1)
        (setSubstBound zfcPairFormula ![&2, &3, &4]))) ⊓
      ∀' ∀' ∀' (setBdAllMem (&1) (setBdAllMem (&1)
        ((setSubstBound zfcPairFormula ![&2, &3, &5] ⊓
          setSubstBound zfcPairFormula ![&2, &4, &6]) ⟹ (&3 =' &4))))))

theorem zfcChoice_def : zfcChoice =
    ∀' ((setBdAllMem (&0) (∃' (setMemFormula (&2) (&1)))) ⟹
      ∃' (setBdAllMem (&1) (setBdExMem (&0) (setBdExMem (&3)
          (setSubstBound zfcPairFormula ![&3, &4, &2]))) ⊓
        setBdAllMem (&0) (setBdExMem (&2) (setBdExMem (&1)
          (setSubstBound zfcPairFormula ![&2, &3, &4]))) ⊓
        ∀' ∀' ∀' (setBdAllMem (&1) (setBdAllMem (&1)
          ((setSubstBound zfcPairFormula ![&2, &3, &5] ⊓
            setSubstBound zfcPairFormula ![&2, &4, &6]) ⟹ (&3 =' &4)))))) := by rfl

/-- First-order Zermelo–Fraenkel set theory with Choice $\mathsf{ZFC}$ in `Language.setTheory`. -/
def zfcTheory : Language.setTheory.Theory :=
  ({zfcExtensionality, zfcEmptySet, zfcPairing, zfcUnion, zfcFoundation, zfcPowerset,
    zfcInfinity, zfcChoice} : Set Language.setTheory.Sentence) ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
      σ = zfcSeparationSentence k φ} ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)),
      σ = zfcReplacementSentence k φ}

theorem zfcTheory_def : zfcTheory =
    ({zfcExtensionality, zfcEmptySet, zfcPairing, zfcUnion, zfcFoundation, zfcPowerset,
      zfcInfinity, zfcChoice} : Set Language.setTheory.Sentence) ∪
      {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
        σ = zfcSeparationSentence k φ} ∪
      {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)),
        σ = zfcReplacementSentence k φ} := by rfl

theorem mem_zfcTheory_iff (σ : Language.setTheory.Sentence) :
    σ ∈ zfcTheory ↔
      (σ = zfcExtensionality ∨ σ = zfcEmptySet ∨ σ = zfcPairing ∨ σ = zfcUnion ∨
        σ = zfcFoundation ∨ σ = zfcPowerset ∨ σ = zfcInfinity ∨ σ = zfcChoice) ∨
      (∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
        σ = zfcSeparationSentence k φ) ∨
      (∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)),
        σ = zfcReplacementSentence k φ) := by
  simp only [zfcTheory_def, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, or_assoc]

@[simp] theorem zfcExtensionality_mem_zfcTheory : zfcExtensionality ∈ zfcTheory :=
  (mem_zfcTheory_iff _).2 (Or.inl (Or.inl rfl))

@[simp] theorem zfcEmptySet_mem_zfcTheory : zfcEmptySet ∈ zfcTheory :=
  (mem_zfcTheory_iff _).2 (Or.inl (Or.inr (Or.inl rfl)))

@[simp] theorem zfcPairing_mem_zfcTheory : zfcPairing ∈ zfcTheory :=
  (mem_zfcTheory_iff _).2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))

@[simp] theorem zfcUnion_mem_zfcTheory : zfcUnion ∈ zfcTheory :=
  (mem_zfcTheory_iff _).2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

@[simp] theorem zfcFoundation_mem_zfcTheory : zfcFoundation ∈ zfcTheory :=
  (mem_zfcTheory_iff _).2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

@[simp] theorem zfcPowerset_mem_zfcTheory : zfcPowerset ∈ zfcTheory :=
  (mem_zfcTheory_iff _).2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))

@[simp] theorem zfcInfinity_mem_zfcTheory : zfcInfinity ∈ zfcTheory :=
  (mem_zfcTheory_iff _).2
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))

@[simp] theorem zfcChoice_mem_zfcTheory : zfcChoice ∈ zfcTheory :=
  (mem_zfcTheory_iff _).2
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))

@[simp] theorem zfcSeparationSentence_mem_zfcTheory (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    zfcSeparationSentence k φ ∈ zfcTheory := (mem_zfcTheory_iff _).2 (Or.inr (Or.inl ⟨k, φ, rfl⟩))

@[simp] theorem zfcReplacementSentence_mem_zfcTheory (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    zfcReplacementSentence k φ ∈ zfcTheory := (mem_zfcTheory_iff _).2 (Or.inr (Or.inr ⟨k, φ, rfl⟩))

/-- Realization characterization of `zfcExtensionality`. -/
@[simp, grind =] theorem realize_zfcExtensionality_iff (M : Type*)
    [Language.setTheory.Structure M] :
    (M ⊨ zfcExtensionality) ↔
      ∀ x y : M, (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] ↔
        Structure.RelMap Language.setTheory.memSymb ![z, y]) → x = y := by
  rw [zfcExtensionality_def]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
    realize_setMemFormula, BoundedFormula.realize_bdEqual, fin_snoc_default1, fin_snoc_single,
    fin_snoc_pair, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- Realization characterization of `zfcEmptySet`. -/
@[simp, grind =] theorem realize_zfcEmptySet_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfcEmptySet) ↔
      ∃ x : M, ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  rw [zfcEmptySet_def]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_not,
    realize_setMemFormula, fin_snoc_default1, fin_snoc_single, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Realization characterization of `zfcPairing`. -/
@[simp, grind =] theorem realize_zfcPairing_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfcPairing) ↔ ∀ x y : M, ∃ p : M, ∀ z : M,
      Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = x ∨ z = y := by
  rw [zfcPairing_def]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_setMemFormula,
    fin_snoc_default1, fin_snoc_single, fin_snoc_pair, fin_snoc_triple, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

/-- Realization characterization of `zfcUnion`. -/
@[simp, grind =] theorem realize_zfcUnion_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfcUnion) ↔ ∀ x : M, ∃ u : M, ∀ z : M,
      Structure.RelMap Language.setTheory.memSymb ![z, u] ↔
        ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
          Structure.RelMap Language.setTheory.memSymb ![z, y] := by
  rw [zfcUnion_def]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_setMemFormula, fin_snoc_default1, fin_snoc_single,
    fin_snoc_pair, fin_snoc_triple, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Realization characterization of `zfcFoundation`. -/
@[simp, grind =] theorem realize_zfcFoundation_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfcFoundation) ↔
      ∀ x : M, (∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x]) →
        ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
          ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, y] →
            ¬ Structure.RelMap Language.setTheory.memSymb ![z, x] := by
  rw [zfcFoundation_def]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_setBdAllMem, BoundedFormula.realize_not,
    realize_setMemFormula, fin_snoc_default1, fin_snoc_single, fin_snoc_pair, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

/-- Realization characterization of `zfcPowerset`. -/
@[simp, grind =] theorem realize_zfcPowerset_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfcPowerset) ↔ ∀ x : M, ∃ p : M, ∀ z : M,
      Structure.RelMap Language.setTheory.memSymb ![z, p] ↔
        ∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, z] →
          Structure.RelMap Language.setTheory.memSymb ![w, x] := by
  rw [zfcPowerset_def]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    realize_setBdAllMem, realize_setMemFormula, fin_snoc_default1, fin_snoc_single, fin_snoc_pair,
    fin_snoc_triple, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Realization characterization of `zfcInfinity`. -/
@[simp, grind =] theorem realize_zfcInfinity_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfcInfinity) ↔
      ∃ I : M,
        (∃ e : M, Structure.RelMap Language.setTheory.memSymb ![e, I] ∧
          ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) ∧
        ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, I] →
          ∃ s : M, Structure.RelMap Language.setTheory.memSymb ![s, I] ∧
            ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, s] ↔
              Structure.RelMap Language.setTheory.memSymb ![z, x] ∨ z = x := by
  rw [zfcInfinity_def]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_setBdExMem, realize_setBdAllMem,
    BoundedFormula.realize_bot, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_setMemFormula,
    fin_snoc_default1, fin_snoc_single, fin_snoc_pair, fin_snoc_triple, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

/-- Realization characterization of `zfcSeparationSentence`. -/
@[simp, grind =] theorem realize_zfcSeparationSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    (M ⊨ zfcSeparationSentence k φ) ↔
      ∀ (p : Fin k → M) (a : M), ∃ b : M, ∀ z : M,
        Structure.RelMap Language.setTheory.memSymb ![z, b] ↔
          Structure.RelMap Language.setTheory.memSymb ![z, a] ∧
            φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) z) := by
  rw [zfcSeparationSentence_def, Sentence.realize_alls]
  refine forall_congr' fun p ↦ ?_
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_setMemFormula, realize_bvar_M, Fin.snoc_last,
    Fin.snoc_castSucc, realize_liftAt_one (Nat.le_succ (k + 1)), snoc_comp_remove1]

/-- Realization characterization of `zfcCollectionSentence`. -/
@[grind =] theorem realize_zfcCollectionSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    (M ⊨ zfcCollectionSentence k φ) ↔
      ∀ (p : Fin k → M) (a : M),
        (∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
          ∃ y : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y)) →
        ∃ b : M, ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
          ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, b] ∧
            φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) := by
  rw [zfcCollectionSentence_def, Sentence.realize_alls]
  refine forall_congr' fun p ↦ ?_
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_setBdAllMem,
    BoundedFormula.realize_ex, realize_setBdExMem, realize_bvar_M, Fin.snoc_last,
    Fin.snoc_castSucc, realize_liftAt_one (show k + 1 ≤ k + 3 by omega), snoc_comp_remove2]

/-- Realization characterization of `zfcReplacementSentence`. -/
@[simp, grind =] theorem realize_zfcReplacementSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    (M ⊨ zfcReplacementSentence k φ) ↔
      ∀ (p : Fin k → M) (a : M),
        (∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] → ∀ y₁ y₂ : M,
          φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y₁) →
          φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y₂) → y₁ = y₂) →
        ∃ b : M, ∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, b] ↔
          ∃ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] ∧
            φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) := by
  rw [zfcReplacementSentence_def, Sentence.realize_alls]
  refine forall_congr' fun p ↦ ?_
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp]
  refine forall_congr' fun a ↦ imp_congr ?_ ?_
  · simp only [realize_setBdAllMem, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_bdEqual, realize_bvar_M, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.snoc_comp_castSucc, realize_liftAt_one_self,
      realize_liftAt_one (Nat.le_succ (k + 2)), snoc_comp_remove2_left]
  · simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      realize_setMemFormula, realize_setBdExMem, realize_bvar_M, Fin.snoc_castSucc, Fin.snoc_last,
      realize_setSubstBound]
    refine exists_congr fun b ↦ forall_congr' fun y ↦ iff_congr Iff.rfl (exists_congr fun x ↦
      and_congr Iff.rfl (iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))))
    refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun r ↦ ?_) j) i
    simp [Fin.snoc_castSucc]

/-- Realization characterization of `zfcChoice`. -/
@[simp, grind =] theorem realize_zfcChoice_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfcChoice) ↔
      ∀ x : M, (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
          ∃ z : M, Structure.RelMap Language.setTheory.memSymb ![z, y]) →
        ∃ f : M,
          (∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] →
            ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
              ∃ z : M, Structure.RelMap Language.setTheory.memSymb ![z, y] ∧
                zfcPairFormula.Realize Empty.elim ![y, z, p]) ∧
          (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
            ∃ z : M, Structure.RelMap Language.setTheory.memSymb ![z, y] ∧
              ∃ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] ∧
                zfcPairFormula.Realize Empty.elim ![y, z, p]) ∧
          (∀ y z₁ z₂ p₁ p₂ : M,
            Structure.RelMap Language.setTheory.memSymb ![p₁, f] →
            Structure.RelMap Language.setTheory.memSymb ![p₂, f] →
            zfcPairFormula.Realize Empty.elim ![y, z₁, p₁] →
            zfcPairFormula.Realize Empty.elim ![y, z₂, p₂] → z₁ = z₂) := by
  rw [zfcChoice_def]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_setBdAllMem,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_setBdExMem,
    realize_setMemFormula, realize_subst3, realize_bvar_M, BoundedFormula.realize_bdEqual,
    fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMod,
    Nat.reduceLT, dite_true, dite_false, and_imp, and_assoc]
  refine forall_congr' fun x ↦ imp_congr Iff.rfl (exists_congr fun f ↦
    and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h y z₁ z₂ p₁ p₂ hp₁ hp₂ ↦
      h y z₁ z₂ p₁ hp₁ p₂ hp₂, fun h y z₁ z₂ p₁ hp₁ p₂ hp₂ ↦ h y z₁ z₂ p₁ p₂ hp₁ hp₂⟩))

end ZFCAxioms

/-! ### 4. Derived Rules in Models of $\mathsf{ZFC}$ and Negative Witness -/

section ZFCModelInfrastructure

/-- Extensionality in any model of `zfcTheory`. -/
theorem zfc_ext {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] {x y : M}
    (h : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, y]) : x = y :=
  (realize_zfcExtensionality_iff M).1
    (Theory.realize_sentence_of_mem zfcTheory zfcExtensionality_mem_zfcTheory) x y h

/-- Empty set in any model of `zfcTheory`. -/
theorem zfc_empty {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] :
    ∃ e : M, ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, e] :=
  (realize_zfcEmptySet_iff M).1
    (Theory.realize_sentence_of_mem zfcTheory zfcEmptySet_mem_zfcTheory)

/-- Unordered pairing in any model of `zfcTheory`. -/
theorem zfc_upair {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] (x y : M) :
    ∃ p : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = x ∨ z = y :=
  (realize_zfcPairing_iff M).1
    (Theory.realize_sentence_of_mem zfcTheory zfcPairing_mem_zfcTheory) x y

/-- Arbitrary union in any model of `zfcTheory`. -/
theorem zfc_union {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] (x : M) :
    ∃ u : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔
      ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
        Structure.RelMap Language.setTheory.memSymb ![z, y] :=
  (realize_zfcUnion_iff M).1
    (Theory.realize_sentence_of_mem zfcTheory zfcUnion_mem_zfcTheory) x

/-- Binary union `x ∪ y` in any model of `zfcTheory`. -/
theorem zfc_binUnion {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] (x y : M) :
    ∃ u : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, x] ∨
        Structure.RelMap Language.setTheory.memSymb ![z, y] := by
  obtain ⟨p, hp⟩ := zfc_upair x y; obtain ⟨u, hu⟩ := zfc_union p
  refine ⟨u, fun z ↦ (hu z).trans ⟨fun ⟨w, hw, hzw⟩ ↦ ?_, fun h ↦ ?_⟩⟩
  · rcases (hp w).1 hw with rfl | rfl <;> [exact Or.inl hzw; exact Or.inr hzw]
  · rcases h with hz | hz
    · exact ⟨x, (hp x).2 (Or.inl rfl), hz⟩
    · exact ⟨y, (hp y).2 (Or.inr rfl), hz⟩

/-- Set-theoretic successor `x ∪ {x}` in any model of `zfcTheory`. -/
theorem zfc_succ {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] (x : M) :
    ∃ s : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, s] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, x] ∨ z = x := by
  obtain ⟨sg, hsg⟩ := zfc_upair x x; obtain ⟨s, hs⟩ := zfc_binUnion x sg
  exact ⟨s, fun z ↦ (hs z).trans (or_congr_right ((hsg z).trans (iff_of_eq (or_self _))))⟩

/-- Foundation in any model of `zfcTheory`. -/
theorem zfc_found {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] (x : M)
    (hex : ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x]) :
    ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, y] →
        ¬ Structure.RelMap Language.setTheory.memSymb ![z, x] :=
  (realize_zfcFoundation_iff M).1
    (Theory.realize_sentence_of_mem zfcTheory zfcFoundation_mem_zfcTheory) x hex

/-- Separation in any model of `zfcTheory`. -/
theorem zfc_sep {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) (p : Fin k → M) (a : M) :
    ∃ b : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, b] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, a] ∧
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) z) :=
  (realize_zfcSeparationSentence_iff M k φ).1
    (Theory.realize_sentence_of_mem zfcTheory (zfcSeparationSentence_mem_zfcTheory k φ)) p a

/-- Irreflexivity of `∈` in any model of `zfcTheory`. -/
theorem zfc_mem_irrefl {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] (x : M) :
    ¬ Structure.RelMap Language.setTheory.memSymb ![x, x] := by
  intro hxx
  obtain ⟨p, hp⟩ := zfc_upair x x
  obtain ⟨m, hmp, hmin⟩ := zfc_found p ⟨x, (hp x).2 (Or.inl rfl)⟩
  rcases (hp m).1 hmp with rfl | rfl <;> exact hmin m hxx ((hp m).2 (Or.inl rfl))

/-- Asymmetry of `∈` in any model of `zfcTheory`. -/
theorem zfc_mem_asym {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] {x y : M}
    (hxy : Structure.RelMap Language.setTheory.memSymb ![x, y]) :
    ¬ Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  intro hyx
  obtain ⟨p, hp⟩ := zfc_upair x y
  obtain ⟨m, hmp, hmin⟩ := zfc_found p ⟨x, (hp x).2 (Or.inl rfl)⟩
  rcases (hp m).1 hmp with rfl | rfl
  · exact hmin y hyx ((hp y).2 (Or.inr rfl))
  · exact hmin x hxy ((hp x).2 (Or.inl rfl))

/-- Negative `[Nontrivial]` witness: `Fin 2` equipped with the empty membership relation fails
`zfcTheory` (Extensionality). -/
theorem exists_nontrivial_not_models_zfcTheory :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.setTheory.Structure M),
      ¬ (M ⊨ zfcTheory) := by
  let _ : Language.setTheory.Structure (Fin 2) := ⟨fun f _ ↦ f.elim, fun _ _ ↦ False⟩
  refine ⟨Fin 2, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hext := (realize_zfcExtensionality_iff (Fin 2)).1
    (Theory.realize_sentence_of_mem zfcTheory zfcExtensionality_mem_zfcTheory)
  exact absurd (hext 0 1 fun _ ↦ Iff.rfl) (by decide)

end ZFCModelInfrastructure

/-! ### 5. Effective Enumerability of $\mathsf{ZFC}$ -/

section ZFCEffectiveEnumerability

private lemma primrec_unpair1 : Primrec (fun n : ℕ ↦ n.unpair.1) :=
  Primrec.fst.comp Primrec.unpair

private lemma primrec_unpair2 : Primrec (fun n : ℕ ↦ n.unpair.2) :=
  Primrec.snd.comp Primrec.unpair

private lemma list_getD_range_map {α : Type*} (f : ℕ → α) (d : α) (c x : ℕ) :
    ((List.range c).map f).getD x d = if x < c then f x else d := by
  by_cases hx : x < c <;> simp [hx, List.getD_eq_getElem?_getD]

private def iffCode (c₁ c₂ : ℕ) : ℕ := andCode (impCode c₁ c₂) (impCode c₂ c₁)

private lemma primrec₂_iffCode : Primrec₂ iffCode :=
  (primrec₂_andCode.comp (primrec₂_impCode.comp Primrec.fst Primrec.snd)
    (primrec₂_impCode.comp Primrec.snd Primrec.fst)).to₂

private def setVarCode (j : ℕ) : ℕ := varCode (2 * j + 1)

private lemma primrec_setVarCode : Primrec setVarCode :=
  primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

private def setMemCode (c₁ c₂ : ℕ) : ℕ := relCode 2 0 (Encodable.encode [c₁, c₂])

private lemma primrec₂_setMemCode : Primrec₂ setMemCode :=
  (primrec_relCode.comp (((Primrec.const 2).pair (Primrec.const 0)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma encodeBoundedFormula_setMemFormula {k : ℕ}
    (t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (setMemFormula t₁ t₂) = setMemCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [setMemFormula_def, encodeBoundedFormula_rel, encodeRel_setTheory_memSymb]; rfl

private def setBdAllMemCode (j k body : ℕ) : ℕ :=
  allCode (impCode (setMemCode (setVarCode k) (setVarCode j)) body)

private lemma primrec_setBdAllMemCode :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ setBdAllMemCode q.1.1 q.1.2 q.2 :=
  primrec_allCode.comp (primrec₂_impCode.comp (primrec₂_setMemCode.comp
    (primrec_setVarCode.comp (Primrec.snd.comp Primrec.fst))
    (primrec_setVarCode.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)

private def setBdExMemCode (j k body : ℕ) : ℕ := negCode (setBdAllMemCode j k (negCode body))

private lemma primrec_setBdExMemCode :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ setBdExMemCode q.1.1 q.1.2 q.2 :=
  primrec_negCode.comp (primrec_setBdAllMemCode.comp (Primrec.fst.pair
    (primrec_negCode.comp Primrec.snd)))

private lemma encodeBoundedFormula_setBdAllMem_bvar {k : ℕ} (j : Fin k)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    encodeBoundedFormula (setBdAllMem (&j) ψ) =
      setBdAllMemCode j.val k (encodeBoundedFormula ψ) := by
  rw [setBdAllMem_def, encodeBoundedFormula_all, encodeBoundedFormula_imp,
    encodeBoundedFormula_setMemFormula]
  rfl

private lemma encodeBoundedFormula_setBdExMem_bvar {k : ℕ} (j : Fin k)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    encodeBoundedFormula (setBdExMem (&j) ψ) =
      setBdExMemCode j.val k (encodeBoundedFormula ψ) := by
  rw [setBdExMem_def, encodeBoundedFormula_not, encodeBoundedFormula_setBdAllMem_bvar,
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
    have hind : ∀ m c, allsCode m (allCode c) = allCode (allsCode m c) := fun m c ↦ by
      induction m with | zero => rfl | succ m ih => exact congrArg allCode ih
    change encodeBoundedFormula φ.all.alls = allCode (allsCode k (encodeBoundedFormula φ))
    rw [encodeBoundedFormula_alls φ.all, encodeBoundedFormula_all, hind]

private def liftAtSetTermCode (m c : ℕ) : ℕ :=
  match c.unpair.1 with
  | 0 => if c.unpair.2 % 2 = 1 then
      varCode (if c.unpair.2 / 2 < m then c.unpair.2 else 2 * (c.unpair.2 / 2 + 1) + 1)
    else c
  | _ => c

private lemma primrec₂_liftAtSetTermCode : Primrec₂ liftAtSetTermCode := by
  let htag := primrec_unpair1.comp (Primrec.snd (α := ℕ) (β := ℕ))
  let hbody := primrec_unpair2.comp (Primrec.snd (α := ℕ) (β := ℕ))
  let hdiv := Primrec.nat_div.comp hbody (Primrec.const 2)
  let hbr := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hbody (Primrec.const 2)) (Primrec.const 1))
    (primrec_varCode.comp (Primrec.ite (Primrec.nat_lt.comp hdiv Primrec.fst) hbody
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hdiv)))))
    Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hbr Primrec.snd).to₂.of_eq
    fun _ c ↦ by rcases h : c.unpair.1 with _ | _ <;> simp [liftAtSetTermCode, h]

private lemma liftAtSetTermCode_encodeTerm {k m : ℕ}
    (t : Language.setTheory.Term (Empty ⊕ Fin k)) :
    liftAtSetTermCode m (encodeTerm t) = encodeTerm (t.liftAt 1 m) := by
  cases t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [liftAtSetTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]
    have ho : Encodable.encode (Sum.inr i : Empty ⊕ Fin k) = 2 * i.val + 1 := rfl
    simp only [ho, Nat.mul_add_mod_self_left, Nat.mod_succ, ↓reduceIte,
      show (2 * i.val + 1) / 2 = i.val by omega, Term.liftAt, Term.relabel, Sum.map_inr]
    split_ifs <;> rfl
  | func f _ => exact f.elim

private def mapSetTermFormulaCode (f : ℕ → ℕ → ℕ) (m c : ℕ) : ℕ :=
  let b := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (f m b.unpair.1) (f m b.unpair.2)
  | 2 => relCode b.unpair.1 b.unpair.2.unpair.1
      (Encodable.encode ((Denumerable.ofNat (List ℕ) b.unpair.2.unpair.2).map (f m)))
  | 3 => impCode (if _ : b.unpair.1 < c then mapSetTermFormulaCode f m b.unpair.1 else 0)
      (if _ : b.unpair.2 < c then mapSetTermFormulaCode f m b.unpair.2 else 0)
  | 4 => allCode (if _ : b < c then mapSetTermFormulaCode f m b else 0)
  | _ => c
termination_by c

private lemma primrec₂_mapSetTermFormulaCode {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ (mapSetTermFormulaCode f) := by
  let hm : Primrec fun p : ℕ × List ℕ ↦ p.1 := Primrec.fst
  let hc : Primrec fun p : ℕ × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  let htag := primrec_unpair1.comp hc; let hbody := primrec_unpair2.comp hc
  let hb1 := primrec_unpair1.comp hbody; let hb2 := primrec_unpair2.comp hbody
  let heq := primrec₂_equalCode.comp (hf.comp hm hb1) (hf.comp hm hb2)
  let hl := (Primrec.ofNat (List ℕ)).comp (primrec_unpair2.comp hb2)
  let hmap := Primrec.list_map hl (hf.comp (hm.comp Primrec.fst) Primrec.snd).to₂
  let hrel := primrec_relCode.comp
    ((hb1.pair (primrec_unpair1.comp hb2)).pair (Primrec.encode.comp hmap))
  let himp := primrec₂_impCode.comp
    ((Primrec.list_getD 0).comp Primrec.snd hb1) ((Primrec.list_getD 0).comp Primrec.snd hb2)
  let hall := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd hbody)
  let hstep := (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hc
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heq
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrel
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himp
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hall hc)))))).to₂
  refine Primrec.nat_strong_rec (mapSetTermFormulaCode f) hstep fun m c ↦ ?_
  conv_rhs => rw [mapSetTermFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq, list_getD_range_map]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;> simp

private def liftAtSetFormulaCode (m c : ℕ) : ℕ :=
  mapSetTermFormulaCode liftAtSetTermCode m c

private lemma primrec₂_liftAtSetFormulaCode : Primrec₂ liftAtSetFormulaCode :=
  primrec₂_mapSetTermFormulaCode primrec₂_liftAtSetTermCode

private lemma liftAtSetFormulaCode_encodeBoundedFormula {k m : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty k) :
    liftAtSetFormulaCode m (encodeBoundedFormula φ) = encodeBoundedFormula (φ.liftAt 1 m) := by
  induction φ with
  | falsum =>
    rw [liftAtSetFormulaCode, mapSetTermFormulaCode, encodeBoundedFormula_falsum, falsumCode_def,
      Nat.unpair_pair]
    rfl
  | equal t₁ t₂ =>
    rw [liftAtSetFormulaCode, mapSetTermFormulaCode, encodeBoundedFormula_equal, equalCode_def,
      Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair, liftAtSetTermCode_encodeTerm, liftAtSetTermCode_encodeTerm]
    rfl
  | rel R ts =>
    rw [liftAtSetFormulaCode, mapSetTermFormulaCode, encodeBoundedFormula_rel, relCode_def,
      Nat.unpair_pair]
    dsimp only; simp only [Nat.unpair_pair, Denumerable.ofNat_encode, BoundedFormula.liftAt,
      mapTermRel, List.map_ofFn]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ liftAtSetTermCode_encodeTerm (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [liftAtSetFormulaCode, mapSetTermFormulaCode, encodeBoundedFormula_imp, impCode_def,
      Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [impCode_def] at h₁ h₂; simp only [h₁, h₂, ↓reduceDIte]
    exact congrArg₂ impCode ih₁ ih₂
  | all φ ih =>
    rw [liftAtSetFormulaCode, mapSetTermFormulaCode, encodeBoundedFormula_all, allCode_def,
      Nat.unpair_pair]
    dsimp only; have hlt := lt_allCode (encodeBoundedFormula φ); simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte]
    change allCode (liftAtSetFormulaCode m (encodeBoundedFormula φ)) =
      encodeBoundedFormula (((φ.liftAt 1 m).castLE _).all)
    rw [ih, encodeBoundedFormula_all, encodeBoundedFormula_castLE]

private def repSubstSetTermCode (k c : ℕ) : ℕ :=
  match c.unpair.1 with
  | 0 => if c.unpair.2 % 2 = 1 then
      let j := c.unpair.2 / 2
      setVarCode (if j < k + 1 then j else if j = k + 1 then k + 3 else
        if j = k + 2 then k + 2 else j + 1)
    else c
  | _ => c

private lemma primrec₂_repSubstSetTermCode : Primrec₂ repSubstSetTermCode := by
  let hk := Primrec.fst (α := ℕ) (β := ℕ)
  let hc := Primrec.snd (α := ℕ) (β := ℕ)
  let htag := primrec_unpair1.comp hc
  let hbody := primrec_unpair2.comp hc
  let hj := Primrec.nat_div.comp hbody (Primrec.const 2)
  let hidx := Primrec.ite (Primrec.nat_lt.comp hj (Primrec.succ.comp hk)) hj
    (Primrec.ite (Primrec.eq.comp hj (Primrec.nat_add.comp hk (Primrec.const 1)))
      (Primrec.nat_add.comp hk (Primrec.const 3))
      (Primrec.ite (Primrec.eq.comp hj (Primrec.nat_add.comp hk (Primrec.const 2)))
        (Primrec.nat_add.comp hk (Primrec.const 2)) (Primrec.succ.comp hj)))
  let hbr := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hbody (Primrec.const 2)) (Primrec.const 1))
    (primrec_setVarCode.comp hidx) hc
  exact (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hbr hc).to₂.of_eq fun _ c ↦ by
    rcases h : c.unpair.1 with _ | _ <;> simp [repSubstSetTermCode, h]

private def repSubstSetFormulaCode (k c : ℕ) : ℕ :=
  mapSetTermFormulaCode repSubstSetTermCode k c

private lemma primrec₂_repSubstSetFormulaCode : Primrec₂ repSubstSetFormulaCode :=
  primrec₂_mapSetTermFormulaCode primrec₂_repSubstSetTermCode

private lemma repSubstSetTermCode_setVarCode (k j : ℕ) :
    repSubstSetTermCode k (setVarCode j) =
      setVarCode (if j < k + 1 then j else if j = k + 1 then k + 3 else
        if j = k + 2 then k + 2 else j + 1) := by
  rw [repSubstSetTermCode, setVarCode, varCode_def, Nat.unpair_pair]
  simp [Nat.mul_add_mod_self_left, show (2 * j + 1) / 2 = j by omega]

private lemma encodeTerm_relabel_castSucc {p : ℕ}
    (u : Language.setTheory.Term (Empty ⊕ Fin p)) :
    encodeTerm (u.relabel (Sum.map id Fin.castSucc)) = encodeTerm u := by
  cases u with
  | var x =>
    rcases x with e | j
    · exact e.elim
    · simp only [Term.relabel, Sum.map_inr, encodeTerm_var, varCode_def]
      rfl
  | func f _ => exact f.elim

private lemma repSubstSetTermCode_encodeTerm {k n p : ℕ}
    (t : Language.setTheory.Term (Empty ⊕ Fin n))
    (σ : Fin n → Language.setTheory.Term (Empty ⊕ Fin p))
    (hσ : ∀ i : Fin n, encodeTerm (σ i) =
      repSubstSetTermCode k (encodeTerm (&i : Language.setTheory.Term (Empty ⊕ Fin n)))) :
    repSubstSetTermCode k (encodeTerm t) =
      encodeTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · exact (hσ i).symm
  | func f _ => exact f.elim

private lemma repSubstSetFormulaCode_encodeBoundedFormula {k n p : ℕ}
    (hn : k + 3 ≤ n) (hp : p = n + 1)
    (φ : Language.setTheory.BoundedFormula Empty n)
    (σ : Fin n → Language.setTheory.Term (Empty ⊕ Fin p))
    (hσ : ∀ i : Fin n, encodeTerm (σ i) =
      repSubstSetTermCode k (encodeTerm (&i : Language.setTheory.Term (Empty ⊕ Fin n)))) :
    repSubstSetFormulaCode k (encodeBoundedFormula φ) =
      encodeBoundedFormula (setSubstBound φ σ) := by
  induction φ generalizing p with
  | falsum =>
    rw [repSubstSetFormulaCode, mapSetTermFormulaCode, encodeBoundedFormula_falsum,
      falsumCode_def, Nat.unpair_pair]
    rfl
  | equal t₁ t₂ =>
    rw [repSubstSetFormulaCode, mapSetTermFormulaCode, encodeBoundedFormula_equal,
      equalCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair, repSubstSetTermCode_encodeTerm t₁ σ hσ,
      repSubstSetTermCode_encodeTerm t₂ σ hσ]
    rfl
  | rel R ts =>
    rw [repSubstSetFormulaCode, mapSetTermFormulaCode, encodeBoundedFormula_rel,
      relCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, setSubstBound, encodeBoundedFormula_rel,
      List.map_ofFn]
    congr 2
    exact congrArg List.ofFn (funext fun i ↦ repSubstSetTermCode_encodeTerm (ts i) σ hσ)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [repSubstSetFormulaCode, mapSetTermFormulaCode, encodeBoundedFormula_imp, impCode_def,
      Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [impCode_def] at h₁ h₂; simp only [h₁, h₂, ↓reduceDIte]
    exact congrArg₂ impCode (ih₁ hn hp σ hσ) (ih₂ hn hp σ hσ)
  | @all l φ ih =>
    rw [repSubstSetFormulaCode, mapSetTermFormulaCode, encodeBoundedFormula_all, allCode_def,
      Nat.unpair_pair]
    dsimp only; have hlt := lt_allCode (encodeBoundedFormula φ); simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte]
    let σ' : Fin (l + 1) → Language.setTheory.Term (Empty ⊕ Fin (p + 1)) :=
      Fin.snoc (fun i : Fin l ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last p)))
    have hσ' : ∀ i : Fin (l + 1), encodeTerm (σ' i) =
        repSubstSetTermCode k (encodeTerm (&i : Language.setTheory.Term (Empty ⊕ Fin (l + 1)))) :=
      Fin.lastCases (by
        have henc : encodeTerm (&(Fin.last l) : Language.setTheory.Term (Empty ⊕ Fin (l + 1))) =
            setVarCode l := rfl
        have henc' : encodeTerm (&(Fin.last p) : Language.setTheory.Term (Empty ⊕ Fin (p + 1))) =
            setVarCode p := rfl
        simp only [σ', Fin.snoc_last]
        change encodeTerm (&(Fin.last p) : Language.setTheory.Term (Empty ⊕ Fin (p + 1))) = _
        rw [henc', henc, repSubstSetTermCode_setVarCode]
        split_ifs <;> [omega; omega; omega; exact congrArg setVarCode hp])
        (fun i ↦ by
          have hi : encodeTerm (&i.castSucc : Language.setTheory.Term (Empty ⊕ Fin (l + 1))) =
              encodeTerm (&i : Language.setTheory.Term (Empty ⊕ Fin l)) := rfl
          simp only [σ', Fin.snoc_castSucc, encodeTerm_relabel_castSucc, hi, hσ i])
    change allCode (repSubstSetFormulaCode k (encodeBoundedFormula φ)) =
      encodeBoundedFormula (setSubstBound φ σ').all
    rw [ih (hn.trans l.le_succ) (by omega) σ' hσ', encodeBoundedFormula_all]

private def zfcSepSchemaCode (k c : ℕ) : ℕ :=
  allsCode k (allCode (exCode (allCode (iffCode
    (setMemCode (setVarCode (k + 2)) (setVarCode (k + 1)))
    (andCode (setMemCode (setVarCode (k + 2)) (setVarCode k))
      (liftAtSetFormulaCode (k + 1) c))))))

private def zfcRepUniqCode (k c : ℕ) : ℕ :=
  setBdAllMemCode k (k + 1) (allCode (allCode
    (impCode (liftAtSetFormulaCode (k + 3) c) (impCode (liftAtSetFormulaCode (k + 2) c)
      (equalCode (setVarCode (k + 2)) (setVarCode (k + 3)))))))

private def zfcRepImgCode (k c : ℕ) : ℕ :=
  exCode (allCode (iffCode (setMemCode (setVarCode (k + 2)) (setVarCode (k + 1)))
    (setBdExMemCode k (k + 3) (repSubstSetFormulaCode k c))))

private def zfcRepSchemaCode (k c : ℕ) : ℕ :=
  allsCode k (allCode (impCode (zfcRepUniqCode k c) (zfcRepImgCode k c)))

private lemma primrec₂_zfcSepSchemaCode : Primrec₂ zfcSepSchemaCode := by
  let a := Primrec.fst (α := ℕ) (β := ℕ); let b := Primrec.snd (α := ℕ) (β := ℕ)
  let s (n : ℕ) := primrec_setVarCode.comp (Primrec.nat_add.comp a (Primrec.const n))
  refine (primrec₂_allsCode.comp a (primrec_allCode.comp (primrec_exCode.comp
    (primrec_allCode.comp (primrec₂_iffCode.comp (primrec₂_setMemCode.comp (s 2) (s 1))
      (primrec₂_andCode.comp (primrec₂_setMemCode.comp (s 2) (primrec_setVarCode.comp a))
        (primrec₂_liftAtSetFormulaCode.comp (Primrec.nat_add.comp a (Primrec.const 1))
          b))))))).to₂.of_eq fun _ _ ↦ ?_
  rw [zfcSepSchemaCode]

private lemma primrec₂_zfcRepUniqCode : Primrec₂ zfcRepUniqCode := by
  let a := Primrec.fst (α := ℕ) (β := ℕ); let b := Primrec.snd (α := ℕ) (β := ℕ)
  let s (n : ℕ) := primrec_setVarCode.comp (Primrec.nat_add.comp a (Primrec.const n))
  refine (primrec_setBdAllMemCode.comp
    ((a.pair (Primrec.nat_add.comp a (Primrec.const 1))).pair
      (primrec_allCode.comp (primrec_allCode.comp (primrec₂_impCode.comp
        (primrec₂_liftAtSetFormulaCode.comp (Primrec.nat_add.comp a (Primrec.const 3)) b)
        (primrec₂_impCode.comp
          (primrec₂_liftAtSetFormulaCode.comp (Primrec.nat_add.comp a (Primrec.const 2)) b)
          (primrec₂_equalCode.comp (s 2) (s 3)))))))).to₂.of_eq fun _ _ ↦ ?_
  rw [zfcRepUniqCode]

private lemma primrec₂_zfcRepImgCode : Primrec₂ zfcRepImgCode := by
  let a := Primrec.fst (α := ℕ) (β := ℕ); let b := Primrec.snd (α := ℕ) (β := ℕ)
  let s (n : ℕ) := primrec_setVarCode.comp (Primrec.nat_add.comp a (Primrec.const n))
  refine (primrec_exCode.comp (primrec_allCode.comp (primrec₂_iffCode.comp
    (primrec₂_setMemCode.comp (s 2) (s 1))
    (primrec_setBdExMemCode.comp ((a.pair (Primrec.nat_add.comp a (Primrec.const 3))).pair
      (primrec₂_repSubstSetFormulaCode.comp a b)))))).to₂.of_eq fun _ _ ↦ ?_
  rw [zfcRepImgCode]

private lemma primrec₂_zfcRepSchemaCode : Primrec₂ zfcRepSchemaCode := by
  let a := Primrec.fst (α := ℕ) (β := ℕ); let b := Primrec.snd (α := ℕ) (β := ℕ)
  refine (primrec₂_allsCode.comp a (primrec_allCode.comp (primrec₂_impCode.comp
    (primrec₂_zfcRepUniqCode.comp a b) (primrec₂_zfcRepImgCode.comp a b)))).to₂.of_eq
    fun _ _ ↦ ?_
  rw [zfcRepSchemaCode]

private lemma zfcSepSchemaCode_eq (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    zfcSepSchemaCode k (encodeBoundedFormula φ) =
      encodeSentence (zfcSeparationSentence k φ) := by
  simp only [zfcSepSchemaCode, zfcSeparationSentence_def, encodeSentence_def, encodeFormula_def,
    encodeBoundedFormula_alls, encodeBoundedFormula_all, encodeBoundedFormula_ex, iffCode,
    BoundedFormula.iff, encodeBoundedFormula_inf, encodeBoundedFormula_imp,
    encodeBoundedFormula_setMemFormula, liftAtSetFormulaCode_encodeBoundedFormula]
  rfl

private lemma zfcRepSchemaCode_eq (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    zfcRepSchemaCode k (encodeBoundedFormula φ) =
      encodeSentence (zfcReplacementSentence k φ) := by
  let σ : Fin (k + 3) → Language.setTheory.Term (Empty ⊕ Fin (k + 4)) :=
    Fin.snoc (Fin.snoc (fun i : Fin (k + 1) ↦ &(i.castSucc.castSucc.castSucc))
      (&(Fin.last (k + 3)))) (&(Fin.last (k + 2)).castSucc)
  have hσ : ∀ i : Fin (k + 3), encodeTerm (σ i) =
      repSubstSetTermCode k (encodeTerm (&i : Language.setTheory.Term (Empty ⊕ Fin (k + 3)))) :=
    Fin.lastCases (by
      have h1 : encodeTerm (&(Fin.last (k + 2)) : Language.setTheory.Term (Empty ⊕ Fin (k + 3))) =
          setVarCode (k + 2) := rfl
      have h2 : encodeTerm (&(Fin.last (k + 2)).castSucc :
          Language.setTheory.Term (Empty ⊕ Fin (k + 4))) = setVarCode (k + 2) := rfl
      change encodeTerm (σ (Fin.last (k + 2))) =
        repSubstSetTermCode k (encodeTerm (&(Fin.last (k + 2)) :
          Language.setTheory.Term (Empty ⊕ Fin (k + 3))))
      simp only [σ, Fin.snoc_last]
      rw [h2, h1, repSubstSetTermCode_setVarCode]
      split_ifs <;> first | rfl | omega)
      (Fin.lastCases (by
        have h1 : encodeTerm (&(Fin.last (k + 1)).castSucc :
            Language.setTheory.Term (Empty ⊕ Fin (k + 3))) = setVarCode (k + 1) := rfl
        have h2 : encodeTerm (&(Fin.last (k + 3)) :
            Language.setTheory.Term (Empty ⊕ Fin (k + 4))) = setVarCode (k + 3) := rfl
        change encodeTerm (σ (Fin.last (k + 1)).castSucc) =
          repSubstSetTermCode k (encodeTerm (&(Fin.last (k + 1)).castSucc :
            Language.setTheory.Term (Empty ⊕ Fin (k + 3))))
        simp only [σ, Fin.snoc_castSucc, Fin.snoc_last]
        rw [h2, h1, repSubstSetTermCode_setVarCode]
        split_ifs <;> first | rfl | omega)
        (fun i ↦ by
          have h1 : encodeTerm (&i.castSucc.castSucc :
              Language.setTheory.Term (Empty ⊕ Fin (k + 3))) = setVarCode i.val := rfl
          have h2 : encodeTerm (&i.castSucc.castSucc.castSucc :
              Language.setTheory.Term (Empty ⊕ Fin (k + 4))) = setVarCode i.val := rfl
          change encodeTerm (σ i.castSucc.castSucc) =
            repSubstSetTermCode k (encodeTerm (&i.castSucc.castSucc :
              Language.setTheory.Term (Empty ⊕ Fin (k + 3))))
          simp only [σ, Fin.snoc_castSucc]
          rw [h2, h1, repSubstSetTermCode_setVarCode]
          split_ifs <;> first | rfl | exact absurd i.isLt (by omega)))
  have hsub := repSubstSetFormulaCode_encodeBoundedFormula (k := k) (n := k + 3) (p := k + 4)
    le_rfl rfl φ σ hσ
  simp only [zfcRepSchemaCode, zfcRepUniqCode, zfcRepImgCode, zfcReplacementSentence_def,
    encodeSentence_def, encodeFormula_def, encodeBoundedFormula_alls, encodeBoundedFormula_all,
    encodeBoundedFormula_imp, encodeBoundedFormula_setBdAllMem_bvar,
    encodeBoundedFormula_bdEqual, encodeBoundedFormula_ex, iffCode, BoundedFormula.iff,
    encodeBoundedFormula_inf, encodeBoundedFormula_setMemFormula,
    encodeBoundedFormula_setBdExMem_bvar, liftAtSetFormulaCode_encodeBoundedFormula]
  rw [show ((Fin.last k).castSucc.castSucc : Fin (k + 3)).val = k from rfl, ← hsub]
  rfl

private lemma rePred_schema_unrestricted {r : ℕ}
    (f : ∀ k : ℕ, Language.setTheory.BoundedFormula Empty (k + r) → Language.setTheory.Sentence)
    (code : ℕ → ℕ → ℕ) (hcode : Primrec₂ code)
    (hcode_eq : ∀ k (φ : Language.setTheory.BoundedFormula Empty (k + r)),
      code k (encodeBoundedFormula φ) = encodeSentence (f k φ)) : Theory.IsRE
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + r)), σ = f k φ} := by
  classical
  have hk : Computable fun p : ℕ × ℕ ↦ p.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hc : Computable fun p : ℕ × ℕ ↦ p.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hp1 : ComputablePred fun p : ℕ × ℕ ↦
      isBoundedFormulaCode Language.setTheory (p.2.unpair.1 + r) p.2.unpair.2 :=
    Computable.computablePred
      ((computablePred_isBoundedFormulaCode Language.setTheory).decide.comp
        ((Primrec.nat_add.to_comp.comp hk (Computable.const r)).pair hc))
  have hp2 : ComputablePred fun p : ℕ × ℕ ↦ code p.2.unpair.1 p.2.unpair.2 = p.1 :=
    Computable.computablePred (Primrec.eq.decide.to_comp.comp
      (hcode.to_comp.comp hk hc) Computable.fst)
  refine (ComputablePred.rePred_exists (p := fun c w ↦
      isBoundedFormulaCode Language.setTheory (w.unpair.1 + r) w.unpair.2 ∧
        code w.unpair.1 w.unpair.2 = c) (ComputablePred.and hp1 hp2)).of_eq fun c ↦ ?_
  rw [theoryCodes_iff]
  exact ⟨fun ⟨w, ⟨φ, hφ⟩, hceq⟩ ↦
      ⟨f w.unpair.1 φ, ⟨w.unpair.1, φ, rfl⟩, by rw [← hcode_eq, hφ, hceq]⟩,
    fun ⟨_, ⟨k, φ, rfl⟩, hc'⟩ ↦ by
      subst hc'; exact ⟨Nat.pair k (encodeBoundedFormula φ),
        by simpa only [Nat.unpair_pair] using ⟨φ, rfl⟩,
        by simp only [Nat.unpair_pair, hcode_eq]⟩⟩

/-- First-order $\mathsf{ZFC}$ (`FirstOrder.SetTheory.ZFC.zfcTheory`) is recursively enumerable
(`Theory.IsRE`). -/
theorem zfcTheory_isRE : zfcTheory.IsRE := by
  rw [zfcTheory_def]
  have hfin : Theory.IsRE ({zfcExtensionality, zfcEmptySet, zfcPairing, zfcUnion,
      zfcFoundation, zfcPowerset, zfcInfinity, zfcChoice} :
      Set Language.setTheory.Sentence) := Theory.IsRE.of_finite (by simp)
  exact (hfin.union
    (rePred_schema_unrestricted zfcSeparationSentence zfcSepSchemaCode
      primrec₂_zfcSepSchemaCode zfcSepSchemaCode_eq)).union
    (rePred_schema_unrestricted zfcReplacementSentence zfcRepSchemaCode
      primrec₂_zfcRepSchemaCode zfcRepSchemaCode_eq)

end ZFCEffectiveEnumerability

end ZFC

end FirstOrder.SetTheory
