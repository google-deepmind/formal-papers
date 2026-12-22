module

public import PaperLib.ModelTheory.Buchi.Automata
public import Mathlib.ModelTheory.Complexity

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Definability, the Büchi–Bruyère Theorem, and Haase–Różycki $\exists\forall$-Normal Form

Syntactic $\exists\forall$ formulas (`IsExistsForall`) and `IsUniversal` closure combinators
(`universalInf`, `universalSup`, `universalConjFin`, `universalDisjFin`), Haase–Różycki's
universal base-$p$ digit-extraction encoding of DFAs (`digitEqFormula`, `dfaExistsForallFormula`),
parameter elimination and the Büchi–Bruyère theorem, Haase–Różycki $\exists\forall$ normal form
for base-$p$ Büchi arithmetic, and concrete positive/negative witnesses.

## Main declarations

- `FirstOrder.Language.BoundedFormula.IsExistsForall`, `isExistsForall_def`, `isExistsForall_iff`,
  `isExistsForall_ex_iff`, `exsN`, `realize_exsN`, `universalInf`, `universalSup`,
  `universalConjFin`, `universalDisjFin`: $\exists\forall$ formulas and `IsUniversal` combinators.
- `FirstOrder.Buchi.ltUnivFormula`, `FirstOrder.Buchi.leUnivFormula`,
  `FirstOrder.Buchi.digitEqFormula`, `FirstOrder.Buchi.realize_digitEqFormula_buchiStructureNat`,
  `FirstOrder.Buchi.notDigitEqFormula`, `FirstOrder.Buchi.dfaExistsForallFormula`,
  `FirstOrder.Buchi.isExistsForall_dfaExistsForallFormula`,
  `FirstOrder.Buchi.realize_dfaExistsForallFormula`,
  `FirstOrder.Buchi.mem_iff_realize_dfaExistsForallFormula`:
  universal digit-extraction and $\exists\forall$ formula encoding of finite-state DFAs.
- `FirstOrder.Buchi.definable_buchi_iff_definable_empty`,
  `FirstOrder.Buchi.definable_buchi_empty_iff_isPRecognizable`,
  `FirstOrder.Buchi.definable_buchi_iff_isPRecognizable`,
  `FirstOrder.Buchi.definable₁_buchi_iff_isPRecognizable`:
  parameter elimination and the Büchi–Bruyère theorem.
- `FirstOrder.Buchi.exists_isExistsForall_equiv_buchi`,
  `FirstOrder.Buchi.buchiTheory_entails_existsForall_iff`,
  `FirstOrder.Buchi.exists_isExistsForall_sentence_buchiTheory`:
  Haase–Różycki $\exists\forall$ normal form for Büchi arithmetic.
- Concrete witnesses: `isExistsForall_ex_all_witness`, `not_isExistsForall_all_ex_witness`,
  `realize_digitEqFormula_two_five_four_one`, `not_realize_digitEqFormula_two_five_four_zero`,
  `realize_dfaExistsForallFormula_vpDFA_three_six_three`, `isPRecognizable_powers_set`,
  `definable_buchi_powers`, `not_isPRecognizable_pow_graph`, `not_definable_buchi_pow_graph`.

## References

* Konstantin Kovalyov, *Axiomatization of Büchi arithmetic*, arXiv:2411.03043 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. `IsExistsForall` ($\exists\forall$-Formulas) and `IsUniversal` Combinators -/

namespace FirstOrder.Language.BoundedFormula

section ExistsForall

/-- An $\exists\forall$-formula is obtained by applying zero or more outer existential quantifiers
to a universal (`IsUniversal`) bounded formula. -/
inductive IsExistsForall {L : Language} {α : Type*} : ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Every universal bounded formula is an $\exists\forall$-formula. -/
  | of_isUniversal {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsUniversal) : IsExistsForall φ
  /-- Existential quantification preserves $\exists\forall$-formulas. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (h : IsExistsForall φ) : IsExistsForall φ.ex

variable {L : Language} {α : Type*} {n : ℕ}

/-- Definitional characterization of `IsExistsForall`. -/
theorem isExistsForall_def (φ : L.BoundedFormula α n) :
    φ.IsExistsForall =
      (φ.IsUniversal ∨ ∃ ψ : L.BoundedFormula α (n + 1), ψ.IsExistsForall ∧ φ = ψ.ex) :=
  propext ⟨fun h ↦ by cases h with
    | of_isUniversal hu => exact Or.inl hu | ex hψ => exact Or.inr ⟨_, hψ, rfl⟩,
    by rintro (hu | ⟨ψ, hψ, rfl⟩); exacts [.of_isUniversal hu, .ex hψ]⟩

/-- Inversion characterization of `IsExistsForall`. -/
@[grind =] theorem isExistsForall_iff (φ : L.BoundedFormula α n) :
    φ.IsExistsForall ↔
      φ.IsUniversal ∨ ∃ ψ : L.BoundedFormula α (n + 1), ψ.IsExistsForall ∧ φ = ψ.ex :=
  (isExistsForall_def φ).to_iff

/-- Every universal bounded formula is $\exists\forall$. -/
theorem IsUniversal.isExistsForall {φ : L.BoundedFormula α n} (h : φ.IsUniversal) :
    φ.IsExistsForall := .of_isUniversal h

/-- Every quantifier-free bounded formula is $\exists\forall$. -/
theorem IsQF.isExistsForall {φ : L.BoundedFormula α n} (h : φ.IsQF) : φ.IsExistsForall :=
  h.isUniversal.isExistsForall

/-- Every atomic bounded formula is $\exists\forall$. -/
theorem IsAtomic.isExistsForall {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : φ.IsExistsForall :=
  h.isQF.isExistsForall

/-- Every existential bounded formula is $\exists\forall$. -/
theorem IsExistential.isExistsForall {φ : L.BoundedFormula α n} (h : φ.IsExistential) :
    φ.IsExistsForall := by
  induction h with | of_isQF hqf => exact hqf.isExistsForall | ex _ ih => exact .ex ih

@[simp] theorem isExistsForall_bot : (⊥ : L.BoundedFormula α n).IsExistsForall :=
  isQF_bot.isExistsForall

@[simp] theorem isExistsForall_top : (⊤ : L.BoundedFormula α n).IsExistsForall :=
  IsQF.top.isExistsForall

@[simp] theorem isExistsForall_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁ =' t₂).IsExistsForall := (IsAtomic.equal t₁ t₂).isExistsForall

@[simp] theorem isExistsForall_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (BoundedFormula.rel R ts).IsExistsForall :=
  (IsAtomic.rel R ts).isExistsForall

private lemma isUniversal_not_ex {φ : L.BoundedFormula α (n + 1)} (h : φ.ex.IsUniversal) :
    False := by cases h with | of_isQF hqf => exact not_ex_isQF φ hqf

@[simp, grind =] theorem isExistsForall_ex_iff (φ : L.BoundedFormula α (n + 1)) :
    φ.ex.IsExistsForall ↔ φ.IsExistsForall :=
  ⟨fun h ↦ by cases h with
    | of_isUniversal hu => exact (isUniversal_not_ex hu).elim | ex hψ => exact hψ, .ex⟩

/-- Every $\exists\forall$-formula is in prenex normal form (`IsPrenex`). -/
theorem IsExistsForall.isPrenex {φ : L.BoundedFormula α n} (h : φ.IsExistsForall) :
    φ.IsPrenex := by
  induction h with
  | of_isUniversal hu =>
    induction hu with | of_isQF hqf => exact hqf.isPrenex | all _ ih => exact ih.all
  | ex _ ih => exact ih.ex

private lemma isUniversal_castLE {l m : ℕ} {φ : L.BoundedFormula α l}
    (hφ : φ.IsUniversal) {h : l ≤ m} : (φ.castLE h).IsUniversal := by
  induction hφ generalizing m with
  | of_isQF hqf => exact hqf.castLE.isUniversal | all _ ih => exact ih.all

private lemma isUniversal_liftAt {k m : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsUniversal) : (φ.liftAt k m).IsUniversal := by
  induction hφ with
  | of_isQF hqf => exact hqf.liftAt.isUniversal | all _ ih => exact (isUniversal_castLE ih).all

private lemma isUniversal_relabel {β : Type*} {m : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsUniversal) (g : α → β ⊕ Fin m) : (φ.relabel g).IsUniversal := by
  induction hφ with
  | of_isQF hqf => exact (hqf.relabel g).isUniversal | all _ ih => rw [relabel_all]; exact ih.all

/-- Bound-arity weakening `castLE` preserves `IsExistsForall`. -/
theorem IsExistsForall.castLE {l m : ℕ} {φ : L.BoundedFormula α l} (hφ : φ.IsExistsForall)
    {h : l ≤ m} : (φ.castLE h).IsExistsForall := by
  induction hφ generalizing m with
  | of_isUniversal hu => exact (isUniversal_castLE hu).isExistsForall | ex _ ih => exact .ex ih

/-- Bound-variable lifting `liftAt` preserves `IsExistsForall`. -/
theorem IsExistsForall.liftAt {k m : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsExistsForall) :
    (φ.liftAt k m).IsExistsForall := by
  induction hφ with
  | of_isUniversal hu => exact (isUniversal_liftAt hu).isExistsForall
  | ex _ ih => change ((_ : L.BoundedFormula α _).castLE _).ex.IsExistsForall; exact .ex ih.castLE

/-- Free-variable relabeling preserves `IsExistsForall`. -/
theorem IsExistsForall.relabel {β : Type*} {m : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistsForall) (g : α → β ⊕ Fin m) : (φ.relabel g).IsExistsForall := by
  induction hφ with
  | of_isUniversal hu => exact (isUniversal_relabel hu g).isExistsForall
  | ex _ ih => rw [relabel_ex]; exact .ex ih

/-- Full existential closure `exs` preserves `IsExistsForall`. -/
theorem IsExistsForall.exs : ∀ {n : ℕ} {φ : L.BoundedFormula α n},
    φ.IsExistsForall → φ.exs.IsExistsForall
  | 0, _, h => h | m + 1, φ, h => IsExistsForall.exs (n := m) (φ := φ.ex) (.ex h)

/-- Applies `m` existential quantifiers to a bounded formula of bound arity `n + m`. -/
def exsN {L : Language} {α : Type*} :
    ∀ {n : ℕ} (m : ℕ), L.BoundedFormula α (n + m) → L.BoundedFormula α n
  | _, 0, φ => φ | _, m + 1, φ => exsN m φ.ex

theorem exsN_def {n m : ℕ} (φ : L.BoundedFormula α (n + m)) :
    exsN m φ = match m with | 0 => φ | m + 1 => exsN m φ.ex := by cases m <;> rfl

@[simp, grind =] theorem exsN_zero (φ : L.BoundedFormula α n) : exsN 0 φ = φ := rfl

@[simp, grind =] theorem exsN_succ {m : ℕ} (φ : L.BoundedFormula α (n + (m + 1))) :
    exsN (m + 1) φ = exsN m φ.ex := rfl

/-- `exsN m` preserves `IsExistsForall`. -/
theorem IsExistsForall.exsN : ∀ {n m : ℕ} {φ : L.BoundedFormula α (n + m)},
    φ.IsExistsForall → (exsN m φ).IsExistsForall
  | _, 0, _, h => h
  | n, m + 1, φ, h => IsExistsForall.exsN (n := n) (m := m) (φ := φ.ex) (.ex h)

/-- Applying `exsN m` to a universal formula yields an `IsExistsForall` formula. -/
theorem IsUniversal.exsN {n m : ℕ} {φ : L.BoundedFormula α (n + m)} (h : φ.IsUniversal) :
    (exsN m φ).IsExistsForall := h.isExistsForall.exsN

private lemma snoc_append_eq {M : Type*} {n k : ℕ} (xs : Fin n → M) (ys : Fin k → M) (y : M) :
    Fin.snoc (Fin.append xs ys) y = Fin.append xs (Fin.snoc ys y) := by
  ext i; refine Fin.lastCases ?_ (Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_)) i
  · rw [Fin.snoc_last, show (Fin.last (n.add k) : Fin (n.add k + 1)) =
      Fin.natAdd n (Fin.last k) by ext; rfl, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, show (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a by ext; rfl,
      Fin.append_left, Fin.append_left]
  · rw [Fin.snoc_castSucc, show (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc by ext; rfl,
      Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

/-- Realization of `exsN m φ` is existential quantification over `Fin m → M` via `Fin.append`. -/
@[simp] theorem realize_exsN {M : Type*} [L.Structure M] {n m : ℕ}
    (φ : L.BoundedFormula α (n + m)) (v : α → M) (xs : Fin n → M) :
    (exsN m φ).Realize v xs ↔ ∃ ys : Fin m → M, φ.Realize v (Fin.append xs ys) := by
  induction m with
  | zero =>
    have happ (ys : Fin 0 → M) : Fin.append xs ys = xs := by
      ext i; simpa using Fin.append_left xs ys i
    rw [exsN_zero]; exact ⟨fun h ↦ ⟨Fin.elim0, by rwa [happ]⟩, fun ⟨ys, h⟩ ↦ by rwa [happ] at h⟩
  | succ m ih =>
    rw [exsN_succ, ih φ.ex]; simp only [realize_ex]
    exact ⟨fun ⟨ys, y, hy⟩ ↦ ⟨Fin.snoc ys y, by rwa [← snoc_append_eq]⟩,
      fun ⟨zs, hzs⟩ ↦ ⟨Fin.init zs, zs (Fin.last m), by rwa [snoc_append_eq, Fin.snoc_init_self]⟩⟩

end ExistsForall

section UniversalCombinators

variable {L : Language} {α : Type*}

/-- Helper shifting a quantifier-free left formula `φ` inside the universal quantifiers of `ψ`. -/
def universalCombineRight
    (op : ∀ {m : ℕ}, L.BoundedFormula α m → L.BoundedFormula α m → L.BoundedFormula α m) :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula α n → L.BoundedFormula α n
  | n, φ, .all ψ => (universalCombineRight op (φ.liftAt 1 n) ψ).all | _, φ, ψ => op φ ψ

/-- Generic universal prenex combiner pulling outer universal quantifiers out of both operands. -/
def universalCombine
    (op : ∀ {m : ℕ}, L.BoundedFormula α m → L.BoundedFormula α m → L.BoundedFormula α m) :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula α n → L.BoundedFormula α n
  | n, .all φ, ψ => (universalCombine op φ (ψ.liftAt 1 n)).all
  | _, φ, ψ => universalCombineRight op φ ψ

/-- Syntactic conjunction of two universal bounded formulas returning a universal bounded formula.
-/
def universalInf : ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula α n → L.BoundedFormula α n :=
  universalCombine (· ⊓ ·)

theorem universalInf_def {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    universalInf φ ψ = universalCombine (· ⊓ ·) φ ψ := rfl

/-- Syntactic disjunction of two universal bounded formulas returning a universal bounded formula.
-/
def universalSup : ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula α n → L.BoundedFormula α n :=
  universalCombine (· ⊔ ·)

theorem universalSup_def {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    universalSup φ ψ = universalCombine (· ⊔ ·) φ ψ := rfl

private lemma isUniversal_universalCombineRight
    (op : ∀ {m : ℕ}, L.BoundedFormula α m → L.BoundedFormula α m → L.BoundedFormula α m)
    (hop : ∀ {m : ℕ} {a b : L.BoundedFormula α m}, a.IsQF → b.IsQF → (op a b).IsQF) :
    ∀ {n : ℕ} {φ ψ : L.BoundedFormula α n},
      φ.IsQF → ψ.IsUniversal → (universalCombineRight op φ ψ).IsUniversal
  | _, _, .all _, hφ, hψ => by cases hψ with
    | of_isQF hqf => exact absurd hqf (not_all_isQF _)
    | all hψ' => exact (isUniversal_universalCombineRight op hop hφ.liftAt hψ').all
  | _, _, .falsum, hφ, hψ | _, _, .equal _ _, hφ, hψ
  | _, _, .rel _ _, hφ, hψ | _, _, .imp _ _, hφ, hψ => by
    cases hψ with | of_isQF hqf => exact (hop hφ hqf).isUniversal

private lemma isUniversal_universalCombine
    (op : ∀ {m : ℕ}, L.BoundedFormula α m → L.BoundedFormula α m → L.BoundedFormula α m)
    (hop : ∀ {m : ℕ} {a b : L.BoundedFormula α m}, a.IsQF → b.IsQF → (op a b).IsQF) :
    ∀ {n : ℕ} {φ ψ : L.BoundedFormula α n},
      φ.IsUniversal → ψ.IsUniversal → (universalCombine op φ ψ).IsUniversal
  | _, .all _, _, hφ, hψ => by cases hφ with
    | of_isQF hqf => exact absurd hqf (not_all_isQF _)
    | all hφ' => exact (isUniversal_universalCombine op hop hφ' (isUniversal_liftAt hψ)).all
  | _, .falsum, _, hφ, hψ | _, .equal _ _, _, hφ, hψ
  | _, .rel _ _, _, hφ, hψ | _, .imp _ _, _, hφ, hψ => by
    cases hφ with | of_isQF hqf => exact isUniversal_universalCombineRight op hop hqf hψ

/-- `universalInf` preserves `IsUniversal`. -/
theorem IsUniversal.universalInf {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (hφ : φ.IsUniversal) (hψ : ψ.IsUniversal) : (universalInf φ ψ).IsUniversal :=
  isUniversal_universalCombine (· ⊓ ·) (fun ha hb ↦ ha.inf hb) hφ hψ

/-- `universalSup` preserves `IsUniversal`. -/
theorem IsUniversal.universalSup {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (hφ : φ.IsUniversal) (hψ : ψ.IsUniversal) : (universalSup φ ψ).IsUniversal :=
  isUniversal_universalCombine (· ⊔ ·) (fun ha hb ↦ ha.sup hb) hφ hψ

private lemma realize_universalCombineRight {M : Type*} [L.Structure M]
    (op : ∀ {m : ℕ}, L.BoundedFormula α m → L.BoundedFormula α m → L.BoundedFormula α m)
    (P : Prop → Prop → Prop)
    (hop : ∀ {m : ℕ} (a b : L.BoundedFormula α m) (v : α → M) (xs : Fin m → M),
      (op a b).Realize v xs ↔ P (a.Realize v xs) (b.Realize v xs))
    (hPr : ∀ (p : Prop) (q : M → Prop), P p (∀ a : M, q a) ↔ ∀ a : M, P p (q a)) :
    ∀ {n : ℕ} (φ ψ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (universalCombineRight op φ ψ).Realize v xs ↔ P (φ.Realize v xs) (ψ.Realize v xs)
  | n, φ, .all ψ, v, xs => by
    simp only [universalCombineRight, realize_all]
    refine (forall_congr' fun a ↦ ?_).trans (hPr _ _).symm
    rw [realize_universalCombineRight op P hop hPr _ _ v _, realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
  | _, φ, .falsum, v, xs | _, φ, .equal _ _, v, xs
  | _, φ, .rel _ _, v, xs | _, φ, .imp _ _, v, xs => hop φ _ v xs

private lemma realize_universalCombine {M : Type*} [L.Structure M]
    (op : ∀ {m : ℕ}, L.BoundedFormula α m → L.BoundedFormula α m → L.BoundedFormula α m)
    (P : Prop → Prop → Prop)
    (hop : ∀ {m : ℕ} (a b : L.BoundedFormula α m) (v : α → M) (xs : Fin m → M),
      (op a b).Realize v xs ↔ P (a.Realize v xs) (b.Realize v xs))
    (hPl : ∀ (p : M → Prop) (q : Prop), P (∀ a : M, p a) q ↔ ∀ a : M, P (p a) q)
    (hPr : ∀ (p : Prop) (q : M → Prop), P p (∀ a : M, q a) ↔ ∀ a : M, P p (q a)) :
    ∀ {n : ℕ} (φ ψ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (universalCombine op φ ψ).Realize v xs ↔ P (φ.Realize v xs) (ψ.Realize v xs)
  | n, .all φ, ψ, v, xs => by
    simp only [universalCombine, realize_all]
    refine (forall_congr' fun a ↦ ?_).trans (hPl _ _).symm
    rw [realize_universalCombine op P hop hPl hPr _ _ v _, realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
  | _, .falsum, ψ, v, xs | _, .equal _ _, ψ, v, xs
  | _, .rel _ _, ψ, v, xs | _, .imp _ _, ψ, v, xs =>
    realize_universalCombineRight op P hop hPr _ ψ v xs

/-- In any nonempty structure, `universalInf φ ψ` realizes `φ ∧ ψ`. -/
@[simp] theorem realize_universalInf {M : Type*} [Nonempty M] [L.Structure M] {n : ℕ}
    (φ ψ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (universalInf φ ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs :=
  realize_universalCombine (· ⊓ ·) (· ∧ ·) (fun _ _ _ _ ↦ realize_inf)
    (fun _ _ ↦ ⟨fun ⟨hp, hq⟩ a ↦ ⟨hp a, hq⟩,
      fun h ↦ ⟨fun a ↦ (h a).1, (h (Classical.arbitrary M)).2⟩⟩)
    (fun _ _ ↦ ⟨fun ⟨hp, hq⟩ a ↦ ⟨hp, hq a⟩,
      fun h ↦ ⟨(h (Classical.arbitrary M)).1, fun a ↦ (h a).2⟩⟩) φ ψ v xs

/-- In every structure, `universalSup φ ψ` realizes `φ ∨ ψ`. -/
@[simp] theorem realize_universalSup {M : Type*} [L.Structure M] {n : ℕ}
    (φ ψ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (universalSup φ ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs :=
  realize_universalCombine (· ⊔ ·) (· ∨ ·) (fun _ _ _ _ ↦ realize_sup)
    (fun _ q ↦ ⟨fun h a ↦ h.elim (fun hp ↦ Or.inl (hp a)) Or.inr,
      fun h ↦ (Classical.em q).elim Or.inr fun hnq ↦ Or.inl fun a ↦ (h a).resolve_right hnq⟩)
    (fun p _ ↦ ⟨fun h a ↦ h.elim Or.inl fun hq ↦ Or.inr (hq a),
      fun h ↦ (Classical.em p).elim Or.inl fun hnp ↦ Or.inr fun a ↦ (h a).resolve_left hnp⟩)
    φ ψ v xs

/-- Finite `Fin m` conjunction of bounded formulas built via `universalInf`. -/
def universalConjFin {L : Language} {α : Type*} {n : ℕ} :
    ∀ {m : ℕ}, (Fin m → L.BoundedFormula α n) → L.BoundedFormula α n
  | 0, _ => ⊤ | _ + 1, fs => universalInf (fs 0) (universalConjFin (fun i ↦ fs i.succ))

@[simp, grind =] theorem universalConjFin_zero {n : ℕ} (fs : Fin 0 → L.BoundedFormula α n) :
    universalConjFin fs = ⊤ := rfl

@[simp, grind =] theorem universalConjFin_succ {n m : ℕ}
    (fs : Fin (m + 1) → L.BoundedFormula α n) :
    universalConjFin fs = universalInf (fs 0) (universalConjFin (fun i ↦ fs i.succ)) := rfl

/-- `universalConjFin` of universal formulas is universal. -/
theorem IsUniversal.universalConjFin {n : ℕ} :
    ∀ {m : ℕ} {fs : Fin m → L.BoundedFormula α n},
      (∀ i, (fs i).IsUniversal) → (universalConjFin fs).IsUniversal
  | 0, _, _ => IsQF.top.isUniversal
  | _ + 1, _, hfs => .universalInf (hfs 0) (IsUniversal.universalConjFin fun i ↦ hfs i.succ)

/-- Realization of `universalConjFin fs` in any nonempty structure. -/
@[simp] theorem realize_universalConjFin {M : Type*} [Nonempty M] [L.Structure M] {n : ℕ} :
    ∀ {m : ℕ} (fs : Fin m → L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (universalConjFin fs).Realize v xs ↔ ∀ i : Fin m, (fs i).Realize v xs
  | 0, _, _, _ => by simp
  | _ + 1, fs, v, xs => by
    rw [universalConjFin_succ, realize_universalInf, realize_universalConjFin, Fin.forall_fin_succ]

/-- Finite `Fin m` disjunction of bounded formulas built via `universalSup`. -/
def universalDisjFin {L : Language} {α : Type*} {n : ℕ} :
    ∀ {m : ℕ}, (Fin m → L.BoundedFormula α n) → L.BoundedFormula α n
  | 0, _ => ⊥ | _ + 1, fs => universalSup (fs 0) (universalDisjFin (fun i ↦ fs i.succ))

@[simp, grind =] theorem universalDisjFin_zero {n : ℕ} (fs : Fin 0 → L.BoundedFormula α n) :
    universalDisjFin fs = ⊥ := rfl

@[simp, grind =] theorem universalDisjFin_succ {n m : ℕ}
    (fs : Fin (m + 1) → L.BoundedFormula α n) :
    universalDisjFin fs = universalSup (fs 0) (universalDisjFin (fun i ↦ fs i.succ)) := rfl

/-- `universalDisjFin` of universal formulas is universal. -/
theorem IsUniversal.universalDisjFin {n : ℕ} :
    ∀ {m : ℕ} {fs : Fin m → L.BoundedFormula α n},
      (∀ i, (fs i).IsUniversal) → (universalDisjFin fs).IsUniversal
  | 0, _, _ => isQF_bot.isUniversal
  | _ + 1, _, hfs => .universalSup (hfs 0) (IsUniversal.universalDisjFin fun i ↦ hfs i.succ)

/-- Realization of `universalDisjFin fs` in every structure. -/
@[simp] theorem realize_universalDisjFin {M : Type*} [L.Structure M] {n : ℕ} :
    ∀ {m : ℕ} (fs : Fin m → L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (universalDisjFin fs).Realize v xs ↔ ∃ i : Fin m, (fs i).Realize v xs
  | 0, _, _, _ => by simp
  | _ + 1, fs, v, xs => by
    rw [universalDisjFin_succ, realize_universalSup, realize_universalDisjFin, Fin.exists_fin_succ]

/-- Concrete positive witness: `∃' (∀' (&0 =' &1))` is `IsExistsForall`. -/
theorem isExistsForall_ex_all_witness :
    (∃' (∀' (&0 =' &1 : Language.empty.BoundedFormula Empty 2))).IsExistsForall :=
  .ex (.of_isUniversal (IsAtomic.equal _ _).isUniversal.all)

/-- Concrete negative witness: `∀' (∃' (&0 =' &1))` is not `IsExistsForall`. -/
theorem not_isExistsForall_all_ex_witness :
    ¬ (∀' (∃' (&0 =' &1 : Language.empty.BoundedFormula Empty 2))).IsExistsForall := by
  intro h; cases h with | of_isUniversal hu =>
    cases hu with | of_isQF hqf => exact not_all_isQF _ hqf | all hi => exact isUniversal_not_ex hi

end UniversalCombinators

end FirstOrder.Language.BoundedFormula

/-! ### 2. Universal Digit Extraction and DFA-to-$\exists\forall$ Formula Encoding -/

namespace FirstOrder.Buchi

open FirstOrder.Language FirstOrder.Language.BoundedFormula

section DigitExtraction

variable {α : Type*} {n : ℕ}

private lemma realize_relabel_castSucc_buchi (p : ℕ) (t : Language.buchi.Term (α ⊕ Fin n))
    (v : α → ℕ) (xs : Fin n → ℕ) (a : ℕ) :
    @Term.realize Language.buchi ℕ (buchiStructureNat p) _
        (Sum.elim v (Fin.snoc xs a)) (t.relabel (Sum.map id Fin.castSucc)) =
      @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) t := by
  let _ := buchiStructureNat p; rw [Term.realize_relabel]; congr 1; ext x; cases x <;> simp

private lemma realize_relabel_lift4_buchi (p : ℕ) (t : Language.buchi.Term (α ⊕ Fin n))
    (v : α → ℕ) (xs : Fin n → ℕ) (z w₁ w₂ w₃ : ℕ) :
    @Term.realize Language.buchi ℕ (buchiStructureNat p) _
        (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) w₁) w₂) w₃))
        (t.relabel (Sum.map id fun i ↦ i.castSucc.castSucc.castSucc.castSucc)) =
      @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) t := by
  let _ := buchiStructureNat p; rw [Term.realize_relabel]; congr 1; ext a; cases a <;> simp

/-- Universal Büchi formula `∀ w, t₂ + w ≠ t₁` expressing `t₁ < t₂` in `buchiStructureNat p`. -/
def ltUnivFormula (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    Language.buchi.BoundedFormula α n :=
  ∀' ∼((t₂.relabel (Sum.map id Fin.castSucc) + &(Fin.last n)) ='
    t₁.relabel (Sum.map id Fin.castSucc))

theorem ltUnivFormula_def (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    ltUnivFormula t₁ t₂ = ∀' ∼((t₂.relabel (Sum.map id Fin.castSucc) + &(Fin.last n)) ='
      t₁.relabel (Sum.map id Fin.castSucc)) := rfl

/-- `ltUnivFormula t₁ t₂` is syntactically universal. -/
theorem isUniversal_ltUnivFormula (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    (ltUnivFormula t₁ t₂).IsUniversal := (IsAtomic.equal _ _).isQF.not.isUniversal.all

/-- Realization of `ltUnivFormula t₁ t₂` in `buchiStructureNat p`. -/
@[simp] theorem realize_ltUnivFormula_buchiStructureNat (p : ℕ)
    (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) (v : α → ℕ) (xs : Fin n → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) α n (ltUnivFormula t₁ t₂) v xs ↔
      @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) t₁ <
        @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) t₂ := by
  let _ := buchiStructureNat p; rw [ltUnivFormula_def, realize_all]
  simp only [realize_not, realize_bdEqual, realize_add, buchiAdd_buchiStructureNat,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    realize_relabel_castSucc_buchi]
  refine ⟨fun h ↦ ?_, fun hlt w heq ↦ by omega⟩
  by_contra hle; rw [not_lt] at hle
  exact h (Term.realize (Sum.elim v xs) t₁ - Term.realize (Sum.elim v xs) t₂) (by omega)

/-- Universal Büchi formula `∀ w, t₂ + S(w) ≠ t₁` expressing `t₁ ≤ t₂` in `buchiStructureNat p`.
-/
def leUnivFormula (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    Language.buchi.BoundedFormula α n :=
  ∀' ∼((t₂.relabel (Sum.map id Fin.castSucc) + succTerm (&(Fin.last n))) ='
    t₁.relabel (Sum.map id Fin.castSucc))

theorem leUnivFormula_def (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    leUnivFormula t₁ t₂ = ∀' ∼((t₂.relabel (Sum.map id Fin.castSucc) +
      succTerm (&(Fin.last n))) =' t₁.relabel (Sum.map id Fin.castSucc)) := rfl

/-- `leUnivFormula t₁ t₂` is syntactically universal. -/
theorem isUniversal_leUnivFormula (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    (leUnivFormula t₁ t₂).IsUniversal := (IsAtomic.equal _ _).isQF.not.isUniversal.all

/-- Realization of `leUnivFormula t₁ t₂` in `buchiStructureNat p`. -/
@[simp] theorem realize_leUnivFormula_buchiStructureNat (p : ℕ)
    (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) (v : α → ℕ) (xs : Fin n → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) α n (leUnivFormula t₁ t₂) v xs ↔
      @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) t₁ ≤
        @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) t₂ := by
  let _ := buchiStructureNat p; rw [leUnivFormula_def, realize_all]
  simp only [realize_not, realize_bdEqual, realize_add, realize_succTerm,
    buchiAdd_buchiStructureNat, buchiSucc_buchiStructureNat, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, realize_relabel_castSucc_buchi]
  refine ⟨fun h ↦ ?_, fun hle w heq ↦ by omega⟩
  by_contra hgt; rw [not_le] at hgt
  exact h (Term.realize (Sum.elim v xs) t₁ - Term.realize (Sum.elim v xs) t₂ - 1) (by omega)

/-- Haase–Różycki universal digit-extraction formula asserting that when `uTerm` evaluates to a
power `p ^ i`, the `i`-th base-`p` digit `(x / p ^ i) % p` of `xTerm` equals `d`, constructed via
the unique modular complement `z < u ∧ (x + z = 0 ∨ u ≤ V_p(x + z))`. -/
def digitEqFormula (p : ℕ) {α : Type*} {n : ℕ}
    (xTerm uTerm : Language.buchi.Term (α ⊕ Fin n)) (d : ℕ) :
    Language.buchi.BoundedFormula α n :=
  let lift4 := Term.relabel (L := Language.buchi) (α := α ⊕ Fin n)
    (Sum.map id fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
  let x := lift4 xTerm; let u := lift4 uTerm
  let z : Language.buchi.Term (α ⊕ Fin (n + 4)) := &(Fin.last n).castSucc.castSucc.castSucc
  ((((z + succTerm (&(Fin.last (n + 1)).castSucc.castSucc)) =' u) ⊓
      (((x + z) =' 0) ⊔ ((u + &(Fin.last (n + 2)).castSucc) =' vpTerm (x + z)))).imp
    (((z =' 0).imp (∼((vpTerm (x + (p - d) • u) + succTerm (&(Fin.last (n + 3)))) =' (p • u)))) ⊓
    ((∼(z =' 0)).imp (∼((vpTerm (x + z + (p - 1 - d) • u) + succTerm (&(Fin.last (n + 3)))) ='
      (p • u)))))).all.all.all.all

/-- Definitional unfolding of `digitEqFormula`. -/
theorem digitEqFormula_def (p : ℕ) {n : ℕ} (xTerm uTerm : Language.buchi.Term (α ⊕ Fin n))
    (d : ℕ) :
    digitEqFormula p xTerm uTerm d =
      let lift4 := Term.relabel (L := Language.buchi) (α := α ⊕ Fin n)
        (Sum.map id fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
      let x := lift4 xTerm; let u := lift4 uTerm
      let z : Language.buchi.Term (α ⊕ Fin (n + 4)) := &(Fin.last n).castSucc.castSucc.castSucc
      ((((z + succTerm (&(Fin.last (n + 1)).castSucc.castSucc)) =' u) ⊓
          (((x + z) =' 0) ⊔ ((u + &(Fin.last (n + 2)).castSucc) =' vpTerm (x + z)))).imp
        (((z =' 0).imp (∼((vpTerm (x + (p - d) • u) + succTerm (&(Fin.last (n + 3)))) ='
          (p • u)))) ⊓
        ((∼(z =' 0)).imp (∼((vpTerm (x + z + (p - 1 - d) • u) + succTerm (&(Fin.last (n + 3)))) ='
          (p • u)))))).all.all.all.all := rfl

/-- `digitEqFormula p xTerm uTerm d` is syntactically universal. -/
theorem isUniversal_digitEqFormula (p : ℕ) (xTerm uTerm : Language.buchi.Term (α ⊕ Fin n))
    (d : ℕ) : (digitEqFormula p xTerm uTerm d).IsUniversal := by
  rw [digitEqFormula_def]
  exact (((IsAtomic.equal _ _).isQF.inf ((IsAtomic.equal _ _).isQF.sup
    (IsAtomic.equal _ _).isQF)).imp (((IsAtomic.equal _ _).isQF.imp
      (IsAtomic.equal _ _).isQF.not).inf ((IsAtomic.equal _ _).isQF.not.imp
        (IsAtomic.equal _ _).isQF.not))).isUniversal.all.all.all.all

private lemma modular_complement_unique {p x i z : ℕ} (hp : 2 ≤ p) :
    (z < p ^ i ∧ (x + z = 0 ∨ p ^ i ≤ Nat.powVal p (x + z))) ↔
      z = if x % p ^ i = 0 then 0 else p ^ i - x % p ^ i := by
  set u := p ^ i; have hu0 : 0 < u := Nat.pow_pos (by omega)
  have hmod_lt : x % u < u := Nat.mod_lt x hu0; have hdiv := Nat.div_add_mod x u
  constructor
  · rintro ⟨hz, h0 | hle⟩
    · simp [show x = 0 by omega, show z = 0 by omega]
    · have hpos : 0 < x + z :=
        Nat.pos_of_ne_zero fun h ↦ by rw [h, Nat.powVal_zero] at hle; omega
      obtain ⟨k, hk⟩ := (Nat.dvd_add_right (dvd_mul_right _ _)).mp (by
        have hd := (Nat.pow_dvd_iff_le_powVal hp hpos i).mpr hle
        rwa [show x + z = u * (x / u) + (x % u + z) by omega] at hd)
      have hk_lt : k < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← hk]; omega : u * k < u * 2)
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp [show x % u = 0 by omega, show z = 0 by omega]
      · have hm : x % u ≠ 0 := by omega
        simp [hm]; omega
  · rintro rfl; split_ifs with hmod
    · refine ⟨hu0, ?_⟩
      rcases eq_or_ne x 0 with rfl | hx0; · exact Or.inl rfl
      exact Or.inr ((Nat.pow_dvd_iff_le_powVal hp (Nat.pos_of_ne_zero hx0) i).mp
        (Nat.dvd_of_mod_eq_zero hmod))
    · have hsub : x % u + (u - x % u) = u := Nat.add_sub_of_le hmod_lt.le
      refine ⟨by omega, Or.inr ((Nat.pow_dvd_iff_le_powVal hp (by omega) i).mp
        ⟨x / u + 1, by change _ = u * _; linarith [hdiv, hsub]⟩)⟩

private lemma pow_succ_le_powVal_mul_iff {p q i d : ℕ} (hp : 2 ≤ p) (hd : d < p) :
    p * p ^ i ≤ Nat.powVal p ((q + (p - d)) * p ^ i) ↔ q % p = d := by
  have hp0 : 0 < p := by omega
  have hu0 : 0 < p ^ i := Nat.pow_pos hp0
  rw [← pow_succ', ← Nat.pow_dvd_iff_le_powVal hp (Nat.mul_pos (by omega) hu0) (i + 1),
    pow_succ', mul_comm p (p ^ i), mul_comm (q + (p - d)) (p ^ i), Nat.mul_dvd_mul_iff_left hu0]
  have hqm := Nat.div_add_mod q p; have hq_lt : q % p < p := Nat.mod_lt q hp0
  rw [show q + (p - d) = p * (q / p) + (q % p + (p - d)) by omega,
    Nat.dvd_add_right (dvd_mul_right _ _)]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun heq ↦ ⟨1, by omega⟩⟩
  have hk_lt : k < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← hk]; omega : p * k < p * 2)
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one] at hk; omega

private lemma digitEq_nat_iff {p x i d : ℕ} (hp : 2 ≤ p) (hd : d < p) :
    (∀ z w₁ w₂ w₃ : ℕ,
      z + (w₁ + 1) = p ^ i ∧ (x + z = 0 ∨ p ^ i + w₂ = Nat.powVal p (x + z)) →
        (z = 0 → Nat.powVal p (x + (p - d) * p ^ i) + (w₃ + 1) ≠ p * p ^ i) ∧
        (z ≠ 0 → Nat.powVal p (x + z + (p - 1 - d) * p ^ i) + (w₃ + 1) ≠ p * p ^ i)) ↔
      (x / p ^ i) % p = d := by
  set u := p ^ i; have hu0 : 0 < u := Nat.pow_pos (by omega)
  let z₀ := if x % u = 0 then 0 else u - x % u
  have hz₀ := (modular_complement_unique (x := x) (i := i) (z := z₀) hp).mpr rfl
  have hdiv := Nat.div_add_mod x u
  have hstep : ((z₀ = 0 → p * u ≤ Nat.powVal p (x + (p - d) * u)) ∧
      (z₀ ≠ 0 → p * u ≤ Nat.powVal p (x + z₀ + (p - 1 - d) * u))) ↔ (x / u) % p = d := by
    by_cases hz : z₀ = 0
    · have hm : x % u = 0 := by by_contra h; simp [z₀, h] at hz; have := Nat.mod_lt x hu0; omega
      have hx : x + (p - d) * u = (x / u + (p - d)) * u := by nlinarith
      simp only [hz, ne_eq, not_true_eq_false, forall_true_left, false_implies, and_true, hx]
      exact pow_succ_le_powVal_mul_iff hp hd
    · have hm : x % u ≠ 0 := fun h ↦ by simp [z₀, h] at hz
      have hsub : x % u + (u - x % u) = u := Nat.add_sub_of_le (Nat.mod_lt x hu0).le
      have h1 : 1 + (p - 1 - d) = p - d := by omega
      have hx : x + z₀ + (p - 1 - d) * u = (x / u + (p - d)) * u := by
        calc x + z₀ + (p - 1 - d) * u = u * (x / u) + u + (p - 1 - d) * u := by
                simp only [z₀, hm, ↓reduceIte]; linarith [hdiv, hsub]
          _ = (x / u + (1 + (p - 1 - d))) * u := by ring
          _ = (x / u + (p - d)) * u := by rw [h1]
      simp only [hz, false_implies, ne_eq, not_false_eq_true, forall_true_left, true_and, hx]
      exact pow_succ_le_powVal_mul_iff hp hd
  rw [← hstep]; refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ z w₁ w₂ w₃ ⟨hw₁, hw₂⟩ ↦ ?_⟩
  · let w₂ := if x + z₀ = 0 then 0 else Nat.powVal p (x + z₀) - u
    have hhyp : z₀ + (u - z₀ - 1 + 1) = u ∧ (x + z₀ = 0 ∨ u + w₂ = Nat.powVal p (x + z₀)) :=
      ⟨by omega, hz₀.2.elim Or.inl fun hle ↦ by
        by_cases hx0 : x + z₀ = 0; · exact Or.inl hx0
        exact Or.inr (by simp only [w₂, hx0, ↓reduceIte]; omega)⟩
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · by_contra hn; rw [not_le] at hn
      exact (h z₀ (u - z₀ - 1) w₂ (p * u - Nat.powVal p (x + (p - d) * u) - 1) hhyp).1 hz
        (by omega)
    · by_contra hn; rw [not_le] at hn
      exact (h z₀ (u - z₀ - 1) w₂ (p * u - Nat.powVal p (x + z₀ + (p - 1 - d) * u) - 1) hhyp).2
        hz (by omega)
  · obtain rfl : z = z₀ := (modular_complement_unique hp).mp
      ⟨by omega, hw₂.elim Or.inl fun hle ↦ Or.inr (by omega)⟩
    exact ⟨fun hz h ↦ by have := h0 hz; omega, fun hz h ↦ by have := h1 hz; omega⟩

/-- Realization of `digitEqFormula p xTerm uTerm d` in `buchiStructureNat p` (`2 ≤ p`, `d < p`)
when `uTerm` evaluates to `p ^ i`. -/
theorem realize_digitEqFormula_buchiStructureNat {p : ℕ} (hp : 2 ≤ p) {α : Type*} {n : ℕ}
    (xTerm uTerm : Language.buchi.Term (α ⊕ Fin n)) {d : ℕ} (hd : d < p)
    (v : α → ℕ) (xs : Fin n → ℕ) {i : ℕ}
    (hu : @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) uTerm = p ^ i) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) α n
        (digitEqFormula p xTerm uTerm d) v xs ↔
      (@Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) xTerm / p ^ i) % p =
        d := by
  let _ := buchiStructureNat p; rw [digitEqFormula_def]
  simp only [realize_all, realize_imp, realize_inf, realize_sup, realize_not, realize_bdEqual,
    realize_add, realize_succTerm, realize_vpTerm, realize_zero, realize_nsmul_buchiStructureNat,
    buchiZero_buchiStructureNat, buchiSucc_buchiStructureNat, buchiAdd_buchiStructureNat,
    buchiVp_buchiStructureNat, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, realize_relabel_lift4_buchi, hu]
  exact digitEq_nat_iff hp hd

/-- Universal Büchi formula asserting that when `uTerm` evaluates to `p ^ i`, the `i`-th base-`p`
digit of `xTerm` is different from `d`. -/
def notDigitEqFormula (p : ℕ) {α : Type*} {n : ℕ}
    (xTerm uTerm : Language.buchi.Term (α ⊕ Fin n)) (d : ℕ) :
    Language.buchi.BoundedFormula α n :=
  universalDisjFin fun c : Fin p ↦ if c.val = d then ⊥ else digitEqFormula p xTerm uTerm c.val

theorem notDigitEqFormula_def (p : ℕ) {n : ℕ} (xTerm uTerm : Language.buchi.Term (α ⊕ Fin n))
    (d : ℕ) :
    notDigitEqFormula p xTerm uTerm d = universalDisjFin fun c : Fin p ↦
      if c.val = d then ⊥ else digitEqFormula p xTerm uTerm c.val := rfl

/-- `notDigitEqFormula p xTerm uTerm d` is syntactically universal. -/
theorem isUniversal_notDigitEqFormula (p : ℕ) (xTerm uTerm : Language.buchi.Term (α ⊕ Fin n))
    (d : ℕ) : (notDigitEqFormula p xTerm uTerm d).IsUniversal := by
  rw [notDigitEqFormula_def]; refine IsUniversal.universalDisjFin fun c ↦ ?_
  split_ifs
  · exact isQF_bot.isUniversal
  · exact isUniversal_digitEqFormula p xTerm uTerm c.val

/-- Realization of `notDigitEqFormula p xTerm uTerm d` in `buchiStructureNat p` (`2 ≤ p`) when
`uTerm` evaluates to `p ^ i`. -/
theorem realize_notDigitEqFormula_buchiStructureNat {p : ℕ} (hp : 2 ≤ p) {α : Type*} {n : ℕ}
    (xTerm uTerm : Language.buchi.Term (α ⊕ Fin n)) (d : ℕ) (v : α → ℕ) (xs : Fin n → ℕ)
    {i : ℕ}
    (hu : @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) uTerm = p ^ i) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) α n
        (notDigitEqFormula p xTerm uTerm d) v xs ↔
      (@Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) xTerm / p ^ i) % p ≠
        d := by
  let _ := buchiStructureNat p; rw [notDigitEqFormula_def, realize_universalDisjFin]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hne ↦ ?_⟩
  · by_cases hcd : c.val = d; · simp [hcd] at hc
    simp only [hcd, ↓reduceIte] at hc
    exact (realize_digitEqFormula_buchiStructureNat hp xTerm uTerm c.isLt v xs hu).mp hc ▸ hcd
  · let c : Fin p := ⟨(Term.realize (Sum.elim v xs) xTerm / p ^ i) % p, Nat.mod_lt _ (by omega)⟩
    refine ⟨c, ?_⟩; simp only [show c.val ≠ d from hne, ↓reduceIte]
    exact (realize_digitEqFormula_buchiStructureNat hp xTerm uTerm c.isLt v xs hu).mpr rfl

end DigitExtraction

section DFAEncoding

private lemma realize_uTerm_pow {p n : ℕ} (v : Fin n → ℕ) (i : ℕ) :
    @Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin (n + 1))
        (Sum.elim Empty.elim (Fin.snoc v (p ^ i))) (Term.var (Sum.inr (Fin.last n))) = p ^ i := by
  let _ := buchiStructureNat p; simp [Term.realize_var]

private lemma realize_puTerm_pow {p n : ℕ} (v : Fin n → ℕ) (i : ℕ) :
    @Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin (n + 1))
        (Sum.elim Empty.elim (Fin.snoc v (p ^ i))) (p • Term.var (Sum.inr (Fin.last n))) =
      p ^ (i + 1) := by
  let _ := buchiStructureNat p; simp [realize_nsmul_buchiStructureNat, Term.realize_var, pow_succ']

/-- Universal formula `∀ u, u = 0 ∨ V_p(u) ≠ u ∨ guard ∨ body` restricting `u` to powers `p ^ i`
falsifying `guard`. -/
def forallPowGuard {n : ℕ} (guard body : Language.buchi.BoundedFormula Empty (n + 1)) :
    Language.buchi.BoundedFormula Empty n :=
  let uTerm : Language.buchi.Term (Empty ⊕ Fin (n + 1)) := &(Fin.last n)
  (universalSup (uTerm =' 0) (universalSup (∼(vpTerm uTerm =' uTerm))
    (universalSup guard body))).all

/-- Definitional unfolding of `forallPowGuard`. -/
theorem forallPowGuard_def {n : ℕ} (guard body : Language.buchi.BoundedFormula Empty (n + 1)) :
    forallPowGuard guard body =
      let uTerm : Language.buchi.Term (Empty ⊕ Fin (n + 1)) := &(Fin.last n)
      (universalSup (uTerm =' 0) (universalSup (∼(vpTerm uTerm =' uTerm))
        (universalSup guard body))).all := rfl

private lemma isUniversal_forallPowGuard {n : ℕ}
    {guard body : Language.buchi.BoundedFormula Empty (n + 1)}
    (hg : guard.IsUniversal) (hb : body.IsUniversal) : (forallPowGuard guard body).IsUniversal :=
  (IsUniversal.universalSup (IsAtomic.equal _ _).isUniversal
    (IsUniversal.universalSup (IsAtomic.equal _ _).isQF.not.isUniversal
      (IsUniversal.universalSup hg hb))).all

private lemma realize_forallPowGuard {p n : ℕ}
    (guard body : Language.buchi.BoundedFormula Empty (n + 1)) (xs : Fin n → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty n
        (forallPowGuard guard body) Empty.elim xs ↔
      ∀ u : ℕ, 0 < u → Nat.powVal p u = u →
        ¬ @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty (n + 1)
            guard Empty.elim (Fin.snoc xs u) →
        @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty (n + 1)
            body Empty.elim (Fin.snoc xs u) := by
  let _ := buchiStructureNat p; rw [forallPowGuard_def, realize_all]
  refine forall_congr' fun u ↦ ?_
  simp only [realize_universalSup, realize_not, realize_bdEqual, realize_zero, realize_vpTerm,
    buchiZero_buchiStructureNat, buchiVp_buchiStructureNat, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last]
  refine ⟨fun h hu0 hup hng ↦ h.elim (fun h0 ↦ absurd h0 hu0.ne')
    (fun h ↦ h.elim (absurd hup) (fun h ↦ h.elim (absurd · hng) id)), fun h ↦ ?_⟩
  by_cases hu0 : u = 0; · exact Or.inl hu0
  by_cases hvp : Nat.powVal p u = u
  · by_cases hg : BoundedFormula.Realize guard Empty.elim (Fin.snoc xs u)
    · exact Or.inr (Or.inr (Or.inl hg))
    · exact Or.inr (Or.inr (Or.inr (h (Nat.pos_of_ne_zero hu0) hvp hg)))
  · exact Or.inr (Or.inl hvp)

/-- Universal accepting-state check at `u = P` for `dfaBodyFormula`. -/
noncomputable def dfaAcceptFormula (p k : ℕ) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) :
    Language.buchi.BoundedFormula Empty (k + (Fintype.card σ + 1)) :=
  let m := Fintype.card σ; let e := Fintype.equivFin σ
  universalDisjFin fun i : Fin m ↦
    @ite _ (e.symm i ∈ M.accept) (Classical.propDecidable _)
      (digitEqFormula p (&(Fin.natAdd k i.castSucc)) (&(Fin.natAdd k (Fin.last m))) 1) ⊥

private lemma isUniversal_dfaAcceptFormula (p k : ℕ) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) : (dfaAcceptFormula p k M).IsUniversal := by
  refine IsUniversal.universalDisjFin fun i ↦ ?_
  split_ifs
  · exact isUniversal_digitEqFormula _ _ _ _
  · exact isQF_bot.isUniversal

private lemma realize_dfaAcceptFormula {p k : ℕ} (hp : 2 ≤ p) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) (v : Fin k → ℕ) (zs : Fin (Fintype.card σ + 1) → ℕ)
    {r : ℕ} (hr : zs (Fin.last (Fintype.card σ)) = p ^ r) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty
        (k + (Fintype.card σ + 1)) (dfaAcceptFormula p k M) Empty.elim (Fin.append v zs) ↔
      ∃ q ∈ M.accept, (zs ((Fintype.equivFin σ q).castSucc) /
        zs (Fin.last (Fintype.card σ))) % p = 1 := by
  let _ := buchiStructureNat p; have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
  let m := Fintype.card σ; let e := Fintype.equivFin σ
  have hP_pow : @Term.realize Language.buchi ℕ (buchiStructureNat p) _
      (Sum.elim Empty.elim (Fin.append v zs)) (&(Fin.natAdd k (Fin.last m))) = p ^ r := by
    rw [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.append_right, hr]
  rw [dfaAcceptFormula, realize_universalDisjFin]; constructor
  · rintro ⟨i, hi⟩; by_cases hacc : e.symm i ∈ M.accept
    · rw [ite_eq_left hacc, realize_digitEqFormula_buchiStructureNat hp _ _ hp1 _ _ hP_pow] at hi
      simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.append_right] at hi
      exact ⟨e.symm i, hacc, by rw [hr, Equiv.apply_symm_apply]; exact hi⟩
    · rw [ite_eq_right hacc] at hi; exact False.elim hi
  · rintro ⟨q, hacc, hdig⟩; refine ⟨e q, ?_⟩
    have hacc' : e.symm (e q) ∈ M.accept := by simpa using hacc
    rw [ite_eq_left hacc', realize_digitEqFormula_buchiStructureNat hp _ _ hp1 _ _ hP_pow]
    simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.append_right]
    simpa [hr] using hdig

/-- Universal one-hot state-indicator constraint across all powers `u = p ^ i ≤ P`. -/
noncomputable def dfaOneHotFormula (p k : ℕ) (σ : Type*) [Fintype σ] :
    Language.buchi.BoundedFormula Empty (k + (Fintype.card σ + 1)) :=
  let m := Fintype.card σ
  let lift1 := Term.relabel (L := Language.buchi) (α := Empty ⊕ Fin (k + (m + 1)))
    (Sum.map id Fin.castSucc)
  let uTerm : Language.buchi.Term (Empty ⊕ Fin (k + (m + 1) + 1)) := &(Fin.last (k + (m + 1)))
  forallPowGuard (ltUnivFormula (lift1 (&(Fin.natAdd k (Fin.last m)))) uTerm)
    (universalDisjFin fun i : Fin m ↦
      universalInf (digitEqFormula p (lift1 (&(Fin.natAdd k i.castSucc))) uTerm 1)
        (universalConjFin fun j : Fin m ↦
          if j = i then ⊤ else digitEqFormula p (lift1 (&(Fin.natAdd k j.castSucc))) uTerm 0))

private lemma isUniversal_dfaOneHotFormula (p k : ℕ) (σ : Type*) [Fintype σ] :
    (dfaOneHotFormula p k σ).IsUniversal := by
  refine isUniversal_forallPowGuard (isUniversal_ltUnivFormula _ _)
    (IsUniversal.universalDisjFin fun i ↦ IsUniversal.universalInf
      (isUniversal_digitEqFormula _ _ _ _) (IsUniversal.universalConjFin fun j ↦ ?_))
  split_ifs
  · exact IsQF.top.isUniversal
  · exact isUniversal_digitEqFormula _ _ _ _

private lemma realize_dfaOneHotFormula {p k : ℕ} (hp : 2 ≤ p) {σ : Type*} [Fintype σ]
    (v : Fin k → ℕ) (zs : Fin (Fintype.card σ + 1) → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty
        (k + (Fintype.card σ + 1)) (dfaOneHotFormula p k σ) Empty.elim (Fin.append v zs) ↔
      ∀ u : ℕ, 0 < u → Nat.powVal p u = u → u ≤ zs (Fin.last (Fintype.card σ)) →
        ∃ q : σ, (zs (Fintype.equivFin σ q).castSucc / u) % p = 1 ∧
          ∀ q' : σ, q' ≠ q → (zs (Fintype.equivFin σ q').castSucc / u) % p = 0 := by
  let _ := buchiStructureNat p; have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  let e := Fintype.equivFin σ
  rw [dfaOneHotFormula, realize_forallPowGuard]
  simp only [realize_ltUnivFormula_buchiStructureNat, realize_relabel_castSucc_buchi,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.append_right, not_lt]
  refine forall_congr' fun u ↦ forall₃_congr fun hu0 hupow _ ↦ ?_
  obtain ⟨i, rfl⟩ := (Nat.powVal_eq_self_iff hp hu0).mp hupow
  have hu_val := realize_uTerm_pow (p := p) (Fin.append v zs) i
  have hdig (c : ℕ) (hc : c < p) (j : Fin (Fintype.card σ)) :
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty _
          (digitEqFormula p (Term.relabel (Sum.map id Fin.castSucc)
              (Term.var (Sum.inr (Fin.natAdd k j.castSucc))))
            (Term.var (Sum.inr (Fin.last (k + (Fintype.card σ + 1))))) c)
          Empty.elim (Fin.snoc (Fin.append v zs) (p ^ i)) ↔
        (zs j.castSucc / p ^ i) % p = c := by
    rw [realize_digitEqFormula_buchiStructureNat hp _ _ hc _ _ hu_val,
      realize_relabel_castSucc_buchi]
    simp [Term.realize_var]
  rw [realize_universalDisjFin]; constructor
  · rintro ⟨i₀, hi₀⟩; rw [realize_universalInf, hdig 1 hp1 i₀, realize_universalConjFin] at hi₀
    refine ⟨e.symm i₀, by rw [Equiv.apply_symm_apply]; exact hi₀.1, fun q' hne ↦ ?_⟩
    have hje : e q' ≠ i₀ := fun heq ↦ hne (by rw [← heq, e.symm_apply_apply])
    have hj := hi₀.2 (e q'); rw [ite_eq_right hje, hdig 0 hp0] at hj; exact hj
  · rintro ⟨q, hq1, hq0⟩; refine ⟨e q, ?_⟩
    rw [realize_universalInf, hdig 1 hp1 (e q), realize_universalConjFin]
    refine ⟨hq1, fun j ↦ ?_⟩
    by_cases hje : j = e q
    · rw [ite_eq_left hje]; exact realize_top.mpr trivial
    · rw [ite_eq_right hje, hdig 0 hp0, ← Equiv.apply_symm_apply e j]
      exact hq0 (e.symm j) (fun heq ↦ hje (by rw [← heq, e.apply_symm_apply]))

/-- Universal transition-step constraint across all powers `u = p ^ i < P`. -/
noncomputable def dfaStepFormula (p k : ℕ) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) :
    Language.buchi.BoundedFormula Empty (k + (Fintype.card σ + 1)) :=
  let m := Fintype.card σ; let e := Fintype.equivFin σ
  let lift1 := Term.relabel (L := Language.buchi) (α := Empty ⊕ Fin (k + (m + 1)))
    (Sum.map id Fin.castSucc)
  let uTerm : Language.buchi.Term (Empty ⊕ Fin (k + (m + 1) + 1)) := &(Fin.last (k + (m + 1)))
  let eTrans := Fintype.equivFin (Fin m × (Fin k → Fin p))
  forallPowGuard (leUnivFormula (lift1 (&(Fin.natAdd k (Fin.last m)))) uTerm)
    (universalConjFin fun idx : Fin (Fintype.card (Fin m × (Fin k → Fin p))) ↦
      let q := e.symm (eTrans.symm idx).1; let a := (eTrans.symm idx).2
      universalSup (notDigitEqFormula p (lift1 (&(Fin.natAdd k (e q).castSucc))) uTerm 1)
        (universalSup (universalDisjFin fun j : Fin k ↦
            notDigitEqFormula p (lift1 (&(Fin.castAdd (m + 1) j))) uTerm (a j).val)
          (digitEqFormula p (lift1 (&(Fin.natAdd k (e (M.step q a)).castSucc))) (p • uTerm) 1)))

private lemma isUniversal_dfaStepFormula (p k : ℕ) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) : (dfaStepFormula p k M).IsUniversal :=
  isUniversal_forallPowGuard (isUniversal_leUnivFormula _ _) (IsUniversal.universalConjFin fun _ ↦
    IsUniversal.universalSup (isUniversal_notDigitEqFormula _ _ _ _)
      (IsUniversal.universalSup
        (IsUniversal.universalDisjFin fun _ ↦ isUniversal_notDigitEqFormula _ _ _ _)
        (isUniversal_digitEqFormula _ _ _ _)))

private lemma realize_dfaStepFormula {p k : ℕ} (hp : 2 ≤ p) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) (v : Fin k → ℕ) (zs : Fin (Fintype.card σ + 1) → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty
        (k + (Fintype.card σ + 1)) (dfaStepFormula p k M) Empty.elim (Fin.append v zs) ↔
      ∀ u : ℕ, 0 < u → Nat.powVal p u = u → u < zs (Fin.last (Fintype.card σ)) →
        ∀ (q : σ) (a : Fin k → Fin p),
          (zs (Fintype.equivFin σ q).castSucc / u) % p = 1 →
          (∀ j : Fin k, (v j / u) % p = (a j).val) →
            (zs (Fintype.equivFin σ (M.step q a)).castSucc / (p * u)) % p = 1 := by
  let _ := buchiStructureNat p; have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
  let m := Fintype.card σ; let e := Fintype.equivFin σ
  let eTrans := Fintype.equivFin (Fin m × (Fin k → Fin p))
  rw [dfaStepFormula, realize_forallPowGuard]
  simp only [realize_leUnivFormula_buchiStructureNat, realize_relabel_castSucc_buchi,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.append_right, not_le]
  refine forall_congr' fun u ↦ forall₃_congr fun hu0 hupow _ ↦ ?_
  obtain ⟨i, rfl⟩ := (Nat.powVal_eq_self_iff hp hu0).mp hupow
  have hu_val := realize_uTerm_pow (p := p) (Fin.append v zs) i
  have hpu_val := realize_puTerm_pow (p := p) (Fin.append v zs) i
  have hcell (q : σ) (a : Fin k → Fin p) :
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty _
          (universalSup (notDigitEqFormula p (Term.relabel (Sum.map id Fin.castSucc)
              (Term.var (Sum.inr (Fin.natAdd k (e q).castSucc))))
              (Term.var (Sum.inr (Fin.last (k + (Fintype.card σ + 1))))) 1)
            (universalSup (universalDisjFin fun j : Fin k ↦ notDigitEqFormula p
                (Term.relabel (Sum.map id Fin.castSucc)
                  (Term.var (Sum.inr (Fin.castAdd (Fintype.card σ + 1) j))))
                (Term.var (Sum.inr (Fin.last (k + (Fintype.card σ + 1))))) (a j).val)
              (digitEqFormula p (Term.relabel (Sum.map id Fin.castSucc)
                (Term.var (Sum.inr (Fin.natAdd k (e (M.step q a)).castSucc))))
                (p • Term.var (Sum.inr (Fin.last (k + (Fintype.card σ + 1))))) 1)))
          Empty.elim (Fin.snoc (Fin.append v zs) (p ^ i)) ↔
        ((zs (e q).castSucc / p ^ i) % p = 1 → (∀ j : Fin k, (v j / p ^ i) % p = (a j).val) →
          (zs (e (M.step q a)).castSucc / (p * p ^ i)) % p = 1) := by
    simp only [realize_universalSup, realize_universalDisjFin]
    rw [realize_notDigitEqFormula_buchiStructureNat hp _ _ _ _ _ hu_val,
      realize_digitEqFormula_buchiStructureNat hp _ _ hp1 _ _ hpu_val]
    simp only [realize_notDigitEqFormula_buchiStructureNat hp _ _ _ _ _ hu_val,
      realize_relabel_castSucc_buchi, Term.realize_var, Sum.elim_inr,
      Fin.append_right, Fin.append_left, pow_succ']
    by_cases h1 : (zs (e q).castSucc / p ^ i) % p = 1
    · by_cases h2 : ∀ j : Fin k, (v j / p ^ i) % p = (a j).val
      · exact ⟨fun h _ _ ↦ h.elim (absurd h1) (fun h ↦ h.elim
          (fun ⟨j, hj⟩ ↦ absurd (h2 j) hj) id), fun h ↦ Or.inr (Or.inr (h h1 h2))⟩
      · exact ⟨fun _ _ h2' ↦ absurd h2' h2, fun _ ↦ Or.inr (Or.inl (not_forall.mp h2))⟩
    · exact ⟨fun _ h1' ↦ absurd h1' h1, fun _ ↦ Or.inl h1⟩
  rw [realize_universalConjFin]; refine ⟨fun h q a ↦ ?_, fun h idx ↦ (hcell _ _).mpr (h _ _)⟩
  have hqa := h (eTrans (e q, a)); rw [eTrans.symm_apply_apply, e.symm_apply_apply] at hqa
  exact (hcell q a).mp hqa

/-- Universal matrix formula of `dfaExistsForallFormula p k M` over bound variables
`Fin (k + (Fintype.card σ + 1))` representing `v : Fin k → ℕ`, `P = p ^ r`, and `(z_q)_{q : σ}`.
-/
noncomputable def dfaBodyFormula (p k : ℕ) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) :
    Language.buchi.BoundedFormula Empty (k + (Fintype.card σ + 1)) :=
  let m := Fintype.card σ; let e := Fintype.equivFin σ
  let varP : Language.buchi.Term (Empty ⊕ Fin (k + (m + 1))) := &(Fin.natAdd k (Fin.last m))
  universalInf (∼(varP =' 0)) (universalInf (vpTerm varP =' varP) (universalInf
    (universalConjFin fun j : Fin k ↦ ltUnivFormula (&(Fin.castAdd (m + 1) j)) varP)
    (universalInf (digitEqFormula p (&(Fin.natAdd k (e M.start).castSucc)) 1 1)
      (universalInf (dfaAcceptFormula p k M)
        (universalInf (dfaOneHotFormula p k σ) (dfaStepFormula p k M))))))

/-- `dfaBodyFormula p k M` is syntactically universal. -/
theorem isUniversal_dfaBodyFormula (p k : ℕ) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) : (dfaBodyFormula p k M).IsUniversal :=
  IsUniversal.universalInf (IsAtomic.equal _ _).isQF.not.isUniversal
    (IsUniversal.universalInf (IsAtomic.equal _ _).isUniversal
      (IsUniversal.universalInf (IsUniversal.universalConjFin fun _ ↦ isUniversal_ltUnivFormula _ _)
        (IsUniversal.universalInf (isUniversal_digitEqFormula _ _ _ _)
          (IsUniversal.universalInf (isUniversal_dfaAcceptFormula p k M)
            (IsUniversal.universalInf (isUniversal_dfaOneHotFormula p k σ)
              (isUniversal_dfaStepFormula p k M))))))

/-- Haase–Różycki $\exists\forall$ Büchi formula over `Fin k` equivalent in `buchiStructureNat p`
(`2 ≤ p`) to acceptance of a base-`p` word decoding to `v` by `M : DFA (Fin k → Fin p) σ`. -/
noncomputable def dfaExistsForallFormula (p k : ℕ) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) : Language.buchi.BoundedFormula Empty k :=
  exsN (Fintype.card σ + 1) (dfaBodyFormula p k M)

theorem dfaExistsForallFormula_def (p k : ℕ) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) :
    dfaExistsForallFormula p k M = exsN (Fintype.card σ + 1) (dfaBodyFormula p k M) := rfl

/-- `dfaExistsForallFormula p k M` is syntactically an $\exists\forall$-formula (`IsExistsForall`).
-/
theorem isExistsForall_dfaExistsForallFormula (p k : ℕ) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) : (dfaExistsForallFormula p k M).IsExistsForall :=
  (isUniversal_dfaBodyFormula p k M).exsN

private lemma evalTupleWord_div_pow_mod {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (w : List (Fin k → Fin p)) {i : ℕ} (hi : i < w.length) (j : Fin k) :
    (Nat.evalTupleWord p w j / p ^ i) % p = (w[i] j).val := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih => cases i with
    | zero =>
      rw [Nat.evalTupleWord_cons, pow_zero, Nat.div_one, List.getElem_cons_zero,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a j).isLt]
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      rw [Nat.evalTupleWord_cons, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (a j).isLt, zero_add,
        List.getElem_cons_succ]; exact ih hi

private lemma mul_sum_range (p : ℕ) (g : ℕ → ℕ) :
    ∀ N : ℕ, p * ∑ i ∈ Finset.range N, g i = ∑ i ∈ Finset.range N, p * g i
  | 0 => by simp
  | N + 1 => by rw [Finset.sum_range_succ, mul_add, mul_sum_range p g N, Finset.sum_range_succ]

private lemma sum_digits_div_pow_mod {p : ℕ} (hp : 2 ≤ p) :
    ∀ {j N : ℕ} (f : ℕ → ℕ) (_ : ∀ i, f i < p) (_ : j < N),
      ((∑ i ∈ Finset.range N, f i * p ^ i) / p ^ j) % p = f j
  | 0, N + 1, f, hf, _ => by
    rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.div_one]
    have hmul : ∑ i ∈ Finset.range N, f (i + 1) * p ^ (i + 1) =
        p * ∑ i ∈ Finset.range N, f (i + 1) * p ^ i := by
      rw [mul_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']; ring
    rw [hmul, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
  | j + 1, N + 1, f, hf, hj => by
    have hmul : ∑ i ∈ Finset.range (N + 1), f i * p ^ i =
        p * ∑ i ∈ Finset.range N, f (i + 1) * p ^ i + f 0 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, mul_sum_range]
      refine congrArg (· + f 0) (Finset.sum_congr rfl fun i _ ↦ ?_); rw [pow_succ']; ring
    rw [hmul, add_comm _ (f 0), pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (hf 0), zero_add]
    exact sum_digits_div_pow_mod hp _ (fun i ↦ hf (i + 1)) (Nat.lt_of_succ_lt_succ hj)

private lemma realize_dfaBodyFormula_iff {p k : ℕ} (hp : 2 ≤ p) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) (v : Fin k → ℕ) (zs : Fin (Fintype.card σ + 1) → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty
        (k + (Fintype.card σ + 1)) (dfaBodyFormula p k M) Empty.elim (Fin.append v zs) ↔
      (0 < zs (Fin.last (Fintype.card σ)) ∧
        Nat.powVal p (zs (Fin.last (Fintype.card σ))) = zs (Fin.last (Fintype.card σ))) ∧
      (∀ j : Fin k, v j < zs (Fin.last (Fintype.card σ))) ∧
      (zs (Fintype.equivFin σ M.start).castSucc % p = 1) ∧
      (∃ q ∈ M.accept, (zs (Fintype.equivFin σ q).castSucc /
        zs (Fin.last (Fintype.card σ))) % p = 1) ∧
      (∀ u : ℕ, 0 < u → Nat.powVal p u = u → u ≤ zs (Fin.last (Fintype.card σ)) →
        ∃ q : σ, (zs (Fintype.equivFin σ q).castSucc / u) % p = 1 ∧
          ∀ q' : σ, q' ≠ q → (zs (Fintype.equivFin σ q').castSucc / u) % p = 0) ∧
      (∀ u : ℕ, 0 < u → Nat.powVal p u = u → u < zs (Fin.last (Fintype.card σ)) →
        ∀ (q : σ) (a : Fin k → Fin p), (zs (Fintype.equivFin σ q).castSucc / u) % p = 1 →
          (∀ j : Fin k, (v j / u) % p = (a j).val) →
            (zs (Fintype.equivFin σ (M.step q a)).castSucc / (p * u)) % p = 1) := by
  let _ := buchiStructureNat p; have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
  have h1_val : @Term.realize Language.buchi ℕ (buchiStructureNat p)
      (Empty ⊕ Fin (k + (Fintype.card σ + 1)))
      (Sum.elim Empty.elim (Fin.append v zs)) 1 = p ^ 0 := by simp
  rw [dfaBodyFormula]
  simp only [realize_universalInf, realize_not, realize_bdEqual, realize_zero, realize_vpTerm,
    buchiZero_buchiStructureNat, buchiVp_buchiStructureNat, realize_universalConjFin,
    realize_ltUnivFormula_buchiStructureNat, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.append_left, Fin.append_right, ne_eq]
  rw [realize_digitEqFormula_buchiStructureNat hp _ _ hp1 _ _ h1_val]
  simp only [Term.realize_var, Sum.elim_inr, Fin.append_right, pow_zero, Nat.div_one,
    realize_dfaOneHotFormula hp, realize_dfaStepFormula hp]
  refine ⟨fun ⟨hPos, hPow, hB, hS, hA, hO, hSt⟩ ↦ ?_, fun ⟨⟨hPos, hPow⟩, hB, hS, hA, hO, hSt⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := (Nat.powVal_eq_self_iff hp (Nat.pos_of_ne_zero hPos)).mp hPow
    exact ⟨⟨Nat.pos_of_ne_zero hPos, hPow⟩, hB, hS, (realize_dfaAcceptFormula hp M v zs hr).mp hA,
      hO, hSt⟩
  · obtain ⟨r, hr⟩ := (Nat.powVal_eq_self_iff hp hPos).mp hPow
    exact ⟨hPos.ne', hPow, hB, hS, (realize_dfaAcceptFormula hp M v zs hr).mpr hA, hO, hSt⟩

/-- **Automaton-to-$\exists\forall$-formula theorem**: in `buchiStructureNat p` (`2 ≤ p`),
`dfaExistsForallFormula p k M` holds on `v : Fin k → ℕ` if and only if some base-`p` word
accepted by `M` decodes to `v`. -/
theorem realize_dfaExistsForallFormula {p k : ℕ} (hp : 2 ≤ p) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) (v : Fin k → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k
        (dfaExistsForallFormula p k M) Empty.elim v ↔
      ∃ w : List (Fin k → Fin p), w ∈ M.accepts ∧ Nat.evalTupleWord p w = v := by
  classical
  let _ := buchiStructureNat p; have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  let m := Fintype.card σ; let e := Fintype.equivFin σ
  rw [dfaExistsForallFormula_def, realize_exsN]; constructor
  · rintro ⟨zs, hbody⟩
    obtain ⟨⟨hPpos, hPpow⟩, hBounds, hStart, ⟨q_acc, hq_acc, hq_acc_dig⟩, hOneHot, hStep⟩ :=
      (realize_dfaBodyFormula_iff hp M v zs).mp hbody
    obtain ⟨r, hr⟩ := (Nat.powVal_eq_self_iff hp hPpos).mp hPpow
    obtain ⟨w, hwlen, hweq⟩ :=
      Nat.exists_evalTupleWord_eq_of_forall_lt_pow hp (fun j ↦ hr ▸ hBounds j)
    have hrun : ∀ i : ℕ, i ≤ r → (zs (e (M.eval (w.take i))).castSucc / p ^ i) % p = 1 := by
      intro i hi; induction i with
      | zero => simpa using hStart
      | succ i ih =>
        have hi_lt : i < w.length := by omega
        have htake : w.take (i + 1) = w.take i ++ [(w[i])] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi_lt]; rfl
        rw [htake, DFA.eval_append_singleton, pow_succ']
        exact hStep (p ^ i) (Nat.pow_pos hp0) (Nat.powVal_pow hp i)
          (by rw [hr]; exact Nat.pow_lt_pow_right hp1 (by omega)) (M.eval (w.take i)) w[i]
          (ih (by omega)) (fun j ↦ by rw [← hweq]; exact evalTupleWord_div_pow_mod hp w hi_lt j)
    have hrun_r : (zs (e (M.eval w)).castSucc / zs (Fin.last m)) % p = 1 := by
      have h := hrun r le_rfl; rw [show w.take r = w from hwlen ▸ List.take_length, ← hr] at h
      exact h
    obtain ⟨q₀, _, hq₀0⟩ := hOneHot (zs (Fin.last m)) hPpos hPpow le_rfl
    have heval_eq : M.eval w = q₀ := by
      by_contra hne; have h0 := hq₀0 (M.eval w) hne; rw [h0] at hrun_r; omega
    have hacc_eq : q_acc = q₀ := by
      by_contra hne; have h0 := hq₀0 q_acc hne; rw [h0] at hq_acc_dig; omega
    exact ⟨w, by rw [DFA.mem_accepts, heval_eq, ← hacc_eq]; exact hq_acc, hweq⟩
  · rintro ⟨w, hw_acc, rfl⟩; let r := w.length
    let z : σ → ℕ := fun q ↦ ∑ i ∈ Finset.range (r + 1),
      if M.eval (w.take i) = q then p ^ i else 0
    let zs : Fin (m + 1) → ℕ := Fin.snoc (fun i : Fin m ↦ z (e.symm i)) (p ^ r)
    refine ⟨zs, (realize_dfaBodyFormula_iff hp M (Nat.evalTupleWord p w) zs).mpr ?_⟩
    have hz_eq (q : σ) : zs (e q).castSucc = z q := by simp [zs, Fin.snoc_castSucc]
    have hz_dig (q : σ) {i : ℕ} (hi : i ≤ r) :
        (z q / p ^ i) % p = if M.eval (w.take i) = q then 1 else 0 := by
      have hsum : z q = ∑ j ∈ Finset.range (r + 1),
          (if M.eval (w.take j) = q then 1 else 0) * p ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hsum]; exact sum_digits_div_pow_mod hp _ (fun j ↦ by split_ifs <;> omega) (by omega)
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [show zs (Fin.last (Fintype.card σ)) = p ^ r from Fin.snoc_last _ _]
    refine ⟨⟨Nat.pow_pos hp0, Nat.powVal_pow hp r⟩, fun j ↦ Nat.evalTupleWord_lt_pow hp w j,
      ?_, ⟨M.eval w, hw_acc, ?_⟩, ?_, ?_⟩
    · rw [hz_eq, ← Nat.div_one (z M.start), ← pow_zero p, hz_dig M.start (Nat.zero_le r)]; simp
    · rw [hz_eq, hz_dig (M.eval w) le_rfl]; simp [r]
    · intro u hu0 hupow huP; obtain ⟨i, rfl⟩ := (Nat.powVal_eq_self_iff hp hu0).mp hupow
      have hir : i ≤ r := (Nat.pow_le_pow_iff_right hp1).mp huP
      exact ⟨M.eval (w.take i), by rw [hz_eq, hz_dig _ hir]; simp,
        fun q' hne ↦ by rw [hz_eq, hz_dig _ hir]; simp [hne.symm]⟩
    · intro u hu0 hupow huP q a hzq hva
      obtain ⟨i, rfl⟩ := (Nat.powVal_eq_self_iff hp hu0).mp hupow
      have hir : i < r := (Nat.pow_lt_pow_iff_right hp1).mp huP
      rw [hz_eq, hz_dig q hir.le] at hzq
      have hq : M.eval (w.take i) = q := by
        by_contra hne; simp only [hne, ↓reduceIte] at hzq; omega
      have ha : a = w[i] := funext fun j ↦ by
        have hvj := hva j; rw [evalTupleWord_div_pow_mod hp w hir j] at hvj; exact Fin.ext hvj.symm
      have htake : w.take (i + 1) = w.take i ++ [(w[i])] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hir]; rfl
      rw [hz_eq, ← pow_succ', hz_dig (M.step q a) hir,
        ← (show M.eval (w.take (i + 1)) = M.step q a by
          rw [htake, DFA.eval_append_singleton, hq, ha])]
      simp [Nat.succ_eq_add_one]

/-- If `M` recognizes `Nat.buchiLanguage p A` (`2 ≤ p`), then `dfaExistsForallFormula p k M`
defines `A` in `buchiStructureNat p`. -/
theorem mem_iff_realize_dfaExistsForallFormula {p k : ℕ} (hp : 2 ≤ p) {σ : Type*} [Fintype σ]
    (M : DFA (Fin k → Fin p) σ) (A : Set (Fin k → ℕ))
    (hM : M.accepts = Nat.buchiLanguage p A) (v : Fin k → ℕ) :
    v ∈ A ↔
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k
        (dfaExistsForallFormula p k M) Empty.elim v := by
  rw [realize_dfaExistsForallFormula hp M v]; constructor
  · intro hv; let m : ℕ := Finset.univ.sup fun j : Fin k ↦ (Nat.digits p (v j)).length
    have hlt : ∀ j : Fin k, v j < p ^ m := fun j ↦
      (Nat.lt_base_pow_length_digits hp).trans_le (Nat.pow_le_pow_right (by omega)
        (Finset.le_sup (f := fun j : Fin k ↦ (Nat.digits p (v j)).length) (Finset.mem_univ j)))
    obtain ⟨w, _, hweq⟩ := Nat.exists_evalTupleWord_eq_of_forall_lt_pow hp hlt
    exact ⟨w, by rw [hM, Nat.mem_buchiLanguage_iff, hweq]; exact hv, hweq⟩
  · rintro ⟨w, hw, rfl⟩; exact (Nat.mem_buchiLanguage_iff p A _).mp (hM ▸ hw)

end DFAEncoding

/-! ### 3. Parameter Elimination and the Büchi–Bruyère Theorem -/

section BuchiBruyere

private lemma realize_subst_natCast_elim {p k : ℕ} (S : Set ℕ)
    (φ : Language.buchi.Formula (S ⊕ Fin k)) (v : Fin k → ℕ) :
    let tf : S ⊕ Fin k → Language.buchi.Term (Fin k) :=
      Sum.elim (fun a ↦ (a.val : Language.buchi.Term (Fin k))) Term.var
    @Formula.Realize Language.buchi ℕ (buchiStructureNat p) (Fin k) (φ.subst tf) v ↔
      @Formula.Realize Language.buchi ℕ (buchiStructureNat p) (S ⊕ Fin k) φ
        (Sum.elim Subtype.val v) := by
  let _ := buchiStructureNat p; intro tf
  rw [Formula.Realize, Formula.Realize, BoundedFormula.realize_subst]
  have hfun : (fun x : S ⊕ Fin k ↦ Term.realize v (tf x)) = Sum.elim Subtype.val v := by
    ext x; cases x <;> simp [tf, realize_natCast_buchiStructureNat, Term.realize_var]
  rw [hfun]

/-- Parameter elimination in `buchiStructureNat p`: a subset of `Fin k → ℕ` is definable over
arbitrary parameters `S : Set ℕ` if and only if it is `∅`-definable. -/
theorem definable_buchi_iff_definable_empty (S : Set ℕ) (p : ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) :
    @Set.Definable ℕ S Language.buchi (buchiStructureNat p) (Fin k) A ↔
      @Set.Definable ℕ ∅ Language.buchi (buchiStructureNat p) (Fin k) A := by
  let _ := buchiStructureNat p
  refine ⟨fun hS ↦ ?_, fun hE ↦ Set.Definable.mono hE (Set.empty_subset S)⟩
  rw [Set.definable_iff_exists_formula_sum] at hS; obtain ⟨φ, rfl⟩ := hS
  rw [Set.empty_definable_iff]
  exact ⟨φ.subst (Sum.elim (fun a ↦ (a.val : Language.buchi.Term (Fin k))) Term.var),
    by ext v; exact (realize_subst_natCast_elim S φ v).symm⟩

/-- **Büchi–Bruyère theorem** ($\emptyset$-definable form, `2 ≤ p`): a subset of `Fin k → ℕ` is
$\emptyset$-definable in `buchiStructureNat p` if and only if it is `p`-recognizable. -/
theorem definable_buchi_empty_iff_isPRecognizable {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (A : Set (Fin k → ℕ)) :
    @Set.Definable ℕ ∅ Language.buchi (buchiStructureNat p) (Fin k) A ↔
      Nat.IsPRecognizable p A := by
  let _ := buchiStructureNat p; constructor
  · intro h; rw [Set.empty_definable_iff] at h; obtain ⟨φ, rfl⟩ := h
    let ψ : Language.buchi.BoundedFormula Empty k := BoundedFormula.relabel Sum.inr φ
    have hset : Set.ofPred (Formula.Realize (M := ℕ) φ) =
        {v : Fin k → ℕ | BoundedFormula.Realize ψ Empty.elim v} := by
      ext v; simp only [Set.mem_ofPred_eq, ψ, Formula.realize_relabel_sumInr]
    rw [hset]; exact isPRecognizable_realize hp k ψ
  · intro hrec; rw [Nat.isPRecognizable_def] at hrec; obtain ⟨σ, _, M, hM⟩ := hrec
    let e₀ : Empty ⊕ Fin k ≃ Fin k :=
      ⟨Sum.elim Empty.elim id, Sum.inr, fun | .inl e => e.elim | .inr _ => rfl, fun _ ↦ rfl⟩
    let φ : Language.buchi.Formula (Fin k) :=
      BoundedFormula.relabelEquiv e₀ (dfaExistsForallFormula p k M).toFormula
    rw [Set.empty_definable_iff]; refine ⟨φ, ?_⟩; ext v
    simp only [Set.mem_ofPred_eq, φ, Formula.Realize, BoundedFormula.realize_relabelEquiv]
    rw [← Formula.Realize, BoundedFormula.realize_toFormula]
    have h1 : (v ∘ e₀) ∘ Sum.inl = Empty.elim := Subsingleton.elim _ _
    have h2 : (v ∘ e₀) ∘ Sum.inr = v := rfl
    rw [h1, h2, mem_iff_realize_dfaExistsForallFormula hp M A hM v]

/-- **Büchi–Bruyère theorem** (general parameter set `S`, `2 ≤ p`): a subset of `Fin k → ℕ` is
`S`-definable in `buchiStructureNat p` if and only if it is `p`-recognizable. -/
theorem definable_buchi_iff_isPRecognizable (S : Set ℕ) {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (A : Set (Fin k → ℕ)) :
    @Set.Definable ℕ S Language.buchi (buchiStructureNat p) (Fin k) A ↔
      Nat.IsPRecognizable p A :=
  (definable_buchi_iff_definable_empty S p A).trans (definable_buchi_empty_iff_isPRecognizable hp A)

/-- Unary specialization of the Büchi–Bruyère theorem (`Set.Definable₁`). -/
theorem definable₁_buchi_iff_isPRecognizable (S : Set ℕ) {p : ℕ} (hp : 2 ≤ p) (A : Set ℕ) :
    @Set.Definable₁ ℕ S Language.buchi (buchiStructureNat p) A ↔
      Nat.IsPRecognizable p {v : Fin 1 → ℕ | v 0 ∈ A} :=
  definable_buchi_iff_isPRecognizable S hp {v : Fin 1 → ℕ | v 0 ∈ A}

end BuchiBruyere

/-! ### 4. Haase–Różycki $\exists\forall$-Normal Form -/

section HaaseRozycki

/-- **Haase–Różycki $\exists\forall$ normal form** (`2 ≤ p`): every Büchi bounded formula over
`Empty` and `Fin k` is equivalent in `buchiStructureNat p` to an `IsExistsForall` formula. -/
theorem exists_isExistsForall_equiv_buchi {p : ℕ} (hp : 2 ≤ p) (k : ℕ)
    (φ : Language.buchi.BoundedFormula Empty k) :
    ∃ ψ : Language.buchi.BoundedFormula Empty k, ψ.IsExistsForall ∧ ∀ v : Fin k → ℕ,
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k ψ Empty.elim v ↔
        @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k φ Empty.elim v :=
  let M := formulaDFA p k φ
  ⟨dfaExistsForallFormula p k M, isExistsForall_dfaExistsForallFormula p k M, fun v ↦
    (mem_iff_realize_dfaExistsForallFormula hp M _ (formulaDFA_accepts hp k φ) v).symm⟩

/-- **Haase–Różycki $\exists\forall$ normal form (theory entailment form, `2 ≤ p`)**: every
Büchi bounded formula `φ` has an `IsExistsForall` normal form `ψ` such that
`buchiTheory p ⊨ᵇ (φ ⇔ ψ).alls`. -/
theorem buchiTheory_entails_existsForall_iff {p : ℕ} (hp : 2 ≤ p) (k : ℕ)
    (φ : Language.buchi.BoundedFormula Empty k) :
    ∃ ψ : Language.buchi.BoundedFormula Empty k,
      ψ.IsExistsForall ∧ buchiTheory p ⊨ᵇ (φ ⇔ ψ).alls := by
  let _ := buchiStructureNat p
  obtain ⟨ψ, hψ, heqv⟩ := exists_isExistsForall_equiv_buchi hp k φ
  refine ⟨ψ, hψ, ?_⟩
  rw [← @Theory.IsComplete.realize_sentence_iff Language.buchi (buchiTheory p)
    (buchiTheory_isComplete p) _ ℕ (buchiStructureNat p) (models_buchiTheory_nat p) inferInstance,
    Sentence.Realize, BoundedFormula.realize_alls]
  intro v; rw [BoundedFormula.realize_iff]; convert (heqv v).symm

/-- Sentence specialization of Haase–Różycki's normal form over `buchiTheory p` (`2 ≤ p`). -/
theorem exists_isExistsForall_sentence_buchiTheory {p : ℕ} (hp : 2 ≤ p)
    (φ : Language.buchi.Sentence) :
    ∃ ψ : Language.buchi.Sentence, ψ.IsExistsForall ∧ buchiTheory p ⊨ᵇ (φ ⇔ ψ) :=
  buchiTheory_entails_existsForall_iff hp 0 φ

end HaaseRozycki

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

private lemma realize_digitEq_two_four_iff (xTerm : Language.buchi.Term (Empty ⊕ Fin 0))
    {d : ℕ} (hd : d < 2) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat 2) Empty 0
        (digitEqFormula 2 xTerm 4 d) Empty.elim Fin.elim0 ↔
      (@Term.realize Language.buchi ℕ (buchiStructureNat 2) _
        (Sum.elim Empty.elim Fin.elim0) xTerm / 4) % 2 = d := by
  let _ := buchiStructureNat 2
  have hu : @Term.realize Language.buchi ℕ (buchiStructureNat 2) _
      (Sum.elim Empty.elim Fin.elim0) (4 : Language.buchi.Term _) = 2 ^ 2 := by
    rw [realize_ofNat_buchiStructureNat]; decide
  exact realize_digitEqFormula_buchiStructureNat (p := 2) (by decide) xTerm 4 hd _ _ hu

/-- Positive witness: `digitEqFormula 2 5 4 1` holds in `buchiStructureNat 2` (`(5 / 4) % 2 = 1`).
-/
theorem realize_digitEqFormula_two_five_four_one :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat 2) Empty 0
      (digitEqFormula 2 (5 : Language.buchi.Term _) 4 1) Empty.elim Fin.elim0 := by
  let _ := buchiStructureNat 2
  rw [realize_digitEq_two_four_iff _ (by decide), realize_ofNat_buchiStructureNat]

/-- Negative witness: `digitEqFormula 2 5 4 0` does not hold in `buchiStructureNat 2`. -/
theorem not_realize_digitEqFormula_two_five_four_zero :
    ¬ @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat 2) Empty 0
      (digitEqFormula 2 (5 : Language.buchi.Term _) 4 0) Empty.elim Fin.elim0 := by
  let _ := buchiStructureNat 2
  rw [realize_digitEq_two_four_iff _ (by decide), realize_ofNat_buchiStructureNat]; decide

/-- Positive edge-case witness: `digitEqFormula 2 0 4 0` holds in `buchiStructureNat 2`. -/
theorem realize_digitEqFormula_two_zero_four_zero :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat 2) Empty 0
      (digitEqFormula 2 (0 : Language.buchi.Term _) 4 0) Empty.elim Fin.elim0 := by
  let _ := buchiStructureNat 2
  rw [realize_digitEq_two_four_iff _ (by decide), realize_zero, buchiZero_buchiStructureNat]

/-- Positive witness: `[6, 3]` realizes `dfaExistsForallFormula 3 2 (vpDFA 3)`. -/
theorem realize_dfaExistsForallFormula_vpDFA_three_six_three :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat 3) Empty 2
      (dfaExistsForallFormula 3 2 (vpDFA 3)) Empty.elim ![6, 3] := by
  rw [← mem_iff_realize_dfaExistsForallFormula (p := 3) (by decide) (vpDFA 3)
    {v : Fin 2 → ℕ | Nat.powVal 3 (v 0) = v 1} (vpDFA_accepts (by decide))]
  change Nat.powVal 3 6 = 3
  rw [show (6 : ℕ) = 3 * 2 by decide, Nat.powVal_mul_left (by decide),
    Nat.powVal_eq_one_of_not_dvd (by decide), mul_one]

/-- Negative witness: `[1, 0]` does not realize `dfaExistsForallFormula 3 2 (vpDFA 3)`. -/
theorem not_realize_dfaExistsForallFormula_vpDFA_three_one_zero :
    ¬ @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat 3) Empty 2
      (dfaExistsForallFormula 3 2 (vpDFA 3)) Empty.elim ![1, 0] := by
  rw [← mem_iff_realize_dfaExistsForallFormula (p := 3) (by decide) (vpDFA 3)
    {v : Fin 2 → ℕ | Nat.powVal 3 (v 0) = v 1} (vpDFA_accepts (by decide))]
  change Nat.powVal 3 1 ≠ 0; rw [Nat.powVal_one]; decide

/-- Positive `k = 0` witness: `dfaExistsForallFormula 2 0 M` holds for a universal `1`-state DFA. -/
theorem realize_dfaExistsForallFormula_finZero_univ :
    let M : DFA (Fin 0 → Fin 2) (Fin 1) := { step := fun _ _ ↦ 0, start := 0, accept := {0} }
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat 2) Empty 0
      (dfaExistsForallFormula 2 0 M) Empty.elim Fin.elim0 := by
  dsimp only
  let M : DFA (Fin 0 → Fin 2) (Fin 1) := { step := fun _ _ ↦ 0, start := 0, accept := {0} }
  rw [realize_dfaExistsForallFormula (p := 2) (by decide) M Fin.elim0]
  exact ⟨[], rfl, Subsingleton.elim _ _⟩

/-- Positive Büchi–Bruyère witness (`2 ≤ p`): `{v : Fin 1 → ℕ | ∃ k, v 0 = p ^ k}` is
`p`-recognizable. -/
theorem isPRecognizable_powers_set {p : ℕ} (hp : 2 ≤ p) :
    Nat.IsPRecognizable p {v : Fin 1 → ℕ | ∃ k : ℕ, v 0 = p ^ k} := by
  let _ := buchiStructureNat p
  let ψ : Language.buchi.BoundedFormula Empty 1 :=
    (∼((&0 : Language.buchi.Term (Empty ⊕ Fin 1)) =' 0)) ⊓ (vpTerm &0 =' &0)
  have hset : {v : Fin 1 → ℕ | ∃ k : ℕ, v 0 = p ^ k} =
      {v : Fin 1 → ℕ | BoundedFormula.Realize ψ Empty.elim v} := by
    ext v; simp only [Set.mem_ofPred_eq, ψ, realize_inf, realize_not, realize_bdEqual,
      realize_zero, realize_vpTerm, buchiZero_buchiStructureNat, buchiVp_buchiStructureNat,
      Function.comp_apply, Term.realize_var, Sum.elim_inr]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨hk ▸ (Nat.pow_pos (by omega)).ne',
      (Nat.powVal_eq_self_iff hp (hk ▸ Nat.pow_pos (by omega))).mpr ⟨k, hk⟩⟩,
      fun ⟨hne, hvp⟩ ↦ (Nat.powVal_eq_self_iff hp (Nat.pos_of_ne_zero hne)).mp hvp⟩
  rw [hset]; exact isPRecognizable_realize hp 1 ψ

/-- Positive Büchi–Bruyère witness (`2 ≤ p`): `{v : Fin 1 → ℕ | ∃ k, v 0 = p ^ k}` is definable
in `buchiStructureNat p` over any parameter set `S : Set ℕ`. -/
theorem definable_buchi_powers (S : Set ℕ) {p : ℕ} (hp : 2 ≤ p) :
    @Set.Definable ℕ S Language.buchi (buchiStructureNat p) (Fin 1)
      {v : Fin 1 → ℕ | ∃ k : ℕ, v 0 = p ^ k} :=
  (definable_buchi_iff_isPRecognizable S hp _).mpr (isPRecognizable_powers_set hp)

/-- Negative Büchi–Bruyère witness (`2 ≤ p`): the exponential graph
`{v : Fin 2 → ℕ | v 1 = p ^ (v 0)}` is not `p`-recognizable (via `DFA.pumping_lemma`). -/
theorem not_isPRecognizable_pow_graph {p : ℕ} (hp : 2 ≤ p) :
    ¬ Nat.IsPRecognizable p {v : Fin 2 → ℕ | v 1 = p ^ (v 0)} := by
  intro hrec; rw [Nat.isPRecognizable_def] at hrec; obtain ⟨σ, _, M, hM⟩ := hrec
  have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  let n : ℕ := Fintype.card σ + 1
  have hn_lt : n < p ^ n :=
    (Nat.lt_pow_self (by decide : 1 < 2)).trans_le (Nat.pow_le_pow_left hp n)
  obtain ⟨w, hwlen, hweq⟩ := Nat.exists_evalTupleWord_eq_of_forall_lt_pow hp (x := ![n, p ^ n])
    (fun j ↦ by
      fin_cases j
      · exact hn_lt.trans (Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self n))
      · exact Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self n))
  obtain ⟨a, b, c, rfl, hab_le, hbnil, hstar⟩ :=
    M.pumping_lemma (by rw [hM, Nat.mem_buchiLanguage_iff, hweq]; rfl) (by omega)
  have hmem (l : List (List (Fin 2 → Fin p))) (hl : ∀ y ∈ l, y = b) :
      a ++ l.flatten ++ c ∈ (M.accepts : _root_.Language _) := by
    have hL : a ++ l.flatten ++ c ∈ ({a} * KStar.kstar {b} * {c} : _root_.Language _) := by
      rw [_root_.Language.mem_mul]; refine ⟨a ++ l.flatten, ?_, c, rfl, rfl⟩
      rw [_root_.Language.mem_mul]
      exact ⟨a, rfl, l.flatten, _root_.Language.mem_kstar.mpr ⟨l, rfl, hl⟩, rfl⟩
    exact hstar hL
  have h0_acc := hmem [] (fun _ h ↦ by simp at h)
  have h2_acc := hmem [b, b] (fun y hy ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> rfl)
  simp only [List.flatten_nil, List.append_nil, List.flatten_cons, ← List.append_assoc]
    at h0_acc h2_acc
  rw [hM, Nat.mem_buchiLanguage_iff] at h0_acc h2_acc
  let ev := Nat.evalTupleWord (k := 2) p; let la := a.length; let lb := b.length
  have hlb : 1 ≤ lb := List.length_pos_iff.mpr hbnil
  have hsplit (j : Fin 2) :
      ev a j + p ^ la * ev b j + p ^ (la + lb) * ev c j = ![n, p ^ n] j := by
    have h := congrFun hweq j
    rw [List.append_assoc, Nat.evalTupleWord_append, Nat.evalTupleWord_append] at h
    rw [← h, pow_add]; ring
  have hw0 := hsplit 0; have hw1 := hsplit 1; dsimp at hw0 hw1
  have hsum1_lt : ev a 1 + p ^ la * ev b 1 < p ^ (la + lb) := calc
    ev a 1 + p ^ la * ev b 1 < p ^ la + p ^ la * ev b 1 :=
        Nat.add_lt_add_right (Nat.evalTupleWord_lt_pow hp a 1) _
    _ = p ^ la * (ev b 1 + 1) := by ring
    _ ≤ p ^ la * p ^ lb := Nat.mul_le_mul_left _ (Nat.evalTupleWord_lt_pow hp b 1)
    _ = p ^ (la + lb) := (pow_add p la lb).symm
  have hαβ1 : ev a 1 + p ^ la * ev b 1 = 0 := by
    have hm := congrArg (· % p ^ (la + lb)) hw1
    rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum1_lt,
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p (by omega : la + lb ≤ n))] at hm
  have hα1 : ev a 1 = 0 := by omega
  have hβ1 : ev b 1 = 0 := by have := Nat.pow_pos (n := la) hp0; nlinarith
  have hγ1 : p ^ (la + lb) * ev c 1 = p ^ n := by omega
  have hev0_1 : ev (a ++ c) 1 = p ^ (n - lb) := by
    have hγ01 : p ^ la * ev c 1 = p ^ (n - lb) := Nat.eq_of_mul_eq_mul_left
      (Nat.pow_pos hp0 : 0 < p ^ lb) (by
        rw [← mul_assoc, ← pow_add, add_comm lb la, hγ1, ← pow_add, Nat.add_sub_cancel' (by omega)])
    rw [show ev (a ++ c) 1 = ev a 1 + p ^ la * ev c 1 from Nat.evalTupleWord_append _ _ _ _,
      hα1, zero_add, hγ01]
  have hev2_1 : ev (a ++ b ++ b ++ c) 1 = p ^ (n + lb) := by
    rw [(show ev (a ++ b ++ b ++ c) 1 =
        ev a 1 + p ^ la * (ev b 1 + p ^ lb * (ev b 1 + p ^ lb * ev c 1)) by
      simp [ev, la, lb, List.append_assoc, Nat.evalTupleWord_append]), hα1, hβ1]
    simp only [zero_add]
    calc p ^ la * (p ^ lb * (p ^ lb * ev c 1)) = p ^ lb * (p ^ (la + lb) * ev c 1) := by
          simp only [pow_add]; ring
      _ = p ^ (n + lb) := by rw [hγ1, ← pow_add, add_comm]
  have hx0 : ev a 0 + p ^ la * ev c 0 = n - lb := by
    have := (Nat.pow_right_inj hp1).mp
      ((h0_acc : ev (a ++ c) 1 = p ^ ev (a ++ c) 0).symm.trans hev0_1)
    rwa [Nat.evalTupleWord_append] at this
  have hx2 : ev a 0 + p ^ la * ev b 0 + p ^ (la + lb) * ev b 0 +
      p ^ (la + lb + lb) * ev c 0 = n + lb := by
    have h2' := (Nat.pow_right_inj hp1).mp
      ((h2_acc : ev (a ++ b ++ b ++ c) 1 = p ^ ev (a ++ b ++ b ++ c) 0).symm.trans hev2_1)
    simp only [ev, la, lb, List.append_assoc, Nat.evalTupleWord_append, pow_add] at h2' ⊢; linarith
  have hfac : p ^ lb * (p ^ la * ev b 0 + p ^ (la + lb) * ev c 0) =
      lb + p ^ lb * (p ^ la * ev c 0) := by
    calc p ^ lb * (p ^ la * ev b 0 + p ^ (la + lb) * ev c 0)
        = p ^ (la + lb) * ev b 0 + p ^ (la + lb + lb) * ev c 0 := by simp only [pow_add]; ring
      _ = lb + p ^ (la + lb) * ev c 0 := by omega
      _ = lb + p ^ lb * (p ^ la * ev c 0) := by congr 1; rw [pow_add]; ring
  rw [show p ^ la * ev b 0 + p ^ (la + lb) * ev c 0 = lb + p ^ la * ev c 0 by omega,
    mul_add] at hfac
  have hp_lb_ge2 : 2 ≤ p ^ lb := le_trans hp (Nat.le_self_pow (by omega) p)
  nlinarith

/-- Negative Büchi–Bruyère witness (`2 ≤ p`): for every parameter set `S : Set ℕ`, the exponential
graph `{v : Fin 2 → ℕ | v 1 = p ^ (v 0)}` is not definable in `buchiStructureNat p`. -/
theorem not_definable_buchi_pow_graph (S : Set ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ¬ @Set.Definable ℕ S Language.buchi (buchiStructureNat p) (Fin 2)
        {v : Fin 2 → ℕ | v 1 = p ^ (v 0)} := by
  rw [definable_buchi_iff_isPRecognizable S hp]; exact not_isPRecognizable_pow_graph hp

end Witnesses

end FirstOrder.Buchi
