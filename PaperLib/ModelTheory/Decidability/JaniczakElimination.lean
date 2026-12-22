module

public import PaperLib.ModelTheory.Decidability.Janiczak

/-!
# Constructive Quantifier Elimination for Janiczak's Theory

This module develops constructive quantifier elimination for Janiczak's theory `theoryJ` of an
equivalence relation (`PaperLib.ModelTheory.Decidability.Janiczak`): configuration formulas
`JaniczakConfig.toFormula` and `JaniczakConfig.toExtFormula`, the configuration quantifier
elimination lemmas (Facts 1–7), propositional Boolean combinations `JaniczakBoolExpr` over
the class-size sentences `sentA n` with their semantic truth-table characterizations over
`theoryJ` and `janiczExt B C`, extended-signature quantifier elimination `elimExt`, and Janiczak's
quantifier elimination theorem `janicz`.

## Main declarations

- **Configuration formulas**: `FirstOrder.Language.JaniczakConfig.toFormula`,
  `FirstOrder.Language.JaniczakConfig.toExtFormula`,
  `FirstOrder.Language.JaniczakConfig.realize_toFormula_iff`,
  `FirstOrder.Language.JaniczakConfig.isQF_toExtFormula`,
  `FirstOrder.Language.JaniczakConfig.theoryJExt_models_toExtFormula_iff`.
- **Configuration quantifier-elimination lemmas (Facts 1–7)**:
  `FirstOrder.Language.JaniczakConfig.allConfigs_disj_models`,
  `FirstOrder.Language.JaniczakConfig.not_inf_toFormula_models`,
  `FirstOrder.Language.JaniczakConfig.not_toFormula_iff_models`,
  `FirstOrder.Language.JaniczakConfig.evalQFOnConfig`,
  `FirstOrder.Language.JaniczakConfig.evalQFOnConfig_dichotomy`,
  `FirstOrder.Language.JaniczakConfig.elimQF`,
  `FirstOrder.Language.JaniczakConfig.elimQF_iff_models`,
  `FirstOrder.Language.JaniczakConfig.restrict_iff_ex_models`.
- **Boolean combinations and semantics**: `FirstOrder.Language.JaniczakBoolExpr` (`toSentence`,
  `eval`, `atoms`, `bound`, `mem_atoms_lt_bound`, `eval_congr_lt`),
  `FirstOrder.Language.exists_mask_testBit_eq`,
  `FirstOrder.Language.theoryJ_models_toSentence_iff`,
  `FirstOrder.Language.theoryJ_models_conjBits_imp_iff`,
  `FirstOrder.Language.janiczExt_models_iff`.
- **Extended-signature quantifier elimination**: `FirstOrder.Language.elimExt`,
  `FirstOrder.Language.isQF_elimExt`, `FirstOrder.Language.theoryJExt_models_elimExt`,
  `FirstOrder.Language.exists_isQF_ext_iff`, `FirstOrder.Language.janicz`.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Local Semantic and Quantifier-Free Helpers -/

private lemma sentence_realize_iff_formula {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    (σ : L.Sentence) : (M ⊨ σ) ↔ Formula.Realize (M := M) σ Empty.elim := by
  rw [Subsingleton.elim (Empty.elim : Empty → M) default]
  rfl

private lemma sentence_realize_iff_emptyElim {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    (σ : L.Sentence) : (M ⊨ σ) ↔ BoundedFormula.Realize (M := M) σ Empty.elim Fin.elim0 := by
  rw [sentence_realize_iff_formula, Subsingleton.elim (Fin.elim0 : Fin 0 → M) default]
  rfl

private lemma isQF_imp_iff {L : Language.{0, 0}} {α : Type*} {n : ℕ}
    {φ₁ φ₂ : L.BoundedFormula α n} : (φ₁.imp φ₂).IsQF ↔ φ₁.IsQF ∧ φ₂.IsQF := by
  constructor
  · intro h
    cases h with
    | of_isAtomic ha => cases ha
    | imp h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact h₁.imp h₂

private lemma not_isQF_all {L : Language.{0, 0}} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) : ¬ φ.all.IsQF := by
  intro h
  cases h with
  | of_isAtomic ha => cases ha

private lemma isQF_foldr_inf {L : Language.{0, 0}} {α : Type*} {n : ℕ}
    (l : List (L.BoundedFormula α n)) (hl : ∀ φ ∈ l, φ.IsQF) :
    (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons a t ih =>
    exact (hl a (by simp)).inf (ih fun φ hφ ↦ hl φ (by simp [hφ]))

private lemma isQF_foldr_sup {L : Language.{0, 0}} {α : Type*} {n : ℕ}
    (l : List (L.BoundedFormula α n)) (hl : ∀ φ ∈ l, φ.IsQF) :
    (l.foldr (· ⊔ ·) ⊥).IsQF := by
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons a t ih =>
    exact (hl a (by simp)).sup (ih fun φ hφ ↦ hl φ (by simp [hφ]))

/-! ### 2. Configuration Formulas `toFormula` and `toExtFormula` -/

namespace JaniczakConfig

/-- First-order `langEquiv`-formula encoding a `JaniczakConfig n k`. -/
def toFormula {n k : ℕ} (C : JaniczakConfig n k) : langEquiv.BoundedFormula Empty k :=
  (((List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦
      if C.eqRel i j then (&i =' &j) else ∼(&i =' &j)).foldr (· ⊓ ·) ⊤) ⊓
  (((List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦
      if C.eRel i j then (&i ≈' &j) else ∼(&i ≈' &j)).foldr (· ⊓ ·) ⊤) ⊓
  (((List.range (n - 1)).map fun m ↦
      let s := BoundedFormula.liftSentence k (sentA m)
      if m + 1 ∈ C.smallSizes then s else ∼s).foldr (· ⊓ ·) ⊤) ⊓
  (((List.finRange k).map fun x ↦
      if C.classSize x < n then classEqAt x (C.classSize x)
      else classGeAt x n).foldr (· ⊓ ·) ⊤)

/-- Definitional unfolding of `JaniczakConfig.toFormula`. -/
theorem toFormula_def {n k : ℕ} (C : JaniczakConfig n k) :
    C.toFormula =
      (((List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦
          if C.eqRel i j then (&i =' &j) else ∼(&i =' &j)).foldr (· ⊓ ·) ⊤) ⊓
      (((List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦
          if C.eRel i j then (&i ≈' &j) else ∼(&i ≈' &j)).foldr (· ⊓ ·) ⊤) ⊓
      (((List.range (n - 1)).map fun m ↦
          let s := BoundedFormula.liftSentence k (sentA m)
          if m + 1 ∈ C.smallSizes then s else ∼s).foldr (· ⊓ ·) ⊤) ⊓
      (((List.finRange k).map fun x ↦
          if C.classSize x < n then classEqAt x (C.classSize x)
          else classGeAt x n).foldr (· ⊓ ·) ⊤) := by rfl

/-- Exact semantic characterization of when an assignment `xs : Fin k → M` satisfies `C.toFormula`.
-/
theorem realize_toFormula_iff {M : Type*} [langEquiv.Structure M] {n k : ℕ}
    (C : JaniczakConfig n k) (xs : Fin k → M) :
    C.toFormula.Realize Empty.elim xs ↔
      (∀ i j : Fin k, xs i = xs j ↔ C.eqRel i j = true) ∧
      (∀ i j : Fin k, eqvRel M (xs i) (xs j) ↔ C.eRel i j = true) ∧
      (∀ m : ℕ, m + 1 < n → ((M ⊨ sentA m) ↔ m + 1 ∈ C.smallSizes)) ∧
      (∀ x : Fin k, if C.classSize x < n then hasClassExact M (xs x) (C.classSize x)
        else hasClassGe M (xs x) n) := by
  rw [toFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
    BoundedFormula.realize_inf, BoundedFormula.realize_foldr_inf, BoundedFormula.realize_foldr_inf,
    BoundedFormula.realize_foldr_inf, BoundedFormula.realize_foldr_inf, and_assoc, and_assoc]
  refine and_congr ⟨fun h i j ↦ ?_, fun h φ hφ ↦ ?_⟩ (and_congr ⟨fun h i j ↦ ?_, fun h φ hφ ↦ ?_⟩
    (and_congr ⟨fun h m hm ↦ ?_, fun h φ hφ ↦ ?_⟩ ⟨fun h x ↦ ?_, fun h φ hφ ↦ ?_⟩))
  · have hm := h _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
      List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
    cases hrel : C.eqRel i j <;> simp_all
  · obtain ⟨i, _, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hφ
    cases hrel : C.eqRel i j <;> simp [hrel, h i j]
  · have hm := h _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
      List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
    cases hrel : C.eRel i j <;> simp_all [realize_equivAtom]
  · obtain ⟨i, _, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hφ
    cases hrel : C.eRel i j <;> simp [hrel, realize_equivAtom, h i j]
  · have hlt : m < n - 1 := by omega
    have hm := h _ (List.mem_map.2 ⟨m, List.mem_range.2 hlt, rfl⟩)
    dsimp only at hm
    split_ifs at hm with hmem
    · simp only [BoundedFormula.realize_liftSentence] at hm
      exact ⟨fun _ ↦ hmem, fun _ ↦ hm⟩
    · simp only [BoundedFormula.realize_not, BoundedFormula.realize_liftSentence] at hm
      exact ⟨fun ha ↦ (hm ha).elim, fun ha ↦ (hmem ha).elim⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hφ
    rw [List.mem_range] at hm
    dsimp only
    split_ifs with hmem
    · rw [BoundedFormula.realize_liftSentence]
      exact (h m (by omega)).2 hmem
    · rw [BoundedFormula.realize_not, BoundedFormula.realize_liftSentence]
      exact fun ha ↦ hmem ((h m (by omega)).1 ha)
  · have hm := h _ (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩)
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte, realize_classEqAt] at hm
      exact hm
    · simp only [hlt, ↓reduceIte, realize_classGeAt] at hm
      exact hm
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hφ
    have hx := h x
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at hx
      simpa [realize_classEqAt] using hx
    · simp only [hlt, ↓reduceIte] at hx
      simpa [realize_classGeAt] using hx

/-- Specialization of `realize_toFormula_iff` at `k = 0`. -/
theorem realize_toFormula_zero {M : Type*} [langEquiv.Structure M] {n : ℕ}
    (C : JaniczakConfig n 0) :
    (M ⊨ C.toFormula) ↔ ∀ m : ℕ, m + 1 < n → ((M ⊨ sentA m) ↔ m + 1 ∈ C.smallSizes) := by
  rw [sentence_realize_iff_emptyElim, realize_toFormula_iff]
  refine ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, h, fun i ↦ i.elim0⟩⟩

/-- Quantifier-free `langEquivExt`-formula encoding a `JaniczakConfig n k`. -/
def toExtFormula {n k : ℕ} (C : JaniczakConfig n k) : langEquivExt.BoundedFormula Empty k :=
  (((List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦
      if C.eqRel i j then (&i =' &j) else ∼(&i =' &j)).foldr (· ⊓ ·) ⊤) ⊓
  (((List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦
      if C.eRel i j then BoundedFormula.rel (L := langEquivExt) .eqv ![&i, &j]
      else ∼(BoundedFormula.rel (L := langEquivExt) .eqv ![&i, &j])).foldr (· ⊓ ·) ⊤) ⊓
  (((List.range (n - 1)).map fun m ↦
      let s := BoundedFormula.rel (L := langEquivExt) (.predA m) ![]
      if m + 1 ∈ C.smallSizes then s else ∼s).foldr (· ⊓ ·) ⊤) ⊓
  (((List.finRange k).map fun x ↦
      let lo := BoundedFormula.rel (L := langEquivExt) (.predB (C.classSize x - 1)) ![&x]
      if C.classSize x < n then
        lo ⊓ ∼(BoundedFormula.rel (L := langEquivExt) (.predB (C.classSize x)) ![&x])
      else lo).foldr (· ⊓ ·) ⊤)

/-- Definitional unfolding of `JaniczakConfig.toExtFormula`. -/
theorem toExtFormula_def {n k : ℕ} (C : JaniczakConfig n k) :
    C.toExtFormula =
      (((List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦
          if C.eqRel i j then (&i =' &j) else ∼(&i =' &j)).foldr (· ⊓ ·) ⊤) ⊓
      (((List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦
          if C.eRel i j then BoundedFormula.rel (L := langEquivExt) .eqv ![&i, &j]
          else ∼(BoundedFormula.rel (L := langEquivExt) .eqv ![&i, &j])).foldr (· ⊓ ·) ⊤) ⊓
      (((List.range (n - 1)).map fun m ↦
          let s := BoundedFormula.rel (L := langEquivExt) (.predA m) ![]
          if m + 1 ∈ C.smallSizes then s else ∼s).foldr (· ⊓ ·) ⊤) ⊓
      (((List.finRange k).map fun x ↦
          let lo := BoundedFormula.rel (L := langEquivExt) (.predB (C.classSize x - 1)) ![&x]
          if C.classSize x < n then
            lo ⊓ ∼(BoundedFormula.rel (L := langEquivExt) (.predB (C.classSize x)) ![&x])
          else lo).foldr (· ⊓ ·) ⊤) := by rfl

/-- Every `C.toExtFormula` is quantifier-free. -/
theorem isQF_toExtFormula {n k : ℕ} (C : JaniczakConfig n k) : C.toExtFormula.IsQF := by
  rw [toExtFormula_def]
  refine (((isQF_foldr_inf _ fun φ hφ ↦ ?_).inf (isQF_foldr_inf _ fun φ hφ ↦ ?_)).inf
    (isQF_foldr_inf _ fun φ hφ ↦ ?_)).inf (isQF_foldr_inf _ fun φ hφ ↦ ?_)
  · obtain ⟨i, _, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hφ
    split_ifs
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  · obtain ⟨i, _, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hφ
    split_ifs
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  · obtain ⟨m, _, rfl⟩ := List.mem_map.1 hφ
    split_ifs
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hφ
    dsimp only
    split_ifs
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF.inf
        (BoundedFormula.IsAtomic.rel _ _).isQF.not
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF

private lemma realize_boundedFormula_rel {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {α : Type*} {n k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (BoundedFormula.rel R ts).Realize v xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) :=
  BoundedFormula.realize_rel

private lemma realize_toExtFormula_rel {M : Type*} [langEquivExt.Structure M] {n k : ℕ}
    (C : JaniczakConfig n k) (xs : Fin k → M) :
    BoundedFormula.Realize (M := M) C.toExtFormula Empty.elim xs ↔
      (∀ i j : Fin k, xs i = xs j ↔ C.eqRel i j = true) ∧
      (∀ i j : Fin k, Structure.RelMap (L := langEquivExt) .eqv ![xs i, xs j] ↔
        C.eRel i j = true) ∧
      (∀ m : ℕ, m + 1 < n → (Structure.RelMap (L := langEquivExt) (M := M) (.predA m) ![] ↔
        m + 1 ∈ C.smallSizes)) ∧
      (∀ x : Fin k, if C.classSize x < n then
          Structure.RelMap (L := langEquivExt) (.predB (C.classSize x - 1)) ![xs x] ∧
            ¬ Structure.RelMap (L := langEquivExt) (.predB (C.classSize x)) ![xs x]
        else Structure.RelMap (L := langEquivExt) (.predB (C.classSize x - 1)) ![xs x]) := by
  rw [toExtFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
    BoundedFormula.realize_inf, BoundedFormula.realize_foldr_inf, BoundedFormula.realize_foldr_inf,
    BoundedFormula.realize_foldr_inf, BoundedFormula.realize_foldr_inf, and_assoc, and_assoc]
  have hvec2 (i j : Fin k) :
      (fun p : Fin 2 ↦ Term.realize (L := langEquivExt) (Sum.elim Empty.elim xs)
        (![&i, &j] p)) = ![xs i, xs j] := by
    funext p
    fin_cases p <;> simp
  have hvec0 :
      (fun p : Fin 0 ↦ Term.realize (L := langEquivExt) (Sum.elim Empty.elim xs)
        ((![] : Fin 0 → langEquivExt.Term (Empty ⊕ Fin k)) p)) = ![] :=
    Subsingleton.elim _ _
  have hvec1 (x : Fin k) :
      (fun p : Fin 1 ↦ Term.realize (L := langEquivExt) (Sum.elim Empty.elim xs)
        (![&x] p)) = ![xs x] := by
    funext p
    fin_cases p
    simp
  refine and_congr ⟨fun h i j ↦ ?_, fun h φ hφ ↦ ?_⟩ (and_congr ⟨fun h i j ↦ ?_, fun h φ hφ ↦ ?_⟩
    (and_congr ⟨fun h m hm ↦ ?_, fun h φ hφ ↦ ?_⟩ ⟨fun h x ↦ ?_, fun h φ hφ ↦ ?_⟩))
  · have hm := h _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
      List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
    cases hrel : C.eqRel i j <;> simp_all
  · obtain ⟨i, _, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hφ
    cases hrel : C.eqRel i j <;> simp [hrel, h i j]
  · have hm := h _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
      List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
    cases hrel : C.eRel i j
    · simp only [hrel, Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_not] at hm
      rw [realize_boundedFormula_rel, hvec2] at hm
      exact ⟨fun ha ↦ (hm ha).elim, fun hf ↦ by cases hf⟩
    · simp only [hrel, ↓reduceIte] at hm
      rw [realize_boundedFormula_rel, hvec2] at hm
      exact ⟨fun _ ↦ rfl, fun _ ↦ hm⟩
  · obtain ⟨i, _, hφ⟩ := List.mem_flatMap.1 hφ; obtain ⟨j, _, rfl⟩ := List.mem_map.1 hφ
    cases hrel : C.eRel i j
    · simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_not]
      rw [realize_boundedFormula_rel, hvec2]
      exact fun ha ↦ by have hf := (h i j).1 ha; rw [hrel] at hf; cases hf
    · simp only [↓reduceIte]; rw [realize_boundedFormula_rel, hvec2]; exact (h i j).2 hrel
  · have hlt : m < n - 1 := by omega
    have hm := h _ (List.mem_map.2 ⟨m, List.mem_range.2 hlt, rfl⟩); dsimp only at hm
    split_ifs at hm with hmem
    · simp only [realize_boundedFormula_rel, hvec0] at hm; exact ⟨fun _ ↦ hmem, fun _ ↦ hm⟩
    · simp only [BoundedFormula.realize_not, realize_boundedFormula_rel, hvec0] at hm
      exact ⟨fun ha ↦ (hm ha).elim, fun ha ↦ (hmem ha).elim⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hφ; rw [List.mem_range] at hm; dsimp only
    split_ifs with hmem
    · simp only [realize_boundedFormula_rel, hvec0]; exact (h m (by omega)).2 hmem
    · simp only [BoundedFormula.realize_not, realize_boundedFormula_rel, hvec0]
      exact fun ha ↦ hmem ((h m (by omega)).1 ha)
  · have hm := h _ (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩); dsimp only at hm
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        realize_boundedFormula_rel, hvec1] at hm; exact hm
    · simp only [hlt, ↓reduceIte, realize_boundedFormula_rel, hvec1] at hm; exact hm
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hφ; have hx := h x; dsimp only
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at hx
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_not,
        realize_boundedFormula_rel, realize_boundedFormula_rel, hvec1]
      exact hx
    · simp only [hlt, ↓reduceIte] at hx; rw [realize_boundedFormula_rel, hvec1]; exact hx

/-- In `structureExtOfStructure M`, `C.toExtFormula` agrees with `C.toFormula`. -/
theorem realize_toExtFormula_structureExt {M : Type*} [langEquiv.Structure M] {n k : ℕ}
    (C : JaniczakConfig n k) (xs : Fin k → M) :
    @BoundedFormula.Realize langEquivExt M (structureExtOfStructure M) Empty k
      C.toExtFormula Empty.elim xs ↔ C.toFormula.Realize Empty.elim xs := by
  let _ := structureExtOfStructure M
  rw [realize_toExtFormula_rel, realize_toFormula_iff]
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun _ _ ↦ Iff.rfl)
    (and_congr (forall₂_congr fun _ _ ↦ Iff.rfl) (forall_congr' fun x ↦ ?_)))
  have hge := C.classSize_ge x
  have hle := C.classSize_le x
  have hsub : C.classSize x - 1 + 1 = C.classSize x := by omega
  have hpredA (m : ℕ) :
      Structure.RelMap (L := langEquivExt) (.predB m) ![xs x] ↔ hasClassGe M (xs x) (m + 1) := by
    change (formulaB m).Realize Empty.elim ![xs x] ↔ _
    rw [realize_formulaB]
    rfl
  split_ifs with hlt
  · rw [hasClassExact_def, hpredA, hpredA, hsub]
  · have hn : C.classSize x = n := by omega
    rw [hpredA, hsub, hn]

/-- Equivalence between `langEquivToExt.onBoundedFormula C.toFormula` and `C.toExtFormula` over
`theoryJExt`. -/
theorem theoryJExt_models_toExtFormula_iff {n k : ℕ} (C : JaniczakConfig n k) :
    theoryJExt ⊨ᵇ (langEquivToExt.onBoundedFormula C.toFormula ⇔ C.toExtFormula).alls := by
  rw [Theory.models_sentence_iff]
  intro M
  rw [sentence_realize_iff_formula, BoundedFormula.realize_alls]
  intro xs
  let s : langEquiv.Structure M :=
    structureOfEquiv (fun x y : M ↦ Structure.RelMap (L := langEquivExt) .eqv ![x, y])
  have hexp : @LHom.IsExpansionOn langEquiv langEquivExt langEquivToExt M s _ :=
    ⟨fun {_} f _ ↦ Empty.elim f, fun {_} r ts ↦ by
      cases r
      have hts : ts = ![ts 0, ts 1] := by funext i; fin_cases i <;> rfl
      rw [hts]
      rfl⟩
  obtain ⟨_, hA, hB⟩ := theoryJExt_reduct_spec (M := M)
  rw [BoundedFormula.realize_iff,
    @LHom.realize_onBoundedFormula langEquiv langEquivExt M s Empty _ langEquivToExt hexp,
    realize_toExtFormula_rel, @realize_toFormula_iff M s]
  refine and_congr (forall₂_congr fun _ _ ↦ Iff.rfl)
    (and_congr (forall₂_congr fun _ _ ↦ Iff.rfl) (and_congr ?_ ?_))
  · refine forall₂_congr fun m _ ↦ ?_
    rw [hA m]
  · refine forall_congr' fun x ↦ ?_
    have hge := C.classSize_ge x
    have hle := C.classSize_le x
    have hsub : C.classSize x - 1 + 1 = C.classSize x := by omega
    split_ifs with hlt
    · rw [@hasClassExact_def M s, hB, hB, hsub]
    · have hn : C.classSize x = n := by omega
      rw [hB, hsub, hn]

/-! ### 3. Configuration Quantifier Elimination Facts 1–7 -/

private lemma exists_config_realize {M : Type*} [langEquiv.Structure M] [hM : M ⊨ theoryJ]
    {n k : ℕ} (hnk : k = 0 ∨ 1 ≤ n) (xs : Fin k → M) :
    ∃ C : JaniczakConfig n k, C.toFormula.Realize Empty.elim xs := by
  classical
  have h1 := (theoryJ_model_iff.1 hM).1
  have h2 := (theoryJ_model_iff.1 hM).2.1
  have h3 := (theoryJ_model_iff.1 hM).2.2.1
  have h4 := (theoryJ_model_iff.1 hM).2.2.2.1
  let eqR : Fin k → Fin k → Bool := fun i j ↦ decide (xs i = xs j)
  let eR : Fin k → Fin k → Bool := fun i j ↦ decide (eqvRel M (xs i) (xs j))
  let S : Finset ℕ := (Finset.Ico 1 n).filter fun s ↦ M ⊨ sentA (s - 1)
  let sz : Fin k → ℕ := fun i ↦
    if hasClassGe M (xs i) n then n
    else if h : ∃ s, (1 ≤ s ∧ s < n) ∧ hasClassExact M (xs i) s then Nat.find h else 1
  have hsz_spec (i : Fin k) :
      1 ≤ sz i ∧ sz i ≤ n ∧ (sz i < n → hasClassExact M (xs i) (sz i)) ∧
        (¬ sz i < n → hasClassGe M (xs i) n) := by
    have hn : 1 ≤ n := by
      rcases hnk with rfl | hn
      · exact i.elim0
      · exact hn
    by_cases hge : hasClassGe M (xs i) n
    · simp [sz, hge, hn]
    · have hex : ∃ s, (1 ≤ s ∧ s < n) ∧ hasClassExact M (xs i) s := by
        by_contra hno
        push Not at hno
        exact hge (hasClassGe_of_not_hasClassExact_lt (xs i) hn fun s hs1 hsn ↦ hno s ⟨hs1, hsn⟩)
      have hfind := Nat.find_spec hex
      simp only [sz, hge, ↓reduceIte, hex, ↓reduceDIte]
      exact ⟨hfind.1.1, hfind.1.2.le, fun _ ↦ hfind.2, fun hge' ↦ (hge' hfind.1.2).elim⟩
  let C : JaniczakConfig n k := JaniczakConfig.ofRelations eqR eR S sz
    (fun _ ↦ decide_eq_true rfl)
    (fun i j ↦ by simp [eqR, eq_comm])
    (fun _ _ _ h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
    (fun i ↦ decide_eq_true (h1.refl (xs i)))
    (fun i j ↦ Bool.eq_iff_iff.2 ⟨fun h ↦ decide_eq_true (h2.symm _ _ (of_decide_eq_true h)),
      fun h ↦ decide_eq_true (h2.symm _ _ (of_decide_eq_true h))⟩)
    (fun _ _ _ h1 h2 ↦
      decide_eq_true (h3.trans _ _ _ (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun _ _ h ↦ decide_eq_true (of_decide_eq_true h ▸ h1.refl _))
    (fun i ↦ (hsz_spec i).1)
    (fun i ↦ (hsz_spec i).2.1)
    (fun i hlt ↦ Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(hsz_spec i).1, hlt⟩,
      (realize_sentA _).2 ⟨xs i, by
        simpa [Nat.sub_add_cancel (hsz_spec i).1] using (hsz_spec i).2.2.1 hlt⟩⟩)
    (fun i j heqv ↦ by
      have he : eqvRel M (xs i) (xs j) := of_decide_eq_true heqv
      have hsi := hsz_spec i
      have hsj := hsz_spec j
      by_cases hlti : sz i < n <;> by_cases hltj : sz j < n
      · have hmj := (hasClassExact_congr he _).1 (hsi.2.2.1 hlti)
        have hmj' := hsj.2.2.1 hltj
        by_contra hne
        rcases lt_or_gt_of_ne hne with h12 | h21
        · exact hmj.2 (hasClassGe_mono h12 hmj'.1)
        · exact hmj'.2 (hasClassGe_mono h21 hmj.1)
      · exact ((hsi.2.2.1 hlti).2 (hasClassGe_mono (by omega)
          ((hasClassGe_congr he n).2 (hsj.2.2.2 hltj)))).elim
      · exact ((hsj.2.2.1 hltj).2 (hasClassGe_mono (by omega)
          ((hasClassGe_congr he n).1 (hsi.2.2.2 hlti)))).elim
      · omega)
    (fun i j hlt heq ↦ by
      refine decide_eq_true ?_
      have hexI := (hsz_spec i).2.2.1 hlt
      have hexJ := (hsz_spec j).2.2.1 (heq ▸ hlt)
      rw [← heq] at hexJ
      have hsub : sz i - 1 + 1 = sz i := by
        have hge1 := (hsz_spec i).1
        omega
      rw [← hsub] at hexI hexJ
      exact h4 (sz i - 1) (xs i) (xs j) hexI hexJ)
    (fun i hlt T hTe hTneq ↦ by
      by_contra hgt
      let e := T.equivFin
      let f : Fin T.card → M := fun p ↦ xs (e.symm p).val
      have hfInj : Function.Injective f := fun a b hab ↦ by
        by_contra hne
        have hne' : (e.symm a).val ≠ (e.symm b).val :=
            fun h ↦ hne (e.symm.injective (Subtype.ext h))
        have hfalse := hTneq _ (e.symm a).property _ (e.symm b).property hne'
        exact (decide_eq_false_iff_not.1 hfalse) hab
      have hge : hasClassGe M (xs i) (sz i + 1) :=
        hasClassGe_mono (by omega) ⟨f, hfInj, fun p ↦ of_decide_eq_true (hTe _ (e.symm p).property)⟩
      exact ((hsz_spec i).2.2.1 hlt).2 hge)
  refine ⟨C, (realize_toFormula_iff C xs).2 ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun m hm ↦ ?_, fun x ↦ ?_⟩⟩
  · simp [C, eqR]
  · simp [C, eR]
  · simp only [C, JaniczakConfig.smallSizes_ofRelations, S, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h ↦ ⟨Nat.succ_pos m, hm, ⟨Nat.succ_pos m, hm⟩,
      by simpa only [Nat.add_sub_cancel] using h⟩,
      fun ⟨_, _, _, h⟩ ↦ by simpa only [Nat.add_sub_cancel] using h⟩
  · simp only [C, JaniczakConfig.classSize_ofRelations]
    split_ifs with hlt
    · exact (hsz_spec x).2.2.1 hlt
    · exact (hsz_spec x).2.2.2 hlt

/-- **Fact 1**: Over `theoryJ`, the disjunction of all configuration formulas holds universally
whenever `k = 0` or `1 ≤ n`. -/
theorem allConfigs_disj_models {n k : ℕ} (hnk : k = 0 ∨ 1 ≤ n) :
    theoryJ ⊨ᵇ (((allConfigs n k).map JaniczakConfig.toFormula).foldr (· ⊔ ·) ⊥).alls := by
  rw [Theory.models_sentence_iff]; intro M
  rw [sentence_realize_iff_formula, BoundedFormula.realize_alls]; intro xs
  rw [BoundedFormula.realize_foldr_sup]
  obtain ⟨C, hC⟩ := exists_config_realize hnk xs
  exact ⟨C.toFormula, List.mem_map.2 ⟨C, mem_allConfigs C, rfl⟩, hC⟩

private lemma realize_toFormula_unique {M : Type*} [langEquiv.Structure M] {n k : ℕ}
    {C₁ C₂ : JaniczakConfig n k} {xs : Fin k → M}
    (h1 : C₁.toFormula.Realize Empty.elim xs) (h2 : C₂.toFormula.Realize Empty.elim xs) :
    C₁ = C₂ := by
  rw [realize_toFormula_iff] at h1 h2
  refine JaniczakConfig.ext
    (fun i j ↦ Bool.eq_iff_iff.2 ((h1.1 i j).symm.trans (h2.1 i j)))
    (fun i j ↦ Bool.eq_iff_iff.2 ((h1.2.1 i j).symm.trans (h2.2.1 i j)))
    (Finset.ext fun m ↦ ?_) (fun x ↦ ?_)
  · constructor <;> intro hm
    · have hico := Finset.mem_Ico.1 (C₁.smallSizes_sub hm); have hm' : m - 1 + 1 < n := by omega
      rw [show m = m - 1 + 1 by omega] at hm ⊢
      exact (h2.2.2.1 (m - 1) hm').1 ((h1.2.2.1 (m - 1) hm').2 hm)
    · have hico := Finset.mem_Ico.1 (C₂.smallSizes_sub hm); have hm' : m - 1 + 1 < n := by omega
      rw [show m = m - 1 + 1 by omega] at hm ⊢
      exact (h1.2.2.1 (m - 1) hm').1 ((h2.2.2.1 (m - 1) hm').2 hm)
  · have hx1 := h1.2.2.2 x; have hx2 := h2.2.2.2 x
    have hle1 := C₁.classSize_le x; have hle2 := C₂.classSize_le x
    split_ifs at hx1 hx2 with hc1 hc2 hc2
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx1.2 (hasClassGe_mono hlt hx2.1)
      · exact hx2.2 (hasClassGe_mono hgt hx1.1)
    · exact (hx1.2 (hasClassGe_mono (by omega) hx2)).elim
    · exact (hx2.2 (hasClassGe_mono (by omega) hx1)).elim
    · omega

/-- **Fact 2**: Distinct configurations are pairwise incompatible. -/
theorem not_inf_toFormula_models {n k : ℕ} {C₁ C₂ : JaniczakConfig n k} (hne : C₁ ≠ C₂) :
    theoryJ ⊨ᵇ (∼(C₁.toFormula ⊓ C₂.toFormula)).alls := by
  rw [Theory.models_sentence_iff]; intro M
  rw [sentence_realize_iff_formula, BoundedFormula.realize_alls]; intro xs h
  rw [BoundedFormula.realize_inf] at h; exact hne (realize_toFormula_unique h.1 h.2)

/-- **Fact 3**: Over `theoryJ` (for `k = 0 ∨ 1 ≤ n`), the negation of `C.toFormula` is equivalent to
the disjunction of `C'.toFormula` over all `C' ≠ C`. -/
theorem not_toFormula_iff_models {n k : ℕ} (hnk : k = 0 ∨ 1 ≤ n) (C : JaniczakConfig n k) :
    theoryJ ⊨ᵇ (∼C.toFormula ⇔
      (((allConfigs n k).filter (· ≠ C)).map (·.toFormula)).foldr (· ⊔ ·) ⊥).alls := by
  rw [Theory.models_sentence_iff]; intro M
  rw [sentence_realize_iff_formula, BoundedFormula.realize_alls]; intro xs
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_not, BoundedFormula.realize_foldr_sup]
  constructor
  · intro hnot; obtain ⟨C', hC'⟩ := exists_config_realize hnk xs
    have hne : C' ≠ C := fun heq ↦ hnot (heq ▸ hC')
    exact ⟨C'.toFormula, List.mem_map.2 ⟨C', List.mem_filter.2 ⟨mem_allConfigs C',
      by simp [hne]⟩, rfl⟩, hC'⟩
  · rintro ⟨_, hmem, hreal⟩ hC; obtain ⟨C', hfilt, rfl⟩ := List.mem_map.1 hmem
    have hne : C' ≠ C := by simpa using (List.mem_filter.1 hfilt).2
    exact hne (realize_toFormula_unique hreal hC)

/-- Extract the bound-variable index of a closed `langEquiv`-term over `Fin k`. -/
def evalTermVar {k : ℕ} : langEquiv.Term (Empty ⊕ Fin k) → Fin k
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => i
  | .func f _ => Empty.elim f

/-- Evaluation of a closed `langEquiv`-term equals the assignment at `evalTermVar`. -/
@[simp] theorem realize_evalTermVar {M : Type*} [langEquiv.Structure M] {k : ℕ}
    (t : langEquiv.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    t.realize (Sum.elim Empty.elim xs) = xs (evalTermVar t) := by
  cases t with
  | var x => cases x with | inl e => exact e.elim | inr _ => rfl
  | func f _ => exact Empty.elim f

/-- Boolean evaluator of a quantifier-free `langEquiv`-formula on a configuration `C`. -/
def evalQFOnConfig {n k : ℕ} (C : JaniczakConfig n k) :
    langEquiv.BoundedFormula Empty k → Bool
  | .falsum => false
  | .equal t₁ t₂ => C.eqRel (evalTermVar t₁) (evalTermVar t₂)
  | .rel R ts => match R with
    | .eqv => C.eRel (evalTermVar (ts 0)) (evalTermVar (ts 1))
  | .imp φ₁ φ₂ => !(evalQFOnConfig C φ₁) || evalQFOnConfig C φ₂
  | .all _ => false

/-- Realization of a quantifier-free `langEquiv`-formula under `C.toFormula` agrees with
`evalQFOnConfig C`. -/
theorem realize_of_realize_toFormula_of_isQF {M : Type*} [langEquiv.Structure M] {n k : ℕ}
    (C : JaniczakConfig n k) :
    ∀ {φ : langEquiv.BoundedFormula Empty k}, φ.IsQF →
      ∀ {xs : Fin k → M}, C.toFormula.Realize Empty.elim xs →
        (φ.Realize Empty.elim xs ↔ evalQFOnConfig C φ = true)
  | .falsum, _, _, _ => by
    change (⊥ : langEquiv.BoundedFormula Empty k).Realize Empty.elim _ ↔ _
    simp [evalQFOnConfig]
  | .equal t₁ t₂, _, xs, hC => by
    have hreal := (realize_toFormula_iff C xs).1 hC; simp only [evalQFOnConfig]
    change t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) ↔ _
    rw [realize_evalTermVar, realize_evalTermVar]; exact hreal.1 _ _
  | .rel R ts, _, xs, hC => by
    have hreal := (realize_toFormula_iff C xs).1 hC; cases R
    have hts0 := realize_evalTermVar (ts 0) xs; have hts1 := realize_evalTermVar (ts 1) xs
    change Structure.RelMap (L := langEquiv) EquivRelSym.eqv
      (fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) ↔ _
    have hvec : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim Empty.elim xs)) =
        ![xs (evalTermVar (ts 0)), xs (evalTermVar (ts 1))] := by
      funext i; fin_cases i <;> simp [hts0, hts1]
    rw [hvec, ← eqvRel_def]; exact hreal.2.1 _ _
  | .imp φ₁ φ₂, hφ, xs, hC => by
    obtain ⟨h1, h2⟩ := isQF_imp_iff.1 hφ
    have ih₁ := realize_of_realize_toFormula_of_isQF C h1 hC
    have ih₂ := realize_of_realize_toFormula_of_isQF C h2 hC
    rw [BoundedFormula.realize_imp, evalQFOnConfig, ih₁, ih₂]
    cases evalQFOnConfig C φ₁ <;> cases evalQFOnConfig C φ₂ <;> simp
  | .all φ, hφ, _, _ => (not_isQF_all φ hφ).elim

/-- **Facts 4 & 5**: Every quantifier-free formula is decided on each configuration `C`. -/
theorem evalQFOnConfig_dichotomy {n k : ℕ} (C : JaniczakConfig n k)
    {φ : langEquiv.BoundedFormula Empty k} (hφ : φ.IsQF) :
    (evalQFOnConfig C φ = true → theoryJ ⊨ᵇ (C.toFormula ⟹ φ).alls) ∧
    (evalQFOnConfig C φ = false → theoryJ ⊨ᵇ (C.toFormula ⟹ ∼φ).alls) := by
  refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩ <;> rw [Theory.models_sentence_iff] <;> intro M <;>
    rw [sentence_realize_iff_formula, BoundedFormula.realize_alls] <;> intro xs <;>
    rw [BoundedFormula.realize_imp] <;> intro hC
  · exact (realize_of_realize_toFormula_of_isQF C hφ hC).2 ht
  · rw [BoundedFormula.realize_not, realize_of_realize_toFormula_of_isQF C hφ hC, hf]; simp

/-- List of configurations satisfying a quantifier-free formula `φ`. -/
def elimQF (n k : ℕ) (φ : langEquiv.BoundedFormula Empty k) : List (JaniczakConfig n k) :=
  (allConfigs n k).filter fun C ↦ evalQFOnConfig C φ

/-- **Fact 6**: Every quantifier-free formula is equivalent over `theoryJ` to the disjunction of
configurations in `elimQF n k φ`. -/
theorem elimQF_iff_models {n k : ℕ} (hnk : k = 0 ∨ 1 ≤ n)
    {φ : langEquiv.BoundedFormula Empty k} (hφ : φ.IsQF) :
    theoryJ ⊨ᵇ (φ ⇔ ((elimQF n k φ).map (·.toFormula)).foldr (· ⊔ ·) ⊥).alls := by
  rw [Theory.models_sentence_iff]; intro M
  rw [sentence_realize_iff_formula, BoundedFormula.realize_alls]; intro xs
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_foldr_sup]; constructor
  · intro hreal; obtain ⟨C, hC⟩ := exists_config_realize hnk xs
    have hev := (realize_of_realize_toFormula_of_isQF C hφ hC).1 hreal
    exact ⟨C.toFormula, List.mem_map.2 ⟨C, List.mem_filter.2 ⟨mem_allConfigs C, hev⟩, rfl⟩, hC⟩
  · rintro ⟨_, hmem, hC⟩; obtain ⟨C, hfilt, rfl⟩ := List.mem_map.1 hmem
    exact (realize_of_realize_toFormula_of_isQF C hφ hC).2 (List.mem_filter.1 hfilt).2

/-- **Fact 7**: Eliminating an existential quantifier from a configuration formula `C.toFormula`
with `k < n` yields `C.restrict.toFormula`. -/
theorem restrict_iff_ex_models {n k : ℕ} (hk : k < n) (C : JaniczakConfig n (k + 1)) :
    theoryJ ⊨ᵇ (C.restrict.toFormula ⇔ ∃' C.toFormula).alls := by
  rw [Theory.models_sentence_iff]
  intro M
  rw [sentence_realize_iff_formula, BoundedFormula.realize_alls]
  intro xs
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex]
  constructor
  · intro hrest
    rw [realize_toFormula_iff] at hrest
    simp only [C.eqRel_restrict, C.eRel_restrict, C.smallSizes_restrict,
      C.classSize_restrict] at hrest
    let v : Fin (k + 1) := Fin.last k
    have hv_ne (j : Fin k) : j.castSucc ≠ v := (Fin.castSucc_lt_last j).ne
    have hexists : ∃ y : M,
        (∀ j : Fin k, (xs j = y ↔ C.eqRel j.castSucc v = true)) ∧
        (∀ j : Fin k, (eqvRel M (xs j) y ↔ C.eRel j.castSucc v = true)) ∧
        (if C.classSize v < n then hasClassExact M y (C.classSize v)
         else hasClassGe M y n) := by
      by_cases heqCase : ∃ i : Fin k, C.eqRel i.castSucc v = true
      · obtain ⟨i, hi⟩ := heqCase
        refine ⟨xs i, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
        · rw [hrest.1 j i]
          exact ⟨fun h ↦ C.eqRel_trans _ _ _ h hi,
            fun h ↦ C.eqRel_trans _ _ _ h (C.eqRel_symm _ _ hi)⟩
        · have heqv : C.eRel i.castSucc v = true := C.eqRel_le_eRel _ _ hi
          rw [hrest.2.1 j i]
          exact ⟨fun h ↦ C.eRel_trans _ _ _ h heqv,
            fun h ↦ C.eRel_trans _ _ _ h (C.eRel_symm _ _ heqv)⟩
        · have heqv : C.eRel i.castSucc v = true := C.eqRel_le_eRel _ _ hi
          have hsz := C.classSize_congr i.castSucc v heqv
          simpa [hsz] using hrest.2.2.2 i
      · push Not at heqCase
        have heqF (i : Fin k) : C.eqRel i.castSucc v = false := Bool.eq_false_iff.2 (heqCase i)
        by_cases heCase : ∃ i : Fin k, C.eRel i.castSucc v = true
        · obtain ⟨i, hi⟩ := heCase
          have hsz := C.classSize_congr i.castSucc v hi
          have hnew : ∃ y : M, eqvRel M (xs i) y ∧ ∀ j : Fin k, xs j ≠ y := by
            by_cases hlt : C.classSize v < n
            · have hx := hrest.2.2.2 i
              simp only [hsz, hlt, ↓reduceIte] at hx
              classical
              let I : Finset (Fin k) := Finset.univ.filter fun j ↦ C.eRel i.castSucc j.castSucc
              let U : Finset M := I.image xs
              have hchoose : ∀ u ∈ U, ∃ j ∈ I, xs j = u := fun u hu ↦ Finset.mem_image.1 hu
              let S : Finset (Fin k) :=
                  U.attach.image fun u ↦ Classical.choose (hchoose u.val u.property)
              have hS_sub : S ⊆ I := fun j hj ↦ by
                obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hj
                exact (Classical.choose_spec (hchoose u.val u.property)).1
              have hS_inj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → xs a ≠ xs b := fun a ha b hb hab heqx ↦ by
                obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 ha
                obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hb
                have hu := (Classical.choose_spec (hchoose u.val u.property)).2
                have hw := (Classical.choose_spec (hchoose w.val w.property)).2
                have huw : u = w := Subtype.ext (hu.symm.trans (heqx.trans hw))
                exact hab (congrArg (fun z : { x // x ∈ U } ↦ Classical.choose
                    (hchoose z.val z.property))
                  huw)
              have hU_sub : U ⊆ S.image xs := fun u hu ↦ Finset.mem_image.2
                ⟨Classical.choose (hchoose u hu),
                  Finset.mem_image.2 ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩,
                  (Classical.choose_spec (hchoose u hu)).2⟩
              have hS_card : U.card ≤ S.card :=
                (Finset.card_le_card hU_sub).trans Finset.card_image_le
              let T' : Finset (Fin (k + 1)) := insert v (S.map Fin.castSuccEmb)
              have hv_nmem : v ∉ S.map Fin.castSuccEmb := by
                simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
                intro j _ hj
                exact hv_ne j hj
              have hT_card := C.classCount_le i.castSucc (hsz ▸ hlt) T'
                (fun z hz ↦ by
                  rcases Finset.mem_insert.1 hz with rfl | hz'
                  · exact hi
                  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hz'
                    exact (Finset.mem_filter.1 (hS_sub hj)).2)
                (fun a ha b hb hab ↦ by
                  rcases Finset.mem_insert.1 ha with rfl | ha' <;>
                    rcases Finset.mem_insert.1 hb with rfl | hb'
                  · exact (hab rfl).elim
                  · obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hb'
                    exact Bool.eq_false_iff.2 fun ht ↦ heqCase j (C.eqRel_symm _ _ ht)
                  · obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 ha'
                    exact heqF j
                  · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.1 ha'
                    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.1 hb'
                    have hne12 : j₁ ≠ j₂ := fun h ↦ hab (congrArg Fin.castSucc h)
                    exact Bool.eq_false_iff.2 fun ht ↦ hS_inj j₁ hj₁ j₂ hj₂ hne12
                      ((hrest.1 j₁ j₂).2 ht))
              rw [Finset.card_insert_of_notMem hv_nmem, Finset.card_map, hsz] at hT_card
              have hgeU : hasClassGe M (xs i) (U.card + 1) :=
                hasClassGe_mono (by omega) hx.1
              obtain ⟨y, hyEqv, hyNot⟩ := exists_eqv_not_mem_finset U hgeU
              refine ⟨y, hyEqv, fun j hj ↦ ?_⟩
              have heji : eqvRel M (xs i) (xs j) := hj ▸ hyEqv
              have hmemI : j ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, (hrest.2.1 i j).1 heji⟩
              exact hyNot (Finset.mem_image.2 ⟨j, hmemI, hj⟩)
            · have hszv : C.classSize v = n := le_antisymm (C.classSize_le v) (Nat.le_of_not_lt hlt)
              have hx := hrest.2.2.2 i
              simp only [hsz, hszv, lt_self_iff_false, ↓reduceIte] at hx
              classical
              let U : Finset M := Finset.univ.image xs
              have hU : U.card ≤ k := (Finset.card_image_le).trans (by simp)
              have hgeU : hasClassGe M (xs i) (U.card + 1) :=
                hasClassGe_mono (by omega) hx
              obtain ⟨y, hyEqv, hyNot⟩ := exists_eqv_not_mem_finset U hgeU
              exact ⟨y, hyEqv, fun j hj ↦ hyNot (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)⟩
          obtain ⟨y, hyEqv, hyNe⟩ := hnew
          refine ⟨y, fun j ↦ ⟨fun h ↦ (hyNe j h).elim, fun h ↦ by rw [heqF j] at h; cases h⟩,
            fun j ↦ ?_, ?_⟩
          · have htrans : eqvRel M (xs j) y ↔ eqvRel M (xs j) (xs i) :=
              ⟨fun h ↦ eqvRel_trans h (eqvRel_symm hyEqv), fun h ↦ eqvRel_trans h hyEqv⟩
            rw [htrans, hrest.2.1 j i]
            exact ⟨fun h ↦ C.eRel_trans _ _ _ h hi,
              fun h ↦ C.eRel_trans _ _ _ h (C.eRel_symm _ _ hi)⟩
          · have hx := hrest.2.2.2 i
            rw [hsz] at hx
            split_ifs at hx ⊢ with hlt
            · exact (hasClassExact_congr hyEqv (C.classSize v)).1 hx
            · exact (hasClassGe_congr hyEqv n).1 hx
        · push Not at heCase
          have heF (i : Fin k) : C.eRel i.castSucc v = false := Bool.eq_false_iff.2 (heCase i)
          by_cases hlt : C.classSize v < n
          · have hmem : C.classSize v ∈ C.smallSizes := C.classSize_mem v hlt
            have hge1 : 1 ≤ C.classSize v := C.classSize_ge v
            have hsent : M ⊨ sentA (C.classSize v - 1) :=
              (hrest.2.2.1 (C.classSize v - 1) (by omega)).2 (by simpa [Nat.sub_add_cancel hge1])
            obtain ⟨y, hy⟩ := (realize_sentA _).1 hsent
            rw [Nat.sub_add_cancel hge1] at hy
            have hnoEqv : ∀ j : Fin k, ¬ eqvRel M (xs j) y := fun j hj ↦ by
              have hexj : hasClassExact M (xs j) (C.classSize v) :=
                (hasClassExact_congr hj (C.classSize v)).2 hy
              have hszj : C.classSize j.castSucc = C.classSize v := by
                have hxj := hrest.2.2.2 j
                split_ifs at hxj with hltj
                · by_contra hne
                  rcases lt_or_gt_of_ne hne with h1 | h2
                  · exact hxj.2 (hasClassGe_mono h1 hexj.1)
                  · exact hexj.2 (hasClassGe_mono h2 hxj.1)
                · exact (hexj.2 (hasClassGe_mono (by omega) hxj)).elim
              have hevj := C.smallSize_unique v j.castSucc hlt hszj.symm
              exact heCase j (C.eRel_symm _ _ hevj)
            refine ⟨y, fun j ↦ ⟨fun h ↦ (hnoEqv j (h ▸ eqvRel_refl y)).elim,
              fun h ↦ by rw [heqF j] at h; cases h⟩,
              fun j ↦ ⟨fun h ↦ (hnoEqv j h).elim, fun h ↦ by rw [heF j] at h; cases h⟩,
              by simp [hlt, hy]⟩
          · have hszv : C.classSize v = n := le_antisymm (C.classSize_le v) (Nat.le_of_not_lt hlt)
            obtain ⟨f, hfGe, hfDisj⟩ := (theoryJ_model_iff.1 M.is_model).2.2.2.2 n
            classical
            let hit : Fin k → Finset (Fin n) := fun j ↦
              Finset.univ.filter fun a : Fin n ↦ eqvRel M (xs j) (f a)
            have hit_le (j : Fin k) : (hit j).card ≤ 1 := by
              refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
              have hfa := (Finset.mem_filter.1 ha).2
              have hfb := (Finset.mem_filter.1 hb).2
              have hab : eqvRel M (f a) (f b) := eqvRel_trans (eqvRel_symm hfa) hfb
              rcases lt_trichotomy a.val b.val with h1 | h2 | h3
              · exact (hfDisj a b h1 hab).elim
              · exact Fin.ext h2
              · exact (hfDisj b a h3 (eqvRel_symm hab)).elim
            let bad : Finset (Fin n) := Finset.univ.biUnion hit
            have hbad_lt : bad.card < (Finset.univ : Finset (Fin n)).card := by
              calc bad.card ≤ ∑ j : Fin k, (hit j).card := Finset.card_biUnion_le
                _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ ↦ hit_le j
                _ = k := by simp
                _ < n := hk
                _ = (Finset.univ : Finset (Fin n)).card := by simp
            have hneUniv : bad ≠ Finset.univ := fun h ↦ by
              rw [h] at hbad_lt
              exact lt_irrefl _ hbad_lt
            obtain ⟨a, ha⟩ : ∃ a : Fin n, a ∉ bad := by
              by_contra hall
              push Not at hall
              exact hneUniv (Finset.eq_univ_of_forall hall)
            have hnoEqv : ∀ j : Fin k, ¬ eqvRel M (xs j) (f a) := fun j hj ↦
              ha (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2
                ⟨Finset.mem_univ _, hj⟩⟩)
            refine ⟨f a, fun j ↦ ⟨fun h ↦ (hnoEqv j (h ▸ eqvRel_refl (f a))).elim,
              fun h ↦ by rw [heqF j] at h; cases h⟩,
              fun j ↦ ⟨fun h ↦ (hnoEqv j h).elim, fun h ↦ by rw [heF j] at h; cases h⟩,
              by simp [hlt, hfGe a]⟩
    obtain ⟨y, hyEq, hyE, hySz⟩ := hexists
    refine ⟨y, (realize_toFormula_iff C (Fin.snoc xs y)).2 ⟨fun a b ↦ ?_, fun a b ↦ ?_,
      hrest.2.2.1, fun x ↦ ?_⟩⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · rw [Fin.snoc_last]; exact iff_of_true rfl (C.eqRel_refl v)
      · rw [Fin.snoc_last, Fin.snoc_castSucc, eq_comm, hyEq j]
        exact ⟨fun h ↦ C.eqRel_symm _ _ h, fun h ↦ C.eqRel_symm _ _ h⟩
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hyEq i
      · simp only [Fin.snoc_castSucc]; exact hrest.1 i j
    · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · rw [Fin.snoc_last]; exact iff_of_true (eqvRel_refl y) (C.eRel_refl v)
      · have hsym : eqvRel M y (xs j) ↔ eqvRel M (xs j) y :=
          ⟨fun h ↦ eqvRel_symm h, fun h ↦ eqvRel_symm h⟩
        rw [Fin.snoc_last, Fin.snoc_castSucc, hsym, hyE j]
        exact ⟨fun h ↦ C.eRel_symm _ _ h, fun h ↦ C.eRel_symm _ _ h⟩
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hyE i
      · simp only [Fin.snoc_castSucc]; exact hrest.2.1 i j
    · refine Fin.lastCases ?_ (fun i ↦ ?_) x
      · simp only [Fin.snoc_last]; exact hySz
      · simp only [Fin.snoc_castSucc]; exact hrest.2.2.2 i
  · rintro ⟨y, hy⟩
    rw [realize_toFormula_iff] at hy ⊢
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, hy.2.2.1, fun x ↦ ?_⟩
    · simpa [C.eqRel_restrict] using hy.1 i.castSucc j.castSucc
    · simpa [C.eRel_restrict] using hy.2.1 i.castSucc j.castSucc
    · simpa [C.classSize_restrict] using hy.2.2.2 x.castSucc

end JaniczakConfig

/-! ### 4. Propositional Boolean Expressions Over `sentA` -/

/-- Algebraic inductive syntax for propositional Boolean combinations of the sentences `sentA n`. -/
inductive JaniczakBoolExpr : Type
  | bot : JaniczakBoolExpr
  | atom (n : ℕ) : JaniczakBoolExpr
  | imp (e₁ e₂ : JaniczakBoolExpr) : JaniczakBoolExpr
  deriving DecidableEq

namespace JaniczakBoolExpr

/-- Interpret a `JaniczakBoolExpr` as a `langEquiv.Sentence`. -/
def toSentence : JaniczakBoolExpr → langEquiv.Sentence
  | .bot => ⊥
  | .atom n => sentA n
  | .imp e₁ e₂ => e₁.toSentence ⟹ e₂.toSentence

theorem toSentence_def :
    JaniczakBoolExpr.toSentence = fun e ↦ match e with
      | .bot => ⊥
      | .atom n => sentA n
      | .imp e₁ e₂ => e₁.toSentence ⟹ e₂.toSentence := by
  funext e
  cases e <;> rfl

@[simp] theorem toSentence_bot : JaniczakBoolExpr.bot.toSentence = ⊥ := by rfl

@[simp] theorem toSentence_atom (n : ℕ) : (JaniczakBoolExpr.atom n).toSentence = sentA n := by rfl

@[simp] theorem toSentence_imp (e₁ e₂ : JaniczakBoolExpr) :
    (e₁.imp e₂).toSentence = e₁.toSentence ⟹ e₂.toSentence := by rfl

/-- Evaluate a `JaniczakBoolExpr` against a Boolean valuation `v : ℕ → Bool`. -/
def eval (v : ℕ → Bool) : JaniczakBoolExpr → Bool
  | .bot => false
  | .atom n => v n
  | .imp e₁ e₂ => !(e₁.eval v) || e₂.eval v

theorem eval_def (v : ℕ → Bool) :
    JaniczakBoolExpr.eval v = fun e ↦ match e with
      | .bot => false
      | .atom n => v n
      | .imp e₁ e₂ => !(e₁.eval v) || e₂.eval v := by
  funext e
  cases e <;> rfl

@[simp] theorem eval_bot (v : ℕ → Bool) : JaniczakBoolExpr.bot.eval v = false := by rfl

@[simp] theorem eval_atom (v : ℕ → Bool) (n : ℕ) : (JaniczakBoolExpr.atom n).eval v = v n := by rfl

@[simp] theorem eval_imp (v : ℕ → Bool) (e₁ e₂ : JaniczakBoolExpr) :
    (e₁.imp e₂).eval v = (!(e₁.eval v) || e₂.eval v) := by rfl

/-- Finite set of atom indices occurring in a `JaniczakBoolExpr`. -/
def atoms : JaniczakBoolExpr → Finset ℕ
  | .bot => ∅
  | .atom n => {n}
  | .imp e₁ e₂ => e₁.atoms ∪ e₂.atoms

@[simp] theorem atoms_bot : JaniczakBoolExpr.bot.atoms = ∅ := by rfl

@[simp] theorem atoms_atom (n : ℕ) : (JaniczakBoolExpr.atom n).atoms = {n} := by rfl

@[simp] theorem atoms_imp (e₁ e₂ : JaniczakBoolExpr) :
    (e₁.imp e₂).atoms = e₁.atoms ∪ e₂.atoms := by rfl

/-- Strict upper bound on all atom indices occurring in a `JaniczakBoolExpr`. -/
def bound : JaniczakBoolExpr → ℕ
  | .bot => 0
  | .atom n => n + 1
  | .imp e₁ e₂ => max e₁.bound e₂.bound

@[simp] theorem bound_bot : JaniczakBoolExpr.bot.bound = 0 := by rfl

@[simp] theorem bound_atom (n : ℕ) : (JaniczakBoolExpr.atom n).bound = n + 1 := by rfl

@[simp] theorem bound_imp (e₁ e₂ : JaniczakBoolExpr) :
    (e₁.imp e₂).bound = max e₁.bound e₂.bound := by rfl

/-- Every atom index occurring in `e` is strictly less than `e.bound`. -/
theorem mem_atoms_lt_bound : ∀ {e : JaniczakBoolExpr} {s : ℕ}, s ∈ e.atoms → s < e.bound
  | .bot, _, hs => by simp at hs
  | .atom n, _, hs => by simp only [atoms_atom, Finset.mem_singleton] at hs; subst hs; simp
  | .imp e₁ e₂, s, hs => by
    simp only [atoms_imp, Finset.mem_union] at hs
    rcases hs with h1 | h2
    · exact lt_of_lt_of_le (mem_atoms_lt_bound h1) (le_max_left _ _)
    · exact lt_of_lt_of_le (mem_atoms_lt_bound h2) (le_max_right _ _)

/-- Boolean evaluation depends only on values at indices `< e.bound`. -/
theorem eval_congr_lt {v₁ v₂ : ℕ → Bool} :
    ∀ {e : JaniczakBoolExpr}, (∀ s < e.bound, v₁ s = v₂ s) → e.eval v₁ = e.eval v₂
  | .bot, _ => rfl
  | .atom n, h => h n (by simp)
  | .imp e₁ e₂, h => by
    have h1 := eval_congr_lt (e := e₁) fun s hs ↦ h s (lt_of_lt_of_le hs (le_max_left _ _))
    have h2 := eval_congr_lt (e := e₂) fun s hs ↦ h s (lt_of_lt_of_le hs (le_max_right _ _))
    simp [h1, h2]

end JaniczakBoolExpr

/-! ### 5. Semantic Completeness of `JaniczakBoolExpr` Over `theoryJ` and `janiczExt` -/

private def maskOf (v : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if v n then maskOf v n ||| 2 ^ n else maskOf v n

private lemma maskOf_lt (v : ℕ → Bool) : ∀ n : ℕ, maskOf v n < 2 ^ n
  | 0 => by simp [maskOf]
  | n + 1 => by
    rw [maskOf]
    split_ifs
    · exact Nat.or_lt_two_pow (lt_trans (maskOf_lt v n) (by simp [pow_succ]))
        (by simp [pow_succ])
    · exact lt_trans (maskOf_lt v n) (by simp [pow_succ])

private lemma testBit_maskOf (v : ℕ → Bool) :
    ∀ {n i : ℕ}, i < n → (maskOf v n).testBit i = v i
  | 0, _, hi => by omega
  | n + 1, i, hi => by
    rw [maskOf]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · split_ifs
      · rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false hlt.ne', Bool.or_false,
          testBit_maskOf v hlt]
      · exact testBit_maskOf v hlt
    · have hfalse : (maskOf v i).testBit i = false := Nat.testBit_lt_two_pow (maskOf_lt v i)
      cases v i
      · simp [hfalse]
      · simp [Nat.testBit_or]

/-- Every Boolean valuation agrees on `[0, b)` with the bit-mask of a number `< 2 ^ b`. -/
theorem exists_mask_testBit_eq (v : ℕ → Bool) (b : ℕ) :
    ∃ mask < 2 ^ b, ∀ i < b, mask.testBit i = v i :=
  ⟨maskOf v b, maskOf_lt v b, fun _ h ↦ testBit_maskOf v h⟩

private lemma realize_toSentence_iff {M : Type*} [langEquiv.Structure M]
    (e : JaniczakBoolExpr) :
    (M ⊨ e.toSentence) ↔
      e.eval (fun n ↦ @decide (M ⊨ sentA n) (Classical.propDecidable _)) = true := by
  induction e with
  | bot => simp
  | atom n => simp
  | imp e₁ e₂ ih₁ ih₂ =>
    rw [JaniczakBoolExpr.toSentence_imp, Sentence.realize_imp, ih₁, ih₂, JaniczakBoolExpr.eval_imp]
    cases e₁.eval (fun n ↦ @decide (M ⊨ sentA n) (Classical.propDecidable _)) <;>
      cases e₂.eval (fun n ↦ @decide (M ⊨ sentA n) (Classical.propDecidable _)) <;> simp

/-- Exact truth-table characterization of when `theoryJ ⊨ᵇ e.toSentence`. -/
theorem theoryJ_models_toSentence_iff (e : JaniczakBoolExpr) :
    theoryJ ⊨ᵇ e.toSentence ↔ ∀ v : ℕ → Bool, e.eval v = true := by
  classical
  constructor
  · intro h v
    let S : Set ℕ := { n | v n = true }
    have _ := janiczakCarrier_models_theoryJ S
    have hsat := (realize_toSentence_iff (M := JaniczakCarrier S) e).1
      (h.realize_sentence (JaniczakCarrier S))
    have hval : (fun n ↦ @decide (JaniczakCarrier S ⊨ sentA n) (Classical.propDecidable _)) = v :=
      funext fun n ↦ by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, janiczakCarrier_realize_sentA_iff]
        rfl
    rwa [hval] at hsat
  · intro h
    rw [Theory.models_sentence_iff]
    intro M
    exact (realize_toSentence_iff e).2 (h _)

/-- Exact characterization of when `theoryJ ⊨ᵇ (conjBits n j ⟹ e.toSentence)`. -/
theorem theoryJ_models_conjBits_imp_iff (n j : ℕ) (e : JaniczakBoolExpr) :
    theoryJ ⊨ᵇ (conjBits n j ⟹ e.toSentence) ↔
      ∀ v : ℕ → Bool, (∀ i < n, v i = j.testBit i) → e.eval v = true := by
  classical
  constructor
  · intro h v hv
    let S : Set ℕ := { i | v i = true }
    have _ := janiczakCarrier_models_theoryJ S
    have hcb : JaniczakCarrier S ⊨ conjBits n j := by
      rw [realize_conjBits]
      intro i hi
      rw [janiczakCarrier_realize_sentA_iff]
      simp [S, hv i hi]
    have hsat := h.realize_sentence (JaniczakCarrier S)
    rw [Sentence.realize_imp] at hsat
    have hsat' := hsat hcb
    rw [realize_toSentence_iff] at hsat'
    have hval : (fun i ↦ @decide (JaniczakCarrier S ⊨ sentA i) (Classical.propDecidable _)) = v :=
      funext fun i ↦ by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, janiczakCarrier_realize_sentA_iff]
        rfl
    rwa [hval] at hsat'
  · intro h
    rw [Theory.models_sentence_iff]
    intro M
    rw [Sentence.realize_imp]
    intro hcb
    rw [realize_conjBits] at hcb
    rw [realize_toSentence_iff]
    refine h _ fun i hi ↦ ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hcb i hi

/-- Exact finite-mask truth-table characterization of when `janiczExt B C ⊨ᵇ e.toSentence`. -/
theorem janiczExt_models_iff {B C : Set ℕ} (hBC : Disjoint B C) (e : JaniczakBoolExpr) :
    janiczExt B C ⊨ᵇ e.toSentence ↔
      ∀ mask < 2 ^ e.bound,
        (∀ i < e.bound, (i ∈ B → mask.testBit i = true) ∧ (i ∈ C → mask.testBit i = false)) →
          e.eval mask.testBit = true := by
  classical
  constructor
  · intro h mask hlt hcompat
    let S : Set ℕ := (B \ { i | i < e.bound }) ∪ { i | i < e.bound ∧ mask.testBit i = true }
    have hBS : B ⊆ S := fun i hi ↦ by
      by_cases hib : i < e.bound
      · exact Or.inr ⟨hib, (hcompat i hib).1 hi⟩
      · exact Or.inl ⟨hi, hib⟩
    have hSC : Disjoint S C := Set.disjoint_left.2 fun i hiS hiC ↦ by
      rcases hiS with ⟨hiB, _⟩ | ⟨hib, hbit⟩
      · exact Set.disjoint_left.1 hBC hiB hiC
      · have hfalse := (hcompat i hib).2 hiC
        rw [hbit] at hfalse
        cases hfalse
    have _ := janiczakCarrier_models_janiczExt hBS hSC
    have hsat := (realize_toSentence_iff (M := JaniczakCarrier S) e).1
      (h.realize_sentence (JaniczakCarrier S))
    have hcongr :
        e.eval (fun i ↦ @decide (JaniczakCarrier S ⊨ sentA i) (Classical.propDecidable _)) =
          e.eval mask.testBit := by
      refine JaniczakBoolExpr.eval_congr_lt fun i hi ↦ ?_
      rw [Bool.eq_iff_iff, decide_eq_true_eq, janiczakCarrier_realize_sentA_iff]
      constructor
      · rintro (⟨_, hib⟩ | ⟨_, hbit⟩)
        · exact (hib hi).elim
        · exact hbit
      · intro hbit
        exact Or.inr ⟨hi, hbit⟩
    rwa [hcongr] at hsat
  · intro h
    rw [Theory.models_sentence_iff]
    intro M
    let v : ℕ → Bool := fun i ↦ @decide (M ⊨ sentA i) (Classical.propDecidable _)
    let mask := maskOf v e.bound
    have hev := h mask (maskOf_lt v e.bound) fun i hi ↦ by
      rw [testBit_maskOf v hi]
      refine ⟨fun hiB ↦ ?_, fun hiC ↦ ?_⟩
      · have hsat : M ⊨ sentA i :=
          M.is_model.realize_of_mem _ (Or.inl (Or.inr ⟨i, hiB, rfl⟩))
        simp only [v, decide_eq_true_eq]
        exact hsat
      · have hnsat : M ⊨ ∼(sentA i) :=
          M.is_model.realize_of_mem _ (Or.inr ⟨i, hiC, rfl⟩)
        rw [Sentence.realize_not] at hnsat
        simp only [v, decide_eq_false_iff_not]
        exact hnsat
    have hcongr : e.eval v = e.eval mask.testBit :=
      JaniczakBoolExpr.eval_congr_lt fun i hi ↦ (testBit_maskOf v hi).symm
    rw [realize_toSentence_iff, hcongr]
    exact hev

/-! ### 6. Extended-Signature Quantifier Elimination and Theorem `janicz` -/

private def evalExtTermVar {k : ℕ} : langEquivExt.Term (Empty ⊕ Fin k) → Fin k
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => i
  | .func f _ => Empty.elim f

private lemma realize_evalExtTermVar {M : Type*} [langEquivExt.Structure M] {k : ℕ}
    (t : langEquivExt.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    t.realize (Sum.elim Empty.elim xs) = xs (evalExtTermVar t) := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rfl
  | func f _ => exact Empty.elim f

private def extQFBound {k : ℕ} : langEquivExt.BoundedFormula Empty k → ℕ
  | .falsum => 0
  | .equal _ _ => 0
  | .rel R _ => match R with
    | .eqv => 0
    | .predA m => m + 2
    | .predB m => m + 1
  | .imp φ₁ φ₂ => max (extQFBound φ₁) (extQFBound φ₂)
  | .all _ => 0

private def evalExtQF {n k : ℕ} (C : JaniczakConfig n k) :
    langEquivExt.BoundedFormula Empty k → Bool
  | .falsum => false
  | .equal t₁ t₂ => C.eqRel (evalExtTermVar t₁) (evalExtTermVar t₂)
  | .rel R ts => match R with
    | .eqv => C.eRel (evalExtTermVar (ts 0)) (evalExtTermVar (ts 1))
    | .predA m => decide (m + 1 ∈ C.smallSizes)
    | .predB m => decide (m + 1 ≤ C.classSize (evalExtTermVar (ts 0)))
  | .imp φ₁ φ₂ => !(evalExtQF C φ₁) || evalExtQF C φ₂
  | .all _ => false

private lemma realize_extQF_of_toExtFormula {M : Type*} [langEquivExt.Structure M]
    [hM : M ⊨ theoryJExt] {n k : ℕ} (C : JaniczakConfig n k) :
    ∀ {ψ : langEquivExt.BoundedFormula Empty k}, ψ.IsQF → extQFBound ψ ≤ n →
      ∀ {xs : Fin k → M}, C.toExtFormula.Realize Empty.elim xs →
        (ψ.Realize Empty.elim xs ↔ evalExtQF C ψ = true)
  | .falsum, _, _, _, _ => by
    change (⊥ : langEquivExt.BoundedFormula Empty k).Realize Empty.elim _ ↔ _
    simp [evalExtQF]
  | .equal t₁ t₂, _, _, xs, hC => by
    have hreal := (JaniczakConfig.realize_toExtFormula_rel C xs).1 hC
    simp only [evalExtQF]
    change t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) ↔ _
    rw [realize_evalExtTermVar, realize_evalExtTermVar]
    exact hreal.1 _ _
  | .rel R ts, _, hb, xs, hC => by
    let s : langEquiv.Structure M :=
      structureOfEquiv (fun x y : M ↦ Structure.RelMap (L := langEquivExt) .eqv ![x, y])
    obtain ⟨_, _, hB⟩ := theoryJExt_reduct_spec (M := M)
    have hreal := (JaniczakConfig.realize_toExtFormula_rel C xs).1 hC
    cases R with
    | eqv =>
      have hvec : (fun i : Fin 2 ↦ Term.realize (L := langEquivExt)
          (Sum.elim Empty.elim xs) (ts i)) =
          ![xs (evalExtTermVar (ts 0)), xs (evalExtTermVar (ts 1))] := by
        funext i
        fin_cases i <;> simp [realize_evalExtTermVar]
      change Structure.RelMap (L := langEquivExt) .eqv _ ↔ _
      rw [hvec]
      exact hreal.2.1 _ _
    | predA m =>
      have hvec : (fun i : Fin 0 ↦ Term.realize (L := langEquivExt)
          (Sum.elim Empty.elim xs) (ts i)) = ![] := Subsingleton.elim _ _
      change Structure.RelMap (L := langEquivExt) (M := M) (.predA m) _ ↔ _
      rw [hvec]
      simp only [extQFBound] at hb
      simpa [evalExtQF] using hreal.2.2.1 m (by omega)
    | predB m =>
      have hvec : (fun i : Fin 1 ↦ Term.realize (L := langEquivExt)
          (Sum.elim Empty.elim xs) (ts i)) = ![xs (evalExtTermVar (ts 0))] := by
        funext i
        fin_cases i
        simp [realize_evalExtTermVar]
      change Structure.RelMap (L := langEquivExt) (.predB m) _ ↔ _
      rw [hvec, hB]
      simp only [extQFBound] at hb
      simp only [evalExtQF, decide_eq_true_eq]
      set x := evalExtTermVar (ts 0)
      have hx := hreal.2.2.2 x
      have hsub : C.classSize x - 1 + 1 = C.classSize x := by
        have := C.classSize_ge x
        omega
      split_ifs at hx with hlt
      · rw [hB, hB, hsub] at hx
        constructor
        · intro hge
          by_contra hgt
          exact hx.2 (@hasClassGe_mono M s (xs x) (C.classSize x + 1) (m + 1) (by omega) hge)
        · intro hle
          exact @hasClassGe_mono M s (xs x) (m + 1) (C.classSize x) hle hx.1
      · have hn : C.classSize x = n := le_antisymm (C.classSize_le x) (Nat.le_of_not_lt hlt)
        rw [hB, hsub, hn] at hx
        have hle : m + 1 ≤ C.classSize x := by omega
        exact ⟨fun _ ↦ hle, fun _ ↦ @hasClassGe_mono M s (xs x) (m + 1) n (by omega) hx⟩
  | .imp ψ₁ ψ₂, hψ, hb, xs, hC => by
    obtain ⟨h1, h2⟩ := isQF_imp_iff.1 hψ
    simp only [extQFBound, max_le_iff] at hb
    have ih₁ := realize_extQF_of_toExtFormula C h1 hb.1 hC
    have ih₂ := realize_extQF_of_toExtFormula C h2 hb.2 hC
    rw [BoundedFormula.realize_imp, evalExtQF, ih₁, ih₂]
    cases evalExtQF C ψ₁ <;> cases evalExtQF C ψ₂ <;> simp
  | .all ψ, hψ, _, _, _ => (not_isQF_all ψ hψ).elim

private lemma exists_toExtFormula_of_models_theoryJExt {M : Type*} [langEquivExt.Structure M]
    [hM : M ⊨ theoryJExt] {n k : ℕ} (hn : 1 ≤ n) (xs : Fin k → M) :
    ∃ C : JaniczakConfig n k, C.toExtFormula.Realize Empty.elim xs := by
  let s : langEquiv.Structure M :=
    structureOfEquiv (fun x y : M ↦ Structure.RelMap (L := langEquivExt) .eqv ![x, y])
  obtain ⟨hModJ, hA, hB⟩ := theoryJExt_reduct_spec (M := M)
  obtain ⟨C, hC⟩ := @JaniczakConfig.exists_config_realize M s hModJ n k (Or.inr hn) xs
  refine ⟨C, (JaniczakConfig.realize_toExtFormula_rel C xs).2 ?_⟩
  rw [@JaniczakConfig.realize_toFormula_iff M s] at hC
  refine ⟨hC.1, hC.2.1, fun m hm ↦ ?_, fun x ↦ ?_⟩
  · rw [hA m]; exact hC.2.2.1 m hm
  · have hx := hC.2.2.2 x
    have hsub : C.classSize x - 1 + 1 = C.classSize x := by have := C.classSize_ge x; omega
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at hx
      rw [hB, hB, hsub]
      exact hx
    · simp only [hlt, ↓reduceIte] at hx
      have hn' : C.classSize x = n := le_antisymm (C.classSize_le x) (Nat.le_of_not_lt hlt)
      rw [hB, hsub, hn']
      exact hx

private lemma restrict_toExtFormula_iff_ex_models_theoryJExt {n k : ℕ} (hk : k < n)
    (C : JaniczakConfig n (k + 1)) :
    theoryJExt ⊨ᵇ (C.restrict.toExtFormula ⇔ ∃' C.toExtFormula).alls := by
  rw [Theory.models_sentence_iff]
  intro M
  rw [sentence_realize_iff_formula, BoundedFormula.realize_alls]
  intro xs
  let s : langEquiv.Structure M :=
    structureOfEquiv (fun x y : M ↦ Structure.RelMap (L := langEquivExt) .eqv ![x, y])
  obtain ⟨hModJ, hA, hB⟩ := theoryJExt_reduct_spec (M := M)
  have hiff (k' : ℕ) (D : JaniczakConfig n k') (ys : Fin k' → M) :
      BoundedFormula.Realize (M := M) D.toExtFormula Empty.elim ys ↔
        @BoundedFormula.Realize langEquiv M s Empty k' D.toFormula Empty.elim ys := by
    rw [JaniczakConfig.realize_toExtFormula_rel, @JaniczakConfig.realize_toFormula_iff M s]
    refine and_congr (forall₂_congr fun _ _ ↦ Iff.rfl)
      (and_congr (forall₂_congr fun _ _ ↦ Iff.rfl) (and_congr ?_ ?_))
    · exact forall₂_congr fun m _ ↦ by rw [hA m]
    · refine forall_congr' fun x ↦ ?_
      have hsub : D.classSize x - 1 + 1 = D.classSize x := by have := D.classSize_ge x; omega
      split_ifs with hlt
      · rw [hB, hB, hsub, @hasClassExact_def M s]
      · have hn' : D.classSize x = n := le_antisymm (D.classSize_le x) (Nat.le_of_not_lt hlt)
        rw [hB, hsub, hn']
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex, hiff k C.restrict xs]
  simp_rw [hiff (k + 1) C]
  have hf7 := (@JaniczakConfig.restrict_iff_ex_models n k hk C).realize_sentence (M := M)
  rw [@sentence_realize_iff_formula langEquiv M s, BoundedFormula.realize_alls] at hf7
  have hf7x := hf7 xs
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex] at hf7x
  exact hf7x

/-- Constructive quantifier-elimination map sending every `langEquiv`-formula to a
quantifier-free `langEquivExt`-formula equivalent modulo `theoryJExt`. -/
def elimExt : ∀ {k : ℕ}, langEquiv.BoundedFormula Empty k → langEquivExt.BoundedFormula Empty k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => langEquivToExt.onBoundedFormula (.equal t₁ t₂)
  | _, .rel R ts => langEquivToExt.onBoundedFormula (.rel R ts)
  | _, .imp φ₁ φ₂ => (elimExt φ₁).imp (elimExt φ₂)
  | k, .all φ =>
    let ψ := elimExt φ
    let n := max (k + 1) (extQFBound ψ)
    ∼((((JaniczakConfig.allConfigs n (k + 1)).filter fun C ↦ !evalExtQF C ψ).map
      fun C ↦ C.restrict.toExtFormula).foldr (· ⊔ ·) ⊥)

/-- Every formula produced by `elimExt` is quantifier-free. -/
theorem isQF_elimExt : ∀ {k : ℕ} (φ : langEquiv.BoundedFormula Empty k), (elimExt φ).IsQF
  | _, .falsum => BoundedFormula.IsQF.falsum
  | _, .equal _ _ => (BoundedFormula.IsAtomic.equal _ _).isQF
  | _, .rel _ _ => (BoundedFormula.IsAtomic.rel _ _).isQF
  | _, .imp φ₁ φ₂ => (isQF_elimExt φ₁).imp (isQF_elimExt φ₂)
  | _, .all _ =>
    (isQF_foldr_sup _ fun _ hmem ↦ by
      obtain ⟨C, _, rfl⟩ := List.mem_map.1 hmem
      exact JaniczakConfig.isQF_toExtFormula C.restrict).not

/-- Soundness and equivalence of `elimExt` modulo `theoryJExt`. -/
theorem theoryJExt_models_elimExt :
    ∀ {k : ℕ} (φ : langEquiv.BoundedFormula Empty k),
      theoryJExt ⊨ᵇ (langEquivToExt.onBoundedFormula φ ⇔ elimExt φ).alls
  | _, .falsum => by
    rw [Theory.models_sentence_iff]; intro M; rw [sentence_realize_iff_formula,
      BoundedFormula.realize_alls]; intro _; simp [elimExt]
  | _, .equal _ _ => by
    rw [Theory.models_sentence_iff]; intro M; rw [sentence_realize_iff_formula,
      BoundedFormula.realize_alls]; intro _; simp [elimExt]
  | _, .rel _ _ => by
    rw [Theory.models_sentence_iff]; intro M; rw [sentence_realize_iff_formula,
      BoundedFormula.realize_alls]; intro _; simp [elimExt]
  | _, .imp φ₁ φ₂ => by
    have ih₁ := theoryJExt_models_elimExt φ₁
    have ih₂ := theoryJExt_models_elimExt φ₂
    rw [Theory.models_sentence_iff] at ih₁ ih₂ ⊢
    intro M
    have h₁ := ih₁ M
    have h₂ := ih₂ M
    rw [sentence_realize_iff_formula, BoundedFormula.realize_alls] at h₁ h₂ ⊢
    intro xs
    have hx₁ := h₁ xs
    have hx₂ := h₂ xs
    rw [BoundedFormula.realize_iff] at hx₁ hx₂ ⊢
    change (langEquivToExt.onBoundedFormula φ₁ ⟹ langEquivToExt.onBoundedFormula φ₂).Realize
      Empty.elim xs ↔ ((elimExt φ₁).imp (elimExt φ₂)).Realize Empty.elim xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, hx₁, hx₂]
  | k, .all φ => by
    have ih := theoryJExt_models_elimExt φ
    rw [Theory.models_sentence_iff] at ih ⊢
    intro M
    let ψ := elimExt φ
    let n := max (k + 1) (extQFBound ψ)
    have hψ : ψ.IsQF := isQF_elimExt φ
    have hn1 : 1 ≤ n := by omega
    have hkn : k < n := by omega
    have hbn : extQFBound ψ ≤ n := le_max_right _ _
    have hih := ih M
    rw [sentence_realize_iff_formula, BoundedFormula.realize_alls] at hih
    rw [sentence_realize_iff_formula, BoundedFormula.realize_alls]
    intro xs
    rw [BoundedFormula.realize_iff]
    change BoundedFormula.Realize (M := M) (langEquivToExt.onBoundedFormula φ).all Empty.elim xs ↔
      BoundedFormula.Realize (M := M) (∼((((JaniczakConfig.allConfigs n (k + 1)).filter
        fun C ↦ !evalExtQF C ψ).map fun C ↦ C.restrict.toExtFormula).foldr (· ⊔ ·) ⊥))
        Empty.elim xs
    rw [BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_foldr_sup]
    constructor
    · intro hall ⟨_, hmem, hreal⟩
      obtain ⟨C, hfilt, rfl⟩ := List.mem_map.1 hmem
      have hev : evalExtQF C ψ = false := by simpa using (List.mem_filter.1 hfilt).2
      have hf7 := (restrict_toExtFormula_iff_ex_models_theoryJExt hkn C).realize_sentence (M := M)
      rw [sentence_realize_iff_formula, BoundedFormula.realize_alls] at hf7
      have hf7x := hf7 xs
      rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex] at hf7x
      obtain ⟨y, hy⟩ := hf7x.1 hreal
      have hψy := (realize_extQF_of_toExtFormula C hψ hbn hy).1
      have hφy := (BoundedFormula.realize_iff.1 (hih (Fin.snoc xs y))).1 (hall y)
      rw [hψy hφy] at hev
      cases hev
    · intro hno y
      have hψy : ¬ ψ.Realize Empty.elim (Fin.snoc xs y) → False := fun hnot ↦ by
        obtain ⟨C, hC⟩ := exists_toExtFormula_of_models_theoryJExt (M := M) hn1 (Fin.snoc xs y)
        have hev : evalExtQF C ψ = false := by
          cases he : evalExtQF C ψ
          · rfl
          · exact (hnot ((realize_extQF_of_toExtFormula C hψ hbn hC).2 he)).elim
        have hf7 := (restrict_toExtFormula_iff_ex_models_theoryJExt hkn C).realize_sentence (M := M)
        rw [sentence_realize_iff_formula, BoundedFormula.realize_alls] at hf7
        have hf7x := hf7 xs
        rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex] at hf7x
        have hrest := hf7x.2 ⟨y, hC⟩
        refine hno ⟨C.restrict.toExtFormula, List.mem_map.2 ⟨C, List.mem_filter.2
          ⟨JaniczakConfig.mem_allConfigs C, by simp [hev]⟩, rfl⟩, hrest⟩
      by_contra hnot
      exact hψy fun hψreal ↦ hnot ((BoundedFormula.realize_iff.1 (hih (Fin.snoc xs y))).2 hψreal)

/-- **Extended-signature quantifier elimination**: every `langEquiv`-formula is equivalent over
`theoryJExt` to a quantifier-free `langEquivExt`-formula. -/
theorem exists_isQF_ext_iff {k : ℕ} (φ : langEquiv.BoundedFormula Empty k) :
    ∃ ψ : langEquivExt.BoundedFormula Empty k,
      ψ.IsQF ∧ theoryJExt ⊨ᵇ (langEquivToExt.onBoundedFormula φ ⇔ ψ).alls :=
  ⟨elimExt φ, isQF_elimExt φ, theoryJExt_models_elimExt φ⟩

private def extQFToBoolExpr : langEquivExt.BoundedFormula Empty 0 → JaniczakBoolExpr
  | .falsum => .bot
  | .equal t₁ _ => Fin.elim0 (evalExtTermVar t₁)
  | .rel R ts => match R with
    | .eqv => Fin.elim0 (evalExtTermVar (ts 0))
    | .predA m => .atom m
    | .predB _ => Fin.elim0 (evalExtTermVar (ts 0))
  | .imp ψ₁ ψ₂ => .imp (extQFToBoolExpr ψ₁) (extQFToBoolExpr ψ₂)
  | .all _ => .bot

private lemma realize_extQFToBoolExpr_structureExt {M : Type*} [langEquiv.Structure M] :
    ∀ {ψ : langEquivExt.BoundedFormula Empty 0}, ψ.IsQF →
      (@Sentence.Realize langEquivExt M (structureExtOfStructure M) ψ ↔
        (M ⊨ (extQFToBoolExpr ψ).toSentence))
  | .falsum, _ => by
    let _ := structureExtOfStructure M
    rw [extQFToBoolExpr, JaniczakBoolExpr.toSentence_bot,
      @sentence_realize_iff_emptyElim langEquivExt M (structureExtOfStructure M),
      @sentence_realize_iff_emptyElim langEquiv M _]
    change (⊥ : langEquivExt.BoundedFormula Empty 0).Realize Empty.elim Fin.elim0 ↔
      (⊥ : langEquiv.BoundedFormula Empty 0).Realize Empty.elim Fin.elim0
    simp
  | .equal t₁ _, _ => Fin.elim0 (evalExtTermVar t₁)
  | .rel R ts, _ => by
    let _ := structureExtOfStructure M
    cases R with
    | eqv => exact Fin.elim0 (evalExtTermVar (ts 0))
    | predA m =>
      rw [extQFToBoolExpr, JaniczakBoolExpr.toSentence_atom,
        @sentence_realize_iff_emptyElim langEquivExt M (structureExtOfStructure M)]
      change (Relations.boundedFormula (L := langEquivExt) (.predA m) ts).Realize
        Empty.elim Fin.elim0 ↔ M ⊨ sentA m
      rw [BoundedFormula.realize_rel]
      rfl
    | predB _ => exact Fin.elim0 (evalExtTermVar (ts 0))
  | .imp ψ₁ ψ₂, hψ => by
    let _ := structureExtOfStructure M
    obtain ⟨h1, h2⟩ := isQF_imp_iff.1 hψ
    rw [extQFToBoolExpr, JaniczakBoolExpr.toSentence_imp]
    change (M ⊨ ψ₁ ⟹ ψ₂) ↔
      (M ⊨ (extQFToBoolExpr ψ₁).toSentence ⟹ (extQFToBoolExpr ψ₂).toSentence)
    rw [Sentence.realize_imp, Sentence.realize_imp,
      realize_extQFToBoolExpr_structureExt (M := M) h1,
      realize_extQFToBoolExpr_structureExt (M := M) h2]
  | .all ψ, hψ => (not_isQF_all ψ hψ).elim

/-- **Janiczak's Quantifier Elimination Theorem**: every `langEquiv`-sentence is equivalent modulo
`theoryJ` to a Boolean combination of the class-size sentences `sentA n`. -/
theorem janicz (φ : langEquiv.Sentence) :
    ∃ e : JaniczakBoolExpr, theoryJ ⊨ᵇ (φ ⇔ e.toSentence) := by
  refine ⟨extQFToBoolExpr (elimExt φ), ?_⟩
  rw [Theory.models_sentence_iff]
  intro M
  let _ := structureExtOfStructure (↑M)
  have hExt : (↑M) ⊨ theoryJExt := structureExtOfStructure_models_theoryJExt
  have hMod := (Theory.models_sentence_iff.1 (theoryJExt_models_elimExt φ))
    (@Theory.ModelType.mk langEquivExt theoryJExt (↑M)
      (structureExtOfStructure ↑M) hExt M.nonempty')
  rw [sentence_realize_iff_formula, BoundedFormula.realize_alls] at hMod
  have h0 := hMod Fin.elim0
  rw [BoundedFormula.realize_iff, ← sentence_realize_iff_emptyElim] at h0
  change (↑M ⊨ langEquivToExt.onSentence φ) ↔ _ at h0
  rw [LHom.realize_onSentence] at h0
  have hBool := realize_extQFToBoolExpr_structureExt (M := ↑M) (isQF_elimExt φ)
  rw [sentence_realize_iff_emptyElim] at hBool
  rw [Sentence.realize_iff]
  exact h0.trans hBool

end FirstOrder.Language
