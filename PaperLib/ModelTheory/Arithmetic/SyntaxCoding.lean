module

public import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof

import PaperLib.Computability.Primrec.Arithmetic

/-!
# Primitive-Recursive Syntax Coding for First-Order Arithmetic Proofs

This module establishes primitive-recursive Gödel-code combinators, term/formula recognizers,
and code-level variable shifting and substitution operations matching `weakenLast`, `substLast`,
`substLastZero`, and `substLastSucc` in `Language.arithmetic`.

## Main declarations

- `FirstOrder.Arithmetic.botCode`, `FirstOrder.Arithmetic.negCode`,
  `FirstOrder.Arithmetic.impCode`, `FirstOrder.Arithmetic.allCode`,
  `FirstOrder.Arithmetic.infCode`, `FirstOrder.Arithmetic.allsCode`: explicit primitive-recursive
  Gödel-code combinators matching `encodeBoundedFormula`.
- `FirstOrder.Arithmetic.covEval`, `FirstOrder.Arithmetic.mapTermCode`,
  `FirstOrder.Arithmetic.mapFormulaCode`: generic primitive-recursive course-of-values and
  term/formula-code homomorphisms on `ℕ`.
- `FirstOrder.Arithmetic.IsTermCode`, `FirstOrder.Arithmetic.IsFormulaCode`,
  `FirstOrder.Arithmetic.primrecRel_isTermCode`, `FirstOrder.Arithmetic.primrecRel_isFormulaCode`:
  exact primitive-recursive recognizers for terms and bounded formulas of `Language.arithmetic`.
- `FirstOrder.Arithmetic.shiftTermCode`, `FirstOrder.Arithmetic.shiftFormulaCode`,
  `FirstOrder.Arithmetic.substVarTermCode`, `FirstOrder.Arithmetic.substVarFormulaCode`,
  `FirstOrder.Arithmetic.substLastSuccTermCode`, `FirstOrder.Arithmetic.substLastSuccFormulaCode`,
  `FirstOrder.Arithmetic.weakenZeroCode`: primitive-recursive code-level substitution and weakening
  matching `weakenLast`, `substLast`, `substLastZero`, and `substLastSucc`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula
open PaperLib.FirstOrder.Language.BoundedFormula
  (weakenLast weakenLast_def substLast substLast_def)

/-! ### 1. Syntactic Code Combinators -/

section CodeCombinators

/-- Code-level falsum `⊥`: `Nat.pair 0 0`. -/
def botCode : ℕ := Nat.pair 0 0

/-- Definitional equation unfolding `botCode`. -/
theorem botCode_def : botCode = Nat.pair 0 0 := rfl

/-- Code-level negation of a formula code `c`: `Nat.pair 3 (Nat.pair c (Nat.pair 0 0))`. -/
def negCode (c : ℕ) : ℕ := Nat.pair 3 (Nat.pair c (Nat.pair 0 0))

/-- Definitional equation unfolding `negCode`. -/
theorem negCode_def (c : ℕ) : negCode c = Nat.pair 3 (Nat.pair c (Nat.pair 0 0)) := rfl

/-- Code-level implication of formula codes `c₁, c₂`: `Nat.pair 3 (Nat.pair c₁ c₂)`. -/
def impCode (c₁ c₂ : ℕ) : ℕ := Nat.pair 3 (Nat.pair c₁ c₂)

/-- Definitional equation unfolding `impCode`. -/
theorem impCode_def (c₁ c₂ : ℕ) : impCode c₁ c₂ = Nat.pair 3 (Nat.pair c₁ c₂) := rfl

/-- Code-level universal quantification of a formula code `c`: `Nat.pair 4 c`. -/
def allCode (c : ℕ) : ℕ := Nat.pair 4 c

/-- Definitional equation unfolding `allCode`. -/
theorem allCode_def (c : ℕ) : allCode c = Nat.pair 4 c := rfl

/-- Code-level conjunction `c₁ ⊓ c₂ = ∼(c₁ ⟹ ∼c₂)`. -/
def infCode (c₁ c₂ : ℕ) : ℕ := negCode (impCode c₁ (negCode c₂))

/-- Definitional equation unfolding `infCode`. -/
theorem infCode_def (c₁ c₂ : ℕ) : infCode c₁ c₂ = negCode (impCode c₁ (negCode c₂)) := rfl

/-- Code-level `BoundedFormula.alls`: applies `allCode` `k` times. -/
def allsCode : ℕ → ℕ → ℕ
  | 0, c => c
  | k + 1, c => allsCode k (allCode c)

@[simp, grind =] theorem allsCode_zero (c : ℕ) : allsCode 0 c = c := rfl

@[simp, grind =] theorem allsCode_succ (k c : ℕ) :
    allsCode (k + 1) c = allsCode k (allCode c) := rfl

@[simp, grind =]
theorem botCode_eq_encodeSentence_bot :
    botCode = encodeSentence (⊥ : Language.arithmetic.Sentence) := rfl

@[simp, grind =]
theorem negCode_encodeBoundedFormula {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) :
    negCode (encodeBoundedFormula φ) = encodeBoundedFormula (∼φ) := rfl

@[simp, grind =]
theorem impCode_encodeBoundedFormula {k : ℕ}
    (φ ψ : Language.arithmetic.BoundedFormula Empty k) :
    impCode (encodeBoundedFormula φ) (encodeBoundedFormula ψ) =
      encodeBoundedFormula (φ ⟹ ψ) := rfl

@[simp, grind =]
theorem allCode_encodeBoundedFormula {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    allCode (encodeBoundedFormula φ) = encodeBoundedFormula (∀' φ) := rfl

@[simp, grind =]
theorem infCode_encodeBoundedFormula {k : ℕ}
    (φ ψ : Language.arithmetic.BoundedFormula Empty k) :
    infCode (encodeBoundedFormula φ) (encodeBoundedFormula ψ) =
      encodeBoundedFormula (φ ⊓ ψ) := rfl

@[simp, grind =]
theorem allsCode_encodeBoundedFormula :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k),
      allsCode k (encodeBoundedFormula φ) = encodeSentence φ.alls
  | 0, _ => rfl
  | _ + 1, φ => allsCode_encodeBoundedFormula (∀' φ)

/-- `negCode` is primitive recursive. -/
theorem primrec_negCode : Primrec negCode :=
  Primrec₂.comp Primrec₂.natPair (Primrec.const 3)
    (Primrec₂.comp Primrec₂.natPair Primrec.id (Primrec.const (Nat.pair 0 0)))

/-- `impCode` is binary primitive recursive. -/
theorem primrec₂_impCode : Primrec₂ impCode :=
  (Primrec₂.comp Primrec₂.natPair (Primrec.const 3)
    (Primrec₂.comp Primrec₂.natPair Primrec.fst Primrec.snd)).to₂

/-- `allCode` is primitive recursive. -/
theorem primrec_allCode : Primrec allCode :=
  Primrec₂.comp Primrec₂.natPair (Primrec.const 4) Primrec.id

/-- `infCode` is binary primitive recursive. -/
theorem primrec₂_infCode : Primrec₂ infCode :=
  (primrec_negCode.comp (primrec₂_impCode.comp Primrec.fst
    (primrec_negCode.comp Primrec.snd))).to₂

/-- `allsCode` is binary primitive recursive. -/
theorem primrec₂_allsCode : Primrec₂ allsCode := by
  have hrec : Primrec (fun p : ℕ × ℕ ↦ allCode^[p.1] p.2) :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_allCode.comp Primrec.snd).to₂
  refine hrec.to₂.of_eq fun k c ↦ ?_
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp only [allsCode_succ, Function.iterate_succ_apply, ih]

end CodeCombinators

/-! ### 2. Course-of-Values Recursion & `IsTermCode` / `IsFormulaCode` -/

section CourseOfValues

/-- If `0 < n.unpair.1`, then `n.unpair.2 < n`. -/
theorem nat_unpair_right_lt_of_pos_left {n : ℕ} (h : 0 < n.unpair.1) : n.unpair.2 < n := by
  have hp : Nat.pair n.unpair.1 n.unpair.2 = n := Nat.pair_unpair n
  set a := n.unpair.1; set b := n.unpair.2
  rw [← hp, Nat.pair]; split_ifs <;> nlinarith

private lemma nat_unpair_right_add_one_lt_of_eq_four {n : ℕ} (h : n.unpair.1 = 4) :
    n.unpair.2 + 1 < n := by
  have hp := Nat.pair_unpair n; rw [h] at hp
  set b := n.unpair.2; rw [← hp, Nat.pair]; split_ifs <;> nlinarith

/-- Generic course-of-values recursion on `ℕ`: computes `f a n` from `step a n` and the table of
values on `0, ..., n - 1`. -/
def covEval {α β : Type*} (d : β) (step : α → ℕ → List β → β) (a : α) (n : ℕ) : β :=
  ((fun l : List β ↦ l ++ [step a l.length l])^[n + 1] []).getD n d

/-- Definitional equation unfolding `covEval`. -/
theorem covEval_def {α β : Type*} (d : β) (step : α → ℕ → List β → β) (a : α) (n : ℕ) :
    covEval d step a n =
      ((fun l : List β ↦ l ++ [step a l.length l])^[n + 1] []).getD n d := rfl

/-- `covEval` is binary primitive recursive whenever `step` is primitive recursive. -/
theorem primrec₂_covEval {α β : Type*} [Primcodable α] [Primcodable β]
    (d : β) (step : α → ℕ → List β → β)
    (hstep : Primrec (fun x : α × (ℕ × List β) ↦ step x.1 x.2.1 x.2.2)) :
    Primrec₂ (covEval d step) := by
  have hgetD : Primrec₂ (fun (l : List β) (i : ℕ) ↦ l.getD i d) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const d)).to₂.of_eq fun l i ↦ by simp [List.getD_eq_getElem?_getD]
  have hf : Primrec₂ (fun (a : α) (l : List β) ↦ l ++ [step a l.length l]) :=
    (Primrec.list_append.comp Primrec.snd
      (Primrec.list_cons.comp
        (hstep.comp (Primrec.pair Primrec.fst
          (Primrec.pair (Primrec.list_length.comp Primrec.snd) Primrec.snd)))
        (Primrec.const []))).to₂
  have hiter : Primrec₂ (fun (a : α) (n : ℕ) ↦
      (fun l : List β ↦ l ++ [step a l.length l])^[n + 1] []) :=
    (Primrec.nat_iterate (Primrec.succ.comp Primrec.snd) (Primrec.const [])
      (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact (hgetD.comp hiter Primrec.snd).to₂

/-- Unfolding equation for `covEval` when `step` depends only on table entries `< n`. -/
theorem covEval_eq {α β : Type*} (d : β) (step : α → ℕ → List β → β)
    (hlocal : ∀ a n (l₁ l₂ : List β), l₁.length = n → l₂.length = n →
      (∀ i < n, l₁.getD i d = l₂.getD i d) → step a n l₁ = step a n l₂)
    (a : α) (n : ℕ) :
    covEval d step a n = step a n ((List.range n).map (covEval d step a)) := by
  let F : ℕ → List β := fun m ↦ (fun l : List β ↦ l ++ [step a l.length l])^[m] []
  have hF : ∀ m, (F m).length = m ∧ ∀ j < m, (F m).getD j d = covEval d step a j := by
    intro m; induction m with
    | zero => exact ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨hlen, hget⟩ := ih
      have hs : F (m + 1) = F m ++ [step a m (F m)] := by
        simp only [F, Function.iterate_succ_apply', hlen]
      refine ⟨by rw [hs, List.length_append, hlen]; rfl, fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · rw [hs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        exact hget j hlt
      · rfl
  have hlen : (F n).length = n := (hF n).1
  have hs : F (n + 1) = F n ++ [step a n (F n)] := by
    simp only [F, Function.iterate_succ_apply', hlen]
  change (F (n + 1)).getD n d = _
  rw [hs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  refine hlocal a n (F n) ((List.range n).map (covEval d step a)) hlen (by simp) fun i hi ↦ ?_
  rw [(hF n).2 i hi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- Generic step function for course-of-values term-code maps. -/
def mapTermStep {α : Type*} (varFn : α → ℕ → ℕ) (a : α) (u : ℕ) (l : List ℕ) : ℕ :=
  if u.unpair.1 = 0 then varFn a u.unpair.2
  else if u.unpair.1 = 3 ∨ u.unpair.1 = 4 then
    Nat.pair u.unpair.1 (Nat.pair (l.getD u.unpair.2.unpair.1 0) (l.getD u.unpair.2.unpair.2 0))
  else u

/-- Generic course-of-values map on term codes determined by its action `varFn` on variables. -/
def mapTermCode {α : Type*} (varFn : α → ℕ → ℕ) (a : α) (t : ℕ) : ℕ :=
  covEval 0 (mapTermStep varFn) a t

/-- `mapTermCode` is binary primitive recursive whenever `varFn` is. -/
theorem primrec₂_mapTermCode {α : Type*} [Primcodable α] {varFn : α → ℕ → ℕ}
    (hvar : Primrec₂ varFn) : Primrec₂ (mapTermCode varFn) := by
  have hgetD : Primrec₂ (fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const 0)).to₂.of_eq fun l i ↦ by simp [List.getD_eq_getElem?_getD]
  have hstep : Primrec (fun x : α × (ℕ × List ℕ) ↦ mapTermStep varFn x.1 x.2.1 x.2.2) := by
    have ha := Primrec.fst (α := α) (β := ℕ × List ℕ)
    have hu := Primrec.fst.comp (Primrec.snd (α := α) (β := ℕ × List ℕ))
    have hl := Primrec.snd.comp (Primrec.snd (α := α) (β := ℕ × List ℕ))
    have hp1 := Primrec.fst.comp (Primrec.unpair.comp hu)
    have hp2 := Primrec.snd.comp (Primrec.unpair.comp hu)
    have hq1 := Primrec.fst.comp (Primrec.unpair.comp hp2)
    have hq2 := Primrec.snd.comp (Primrec.unpair.comp hp2)
    exact Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 0))
      (hvar.comp ha hp2)
      (Primrec.ite
        (PrimrecPred.or (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 3))
          (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 4)))
        (Primrec₂.natPair.comp hp1
          (Primrec₂.natPair.comp (hgetD.comp hl hq1) (hgetD.comp hl hq2)))
        hu)
  exact primrec₂_covEval 0 (mapTermStep varFn) hstep

/-- Recursive unfolding equation for `mapTermCode`. -/
theorem mapTermCode_spec {α : Type*} (varFn : α → ℕ → ℕ) (a : α) (t : ℕ) :
    mapTermCode varFn a t =
      if t.unpair.1 = 0 then varFn a t.unpair.2
      else if t.unpair.1 = 3 ∨ t.unpair.1 = 4 then
        Nat.pair t.unpair.1
          (Nat.pair (mapTermCode varFn a t.unpair.2.unpair.1)
            (mapTermCode varFn a t.unpair.2.unpair.2))
      else t := by
  have hloc : ∀ a u l₁ l₂, l₁.length = u → l₂.length = u →
      (∀ i < u, l₁.getD i 0 = l₂.getD i 0) →
        mapTermStep varFn a u l₁ = mapTermStep varFn a u l₂ := by
    intro a u l₁ l₂ _ _ h; simp only [mapTermStep]
    by_cases h0 : u.unpair.1 = 0; · simp [h0]
    by_cases h34 : u.unpair.1 = 3 ∨ u.unpair.1 = 4
    · have h1lt : u.unpair.2.unpair.1 < u :=
        lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      have h2lt : u.unpair.2.unpair.2 < u :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      simp only [h0, h34, ↓reduceIte, h _ h1lt, h _ h2lt]
    · simp [h0, h34]
  rw [mapTermCode, covEval_eq 0 (mapTermStep varFn) hloc a t]; dsimp only [mapTermStep]
  by_cases h0 : t.unpair.1 = 0; · simp [h0]
  by_cases h34 : t.unpair.1 = 3 ∨ t.unpair.1 = 4
  · have h1lt : t.unpair.2.unpair.1 < t :=
      lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
    have h2lt : t.unpair.2.unpair.2 < t :=
      lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
    simp only [h0, h34, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range h1lt, List.getElem?_range h2lt, Option.map_some, Option.getD_some]; rfl
  · simp [h0, h34]

private lemma mapTermCode_encodeTerm {α : Type*} (varFn : α → ℕ → ℕ) (a : α) {m l : ℕ}
    (σ : Fin m → Language.arithmetic.Term (Empty ⊕ Fin l))
    (hvar : ∀ i : Fin m, varFn a i.val = encodeTerm (σ i))
    (t : Language.arithmetic.Term (Empty ⊕ Fin m)) :
    mapTermCode varFn a (encodeTerm t) =
      encodeTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [encodeTerm_var, mapTermCode_spec]
    simp only [Nat.unpair_pair, ↓reduceIte, Term.subst, Sum.elim_inr, hvar i]
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | zero =>
        change mapTermCode varFn a (Nat.pair 1 0) = Nat.pair 1 0
        rw [mapTermCode_spec]; simp
      | one =>
        change mapTermCode varFn a (Nat.pair 2 0) = Nat.pair 2 0
        rw [mapTermCode_spec]; simp
      | add =>
        change mapTermCode varFn a
          (Nat.pair 3 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) = _
        rw [mapTermCode_spec]
        simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, true_or, ih 0, ih 1]; rfl
      | mul =>
        change mapTermCode varFn a
          (Nat.pair 4 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) = _
        rw [mapTermCode_spec]
        simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, or_true, ih 0, ih 1]; rfl
    · exact f.elim

/-- Generic step function for course-of-values formula-code maps lifting a term map `tmap`. -/
def mapFormulaStep {α : Type*} (tmap : α → ℕ → ℕ) (a : α) (u : ℕ) (l : List ℕ) : ℕ :=
  if u.unpair.1 = 1 ∨ u.unpair.1 = 2 then
    Nat.pair u.unpair.1 (Nat.pair (tmap a u.unpair.2.unpair.1) (tmap a u.unpair.2.unpair.2))
  else if u.unpair.1 = 3 then
    Nat.pair 3 (Nat.pair (l.getD u.unpair.2.unpair.1 0) (l.getD u.unpair.2.unpair.2 0))
  else if u.unpair.1 = 4 then Nat.pair 4 (l.getD u.unpair.2 0)
  else u

/-- Generic course-of-values map on formula codes lifting a term-code map `tmap`. -/
def mapFormulaCode {α : Type*} (tmap : α → ℕ → ℕ) (a : α) (c : ℕ) : ℕ :=
  covEval 0 (mapFormulaStep tmap) a c

/-- `mapFormulaCode` is binary primitive recursive whenever `tmap` is. -/
theorem primrec₂_mapFormulaCode {α : Type*} [Primcodable α] {tmap : α → ℕ → ℕ}
    (htmap : Primrec₂ tmap) : Primrec₂ (mapFormulaCode tmap) := by
  have hgetD : Primrec₂ (fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const 0)).to₂.of_eq fun l i ↦ by simp [List.getD_eq_getElem?_getD]
  have hstep : Primrec (fun x : α × (ℕ × List ℕ) ↦ mapFormulaStep tmap x.1 x.2.1 x.2.2) := by
    have ha := Primrec.fst (α := α) (β := ℕ × List ℕ)
    have hu := Primrec.fst.comp (Primrec.snd (α := α) (β := ℕ × List ℕ))
    have hl := Primrec.snd.comp (Primrec.snd (α := α) (β := ℕ × List ℕ))
    have hp1 := Primrec.fst.comp (Primrec.unpair.comp hu)
    have hp2 := Primrec.snd.comp (Primrec.unpair.comp hu)
    have hq1 := Primrec.fst.comp (Primrec.unpair.comp hp2)
    have hq2 := Primrec.snd.comp (Primrec.unpair.comp hp2)
    exact Primrec.ite
      (PrimrecPred.or (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 1))
        (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 2)))
      (Primrec₂.natPair.comp hp1
        (Primrec₂.natPair.comp (htmap.comp ha hq1) (htmap.comp ha hq2)))
      (Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 3))
        (Primrec₂.natPair.comp (Primrec.const 3)
          (Primrec₂.natPair.comp (hgetD.comp hl hq1) (hgetD.comp hl hq2)))
        (Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 4))
          (Primrec₂.natPair.comp (Primrec.const 4) (hgetD.comp hl hp2))
          hu))
  exact primrec₂_covEval 0 (mapFormulaStep tmap) hstep

/-- Recursive unfolding equation for `mapFormulaCode`. -/
theorem mapFormulaCode_spec {α : Type*} (tmap : α → ℕ → ℕ) (a : α) (c : ℕ) :
    mapFormulaCode tmap a c =
      if c.unpair.1 = 1 ∨ c.unpair.1 = 2 then
        Nat.pair c.unpair.1 (Nat.pair (tmap a c.unpair.2.unpair.1) (tmap a c.unpair.2.unpair.2))
      else if c.unpair.1 = 3 then
        Nat.pair 3 (Nat.pair (mapFormulaCode tmap a c.unpair.2.unpair.1)
          (mapFormulaCode tmap a c.unpair.2.unpair.2))
      else if c.unpair.1 = 4 then Nat.pair 4 (mapFormulaCode tmap a c.unpair.2)
      else c := by
  have hloc : ∀ a u l₁ l₂, l₁.length = u → l₂.length = u →
      (∀ i < u, l₁.getD i 0 = l₂.getD i 0) →
        mapFormulaStep tmap a u l₁ = mapFormulaStep tmap a u l₂ := by
    intro a u l₁ l₂ _ _ h; simp only [mapFormulaStep]
    by_cases h12 : u.unpair.1 = 1 ∨ u.unpair.1 = 2; · simp [h12]
    by_cases h3 : u.unpair.1 = 3
    · have h1lt : u.unpair.2.unpair.1 < u :=
        lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      have h2lt : u.unpair.2.unpair.2 < u :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      simp only [h3, show ¬ (3 = 1 ∨ 3 = 2) by decide, ↓reduceIte, h _ h1lt, h _ h2lt]
    · by_cases h4 : u.unpair.1 = 4
      · simp only [h4, show ¬ (4 = 1 ∨ 4 = 2) by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
          h _ (nat_unpair_right_lt_of_pos_left (by omega))]
      · simp [h12, h3, h4]
  rw [mapFormulaCode, covEval_eq 0 (mapFormulaStep tmap) hloc a c]; dsimp only [mapFormulaStep]
  by_cases h12 : c.unpair.1 = 1 ∨ c.unpair.1 = 2; · simp [h12]
  by_cases h3 : c.unpair.1 = 3
  · have h1lt : c.unpair.2.unpair.1 < c :=
      lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
    have h2lt : c.unpair.2.unpair.2 < c :=
      lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
    simp only [h3, show ¬ (3 = 1 ∨ 3 = 2) by decide, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range h1lt, List.getElem?_range h2lt, Option.map_some,
      Option.getD_some]; rfl
  · by_cases h4 : c.unpair.1 = 4
    · have hlt : c.unpair.2 < c := nat_unpair_right_lt_of_pos_left (by omega)
      simp only [h4, show ¬ (4 = 1 ∨ 4 = 2) by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
        Option.getD_some]; rfl
    · simp [h12, h3, h4]

/-- Predicate asserting that `t` is the Gödel code of a term in
`Language.arithmetic.Term (Empty ⊕ Fin k)`. -/
def IsTermCode (k t : ℕ) : Prop :=
  ∃ u : Language.arithmetic.Term (Empty ⊕ Fin k), encodeTerm u = t

/-- Definitional equation unfolding `IsTermCode`. -/
theorem isTermCode_def (k t : ℕ) :
    IsTermCode k t = ∃ u : Language.arithmetic.Term (Empty ⊕ Fin k), encodeTerm u = t := rfl

private lemma isTermCode_iff_unfold (k t : ℕ) :
    IsTermCode k t ↔
      (t.unpair.1 = 0 ∧ t.unpair.2 < k) ∨
      (t.unpair.1 = 1 ∧ t.unpair.2 = 0) ∨
      (t.unpair.1 = 2 ∧ t.unpair.2 = 0) ∨
      ((t.unpair.1 = 3 ∨ t.unpair.1 = 4) ∧
        IsTermCode k t.unpair.2.unpair.1 ∧ IsTermCode k t.unpair.2.unpair.2) := by
  constructor
  · rintro ⟨u, rfl⟩
    cases u with
    | var x =>
      rcases x with e | i; · exact e.elim
      exact Or.inl ⟨by simp, by simp [i.isLt]⟩
    | func f ts =>
      rcases f with f | f
      · cases f with
        | zero =>
          exact Or.inr (Or.inl ⟨by change (Nat.pair 1 0).unpair.1 = 1; simp,
            by change (Nat.pair 1 0).unpair.2 = 0; simp⟩)
        | one =>
          exact Or.inr (Or.inr (Or.inl ⟨by change (Nat.pair 2 0).unpair.1 = 2; simp,
            by change (Nat.pair 2 0).unpair.2 = 0; simp⟩))
        | add =>
          exact Or.inr (Or.inr (Or.inr ⟨Or.inl (by change (Nat.pair 3 _).unpair.1 = 3; simp),
            ⟨ts 0, by
              change encodeTerm (ts 0) = (Nat.pair 3 (Nat.pair _ _)).unpair.2.unpair.1; simp⟩,
            ⟨ts 1, by
              change encodeTerm (ts 1) = (Nat.pair 3 (Nat.pair _ _)).unpair.2.unpair.2; simp⟩⟩))
        | mul =>
          exact Or.inr (Or.inr (Or.inr ⟨Or.inr (by change (Nat.pair 4 _).unpair.1 = 4; simp),
            ⟨ts 0, by
              change encodeTerm (ts 0) = (Nat.pair 4 (Nat.pair _ _)).unpair.2.unpair.1; simp⟩,
            ⟨ts 1, by
              change encodeTerm (ts 1) = (Nat.pair 4 (Nat.pair _ _)).unpair.2.unpair.2; simp⟩⟩))
      · exact f.elim
  · rintro (⟨h0, hlt⟩ | ⟨h1, h0⟩ | ⟨h2, h0⟩ | ⟨h34, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩)
    · exact ⟨Term.var (.inr ⟨t.unpair.2, hlt⟩), by rw [encodeTerm_var, ← h0, Nat.pair_unpair]⟩
    · exact ⟨(0 : Language.arithmetic.Term (Empty ⊕ Fin k)), by
        rw [encodeTerm_zero, ← h1, ← h0, Nat.pair_unpair]⟩
    · exact ⟨(1 : Language.arithmetic.Term (Empty ⊕ Fin k)), by
        rw [encodeTerm_one, ← h2, ← h0, Nat.pair_unpair]⟩
    · rcases h34 with h3 | h4
      · exact ⟨u₁ + u₂, by rw [encodeTerm_add, hu₁, hu₂, Nat.pair_unpair, ← h3, Nat.pair_unpair]⟩
      · exact ⟨u₁ * u₂, by rw [encodeTerm_mul, hu₁, hu₂, Nat.pair_unpair, ← h4, Nat.pair_unpair]⟩

private def isTermStep (k t : ℕ) (l : List Bool) : Bool :=
  if t.unpair.1 = 0 then decide (t.unpair.2 < k)
  else if t.unpair.1 = 1 ∨ t.unpair.1 = 2 then decide (t.unpair.2 = 0)
  else if t.unpair.1 = 3 ∨ t.unpair.1 = 4 then
    l.getD t.unpair.2.unpair.1 false && l.getD t.unpair.2.unpair.2 false
  else false

/-- `IsTermCode` is a binary primitive recursive relation. -/
theorem primrecRel_isTermCode : PrimrecRel IsTermCode := by
  have hgetD : Primrec₂ (fun (l : List Bool) (i : ℕ) ↦ l.getD i false) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const false)).to₂.of_eq fun l i ↦ by simp [List.getD_eq_getElem?_getD]
  have hstep : Primrec (fun x : ℕ × (ℕ × List Bool) ↦ isTermStep x.1 x.2.1 x.2.2) := by
    have hk := Primrec.fst (α := ℕ) (β := ℕ × List Bool)
    have ht := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × List Bool))
    have hl := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × List Bool))
    have hp1 := Primrec.fst.comp (Primrec.unpair.comp ht)
    have hp2 := Primrec.snd.comp (Primrec.unpair.comp ht)
    have hq1 := Primrec.fst.comp (Primrec.unpair.comp hp2)
    have hq2 := Primrec.snd.comp (Primrec.unpair.comp hp2)
    exact Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 0))
      (PrimrecRel.comp Primrec.nat_lt hp2 hk).decide
      (Primrec.ite
        (PrimrecPred.or (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 1))
          (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 2)))
        (PrimrecRel.comp Primrec.eq hp2 (Primrec.const 0)).decide
        (Primrec.ite
          (PrimrecPred.or (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 3))
            (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 4)))
          (Primrec.and.comp (hgetD.comp hl hq1) (hgetD.comp hl hq2))
          (Primrec.const false)))
  have hloc : ∀ k t l₁ l₂, l₁.length = t → l₂.length = t →
      (∀ i < t, l₁.getD i false = l₂.getD i false) → isTermStep k t l₁ = isTermStep k t l₂ := by
    intro k t l₁ l₂ _ _ h; simp only [isTermStep]
    by_cases h0 : t.unpair.1 = 0; · simp [h0]
    by_cases h12 : t.unpair.1 = 1 ∨ t.unpair.1 = 2; · simp [h0, h12]
    by_cases h34 : t.unpair.1 = 3 ∨ t.unpair.1 = 4
    · have h1lt : t.unpair.2.unpair.1 < t :=
        lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      have h2lt : t.unpair.2.unpair.2 < t :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      simp only [h0, h12, h34, ↓reduceIte, h _ h1lt, h _ h2lt]
    · simp [h0, h12, h34]
  refine (Primrec.eq.comp (primrec₂_covEval false isTermStep hstep)
    (Primrec.const true)).primrecRel.of_eq fun k t ↦ ?_
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [covEval_eq false isTermStep hloc k t, isTermCode_iff_unfold]; dsimp only [isTermStep]
    by_cases h0 : t.unpair.1 = 0; · simp [h0]
    by_cases h12 : t.unpair.1 = 1 ∨ t.unpair.1 = 2
    · rcases h12 with h1 | h2
      · simp [h1]
      · simp [h2]
    · by_cases h34 : t.unpair.1 = 3 ∨ t.unpair.1 = 4
      · have h1lt : t.unpair.2.unpair.1 < t :=
          lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        have h2lt : t.unpair.2.unpair.2 < t :=
          lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        simp only [h0, h12, h34, ↓reduceIte, Bool.and_eq_true, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range h1lt, List.getElem?_range h2lt,
          Option.map_some, Option.getD_some]
        rw [ih _ h1lt, ih _ h2lt]
        have hn1 : t.unpair.1 ≠ 1 := fun h ↦ h12 (Or.inl h)
        have hn2 : t.unpair.1 ≠ 2 := fun h ↦ h12 (Or.inr h)
        simp [hn1, hn2]
      · simp only [h0, h12, h34, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega

/-- Predicate asserting that `c` is the Gödel code of a bounded formula in
`Language.arithmetic.BoundedFormula Empty k`. -/
def IsFormulaCode (k c : ℕ) : Prop :=
  ∃ φ : Language.arithmetic.BoundedFormula Empty k, encodeBoundedFormula φ = c

/-- Definitional equation unfolding `IsFormulaCode`. -/
theorem isFormulaCode_def (k c : ℕ) :
    IsFormulaCode k c =
      ∃ φ : Language.arithmetic.BoundedFormula Empty k, encodeBoundedFormula φ = c := rfl

private lemma isFormulaCode_iff_unfold (k c : ℕ) :
    IsFormulaCode k c ↔
      (c.unpair.1 = 0 ∧ c.unpair.2 = 0) ∨
      ((c.unpair.1 = 1 ∨ c.unpair.1 = 2) ∧
        IsTermCode k c.unpair.2.unpair.1 ∧ IsTermCode k c.unpair.2.unpair.2) ∨
      (c.unpair.1 = 3 ∧
        IsFormulaCode k c.unpair.2.unpair.1 ∧ IsFormulaCode k c.unpair.2.unpair.2) ∨
      (c.unpair.1 = 4 ∧ IsFormulaCode (k + 1) c.unpair.2) := by
  constructor
  · rintro ⟨φ, rfl⟩
    cases φ with
    | falsum =>
      exact Or.inl ⟨by change (Nat.pair 0 0).unpair.1 = 0; simp,
        by change (Nat.pair 0 0).unpair.2 = 0; simp⟩
    | equal t₁ t₂ =>
      exact Or.inr (Or.inl ⟨Or.inl (by change (Nat.pair 1 _).unpair.1 = 1; simp),
        ⟨t₁, by change encodeTerm t₁ = (Nat.pair 1 (Nat.pair _ _)).unpair.2.unpair.1; simp⟩,
        ⟨t₂, by change encodeTerm t₂ = (Nat.pair 1 (Nat.pair _ _)).unpair.2.unpair.2; simp⟩⟩)
    | rel R ts =>
      rcases R with r | r; · exact r.elim
      cases r
      exact Or.inr (Or.inl ⟨Or.inr (by change (Nat.pair 2 _).unpair.1 = 2; simp),
        ⟨ts 0, by change encodeTerm (ts 0) = (Nat.pair 2 (Nat.pair _ _)).unpair.2.unpair.1; simp⟩,
        ⟨ts 1, by change encodeTerm (ts 1) = (Nat.pair 2 (Nat.pair _ _)).unpair.2.unpair.2; simp⟩⟩)
    | imp φ₁ φ₂ =>
      exact Or.inr (Or.inr (Or.inl ⟨by change (Nat.pair 3 _).unpair.1 = 3; simp,
        ⟨φ₁, by
          change encodeBoundedFormula φ₁ = (Nat.pair 3 (Nat.pair _ _)).unpair.2.unpair.1; simp⟩,
        ⟨φ₂, by
          change encodeBoundedFormula φ₂ = (Nat.pair 3 (Nat.pair _ _)).unpair.2.unpair.2; simp⟩⟩))
    | all φ =>
      exact Or.inr (Or.inr (Or.inr ⟨by change (Nat.pair 4 _).unpair.1 = 4; simp,
        ⟨φ, by change encodeBoundedFormula φ = (Nat.pair 4 _).unpair.2; simp⟩⟩))
  · rintro (⟨h0, h0'⟩ | ⟨h12, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ | ⟨h3, ⟨φ₁, hφ₁⟩, ⟨φ₂, hφ₂⟩⟩ | ⟨h4, ⟨φ, hφ⟩⟩)
    · refine ⟨⊥, ?_⟩; rw [encodeBoundedFormula_bot]
      have hp := Nat.pair_unpair c; rw [h0, h0'] at hp; exact hp
    · rcases h12 with h1 | h2
      · exact ⟨t₁ =' t₂, by
          rw [encodeBoundedFormula_equal, ht₁, ht₂, Nat.pair_unpair, ← h1, Nat.pair_unpair]⟩
      · refine ⟨Term.le (L := Language.arithmetic) t₁ t₂, ?_⟩
        change Nat.pair 2 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) = c
        rw [ht₁, ht₂, Nat.pair_unpair, ← h2, Nat.pair_unpair]
    · exact ⟨φ₁ ⟹ φ₂, by
        rw [encodeBoundedFormula_imp, hφ₁, hφ₂, Nat.pair_unpair, ← h3, Nat.pair_unpair]⟩
    · exact ⟨∀' φ, by rw [encodeBoundedFormula_all, hφ, ← h4, Nat.pair_unpair]⟩

private noncomputable def isFormulaStep (M c : ℕ) (tbl : List (List Bool)) : List Bool :=
  (List.range M).map fun j ↦
    if j + c < M then
      if c.unpair.1 = 0 then decide (c.unpair.2 = 0)
      else if c.unpair.1 = 1 ∨ c.unpair.1 = 2 then
        @decide (IsTermCode j c.unpair.2.unpair.1) (Classical.propDecidable _) &&
          @decide (IsTermCode j c.unpair.2.unpair.2) (Classical.propDecidable _)
      else if c.unpair.1 = 3 then
        (tbl.getD c.unpair.2.unpair.1 []).getD j false &&
          (tbl.getD c.unpair.2.unpair.2 []).getD j false
      else if c.unpair.1 = 4 then (tbl.getD c.unpair.2 []).getD (j + 1) false
      else false
    else false

/-- `IsFormulaCode` is a binary primitive recursive relation. -/
theorem primrecRel_isFormulaCode : PrimrecRel IsFormulaCode := by
  classical
  have hisTermB : Primrec₂ (fun k t ↦ decide (IsTermCode k t)) := primrecRel_isTermCode.decide
  have hgetD_list : Primrec₂ (fun (tbl : List (List Bool)) (i : ℕ) ↦ tbl.getD i []) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const [])).to₂.of_eq fun l i ↦ by simp [List.getD_eq_getElem?_getD]
  have hgetD_bool : Primrec₂ (fun (l : List Bool) (i : ℕ) ↦ l.getD i false) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const false)).to₂.of_eq fun l i ↦ by simp [List.getD_eq_getElem?_getD]
  have hstep : Primrec (fun x : ℕ × (ℕ × List (List Bool)) ↦ isFormulaStep x.1 x.2.1 x.2.2) := by
    have hcell : Primrec₂ (fun (x : ℕ × (ℕ × List (List Bool))) (j : ℕ) ↦
        if j + x.2.1 < x.1 then
          if x.2.1.unpair.1 = 0 then decide (x.2.1.unpair.2 = 0)
          else if x.2.1.unpair.1 = 1 ∨ x.2.1.unpair.1 = 2 then
            decide (IsTermCode j x.2.1.unpair.2.unpair.1) &&
              decide (IsTermCode j x.2.1.unpair.2.unpair.2)
          else if x.2.1.unpair.1 = 3 then
            (x.2.2.getD x.2.1.unpair.2.unpair.1 []).getD j false &&
              (x.2.2.getD x.2.1.unpair.2.unpair.2 []).getD j false
          else if x.2.1.unpair.1 = 4 then (x.2.2.getD x.2.1.unpair.2 []).getD (j + 1) false
          else false
        else false) := by
      have hM : Primrec (fun p : (ℕ × (ℕ × List (List Bool))) × ℕ ↦ p.1.1) :=
        Primrec.fst.comp Primrec.fst
      have hc : Primrec (fun p : (ℕ × (ℕ × List (List Bool))) × ℕ ↦ p.1.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
      have htbl : Primrec (fun p : (ℕ × (ℕ × List (List Bool))) × ℕ ↦ p.1.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
      have hj : Primrec (fun p : (ℕ × (ℕ × List (List Bool))) × ℕ ↦ p.2) := Primrec.snd
      have hp1 := Primrec.fst.comp (Primrec.unpair.comp hc)
      have hp2 := Primrec.snd.comp (Primrec.unpair.comp hc)
      have hq1 := Primrec.fst.comp (Primrec.unpair.comp hp2)
      have hq2 := Primrec.snd.comp (Primrec.unpair.comp hp2)
      exact (Primrec.ite (PrimrecRel.comp Primrec.nat_lt (Primrec.nat_add.comp hj hc) hM)
        (Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 0))
          (PrimrecRel.comp Primrec.eq hp2 (Primrec.const 0)).decide
          (Primrec.ite
            (PrimrecPred.or (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 1))
              (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 2)))
            (Primrec.and.comp (hisTermB.comp hj hq1) (hisTermB.comp hj hq2))
            (Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 3))
              (Primrec.and.comp
                (hgetD_bool.comp (hgetD_list.comp htbl hq1) hj)
                (hgetD_bool.comp (hgetD_list.comp htbl hq2) hj))
              (Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 4))
                (hgetD_bool.comp (hgetD_list.comp htbl hp2) (Primrec.succ.comp hj))
                (Primrec.const false)))))
        (Primrec.const false)).to₂
    exact Primrec.list_map (Primrec.list_range.comp Primrec.fst) hcell
  have hloc : ∀ M c l₁ l₂, l₁.length = c → l₂.length = c →
      (∀ i < c, l₁.getD i [] = l₂.getD i []) → isFormulaStep M c l₁ = isFormulaStep M c l₂ := by
    intro M c l₁ l₂ _ _ h; simp only [isFormulaStep]; congr 1; funext j
    split_ifs with hM h0 h12 h3 h4
    · rfl
    · rfl
    · have h1lt : c.unpair.2.unpair.1 < c :=
        lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      have h2lt : c.unpair.2.unpair.2 < c :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      rw [h _ h1lt, h _ h2lt]
    · rw [h _ (nat_unpair_right_lt_of_pos_left (by omega))]
    · rfl
    · rfl
  have hspec : ∀ M c j, j + c < M →
      ((covEval ([] : List Bool) isFormulaStep M c).getD j false = true ↔ IsFormulaCode j c) := by
    intro M c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro j hjc
      rw [covEval_eq [] isFormulaStep hloc M c, isFormulaCode_iff_unfold]
      dsimp only [isFormulaStep]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show j < M by omega), Option.map_some, Option.getD_some,
        hjc, ↓reduceIte]
      by_cases h0 : c.unpair.1 = 0; · simp [h0]
      by_cases h12 : c.unpair.1 = 1 ∨ c.unpair.1 = 2
      · rcases h12 with h1 | h2
        · simp [h1]
        · simp [h2]
      · by_cases h3 : c.unpair.1 = 3
        · have h1lt : c.unpair.2.unpair.1 < c :=
            lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
          have h2lt : c.unpair.2.unpair.2 < c :=
            lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
          simp only [h3, show (3 : ℕ) ≠ 0 by decide, show ¬ (3 = 1 ∨ 3 = 2) by decide,
            show (3 : ℕ) ≠ 4 by decide, ↓reduceIte, Bool.and_eq_true, List.getElem?_range h1lt,
            List.getElem?_range h2lt, Option.map_some, Option.getD_some,
            ← List.getD_eq_getElem?_getD]
          rw [ih _ h1lt j (by omega), ih _ h2lt j (by omega)]; simp
        · by_cases h4 : c.unpair.1 = 4
          · have hlt : c.unpair.2 < c := nat_unpair_right_lt_of_pos_left (by omega)
            have hge2 := nat_unpair_right_add_one_lt_of_eq_four h4
            simp only [h4, show (4 : ℕ) ≠ 0 by decide, show ¬ (4 = 1 ∨ 4 = 2) by decide,
              show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, List.getElem?_range hlt, Option.map_some,
              Option.getD_some, ← List.getD_eq_getElem?_getD]
            rw [ih _ hlt (j + 1) (by omega)]; simp
          · simp only [h0, h12, h3, h4, ↓reduceIte, Bool.false_eq_true, false_iff]
            rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
  have hdec : Primrec₂ (fun k c ↦
      (covEval ([] : List Bool) isFormulaStep (k + c + 1) c).getD k false) :=
    (hgetD_bool.comp ((primrec₂_covEval [] isFormulaStep hstep).comp
      (Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)) Primrec.snd)
      Primrec.fst).to₂
  exact (Primrec.eq.comp hdec (Primrec.const true)).primrecRel.of_eq fun k c ↦
    hspec (k + c + 1) c k (by omega)

end CourseOfValues

/-! ### 3. Code-Level Shifting, Substitution, and Weakening -/

section CodeSubstitution

/-- Code-level term shift: increments every bound variable `≥ d` by `1` in a term code. -/
def shiftTermCode (d t : ℕ) : ℕ :=
  mapTermCode (fun d v ↦ Nat.pair 0 (if d ≤ v then v + 1 else v)) d t

/-- `shiftTermCode` is binary primitive recursive. -/
theorem primrec₂_shiftTermCode : Primrec₂ shiftTermCode :=
  primrec₂_mapTermCode <| (Primrec₂.natPair.comp (Primrec.const 0)
    (Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd)
      (Primrec.succ.comp Primrec.snd) Primrec.snd)).to₂

/-- Code-level formula shift: increments every bound variable `≥ d` by `1` in a formula code. -/
def shiftFormulaCode (d c : ℕ) : ℕ := mapFormulaCode shiftTermCode d c

/-- `shiftFormulaCode` is binary primitive recursive. -/
theorem primrec₂_shiftFormulaCode : Primrec₂ shiftFormulaCode :=
  primrec₂_mapFormulaCode primrec₂_shiftTermCode

/-- Recursive unfolding equation for `shiftTermCode`. -/
theorem shiftTermCode_unfold (d t : ℕ) :
    shiftTermCode d t =
      if t.unpair.1 = 0 then Nat.pair 0 (if d ≤ t.unpair.2 then t.unpair.2 + 1 else t.unpair.2)
      else if t.unpair.1 = 3 ∨ t.unpair.1 = 4 then
        Nat.pair t.unpair.1
          (Nat.pair (shiftTermCode d t.unpair.2.unpair.1) (shiftTermCode d t.unpair.2.unpair.2))
      else t := mapTermCode_spec _ d t

/-- Recursive unfolding equation for `shiftFormulaCode`. -/
theorem shiftFormulaCode_unfold (d c : ℕ) :
    shiftFormulaCode d c =
      if c.unpair.1 = 1 ∨ c.unpair.1 = 2 then
        Nat.pair c.unpair.1
          (Nat.pair (shiftTermCode d c.unpair.2.unpair.1) (shiftTermCode d c.unpair.2.unpair.2))
      else if c.unpair.1 = 3 then
        Nat.pair 3 (Nat.pair (shiftFormulaCode d c.unpair.2.unpair.1)
          (shiftFormulaCode d c.unpair.2.unpair.2))
      else if c.unpair.1 = 4 then Nat.pair 4 (shiftFormulaCode d c.unpair.2)
      else c := mapFormulaCode_spec _ d c

private lemma shiftTermCode_encodeTerm {m : ℕ} (d : ℕ)
    (t : Language.arithmetic.Term (Empty ⊕ Fin m)) :
    shiftTermCode d (encodeTerm t) =
      encodeTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i : Fin m ↦
        if d ≤ i.val then Term.var (.inr ⟨i.val + 1, by omega⟩)
        else Term.var (.inr i.castSucc))) :=
  mapTermCode_encodeTerm _ d _ (fun i ↦ by split_ifs <;> rfl) t

private lemma shiftFormulaCode_encodeBoundedFormula {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty k) (d : ℕ) (hd : d ≤ k) :
    shiftFormulaCode d (encodeBoundedFormula φ) =
      encodeBoundedFormula (φ.substBound fun i : Fin k ↦
        if d ≤ i.val then Term.var (.inr ⟨i.val + 1, by omega⟩)
        else Term.var (.inr i.castSucc)) := by
  induction φ with
  | falsum =>
    change shiftFormulaCode d (Nat.pair 0 0) = Nat.pair 0 0
    rw [shiftFormulaCode, mapFormulaCode_spec]; simp
  | equal t₁ t₂ =>
    change shiftFormulaCode d (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))) =
      Nat.pair 1 (Nat.pair (encodeTerm _) (encodeTerm _))
    rw [shiftFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, true_or, ↓reduceIte, shiftTermCode_encodeTerm d]
  | rel R ts =>
    rcases R with r | r; · exact r.elim
    cases r
    change shiftFormulaCode d (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) =
      Nat.pair 2 (Nat.pair (encodeTerm _) (encodeTerm _))
    rw [shiftFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, or_true, ↓reduceIte, shiftTermCode_encodeTerm d]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change shiftFormulaCode d
        (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂))) =
      Nat.pair 3 (Nat.pair (encodeBoundedFormula _) (encodeBoundedFormula _))
    rw [shiftFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, show ¬ (3 = 1 ∨ 3 = 2) by decide, ↓reduceIte]
    exact congrArg (Nat.pair 3) (congrArg₂ Nat.pair (ih₁ hd) (ih₂ hd))
  | @all k φ ih =>
    change shiftFormulaCode d (Nat.pair 4 (encodeBoundedFormula φ)) =
      Nat.pair 4 (encodeBoundedFormula (φ.substBound _))
    rw [shiftFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, show ¬ (4 = 1 ∨ 4 = 2) by decide, show (4 : ℕ) ≠ 3 by decide,
      ↓reduceIte]
    change Nat.pair 4 (shiftFormulaCode d (encodeBoundedFormula φ)) = _
    rw [ih (by omega)]; congr 2; congr 1; funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last, Fin.val_last, hd, ↓reduceIte]; rfl
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]; split_ifs <;> simp [Term.relabel]

private lemma substBound_eq_paperLib :
    ∀ {m n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty m)
      (σ : Fin m → Language.arithmetic.Term (Empty ⊕ Fin n)),
      PaperLib.FirstOrder.BoundedFormula.substBound φ σ = φ.substBound σ
  | _, _, .falsum, _ => rfl
  | _, _, .equal _ _, _ => rfl
  | _, _, .rel _ _, _ => rfl
  | _, _, .imp φ₁ φ₂, σ =>
      congrArg₂ BoundedFormula.imp (substBound_eq_paperLib φ₁ σ) (substBound_eq_paperLib φ₂ σ)
  | _, _, .all φ, _ => congrArg BoundedFormula.all (substBound_eq_paperLib φ _)

/-- Code-level `shiftFormulaCode k` matches `weakenLast`. -/
@[simp, grind =]
theorem shiftFormulaCode_encodeBoundedFormula_weakenLast {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty k) :
    shiftFormulaCode k (encodeBoundedFormula φ) = encodeBoundedFormula (weakenLast φ) := by
  rw [shiftFormulaCode_encodeBoundedFormula φ k le_rfl, weakenLast_def, substBound_eq_paperLib]
  congr 2; funext i; simp only [Nat.not_le.mpr i.isLt, ↓reduceIte]; rfl

/-- Code-level weakening of a sentence (`k = 0`) to bound arity `n`. -/
def weakenZeroCode : ℕ → ℕ → ℕ
  | 0, c => c
  | n + 1, c => shiftFormulaCode n (weakenZeroCode n c)

@[simp, grind =] theorem weakenZeroCode_zero (c : ℕ) : weakenZeroCode 0 c = c := rfl

@[simp, grind =] theorem weakenZeroCode_succ (n c : ℕ) :
    weakenZeroCode (n + 1) c = shiftFormulaCode n (weakenZeroCode n c) := rfl

/-- `weakenZeroCode` is binary primitive recursive. -/
theorem primrec₂_weakenZeroCode : Primrec₂ weakenZeroCode := by
  have hiter : Primrec (fun p : ℕ × ℕ ↦
      (fun q : ℕ × ℕ ↦ (q.1 + 1, shiftFormulaCode q.1 q.2))^[p.1] (0, p.2)) :=
    Primrec.nat_iterate Primrec.fst (Primrec.pair (Primrec.const 0) Primrec.snd)
      (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (primrec₂_shiftFormulaCode.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd))).to₂
  have hspec : ∀ n c,
      ((fun q : ℕ × ℕ ↦ (q.1 + 1, shiftFormulaCode q.1 q.2))^[n] (0, c)) =
        (n, weakenZeroCode n c) := by
    intro n c; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (Primrec.snd.comp hiter).to₂.of_eq fun n c ↦ by simp [hspec]

private lemma encodeTerm_relabel_castSucc {m : ℕ}
    (s : Language.arithmetic.Term (Empty ⊕ Fin m)) :
    encodeTerm (s.relabel (Sum.map id Fin.castSucc)) = encodeTerm s := by
  induction s with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp [Term.relabel]
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | zero => rfl | one => rfl
      | add =>
        change Nat.pair 3 (Nat.pair (encodeTerm ((ts 0).relabel _)) (encodeTerm ((ts 1).relabel _)))
          = Nat.pair 3 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))
        rw [ih 0, ih 1]
      | mul =>
        change Nat.pair 4 (Nat.pair (encodeTerm ((ts 0).relabel _)) (encodeTerm ((ts 1).relabel _)))
          = Nat.pair 4 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))
        rw [ih 0, ih 1]
    · exact f.elim

/-- Code-level term substitution: replaces bound variable `k` with term code `s` and decrements
bound variables `> k`. -/
def substVarTermCode (k s t : ℕ) : ℕ :=
  mapTermCode
    (fun p v ↦ if v = p.1 then p.2 else if p.1 < v then Nat.pair 0 (v - 1) else Nat.pair 0 v)
    (k, s) t

/-- `substVarTermCode` is primitive recursive. -/
theorem primrec_substVarTermCode :
    Primrec (fun p : (ℕ × ℕ) × ℕ ↦ substVarTermCode p.1.1 p.1.2 p.2) :=
  primrec₂_mapTermCode <| (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd
      (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst)
    (Primrec.ite (PrimrecRel.comp Primrec.nat_lt (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.pred.comp Primrec.snd))
      (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd))).to₂

/-- Code-level formula substitution: replaces bound variable `k` with term code `s` (whose
variables are `< k`) and decrements bound variables `> k`. -/
def substVarFormulaCode (k s c : ℕ) : ℕ :=
  mapFormulaCode (fun p t ↦ substVarTermCode p.1 p.2 t) (k, s) c

/-- `substVarFormulaCode` is primitive recursive. -/
theorem primrec_substVarFormulaCode :
    Primrec (fun p : (ℕ × ℕ) × ℕ ↦ substVarFormulaCode p.1.1 p.1.2 p.2) :=
  primrec₂_mapFormulaCode primrec_substVarTermCode.to₂

private lemma substVarTermCode_encodeTerm {n : ℕ} (k : ℕ) (hk : k < n)
    (s : Language.arithmetic.Term (Empty ⊕ Fin (n - 1)))
    (t : Language.arithmetic.Term (Empty ⊕ Fin n)) :
    substVarTermCode k (encodeTerm s) (encodeTerm t) =
      encodeTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i : Fin n ↦
        if h1 : i.val = k then s
        else if h2 : k < i.val then Term.var (.inr ⟨i.val - 1, by omega⟩)
        else Term.var (.inr ⟨i.val, by omega⟩))) :=
  mapTermCode_encodeTerm _ (k, encodeTerm s) _ (fun i ↦ by split_ifs <;> rfl) t

private lemma substVarFormulaCode_encodeBoundedFormula_aux :
    ∀ {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty n)
      (k : ℕ) (hk : k < n) (s : Language.arithmetic.Term (Empty ⊕ Fin (n - 1))),
      substVarFormulaCode k (encodeTerm s) (encodeBoundedFormula φ) =
        encodeBoundedFormula (φ.substBound fun i : Fin n ↦
          if h1 : i.val = k then s
          else if h2 : k < i.val then Term.var (.inr ⟨i.val - 1, by omega⟩)
          else Term.var (.inr ⟨i.val, by omega⟩)) := by
  intro n φ
  induction φ with
  | falsum =>
    intro k _ s
    change substVarFormulaCode k (encodeTerm s) (Nat.pair 0 0) = Nat.pair 0 0
    rw [substVarFormulaCode, mapFormulaCode_spec]; simp
  | equal t₁ t₂ =>
    intro k hk s
    change substVarFormulaCode k (encodeTerm s)
        (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))) =
      Nat.pair 1 (Nat.pair (encodeTerm _) (encodeTerm _))
    rw [substVarFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, true_or, ↓reduceIte, substVarTermCode_encodeTerm k hk s]
  | rel R ts =>
    intro k hk s
    rcases R with r | r; · exact r.elim
    cases r
    change substVarFormulaCode k (encodeTerm s)
        (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) =
      Nat.pair 2 (Nat.pair (encodeTerm _) (encodeTerm _))
    rw [substVarFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, or_true, ↓reduceIte, substVarTermCode_encodeTerm k hk s]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro k hk s
    change substVarFormulaCode k (encodeTerm s)
        (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂))) =
      Nat.pair 3 (Nat.pair (encodeBoundedFormula _) (encodeBoundedFormula _))
    rw [substVarFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, show ¬ (3 = 1 ∨ 3 = 2) by decide, ↓reduceIte]
    exact congrArg (Nat.pair 3) (congrArg₂ Nat.pair (ih₁ k hk s) (ih₂ k hk s))
  | @all n φ ih =>
    intro k hk s
    rcases n with _ | m; · omega
    change substVarFormulaCode k (encodeTerm s) (Nat.pair 4 (encodeBoundedFormula φ)) =
      Nat.pair 4 (encodeBoundedFormula (φ.substBound _))
    rw [substVarFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, show ¬ (4 = 1 ∨ 4 = 2) by decide, show (4 : ℕ) ≠ 3 by decide,
      ↓reduceIte]
    change Nat.pair 4 (substVarFormulaCode k (encodeTerm s) (encodeBoundedFormula φ)) = _
    have hs' := ih k (by omega) (s.relabel (Sum.map id Fin.castSucc))
    rw [encodeTerm_relabel_castSucc] at hs'
    rw [hs']; congr 2; congr 1; funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last, Fin.val_last]
      split_ifs <;> first | omega | rfl
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]; split_ifs <;> simp [Term.relabel]

/-- Code-level `substVarFormulaCode k (encodeTerm t)` matches `substLast`. -/
@[simp, grind =]
theorem substVarFormulaCode_encodeBoundedFormula_substLast {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    substVarFormulaCode k (encodeTerm t) (encodeBoundedFormula φ) =
      encodeBoundedFormula (PaperLib.FirstOrder.Language.BoundedFormula.substLast φ t) := by
  rw [substVarFormulaCode_encodeBoundedFormula_aux φ k (Nat.lt_succ_self k) t,
    substLast_def, substBound_eq_paperLib]
  congr 2; funext i
  refine Fin.lastCases (by simp) (fun j ↦ ?_) i
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, ne_of_lt j.isLt,
    Nat.not_lt.mpr (Nat.le_of_lt j.isLt)]; rfl

/-- Code-level `substVarFormulaCode k (Nat.pair 1 0)` matches `substLastZero`. -/
@[simp, grind =]
theorem substVarFormulaCode_encodeBoundedFormula_substLastZero {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    substVarFormulaCode k (Nat.pair 1 0) (encodeBoundedFormula φ) =
      encodeBoundedFormula (substLastZero φ) := by
  simpa [substLastZero_def, substLast_def, substBound_eq_paperLib, encodeTerm_zero] using
    substVarFormulaCode_encodeBoundedFormula_substLast φ 0

/-- Code-level term operation replacing bound variable `k` with `v_k + 1`. -/
def substLastSuccTermCode (k t : ℕ) : ℕ :=
  mapTermCode
    (fun k v ↦ if v = k then Nat.pair 3 (Nat.pair (Nat.pair 0 k) (Nat.pair 2 0)) else Nat.pair 0 v)
    k t

/-- `substLastSuccTermCode` is binary primitive recursive. -/
theorem primrec₂_substLastSuccTermCode : Primrec₂ substLastSuccTermCode :=
  primrec₂_mapTermCode <| (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd Primrec.fst)
    (Primrec₂.natPair.comp (Primrec.const 3)
      (Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.fst)
        (Primrec.const (Nat.pair 2 0))))
    (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd)).to₂

/-- Code-level formula operation replacing bound variable `k` with `v_k + 1`. -/
def substLastSuccFormulaCode (k c : ℕ) : ℕ := mapFormulaCode substLastSuccTermCode k c

/-- `substLastSuccFormulaCode` is binary primitive recursive. -/
theorem primrec₂_substLastSuccFormulaCode : Primrec₂ substLastSuccFormulaCode :=
  primrec₂_mapFormulaCode primrec₂_substLastSuccTermCode

private lemma substLastSuccTermCode_encodeTerm {n : ℕ} (k : ℕ) (hk : k < n)
    (t : Language.arithmetic.Term (Empty ⊕ Fin n)) :
    substLastSuccTermCode k (encodeTerm t) =
      encodeTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i : Fin n ↦
        if i.val = k then Term.var (.inr ⟨k, hk⟩) + 1 else Term.var (.inr i))) :=
  mapTermCode_encodeTerm _ k _ (fun i ↦ by split_ifs <;> rfl) t

private lemma relabel_castSucc_var_add_one {n : ℕ} (k : ℕ) (hk : k < n) :
    ((Term.var (.inr ⟨k, hk⟩) + 1 : Language.arithmetic.Term (Empty ⊕ Fin n)).relabel
      (Sum.map id Fin.castSucc)) =
      (Term.var (.inr ⟨k, Nat.lt_succ_of_lt hk⟩) + 1 :
        Language.arithmetic.Term (Empty ⊕ Fin (n + 1))) := by
  apply encodeTerm_injective
  rw [encodeTerm_relabel_castSucc]; rfl

private lemma substLastSuccFormulaCode_encodeBoundedFormula_aux {m : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty m) (k : ℕ) (hk : k < m) :
    substLastSuccFormulaCode k (encodeBoundedFormula φ) =
      encodeBoundedFormula (φ.substBound fun i : Fin m ↦
        if i.val = k then Term.var (.inr ⟨k, hk⟩) + 1 else Term.var (.inr i)) := by
  induction φ with
  | falsum =>
    change substLastSuccFormulaCode k (Nat.pair 0 0) = Nat.pair 0 0
    rw [substLastSuccFormulaCode, mapFormulaCode_spec]; simp
  | equal t₁ t₂ =>
    change substLastSuccFormulaCode k (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))) =
      Nat.pair 1 (Nat.pair (encodeTerm _) (encodeTerm _))
    rw [substLastSuccFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, true_or, ↓reduceIte, substLastSuccTermCode_encodeTerm k hk]
  | rel R ts =>
    rcases R with r | r; · exact r.elim
    cases r
    change substLastSuccFormulaCode k
        (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) =
      Nat.pair 2 (Nat.pair (encodeTerm _) (encodeTerm _))
    rw [substLastSuccFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, or_true, ↓reduceIte, substLastSuccTermCode_encodeTerm k hk]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change substLastSuccFormulaCode k
        (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂))) =
      Nat.pair 3 (Nat.pair (encodeBoundedFormula _) (encodeBoundedFormula _))
    rw [substLastSuccFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, show ¬ (3 = 1 ∨ 3 = 2) by decide, ↓reduceIte]
    exact congrArg (Nat.pair 3) (congrArg₂ Nat.pair (ih₁ hk) (ih₂ hk))
  | @all n φ ih =>
    change substLastSuccFormulaCode k (Nat.pair 4 (encodeBoundedFormula φ)) =
      Nat.pair 4 (encodeBoundedFormula (φ.substBound _))
    rw [substLastSuccFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, show ¬ (4 = 1 ∨ 4 = 2) by decide, show (4 : ℕ) ≠ 3 by decide,
      ↓reduceIte]
    change Nat.pair 4 (substLastSuccFormulaCode k (encodeBoundedFormula φ)) = _
    rw [ih (Nat.lt_succ_of_lt hk)]; congr 2; congr 1; funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last, Fin.val_last, ne_of_gt hk, ↓reduceIte]
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      split_ifs
      · exact (relabel_castSucc_var_add_one k hk).symm
      · rfl

/-- Definitional equation unfolding `substVarTermCode`. -/
theorem substVarTermCode_def (k s t : ℕ) :
    substVarTermCode k s t =
      mapTermCode
        (fun p v ↦ if v = p.1 then p.2 else if p.1 < v then Nat.pair 0 (v - 1) else Nat.pair 0 v)
        (k, s) t := rfl

/-- Definitional equation unfolding `substVarFormulaCode`. -/
theorem substVarFormulaCode_def (k s c : ℕ) :
    substVarFormulaCode k s c =
      mapFormulaCode (fun p t ↦ substVarTermCode p.1 p.2 t) (k, s) c := rfl

/-- Recursive unfolding equation for `substVarTermCode`. -/
theorem substVarTermCode_unfold (k s t : ℕ) :
    substVarTermCode k s t =
      if t.unpair.1 = 0 then
        if t.unpair.2 = k then s
        else if k < t.unpair.2 then Nat.pair 0 (t.unpair.2 - 1) else Nat.pair 0 t.unpair.2
      else if t.unpair.1 = 3 ∨ t.unpair.1 = 4 then
        Nat.pair t.unpair.1
          (Nat.pair (substVarTermCode k s t.unpair.2.unpair.1)
            (substVarTermCode k s t.unpair.2.unpair.2))
      else t := mapTermCode_spec _ (k, s) t

/-- Recursive unfolding equation for `substVarFormulaCode`. -/
theorem substVarFormulaCode_unfold (k s c : ℕ) :
    substVarFormulaCode k s c =
      if c.unpair.1 = 1 ∨ c.unpair.1 = 2 then
        Nat.pair c.unpair.1
          (Nat.pair (substVarTermCode k s c.unpair.2.unpair.1)
            (substVarTermCode k s c.unpair.2.unpair.2))
      else if c.unpair.1 = 3 then
        Nat.pair 3 (Nat.pair (substVarFormulaCode k s c.unpair.2.unpair.1)
          (substVarFormulaCode k s c.unpair.2.unpair.2))
      else if c.unpair.1 = 4 then Nat.pair 4 (substVarFormulaCode k s c.unpair.2)
      else c := mapFormulaCode_spec _ (k, s) c

/-- Code-level `substLastSuccFormulaCode k` matches `substLastSucc`. -/
@[simp, grind =]
theorem substLastSuccFormulaCode_encodeBoundedFormula {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    substLastSuccFormulaCode k (encodeBoundedFormula φ) =
      encodeBoundedFormula (substLastSucc φ) := by
  rw [substLastSuccFormulaCode_encodeBoundedFormula_aux φ k (Nat.lt_succ_self k),
    substLastSucc_def]
  congr 2; funext i
  refine Fin.lastCases (by simp; rfl) (fun j ↦ ?_) i
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, ne_of_lt j.isLt, ↓reduceIte]; rfl

end CodeSubstitution

end FirstOrder.Arithmetic
