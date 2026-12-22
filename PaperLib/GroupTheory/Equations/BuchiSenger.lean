module

public import PaperLib.GroupTheory.Equations.FreeMonoidAbelianization
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.NumberTheory.Diophantine.DPRM

/-!
# The Büchi–Senger Undecidability Theorem

This module proves the **Büchi–Senger theorem** (Corollary 4 of Büchi–Senger 1988) under standard
Lean axioms: on any finite alphabet `α` with `2 ≤ Nat.card α`, satisfiability of systems of word
equations over `FreeMonoid α` augmented either with equal-letter-count constraints
`||u||_s = ||v||_s` (`FreeMonoid.EqSystemSatisfiableCount`) or with abelianization constraints
`ab(u) = ab(v)` (`FreeMonoid.EqSystemSatisfiableAb`) is undecidable (`¬ ComputablePred`).

The proof reduces Hilbert's tenth problem (`QFArithTerm.not_computablePred_exists_eval_eq` from
`PaperLib.NumberTheory.Diophantine.DPRM`) by encoding natural-number arithmetic on powers `a^n`
using the primitive-word commutation lemmas from `FreeMonoidAbelianization`. It also establishes
sharpness for `|α| ≤ 1` (`Subsingleton α` and `IsEmpty α`).

## Main declarations

- `FreeMonoid.not_computablePred_eqSystemSatisfiableCount`: undecidability of word equations with
  letter-count constraints when `2 ≤ Nat.card α`.
- `FreeMonoid.not_computablePred_eqSystemSatisfiableAb`: undecidability of word equations with
  abelianization constraints when `2 ≤ Nat.card α`.
- `FreeMonoid.computablePred_eqSystemSatisfiableCount_of_isEmpty`,
  `FreeMonoid.computablePred_eqSystemSatisfiableAb_of_isEmpty`: decidability on empty alphabets.
- `FreeMonoid.mul_comm_of_subsingleton`, `FreeMonoid.abelianize_injective_of_subsingleton`:
  commutativity and injectivity of abelianization when `Subsingleton α`.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

open Encodable

namespace FreeMonoid

section Helpers

private lemma primrec_map {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Primrec f) : Primrec (FreeMonoid.map f) :=
  (FreeMonoid.primrec_ofList.comp (Primrec.list_map FreeMonoid.primrec_toList
    (hf.comp Primrec.snd).to₂)).of_eq fun _ ↦ rfl

private lemma primrec_sumMap_id {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : β → γ} (hf : Primrec f) : Primrec (Sum.map (@id α) f) :=
  (Primrec.sumCasesOn Primrec.id (Primrec.sumInl.comp Primrec.snd).to₂
    (Primrec.sumInr.comp (hf.comp Primrec.snd)).to₂).of_eq fun x ↦ by cases x <;> rfl

private lemma primrec_fmMul {α : Type*} [Primcodable α] :
    Primrec₂ ((· * ·) : FreeMonoid α → FreeMonoid α → FreeMonoid α) :=
  (FreeMonoid.primrec_ofList.comp (Primrec.list_append.comp
    (FreeMonoid.primrec_toList.comp Primrec.fst)
    (FreeMonoid.primrec_toList.comp Primrec.snd))).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_fmOf {α : Type*} [Primcodable α] :
    Primrec (FreeMonoid.of : α → FreeMonoid α) :=
  (FreeMonoid.primrec_ofList.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))).of_eq
    fun _ ↦ rfl

private def wConst {α : Type*} (a : α) : FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) := FreeMonoid.of (.inl a)

private def wVar {α : Type*} (v : ℕ ⊕ ℕ) : FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) := FreeMonoid.of (.inr v)

private def shiftSum (w₁ : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | .inl i => .inl i
  | .inr j => .inr (w₁ + j)

private def shiftWord2 {α : Type*} (w₁ : ℕ) :
    FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) → FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) :=
  FreeMonoid.map (Sum.map id (shiftSum w₁))

private def embedSum : ℕ ⊕ ℕ → ℕ
  | .inl i => 2 * i
  | .inr j => 2 * j + 1

private def embedWord2 {α : Type*} : FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) → FreeMonoid (α ⊕ ℕ) :=
  FreeMonoid.map (Sum.map id embedSum)

private def word2Eval {α : Type*} (τ : ℕ ⊕ ℕ → FreeMonoid α)
    (w : FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) : FreeMonoid α :=
  FreeMonoid.lift (Sum.elim FreeMonoid.of τ) w

private lemma word2Eval_shiftWord2 {α : Type*} (τ : ℕ ⊕ ℕ → FreeMonoid α) (w₁ : ℕ)
    (w : FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) :
    word2Eval τ (shiftWord2 w₁ w) = word2Eval (τ ∘ shiftSum w₁) w := by
  change (FreeMonoid.lift (Sum.elim FreeMonoid.of τ)).comp
      (FreeMonoid.map (Sum.map id (shiftSum w₁))) w = _
  rw [← FreeMonoid.lift_of_comp_eq_map, FreeMonoid.comp_lift]
  congr 1; ext x; cases x <;> rfl

private lemma wordEval_embedWord2 {α : Type*} (σ : ℕ → FreeMonoid α)
    (w : FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) :
    wordEval σ (embedWord2 w) = word2Eval (σ ∘ embedSum) w := by
  change (FreeMonoid.lift (Sum.elim FreeMonoid.of σ)).comp
      (FreeMonoid.map (Sum.map id embedSum)) w = _
  rw [← FreeMonoid.lift_of_comp_eq_map, FreeMonoid.comp_lift]
  congr 1; ext x; cases x <;> rfl

private lemma word2Eval_congr {α : Type*} (τ₁ τ₂ : ℕ ⊕ ℕ → FreeMonoid α) (w : ℕ)
    (u : FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) (hinl : ∀ i, τ₁ (.inl i) = τ₂ (.inl i))
    (hinr : ∀ j < w, τ₁ (.inr j) = τ₂ (.inr j))
    (hu : ∀ z ∈ u.toList, ∀ j, z = .inr (.inr j) → j < w) :
    word2Eval τ₁ u = word2Eval τ₂ u := by
  rw [word2Eval, word2Eval, FreeMonoid.lift_apply, FreeMonoid.lift_apply]
  congr 1
  refine List.map_congr_left fun z hz ↦ ?_
  rcases z with s | (i | j)
  · rfl
  · exact congrArg id (hinl i)
  · exact hinr j (hu _ hz j rfl)

end Helpers

section Compiler

private def compileTerm {α : Type*} (a b : α) : QFArithTerm →
    ℕ × (ℕ ⊕ ℕ) ×
      List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) ×
      List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)))
  | .var i =>
    (0, .inl i, [(wVar (.inl i) * wConst a, wConst a * wVar (.inl i))], [])
  | .zero =>
    (1, .inr 0, [(wVar (.inr 0), 1)], [])
  | .one =>
    (1, .inr 0, [(wVar (.inr 0), wConst a)], [])
  | .add s₁ s₂ =>
    let c₁ := compileTerm a b s₁
    let c₂ := compileTerm a b s₂
    let w₁ := c₁.1
    let w₂ := c₂.1
    let r₁ := c₁.2.1
    let r₂ := shiftSum w₁ c₂.2.1
    let r := Sum.inr (w₁ + w₂)
    let eqs₂ := c₂.2.2.1.map fun p ↦ (shiftWord2 w₁ p.1, shiftWord2 w₁ p.2)
    let cnts₂ := c₂.2.2.2.map fun q ↦ (q.1, shiftWord2 w₁ q.2.1, shiftWord2 w₁ q.2.2)
    (w₁ + w₂ + 1, r, (wVar r, wVar r₁ * wVar r₂) :: (c₁.2.2.1 ++ eqs₂), c₁.2.2.2 ++ cnts₂)
  | .mul s₁ s₂ =>
    let c₁ := compileTerm a b s₁
    let c₂ := compileTerm a b s₂
    let w₁ := c₁.1
    let w₂ := c₂.1
    let r₁ := c₁.2.1
    let r₂ := shiftSum w₁ c₂.2.1
    let n := w₁ + w₂
    let u := Sum.inr n
    let w := Sum.inr (n + 1)
    let r := Sum.inr (n + 2)
    let eqs₂ := c₂.2.2.1.map fun p ↦ (shiftWord2 w₁ p.1, shiftWord2 w₁ p.2)
    let cnts₂ := c₂.2.2.2.map fun q ↦ (q.1, shiftWord2 w₁ q.2.1, shiftWord2 w₁ q.2.2)
    let newEqs :=
      [ (wVar r * wConst a, wConst a * wVar r)
      , (wVar u * (wConst a * wConst b), (wConst a * wConst b) * wVar u)
      , (wVar w * (wVar r₁ * wConst b), (wVar r₁ * wConst b) * wVar w) ]
    let newCnts :=
      [ (a, wVar u, wVar r₂)
      , (b, wVar w, wVar u)
      , (a, wVar w, wVar r) ]
    (n + 3, r, newEqs ++ c₁.2.2.1 ++ eqs₂, newCnts ++ c₁.2.2.2 ++ cnts₂)

private def compilePair {α : Type*} (a b : α) (p : QFArithTerm × QFArithTerm) :
    List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
      List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) :=
  let c₁ := compileTerm a b p.1
  let c₂ := compileTerm a b p.2
  let w₁ := c₁.1
  let eqs := (wVar c₁.2.1, wVar (shiftSum w₁ c₂.2.1)) ::
    (c₁.2.2.1 ++ c₂.2.2.1.map fun q ↦ (shiftWord2 w₁ q.1, shiftWord2 w₁ q.2))
  let cnts := c₁.2.2.2 ++ c₂.2.2.2.map fun q ↦ (q.1, shiftWord2 w₁ q.2.1, shiftWord2 w₁ q.2.2)
  (eqs.map fun q ↦ (embedWord2 q.1, embedWord2 q.2),
   cnts.map fun q ↦ (q.1, embedWord2 q.2.1, embedWord2 q.2.2))

private lemma primrec_compilePair {α : Type*} [Primcodable α] (a b : α) :
    Primrec (compilePair a b) := by
  have hwVar : Primrec (wVar (α := α)) := primrec_fmOf.comp Primrec.sumInr
  have hmul : Primrec₂ ((· * ·) : FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) →
      FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) → FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) := primrec_fmMul
  have hshiftSum : Primrec₂ shiftSum :=
    (Primrec.sumCasesOn Primrec.snd (Primrec.sumInl.comp Primrec.snd).to₂
      (Primrec.sumInr.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
        Primrec.snd)).to₂).to₂.of_eq fun w₁ x ↦ by cases x <;> rfl
  have hshiftWord : Primrec₂ (shiftWord2 (α := α)) := by
    refine Primrec₂.mk ?_
    have hmap : Primrec₂ (fun (w₁ : ℕ) (x : α ⊕ (ℕ ⊕ ℕ)) ↦ Sum.map (@id α) (shiftSum w₁) x) :=
      (Primrec.sumCasesOn Primrec.snd (Primrec.sumInl.comp Primrec.snd).to₂
        (Primrec.sumInr.comp (hshiftSum.comp (Primrec.fst.comp Primrec.fst)
          Primrec.snd)).to₂).to₂.of_eq fun _ x ↦ by cases x <;> rfl
    exact (FreeMonoid.primrec_ofList.comp (Primrec.list_map
      (FreeMonoid.primrec_toList.comp Primrec.snd)
      (hmap.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).of_eq fun _ ↦ rfl
  have hshEqs : Primrec₂ fun (w₁ : ℕ)
      (l : List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)))) ↦
      l.map fun p ↦ (shiftWord2 w₁ p.1, shiftWord2 w₁ p.2) :=
    Primrec₂.mk (Primrec.list_map Primrec.snd
      (Primrec.pair (hshiftWord.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (hshiftWord.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂)
  have hshCnts : Primrec₂ fun (w₁ : ℕ)
      (l : List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)))) ↦
      l.map fun q ↦ (q.1, shiftWord2 w₁ q.2.1, shiftWord2 w₁ q.2.2) :=
    Primrec₂.mk (Primrec.list_map Primrec.snd
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair
          (hshiftWord.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (hshiftWord.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂)
  have hcompileTerm : ∀ (t : QFArithTerm × QFArithTerm → QFArithTerm), Primrec t →
      Primrec fun p ↦ compileTerm a b (t p) := by
    intro t ht
    have hfv : Primrec₂ fun (_ : QFArithTerm × QFArithTerm) (i : ℕ) ↦
        ((0, (Sum.inl i : ℕ ⊕ ℕ), [(wVar (.inl i) * wConst a, wConst a * wVar (.inl i))], []) :
          ℕ × (ℕ ⊕ ℕ) ×
            List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) ×
            List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)))) := by
      refine Primrec₂.mk ?_
      have hi : Primrec fun q : (QFArithTerm × QFArithTerm) × ℕ ↦ q.2 := Primrec.snd
      have hinl : Primrec fun q : (QFArithTerm × QFArithTerm) × ℕ ↦ (Sum.inl q.2 : ℕ ⊕ ℕ) :=
        (Primrec.sumInl (α := ℕ) (β := ℕ)).comp hi
      have hpair := Primrec.pair (hmul.comp (hwVar.comp hinl) (Primrec.const (wConst a)))
        (hmul.comp (Primrec.const (wConst a)) (hwVar.comp hinl))
      exact Primrec.pair (Primrec.const 0) (Primrec.pair hinl
        (Primrec.pair (Primrec.list_cons.comp hpair (Primrec.const [])) (Primrec.const [])))
    have hfa : Primrec₂ fun (_ : QFArithTerm × QFArithTerm)
        (q : (QFArithTerm × QFArithTerm) ×
          (ℕ × (ℕ ⊕ ℕ) ×
            List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) ×
            List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)))) ×
          (ℕ × (ℕ ⊕ ℕ) ×
            List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) ×
            List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))))) ↦
        (q.2.1.1 + q.2.2.1 + 1, (Sum.inr (q.2.1.1 + q.2.2.1) : ℕ ⊕ ℕ),
          (wVar (Sum.inr (q.2.1.1 + q.2.2.1)),
            wVar q.2.1.2.1 * wVar (shiftSum q.2.1.1 q.2.2.2.1)) ::
            (q.2.1.2.2.1 ++
              q.2.2.2.2.1.map fun p ↦ (shiftWord2 q.2.1.1 p.1, shiftWord2 q.2.1.1 p.2)),
          q.2.1.2.2.2 ++
            q.2.2.2.2.2.map fun r ↦
              (r.1, shiftWord2 q.2.1.1 r.2.1, shiftWord2 q.2.1.1 r.2.2)) := by
      refine Primrec₂.mk ?_
      have harg : Primrec (id : ((QFArithTerm × QFArithTerm) ×
          ((QFArithTerm × QFArithTerm) ×
            (ℕ × (ℕ ⊕ ℕ) ×
              List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) ×
              List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)))) ×
            (ℕ × (ℕ ⊕ ℕ) ×
              List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) ×
              List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)))))) → _) :=
        Primrec.id
      have hc1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp harg))
      have hc2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp harg))
      have hw1 := Primrec.fst.comp hc1
      have hw2 := Primrec.fst.comp hc2
      have hr1 := Primrec.fst.comp (Primrec.snd.comp hc1)
      have hr2 := hshiftSum.comp hw1 (Primrec.fst.comp (Primrec.snd.comp hc2))
      have heqs1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc1))
      have heqs2 := hshEqs.comp hw1 (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc2)))
      have hcnts1 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc1))
      have hcnts2 := hshCnts.comp hw1 (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc2)))
      have hn := Primrec.nat_add.comp hw1 hw2
      have hr := (Primrec.sumInr (α := ℕ) (β := ℕ)).comp hn
      exact Primrec.pair (Primrec.nat_add.comp hn (Primrec.const 1))
        (Primrec.pair hr (Primrec.pair
          (Primrec.list_cons.comp (Primrec.pair (hwVar.comp hr)
            (hmul.comp (hwVar.comp hr1) (hwVar.comp hr2))) (Primrec.list_append.comp heqs1 heqs2))
          (Primrec.list_append.comp hcnts1 hcnts2)))
    have hfm : Primrec₂ fun (_ : QFArithTerm × QFArithTerm)
        (q : (QFArithTerm × QFArithTerm) ×
          (ℕ × (ℕ ⊕ ℕ) ×
            List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) ×
            List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)))) ×
          (ℕ × (ℕ ⊕ ℕ) ×
            List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) ×
            List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))))) ↦
        (q.2.1.1 + q.2.2.1 + 3, (Sum.inr (q.2.1.1 + q.2.2.1 + 2) : ℕ ⊕ ℕ),
          [ (wVar (Sum.inr (q.2.1.1 + q.2.2.1 + 2)) * wConst a,
              wConst a * wVar (Sum.inr (q.2.1.1 + q.2.2.1 + 2)))
          , (wVar (Sum.inr (q.2.1.1 + q.2.2.1)) * (wConst a * wConst b),
              (wConst a * wConst b) * wVar (Sum.inr (q.2.1.1 + q.2.2.1)))
          , (wVar (Sum.inr (q.2.1.1 + q.2.2.1 + 1)) * (wVar q.2.1.2.1 * wConst b),
              (wVar q.2.1.2.1 * wConst b) * wVar (Sum.inr (q.2.1.1 + q.2.2.1 + 1))) ] ++
            q.2.1.2.2.1 ++
            (q.2.2.2.2.1.map fun p ↦ (shiftWord2 q.2.1.1 p.1, shiftWord2 q.2.1.1 p.2)),
          [ (a, wVar (Sum.inr (q.2.1.1 + q.2.2.1)),
              wVar (shiftSum q.2.1.1 q.2.2.2.1))
          , (b, wVar (Sum.inr (q.2.1.1 + q.2.2.1 + 1)),
              wVar (Sum.inr (q.2.1.1 + q.2.2.1)))
          , (a, wVar (Sum.inr (q.2.1.1 + q.2.2.1 + 1)),
              wVar (Sum.inr (q.2.1.1 + q.2.2.1 + 2))) ] ++
            q.2.1.2.2.2 ++
            (q.2.2.2.2.2.map fun r ↦
              (r.1, shiftWord2 q.2.1.1 r.2.1, shiftWord2 q.2.1.1 r.2.2))) := by
      refine Primrec₂.mk ?_
      have harg : Primrec (id : ((QFArithTerm × QFArithTerm) ×
          ((QFArithTerm × QFArithTerm) ×
            (ℕ × (ℕ ⊕ ℕ) ×
              List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) ×
              List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)))) ×
            (ℕ × (ℕ ⊕ ℕ) ×
              List (FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ))) ×
              List (α × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)) × FreeMonoid (α ⊕ (ℕ ⊕ ℕ)))))) → _) :=
        Primrec.id
      have hc1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp harg))
      have hc2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp harg))
      have hw1 := Primrec.fst.comp hc1
      have hw2 := Primrec.fst.comp hc2
      have hr1 := Primrec.fst.comp (Primrec.snd.comp hc1)
      have hr2 := hshiftSum.comp hw1 (Primrec.fst.comp (Primrec.snd.comp hc2))
      have heqs1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc1))
      have heqs2 := hshEqs.comp hw1 (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc2)))
      have hcnts1 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc1))
      have hcnts2 := hshCnts.comp hw1 (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc2)))
      have hn := Primrec.nat_add.comp hw1 hw2
      have hu := (Primrec.sumInr (α := ℕ) (β := ℕ)).comp hn
      have hw := (Primrec.sumInr (α := ℕ) (β := ℕ)).comp (Primrec.nat_add.comp hn (Primrec.const 1))
      have hr := (Primrec.sumInr (α := ℕ) (β := ℕ)).comp (Primrec.nat_add.comp hn (Primrec.const 2))
      have hnewEqs := Primrec.list_cons.comp
        (Primrec.pair (hmul.comp (hwVar.comp hr) (Primrec.const (wConst a)))
          (hmul.comp (Primrec.const (wConst a)) (hwVar.comp hr)))
        (Primrec.list_cons.comp
          (Primrec.pair (hmul.comp (hwVar.comp hu) (Primrec.const (wConst a * wConst b)))
            (hmul.comp (Primrec.const (wConst a * wConst b)) (hwVar.comp hu)))
          (Primrec.list_cons.comp
            (Primrec.pair
              (hmul.comp (hwVar.comp hw) (hmul.comp (hwVar.comp hr1) (Primrec.const (wConst b))))
              (hmul.comp (hmul.comp (hwVar.comp hr1) (Primrec.const (wConst b))) (hwVar.comp hw)))
            (Primrec.const [])))
      have hnewCnts := Primrec.list_cons.comp
        (Primrec.pair (Primrec.const a) (Primrec.pair (hwVar.comp hu) (hwVar.comp hr2)))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const b) (Primrec.pair (hwVar.comp hw) (hwVar.comp hu)))
          (Primrec.list_cons.comp
            (Primrec.pair (Primrec.const a) (Primrec.pair (hwVar.comp hw) (hwVar.comp hr)))
            (Primrec.const [])))
      exact Primrec.pair (Primrec.nat_add.comp hn (Primrec.const 3))
        (Primrec.pair hr (Primrec.pair
          (Primrec.list_append.comp (Primrec.list_append.comp hnewEqs heqs1) heqs2)
          (Primrec.list_append.comp (Primrec.list_append.comp hnewCnts hcnts1) hcnts2)))
    refine (QFArithTerm.primrec_recOn ht hfv (Primrec.const (compileTerm a b .zero))
      (Primrec.const (compileTerm a b .one)) hfa hfm).of_eq fun p ↦ ?_
    induction (t p) with
    | var => rfl
    | zero => rfl
    | one => rfl
    | add s₁ s₂ ih₁ ih₂ =>
      dsimp only [compileTerm]
      rw [← ih₁, ← ih₂]; rfl
    | mul s₁ s₂ ih₁ ih₂ =>
      dsimp only [compileTerm]
      rw [← ih₁, ← ih₂]; rfl
  have hc1 := hcompileTerm Prod.fst Primrec.fst
  have hc2 := hcompileTerm Prod.snd Primrec.snd
  have hembedSum : Primrec embedSum :=
    (Primrec.sumCasesOn Primrec.id
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
        (Primrec.const 1)).to₂).of_eq fun x ↦ by cases x <;> rfl
  have hembedWord : Primrec (embedWord2 (α := α)) :=
    primrec_map (primrec_sumMap_id hembedSum)
  have hw1 := Primrec.fst.comp hc1
  have hr1 := Primrec.fst.comp (Primrec.snd.comp hc1)
  have hr2 := hshiftSum.comp hw1 (Primrec.fst.comp (Primrec.snd.comp hc2))
  have heqs := Primrec.list_cons.comp (Primrec.pair (hwVar.comp hr1) (hwVar.comp hr2))
    (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc1)))
      (hshEqs.comp hw1 (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc2)))))
  have hcnts := Primrec.list_append.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc1)))
    (hshCnts.comp hw1 (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc2))))
  exact Primrec.pair
    (Primrec.list_map heqs (Primrec.pair (hembedWord.comp (Primrec.fst.comp Primrec.snd))
      (hembedWord.comp (Primrec.snd.comp Primrec.snd))).to₂)
    (Primrec.list_map hcnts (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (hembedWord.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (hembedWord.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂)

private lemma compileTerm_vars_lt {α : Type*} (a b : α) (t : QFArithTerm) :
    (∀ j, (compileTerm a b t).2.1 = .inr j → j < (compileTerm a b t).1) ∧
    (∀ p ∈ (compileTerm a b t).2.2.1,
      (∀ x ∈ p.1.toList, ∀ j, x = .inr (.inr j) → j < (compileTerm a b t).1) ∧
      (∀ x ∈ p.2.toList, ∀ j, x = .inr (.inr j) → j < (compileTerm a b t).1)) ∧
    (∀ q ∈ (compileTerm a b t).2.2.2,
      (∀ x ∈ q.2.1.toList, ∀ j, x = .inr (.inr j) → j < (compileTerm a b t).1) ∧
      (∀ x ∈ q.2.2.toList, ∀ j, x = .inr (.inr j) → j < (compileTerm a b t).1)) := by
  have hsh : ∀ (w₁ w₂ : ℕ) (u : FreeMonoid (α ⊕ (ℕ ⊕ ℕ))),
      (∀ x ∈ u.toList, ∀ j, x = .inr (.inr j) → j < w₂) →
      ∀ x ∈ (shiftWord2 w₁ u).toList, ∀ j, x = .inr (.inr j) → j < w₁ + w₂ := by
    intro w₁ w₂ u hu x hx j hj
    simp only [shiftWord2, toList_map, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases y with s | (i | k)
    · cases hj
    · cases hj
    · simp only [Sum.map_inr, shiftSum, Sum.inr.injEq] at hj
      have hk := hu _ hy k rfl
      omega
  have hshSum : ∀ (w₁ w₂ : ℕ) (v : ℕ ⊕ ℕ), (∀ j, v = .inr j → j < w₂) →
      ∀ j, shiftSum w₁ v = .inr j → j < w₁ + w₂ := by
    intro w₁ w₂ v hv j hj
    rcases v with i | k
    · cases hj
    · simp only [shiftSum, Sum.inr.injEq] at hj
      have hk := hv k rfl
      omega
  induction t with
  | var i =>
    dsimp only [compileTerm]
    refine ⟨fun _ hj ↦ (nomatch hj), fun p hp ↦ ?_, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    simp only [List.mem_singleton] at hp; subst hp
    constructor <;> intro x hx j hj <;>
      simp only [wVar, wConst, toList_mul, toList_of, List.mem_append, List.mem_singleton] at hx <;>
      rcases hx with rfl | rfl <;> cases hj
  | zero =>
    dsimp only [compileTerm]
    refine ⟨fun j hj ↦ by cases hj; omega, fun p hp ↦ ?_,
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    simp only [List.mem_singleton] at hp; subst hp
    constructor
    · intro x hx j hj
      simp only [wVar, toList_of, List.mem_singleton] at hx; subst hx; cases hj; omega
    · intro x hx _ _
      simp only [toList_one, List.not_mem_nil] at hx
  | one =>
    dsimp only [compileTerm]
    refine ⟨fun j hj ↦ by cases hj; omega, fun p hp ↦ ?_,
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    simp only [List.mem_singleton] at hp; subst hp
    constructor <;> intro x hx j hj <;>
      simp only [wVar, wConst, toList_of, List.mem_singleton] at hx <;>
      subst hx <;> cases hj; omega
  | add s₁ s₂ ih₁ ih₂ =>
    dsimp only [compileTerm]
    refine ⟨fun j hj ↦ by cases hj; omega, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp12
      · constructor <;> intro x hx j hj
        · simp only [wVar, toList_of, List.mem_singleton] at hx; subst hx; cases hj; omega
        · simp only [toList_mul, wVar, toList_of, List.mem_append, List.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (ih₁.1 j (Sum.inr.inj hj)).trans (by omega)
          · exact (hshSum _ _ _ ih₂.1 j (Sum.inr.inj hj)).trans (by omega)
      · rcases List.mem_append.mp hp12 with hp1 | hp2
        · have h1 := ih₁.2.1 p hp1
          exact ⟨fun x hx j hj ↦ (h1.1 x hx j hj).trans (by omega),
            fun x hx j hj ↦ (h1.2 x hx j hj).trans (by omega)⟩
        · rcases List.mem_map.mp hp2 with ⟨p', hp', rfl⟩
          have h2 := ih₂.2.1 p' hp'
          exact ⟨fun x hx j hj ↦ (hsh _ _ _ h2.1 x hx j hj).trans (by omega),
            fun x hx j hj ↦ (hsh _ _ _ h2.2 x hx j hj).trans (by omega)⟩
    · rcases List.mem_append.mp hq with hq1 | hq2
      · have h1 := ih₁.2.2 q hq1
        exact ⟨fun x hx j hj ↦ (h1.1 x hx j hj).trans (by omega),
          fun x hx j hj ↦ (h1.2 x hx j hj).trans (by omega)⟩
      · rcases List.mem_map.mp hq2 with ⟨q', hq', rfl⟩
        have h2 := ih₂.2.2 q' hq'
        exact ⟨fun x hx j hj ↦ (hsh _ _ _ h2.1 x hx j hj).trans (by omega),
          fun x hx j hj ↦ (hsh _ _ _ h2.2 x hx j hj).trans (by omega)⟩
  | mul s₁ s₂ ih₁ ih₂ =>
    dsimp only [compileTerm]
    refine ⟨fun j hj ↦ by cases hj; omega, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rcases List.mem_append.mp hp with hp12 | hp2
      · rcases List.mem_append.mp hp12 with hp_new | hp1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_new
          rcases hp_new with rfl | rfl | rfl
          · constructor
            · intro x hx j hj
              simp only [wVar, wConst, toList_mul, toList_of, List.mem_append,
                List.mem_singleton] at hx
              rcases hx with rfl | rfl
              · cases hj; omega
              · cases hj
            · intro x hx j hj
              simp only [wVar, wConst, toList_mul, toList_of, List.mem_append,
                List.mem_singleton] at hx
              rcases hx with rfl | rfl
              · cases hj
              · cases hj; omega
          · constructor
            · intro x hx j hj
              simp only [wVar, wConst, toList_mul, toList_of, List.mem_append,
                List.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> cases hj; omega
            · intro x hx j hj
              simp only [wVar, wConst, toList_mul, toList_of, List.mem_append,
                List.mem_singleton] at hx
              rcases hx with (rfl | rfl) | rfl <;> cases hj; omega
          · constructor
            · intro x hx j hj
              simp only [wVar, wConst, toList_mul, toList_of, List.mem_append,
                List.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · cases hj; omega
              · exact (ih₁.1 j (Sum.inr.inj hj)).trans (by omega)
              · cases hj
            · intro x hx j hj
              simp only [wVar, wConst, toList_mul, toList_of, List.mem_append,
                List.mem_singleton] at hx
              rcases hx with (rfl | rfl) | rfl
              · exact (ih₁.1 j (Sum.inr.inj hj)).trans (by omega)
              · cases hj
              · cases hj; omega
        · have h1 := ih₁.2.1 p hp1
          exact ⟨fun x hx j hj ↦ (h1.1 x hx j hj).trans (by omega),
            fun x hx j hj ↦ (h1.2 x hx j hj).trans (by omega)⟩
      · rcases List.mem_map.mp hp2 with ⟨p', hp', rfl⟩
        have h2 := ih₂.2.1 p' hp'
        exact ⟨fun x hx j hj ↦ (hsh _ _ _ h2.1 x hx j hj).trans (by omega),
          fun x hx j hj ↦ (hsh _ _ _ h2.2 x hx j hj).trans (by omega)⟩
    · rcases List.mem_append.mp hq with hq12 | hq2
      · rcases List.mem_append.mp hq12 with hq_new | hq1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_new
          rcases hq_new with rfl | rfl | rfl
          · constructor <;> intro x hx j hj <;>
              simp only [wVar, toList_of, List.mem_singleton] at hx <;> subst hx
            · cases hj; omega
            · exact (hshSum _ _ _ ih₂.1 j (Sum.inr.inj hj)).trans (by omega)
          · constructor <;> intro x hx j hj <;>
              simp only [wVar, toList_of, List.mem_singleton] at hx <;> subst hx <;> cases hj <;>
              omega
          · constructor <;> intro x hx j hj <;>
              simp only [wVar, toList_of, List.mem_singleton] at hx <;> subst hx <;> cases hj <;>
              omega
        · have h1 := ih₁.2.2 q hq1
          exact ⟨fun x hx j hj ↦ (h1.1 x hx j hj).trans (by omega),
            fun x hx j hj ↦ (h1.2 x hx j hj).trans (by omega)⟩
      · rcases List.mem_map.mp hq2 with ⟨q', hq', rfl⟩
        have h2 := ih₂.2.2 q' hq'
        exact ⟨fun x hx j hj ↦ (hsh _ _ _ h2.1 x hx j hj).trans (by omega),
          fun x hx j hj ↦ (hsh _ _ _ h2.2 x hx j hj).trans (by omega)⟩

private lemma compileTerm_sound {α : Type*} {a b : α} (hab : a ≠ b) (t : QFArithTerm)
    (τ : ℕ ⊕ ℕ → FreeMonoid α)
    (heqs : ∀ p ∈ (compileTerm a b t).2.2.1, word2Eval τ p.1 = word2Eval τ p.2)
    (hcnts : ∀ q ∈ (compileTerm a b t).2.2.2,
      letterCount q.1 (word2Eval τ q.2.1) = letterCount q.1 (word2Eval τ q.2.2)) :
    τ (compileTerm a b t).2.1 =
      (FreeMonoid.of a) ^ (t.eval fun i ↦ letterCount a (τ (.inl i))) := by
  induction t generalizing τ with
  | var i =>
    have hcomm : τ (.inl i) * FreeMonoid.of a = FreeMonoid.of a * τ (.inl i) := by
      simpa [compileTerm, word2Eval, wVar, wConst] using heqs _ List.mem_cons_self
    obtain ⟨k, hk⟩ := (mul_of_eq_of_mul_iff a _).mp hcomm
    have hk_eq : k = letterCount a (τ (.inl i)) := by simp [hk]
    simpa [compileTerm, hk_eq] using hk
  | zero =>
    simpa [compileTerm, word2Eval, wVar] using heqs _ List.mem_cons_self
  | one =>
    simpa [compileTerm, word2Eval, wVar, wConst] using heqs _ List.mem_cons_self
  | add s₁ s₂ ih₁ ih₂ =>
    have heqs1 : ∀ p ∈ (compileTerm a b s₁).2.2.1, word2Eval τ p.1 = word2Eval τ p.2 :=
      fun p hp ↦ heqs p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
    have hcnts1 : ∀ q ∈ (compileTerm a b s₁).2.2.2,
        letterCount q.1 (word2Eval τ q.2.1) = letterCount q.1 (word2Eval τ q.2.2) :=
      fun q hq ↦ hcnts q (List.mem_append_left _ hq)
    have heqs2 : ∀ p ∈ (compileTerm a b s₂).2.2.1,
        word2Eval (τ ∘ shiftSum (compileTerm a b s₁).1) p.1 =
          word2Eval (τ ∘ shiftSum (compileTerm a b s₁).1) p.2 := by
      intro p hp
      rw [← word2Eval_shiftWord2, ← word2Eval_shiftWord2]
      exact heqs _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    have hcnts2 : ∀ q ∈ (compileTerm a b s₂).2.2.2,
        letterCount q.1 (word2Eval (τ ∘ shiftSum (compileTerm a b s₁).1) q.2.1) =
          letterCount q.1 (word2Eval (τ ∘ shiftSum (compileTerm a b s₁).1) q.2.2) := by
      intro q hq
      rw [← word2Eval_shiftWord2, ← word2Eval_shiftWord2]
      exact hcnts _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hs1 := ih₁ τ heqs1 hcnts1
    have hs2 := ih₂ (τ ∘ shiftSum (compileTerm a b s₁).1) heqs2 hcnts2
    have hadd : τ (Sum.inr ((compileTerm a b s₁).1 + (compileTerm a b s₂).1)) =
        τ (compileTerm a b s₁).2.1 *
          τ (shiftSum (compileTerm a b s₁).1 (compileTerm a b s₂).2.1) := by
      simpa [compileTerm, word2Eval, wVar] using heqs _ List.mem_cons_self
    dsimp only [compileTerm]
    change τ (.inr ((compileTerm a b s₁).1 + (compileTerm a b s₂).1)) =
      (FreeMonoid.of a) ^ (s₁.eval _ + s₂.eval _)
    rw [hadd, hs1, show τ (shiftSum (compileTerm a b s₁).1 (compileTerm a b s₂).2.1) =
      (τ ∘ shiftSum (compileTerm a b s₁).1) (compileTerm a b s₂).2.1 from rfl, hs2, pow_add]
    rfl
  | mul s₁ s₂ ih₁ ih₂ =>
    set c₁ := compileTerm a b s₁
    set c₂ := compileTerm a b s₂
    have heqs1 : ∀ p ∈ c₁.2.2.1, word2Eval τ p.1 = word2Eval τ p.2 :=
      fun p hp ↦ heqs p (List.mem_append_left _ (List.mem_append_right _ hp))
    have hcnts1 : ∀ q ∈ c₁.2.2.2,
        letterCount q.1 (word2Eval τ q.2.1) = letterCount q.1 (word2Eval τ q.2.2) :=
      fun q hq ↦ hcnts q (List.mem_append_left _ (List.mem_append_right _ hq))
    have heqs2 : ∀ p ∈ c₂.2.2.1,
        word2Eval (τ ∘ shiftSum c₁.1) p.1 = word2Eval (τ ∘ shiftSum c₁.1) p.2 := by
      intro p hp
      rw [← word2Eval_shiftWord2, ← word2Eval_shiftWord2]
      exact heqs _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    have hcnts2 : ∀ q ∈ c₂.2.2.2,
        letterCount q.1 (word2Eval (τ ∘ shiftSum c₁.1) q.2.1) =
          letterCount q.1 (word2Eval (τ ∘ shiftSum c₁.1) q.2.2) := by
      intro q hq
      rw [← word2Eval_shiftWord2, ← word2Eval_shiftWord2]
      exact hcnts _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hs1 := ih₁ τ heqs1 hcnts1
    have hs2 : τ (shiftSum c₁.1 c₂.2.1) =
        (FreeMonoid.of a) ^ (s₂.eval fun i ↦ letterCount a (τ (.inl i))) :=
      ih₂ (τ ∘ shiftSum c₁.1) heqs2 hcnts2
    have hR : τ (.inr (c₁.1 + c₂.1 + 2)) * FreeMonoid.of a =
        FreeMonoid.of a * τ (.inr (c₁.1 + c₂.1 + 2)) := by
      simpa [word2Eval, wVar, wConst] using
        heqs _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    have hU : τ (.inr (c₁.1 + c₂.1)) * ((FreeMonoid.of a) ^ 1 * FreeMonoid.of b) =
        ((FreeMonoid.of a) ^ 1 * FreeMonoid.of b) * τ (.inr (c₁.1 + c₂.1)) := by
      simpa [word2Eval, wVar, wConst, pow_one] using
        heqs _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hW : τ (.inr (c₁.1 + c₂.1 + 1)) * (τ c₁.2.1 * FreeMonoid.of b) =
        (τ c₁.2.1 * FreeMonoid.of b) * τ (.inr (c₁.1 + c₂.1 + 1)) := by
      simpa [word2Eval, wVar, wConst] using
        heqs _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [hs1] at hW
    obtain ⟨k, hk⟩ := (mul_of_eq_of_mul_iff a _).mp hR
    obtain ⟨p, hp⟩ := (comm_of_pow_mul_of_ne hab 1 _).mp hU
    obtain ⟨q, hq⟩ := (comm_of_pow_mul_of_ne hab _ _).mp hW
    have hC1 : letterCount a (τ (.inr (c₁.1 + c₂.1))) =
        letterCount a (τ (shiftSum c₁.1 c₂.2.1)) := by
      simpa [word2Eval, wVar] using
        hcnts _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    have hC2 : letterCount b (τ (.inr (c₁.1 + c₂.1 + 1))) =
        letterCount b (τ (.inr (c₁.1 + c₂.1))) := by
      simpa [word2Eval, wVar] using
        hcnts _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hC3 : letterCount a (τ (.inr (c₁.1 + c₂.1 + 1))) =
        letterCount a (τ (.inr (c₁.1 + c₂.1 + 2))) := by
      simpa [word2Eval, wVar] using
        hcnts _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [hp, hs2, letterCount_of_pow_mul_of_left hab, mul_one, letterCount_pow,
      letterCount_of_self, mul_one] at hC1
    rw [hq, hp, letterCount_of_pow_mul_of_right hab,
      letterCount_of_pow_mul_of_right hab, hC1] at hC2
    rw [hq, hk, letterCount_of_pow_mul_of_left hab, hC2, letterCount_pow,
      letterCount_of_self, mul_one] at hC3
    change τ (.inr (c₁.1 + c₂.1 + 2)) = (FreeMonoid.of a) ^ (s₁.eval _ * s₂.eval _)
    rw [hk, ← hC3, mul_comm]

private lemma compileTerm_complete {α : Type*} {a b : α} (hab : a ≠ b) (t : QFArithTerm)
    (x : ℕ → ℕ) (τ₀ : ℕ ⊕ ℕ → FreeMonoid α)
    (hτ₀ : ∀ i, τ₀ (.inl i) = (FreeMonoid.of a) ^ (x i)) :
    ∃ τ : ℕ ⊕ ℕ → FreeMonoid α,
      (∀ i, τ (.inl i) = (FreeMonoid.of a) ^ (x i)) ∧
      (∀ j ≥ (compileTerm a b t).1, τ (.inr j) = τ₀ (.inr j)) ∧
      τ (compileTerm a b t).2.1 = (FreeMonoid.of a) ^ (t.eval x) ∧
      (∀ p ∈ (compileTerm a b t).2.2.1, word2Eval τ p.1 = word2Eval τ p.2) ∧
      (∀ q ∈ (compileTerm a b t).2.2.2,
        letterCount q.1 (word2Eval τ q.2.1) = letterCount q.1 (word2Eval τ q.2.2)) := by
  induction t generalizing τ₀ with
  | var i =>
    refine ⟨τ₀, hτ₀, fun j _ ↦ rfl, hτ₀ i, fun p hp ↦ ?_,
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    simp only [compileTerm, List.mem_singleton] at hp; subst hp
    simp only [word2Eval, wVar, wConst, map_mul, FreeMonoid.lift_eval_of, Sum.elim_inr,
      Sum.elim_inl, hτ₀ i]
    exact (mul_of_eq_of_mul_iff a _).mpr ⟨_, rfl⟩
  | zero =>
    let τ : ℕ ⊕ ℕ → FreeMonoid α
      | .inl i => τ₀ (.inl i)
      | .inr 0 => 1
      | .inr (j + 1) => τ₀ (.inr (j + 1))
    refine ⟨τ, hτ₀, fun j hj ↦ by
        dsimp only [compileTerm] at hj; cases j with | zero => omega | succ j => rfl,
      rfl, fun p hp ↦ ?_, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    simp only [compileTerm, List.mem_singleton] at hp; subst hp
    simp [word2Eval, wVar, τ]
  | one =>
    let τ : ℕ ⊕ ℕ → FreeMonoid α
      | .inl i => τ₀ (.inl i)
      | .inr 0 => FreeMonoid.of a
      | .inr (j + 1) => τ₀ (.inr (j + 1))
    refine ⟨τ, hτ₀, fun j hj ↦ by
        dsimp only [compileTerm] at hj; cases j with | zero => omega | succ j => rfl,
      rfl, fun p hp ↦ ?_, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    simp only [compileTerm, List.mem_singleton] at hp; subst hp
    simp [word2Eval, wVar, wConst, τ]
  | add s₁ s₂ ih₁ ih₂ =>
    obtain ⟨τ₁, hτ₁_inl, _, hτ₁_res, hτ₁_eqs, hτ₁_cnts⟩ := ih₁ τ₀ hτ₀
    obtain ⟨τ₂', hτ₂_inl, _, hτ₂_res, hτ₂_eqs, hτ₂_cnts⟩ :=
      ih₂ (τ₁ ∘ shiftSum (compileTerm a b s₁).1) hτ₁_inl
    let w₁ := (compileTerm a b s₁).1
    let w₂ := (compileTerm a b s₂).1
    let τ : ℕ ⊕ ℕ → FreeMonoid α
      | .inl i => τ₁ (.inl i)
      | .inr j =>
        if j < w₁ then τ₁ (.inr j)
        else if j < w₁ + w₂ then τ₂' (.inr (j - w₁))
        else if j = w₁ + w₂ then (FreeMonoid.of a) ^ (s₁.eval x + s₂.eval x)
        else τ₀ (.inr j)
    have hτ_inl : ∀ i, τ (.inl i) = (FreeMonoid.of a) ^ (x i) := hτ₁_inl
    have hτ_lt1 : ∀ j < w₁, τ (.inr j) = τ₁ (.inr j) := fun j hj ↦ by simp [τ, hj]
    have hτ_sh : ∀ j < w₂, τ (shiftSum w₁ (.inr j)) = τ₂' (.inr j) := fun j hj ↦ by
      simp only [shiftSum, τ]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp
    have hτ_r1 : τ (compileTerm a b s₁).2.1 = (FreeMonoid.of a) ^ (s₁.eval x) := by
      cases h : (compileTerm a b s₁).2.1 with
      | inl i => rw [h] at hτ₁_res; exact hτ₁_res
      | inr j =>
        rw [hτ_lt1 j ((compileTerm_vars_lt a b s₁).1 j h)]
        exact h ▸ hτ₁_res
    have hτ_r2 : τ (shiftSum w₁ (compileTerm a b s₂).2.1) = (FreeMonoid.of a) ^ (s₂.eval x) := by
      cases h : (compileTerm a b s₂).2.1 with
      | inl i =>
        rw [h] at hτ₂_res
        dsimp only [shiftSum, τ]
        rw [hτ₁_inl, ← hτ₂_inl i, hτ₂_res]
      | inr j =>
        rw [hτ_sh j ((compileTerm_vars_lt a b s₂).1 j h)]
        exact h ▸ hτ₂_res
    have hτ_sh_all : ∀ u : FreeMonoid (α ⊕ (ℕ ⊕ ℕ)),
        (∀ z ∈ u.toList, ∀ j, z = .inr (.inr j) → j < w₂) →
        word2Eval τ (shiftWord2 w₁ u) = word2Eval τ₂' u := by
      intro u hu
      rw [word2Eval_shiftWord2]
      refine word2Eval_congr _ _ w₂ u (fun i ↦ by simp [shiftSum, hτ_inl, hτ₂_inl]) hτ_sh hu
    refine ⟨τ, hτ_inl, fun j hj ↦ ?_, ?_, ?_, ?_⟩
    · dsimp only [compileTerm] at hj
      simp [τ, show ¬ j < w₁ by omega, show ¬ j < w₁ + w₂ by omega, show j ≠ w₁ + w₂ by omega]
    · simp [compileTerm, τ, w₁, w₂]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp12
      · simp only [word2Eval, wVar, map_mul, FreeMonoid.lift_eval_of, Sum.elim_inr]
        rw [hτ_r1, hτ_r2]
        simp [τ, w₁, w₂, pow_add]
      · rcases List.mem_append.mp hp12 with hp1 | hp2
        · have hv := (compileTerm_vars_lt a b s₁).2.1 p hp1
          rw [word2Eval_congr τ τ₁ w₁ p.1 (fun _ ↦ rfl) hτ_lt1 hv.1,
            word2Eval_congr τ τ₁ w₁ p.2 (fun _ ↦ rfl) hτ_lt1 hv.2]
          exact hτ₁_eqs p hp1
        · rcases List.mem_map.mp hp2 with ⟨p', hp', rfl⟩
          have hv := (compileTerm_vars_lt a b s₂).2.1 p' hp'
          rw [hτ_sh_all p'.1 hv.1, hτ_sh_all p'.2 hv.2]
          exact hτ₂_eqs p' hp'
    · intro q hq
      rcases List.mem_append.mp hq with hq1 | hq2
      · have hv := (compileTerm_vars_lt a b s₁).2.2 q hq1
        rw [word2Eval_congr τ τ₁ w₁ q.2.1 (fun _ ↦ rfl) hτ_lt1 hv.1,
          word2Eval_congr τ τ₁ w₁ q.2.2 (fun _ ↦ rfl) hτ_lt1 hv.2]
        exact hτ₁_cnts q hq1
      · rcases List.mem_map.mp hq2 with ⟨q', hq', rfl⟩
        have hv := (compileTerm_vars_lt a b s₂).2.2 q' hq'
        rw [hτ_sh_all q'.2.1 hv.1, hτ_sh_all q'.2.2 hv.2]
        exact hτ₂_cnts q' hq'
  | mul s₁ s₂ ih₁ ih₂ =>
    obtain ⟨τ₁, hτ₁_inl, _, hτ₁_res, hτ₁_eqs, hτ₁_cnts⟩ := ih₁ τ₀ hτ₀
    obtain ⟨τ₂', hτ₂_inl, _, hτ₂_res, hτ₂_eqs, hτ₂_cnts⟩ :=
      ih₂ (τ₁ ∘ shiftSum (compileTerm a b s₁).1) hτ₁_inl
    let w₁ := (compileTerm a b s₁).1
    let w₂ := (compileTerm a b s₂).1
    let n := w₁ + w₂
    let uVal := (FreeMonoid.of a * FreeMonoid.of b) ^ (s₂.eval x)
    let wVal := ((FreeMonoid.of a) ^ (s₁.eval x) * FreeMonoid.of b) ^ (s₂.eval x)
    let rVal := (FreeMonoid.of a) ^ (s₁.eval x * s₂.eval x)
    let τ : ℕ ⊕ ℕ → FreeMonoid α
      | .inl i => τ₁ (.inl i)
      | .inr j =>
        if j < w₁ then τ₁ (.inr j)
        else if j < n then τ₂' (.inr (j - w₁))
        else if j = n then uVal
        else if j = n + 1 then wVal
        else if j = n + 2 then rVal
        else τ₀ (.inr j)
    have hτ_inl : ∀ i, τ (.inl i) = (FreeMonoid.of a) ^ (x i) := hτ₁_inl
    have hτ_lt1 : ∀ j < w₁, τ (.inr j) = τ₁ (.inr j) := fun j hj ↦ by simp [τ, hj]
    have hτ_sh : ∀ j < w₂, τ (shiftSum w₁ (.inr j)) = τ₂' (.inr j) := fun j hj ↦ by
      simp only [shiftSum, τ]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp
    have hτ_r1 : τ (compileTerm a b s₁).2.1 = (FreeMonoid.of a) ^ (s₁.eval x) := by
      cases h : (compileTerm a b s₁).2.1 with
      | inl i => rw [h] at hτ₁_res; exact hτ₁_res
      | inr j =>
        rw [hτ_lt1 j ((compileTerm_vars_lt a b s₁).1 j h)]
        exact h ▸ hτ₁_res
    have hτ_r2 : τ (shiftSum w₁ (compileTerm a b s₂).2.1) = (FreeMonoid.of a) ^ (s₂.eval x) := by
      cases h : (compileTerm a b s₂).2.1 with
      | inl i =>
        rw [h] at hτ₂_res
        dsimp only [shiftSum, τ]
        rw [hτ₁_inl, ← hτ₂_inl i, hτ₂_res]
      | inr j =>
        rw [hτ_sh j ((compileTerm_vars_lt a b s₂).1 j h)]
        exact h ▸ hτ₂_res
    have hτ_u : τ (.inr n) = uVal := by simp [τ, show ¬ n < w₁ by omega]
    have hτ_w : τ (.inr (n + 1)) = wVal := by
      simp [τ, show ¬ n + 1 < w₁ by omega, show ¬ n + 1 < n by omega]
    have hτ_r : τ (.inr (n + 2)) = rVal := by
      simp [τ, show ¬ n + 2 < w₁ by omega, show ¬ n + 2 < n by omega]
    have hτ_sh_all : ∀ u : FreeMonoid (α ⊕ (ℕ ⊕ ℕ)),
        (∀ z ∈ u.toList, ∀ j, z = .inr (.inr j) → j < w₂) →
        word2Eval τ (shiftWord2 w₁ u) = word2Eval τ₂' u := by
      intro u hu
      rw [word2Eval_shiftWord2]
      refine word2Eval_congr _ _ w₂ u (fun i ↦ by simp [shiftSum, hτ_inl, hτ₂_inl]) hτ_sh hu
    refine ⟨τ, hτ_inl, fun j hj ↦ ?_, hτ_r, ?_, ?_⟩
    · dsimp only [compileTerm] at hj
      simp [τ, show ¬ j < w₁ by omega, show ¬ j < n by omega,
        show j ≠ n by omega, show j ≠ n + 1 by omega, show j ≠ n + 2 by omega]
    · intro p hp
      dsimp only [compileTerm] at hp
      rcases List.mem_append.mp hp with hp12 | hp2
      · rcases List.mem_append.mp hp12 with hp_new | hp1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_new
          rcases hp_new with rfl | rfl | rfl
          · simp only [word2Eval, wVar, wConst, map_mul, FreeMonoid.lift_eval_of, Sum.elim_inr,
              Sum.elim_inl]
            rw [hτ_r]; dsimp only [rVal]
            exact (mul_of_eq_of_mul_iff a _).mpr ⟨_, rfl⟩
          · simp only [word2Eval, wVar, wConst, map_mul, FreeMonoid.lift_eval_of, Sum.elim_inr,
              Sum.elim_inl]
            rw [hτ_u]; dsimp only [uVal]
            rw [← pow_succ, ← pow_succ']
          · simp only [word2Eval, wVar, wConst, map_mul, FreeMonoid.lift_eval_of, Sum.elim_inr,
              Sum.elim_inl]
            rw [hτ_w, hτ_r1]; dsimp only [wVal]
            rw [← pow_succ, ← pow_succ']
        · have hv := (compileTerm_vars_lt a b s₁).2.1 p hp1
          rw [word2Eval_congr τ τ₁ w₁ p.1 (fun _ ↦ rfl) hτ_lt1 hv.1,
            word2Eval_congr τ τ₁ w₁ p.2 (fun _ ↦ rfl) hτ_lt1 hv.2]
          exact hτ₁_eqs p hp1
      · rcases List.mem_map.mp hp2 with ⟨p', hp', rfl⟩
        have hv := (compileTerm_vars_lt a b s₂).2.1 p' hp'
        rw [hτ_sh_all p'.1 hv.1, hτ_sh_all p'.2 hv.2]
        exact hτ₂_eqs p' hp'
    · intro q hq
      dsimp only [compileTerm] at hq
      rcases List.mem_append.mp hq with hq12 | hq2
      · rcases List.mem_append.mp hq12 with hq_new | hq1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_new
          rcases hq_new with rfl | rfl | rfl
          · simp only [word2Eval, wVar, FreeMonoid.lift_eval_of, Sum.elim_inr]
            rw [hτ_u, hτ_r2]; dsimp only [uVal]
            rw [← pow_one (FreeMonoid.of a), letterCount_of_pow_mul_of_left hab, mul_one,
              pow_one, letterCount_pow, letterCount_of_self, mul_one]
          · simp only [word2Eval, wVar, FreeMonoid.lift_eval_of, Sum.elim_inr]
            rw [hτ_w, hτ_u]; dsimp only [wVal, uVal]
            rw [letterCount_of_pow_mul_of_right hab, ← pow_one (FreeMonoid.of a),
              letterCount_of_pow_mul_of_right hab]
          · simp only [word2Eval, wVar, FreeMonoid.lift_eval_of, Sum.elim_inr]
            rw [hτ_w, hτ_r]; dsimp only [wVal, rVal]
            rw [letterCount_of_pow_mul_of_left hab, letterCount_pow, letterCount_of_self, mul_one,
              mul_comm]
        · have hv := (compileTerm_vars_lt a b s₁).2.2 q hq1
          rw [word2Eval_congr τ τ₁ w₁ q.2.1 (fun _ ↦ rfl) hτ_lt1 hv.1,
            word2Eval_congr τ τ₁ w₁ q.2.2 (fun _ ↦ rfl) hτ_lt1 hv.2]
          exact hτ₁_cnts q hq1
      · rcases List.mem_map.mp hq2 with ⟨q', hq', rfl⟩
        have hv := (compileTerm_vars_lt a b s₂).2.2 q' hq'
        rw [hτ_sh_all q'.2.1 hv.1, hτ_sh_all q'.2.2 hv.2]
        exact hτ₂_cnts q' hq'

end Compiler

section UndecidabilityAndSharpness

/-- **Büchi–Senger Undecidability Theorem (letter-count constraints)**: for every finite alphabet
`α` with at least two letters (`2 ≤ Nat.card α`), satisfiability of word equations with
equal-letter-count constraints over `FreeMonoid α` is undecidable (`¬ ComputablePred`). -/
public theorem not_computablePred_eqSystemSatisfiableCount {α : Type*} [Finite α] [Primcodable α]
    (hcard : 2 ≤ Nat.card α) : ¬ ComputablePred (EqSystemSatisfiableCount (α := α)) := by
  intro hcomp
  have hnot_sub : ¬ Subsingleton α := fun hsub ↦ by
    have := (Finite.card_le_one_iff_subsingleton (α := α)).mpr hsub
    omega
  obtain ⟨a, b, hab⟩ := not_subsingleton_iff_nontrivial.mp hnot_sub
  refine QFArithTerm.not_computablePred_exists_eval_eq ?_
  refine ComputablePred.computable_of_manyOneReducible
    ⟨compilePair a b, (primrec_compilePair a b).to_comp, fun p ↦ ?_⟩ hcomp
  constructor
  · rintro ⟨x, hx⟩
    let τ₀ : ℕ ⊕ ℕ → FreeMonoid α := Sum.elim (fun i ↦ (FreeMonoid.of a) ^ (x i)) (fun _ ↦ 1)
    obtain ⟨τ₁, hτ₁_inl, _, hτ₁_res, hτ₁_eqs, hτ₁_cnts⟩ :=
      compileTerm_complete hab p.1 x τ₀ fun _ ↦ rfl
    obtain ⟨τ₂', hτ₂_inl, _, hτ₂_res, hτ₂_eqs, hτ₂_cnts⟩ :=
      compileTerm_complete hab p.2 x (τ₁ ∘ shiftSum (compileTerm a b p.1).1) hτ₁_inl
    let w₁ := (compileTerm a b p.1).1
    let τ : ℕ ⊕ ℕ → FreeMonoid α
      | .inl i => τ₁ (.inl i)
      | .inr j => if j < w₁ then τ₁ (.inr j) else τ₂' (.inr (j - w₁))
    let σ : ℕ → FreeMonoid α := fun v ↦
      if v % 2 = 0 then τ (.inl (v / 2)) else τ (.inr (v / 2))
    have hστ : σ ∘ embedSum = τ := by
      ext y; cases y with
      | inl i => simp [σ, embedSum]
      | inr j => simp [σ, embedSum, show (2 * j + 1) / 2 = j by omega]
    have hτ_lt1 : ∀ j < w₁, τ (.inr j) = τ₁ (.inr j) := fun j hj ↦ by simp [τ, hj]
    have hτ_sh : ∀ j < (compileTerm a b p.2).1, τ (shiftSum w₁ (.inr j)) = τ₂' (.inr j) := by
      intro j hj
      simp only [shiftSum, τ, show ¬ (w₁ + j < w₁) by omega, ↓reduceIte]
      simp
    have hτ_sh_all : ∀ u : FreeMonoid (α ⊕ (ℕ ⊕ ℕ)),
        (∀ z ∈ u.toList, ∀ j, z = .inr (.inr j) → j < (compileTerm a b p.2).1) →
        word2Eval τ (shiftWord2 w₁ u) = word2Eval τ₂' u := by
      intro u hu
      rw [word2Eval_shiftWord2]
      exact word2Eval_congr _ _ _ u (fun i ↦ by simp [shiftSum, τ, hτ₁_inl, hτ₂_inl]) hτ_sh hu
    have hτ_r1 : τ (compileTerm a b p.1).2.1 = (FreeMonoid.of a) ^ (p.1.eval x) := by
      cases h : (compileTerm a b p.1).2.1 with
      | inl i => rw [h] at hτ₁_res; exact hτ₁_res
      | inr j =>
        rw [hτ_lt1 j ((compileTerm_vars_lt a b p.1).1 j h)]
        exact h ▸ hτ₁_res
    have hτ_r2 : τ (shiftSum w₁ (compileTerm a b p.2).2.1) = (FreeMonoid.of a) ^ (p.2.eval x) := by
      cases h : (compileTerm a b p.2).2.1 with
      | inl i =>
        rw [h] at hτ₂_res
        dsimp only [shiftSum, τ]
        rw [hτ₁_inl, ← hτ₂_inl i, hτ₂_res]
      | inr j =>
        rw [hτ_sh j ((compileTerm_vars_lt a b p.2).1 j h)]
        exact h ▸ hτ₂_res
    refine ⟨σ, fun eq heq ↦ ?_, fun cnt hcnt ↦ ?_⟩
    · rcases List.mem_map.mp heq with ⟨q, hq, rfl⟩
      rw [wordEval_embedWord2, wordEval_embedWord2, hστ]
      rcases List.mem_cons.mp hq with rfl | hq12
      · simp only [word2Eval, wVar, FreeMonoid.lift_eval_of, Sum.elim_inr]
        rw [hτ_r1, hτ_r2, hx]
      · rcases List.mem_append.mp hq12 with hq1 | hq2
        · have hv := (compileTerm_vars_lt a b p.1).2.1 q hq1
          rw [word2Eval_congr τ τ₁ w₁ q.1 (fun _ ↦ rfl) hτ_lt1 hv.1,
            word2Eval_congr τ τ₁ w₁ q.2 (fun _ ↦ rfl) hτ_lt1 hv.2]
          exact hτ₁_eqs q hq1
        · rcases List.mem_map.mp hq2 with ⟨q', hq', rfl⟩
          have hv := (compileTerm_vars_lt a b p.2).2.1 q' hq'
          rw [hτ_sh_all q'.1 hv.1, hτ_sh_all q'.2 hv.2]
          exact hτ₂_eqs q' hq'
    · rcases List.mem_map.mp hcnt with ⟨q, hq, rfl⟩
      rw [wordEval_embedWord2, wordEval_embedWord2, hστ]
      rcases List.mem_append.mp hq with hq1 | hq2
      · have hv := (compileTerm_vars_lt a b p.1).2.2 q hq1
        rw [word2Eval_congr τ τ₁ w₁ q.2.1 (fun _ ↦ rfl) hτ_lt1 hv.1,
          word2Eval_congr τ τ₁ w₁ q.2.2 (fun _ ↦ rfl) hτ_lt1 hv.2]
        exact hτ₁_cnts q hq1
      · rcases List.mem_map.mp hq2 with ⟨q', hq', rfl⟩
        have hv := (compileTerm_vars_lt a b p.2).2.2 q' hq'
        rw [hτ_sh_all q'.2.1 hv.1, hτ_sh_all q'.2.2 hv.2]
        exact hτ₂_cnts q' hq'
  · rintro ⟨σ, heqs, hcnts⟩
    let τ : ℕ ⊕ ℕ → FreeMonoid α := σ ∘ embedSum
    let x : ℕ → ℕ := fun i ↦ letterCount a (τ (.inl i))
    refine ⟨x, ?_⟩
    have heqs1 : ∀ q ∈ (compileTerm a b p.1).2.2.1, word2Eval τ q.1 = word2Eval τ q.2 := by
      intro q hq
      rw [← wordEval_embedWord2, ← wordEval_embedWord2]
      exact heqs _ (List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ hq), rfl⟩)
    have hcnts1 : ∀ q ∈ (compileTerm a b p.1).2.2.2,
        letterCount q.1 (word2Eval τ q.2.1) = letterCount q.1 (word2Eval τ q.2.2) := by
      intro q hq
      rw [← wordEval_embedWord2, ← wordEval_embedWord2]
      exact hcnts _ (List.mem_map.mpr ⟨_, List.mem_append_left _ hq, rfl⟩)
    have heqs2 : ∀ q ∈ (compileTerm a b p.2).2.2.1,
        word2Eval (τ ∘ shiftSum (compileTerm a b p.1).1) q.1 =
          word2Eval (τ ∘ shiftSum (compileTerm a b p.1).1) q.2 := by
      intro q hq
      rw [← word2Eval_shiftWord2, ← word2Eval_shiftWord2, ← wordEval_embedWord2,
        ← wordEval_embedWord2]
      exact heqs _ (List.mem_map.mpr ⟨_, List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)), rfl⟩)
    have hcnts2 : ∀ q ∈ (compileTerm a b p.2).2.2.2,
        letterCount q.1 (word2Eval (τ ∘ shiftSum (compileTerm a b p.1).1) q.2.1) =
          letterCount q.1 (word2Eval (τ ∘ shiftSum (compileTerm a b p.1).1) q.2.2) := by
      intro q hq
      rw [← word2Eval_shiftWord2, ← word2Eval_shiftWord2, ← wordEval_embedWord2,
        ← wordEval_embedWord2]
      exact hcnts _ (List.mem_map.mpr ⟨_, List.mem_append_right _
        (List.mem_map.mpr ⟨q, hq, rfl⟩), rfl⟩)
    have hs1 := compileTerm_sound hab p.1 τ heqs1 hcnts1
    have hs2 := compileTerm_sound hab p.2 (τ ∘ shiftSum (compileTerm a b p.1).1) heqs2 hcnts2
    have htop : τ (compileTerm a b p.1).2.1 =
        τ (shiftSum (compileTerm a b p.1).1 (compileTerm a b p.2).2.1) := by
      have hmem := heqs _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)
      simpa [wordEval_embedWord2, word2Eval, wVar, τ] using hmem
    have hpow : (FreeMonoid.of a) ^ (p.1.eval x) = (FreeMonoid.of a) ^ (p.2.eval x) := by
      change τ (compileTerm a b p.1).2.1 =
        (τ ∘ shiftSum (compileTerm a b p.1).1) (compileTerm a b p.2).2.1 at htop
      rw [hs1, hs2] at htop
      exact htop
    simpa using congrArg (letterCount a) hpow

/-- **Büchi–Senger Undecidability Theorem (abelianization constraints)**: for every finite alphabet
`α` with at least two letters (`2 ≤ Nat.card α`), satisfiability of word equations with
abelianization constraints over `FreeMonoid α` is undecidable (`¬ ComputablePred`). -/
public theorem not_computablePred_eqSystemSatisfiableAb {α : Type*} [Finite α] [Primcodable α]
    (hcard : 2 ≤ Nat.card α) : ¬ ComputablePred (EqSystemSatisfiableAb (α := α)) :=
  fun h ↦ not_computablePred_eqSystemSatisfiableCount hcard
    (computablePred_eqSystemSatisfiableCount_of_ab h)

/-- Sharpness on the empty alphabet: word equations with letter-count constraints over an empty
alphabet are decidable (every system is satisfiable by `1`). -/
public theorem computablePred_eqSystemSatisfiableCount_of_isEmpty {α : Type*} [IsEmpty α]
    [Primcodable α] : ComputablePred (EqSystemSatisfiableCount (α := α)) :=
  ⟨fun _ ↦ isTrue ⟨fun _ ↦ 1, fun _ _ ↦ Subsingleton.elim _ _,
    fun q _ ↦ IsEmpty.elim' inferInstance q.1⟩, (Primrec.const true).to_comp⟩

/-- Sharpness on the empty alphabet: word equations with abelianization constraints over an empty
alphabet are decidable (every system is satisfiable by `1`). -/
public theorem computablePred_eqSystemSatisfiableAb_of_isEmpty {α : Type*} [IsEmpty α]
    [Primcodable α] : ComputablePred (EqSystemSatisfiableAb (α := α)) :=
  ⟨fun _ ↦ isTrue ⟨fun _ ↦ 1, fun _ _ ↦ Subsingleton.elim _ _,
    fun _ _ ↦ Subsingleton.elim _ _⟩, (Primrec.const true).to_comp⟩

private lemma toList_of_pow' {α : Type*} (a : α) (n : ℕ) :
    ((FreeMonoid.of a) ^ n).toList = List.replicate n a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', toList_mul, ih, toList_of, List.singleton_append, List.replicate_succ]

/-- Sharpness on `|α| ≤ 1`: `FreeMonoid α` is commutative whenever `Subsingleton α`. -/
public theorem mul_comm_of_subsingleton {α : Type*} [Subsingleton α] (u v : FreeMonoid α) :
    u * v = v * u := by
  by_cases h : Nonempty α
  · obtain ⟨a⟩ := h
    have hpow : ∀ w : FreeMonoid α, w = (FreeMonoid.of a) ^ w.toList.length := by
      intro w
      apply FreeMonoid.ext
      rw [toList_of_pow']
      exact List.eq_replicate_length.mpr fun x _ ↦ Subsingleton.elim x a
    rw [hpow u, hpow v, ← pow_add, ← pow_add, add_comm]
  · have : IsEmpty α := not_nonempty_iff.mp h
    exact Subsingleton.elim _ _

/-- Sharpness on `|α| ≤ 1`: abelianization is injective on `FreeMonoid α` whenever
`Subsingleton α`. -/
public theorem abelianize_injective_of_subsingleton {α : Type*} [Subsingleton α] :
    Function.Injective (abelianize (α := α)) := by
  intro u v huv
  have hperm := (abelianize_eq_iff_perm u v).mp huv
  by_cases h : Nonempty α
  · obtain ⟨a⟩ := h
    apply FreeMonoid.ext
    have hu : u.toList = List.replicate u.toList.length a :=
      List.eq_replicate_length.mpr fun x _ ↦ Subsingleton.elim x a
    have hv : v.toList = List.replicate v.toList.length a :=
      List.eq_replicate_length.mpr fun x _ ↦ Subsingleton.elim x a
    rw [hu, hv, hperm.length_eq]
  · have : IsEmpty α := not_nonempty_iff.mp h
    exact Subsingleton.elim _ _

end UndecidabilityAndSharpness

end FreeMonoid
