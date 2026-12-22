module

public import PaperLib.Computability.CountingComplexity.Oracle
public import PaperLib.Computability.CountingComplexity.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

import all PaperLib.Computability.Complexity.PolynomialTime.Defs
import all PaperLib.Computability.Complexity.PolynomialTime.Basic
import all PaperLib.Computability.CountingComplexity.Basic
import all PaperLib.Computability.CountingComplexity.Oracle

/-!
# Deterministic Query-Transcript Verification for Oracle Turing Machines

Establishes deterministic query-transcript verification for polynomial-time decision-oracle
multi-stack Turing machines (`Turing.BoolOracleFinTM2`). Every machine is normalized to an atomic
normal form executing at most one stack or oracle operation per step, and a fixed-width binary
transcript format packs the claimed output bit together with `Q(n)` fixed-width slots encoding
`(active, answer, boundedQuery)`. A deterministic polynomial-time verifier reconstructs the query
stream and simulates the atomic machine step-by-step against the transcript without oracle access.

## Main declarations

- **Fixed-width transcript layout**: `Computability.firstTrueIndex`,
  `Computability.transcriptSlotWidth`, `Computability.transcriptLength`,
  `Computability.encodeBoundedQuery`, `Computability.decodeBoundedQuery`,
  `Computability.encodeTranscriptSlot`, `Computability.encodeTranscript`,
  `Computability.extractTranscriptOut`, `Computability.extractTranscriptActive`,
  `Computability.extractTranscriptAns`, `Computability.extractTranscriptQuery`.
- **Polynomial-time extractors & verification**:
  `Computability.computableInPolyTime_extractTranscriptOut`,
  `Computability.computableInPolyTime_extractTranscriptActive`,
  `Computability.computableInPolyTime_extractTranscriptAns`,
  `Computability.computableInPolyTime_extractTranscriptQuery`,
  `Computability.exists_transcript_verifier`, `Computability.exists_bool_transcript_verifier`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/
public section
/-! ### Section 1: Atomic Normal Form and Halting Uniqueness (Shared Internal Infrastructure) -/
namespace Turing
open Computability StateTransition
private lemma evalsTo_some_unique {σ : Type*} {f : σ → Option σ} {a c₁ c₂ : σ}
    (h₁ : StateTransition.EvalsTo f a (some c₁)) (h₂ : StateTransition.EvalsTo f a (some c₂))
    (hc₁ : f c₁ = none) (hc₂ : f c₂ = none) : c₁ = c₂ := by
  have hnone : ∀ {s₁ s₂ : ℕ} {x₁ x₂ : σ}, s₁ < s₂ → (flip bind f)^[s₁] (some a) = some x₁ →
      (flip bind f)^[s₂] (some a) = some x₂ → f x₁ = none → False := fun {s₁ s₂ x₁ x₂} hlt e₁ e₂
        fx₁ ↦ by
    have hd : s₂ = (s₂ - s₁ - 1) + 1 + s₁ := by omega
    rw [hd, Function.iterate_add_apply, e₁, Function.iterate_add_apply, Function.iterate_one] at e₂
    change (flip bind f)^[s₂ - s₁ - 1] (f x₁) = some x₂ at e₂; rw [fx₁, iterate_bind_none] at e₂
    cases e₂
  rcases lt_trichotomy h₁.steps h₂.steps with hlt | heq | hgt
  · exact (hnone hlt h₁.evals_in_steps h₂.evals_in_steps hc₁).elim
  · exact Option.some.inj (h₁.evals_in_steps.symm.trans (heq ▸ h₂.evals_in_steps))
  · exact (hnone hgt h₂.evals_in_steps h₁.evals_in_steps hc₂).elim

private inductive AtomicInstr {K : Type} (Γ : K → Type) (Λ σ : Type) : Type
  | push (k : K) (f : σ → Γ k) (next : Λ) | peek (k : K) (f : σ → Option (Γ k) → σ) (next : Λ)
  | pop (k : K) (f : σ → Option (Γ k) → σ) (next : Λ) | load (a : σ → σ) (next : Λ)
  | branch (c : σ → Bool) (next₁ next₂ : Λ) | goto (l : σ → Λ) | halt
  | query (f : σ → Bool → σ) (next : Λ)
private def AtomicInstr.mapLabel {K : Type} {Γ : K → Type} {Λ Λ' σ : Type} (g : Λ → Λ') :
    AtomicInstr Γ Λ σ → AtomicInstr Γ Λ' σ
  | .push k f n => .push k f (g n) | .peek k f n => .peek k f (g n)
  | .pop k f n => .pop k f (g n) | .load a n => .load a (g n)
  | .branch c n₁ n₂ => .branch c (g n₁) (g n₂) | .goto l => .goto (g ∘ l)
  | .halt => .halt | .query f n => .query f (g n)
private def AtomicInstr.toOracleStmt {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    AtomicInstr Γ Λ σ → OracleTM2.Stmt Γ Λ σ kq
  | .push k f n => .push k f (.goto fun _ ↦ n) | .peek k f n => .peek k f (.goto fun _ ↦ n)
  | .pop k f n => .pop k f (.goto fun _ ↦ n) | .load a n => .load a (.goto fun _ ↦ n)
  | .branch c n₁ n₂ => .branch c (.goto fun _ ↦ n₁) (.goto fun _ ↦ n₂)
  | .goto l => .goto l | .halt => .halt | .query f n => .query f (.goto fun _ ↦ n)
private def SubNode {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    OracleTM2.Stmt Γ Λ σ kq → Type
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q | .query _ q => Option (SubNode q)
  | .branch _ q₁ q₂ => Option (SubNode q₁ ⊕ SubNode q₂) | .goto _ | .halt => Unit
@[instance_reducible]
private noncomputable def SubNode.instFintype {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    ∀ s : OracleTM2.Stmt Γ Λ σ kq, Fintype (SubNode s)
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q | .query _ q =>
    let _ := SubNode.instFintype q; inferInstanceAs (Fintype (Option (SubNode q)))
  | .branch _ q₁ q₂ => let _ := SubNode.instFintype q₁; let _ := SubNode.instFintype q₂
    inferInstanceAs (Fintype (Option (SubNode q₁ ⊕ SubNode q₂)))
  | .goto _ | .halt => inferInstanceAs (Fintype Unit)
private def SubNode.root {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    ∀ s : OracleTM2.Stmt Γ Λ σ kq, SubNode s
  | .push _ _ _ | .peek _ _ _ | .pop _ _ _ | .load _ _ | .query _ _ | .branch _ _ _ => none
  | .goto _ | .halt => ()
private def OracleTM2.Stmt.depth {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    OracleTM2.Stmt Γ Λ σ kq → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q | .query _ q => q.depth + 1
  | .branch _ q₁ q₂ => max q₁.depth q₂.depth + 1 | .goto _ | .halt => 1
private def SubNode.action {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    ∀ {s : OracleTM2.Stmt Γ Λ σ kq}, SubNode s → AtomicInstr Γ (Λ ⊕ SubNode s) σ
  | .push k f q, none => .push k f (.inr (some (SubNode.root q)))
  | .peek k f q, none => .peek k f (.inr (some (SubNode.root q)))
  | .pop k f q, none => .pop k f (.inr (some (SubNode.root q)))
  | .load a q, none => .load a (.inr (some (SubNode.root q)))
  | .query f q, none => .query f (.inr (some (SubNode.root q)))
  | .push _ _ _, some p | .peek _ _ _, some p | .pop _ _ _, some p
  | .load _ _, some p | .query _ _, some p => p.action.mapLabel (Sum.map id some)
  | .branch c q₁ q₂, none =>
    .branch c (.inr (some (.inl (SubNode.root q₁)))) (.inr (some (.inr (SubNode.root q₂))))
  | .branch _ _ _, some (.inl p) => p.action.mapLabel (Sum.map id (some ∘ Sum.inl))
  | .branch _ _ _, some (.inr p) => p.action.mapLabel (Sum.map id (some ∘ Sum.inr))
  | .goto l, () => .goto (fun v ↦ .inl (l v)) | .halt, () => .halt
private structure AtomicOracleTM (O : List Bool → Bool) {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β)
    extends BoolOracleTM2ComputableInPolyTime O ea eb f where
  prog : tm.Λ → AtomicInstr tm.Γ tm.Λ tm.σ
  hm : ∀ l, tm.m l = (prog l).toOracleStmt
private lemma AtomicOracleTM.stepPushBound_le_one {O : List Bool → Bool} {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (A : AtomicOracleTM O ea eb f) :
    A.tm.stepPushBound ≤ 1 := by
  let _ := A.tm.ΛFin; rw [BoolOracleFinTM2.stepPushBound_def]
  exact Finset.sup_le fun l _ ↦ by
    rw [A.hm l]; cases A.prog l <;> simp [AtomicInstr.toOracleStmt]
private noncomputable def BoolOracleTM2ComputableInPolyTime.toAtomic {O : List Bool → Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : BoolOracleTM2ComputableInPolyTime O ea eb f) : AtomicOracleTM O ea eb f := by
  let _ := h.tm.KDecidableEq; let _ := h.tm.KFin; let _ := h.tm.ΛFin
  let _ := h.tm.σFin; let _ := h.tm.Γk₀Fin
  let _ : ∀ l : h.tm.Λ, Fintype (SubNode (h.tm.m l)) := fun l ↦ SubNode.instFintype (h.tm.m l)
  let Λ' := Σ l : h.tm.Λ, SubNode (h.tm.m l); let rootΛ : h.tm.Λ → Λ' := fun l ↦ ⟨l, .root _⟩
  let prog : Λ' → AtomicInstr h.tm.Γ Λ' h.tm.σ := fun ⟨l, p⟩ ↦
    p.action.mapLabel (Sum.elim rootΛ (fun q ↦ ⟨l, q⟩))
  let m' : Λ' → OracleTM2.Stmt h.tm.Γ Λ' h.tm.σ h.tm.kq := fun u ↦ (prog u).toOracleStmt
  let D : ℕ := Finset.univ.sup fun l : h.tm.Λ ↦ (h.tm.m l).depth
  let liftCfg : h.tm.Cfg → TM2.Cfg h.tm.Γ Λ' h.tm.σ := fun c ↦ ⟨c.l.map rootΛ, c.var, c.stk⟩
  have hmc : ∀ {A B C : Type} (g₁ : A → B) (g₂ : B → C) (a : AtomicInstr h.tm.Γ A h.tm.σ),
      (a.mapLabel g₁).mapLabel g₂ = a.mapLabel (g₂ ∘ g₁) := fun _ _ a ↦ by cases a <;> rfl
  have hstmt : ∀ (s : OracleTM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ h.tm.kq) (e : SubNode s → Λ'),
      (∀ p : SubNode s, prog (e p) = p.action.mapLabel (Sum.elim rootΛ e)) →
      ∀ v S, ∃ t ≤ s.depth, (flip bind (OracleTM2.step O h.tm.queryAlpha m'))^[t]
        (some ⟨some (e (SubNode.root s)), v, S⟩) =
          some (liftCfg (OracleTM2.stepAux O h.tm.queryAlpha s v S)) := by
    intro s; induction s with
    | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih | query _ _ ih =>
      intro e he v S
      refine exists_iterate_step (by
        change some (OracleTM2.stepAux O h.tm.queryAlpha (prog (e none)).toOracleStmt v S) = _
        rw [he none]; rfl) (ih (fun p ↦ e (some p)) (fun p ↦ by
        rw [he (some p), SubNode.action, hmc]; congr 1; funext x; cases x <;> rfl) _ _)
    | branch c q₁ q₂ ih₁ ih₂ =>
      intro e he v S; cases hcv : c v
      · have hst : OracleTM2.step O h.tm.queryAlpha m' ⟨some (e none), v, S⟩ =
            some ⟨some (e (some (.inr (SubNode.root q₂)))), v, S⟩ := by
          change some (OracleTM2.stepAux O h.tm.queryAlpha (prog (e none)).toOracleStmt v S) = _
          rw [he none]; simp [SubNode.action, AtomicInstr.mapLabel, AtomicInstr.toOracleStmt,
            hcv, Sum.elim]
        rcases exists_iterate_step hst (ih₂ (fun p ↦ e (some (.inr p))) (fun p ↦ by
          rw [he (some (.inr p)), SubNode.action, hmc]; congr 1; funext x; cases x <;> rfl) v S)
          with ⟨t, ht, hev⟩
        exact ⟨t, ht.trans (Nat.add_le_add_right (le_max_right _ _) 1),
          by simpa [SubNode.root, hcv] using hev⟩
      · have hst : OracleTM2.step O h.tm.queryAlpha m' ⟨some (e none), v, S⟩ =
            some ⟨some (e (some (.inl (SubNode.root q₁)))), v, S⟩ := by
          change some (OracleTM2.stepAux O h.tm.queryAlpha (prog (e none)).toOracleStmt v S) = _
          rw [he none]; simp [SubNode.action, AtomicInstr.mapLabel, AtomicInstr.toOracleStmt,
            hcv, Sum.elim]
        rcases exists_iterate_step hst (ih₁ (fun p ↦ e (some (.inl p))) (fun p ↦ by
          rw [he (some (.inl p)), SubNode.action, hmc]; congr 1; funext x; cases x <;> rfl) v S)
          with ⟨t, ht, hev⟩
        exact ⟨t, ht.trans (Nat.add_le_add_right (le_max_left _ _) 1),
          by simpa [SubNode.root, hcv] using hev⟩
    | goto l | halt =>
      intro e he v S; exact exists_iterate_step (by
        change some (OracleTM2.stepAux O h.tm.queryAlpha (prog (e ())).toOracleStmt v S) = _
        rw [he ()]; rfl) ⟨0, Nat.zero_le _, rfl⟩
  have hiter : ∀ (t : ℕ) {c c' : h.tm.Cfg}, (flip bind (h.tm.step O))^[t] (some c) = some c' →
      ∃ s ≤ t * D, (flip bind (OracleTM2.step O h.tm.queryAlpha m'))^[s] (some (liftCfg c)) =
        some (liftCfg c') := fun t ↦ by
    induction t with
    | zero => intro _ _ hc; obtain rfl := Option.some.inj hc; exact ⟨0, Nat.zero_le _, rfl⟩
    | succ t ih =>
      rintro ⟨_ | l, v, S⟩ c' hc
      · rw [Function.iterate_succ_apply] at hc
        change (flip bind (h.tm.step O))^[t] none = some c' at hc; rw [iterate_bind_none] at hc
        cases hc
      · rw [iterate_bind_some_step (h.tm.step O) t rfl] at hc
        rcases hstmt (h.tm.m l) (fun p ↦ ⟨l, p⟩) (fun _ ↦ rfl) v S with ⟨s₁, hs₁, h₁⟩
        rcases ih hc with ⟨s₂, hs₂, h₂⟩
        have hD := Finset.le_sup (f := fun l' : h.tm.Λ ↦ (h.tm.m l').depth) (Finset.mem_univ l)
        rcases exists_iterate_trans ⟨s₁, hs₁.trans hD, h₁⟩ ⟨s₂, hs₂, h₂⟩ with ⟨s, hs, hev⟩
        exact ⟨s, hs.trans (by rw [Nat.succ_mul]; omega), hev⟩
  refine
    { tm :=
        { K := h.tm.K, k₀ := h.tm.k₀, k₁ := h.tm.k₁, kq := h.tm.kq, Γ := h.tm.Γ,
          queryAlpha := h.tm.queryAlpha, Λ := Λ', main := rootΛ h.tm.main, σ := h.tm.σ,
          initialState := h.tm.initialState, m := m' }
      inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet
      time := Polynomial.C D * h.time, prog := prog, hm := fun _ ↦ rfl, outputsFun := fun a ↦ ?_ }
  have hout := h.outputsFun a; have hr := hiter hout.steps hout.evals_in_steps
  exact ⟨⟨Classical.choose hr, (Classical.choose_spec hr).2⟩, (Classical.choose_spec hr).1.trans (by
    simp only [Polynomial.eval_mul, Polynomial.eval_C]; rw [mul_comm D]
    exact Nat.mul_le_mul_right D hout.steps_le_m)⟩
end Turing

/-! ### Section 2: Fixed-Width Query-Transcript Layout and Polynomial-Time Extractors -/
namespace Computability
open Turing StateTransition
/-- Index of the first `true` bit in a Boolean list (defaulting to `s.length` if none occurs). -/
@[expose] def firstTrueIndex : List Bool → ℕ
  | [] => 0 | true :: _ => 0 | false :: xs => firstTrueIndex xs + 1
lemma firstTrueIndex_def (s : List Bool) : firstTrueIndex s =
    match s with | [] => 0 | true :: _ => 0 | false :: xs => firstTrueIndex xs + 1 := by
  rcases s with _ | ⟨_ | _, xs⟩ <;> rfl
@[simp] private lemma firstTrueIndex_replicate_false_cons_true (k : ℕ) (u : List Bool) :
    firstTrueIndex (List.replicate k false ++ true :: u) = k := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, firstTrueIndex, ih]
private lemma firstTrueIndex_eq_firstTrueIdx (s : List Bool) :
    firstTrueIndex s = firstTrueIdx s := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · have h0 : (List.range 1).all (fun j ↦ !((false :: bs).getD j false)) = true := by
        simp [List.range_one]
      have hsucc : ∀ i, (List.range (i + 1 + 1)).all (fun j ↦ !((false :: bs).getD j false)) =
          (List.range (i + 1)).all (fun j ↦ !(bs.getD j false)) := fun i ↦ by
        rw [List.range_succ_eq_map, List.all_cons, List.all_map]; simp [Function.comp_def]
      unfold firstTrueIdx; rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, h0]
      simp only [ite_true, List.length_cons, List.filter_map, List.length_map,
        firstTrueIndex, ih, firstTrueIdx, Function.comp_def, hsucc]
    · unfold firstTrueIdx; rw [firstTrueIndex, List.filter_eq_nil_iff.mpr]; · rfl
      · intro i _ hall; simp only [List.all_eq_true, Bool.not_eq_true'] at hall
        have := hall 0 (by simp [List.mem_range]); simp at this
/-- Bit-width of a single query-transcript slot (`active`, `answer`, and `L + 1` self-delimiting
query bits). -/
@[expose] def transcriptSlotWidth (L : ℕ) : ℕ := L + 3
lemma transcriptSlotWidth_def (L : ℕ) : transcriptSlotWidth L = L + 3 := rfl
/-- Total bit-length of a fixed-width query transcript with `Q` slots of query bound `L`. -/
@[expose] def transcriptLength (Q L : ℕ) : ℕ := 1 + Q * transcriptSlotWidth L
lemma transcriptLength_def (Q L : ℕ) : transcriptLength Q L = 1 + Q * transcriptSlotWidth L := rfl
/-- Fixed-width (`L + 1` bits) self-delimiting encoding of a bitstring `q` of length `≤ L`. -/
@[expose] def encodeBoundedQuery (L : ℕ) (q : List Bool) : List Bool :=
  List.replicate (L - q.length) false ++ true :: q
lemma encodeBoundedQuery_def (L : ℕ) (q : List Bool) :
    encodeBoundedQuery L q = List.replicate (L - q.length) false ++ true :: q := rfl
/-- Decodes a self-delimiting bounded query bitstring by stripping leading `false` bits and the
delimiter `true`. -/
@[expose] def decodeBoundedQuery (s : List Bool) : List Bool :=
  (s.drop (firstTrueIndex s + 1)).take s.length
lemma decodeBoundedQuery_def (s : List Bool) :
    decodeBoundedQuery s = (s.drop (firstTrueIndex s + 1)).take s.length := rfl
@[simp] lemma length_encodeBoundedQuery {L : ℕ} {q : List Bool} (hq : q.length ≤ L) :
    (encodeBoundedQuery L q).length = L + 1 := by
  simp only [encodeBoundedQuery, List.length_append, List.length_replicate, List.length_cons]; omega
@[simp] lemma decodeBoundedQuery_encodeBoundedQuery (L : ℕ) (q : List Bool) :
    decodeBoundedQuery (encodeBoundedQuery L q) = q := by
  simp only [decodeBoundedQuery, encodeBoundedQuery, firstTrueIndex_replicate_false_cons_true]
  have hd : (List.replicate (L - q.length) false ++ true :: q).drop (L - q.length + 1) = q := by
    rw [List.drop_append, List.length_replicate,
      show L - q.length + 1 - (L - q.length) = 1 by omega, List.drop_eq_nil_of_le (by simp)]; rfl
  rw [hd, List.take_of_length_le (by simp; omega)]
lemma length_decodeBoundedQuery_le_pred (s : List Bool) :
    (decodeBoundedQuery s).length ≤ s.length - 1 := by
  cases s with
  | nil => simp [decodeBoundedQuery]
  | cons b bs =>
    simp only [decodeBoundedQuery, List.length_cons, Nat.add_sub_cancel, List.length_take,
      List.length_drop, Nat.add_sub_add_right]
    exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)
/-- Fixed-width encoding of a single transcript slot `(active, ans, q)`. -/
@[expose] def encodeTranscriptSlot (L : ℕ) (active ans : Bool) (q : List Bool) : List Bool :=
  active :: ans :: encodeBoundedQuery L q
lemma encodeTranscriptSlot_def (L : ℕ) (active ans : Bool) (q : List Bool) :
    encodeTranscriptSlot L active ans q = active :: ans :: encodeBoundedQuery L q := rfl
@[simp] lemma length_encodeTranscriptSlot {L : ℕ} {active ans : Bool} {q : List Bool}
    (hq : q.length ≤ L) : (encodeTranscriptSlot L active ans q).length = transcriptSlotWidth L := by
  simp only [encodeTranscriptSlot, transcriptSlotWidth, List.length_cons,
    length_encodeBoundedQuery hq]
/-- Fixed-width encoding of a full query transcript with claimed output `out`, active query-answer
records `recs`, and inactive padding answer `padAns`. -/
@[expose] def encodeTranscript (Q L : ℕ) (out : Bool) (recs : List (Bool × List Bool))
    (padAns : Bool) : List Bool :=
  out :: (List.range Q).flatMap fun j ↦ match recs[j]? with
    | some (ans, q) => encodeTranscriptSlot L true ans q
    | none => encodeTranscriptSlot L false padAns []
lemma encodeTranscript_def (Q L : ℕ) (out : Bool) (recs : List (Bool × List Bool)) (padAns : Bool) :
    encodeTranscript Q L out recs padAns = out :: (List.range Q).flatMap fun j ↦ match recs[j]? with
      | some (ans, q) => encodeTranscriptSlot L true ans q
      | none => encodeTranscriptSlot L false padAns [] := rfl
/-- Extracts the claimed Boolean output from bit `0` of a transcript `t`. -/
@[expose] def extractTranscriptOut (t : List Bool) : Bool := t.getD 0 false
lemma extractTranscriptOut_def (t : List Bool) : extractTranscriptOut t = t.getD 0 false := rfl
/-- Extracts the active flag of slot `j` in a transcript `t` of query bound `L`. -/
@[expose] def extractTranscriptActive (L : ℕ) (t : List Bool) (j : ℕ) : Bool :=
  t.getD (1 + j * transcriptSlotWidth L) false
lemma extractTranscriptActive_def (L : ℕ) (t : List Bool) (j : ℕ) :
    extractTranscriptActive L t j = t.getD (1 + j * transcriptSlotWidth L) false := rfl
/-- Extracts the claimed oracle answer bit of slot `j` in a transcript `t` of query bound `L`. -/
@[expose] def extractTranscriptAns (L : ℕ) (t : List Bool) (j : ℕ) : Bool :=
  t.getD (1 + j * transcriptSlotWidth L + 1) false
lemma extractTranscriptAns_def (L : ℕ) (t : List Bool) (j : ℕ) :
    extractTranscriptAns L t j = t.getD (1 + j * transcriptSlotWidth L + 1) false := rfl
/-- Extracts the decoded query bitstring of slot `j` in a transcript `t` of query bound `L`. -/
@[expose] def extractTranscriptQuery (L : ℕ) (t : List Bool) (j : ℕ) : List Bool :=
  decodeBoundedQuery ((t.drop (1 + j * transcriptSlotWidth L + 2)).take (L + 1))
lemma extractTranscriptQuery_def (L : ℕ) (t : List Bool) (j : ℕ) :
    extractTranscriptQuery L t j =
      decodeBoundedQuery ((t.drop (1 + j * transcriptSlotWidth L + 2)).take (L + 1)) := rfl

lemma length_extractTranscriptQuery_le (L : ℕ) (t : List Bool) (j : ℕ) :
    (extractTranscriptQuery L t j).length ≤ L := by
  have h1 := length_decodeBoundedQuery_le_pred
    ((t.drop (1 + j * transcriptSlotWidth L + 2)).take (L + 1))
  have h2 := List.length_take_le (L + 1) (t.drop (1 + j * transcriptSlotWidth L + 2))
  simp only [extractTranscriptQuery] at *; omega
private lemma flatMap_range_fixedWidth_length {α : Type*} (Q W : ℕ) (f : ℕ → List α)
    (hf : ∀ j < Q, (f j).length = W) : ((List.range Q).flatMap f).length = Q * W := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, ih (fun j hj ↦ hf j (by omega)), hf Q (by omega), Nat.succ_mul]
private lemma flatMap_range_fixedWidth_drop_take {α : Type*} (Q W : ℕ) (f : ℕ → List α)
    (hf : ∀ j < Q, (f j).length = W) {j : ℕ} (hj : j < Q) :
    (((List.range Q).flatMap f).drop (j * W)).take W = f j := by
  have hsplit : List.range Q = List.range j ++ j :: (List.range (Q - j - 1)).map (j + 1 + ·) := by
    conv_lhs => rw [show Q = j + (1 + (Q - j - 1)) by omega, List.range_add, List.range_add]
    simp [List.range_one, Nat.add_assoc]
  rw [hsplit, List.flatMap_append, List.flatMap_cons, ← flatMap_range_fixedWidth_length j W f
    (fun i hi ↦ hf i (by omega)), List.drop_append, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le (le_refl _), List.nil_append, List.take_append, hf j hj,
    Nat.sub_self, List.take_zero, List.append_nil, List.take_of_length_le (hf j hj).le]
lemma length_encodeTranscript {Q L : ℕ} {out : Bool} {recs : List (Bool × List Bool)}
    {padAns : Bool} (hq : ∀ r ∈ recs, r.2.length ≤ L) :
    (encodeTranscript Q L out recs padAns).length = transcriptLength Q L := by
  let f : ℕ → List Bool := fun j ↦ match recs[j]? with
    | some (ans, q) => encodeTranscriptSlot L true ans q
    | none => encodeTranscriptSlot L false padAns []
  have hlen := flatMap_range_fixedWidth_length Q (transcriptSlotWidth L) f fun j _ ↦ by
    cases hj : recs[j]? with
    | none => simp [f, hj]
    | some r => simpa [f, hj] using length_encodeTranscriptSlot (hq r (List.mem_of_getElem? hj))
  change ((List.range Q).flatMap f).length + 1 = 1 + Q * transcriptSlotWidth L; omega
@[simp] lemma extractTranscriptOut_encodeTranscript (Q L : ℕ) (out : Bool)
    (recs : List (Bool × List Bool)) (padAns : Bool) :
    extractTranscriptOut (encodeTranscript Q L out recs padAns) = out := rfl
private lemma encodeTranscript_slot_extract {Q L : ℕ} {out : Bool}
    {recs : List (Bool × List Bool)} {padAns : Bool} (hq : ∀ r ∈ recs, r.2.length ≤ L)
    {j : ℕ} (hj : j < Q) :
    let t := encodeTranscript Q L out recs padAns
    let slot := match recs[j]? with
      | some (ans, q) => encodeTranscriptSlot L true ans q
      | none => encodeTranscriptSlot L false padAns []
    extractTranscriptActive L t j = slot.getD 0 false ∧
    extractTranscriptAns L t j = slot.getD 1 false ∧
    extractTranscriptQuery L t j = decodeBoundedQuery ((slot.drop 2).take (L + 1)) := by
  intro t slot
  let f : ℕ → List Bool := fun i ↦ match recs[i]? with
    | some (ans, q) => encodeTranscriptSlot L true ans q
    | none => encodeTranscriptSlot L false padAns []
  have hdt := flatMap_range_fixedWidth_drop_take Q (transcriptSlotWidth L) f (fun i _ ↦ by
    cases hi : recs[i]? with
    | none => simp [f, hi]
    | some r => simpa [f, hi] using length_encodeTranscriptSlot (hq r (List.mem_of_getElem? hi))) hj
  have hget : ∀ k < transcriptSlotWidth L,
      ((List.range Q).flatMap f).getD (j * transcriptSlotWidth L + k) false = slot.getD k false :=
    fun k hk ↦ by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]
        using congrArg (fun l ↦ l.getD k false) hdt
  refine ⟨?_, ?_, ?_⟩
  · change (out :: (List.range Q).flatMap f).getD (1 + j * transcriptSlotWidth L) false = _
    rw [show 1 + j * transcriptSlotWidth L = (j * transcriptSlotWidth L + 0) + 1 by omega,
      List.getD_cons_succ]; exact hget 0 (by simp [transcriptSlotWidth])
  · change (out :: (List.range Q).flatMap f).getD (1 + j * transcriptSlotWidth L + 1) false = _
    rw [show 1 + j * transcriptSlotWidth L + 1 = (j * transcriptSlotWidth L + 1) + 1 by omega,
      List.getD_cons_succ]; exact hget 1 (by simp [transcriptSlotWidth])
  · have hdrop : (t.drop (1 + j * transcriptSlotWidth L + 2)).take (L + 1) =
        ((slot.drop 2).take (L + 1)) := by
      have hsub : (out :: (List.range Q).flatMap f).drop (1 + j * transcriptSlotWidth L + 2) =
          (((List.range Q).flatMap f).drop (j * transcriptSlotWidth L)).drop 2 := by
        rw [show 1 + j * transcriptSlotWidth L + 2 = (j * transcriptSlotWidth L + 2) + 1 by omega,
          List.drop_succ_cons, List.drop_drop, Nat.add_comm]
      have htake : ((((List.range Q).flatMap f).drop (j * transcriptSlotWidth L)).drop 2).take
          (L + 1) = (((((List.range Q).flatMap f).drop (j * transcriptSlotWidth L)).take
          (transcriptSlotWidth L)).drop 2).take (L + 1) := by
        rw [List.drop_take, show transcriptSlotWidth L - 2 = L + 1 by simp [transcriptSlotWidth],
          List.take_take, Nat.min_self]
      rw [show t = out :: (List.range Q).flatMap f from rfl, hsub, htake, hdt]
    simp only [extractTranscriptQuery, hdrop]
lemma extractTranscriptActive_encodeTranscript {Q L : ℕ} {out : Bool}
    {recs : List (Bool × List Bool)} {padAns : Bool} (hq : ∀ r ∈ recs, r.2.length ≤ L)
    {j : ℕ} (hj : j < Q) :
    extractTranscriptActive L (encodeTranscript Q L out recs padAns) j = (recs[j]?).isSome := by
  have h := (encodeTranscript_slot_extract (out := out) (padAns := padAns) hq hj).1
  cases hget : recs[j]? <;> simpa [hget, encodeTranscriptSlot] using h
lemma extractTranscriptAns_encodeTranscript {Q L : ℕ} {out : Bool}
    {recs : List (Bool × List Bool)} {padAns : Bool} (hq : ∀ r ∈ recs, r.2.length ≤ L)
    {j : ℕ} (hj : j < Q) :
    extractTranscriptAns L (encodeTranscript Q L out recs padAns) j =
      match recs[j]? with | some (ans, _) => ans | none => padAns := by
  have h := (encodeTranscript_slot_extract (out := out) (padAns := padAns) hq hj).2.1
  cases hget : recs[j]? <;> simpa [hget, encodeTranscriptSlot] using h
lemma extractTranscriptQuery_encodeTranscript {Q L : ℕ} {out : Bool}
    {recs : List (Bool × List Bool)} {padAns : Bool} (hq : ∀ r ∈ recs, r.2.length ≤ L)
    {j : ℕ} (hj : j < Q) :
    extractTranscriptQuery L (encodeTranscript Q L out recs padAns) j =
      match recs[j]? with | some (_, q) => q | none => [] := by
  have h := (encodeTranscript_slot_extract (out := out) (padAns := padAns) hq hj).2.2
  cases hget : recs[j]? with
  | none =>
    rw [h, hget]; simp only [encodeTranscriptSlot, List.drop_succ_cons, List.drop_zero]
    rw [List.take_of_length_le (length_encodeBoundedQuery (q := []) (Nat.zero_le L)).le,
      decodeBoundedQuery_encodeBoundedQuery L []]
  | some r =>
    rw [h, hget]; simp only [encodeTranscriptSlot, List.drop_succ_cons, List.drop_zero]
    rw [List.take_of_length_le (length_encodeBoundedQuery (hq r (List.mem_of_getElem? hget))).le,
      decodeBoundedQuery_encodeBoundedQuery L r.2]

/-! #### Polynomial-Time Computability of Transcript Extractors -/
/-- `extractTranscriptOut` is polynomial-time computable on `(x, t)`. -/
theorem computableInPolyTime_extractTranscriptOut {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool
      (fun p : α × List Bool ↦ extractTranscriptOut p.2) := pgetD psnd (pconst 0)
private lemma computableInPolyTime_slotBase {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (qL : Polynomial ℕ) :
    ComputableInPolyTime (encodeProdList (encodeProdList ea (id : List Bool → List Bool)) unaryUnit)
      unaryUnit (fun p : (α × List Bool) × ℕ ↦
        1 + p.2 * transcriptSlotWidth (qL.eval (ea p.1.1).length)) :=
  padd (pconst 1) (pmul psnd (padd
    ((pfst.comp pfst).comp (computableInPolyTime_evalPoly_unary ea qL)) (pconst 3)))
/-- `extractTranscriptActive` is polynomial-time computable on `((x, t), j)`. -/
theorem computableInPolyTime_extractTranscriptActive {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (qL : Polynomial ℕ) :
    ComputableInPolyTime (encodeProdList (encodeProdList ea (id : List Bool → List Bool)) unaryUnit)
      encodeBool (fun p : (α × List Bool) × ℕ ↦
        extractTranscriptActive (qL.eval (ea p.1.1).length) p.1.2 p.2) :=
  pgetD (pfst.comp psnd) (computableInPolyTime_slotBase ea qL)
/-- `extractTranscriptAns` is polynomial-time computable on `((x, t), j)`. -/
theorem computableInPolyTime_extractTranscriptAns {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (qL : Polynomial ℕ) :
    ComputableInPolyTime (encodeProdList (encodeProdList ea (id : List Bool → List Bool)) unaryUnit)
      encodeBool (fun p : (α × List Bool) × ℕ ↦
        extractTranscriptAns (qL.eval (ea p.1.1).length) p.1.2 p.2) :=
  pgetD (pfst.comp psnd) (padd (computableInPolyTime_slotBase ea qL) (pconst 1))
/-- `extractTranscriptQuery` is polynomial-time computable on `((x, t), j)`. -/
theorem computableInPolyTime_extractTranscriptQuery {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (qL : Polynomial ℕ) :
    ComputableInPolyTime (encodeProdList (encodeProdList ea (id : List Bool → List Bool)) unaryUnit)
      (id : List Bool → List Bool) (fun p : (α × List Bool) × ℕ ↦
        extractTranscriptQuery (qL.eval (ea p.1.1).length) p.1.2 p.2) :=
  (pslice (pfst.comp psnd) (padd (computableInPolyTime_slotBase ea qL) (pconst 2))
    (padd ((pfst.comp pfst).comp (computableInPolyTime_evalPoly_unary ea qL)) (pconst 1))).comp
    (pslice (computableInPolyTime_id _) ((pfirstTrueIdx.comp computableInPolyTime_succ_unary).of_eq
      fun s ↦ by simp [firstTrueIndex_eq_firstTrueIdx])
      (computableInPolyTime_length (id : List Bool → List Bool)))

/-! ### Section 3: Deterministic Transcript Simulator and Verification Theorems -/

private def encodeQueryRecord (ans : Bool) (q : List Bool) : List Bool :=
  true :: ans :: (q.flatMap fun b ↦ [true, b]) ++ [false]
private def buildSimStream (Q L : ℕ) (t : List Bool) : List Bool :=
  (List.range Q).flatMap fun j ↦ if extractTranscriptActive L t j then
    encodeQueryRecord (extractTranscriptAns L t j) (extractTranscriptQuery L t j) else []
private lemma buildSimStream_encodeTranscript {Q L : ℕ} {out : Bool}
    {recs : List (Bool × List Bool)} {padAns : Bool}
    (hlen : recs.length ≤ Q) (hq : ∀ r ∈ recs, r.2.length ≤ L) :
    buildSimStream Q L (encodeTranscript Q L out recs padAns) =
      recs.flatMap (fun r ↦ encodeQueryRecord r.1 r.2) := by
  have hrange : List.range Q = List.range recs.length ++
      (List.range (Q - recs.length)).map (recs.length + ·) := by
    conv_lhs => rw [show Q = recs.length + (Q - recs.length) by omega, List.range_add]
  have htail : ((List.range (Q - recs.length)).map (recs.length + ·)).flatMap (fun j ↦
      if extractTranscriptActive L (encodeTranscript Q L out recs padAns) j then
        encodeQueryRecord (extractTranscriptAns L (encodeTranscript Q L out recs padAns) j)
          (extractTranscriptQuery L (encodeTranscript Q L out recs padAns) j) else []) = [] :=
    List.flatMap_eq_nil_iff.mpr fun j hj ↦ by
      simp only [List.mem_map, List.mem_range] at hj; rcases hj with ⟨i, hi, rfl⟩
      rw [extractTranscriptActive_encodeTranscript hq (by omega),
        List.getElem?_eq_none (by omega)]; rfl
  rw [buildSimStream, hrange, List.flatMap_append, htail, List.append_nil,
    List.flatMap_congr (l := List.range recs.length) (g := fun j ↦ match recs[j]? with
      | some r => encodeQueryRecord r.1 r.2 | none => []) (fun j hj ↦ by
      have hjlt : j < recs.length := List.mem_range.mp hj
      rw [extractTranscriptActive_encodeTranscript hq (by omega),
        extractTranscriptAns_encodeTranscript hq (by omega),
        extractTranscriptQuery_encodeTranscript hq (by omega), List.getElem?_eq_getElem hjlt]; rfl)]
  clear htail hrange hlen hq; induction recs with
  | nil => simp
  | cons r rs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]; simp only [List.getElem?_cons_zero]
    exact congrArg (_ ++ ·) ((List.flatMap_congr fun j _ ↦ by simp).trans ih)
private lemma computableInPolyTime_buildSimStream {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (qQ qL : Polynomial ℕ) :
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p : α × List Bool ↦
        buildSimStream (qQ.eval (ea p.1).length) (qL.eval (ea p.1).length) p.2) := by
  have hdupBits : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun q : List Bool ↦ q.flatMap fun b ↦ [true, b]) :=
    (ComputableInPolyTime.build_flatMap_bool
      (computableInPolyTime_length (id : List Bool → List Bool))
      (((pconst true).prodMk ((((pgetD pfst psnd).prodMk (pconst [])).comp
        computableInPolyTime_list_cons))).comp computableInPolyTime_list_cons)).of_eq fun q ↦ by
      induction q with
      | nil => simp
      | cons b bs ih =>
        simp only [id_eq] at ih ⊢
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.flatMap_cons]; simp only [Function.comp_apply, List.getD_cons_zero]
        exact congrArg (_ ++ ·) ((List.flatMap_congr fun j _ ↦ by simp).trans ih)
  exact ComputableInPolyTime.build_flatMap_bool
    (pfst.comp (computableInPolyTime_evalPoly_unary ea qQ))
    (ComputableInPolyTime.ite (computableInPolyTime_extractTranscriptActive ea qL)
      (((pconst true).prodMk (((computableInPolyTime_extractTranscriptAns ea qL).prodMk
        ((((computableInPolyTime_extractTranscriptQuery ea qL).comp hdupBits).prodMk
          (pconst [false])).comp computableInPolyTime_list_append)).comp
          computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons) (pconst []))

private def matchQueryStream {Γkq : Type} (qA : Γkq ≃ Bool) :
    List Γkq → List Bool → Option (List Bool)
  | [], false :: rest => some rest
  | c :: cs, true :: b :: rest => if qA c = b then matchQueryStream qA cs rest else none
  | _, _ => none
private lemma matchQueryStream_encode {Γkq : Type} (qA : Γkq ≃ Bool) (u : List Γkq)
    (q rest : List Bool) :
    matchQueryStream qA u ((q.flatMap fun b ↦ [true, b]) ++ false :: rest) =
      if u.map qA = q then some rest else none := by
  induction u generalizing q with
  | nil => cases q with | nil => rfl | cons _ _ => simp [matchQueryStream]
  | cons c cs ih =>
    cases q with
    | nil => simp [matchQueryStream]
    | cons b bs =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        matchQueryStream, List.map_cons, List.cons.injEq]
      by_cases hcb : qA c = b <;> simp [hcb, ih bs]

private def runSim {O : List Bool → Bool} {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (A : AtomicOracleTM O ea encodeBool f) (expOut : Bool) :
    List Bool → A.tm.Λ → A.tm.σ → (∀ k, List (A.tm.Γ k)) → List Bool → Bool
  | [], _, _, _, _ => false
  | _ :: clk, l, vA, SA, rem => match A.prog l with
    | .push k fn n => runSim A expOut clk n vA (Function.update SA k (fn vA :: SA k)) rem
    | .peek k fn n => runSim A expOut clk n (fn vA (SA k).head?) SA rem
    | .pop k fn n =>
      runSim A expOut clk n (fn vA (SA k).head?) (Function.update SA k (SA k).tail) rem
    | .load af n => runSim A expOut clk n (af vA) SA rem
    | .branch cf n₁ n₂ => runSim A expOut clk (if cf vA then n₁ else n₂) vA SA rem
    | .goto fn => runSim A expOut clk (fn vA) vA SA rem
    | .halt => match SA A.tm.k₁ with | [c] => decide (A.outputAlphabet c = expOut) | _ => false
    | .query qf n => match rem with
      | true :: ans :: rest => match matchQueryStream A.tm.queryAlpha (SA A.tm.kq) rest with
        | some rest' => runSim A expOut clk n (qf vA ans) SA rest' | none => false
      | _ => false

private lemma runSim_sound {O : List Bool → Bool} {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (A : AtomicOracleTM O ea encodeBool f) (expOut : Bool) (clk : List Bool) (l : A.tm.Λ)
    (vA : A.tm.σ) (SA : ∀ k, List (A.tm.Γ k)) (recs : List (Bool × List Bool))
    (hO : ∀ r ∈ recs, O r.2 = r.1)
    (hrun : runSim A expOut clk l vA SA (recs.flatMap fun r ↦ encodeQueryRecord r.1 r.2) = true) :
    ∃ s ≤ clk.length, ∃ v' S',
      (flip bind (A.tm.step O))^[s] (some ⟨some l, vA, SA⟩) = some ⟨none, v', S'⟩ ∧
      S' A.tm.k₁ = [A.outputAlphabet.symm expOut] := by
  let _ := A.tm.KDecidableEq; induction clk generalizing l vA SA recs with
  | nil => simp [runSim] at hrun
  | cons _ clk ih =>
    simp only [runSim] at hrun
    have hstep_eq : A.tm.step O ⟨some l, vA, SA⟩ =
        some (OracleTM2.stepAux O A.tm.queryAlpha (A.prog l).toOracleStmt vA SA) := by
      change some (OracleTM2.stepAux O A.tm.queryAlpha (A.tm.m l) vA SA) = _; rw [A.hm l]
    have hsim_step : ∀ {n v' S'}, A.tm.step O ⟨some l, vA, SA⟩ = some ⟨some n, v', S'⟩ →
        runSim A expOut clk n v' S' (recs.flatMap fun r ↦ encodeQueryRecord r.1 r.2) = true →
        ∃ s ≤ clk.length + 1, ∃ v'' S'',
          (flip bind (A.tm.step O))^[s] (some ⟨some l, vA, SA⟩) = some ⟨none, v'', S''⟩ ∧
          S'' A.tm.k₁ = [A.outputAlphabet.symm expOut] := fun hst hr ↦ by
      rcases ih _ _ _ recs hO hr with ⟨s, hs, v'', S'', hev, hk⟩
      exact ⟨s + 1, Nat.succ_le_succ hs, v'', S'',
        by rw [iterate_bind_some_step _ s hst]; exact hev, hk⟩
    cases hprog : A.prog l with
    | push _ _ _ | peek _ _ _ | pop _ _ _ | load _ _ | goto _ =>
      rw [hprog] at hrun
      exact hsim_step (by simpa [hprog, AtomicInstr.toOracleStmt] using hstep_eq)
        hrun
    | branch cf n₁ n₂ =>
      rw [hprog] at hrun; refine hsim_step ?_ hrun
      cases hcv : cf vA <;> simpa [hprog, hcv, AtomicInstr.toOracleStmt]
        using hstep_eq
    | halt =>
      rw [hprog] at hrun; rcases hk1 : SA A.tm.k₁ with _ | ⟨c, _ | ⟨_, _⟩⟩
      · simp [hk1] at hrun
      · simp only [hk1, decide_eq_true_eq] at hrun
        refine ⟨1, by simp, vA, SA, ?_, by rw [hk1, ← hrun, Equiv.symm_apply_apply]⟩
        change A.tm.step O ⟨some l, vA, SA⟩ = some ⟨none, vA, SA⟩
        simpa [hprog, AtomicInstr.toOracleStmt] using hstep_eq
      · simp [hk1] at hrun
    | query qf n =>
      rw [hprog] at hrun; cases recs with
      | nil => simp at hrun
      | cons r rs =>
        rcases r with ⟨ans, q⟩; have hOr : O q = ans := hO (ans, q) (by simp)
        have hOrs : ∀ r' ∈ rs, O r'.2 = r'.1 := fun r' hr' ↦ hO r' (by simp [hr'])
        simp only [List.flatMap_cons, encodeQueryRecord, List.cons_append, List.append_assoc,
          matchQueryStream_encode] at hrun
        by_cases hqeq : (SA A.tm.kq).map A.tm.queryAlpha = q
        · simp only [hqeq, ↓reduceIte] at hrun
          rcases ih n (qf vA ans) SA rs hOrs hrun with ⟨s, hs, v', S', hev, hk⟩
          refine ⟨s + 1, by simp; omega, v', S', ?_, hk⟩
          rw [iterate_bind_some_step _ s (by
            simpa [hprog, AtomicInstr.toOracleStmt, hqeq, hOr] using hstep_eq)]
          exact hev
        · simp [hqeq] at hrun

private def traceQueries {O : List Bool → Bool} {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (A : AtomicOracleTM O ea encodeBool f) : ℕ → A.tm.Cfg → List (Bool × List Bool)
  | 0, _ | _ + 1, ⟨none, _, _⟩ => []
  | s + 1, ⟨some l, vA, SA⟩ =>
    let next := OracleTM2.stepAux O A.tm.queryAlpha (A.tm.m l) vA SA
    match A.prog l with
    | .query _ _ => let q := (SA A.tm.kq).map A.tm.queryAlpha; (O q, q) :: traceQueries A s next
    | _ => traceQueries A s next
private lemma length_traceQueries_le {O : List Bool → Bool} {α αΓ : Type} {ea : α → List αΓ}
    {f : α → Bool} (A : AtomicOracleTM O ea encodeBool f) (s : ℕ) (c : A.tm.Cfg) :
    (traceQueries A s c).length ≤ s := by
  induction s generalizing c with
  | zero => simp [traceQueries]
  | succ s ih =>
    rcases c with ⟨_ | l, vA, SA⟩; · simp [traceQueries]
    · simp only [traceQueries]; cases A.prog l <;>
        first | exact (ih _).trans (Nat.le_succ s) | exact Nat.succ_le_succ (ih _)
private lemma traceQueries_spec {O : List Bool → Bool} {α αΓ : Type} {ea : α → List αΓ}
    {f : α → Bool} (A : AtomicOracleTM O ea encodeBool f) (s : ℕ) (c : A.tm.Cfg) (L : ℕ)
    (hlen : ∀ t ≤ s, ∀ c', (flip bind (A.tm.step O))^[t] (some c) = some c' →
      (c'.stk A.tm.kq).length ≤ L) :
    ∀ r ∈ traceQueries A s c, O r.2 = r.1 ∧ r.2.length ≤ L := by
  induction s generalizing c with
  | zero => intro _ hr; simp [traceQueries] at hr
  | succ s ih =>
    rcases c with ⟨_ | l, vA, SA⟩; · intro _ hr; simp [traceQueries] at hr
    · have hst : A.tm.step O ⟨some l, vA, SA⟩ =
          some (OracleTM2.stepAux O A.tm.queryAlpha (A.tm.m l) vA SA) := rfl
      have hnext : ∀ t ≤ s, ∀ c', (flip bind (A.tm.step O))^[t]
          (some (OracleTM2.stepAux O A.tm.queryAlpha (A.tm.m l) vA SA)) = some c' →
          (c'.stk A.tm.kq).length ≤ L := fun t ht c' hc' ↦
        hlen (t + 1) (by omega) c' (by rw [iterate_bind_some_step (A.tm.step O) t hst]; exact hc')
      have hcur : (SA A.tm.kq).length ≤ L := hlen 0 (Nat.zero_le _) ⟨some l, vA, SA⟩ rfl
      intro r hr; simp only [traceQueries] at hr; cases hprog : A.prog l with
      | query _ _ =>
        rw [hprog] at hr; simp only [List.mem_cons] at hr
        rcases hr with rfl | hr; · exact ⟨rfl, by simpa using hcur⟩
        · exact ih _ hnext r hr
      | push _ _ _ | peek _ _ _ | pop _ _ _ | load _ _ | branch _ _ _ | goto _ | halt =>
        rw [hprog] at hr; exact ih _ hnext r hr
private lemma runSim_complete {O : List Bool → Bool} {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (A : AtomicOracleTM O ea encodeBool f) (expOut : Bool) (s : ℕ) (clk : List Bool)
    (hs : s ≤ clk.length) (l : A.tm.Λ) (vA : A.tm.σ) (SA : ∀ k, List (A.tm.Γ k))
    (v' : A.tm.σ) (S' : ∀ k, List (A.tm.Γ k))
    (hev : (flip bind (A.tm.step O))^[s] (some ⟨some l, vA, SA⟩) = some ⟨none, v', S'⟩)
    (hk1 : S' A.tm.k₁ = [A.outputAlphabet.symm expOut]) :
    runSim A expOut clk l vA SA
      ((traceQueries A s ⟨some l, vA, SA⟩).flatMap fun r ↦ encodeQueryRecord r.1 r.2) = true := by
  let _ := A.tm.KDecidableEq; induction s generalizing clk l vA SA with
  | zero => simp at hev
  | succ s ih =>
    cases clk with
    | nil => simp at hs
    | cons _ clk =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hs
      rw [iterate_bind_some_step (A.tm.step O) s rfl] at hev; simp only [traceQueries, runSim]
      rw [A.hm l] at hev ⊢; cases hprog : A.prog l with
      | push _ _ _ | peek _ _ _ | pop _ _ _ | load _ _ | goto _ =>
        simp only [hprog, AtomicInstr.toOracleStmt, OracleTM2.stepAux_push, OracleTM2.stepAux_peek,
          OracleTM2.stepAux_pop, OracleTM2.stepAux_load, OracleTM2.stepAux_goto] at hev ⊢
        exact ih clk hs _ _ _ hev
      | branch cf n₁ n₂ =>
        simp only [hprog, AtomicInstr.toOracleStmt, OracleTM2.stepAux_branch,
          OracleTM2.stepAux_goto] at hev ⊢
        cases hcv : cf vA <;>
          (simp only [hcv, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
            at hev ⊢; exact ih clk hs _ vA SA hev)
      | halt =>
        simp only [hprog, AtomicInstr.toOracleStmt, OracleTM2.stepAux_halt] at hev ⊢; cases s with
        | zero => have hS : SA = S' := by cases Option.some.inj hev; rfl
                  simp [hS, hk1]
        | succ s' =>
          rw [Function.iterate_succ_apply] at hev
          change (flip bind (A.tm.step O))^[s'] none = _ at hev
          rw [iterate_bind_none] at hev; cases hev
      | query qf n =>
        simp only [hprog, AtomicInstr.toOracleStmt, OracleTM2.stepAux_query, OracleTM2.stepAux_goto,
          List.flatMap_cons, encodeQueryRecord, List.cons_append, List.append_assoc,
          matchQueryStream_encode, ↓reduceIte, List.nil_append] at hev ⊢
        exact ih clk hs n (qf vA (O ((SA A.tm.kq).map A.tm.queryAlpha))) SA hev

private abbrev SimK (K : Type) : Type := K ⊕ Fin 5
private abbrev simΓ {K : Type} (Γ : K → Type) (αΓ : Type) : SimK K → Type
  | .inl k => Γ k | .inr 0 => (αΓ ⊕ Bool) ⊕ Bool | .inr 1 => αΓ | .inr _ => Bool
private abbrev Simσ (σ Λ αΓ : Type) : Type :=
  σ × Option Λ × Bool × Bool × Option ((αΓ ⊕ Bool) ⊕ Bool)
private abbrev SimΛ (Λ : Type) (cK : ℕ) : Type := Λ ⊕ Fin 9 ⊕ Fin cK
private def simIsInr {αΓ : Type} (b : Bool) : Option ((αΓ ⊕ Bool) ⊕ Bool) → Bool
  | some (.inr c) => b == c | _ => false
private def simApplyQ {K Λ σ : Type} {Γ : K → Type} (prog : Λ → AtomicInstr Γ Λ σ) (main : Λ)
    (ret : Option Λ) (vA : σ) (b : Bool) : σ × Λ := match ret with
  | none => (vA, main)
  | some l => match prog l with | .query qf next => (qf vA b, next) | _ => (vA, main)
private def simProg {O : List Bool → Bool} {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (A : AtomicOracleTM O ea encodeBool f) (cK : ℕ) (hcK : 0 < cK) (eK : Fin cK ≃ SimK A.tm.K)
    (aOpt : Option αΓ) (gOpt : Option (A.tm.Γ A.tm.k₀)) :
    SimΛ A.tm.Λ cK → TM2.Stmt (simΓ A.tm.Γ αΓ) (SimΛ A.tm.Λ cK) (Simσ A.tm.σ A.tm.Λ αΓ) :=
  let v₀ : Simσ A.tm.σ A.tm.Λ αΓ := (A.tm.initialState, none, false, false, none)
  let drainEntry : SimΛ A.tm.Λ cK := .inr (.inr ⟨0, hcK⟩)
  let mkDrain (r : Bool) : Simσ A.tm.σ A.tm.Λ αΓ := (A.tm.initialState, none, false, r, none)
  let setO (s : Simσ A.tm.σ A.tm.Λ αΓ) (o : Option ((αΓ ⊕ Bool) ⊕ Bool)) :=
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o)
  let go (l : SimΛ A.tm.Λ cK) :
      TM2.Stmt (simΓ A.tm.Γ αΓ) (SimΛ A.tm.Λ cK) (Simσ A.tm.σ A.tm.Λ αΓ) :=
    .load (fun s ↦ setO s none) (.goto fun _ ↦ l)
  let err : TM2.Stmt (simΓ A.tm.Γ αΓ) (SimΛ A.tm.Λ cK) (Simσ A.tm.σ A.tm.Λ αΓ) :=
    .load (fun _ ↦ mkDrain false) (.goto fun _ ↦ drainEntry)
  fun
  | .inr (.inl 0) => .pop (.inr 0) (fun _ o ↦ setO v₀ o) (.branch (fun s ↦ s.2.2.2.2.isSome)
      (.branch (fun s ↦ match s.2.2.2.2 with | some (.inl _) => true | _ => false)
        (.branch (fun s ↦ match s.2.2.2.2 with | some (.inl (.inl _)) => true | _ => false)
          (match aOpt with
          | none => .load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 0))
          | some d => .push (.inr 1) (fun s ↦ match s.2.2.2.2 with
              | some (.inl (.inl a)) => a | _ => d)
              (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 0))))
          (.push (.inr 3) (fun s ↦ match s.2.2.2.2 with | some (.inl (.inr b)) => b | _ => false)
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 0)))))
        (.push (.inr 4) (fun s ↦ match s.2.2.2.2 with | some (.inr b) => b | _ => false)
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 0)))))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 1))))
  | .inr (.inl 1) => transferStmt (.inr 1) (.inl A.tm.k₀) A.inputAlphabet.symm
      (fun s ↦ match s.2.2.2.2 with
        | some (.inl (.inl a)) => some (A.inputAlphabet.symm a) | _ => none)
      (fun o ↦ setO v₀ (o.map (Sum.inl ∘ Sum.inl ∘ A.inputAlphabet)))
      v₀ (.inr (.inl 1)) (some (.inr (.inl 2))) gOpt
  | .inr (.inl 2) => transferStmt (.inr 4) (.inr 2) id
      (fun s ↦ match s.2.2.2.2 with | some (.inr b) => some b | _ => none)
      (fun o ↦ setO v₀ (o.map Sum.inr)) v₀ (.inr (.inl 2)) (some (.inr (.inl 3))) (some false)
  | .inr (.inl 3) => .pop (.inr 2) (fun _ o ↦
        (A.tm.initialState, none, o.getD false, false, o.map Sum.inr))
      (.branch (fun s ↦ s.2.2.2.2.isSome)
        (.load (fun s ↦ (A.tm.initialState, none, s.2.2.1, false, none))
          (.goto fun _ ↦ .inl A.tm.main)) err)
  | .inl l => .pop (.inr 3) (fun s o ↦ (s.1, none, s.2.2.1, s.2.2.2.1, o.map Sum.inr))
      (.branch (fun s ↦ s.2.2.2.2.isSome) (.load (fun s ↦ setO s none)
          (match A.prog l with
          | .push k fn n => .push (.inl k) (fun s ↦ fn s.1) (.goto fun _ ↦ .inl n)
          | .peek k fn n => .peek (.inl k) (fun s o ↦ (fn s.1 o, s.2)) (.goto fun _ ↦ .inl n)
          | .pop k fn n => .pop (.inl k) (fun s o ↦ (fn s.1 o, s.2)) (.goto fun _ ↦ .inl n)
          | .load af n => .load (fun s ↦ (af s.1, s.2)) (.goto fun _ ↦ .inl n)
          | .branch cf n₁ n₂ =>
            .branch (fun s ↦ cf s.1) (.goto fun _ ↦ .inl n₁) (.goto fun _ ↦ .inl n₂)
          | .goto fn => .goto (fun s ↦ .inl (fn s.1)) | .halt => .goto (fun _ ↦ .inr (.inl 7))
          | .query _ _ => .load (fun s ↦ (s.1, some l, s.2.2.1, s.2.2.2.1, none))
              (.goto fun _ ↦ .inr (.inl 4)))) err)
  | .inr (.inl 4) => .pop (.inr 2) (fun s o ↦ setO s (o.map Sum.inr))
      (.branch (fun s ↦ simIsInr true s.2.2.2.2)
        (.pop (.inr 2) (fun s o ↦ (s.1, s.2.1, s.2.2.1, o.getD false, o.map Sum.inr))
          (.branch (fun s ↦ s.2.2.2.2.isSome) (go (.inr (.inl 5))) err)) err)
  | .inr (.inl 5) => .pop (.inr 2) (fun s o ↦ setO s (o.map Sum.inr))
      (.branch (fun s ↦ simIsInr true s.2.2.2.2)
        (.pop (.inr 2) (fun s o ↦ setO s (o.map Sum.inr)) (.branch (fun s ↦ s.2.2.2.2.isSome)
          (.pop (.inl A.tm.kq) (fun s o ↦ setO s (match s.2.2.2.2, o with
              | some (.inr b), some c => if A.tm.queryAlpha c = b then some (.inr b) else none
              | _, _ => none))
            (.branch (fun s ↦ s.2.2.2.2.isSome) (.push (.inr 4)
              (fun s ↦ match s.2.2.2.2 with | some (.inr b) => b | _ => false)
              (go (.inr (.inl 5)))) err)) err))
        (.branch (fun s ↦ simIsInr false s.2.2.2.2)
          (.peek (.inl A.tm.kq) (fun s o ↦ setO s (if o.isNone then some (.inr true) else none))
            (.branch (fun s ↦ s.2.2.2.2.isSome) (go (.inr (.inl 6))) err)) err))
  | .inr (.inl 6) => .pop (.inr 4) (fun s o ↦ setO s (o.map Sum.inr))
      (.branch (fun s ↦ s.2.2.2.2.isSome) (.push (.inl A.tm.kq)
          (fun s ↦ A.tm.queryAlpha.symm (match s.2.2.2.2 with | some (.inr b) => b | _ => false))
          (go (.inr (.inl 6))))
        (.load (fun s ↦ ((simApplyQ A.prog A.tm.main s.2.1 s.1 s.2.2.2.1).1,
            some (simApplyQ A.prog A.tm.main s.2.1 s.1 s.2.2.2.1).2, s.2.2.1, false, none))
          (.goto fun s ↦ .inl (s.2.1.getD A.tm.main))))
  | .inr (.inl 7) => .pop (.inl A.tm.k₁) (fun s o ↦ setO s ((o.map A.outputAlphabet).map Sum.inr))
      (.peek (.inl A.tm.k₁) (fun s o ↦ mkDrain (simIsInr s.2.2.1 s.2.2.2.2 && o.isNone))
        (.goto fun _ ↦ drainEntry))
  | .inr (.inl 8) => .push (.inr 4) (fun s ↦ s.2.2.2.1) (.load (fun _ ↦ v₀) .halt)
  | .inr (.inr i) => .pop (eK i) (fun s o ↦ setO s (if o.isSome then some (.inr true) else none))
      (.branch (fun s ↦ s.2.2.2.2.isSome)
        (.load (fun s ↦ mkDrain s.2.2.2.1) (.goto fun _ ↦ .inr (.inr i)))
        (.load (fun s ↦ mkDrain s.2.2.2.1) (.goto fun _ ↦
          if h : i.val + 1 < cK then .inr (.inr ⟨i.val + 1, h⟩) else .inr (.inl 8))))
private def simStk {K αΓ : Type} {Γ : K → Type} (SA : ∀ k, List (Γ k))
    (s0 : List ((αΓ ⊕ Bool) ⊕ Bool)) (s1 : List αΓ) (s2 s3 s4 : List Bool) :
    ∀ k' : SimK K, List (simΓ Γ αΓ k')
  | .inl k => SA k | .inr 0 => s0 | .inr 1 => s1 | .inr 2 => s2 | .inr 3 => s3 | .inr 4 => s4

section SimRunLemmas
variable {O : List Bool → Bool} {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
section SimStkUpd
variable {K αΓ : Type} [DecidableEq K] {Γ : K → Type} (SA : ∀ k, List (Γ k))
  (s0 : List ((αΓ ⊕ Bool) ⊕ Bool)) (s1 : List αΓ) (s2 s3 s4 : List Bool)
private lemma simStk_updA (k : K) (u : List (Γ k)) : Function.update (simStk SA s0 s1 s2 s3 s4)
    (.inl k) u = simStk (Function.update SA k u) s0 s1 s2 s3 s4 := funext fun
  | .inl k' => by by_cases hk : k' = k <;> [subst hk; skip] <;> simp [simStk, *]
  | .inr j => by fin_cases j <;> rfl
private lemma simStk_upd0 (u) : Function.update (simStk SA s0 s1 s2 s3 s4) (.inr 0) u =
    simStk SA u s1 s2 s3 s4 := funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
private lemma simStk_upd1 (u) : Function.update (simStk SA s0 s1 s2 s3 s4) (.inr 1) u =
    simStk SA s0 u s2 s3 s4 := funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
private lemma simStk_upd2 (u) : Function.update (simStk SA s0 s1 s2 s3 s4) (.inr 2) u =
    simStk SA s0 s1 u s3 s4 := funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
private lemma simStk_upd3 (u) : Function.update (simStk SA s0 s1 s2 s3 s4) (.inr 3) u =
    simStk SA s0 s1 s2 u s4 := funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
private lemma simStk_upd4 (u) : Function.update (simStk SA s0 s1 s2 s3 s4) (.inr 4) u =
    simStk SA s0 s1 s2 s3 u := funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
end SimStkUpd
private def simSumA (A : AtomicOracleTM O ea encodeBool f) (SA : ∀ k, List (A.tm.Γ k)) : ℕ :=
  let _ := A.tm.KFin; ∑ k : A.tm.K, (SA k).length
private lemma simSumA_push (A : AtomicOracleTM O ea encodeBool f) (SA : ∀ k, List (A.tm.Γ k))
    (k : A.tm.K) (x : A.tm.Γ k) :
    simSumA A (Function.update SA k (x :: SA k)) = simSumA A SA + 1 := by
  let _ := A.tm.KDecidableEq; let _ := A.tm.KFin
  have hsp : ∀ j : A.tm.K, (Function.update SA k (x :: SA k) j).length =
      (SA j).length + if j = k then 1 else 0 := fun j ↦ by
    by_cases hj : j = k <;> [subst hj; skip] <;> simp [*]
  simp only [simSumA, hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
private lemma simSumA_pop (A : AtomicOracleTM O ea encodeBool f) (SA : ∀ k, List (A.tm.Γ k))
    (k : A.tm.K) : simSumA A (Function.update SA k (SA k).tail) ≤ simSumA A SA := by
  let _ := A.tm.KDecidableEq; let _ := A.tm.KFin
  exact Finset.sum_le_sum fun j _ ↦ by by_cases hj : j = k <;> [subst hj; skip] <;> simp [*]
private lemma tm2_step_eq {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (p : Λ → TM2.Stmt Γ Λ σ) (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) {c' : TM2.Cfg Γ Λ σ}
    (h : TM2.stepAux (p l) v S = c') : TM2.step p ⟨some l, v, S⟩ = some c' := congrArg some h
private lemma simStep_drain (A : AtomicOracleTM O ea encodeBool f)
    (aOpt : Option αΓ) (gOpt : Option (A.tm.Γ A.tm.k₀)) (res : Bool)
    (SA : ∀ k, List (A.tm.Γ k)) (s0 : List ((αΓ ⊕ Bool) ⊕ Bool)) (s1 : List αΓ)
    (s2 s3 s4 : List Bool) :
    let _ := A.tm.KDecidableEq; let _ := A.tm.KFin
    let cK := Fintype.card (SimK A.tm.K); let hcK : 0 < cK := Fintype.card_pos_iff.mpr ⟨.inr 0⟩
    let eK : Fin cK ≃ SimK A.tm.K := (Fintype.equivFin (SimK A.tm.K)).symm
    let p := simProg A cK hcK eK aOpt gOpt
    ∃ s ≤ simSumA A SA + s0.length + s1.length + s2.length + s3.length + s4.length + cK + 1,
      (flip bind (TM2.step p))^[s] (some ⟨some (.inr (.inr ⟨0, hcK⟩)),
        (A.tm.initialState, none, false, res, none), simStk SA s0 s1 s2 s3 s4⟩) =
        some ⟨none, (A.tm.initialState, none, false, false, none),
          simStk (fun _ ↦ []) [] [] [] [] [res]⟩ := by
  let _ := A.tm.KDecidableEq; let _ := A.tm.KFin; set cK := Fintype.card (SimK A.tm.K)
  have hcK : 0 < cK := Fintype.card_pos_iff.mpr ⟨.inr 0⟩
  set eK : Fin cK ≃ SimK A.tm.K := (Fintype.equivFin (SimK A.tm.K)).symm
  set p := simProg A cK hcK eK aOpt gOpt
  let mkD (r : Bool) : Simσ A.tm.σ A.tm.Λ αΓ := (A.tm.initialState, none, false, r, none)
  have hone : ∀ (i : Fin cK) (S : ∀ k', List (simΓ A.tm.Γ αΓ k')),
      ∃ s ≤ (S (eK i)).length + 1, (flip bind (TM2.step p))^[s]
        (some ⟨some (.inr (.inr i)), mkD res, S⟩) =
        some ⟨some (if h : i.val + 1 < cK then .inr (.inr ⟨i.val + 1, h⟩) else .inr (.inl 8)),
          mkD res, Function.update S (eK i) []⟩ := fun i S ↦ by
    have hloop : ∀ (u : List (simΓ A.tm.Γ αΓ (eK i))), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step p))^[s]
          (some ⟨some (.inr (.inr i)), mkD res, Function.update S (eK i) u⟩) =
        some ⟨some (if h : i.val + 1 < cK then .inr (.inr ⟨i.val + 1, h⟩) else .inr (.inl 8)),
          mkD res, Function.update S (eK i) []⟩ := fun u ↦ by
      induction u with
      | nil => exact exists_iterate_step (tm2_step_eq p _ _ _ <| by
          simp [p, simProg, TM2.stepAux, mkD, Function.update_idem]) ⟨0, Nat.zero_le _, rfl⟩
      | cons _ xs ih =>
        rw [List.length_cons, Nat.add_right_comm]
        exact exists_iterate_step (tm2_step_eq p _ _ _ <| by
          simp [p, simProg, TM2.stepAux, mkD, Function.update_idem]) ih
    simpa [Function.update_eq_self] using hloop (S (eK i))
  have hall : ∀ (d k : ℕ), cK - k = d → k ≤ cK → ∀ (S : ∀ k', List (simΓ A.tm.Γ αΓ k')),
      (∀ j : Fin cK, j.val < k → S (eK j) = []) →
      ∃ s ≤ (∑ j : Fin cK, if k ≤ j.val then (S (eK j)).length else 0) + d,
        (flip bind (TM2.step p))^[s] (some ⟨some (if h : k < cK then .inr (.inr ⟨k, h⟩)
          else .inr (.inl 8)), mkD res, S⟩) =
        some ⟨some (.inr (.inl 8)), mkD res, simStk (fun _ ↦ []) [] [] [] [] []⟩ := by
    intro d; induction d with
    | zero =>
      intro k hrem hk S hzero; have hkeq : k = cK := by omega
      have hSe : S = simStk (fun _ ↦ []) [] [] [] [] [] := funext fun a ↦ by
        have ha' : S a = [] := Eq.mp (congrArg (fun x ↦ S x = []) (eK.apply_symm_apply a))
          (hzero (eK.symm a) (by rw [hkeq]; exact (eK.symm a).isLt))
        rcases a with _ | j; · simpa [simStk] using ha'
        · fin_cases j <;> simpa [simStk] using ha'
      exact ⟨0, Nat.zero_le _, by simp [hkeq, hSe]⟩
    | succ d ih =>
      intro k hrem hk S hzero; have hklt : k < cK := by omega
      let i : Fin cK := ⟨k, hklt⟩
      have hih := ih (k + 1) (by omega) (by omega) (Function.update S (eK i) []) fun j hj ↦ by
        by_cases hji : j = i; · subst hji; simp
        · rw [Function.update_of_ne (fun h ↦ hji (eK.injective h))]
          exact hzero j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun h ↦ hji (Fin.ext h)))
      have hsum : (S (eK i)).length + (∑ j : Fin cK,
          if k + 1 ≤ j.val then (Function.update S (eK i) [] (eK j)).length else 0) =
          ∑ j : Fin cK, if k ≤ j.val then (S (eK j)).length else 0 := by
        have hterm : ∀ j : Fin cK, (if k ≤ j.val then (S (eK j)).length else 0) =
            (if j = i then (S (eK i)).length else 0) +
              (if k + 1 ≤ j.val then (Function.update S (eK i) [] (eK j)).length else 0) :=
          fun j ↦ by
            by_cases hji : j = i; · subst hji; simp [i]
            · have hne : j.val ≠ k := fun h ↦ hji (Fin.ext h)
              simp only [hji, ↓reduceIte, zero_add,
                Function.update_of_ne (fun h ↦ hji (eK.injective h))]
              by_cases hle : k ≤ j.val <;> simp [hle, show k + 1 ≤ j.val ↔ k ≤ j.val by omega]
        simp_rw [hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rcases hone i S with ⟨s₁, hs₁, hev₁⟩; rcases hih with ⟨s₂, hs₂, hev₂⟩
      rcases exists_iterate_trans (by simpa [i, hklt] using ⟨s₁, hs₁, hev₁⟩) ⟨s₂, hs₂, hev₂⟩
        with ⟨s, hs, hev⟩
      exact ⟨s, by omega, by simpa [hklt, i] using hev⟩
  have hA := hall cK 0 (Nat.sub_zero cK) (Nat.zero_le _) (simStk SA s0 s1 s2 s3 s4)
    (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
  simp only [Nat.zero_le, ↓reduceIte, hcK, dite_eq_left] at hA; rcases hA with ⟨sA, hsA, hevA⟩
  have htot : (∑ j : Fin cK, (simStk SA s0 s1 s2 s3 s4 (eK j)).length) =
      simSumA A SA + s0.length + s1.length + s2.length + s3.length + s4.length := by
    rw [eK.sum_comp fun k' ↦ (simStk SA s0 s1 s2 s3 s4 k').length, Fintype.sum_sum_type,
      Fin.sum_univ_five]; simp only [simStk, simSumA]; omega
  refine ⟨sA + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply']; change flip bind (TM2.step p) ((flip bind (TM2.step p))^[sA] _)
    = _; rw [hevA]
  exact tm2_step_eq p _ _ _ <| by simp [p, simProg, TM2.stepAux, mkD, simStk, simStk_upd4]
private lemma simStep_qRestore (A : AtomicOracleTM O ea encodeBool f)
    (cK : ℕ) (hcK : 0 < cK) (eK : Fin cK ≃ SimK A.tm.K) (aOpt : Option αΓ)
    (gOpt : Option (A.tm.Γ A.tm.k₀)) (l : A.tm.Λ) (qf : A.tm.σ → Bool → A.tm.σ) (n : A.tm.Λ)
    (hpl : A.prog l = .query qf n) (expOut ans : Bool) (vA : A.tm.σ)
    (SA : ∀ k, List (A.tm.Γ k)) (s2 s3 buf : List Bool) :
    let _ := A.tm.KDecidableEq; let p := simProg A cK hcK eK aOpt gOpt
    ∃ s ≤ buf.length + 1, (flip bind (TM2.step p))^[s] (some ⟨some (.inr (.inl 6)),
      (vA, some l, expOut, ans, none), simStk SA [] [] s2 s3 buf⟩) =
      some ⟨some (.inl n), (qf vA ans, some n, expOut, false, none),
        simStk (Function.update SA A.tm.kq (buf.reverse.map A.tm.queryAlpha.symm ++ SA A.tm.kq))
          [] [] s2 s3 []⟩ := by
  let _ := A.tm.KDecidableEq; set p := simProg A cK hcK eK aOpt gOpt
  induction buf generalizing SA with
  | nil =>
    exact exists_iterate_step (tm2_step_eq p _ _ _ <| by
      simp [p, simProg, TM2.stepAux, simStk, simApplyQ, hpl, Function.update_eq_self])
      ⟨0, Nat.zero_le _, rfl⟩
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    have hih := ih (Function.update SA A.tm.kq (A.tm.queryAlpha.symm b :: SA A.tm.kq))
    simp only [Function.update_idem, Function.update_self] at hih
    exact exists_iterate_step (tm2_step_eq p _ _ _ <| by
      simp [p, simProg, TM2.stepAux, simStk, simStk_upd4, simStk_updA]) hih
private lemma simStep_qMatch (A : AtomicOracleTM O ea encodeBool f)
    (cK : ℕ) (hcK : 0 < cK) (eK : Fin cK ≃ SimK A.tm.K) (aOpt : Option αΓ)
    (gOpt : Option (A.tm.Γ A.tm.k₀)) (l : A.tm.Λ) (expOut ans : Bool) (vA : A.tm.σ)
    (SA : ∀ k, List (A.tm.Γ k)) (s2 s3 buf : List Bool) :
    let _ := A.tm.KDecidableEq; let p := simProg A cK hcK eK aOpt gOpt
    match matchQueryStream A.tm.queryAlpha (SA A.tm.kq) s2 with
    | some rest => ∃ s ≤ s2.length + 1, (flip bind (TM2.step p))^[s]
        (some ⟨some (.inr (.inl 5)), (vA, some l, expOut, ans, none), simStk SA [] [] s2 s3 buf⟩) =
        some ⟨some (.inr (.inl 6)), (vA, some l, expOut, ans, none),
          simStk (Function.update SA A.tm.kq []) [] [] rest s3
            (((SA A.tm.kq).map A.tm.queryAlpha).reverse ++ buf)⟩
    | none => ∃ s ≤ s2.length + 1, ∃ SA' s2' buf',
        simSumA A SA' + s2'.length + buf'.length ≤ simSumA A SA + s2.length + buf.length ∧
        (flip bind (TM2.step p))^[s] (some ⟨some (.inr (.inl 5)),
          (vA, some l, expOut, ans, none), simStk SA [] [] s2 s3 buf⟩) =
          some ⟨some (.inr (.inr ⟨0, hcK⟩)), (A.tm.initialState, none, false, false, none),
            simStk SA' [] [] s2' s3 buf'⟩ := by
  let _ := A.tm.KDecidableEq; let _ := A.tm.KFin; set p := simProg A cK hcK eK aOpt gOpt
  induction hlen : s2.length using Nat.strongRecOn generalizing SA s2 buf with
  | ind m ih =>
    subst hlen; rcases s2 with _ | ⟨_ | _, rest⟩
    · rw [show matchQueryStream A.tm.queryAlpha (SA A.tm.kq) [] = none by cases SA A.tm.kq <;> rfl]
      exact ⟨1, by simp, SA, [], buf, le_rfl, tm2_step_eq p _ _ _ <| by
        simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, simIsInr]⟩
    · cases hkq : SA A.tm.kq with
      | nil => simp only [matchQueryStream]; exact ⟨1, by simp, tm2_step_eq p _ _ _ <| by
          simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, simIsInr, hkq,
            show Function.update SA A.tm.kq [] = SA by rw [← hkq, Function.update_eq_self]]⟩
      | cons c cs => simp only [matchQueryStream]; exact ⟨1, by simp, SA, rest, buf, by simp,
          tm2_step_eq p _ _ _ <| by simp [p, simProg, TM2.stepAux, simStk, simStk_upd2,
            simIsInr, hkq]⟩
    · cases rest with
      | nil =>
        rw [show matchQueryStream A.tm.queryAlpha (SA A.tm.kq) [true] = none by
          cases SA A.tm.kq <;> rfl]
        exact ⟨1, by simp, SA, [], buf, by simp, tm2_step_eq p _ _ _ <| by
          simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, simIsInr]⟩
      | cons b rest' => cases hkq : SA A.tm.kq with
        | nil =>
          simp only [matchQueryStream]
          exact ⟨1, by simp, SA, rest', buf, by simp; omega, tm2_step_eq p _ _ _ <| by
            simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, simStk_updA, simIsInr, hkq,
              show Function.update SA A.tm.kq [] = SA by rw [← hkq, Function.update_eq_self]]⟩
        | cons c cs =>
          have hpop : simSumA A (Function.update SA A.tm.kq cs) ≤ simSumA A SA := by
            simpa [hkq] using simSumA_pop A SA A.tm.kq
          simp only [matchQueryStream]; by_cases hcb : A.tm.queryAlpha c = b
          · simp only [hcb, ↓reduceIte]
            have hst := tm2_step_eq p (.inr (.inl 5)) (vA, some l, expOut, ans, none)
              (simStk SA [] [] (true :: b :: rest') s3 buf) (c' := ⟨some (.inr (.inl 5)),
                (vA, some l, expOut, ans, none),
                simStk (Function.update SA A.tm.kq cs) [] [] rest' s3 (b :: buf)⟩) <| by
              simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, simStk_upd4, simStk_updA,
                simIsInr, hkq, hcb]
            have hih := ih rest'.length (by simp) (Function.update SA A.tm.kq cs) rest'
              (b :: buf) rfl
            simp only [Function.update_self, Function.update_idem] at hih
            cases hm_res : matchQueryStream A.tm.queryAlpha cs rest' with
            | some rest'' =>
              rw [hm_res] at hih; rcases hih with ⟨s, hs, hev⟩
              rcases exists_iterate_step hst ⟨s, hs, hev⟩ with ⟨s', hs', hev'⟩
              exact ⟨s', by simp; omega, by simpa [List.map_cons, List.reverse_cons,
                List.append_assoc, List.singleton_append, hcb] using hev'⟩
            | none =>
              rw [hm_res] at hih; rcases hih with ⟨s, hs, SA', s2', buf', hsum, hev⟩
              rcases exists_iterate_step hst ⟨s, hs, hev⟩ with ⟨s', hs', hev'⟩
              exact ⟨s', by simp; omega, SA', s2', buf', by simp at hsum ⊢; omega, hev'⟩
          · simp only [hcb, ↓reduceIte]
            exact ⟨1, by simp, Function.update SA A.tm.kq cs, rest', buf, by simp; omega,
              tm2_step_eq p _ _ _ <| by simp [p, simProg, TM2.stepAux, simStk, simStk_upd2,
                simStk_updA, simIsInr, hkq, hcb]⟩
private lemma simStep_sim (A : AtomicOracleTM O ea encodeBool f)
    (cK : ℕ) (hcK : 0 < cK) (eK : Fin cK ≃ SimK A.tm.K) (aOpt : Option αΓ)
    (gOpt : Option (A.tm.Γ A.tm.k₀)) (expOut : Bool) (clk : List Bool) (l : A.tm.Λ)
    (ret0 : Option A.tm.Λ) (vA : A.tm.σ) (SA : ∀ k, List (A.tm.Γ k)) (s2 : List Bool) :
    let _ := A.tm.KDecidableEq; let p := simProg A cK hcK eK aOpt gOpt
    ∃ s ≤ clk.length * (2 * (simSumA A SA + clk.length + s2.length) + 4) + 2,
      ∃ SA' s2' s3' s4', simSumA A SA' + s2'.length + s3'.length + s4'.length ≤
          simSumA A SA + clk.length + s2.length ∧
        (flip bind (TM2.step p))^[s] (some ⟨some (.inl l), (vA, ret0, expOut, false, none),
          simStk SA [] [] s2 clk []⟩) = some ⟨some (.inr (.inr ⟨0, hcK⟩)),
            (A.tm.initialState, none, false, runSim A expOut clk l vA SA s2, none),
            simStk SA' [] [] s2' s3' s4'⟩ := by
  let _ := A.tm.KDecidableEq; let _ := A.tm.KFin; set p := simProg A cK hcK eK aOpt gOpt
  induction clk generalizing l ret0 vA SA s2 with
  | nil =>
    exact ⟨1, by simp, SA, s2, [], [], by simp, tm2_step_eq p _ _ _ <| by
      simp [p, simProg, TM2.stepAux, simStk, simStk_upd3, runSim]⟩
  | cons tk clk ih =>
    have hmul_le : ∀ {X Y : ℕ}, X ≤ Y →
        clk.length * (2 * X + 4) + 2 + 1 ≤ (clk.length + 1) * (2 * Y + 4) + 2 := fun {X Y} hXY ↦ by
      have h1 := Nat.mul_le_mul_left clk.length (show 2 * X + 4 ≤ 2 * Y + 4 by omega)
      have h2 := Nat.add_one_mul clk.length (2 * Y + 4); omega
    have hstep1 : ∀ {n v' S'}, TM2.step p ⟨some (.inl l), (vA, ret0, expOut, false, none),
          simStk SA [] [] s2 (tk :: clk) []⟩ =
          some ⟨some (.inl n), (v', none, expOut, false, none), simStk S' [] [] s2 clk []⟩ →
        simSumA A S' ≤ simSumA A SA + 1 →
        ∃ s ≤ (tk :: clk).length * (2 * (simSumA A SA + (tk :: clk).length + s2.length) + 4) + 2,
          ∃ SA' s2' s3' s4', simSumA A SA' + s2'.length + s3'.length + s4'.length ≤
              simSumA A SA + (tk :: clk).length + s2.length ∧
            (flip bind (TM2.step p))^[s] (some ⟨some (.inl l), (vA, ret0, expOut, false, none),
                simStk SA [] [] s2 (tk :: clk) []⟩) = some ⟨some (.inr (.inr ⟨0, hcK⟩)),
                (A.tm.initialState, none, false, runSim A expOut clk n v' S' s2, none),
                simStk SA' [] [] s2' s3' s4'⟩ := fun hst hsumS ↦ by
      rcases ih _ none _ _ s2 with ⟨s, hs, SA', s2', s3', s4', hsum, hev⟩
      rcases exists_iterate_step hst ⟨s, hs, hev⟩ with ⟨s', hs', hev'⟩
      exact ⟨s', hs'.trans (hmul_le (by simp; omega)), SA', s2', s3', s4',
        by simp at hsum ⊢; omega, hev'⟩
    simp only [runSim]; cases hpl : A.prog l with
    | push k fn n =>
      exact hstep1 (tm2_step_eq p _ _ _ <| by
        simp [p, simProg, TM2.stepAux, simStk, simStk_upd3, simStk_updA, hpl])
        (by rw [simSumA_push])
    | peek k fn n | load k n | goto k =>
      exact hstep1 (tm2_step_eq p _ _ _ <| by
        simp [p, simProg, TM2.stepAux, simStk, simStk_upd3, hpl]) (by omega)
    | pop k fn n =>
      exact hstep1 (tm2_step_eq p _ _ _ <| by
        simp [p, simProg, TM2.stepAux, simStk, simStk_upd3, simStk_updA, hpl])
        ((simSumA_pop A SA k).trans (by omega))
    | branch cf n₁ n₂ =>
      exact hstep1 (tm2_step_eq p _ _ _ <| by
        cases hcv : cf vA <;> simp [p, simProg, TM2.stepAux, simStk, simStk_upd3, hpl, hcv])
        (by omega)
    | halt =>
      have hst1 := tm2_step_eq p (.inl l) (vA, ret0, expOut, false, none)
        (simStk SA [] [] s2 (tk :: clk) []) (c' := ⟨some (.inr (.inl 7)),
          (vA, none, expOut, false, none), simStk SA [] [] s2 clk []⟩) <| by
        simp [p, simProg, TM2.stepAux, simStk, simStk_upd3, hpl]
      have hres_eq : (@simIsInr αΓ expOut ((SA A.tm.k₁).head?.map (Sum.inr ∘ A.outputAlphabet)) &&
          (SA A.tm.k₁)[1]?.isNone) =
          (match SA A.tm.k₁ with | [c] => decide (A.outputAlphabet c = expOut) | _ => false) := by
        rcases SA A.tm.k₁ with _ | ⟨c, _ | ⟨_, _⟩⟩
        · rfl
        · simp [simIsInr, eq_comm, Bool.beq_eq_decide_eq]
        · simp
      have hst2 := tm2_step_eq p (.inr (.inl 7)) (vA, none, expOut, false, none)
        (simStk SA [] [] s2 clk []) (c' := ⟨some (.inr (.inr ⟨0, hcK⟩)), (A.tm.initialState, none,
          false, match SA A.tm.k₁ with | [c] => decide (A.outputAlphabet c = expOut) | _ => false,
          none), simStk (Function.update SA A.tm.k₁ (SA A.tm.k₁).tail) [] [] s2 clk []⟩) <| by
        simp [p, simProg, TM2.stepAux, simStk, simStk_updA, hres_eq]
      have hpop := simSumA_pop A SA A.tm.k₁
      rcases exists_iterate_step hst1 ⟨1, le_rfl, hst2⟩ with ⟨s, hs, hev⟩
      exact ⟨s, hs.trans (by omega), Function.update SA A.tm.k₁ (SA A.tm.k₁).tail, s2, clk, [],
        by simp; omega, hev⟩
    | query qf n =>
      have hst1 := tm2_step_eq p (.inl l) (vA, ret0, expOut, false, none)
        (simStk SA [] [] s2 (tk :: clk) []) (c' := ⟨some (.inr (.inl 4)),
          (vA, some l, expOut, false, none), simStk SA [] [] s2 clk []⟩) <| by
        simp [p, simProg, TM2.stepAux, simStk, simStk_upd3, hpl]
      have herr4 : ∀ (s2b : List Bool),
          TM2.step p ⟨some (.inr (.inl 4)), (vA, some l, expOut, false, none),
            simStk SA [] [] s2 clk []⟩ = some ⟨some (.inr (.inr ⟨0, hcK⟩)),
            (A.tm.initialState, none, false, false, none), simStk SA [] [] s2b clk []⟩ →
          s2b.length ≤ s2.length →
          ∃ s ≤ (tk :: clk).length * (2 * (simSumA A SA + (tk :: clk).length + s2.length) + 4) + 2,
            ∃ SA' s2' s3' s4', simSumA A SA' + s2'.length + s3'.length + s4'.length ≤
                simSumA A SA + (tk :: clk).length + s2.length ∧
              (flip bind (TM2.step p))^[s] (some ⟨some (.inl l), (vA, ret0, expOut, false, none),
                simStk SA [] [] s2 (tk :: clk) []⟩) = some ⟨some (.inr (.inr ⟨0, hcK⟩)),
                (A.tm.initialState, none, false, false, none), simStk SA' [] [] s2' s3' s4'⟩ :=
        fun s2b hst2 hle ↦ (exists_iterate_step hst1 ⟨1, le_rfl, hst2⟩).elim fun s ⟨hs, hev⟩ ↦
          ⟨s, hs.trans (by omega), SA, s2b, clk, [], by simp; omega, hev⟩
      rcases s2 with _ | ⟨_ | _, _ | ⟨ans, rest⟩⟩
      · exact herr4 [] (tm2_step_eq p _ _ _ <| by
          simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, simIsInr]) le_rfl
      · exact herr4 [] (tm2_step_eq p _ _ _ <| by
          simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, simIsInr]) (by simp)
      · exact herr4 (ans :: rest) (tm2_step_eq p _ _ _ <| by
          simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, simIsInr]) (by simp)
      · exact herr4 [] (tm2_step_eq p _ _ _ <| by
          simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, simIsInr]) (by simp)
      · have hst2 := tm2_step_eq p (.inr (.inl 4)) (vA, some l, expOut, false, none)
          (simStk SA [] [] (true :: ans :: rest) clk []) (c' := ⟨some (.inr (.inl 5)),
            (vA, some l, expOut, ans, none), simStk SA [] [] rest clk []⟩) <| by
          simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, simIsInr]
        have hqm := simStep_qMatch A cK hcK eK aOpt gOpt l expOut ans vA SA rest clk []
        cases hm : matchQueryStream A.tm.queryAlpha (SA A.tm.kq) rest with
        | none =>
          rw [hm] at hqm; rcases hqm with ⟨sm, hsm, SA', s2', buf', hsum, hevm⟩
          rcases exists_iterate_step hst1 (exists_iterate_step hst2 ⟨sm, hsm, hevm⟩)
            with ⟨s, hs, hev⟩
          have hexp := Nat.add_one_mul clk.length
            (2 * (simSumA A SA + (clk.length + 1) + (rest.length + 1 + 1)) + 4)
          exact ⟨s, by simp only [List.length_cons] at *; omega, SA', s2', clk, buf',
            by simp at hsum ⊢; omega, by simpa [hm] using hev⟩
        | some rest' =>
          rw [hm] at hqm; rcases hqm with ⟨sm, hsm, hevm⟩; rw [List.append_nil] at hevm
          rcases simStep_qRestore A cK hcK eK aOpt gOpt l qf n hpl expOut ans vA
            (Function.update SA A.tm.kq []) rest' clk
            (((SA A.tm.kq).map A.tm.queryAlpha).reverse) with ⟨sr, hsr, hevr⟩
          have hkq_rest : Function.update (Function.update SA A.tm.kq []) A.tm.kq
              ((((SA A.tm.kq).map A.tm.queryAlpha).reverse).reverse.map A.tm.queryAlpha.symm ++
                Function.update SA A.tm.kq [] A.tm.kq) = SA := by
            simp only [List.reverse_reverse, List.map_map, Function.update_self, List.append_nil,
              Function.update_idem]
            rw [show A.tm.queryAlpha.symm ∘ A.tm.queryAlpha = id from
              funext A.tm.queryAlpha.symm_apply_apply, List.map_id, Function.update_eq_self]
          rw [hkq_rest] at hevr
          have hrest_le : rest'.length ≤ rest.length := by
            have haux : ∀ u r r', matchQueryStream A.tm.queryAlpha u r = some r' →
                r'.length ≤ r.length := fun u ↦ by
              induction u with
              | nil =>
                rintro (_ | ⟨_ | _, bs⟩) r' h <;> simp only [matchQueryStream, reduceCtorEq,
                  Option.some.injEq] at h; subst h; simp
              | cons c cs ihu =>
                rintro (_ | ⟨_ | _, _ | ⟨b, bs⟩⟩) r' h <;> simp only [matchQueryStream,
                  reduceCtorEq] at h
                split_ifs at h; exact (ihu bs r' h).trans (by simp; omega)
            exact haux _ _ _ hm
          have hkq_le : (SA A.tm.kq).length ≤ simSumA A SA := by
            simpa [simSumA] using Finset.single_le_sum (f := fun k : A.tm.K ↦ (SA k).length)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ A.tm.kq)
          rcases ih n (some n) (qf vA ans) SA rest'
            with ⟨si, hsi, SA', s2', s3', s4', hsumi, hevi⟩
          rcases exists_iterate_step hst1 (exists_iterate_step hst2
            (exists_iterate_trans ⟨sm, hsm, hevm⟩
              (exists_iterate_trans ⟨sr, hsr, hevr⟩ ⟨si, hsi, hevi⟩))) with ⟨s, hs, hev⟩
          have hmul := Nat.mul_le_mul_left clk.length (show
            2 * (simSumA A SA + clk.length + rest'.length) + 4 ≤
            2 * (simSumA A SA + (clk.length + 1) + (rest.length + 1 + 1)) + 4 by omega)
          have hexp := Nat.add_one_mul clk.length
            (2 * (simSumA A SA + (clk.length + 1) + (rest.length + 1 + 1)) + 4)
          refine ⟨s, ?_, SA', s2', s3', s4', by simp at hsumi ⊢; omega, by simpa [hm] using hev⟩
          simp only [List.length_reverse, List.length_map, List.length_cons] at hsr hs ⊢; omega
private noncomputable def simRunTM2 (A : AtomicOracleTM O ea encodeBool f) :
    TM2ComputableInPolyTime (encodeProdList (encodeProdList ea (id : List Bool → List Bool))
        (id : List Bool → List Bool)) encodeBool (fun p : (α × List Bool) × List Bool ↦
      match p.2 with
      | [] => false
      | expOut :: rem => runSim A expOut p.1.2 A.tm.main A.tm.initialState
          (A.tm.initList ((ea p.1.1).map A.inputAlphabet.invFun)).stk rem) := by
  let _ := A.tm.KDecidableEq; let _ := A.tm.KFin; let _ := A.tm.ΛFin
  let _ := A.tm.σFin; let _ := A.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ A.inputAlphabet
  let cK := Fintype.card (SimK A.tm.K); have hcK : 0 < cK := Fintype.card_pos_iff.mpr ⟨.inr 0⟩
  let eK : Fin cK ≃ SimK A.tm.K := (Fintype.equivFin (SimK A.tm.K)).symm
  let aOpt := sampleOpt αΓ; let gOpt := sampleOpt (A.tm.Γ A.tm.k₀)
  let p := simProg A cK hcK eK aOpt gOpt
  let v₀ : Simσ A.tm.σ A.tm.Λ αΓ := (A.tm.initialState, none, false, false, none)
  let X : Polynomial ℕ := Polynomial.X
  let pTime : Polynomial ℕ := (X + Polynomial.C 1) * (Polynomial.C 2 * X + Polynomial.C 4) +
    Polynomial.C 6 * X + Polynomial.C (cK + 12)
  have instΓk₀ : Fintype (simΓ A.tm.Γ αΓ (.inr 0)) :=
    inferInstanceAs (Fintype ((αΓ ⊕ Bool) ⊕ Bool))
  let tm' : FinTM2 :=
    { K := SimK A.tm.K, k₀ := .inr 0, k₁ := .inr 4, Γ := simΓ A.tm.Γ αΓ,
      Λ := SimΛ A.tm.Λ cK, main := .inr (.inl 0), σ := Simσ A.tm.σ A.tm.Λ αΓ,
      initialState := v₀, Γk₀Fin := instΓk₀, m := p }
  refine
    { tm := tm', inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
      time := pTime, outputsFun := fun ⟨⟨a, clk⟩, stream⟩ ↦ ?_ }
  let inList := encodeProdList (encodeProdList ea (id : List Bool → List Bool))
    (id : List Bool → List Bool) ((a, clk), stream)
  let outBit : Bool := match stream with
    | [] => false
    | expOut :: rem => runSim A expOut clk A.tm.main A.tm.initialState
        (A.tm.initList ((ea a).map A.inputAlphabet.invFun)).stk rem
  have hev_all : ∃ s ≤ pTime.eval inList.length, (flip bind (TM2.step p))^[s]
      (some (initList tm' inList)) = some (haltList tm' [outBit]) := by
    have hin_eq : inList = (ea a).map (Sum.inl ∘ Sum.inl) ++
        clk.map (Sum.inl ∘ Sum.inr) ++ stream.map Sum.inr := by
      simp [inList, encodeProdList_def, List.map_append, List.map_map, List.append_assoc]
    have hin_len : inList.length = (ea a).length + clk.length + stream.length := by
      simp [hin_eq, Nat.add_assoc]
    have hinit_eq : initList tm' inList =
        ⟨some (.inr (.inl 0)), v₀, simStk (fun _ ↦ []) inList [] [] [] []⟩ :=
      cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
    have hmkHalt : ∀ r : Bool, haltList tm' [r] =
        ⟨none, v₀, simStk (fun _ ↦ []) [] [] [] [] [r]⟩ := fun r ↦
      cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
    have hphase0 : ∀ (u : List ((αΓ ⊕ Bool) ⊕ Bool)) (s1 : List αΓ) (s3 s4 : List Bool),
        ∃ s ≤ u.length + 1, (flip bind (TM2.step p))^[s]
          (some ⟨some (.inr (.inl 0)), v₀, simStk (fun _ ↦ []) u s1 [] s3 s4⟩) =
          some ⟨some (.inr (.inl 1)), v₀, simStk (fun _ ↦ []) []
            ((u.filterMap fun | .inl (.inl x) => some x | _ => none).reverse ++ s1) []
            ((u.filterMap fun | .inl (.inr b) => some b | _ => none).reverse ++ s3)
            ((u.filterMap fun | .inr b => some b | _ => none).reverse ++ s4)⟩ := by
      intro u; induction u with
      | nil => intro s1 s3 s4; exact exists_iterate_step (tm2_step_eq p _ _ _ <| by
          simp [p, simProg, TM2.stepAux, simStk, simStk_upd0, v₀]) ⟨0, Nat.zero_le _, rfl⟩
      | cons w ws ih =>
        intro s1 s3 s4; rw [List.length_cons, Nat.add_right_comm]; rcases w with (x | b) | b
        · rcases ha' : aOpt with _ | d
          · have hs := sampleOpt_isSome x; rw [show sampleOpt αΓ = none from ha'] at hs; cases hs
          · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc,
              List.singleton_append]
            exact exists_iterate_step (tm2_step_eq p _ _ _ <| by
              simp [p, simProg, ha', TM2.stepAux, simStk, simStk_upd0, simStk_upd1, v₀])
              (ih (x :: s1) s3 s4)
        · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append]
          exact exists_iterate_step (tm2_step_eq p _ _ _ <| by
            simp [p, simProg, TM2.stepAux, simStk, simStk_upd0, simStk_upd3, v₀])
            (ih s1 (b :: s3) s4)
        · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append]
          exact exists_iterate_step (tm2_step_eq p _ _ _ <| by
            simp [p, simProg, TM2.stepAux, simStk, simStk_upd0, simStk_upd4, v₀])
            (ih s1 s3 (b :: s4))
    have hp0 := hphase0 inList [] [] []
    rw [show (inList.filterMap fun | .inl (.inl x) => some x | _ => none) = ea a by
          rw [hin_eq]; simp [List.filterMap_append, List.filterMap_map, Function.comp_def],
        show (inList.filterMap fun | .inl (.inr b) => some b | _ => none) = clk by
          rw [hin_eq]; simp [List.filterMap_append, List.filterMap_map, Function.comp_def],
        show (inList.filterMap fun | .inr b => some b | _ => none) = stream by
          rw [hin_eq]; simp [List.filterMap_append, List.filterMap_map, Function.comp_def],
        List.append_nil, List.append_nil, List.append_nil] at hp0
    rcases hp0 with ⟨s₀, hs₀, hev₀⟩
    let S_mid1 : ∀ k', List (simΓ A.tm.Γ αΓ k') :=
      simStk (fun _ ↦ []) [] [] [] clk.reverse stream.reverse
    have hp1_raw := exists_iterate_transferStmt p (.inr 1) (.inl A.tm.k₀) (by intro h; cases h)
      A.inputAlphabet.symm (fun s ↦ match s.2.2.2.2 with
        | some (.inl (.inl x)) => some (A.inputAlphabet.symm x) | _ => none)
      (fun o ↦ (A.tm.initialState, none, false, false, o.map (Sum.inl ∘ Sum.inl ∘ A.inputAlphabet)))
      v₀ (fun x ↦ by simp) rfl (.inr (.inl 1)) (some (.inr (.inl 2))) gOpt
      (fun y ↦ sampleOpt_isSome y) rfl S_mid1 (ea a).reverse []
    rw [show Function.update (Function.update S_mid1 (.inr 1) (ea a).reverse) (.inl A.tm.k₀) [] =
          simStk (fun _ ↦ []) [] (ea a).reverse [] clk.reverse stream.reverse by
          rw [simStk_upd1, simStk_updA, Function.update_eq_self],
        List.reverse_reverse, List.append_nil, simStk_upd1, simStk_updA] at hp1_raw
    rcases hp1_raw with ⟨s₁, hs₁, hev₁⟩
    let SA_init := Function.update (fun k : A.tm.K ↦ ([] : List (A.tm.Γ k))) A.tm.k₀
      ((ea a).map A.inputAlphabet.symm)
    have hSA_init_eq : SA_init = (A.tm.initList ((ea a).map A.inputAlphabet.invFun)).stk :=
      funext fun k ↦ by
        simp only [SA_init, BoolOracleFinTM2.initList_def, Equiv.invFun_as_coe]
        by_cases hk : k = A.tm.k₀ <;> [(subst hk; simp); simp [hk]]
    let S_mid2 : ∀ k', List (simΓ A.tm.Γ αΓ k') := simStk SA_init [] [] [] clk.reverse []
    have hp2_raw := exists_iterate_transferStmt p (.inr 4) (.inr 2) (by intro h; cases h) id
      (fun s ↦ match s.2.2.2.2 with | some (.inr b) => some b | _ => none)
      (fun o ↦ (A.tm.initialState, none, false, false, o.map Sum.inr)) v₀ (fun _ ↦ rfl) rfl
      (.inr (.inl 2)) (some (.inr (.inl 3))) (some false) (fun _ ↦ rfl) rfl S_mid2 stream.reverse []
    rw [show Function.update (Function.update S_mid2 (.inr 4) stream.reverse) (.inr 2) [] =
          simStk SA_init [] [] [] clk.reverse stream.reverse by rw [simStk_upd4, simStk_upd2],
        List.reverse_reverse, List.map_id, List.append_nil, simStk_upd4, simStk_upd2] at hp2_raw
    rcases hp2_raw with ⟨s₂, hs₂, hev₂⟩
    have hclk_rev : ∀ (c₁ c₂ : List Bool), c₁.length = c₂.length → ∀ (exp : Bool) (l : A.tm.Λ)
        (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (r : List Bool),
        runSim A exp c₁ l v S r = runSim A exp c₂ l v S r := by
      intro c₁; induction c₁ with
      | nil => intro c₂ hc _ _ _ _ _; cases c₂ <;> [rfl; simp at hc]
      | cons _ c₁ ih =>
        rintro (_ | ⟨_, c₂⟩) hc exp l v S r; · simp at hc
        · simp only [List.length_cons] at hc; have hc' : c₁.length = c₂.length := by omega
          simp only [runSim]; cases A.prog l with
          | push _ _ _ | peek _ _ _ | pop _ _ _ | load _ _ | branch _ _ _ | goto _ =>
            exact ih c₂ hc' _ _ _ _ _
          | halt => rfl
          | query _ _ =>
            rcases r with _ | ⟨_ | _, _ | ⟨ans, rest⟩⟩ <;> try rfl
            dsimp only; cases matchQueryStream A.tm.queryAlpha (S A.tm.kq) rest with
            | none => rfl | some rest' => exact ih c₂ hc' _ _ _ _ _
    have hsum_init : simSumA A SA_init = (ea a).length := by
      have hsp : ∀ k : A.tm.K, (SA_init k).length = if k = A.tm.k₀ then (ea a).length else 0 :=
        fun k ↦ by
          by_cases hk : k = A.tm.k₀
          · subst hk; simp [SA_init]
          · simp [SA_init, hk]
      simp [simSumA, hsp]
    rw [hinit_eq, hmkHalt outBit]; cases stream with
    | nil =>
      have hst3 := tm2_step_eq p (.inr (.inl 3)) v₀ (simStk SA_init [] [] [] clk.reverse [])
        (c' := ⟨some (.inr (.inr ⟨0, hcK⟩)), (A.tm.initialState, none, false, false, none),
          simStk SA_init [] [] [] clk.reverse []⟩) <| by
        simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, v₀]
      rcases simStep_drain A aOpt gOpt false SA_init [] [] [] clk.reverse [] with ⟨sd, hsd, hevd⟩
      rcases exists_iterate_trans ⟨s₀, le_rfl, hev₀⟩ (exists_iterate_trans ⟨s₁, le_rfl, hev₁⟩
        (exists_iterate_trans ⟨s₂, le_rfl, hev₂⟩
          (exists_iterate_step hst3 ⟨sd, le_rfl, hevd⟩))) with ⟨s, hs, hev⟩
      refine ⟨s, ?_, hev⟩
      simp only [pTime, X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, List.length_reverse, List.length_nil] at *
      rw [hsum_init] at hsd; change sd ≤ _ + cK + 1 at hsd; nlinarith [hin_len]
    | cons expOut rem =>
      have hst3 := tm2_step_eq p (.inr (.inl 3)) v₀
        (simStk SA_init [] [] (expOut :: rem) clk.reverse []) (c' := ⟨some (.inl A.tm.main),
          (A.tm.initialState, none, expOut, false, none),
          simStk SA_init [] [] rem clk.reverse []⟩) <| by
        simp [p, simProg, TM2.stepAux, simStk, simStk_upd2, v₀]
      rcases simStep_sim A cK hcK eK aOpt gOpt expOut clk.reverse A.tm.main none A.tm.initialState
        SA_init rem with ⟨ss, hss, SA', s2', s3', s4', hsums, hevs⟩
      have hres_eq : runSim A expOut clk.reverse A.tm.main A.tm.initialState SA_init rem = outBit :=
        (hclk_rev clk.reverse clk List.length_reverse expOut _ _ _ _).trans
          (by simp [outBit, hSA_init_eq])
      rcases simStep_drain A aOpt gOpt outBit SA' [] [] s2' s3' s4' with ⟨sd, hsd, hevd⟩
      rw [hres_eq] at hevs
      rcases exists_iterate_trans ⟨s₀, le_rfl, hev₀⟩ (exists_iterate_trans ⟨s₁, le_rfl, hev₁⟩
        (exists_iterate_trans ⟨s₂, le_rfl, hev₂⟩ (exists_iterate_step hst3
          (exists_iterate_trans ⟨ss, le_rfl, hevs⟩ ⟨sd, le_rfl, hevd⟩)))) with ⟨s, hs, hev⟩
      refine ⟨s, ?_, hev⟩
      simp only [pTime, X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, List.length_reverse, List.length_cons, List.length_nil] at *
      rw [hsum_init] at hss hsums; change sd ≤ _ + cK + 1 at hsd
      have hss_bound : ss ≤ (inList.length + 1) * (2 * inList.length + 4) + 2 := by
        have hmul := Nat.mul_le_mul (show clk.length ≤ inList.length + 1 by omega)
          (show 2 * ((ea a).length + clk.length + rem.length) + 4 ≤ 2 * inList.length + 4 by omega)
        omega
      omega
  exact ⟨⟨Classical.choose hev_all, by
    change (flip bind (TM2.step p))^[Classical.choose hev_all]
      (some (initList tm' (inList.map (Equiv.refl (tm'.Γ tm'.k₀)).invFun))) =
      some (haltList tm' ((encodeBool outBit).map (Equiv.refl (tm'.Γ tm'.k₁)).invFun))
    simpa [encodeBool, List.map_id] using (Classical.choose_spec hev_all).2⟩,
    (Classical.choose_spec hev_all).1⟩
end SimRunLemmas
/-! #### Main Query-Transcript Verification Theorems -/
/-- Deterministic query-transcript verification for decision-oracle polynomial-time machines:
every Boolean function `f : α → Bool` computable in polynomial time relative to an oracle
`O : List Bool → Bool` admits polynomial bounds `qT, qQ, qL` and an oracle-free polynomial-time
verifier `V : α × List Bool → Bool` such that `f x = b` iff there exists a fixed-width transcript
`t` of length `qT.eval |ea x|` accepted by `V`, claiming output `b`, and agreeing with `O` on all
`qQ.eval |ea x|` query slots (each of decoded length `≤ qL.eval |ea x|`). -/
theorem exists_transcript_verifier {O : List Bool → Bool} {α αΓ : Type} {ea : α → List αΓ}
    {f : α → Bool} (hM : OracleComputableInPolyTime O ea encodeBool f) :
    ∃ (qT qQ qL : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool V ∧
      (∀ x : α, ∀ t : List Bool, ∀ j < qQ.eval (ea x).length,
        (extractTranscriptQuery (qL.eval (ea x).length) t j).length ≤ qL.eval (ea x).length) ∧
      (∀ x : α, ∀ b : Bool, f x = b ↔
        ∃ t : List Bool, t.length = qT.eval (ea x).length ∧ V (x, t) = true ∧
          extractTranscriptOut t = b ∧ ∀ j < qQ.eval (ea x).length,
            O (extractTranscriptQuery (qL.eval (ea x).length) t j) =
              extractTranscriptAns (qL.eval (ea x).length) t j) := by
  rcases hM with ⟨M⟩; let A := M.toAtomic
  let _ := A.tm.Γk₀Fin; have _ : Finite αΓ := Finite.of_equiv _ A.inputAlphabet
  let qQ : Polynomial ℕ := A.time; let qL : Polynomial ℕ := Polynomial.X + A.time
  let qT : Polynomial ℕ := Polynomial.C 1 + qQ * (qL + Polynomial.C 3)
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let Vsim : (α × List Bool) × List Bool → Bool := fun p ↦ match p.2 with
    | [] => false
    | expOut :: rem => runSim A expOut p.1.2 A.tm.main A.tm.initialState
        (A.tm.initList ((ea p.1.1).map A.inputAlphabet.invFun)).stk rem
  have hVsim : ComputableInPolyTime (encodeProdList enc (id : List Bool → List Bool))
      encodeBool Vsim := computableInPolyTime_iff.mpr ⟨simRunTM2 A⟩
  have hclk : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ List.replicate (qQ.eval (ea p.1).length) true) :=
    ((pfst.comp (computableInPolyTime_evalPoly_unary ea qQ)).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  have hstream : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ extractTranscriptOut p.2 ::
        buildSimStream (qQ.eval (ea p.1).length) (qL.eval (ea p.1).length) p.2) :=
    ((computableInPolyTime_extractTranscriptOut ea).prodMk
      (computableInPolyTime_buildSimStream ea qQ qL)).comp computableInPolyTime_list_cons
  let V : α × List Bool → Bool := fun p ↦ Vsim ((p.1, List.replicate (qQ.eval (ea p.1).length)
    true), extractTranscriptOut p.2 ::
      buildSimStream (qQ.eval (ea p.1).length) (qL.eval (ea p.1).length) p.2)
  refine ⟨qT, qQ, qL, V, ((pfst.prodMk hclk).prodMk hstream).comp hVsim,
    fun x t j _ ↦ length_extractTranscriptQuery_le _ t j, fun x b ↦ ?_⟩
  let Q := qQ.eval (ea x).length; let L := qL.eval (ea x).length
  have hqT_eq : qT.eval (ea x).length = transcriptLength Q L := by
    simp [qT, Q, L, transcriptLength, transcriptSlotWidth]
  constructor
  · intro hfb; have hout := A.outputsFun x; let inA := (ea x).map A.inputAlphabet.invFun
    let recs := traceQueries A hout.steps (A.tm.initList inA)
    have hrecs_len : recs.length ≤ Q := (length_traceQueries_le A _ _).trans hout.steps_le_m
    have hinit_le : ((A.tm.initList inA).stk A.tm.kq).length ≤ (ea x).length := by
      have hlen_cast : ∀ (k : A.tm.K) (h : k = A.tm.k₀),
          (h ▸ inA : List (A.tm.Γ k)).length = inA.length := by rintro _ rfl; rfl
      simp only [BoolOracleFinTM2.initList_def]; split_ifs with hk
      · rw [hlen_cast A.tm.kq hk]; simp [inA]
      · simp
    have hrecs_spec : ∀ r ∈ recs, O r.2 = r.1 ∧ r.2.length ≤ L :=
      traceQueries_spec A hout.steps (A.tm.initList inA) L fun t ht c' hc' ↦ by
        have h1 := A.tm.length_iterate_step_stk_le O t hc' A.tm.kq
        have hmul : t * A.tm.stepPushBound ≤ t := by
          simpa using Nat.mul_le_mul_left t A.stepPushBound_le_one
        have hts : t ≤ A.time.eval (ea x).length := ht.trans hout.steps_le_m
        simp only [L, qL, Polynomial.eval_add, Polynomial.eval_X]; omega
    let t := encodeTranscript Q L b recs (O [])
    refine ⟨t, by rw [hqT_eq]; exact length_encodeTranscript fun r hr ↦ (hrecs_spec r hr).2, ?_,
      extractTranscriptOut_encodeTranscript Q L b recs (O []), fun j hj ↦ ?_⟩
    · change runSim A (extractTranscriptOut t) (List.replicate Q true) A.tm.main A.tm.initialState
        (A.tm.initList inA).stk (buildSimStream Q L t) = true
      rw [extractTranscriptOut_encodeTranscript,
        buildSimStream_encodeTranscript hrecs_len fun r hr ↦ (hrecs_spec r hr).2]
      exact runSim_complete A b hout.steps (List.replicate Q true)
        (by simpa [Q] using hout.steps_le_m) A.tm.main A.tm.initialState
        (A.tm.initList inA).stk A.tm.initialState
        (A.tm.haltList ((encodeBool (f x)).map A.outputAlphabet.invFun)).stk
        hout.evals_in_steps
        (by simp [BoolOracleFinTM2.haltList_def, encodeBool, hfb, Equiv.invFun_as_coe])
    · rw [extractTranscriptQuery_encodeTranscript (fun r hr ↦ (hrecs_spec r hr).2) hj,
        extractTranscriptAns_encodeTranscript (fun r hr ↦ (hrecs_spec r hr).2) hj]
      cases hget : recs[j]? with
      | none => rfl | some r => exact (hrecs_spec r (List.mem_of_getElem? hget)).1
  · rintro ⟨t, _, hVt, hout_t, hO⟩
    let recs : List (Bool × List Bool) := (List.range Q).filterMap fun j ↦
      if extractTranscriptActive L t j then
        some (extractTranscriptAns L t j, extractTranscriptQuery L t j) else none
    have hstream_eq : buildSimStream Q L t = recs.flatMap (fun r ↦ encodeQueryRecord r.1 r.2) :=
      let rec hgen : ∀ l : List ℕ, (l.flatMap fun j ↦ if extractTranscriptActive L t j then
            encodeQueryRecord (extractTranscriptAns L t j) (extractTranscriptQuery L t j) else [])
          = (l.filterMap fun j ↦ if extractTranscriptActive L t j then
            some (extractTranscriptAns L t j, extractTranscriptQuery L t j) else none).flatMap
            (fun r ↦ encodeQueryRecord r.1 r.2)
        | [] => rfl | j :: js => by cases ha : extractTranscriptActive L t j <;> simp [ha, hgen js]
      hgen (List.range Q)
    have hOrecs : ∀ r ∈ recs, O r.2 = r.1 := fun r hr ↦ by
      simp only [recs, List.mem_filterMap, List.mem_range] at hr
      rcases hr with ⟨j, hj, hif⟩; by_cases ha : extractTranscriptActive L t j = true
      · simp only [ha, ↓reduceIte, Option.some.injEq] at hif; subst hif; exact hO j hj
      · simp [ha] at hif
    change runSim A (extractTranscriptOut t) (List.replicate Q true) A.tm.main A.tm.initialState
      (A.tm.initList ((ea x).map A.inputAlphabet.invFun)).stk (buildSimStream Q L t) = true at hVt
    rw [hout_t, hstream_eq] at hVt
    rcases runSim_sound A b (List.replicate Q true) A.tm.main A.tm.initialState
        (A.tm.initList ((ea x).map A.inputAlphabet.invFun)).stk recs hOrecs hVt
        with ⟨s, _, v', S', hev, hk1⟩
    have huniq := evalsTo_some_unique ⟨s, hev⟩ (A.outputsFun x).toEvalsTo rfl rfl
    have hstk : S' A.tm.k₁ = ((encodeBool (f x)).map A.outputAlphabet.invFun) := by
      simpa [BoolOracleFinTM2.haltList_def] using congrArg (fun c : A.tm.Cfg ↦ c.stk A.tm.k₁) huniq
    rw [hk1] at hstk
    have hstk' : [b].map A.outputAlphabet.symm = (encodeBool (f x)).map A.outputAlphabet.symm := by
      simpa [Equiv.invFun_as_coe] using hstk
    exact (List.cons.inj (List.map_injective_iff.mpr
      A.outputAlphabet.symm.injective hstk')).1.symm
/-- Specialized deterministic query-transcript characterization for accepting (`f x = true`) runs,
with the output-bit check folded into the polynomial-time verifier. -/
theorem exists_bool_transcript_verifier {O : List Bool → Bool} {α αΓ : Type} {ea : α → List αΓ}
    {f : α → Bool} (hM : OracleComputableInPolyTime O ea encodeBool f) :
    ∃ (qT qQ qL : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool V ∧
      (∀ x : α, ∀ t : List Bool, ∀ j < qQ.eval (ea x).length,
        (extractTranscriptQuery (qL.eval (ea x).length) t j).length ≤ qL.eval (ea x).length) ∧
      (∀ x : α, f x = true ↔
        ∃ t : List Bool, t.length = qT.eval (ea x).length ∧ V (x, t) = true ∧
          ∀ j < qQ.eval (ea x).length,
            O (extractTranscriptQuery (qL.eval (ea x).length) t j) =
              extractTranscriptAns (qL.eval (ea x).length) t j) := by
  rcases exists_transcript_verifier hM with ⟨qT, qQ, qL, V, hVP, hqlen, hiff⟩
  rcases hM with ⟨M⟩; let _ := M.tm.Γk₀Fin; have _ : Finite αΓ := Finite.of_equiv _ M.inputAlphabet
  refine ⟨qT, qQ, qL, fun p ↦ V p && extractTranscriptOut p.2,
    hVP.and (computableInPolyTime_extractTranscriptOut ea), hqlen, fun x ↦ (hiff x true).trans ?_⟩
  exact ⟨fun ⟨t, ht, hVt, hout, hO⟩ ↦ ⟨t, ht, by simp [hVt, hout], hO⟩,
    fun ⟨t, ht, hVt, hO⟩ ↦ by simp only [Bool.and_eq_true] at hVt; exact ⟨t, ht, hVt.1, hVt.2, hO⟩⟩
end Computability
