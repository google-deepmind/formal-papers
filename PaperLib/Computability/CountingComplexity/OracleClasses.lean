module

public import PaperLib.Computability.CountingComplexity.Oracle
public import PaperLib.Computability.CountingComplexity.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.PolynomialTime.Defs
import all PaperLib.Computability.Complexity.PolynomialTime.Basic
import all PaperLib.Computability.CountingComplexity.Basic
import all PaperLib.Computability.CountingComplexity.Oracle
import all PaperLib.Computability.CountingComplexity.OracleTranscript

/-!
# Relativized Complexity Classes, Oracle Combinators, and the Polynomial Hierarchy

Develops the polynomial-time combinator calculus for decision-oracle and function-oracle
multi-stack Turing machines (`OracleComputableInPolyTime`, `FuncOracleComputableInPolyTime`),
defines relativized decision classes (`InPOracle`, `InNPOracle`, `InPOracleClass`,
`InNPOracleClass`), polynomial-time Turing reductions (`PolyTimeTuringReducible`,
`FuncPolyTimeTuringReducible`), and the recursive oracle polynomial hierarchy (`InSigmaP`,
`InPiP`, `InPH`, `IsPHHardTuring`), proving composition, pairing, inlining
($\mathrm{P}^{\mathrm{P}^A} = \mathrm{P}^A$, $\mathrm{NP}^{\mathrm{P}^A} = \mathrm{NP}^A$),
complement invariance, monotonicity, downward Karp closure, and non-vacuity witnesses.

## Main declarations
- **Oracle combinators**: `ComputableInPolyTime.{toOracle,toFuncOracle}`,
  `OracleComputableInPolyTime.{of_oracle_eq,comp,prodMk,singleQuery,inline,comp_not_oracle}`,
  `OracleComputableInPolyTime.{not,and,or,ite}`,
  `FuncOracleComputableInPolyTime.{of_oracle_eq,comp,prodMk,singleQuery}`.
- **Relativized classes & $\mathrm{PH}$**: `setOracle`, `langOracle`, `funcOracle`, `InPOracle`,
  `InNPOracle`, `inNPOracle_iff_le`, `InPOracleClass`, `InNPOracleClass`,
  `PolyTimeTuringReducible`, `FuncPolyTimeTuringReducible`, `InSigmaP`, `InPiP`, `InPH`,
  `IsPHHardTuring`.
- **Closure, transfer & witnesses**:
  `InPOracle.{of_inP,trans,compl,compl_oracle,of_manyOneReducible,inNPOracle}`,
  `InNPOracle.{compl_oracle,of_inPOracle_oracle,of_inP,of_inNP,of_manyOneReducible}`,
  `PolyTimeTuringReducible.{of_manyOneReducible,trans}`,
  `IsPHHardTuring.{of_turingReducible,of_manyOneReducible}`, `inSigmaP_one_iff_inNP`,
  `inSigmaP_mono`, `inSigmaP_of_manyOneReducible`, `inPH_of_manyOneReducible`,
  `inPOracle_self`, `inSigmaP_zero_empty`, `inPH_empty`, `exists_inPOracle_witness`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/
public section
/-! ### Section 1: Internal Oracle Machine Bridges, Lifting, Atomic Normal Form, and Inlining -/
namespace Turing
open Computability StateTransition

private def OracleTM2.Stmt.toBase {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    OracleTM2.Stmt Γ Λ σ kq → BaseOracleStmt Γ Λ σ kq none
  | .push k f q => .push k f q.toBase | .peek k f q => .peek k f q.toBase
  | .pop k f q => .pop k f q.toBase | .load a q => .load a q.toBase
  | .branch c q₁ q₂ => .branch c q₁.toBase q₂.toBase | .goto l => .goto l
  | .halt => .halt | .query f q => .dquery f q.toBase
private def BaseOracleStmt.toOracle {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    BaseOracleStmt Γ Λ σ kq none → OracleTM2.Stmt Γ Λ σ kq
  | .push k f q => .push k f q.toOracle | .peek k f q => .peek k f q.toOracle
  | .pop k f q => .pop k f q.toOracle | .load a q => .load a q.toOracle
  | .branch c q₁ q₂ => .branch c q₁.toOracle q₂.toOracle | .goto l => .goto l
  | .halt => .halt | .dquery f q => .query f q.toOracle | .fquery q => q.toOracle
private lemma OracleTM2.Stmt.stepAux_toBase {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} {kq : K} (O : List Bool → Bool) (Of : List Bool → List Bool) (qA : Γ kq ≃ Bool)
    (aA : ∀ k, (none : Option K) = some k → Γ k ≃ Bool) (s : OracleTM2.Stmt Γ Λ σ kq) (v : σ)
    (S : ∀ k, List (Γ k)) : s.toBase.stepAux O Of qA aA v S = OracleTM2.stepAux O qA s v S := by
  induction s generalizing v S with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih | query _ _ ih => exact ih _ _
  | branch c _ _ ih₁ ih₂ =>
    simp only [toBase, BaseOracleStmt.stepAux, OracleTM2.stepAux_branch]
    cases c v <;> [exact ih₂ _ _; exact ih₁ _ _]
  | goto _ | halt => rfl
private lemma BaseOracleStmt.stepAux_toOracle {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} {kq : K} (O : List Bool → Bool) (Of : List Bool → List Bool) (qA : Γ kq ≃ Bool)
    (aA : ∀ k, (none : Option K) = some k → Γ k ≃ Bool) (s : BaseOracleStmt Γ Λ σ kq none) (v : σ)
    (S : ∀ k, List (Γ k)) : OracleTM2.stepAux O qA s.toOracle v S = s.stepAux O Of qA aA v S := by
  induction s generalizing v S with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih | dquery _ _ ih | fquery _ ih =>
    exact ih _ _
  | branch c _ _ ih₁ ih₂ =>
    simp only [toOracle, OracleTM2.stepAux_branch, BaseOracleStmt.stepAux]
    cases c v <;> [exact ih₂ _ _; exact ih₁ _ _]
  | goto _ | halt => rfl
private noncomputable def BoolOracleTM2ComputableInPolyTime.toBase {O : List Bool → Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : BoolOracleTM2ComputableInPolyTime O ea eb f) :
    BaseOracleMachine ea eb f O (fun _ ↦ []) false :=
  { K := h.tm.K, KDecEq := h.tm.KDecidableEq, KFin := h.tm.KFin, k₀ := h.tm.k₀,
    k₁ := h.tm.k₁, kq := h.tm.kq, ka := none, hka := rfl, hkq_ne_ka := (by simp), Γ := h.tm.Γ,
    Γk₀Fin := h.tm.Γk₀Fin, qA := h.tm.queryAlpha, aA := (fun _ hk ↦ by cases hk),
    Λ := h.tm.Λ, σ := h.tm.σ, ΛFin := h.tm.ΛFin, σFin := h.tm.σFin,
    main := h.tm.main, v₀ := h.tm.initialState, m := fun l ↦ (h.tm.m l).toBase,
    inA := h.inputAlphabet, outA := h.outputAlphabet, time := h.time, outB := h.outputBoundPoly,
    len_out := h.length_output_le,
    run := fun a ↦ by
      have hout := h.outputsFun a
      have hstep : BaseOracleStmt.step O (fun _ ↦ []) h.tm.queryAlpha (fun _ hk ↦ by cases hk)
          (fun l ↦ (h.tm.m l).toBase) = h.tm.step O := funext fun c ↦ by
        rcases c with ⟨_ | l, v, S⟩; · rfl
        · exact congrArg some (OracleTM2.Stmt.stepAux_toBase O _ h.tm.queryAlpha
            (fun _ hk ↦ by cases hk) (h.tm.m l) v S)
      exact ⟨hout.steps, hout.steps_le_m, by rw [hstep]; exact hout.evals_in_steps⟩ }
private noncomputable def BaseOracleMachine.toOracleTM2 {O : List Bool → Bool}
    {Of : List Bool → List Bool} {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (G : BaseOracleMachine ea eb f O Of false) :
    BoolOracleTM2ComputableInPolyTime O ea eb f := by
  cases G with
  | @mk K KDecEq KFin k₀ k₁ kq ka hka _ Γ Γk₀Fin qA aA Λ σ ΛFin σFin main v₀ m inA outA time _ _
      run =>
    cases ka with | some _ => simp at hka | none =>
      refine
        { tm := {
            K := K, KDecidableEq := KDecEq, KFin := KFin, k₀ := k₀, k₁ := k₁, kq := kq,
            Γ := Γ, Γk₀Fin := Γk₀Fin, queryAlpha := qA, Λ := Λ, ΛFin := ΛFin, main := main,
            σ := σ, σFin := σFin, initialState := v₀, m := fun l ↦ (m l).toOracle },
          inputAlphabet := inA, outputAlphabet := outA, time := time, outputsFun := fun a ↦ ?_ }
      have hstep : OracleTM2.step O qA (fun l ↦ (m l).toOracle) =
          BaseOracleStmt.step O Of qA aA m := funext fun c ↦ by
        rcases c with ⟨_ | l, v, S⟩; · rfl
        · exact congrArg some (BaseOracleStmt.stepAux_toOracle O Of qA aA (m l) v S)
      have hr := run a
      exact ⟨⟨Classical.choose hr, by
        change (flip bind (OracleTM2.step O qA _))^[Classical.choose hr] _ = _
        rw [hstep]; exact (Classical.choose_spec hr).2⟩, (Classical.choose_spec hr).1⟩
private def FuncOracleTM2.Stmt.toBase {K : Type} {Γ : K → Type} {Λ σ : Type} {kq ka : K} :
    FuncOracleTM2.Stmt Γ Λ σ kq ka → BaseOracleStmt Γ Λ σ kq (some ka)
  | .push k f q => .push k f q.toBase | .peek k f q => .peek k f q.toBase
  | .pop k f q => .pop k f q.toBase | .load a q => .load a q.toBase
  | .branch c q₁ q₂ => .branch c q₁.toBase q₂.toBase | .goto l => .goto l
  | .halt => .halt | .fquery q => .fquery q.toBase
private def BaseOracleStmt.toFuncOracle {K : Type} {Γ : K → Type} {Λ σ : Type} {kq ka : K} :
    BaseOracleStmt Γ Λ σ kq (some ka) → FuncOracleTM2.Stmt Γ Λ σ kq ka
  | .push k f q => .push k f q.toFuncOracle | .peek k f q => .peek k f q.toFuncOracle
  | .pop k f q => .pop k f q.toFuncOracle | .load a q => .load a q.toFuncOracle
  | .branch c q₁ q₂ => .branch c q₁.toFuncOracle q₂.toFuncOracle | .goto l => .goto l
  | .halt => .halt | .dquery f q => .load (fun v ↦ f v false) q.toFuncOracle
  | .fquery q => .fquery q.toFuncOracle
private lemma FuncOracleTM2.Stmt.stepAux_toBase {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} {kq ka : K} (Od : List Bool → Bool) (Of : List Bool → List Bool) (qA : Γ kq ≃ Bool)
    (aA : ∀ k, (some ka : Option K) = some k → Γ k ≃ Bool) (s : FuncOracleTM2.Stmt Γ Λ σ kq ka)
    (v : σ) (S : ∀ k, List (Γ k)) :
    s.toBase.stepAux Od Of qA aA v S = FuncOracleTM2.stepAux Of qA (aA ka rfl) s v S := by
  induction s generalizing v S with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih | fquery _ ih => exact ih _ _
  | branch c _ _ ih₁ ih₂ =>
    simp only [toBase, BaseOracleStmt.stepAux, FuncOracleTM2.stepAux_branch]
    cases c v <;> [exact ih₂ _ _; exact ih₁ _ _]
  | goto _ | halt => rfl
private lemma BaseOracleStmt.stepAux_toFuncOracle {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} {kq ka : K} (Of : List Bool → List Bool) (qA : Γ kq ≃ Bool)
    (aA : ∀ k, (some ka : Option K) = some k → Γ k ≃ Bool) (s : BaseOracleStmt Γ Λ σ kq (some ka))
    (v : σ) (S : ∀ k, List (Γ k)) :
    FuncOracleTM2.stepAux Of qA (aA ka rfl) s.toFuncOracle v S =
      s.stepAux (fun _ ↦ false) Of qA aA v S := by
  induction s generalizing v S with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih | dquery _ _ ih | fquery _ ih =>
    exact ih _ _
  | branch c _ _ ih₁ ih₂ =>
    simp only [toFuncOracle, FuncOracleTM2.stepAux_branch, BaseOracleStmt.stepAux]
    cases c v <;> [exact ih₂ _ _; exact ih₁ _ _]
  | goto _ | halt => rfl
private noncomputable def FuncOracleTM2ComputableInPolyTime.toBase {O : List Bool → List Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : FuncOracleTM2ComputableInPolyTime O ea eb f) (B : Polynomial ℕ)
    (hB : ∀ w, (O w).length ≤ B.eval w.length) :
    BaseOracleMachine ea eb f (fun _ ↦ false) O true := by
  let aA : ∀ k, (some h.tm.ka : Option h.tm.K) = some k → h.tm.Γ k ≃ Bool := fun k hk ↦
    (Equiv.cast (by cases Option.some.inj hk; rfl)).trans h.tm.answerAlpha
  refine
    { K := h.tm.K, KDecEq := h.tm.KDecidableEq, KFin := h.tm.KFin, k₀ := h.tm.k₀,
      k₁ := h.tm.k₁, kq := h.tm.kq, ka := some h.tm.ka, hka := rfl,
      hkq_ne_ka := fun hk ↦ h.tm.kq_ne_ka (Option.some.inj hk).symm, Γ := h.tm.Γ,
      Γk₀Fin := h.tm.Γk₀Fin, qA := h.tm.queryAlpha, aA := aA, Λ := h.tm.Λ, σ := h.tm.σ,
      ΛFin := h.tm.ΛFin, σFin := h.tm.σFin, main := h.tm.main, v₀ := h.tm.initialState,
      m := fun l ↦ (h.tm.m l).toBase, inA := h.inputAlphabet, outA := h.outputAlphabet,
      time := h.time, outB := h.outputBoundPoly B, len_out := h.length_output_le B hB,
      run := fun a ↦ ?_ }
  have hout := h.outputsFun a
  have hstep : BaseOracleStmt.step (fun _ ↦ false) O h.tm.queryAlpha aA
      (fun l ↦ (h.tm.m l).toBase) = h.tm.step O := funext fun c ↦ by
    rcases c with ⟨_ | l, v, S⟩; · rfl
    · exact congrArg some (FuncOracleTM2.Stmt.stepAux_toBase _ O h.tm.queryAlpha aA (h.tm.m l) v S)
  exact ⟨hout.steps, hout.steps_le_m, by rw [hstep]; exact hout.evals_in_steps⟩
private noncomputable def BaseOracleMachine.toFuncOracleTM2 {O : List Bool → List Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (G : BaseOracleMachine ea eb f (fun _ ↦ false) O true) :
    FuncOracleTM2ComputableInPolyTime O ea eb f := by
  cases G with
  | @mk K KDecEq KFin k₀ k₁ kq ka hka hkq Γ Γk₀Fin qA aA Λ σ ΛFin σFin main v₀ m inA outA time _ _
      run =>
    cases ka with | none => simp at hka | some ka =>
      refine
        { tm := {
            K := K, KDecidableEq := KDecEq, KFin := KFin, k₀ := k₀, k₁ := k₁, kq := kq,
            ka := ka, kq_ne_ka := fun h ↦ hkq (congrArg some h.symm), Γ := Γ, Γk₀Fin := Γk₀Fin,
            queryAlpha := qA, answerAlpha := aA ka rfl, Λ := Λ, ΛFin := ΛFin, main := main,
            σ := σ, σFin := σFin, initialState := v₀, m := fun l ↦ (m l).toFuncOracle },
          inputAlphabet := inA, outputAlphabet := outA, time := time, outputsFun := fun a ↦ ?_ }
      have hstep : FuncOracleTM2.step O qA (aA ka rfl) (fun l ↦ (m l).toFuncOracle) =
          BaseOracleStmt.step (fun _ ↦ false) O qA aA m := funext fun c ↦ by
        rcases c with ⟨_ | l, v, S⟩; · rfl
        · exact congrArg some (BaseOracleStmt.stepAux_toFuncOracle O qA aA (m l) v S)
      have hr := run a
      exact ⟨⟨Classical.choose hr, by
        change (flip bind (FuncOracleTM2.step O qA (aA ka rfl) _))^[Classical.choose hr] _ = _
        rw [hstep]; exact (Classical.choose_spec hr).2⟩, (Classical.choose_spec hr).1⟩
private def TM2.Stmt.toBase {K : Type} {Γ : K → Type} {Λ σ : Type} {ka : Option (K ⊕ Bool)} :
    TM2.Stmt Γ Λ σ → BaseOracleStmt (Sum.elim Γ fun _ : Bool ↦ Bool) Λ σ (.inr false) ka
  | .push k f q => .push (.inl k) f q.toBase | .peek k f q => .peek (.inl k) f q.toBase
  | .pop k f q => .pop (.inl k) f q.toBase | .load a q => .load a q.toBase
  | .branch c q₁ q₂ => .branch c q₁.toBase q₂.toBase | .goto l => .goto l | .halt => .halt
private def padTM2Stk {K : Type} {Γ : K → Type} (S : ∀ k, List (Γ k)) :
    ∀ k' : K ⊕ Bool, List (Sum.elim Γ (fun _ : Bool ↦ Bool) k') | .inl k => S k | .inr _ => []
private lemma padTM2Stk_update {K : Type} [DecidableEq K] {Γ : K → Type} (S : ∀ k, List (Γ k))
    (k : K) (u : List (Γ k)) :
    Function.update (padTM2Stk S) (.inl k) u = padTM2Stk (Function.update S k u) :=
  funext fun k' ↦ by
    rcases k' with j | _ <;> dsimp only [Function.update, padTM2Stk]
    · by_cases h : j = k <;> [ (subst h; simp); simp [h] ]
    · simp
private lemma TM2.Stmt.stepAux_toBase {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {ka : Option (K ⊕ Bool)} (Od : List Bool → Bool) (Of : List Bool → List Bool)
    (aA : ∀ k, ka = some k → Sum.elim Γ (fun _ : Bool ↦ Bool) k ≃ Bool) (s : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    (s.toBase (ka := ka)).stepAux Od Of (Equiv.refl Bool) aA v (padTM2Stk S) =
      ⟨(TM2.stepAux s v S).l, (TM2.stepAux s v S).var, padTM2Stk (TM2.stepAux s v S).stk⟩ := by
  induction s generalizing v S with
  | push k f q ih =>
    exact (congrArg (BaseOracleStmt.stepAux Od Of (Equiv.refl Bool) aA q.toBase v)
      (padTM2Stk_update S k (f v :: S k))).trans (ih v (Function.update S k (f v :: S k)))
  | peek _ _ _ ih | load _ _ ih => exact ih _ S
  | pop k f q ih =>
    exact (congrArg (BaseOracleStmt.stepAux Od Of (Equiv.refl Bool) aA q.toBase (f v (S k).head?))
      (padTM2Stk_update S k (S k).tail)).trans
      (ih (f v (S k).head?) (Function.update S k (S k).tail))
  | branch c _ _ ih₁ ih₂ =>
    simp only [toBase, BaseOracleStmt.stepAux, TM2.stepAux]
    cases c v <;> [exact ih₂ _ _; exact ih₁ _ _]
  | goto _ | halt => rfl

private noncomputable def TM2ComputableInPolyTime.toBase {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} (Od : List Bool → Bool) (Of : List Bool → List Bool)
    (isFunc : Bool) (h : TM2ComputableInPolyTime ea eb f) :
    BaseOracleMachine ea eb f Od Of isFunc := by
  let _ := h.tm.kDecidableEq; let _ := h.tm.kFin; let _ := h.tm.ΛFin
  let _ := h.tm.σFin; let _ := h.tm.Γk₀Fin
  let ka : Option (h.tm.K ⊕ Bool) := if isFunc then some (.inr true) else none
  let aA : ∀ k, ka = some k → Sum.elim h.tm.Γ (fun _ : Bool ↦ Bool) k ≃ Bool := fun k hk ↦
    Equiv.cast (by
      have hkt : k = .inr true := by
        cases isFunc; · simp [ka] at hk
        · exact (Option.some.inj (by simpa [ka] using hk)).symm
      subst hkt; rfl)
  let liftC : TM2.Cfg h.tm.Γ h.tm.Λ h.tm.σ →
      TM2.Cfg (Sum.elim h.tm.Γ fun _ : Bool ↦ Bool) h.tm.Λ h.tm.σ :=
    fun c ↦ ⟨c.l, c.var, padTM2Stk c.stk⟩
  let m' : h.tm.Λ → BaseOracleStmt (Sum.elim h.tm.Γ fun _ : Bool ↦ Bool) h.tm.Λ h.tm.σ
      (.inr false) ka := fun l ↦ (h.tm.m l).toBase
  let bstep := BaseOracleStmt.step Od Of (Equiv.refl Bool) aA m'
  refine
    { K := h.tm.K ⊕ Bool, k₀ := .inl h.tm.k₀, k₁ := .inl h.tm.k₁, kq := .inr false, ka := ka,
      hka := by cases isFunc <;> rfl, hkq_ne_ka := by cases isFunc <;> simp [ka],
      Γ := Sum.elim h.tm.Γ fun _ ↦ Bool, Γk₀Fin := h.tm.Γk₀Fin, qA := Equiv.refl Bool, aA := aA,
      Λ := h.tm.Λ, σ := h.tm.σ, main := h.tm.main, v₀ := h.tm.initialState, m := m',
      inA := h.inputAlphabet, outA := h.outputAlphabet, time := h.time, outB := h.outputBoundPoly,
      len_out := h.length_output_le, run := fun a ↦ ?_ }
  have hiter : ∀ (t : ℕ) {c c' : TM2.Cfg h.tm.Γ h.tm.Λ h.tm.σ},
      (flip bind (TM2.step h.tm.m))^[t] (some c) = some c' →
      (flip bind bstep)^[t] (some (liftC c)) = some (liftC c') := fun t ↦ by
    induction t with
    | zero => intro _ _ hc; obtain rfl := Option.some.inj hc; rfl
    | succ t ih =>
      intro c c' hc; rcases c with ⟨_ | l, v, S⟩
      · rw [Function.iterate_succ_apply] at hc
        change (flip bind (TM2.step h.tm.m))^[t] none = some c' at hc
        rw [iterate_bind_none] at hc; cases hc
      · have hst : TM2.step h.tm.m ⟨some l, v, S⟩ = some (TM2.stepAux (h.tm.m l) v S) := rfl
        rw [iterate_bind_some_step (TM2.step h.tm.m) t hst] at hc
        have hs : bstep (liftC ⟨some l, v, S⟩) = some (liftC (TM2.stepAux (h.tm.m l) v S)) :=
          congrArg some (TM2.Stmt.stepAux_toBase Od Of aA (h.tm.m l) v S)
        rw [iterate_bind_some_step bstep t hs]; exact ih hc
  have hout := h.outputsFun a; have hr := hiter hout.steps hout.evals_in_steps
  have hi : liftC (initList h.tm ((ea a).map h.inputAlphabet.invFun)) =
      ⟨some h.tm.main, h.tm.initialState, fun k' ↦ @dite _ (k' = .inl h.tm.k₀)
        (instDecidableEqSum k' (.inl h.tm.k₀))
        (fun hk ↦ hk ▸ (ea a).map h.inputAlphabet.invFun) (fun _ ↦ [])⟩ :=
    cfg_ext rfl rfl fun k' ↦ by
      rcases k' with k | _; · dsimp only [liftC, padTM2Stk, initList]
                              by_cases hk : k = h.tm.k₀ <;> [ (subst hk; simp); simp [hk] ]
      · rfl
  have hh : liftC (haltList h.tm ((eb (f a)).map h.outputAlphabet.invFun)) =
      ⟨none, h.tm.initialState, fun k' ↦ @dite _ (k' = .inl h.tm.k₁)
        (instDecidableEqSum k' (.inl h.tm.k₁))
        (fun hk ↦ hk ▸ (eb (f a)).map h.outputAlphabet.invFun) (fun _ ↦ [])⟩ :=
    cfg_ext rfl rfl fun k' ↦ by
      rcases k' with k | _; · dsimp only [liftC, padTM2Stk, haltList]
                              by_cases hk : k = h.tm.k₁ <;> [ (subst hk; simp); simp [hk] ]
      · rfl
  exact ⟨hout.steps, hout.steps_le_m, by rwa [hi, hh] at hr⟩

private noncomputable def BaseOracleMachine.prodMapId {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} (ec : γ → List γΓ)
    {f : α → β} {Od : List Bool → Bool} {Of : List Bool → List Bool} {isFunc : Bool}
    (G : BaseOracleMachine ea eb f Od Of isFunc) :
    BaseOracleMachine (encodeProdList ea ec) (encodeProdList eb ec) (fun p ↦ (f p.1, p.2))
      Od Of isFunc := by
  let _ := G.KDecEq; let _ := G.KFin; let _ := G.ΛFin; let _ := G.σFin; let _ := G.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ G.inA
  let K' := G.K ⊕ Fin 5
  let Γ' : K' → Type := fun
    | .inl k => G.Γ k | .inr 0 => αΓ ⊕ γΓ | .inr 1 => αΓ
    | .inr 2 => γΓ | .inr 3 => βΓ | .inr 4 => βΓ ⊕ γΓ
  let ka' : Option K' := G.ka.map Sum.inl; let qA' : Γ' (.inl G.kq) ≃ Bool := G.qA
  let aA' : ∀ k', ka' = some k' → Γ' k' ≃ Bool := fun k' hk' ↦ by
    rcases k' with k | i
    · refine G.aA k ?_; rcases h : G.ka with _ | k₀; · simp [ka', h] at hk'
      · simp only [ka', h, Option.map_some, Option.some.injEq] at hk'; rw [Sum.inl.inj hk']
    · exfalso; cases h : G.ka <;> simp [ka', h] at hk'
  let Scratch := Option ((αΓ ⊕ γΓ) ⊕ G.Γ G.k₀ ⊕ βΓ ⊕ (βΓ ⊕ γΓ))
  let σ' := G.σ × Scratch; let v₀ : σ' := (G.v₀, none)
  let mkScr : Scratch → σ' := fun x ↦ (G.v₀, x); let Λ' := G.Λ ⊕ Fin 5
  let m' : Λ' → BaseOracleStmt Γ' Λ' σ' (.inl G.kq) ka' := fun
    | .inr 0 =>
      .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
        (.branch (fun s ↦ match s.2 with | some (.inl _) => true | _ => false)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl _)) => true | _ => false)
            (match sampleOpt αΓ with
            | none => .load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0)
            | some d => .push (.inr 1) (fun s ↦ match s.2 with
                | some (.inl (.inl a)) => a | _ => d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0)))
            (match sampleOpt γΓ with
            | none => .load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0)
            | some d => .push (.inr 2) (fun s ↦ match s.2 with
                | some (.inl (.inr c)) => c | _ => d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      bTransfer (.inr 1) (.inl G.k₀) G.inA.symm
        (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
        (fun _ o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) (.inr 1) (some (.inl G.main))
        (sampleOpt (G.Γ G.k₀))
    | .inl l => (G.m l).lift Sum.inl (fun _ ↦ Equiv.refl _) Sum.inl (some (.inr 2)) Prod.fst
        (fun s v ↦ (v, s.2))
    | .inr 2 =>
      bTransfer (.inl G.k₁) (.inr 3) G.outA
        (fun s ↦ match s.2 with | some (.inr (.inr (.inl b))) => some b | _ => none)
        (fun _ o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inl b)))) (.inr 2) (some (.inr 3))
        (sampleOpt βΓ)
    | .inr 3 =>
      bTransfer (.inr 2) (.inr 4) Sum.inr
        (fun s ↦ match s.2 with | some (.inr (.inr (.inr u))) => some u | _ => none)
        (fun _ o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr u)))) (.inr 3) (some (.inr 4))
        (sampleOpt (βΓ ⊕ γΓ))
    | .inr 4 =>
      bTransfer (.inr 3) (.inr 4) Sum.inl
        (fun s ↦ match s.2 with | some (.inr (.inr (.inr u))) => some u | _ => none)
        (fun _ o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr u)))) (.inr 4) none (sampleOpt (βΓ ⊕ γΓ))
  let pTime : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 5 + G.time + Polynomial.C 2 * G.outB
  refine
    { K := K', k₀ := .inr 0, k₁ := .inr 4, kq := .inl G.kq, ka := ka',
      hka := by cases h : G.ka <;> simp [ka', h, ← G.hka],
      hkq_ne_ka := fun h ↦ by
        cases h' : G.ka with
        | none => simp [ka', h'] at h
        | some k =>
          simp only [ka', h', Option.map_some, Option.some.injEq] at h
          exact G.hkq_ne_ka (by rw [h', Sum.inl.inj h])
      Γ := Γ', Γk₀Fin := inferInstanceAs (Fintype (αΓ ⊕ γΓ)), qA := qA', aA := aA',
      Λ := Λ', main := .inr 0, v₀ := v₀, m := m', inA := Equiv.refl _, outA := Equiv.refl _,
      time := pTime, outB := G.outB + Polynomial.X,
      len_out := fun ⟨a, c⟩ ↦ ?_, run := fun ⟨a, c⟩ ↦ ?_ }
  · simp only [length_encodeProdList, Polynomial.eval_add, Polynomial.eval_X]
    have h1 : (eb (f a)).length ≤ G.outB.eval ((ea a).length + (ec c).length) :=
      (G.len_out a).trans (G.outB.monotone_eval_nat (Nat.le_add_right _ (ec c).length))
    omega
  · let la := ea a; let lc := ec c; let lb := eb (f a)
    let inG := la.map G.inA.invFun; let outG := lb.map G.outA.invFun
    let bstep := BaseOracleStmt.step Od Of qA' aA' m'
    let mkStk : (∀ k, List (G.Γ k)) → List (αΓ ⊕ γΓ) → List αΓ → List γΓ → List βΓ →
        List (βΓ ⊕ γΓ) → ∀ k', List (Γ' k') := fun SG s0 s1 s2 s3 s4 ↦ fun
      | .inl k => SG k | .inr 0 => s0 | .inr 1 => s1 | .inr 2 => s2 | .inr 3 => s3 | .inr 4 => s4
    let emptyG : ∀ k, List (G.Γ k) := fun _ ↦ []
    have hupdG : ∀ SG s0 s1 s2 s3 s4 k u, Function.update (mkStk SG s0 s1 s2 s3 s4) (.inl k) u =
        mkStk (Function.update SG k u) s0 s1 s2 s3 s4 := fun _ _ _ _ _ _ k _ ↦ funext fun j ↦ by
      rcases j with k' | j <;> dsimp only [Function.update, mkStk]
      · by_cases hk : k' = k
        · subst hk; rw [dite_eq_left rfl, dite_eq_left rfl]
        · rw [dite_eq_right (fun h ↦ hk (Sum.inl.inj h)), dite_eq_right hk]
      · rw [dite_eq_right (by rintro ⟨⟩)]; fin_cases j <;> rfl
    have hfin : ∀ {i j : Fin 5} {α : K' → Type} (f : ∀ k, α k) (u : α (.inr i)),
        (Function.update f (.inr i) u) (.inr j) =
          if h : j = i then (congrArg Sum.inr h) ▸ u else f (.inr j) := fun {i j _} f u ↦ by
      dsimp only [Function.update]; by_cases h : j = i
      · subst h; rw [dite_eq_left rfl, dite_eq_left rfl]
      · rw [dite_eq_right (fun heq ↦ h (Sum.inr.inj heq)), dite_eq_right h]
    have hupd0 : ∀ SG s0 s1 s2 s3 s4 u,
        Function.update (mkStk SG s0 s1 s2 s3 s4) (.inr 0) u = mkStk SG u s1 s2 s3 s4 :=
      fun _ _ _ _ _ _ _ ↦ funext fun x ↦ by
        rcases x with _ | j; · simp [Function.update, mkStk]
        · rw [hfin]; fin_cases j <;> rfl
    have hupd1 : ∀ SG s0 s1 s2 s3 s4 u,
        Function.update (mkStk SG s0 s1 s2 s3 s4) (.inr 1) u = mkStk SG s0 u s2 s3 s4 :=
      fun _ _ _ _ _ _ _ ↦ funext fun x ↦ by
        rcases x with _ | j; · simp [Function.update, mkStk]
        · rw [hfin]; fin_cases j <;> rfl
    have hupd2 : ∀ SG s0 s1 s2 s3 s4 u,
        Function.update (mkStk SG s0 s1 s2 s3 s4) (.inr 2) u = mkStk SG s0 s1 u s3 s4 :=
      fun _ _ _ _ _ _ _ ↦ funext fun x ↦ by
        rcases x with _ | j; · simp [Function.update, mkStk]
        · rw [hfin]; fin_cases j <;> rfl
    have hupd3 : ∀ SG s0 s1 s2 s3 s4 u,
        Function.update (mkStk SG s0 s1 s2 s3 s4) (.inr 3) u = mkStk SG s0 s1 s2 u s4 :=
      fun _ _ _ _ _ _ _ ↦ funext fun x ↦ by
        rcases x with _ | j; · simp [Function.update, mkStk]
        · rw [hfin]; fin_cases j <;> rfl
    have hupd4 : ∀ SG s0 s1 s2 s3 s4 u,
        Function.update (mkStk SG s0 s1 s2 s3 s4) (.inr 4) u = mkStk SG s0 s1 s2 s3 u :=
      fun _ _ _ _ _ _ _ ↦ funext fun x ↦ by
        rcases x with _ | j; · simp [Function.update, mkStk]
        · rw [hfin]; fin_cases j <;> rfl
    have hsplit : ∀ (u : List (αΓ ⊕ γΓ)) (rA : List αΓ) (rC : List γΓ), ∃ s ≤ u.length + 1,
        (flip bind bstep)^[s] (some ⟨some (.inr 0), v₀, mkStk emptyG u rA rC [] []⟩) =
          some ⟨some (.inr 1), v₀, mkStk emptyG [] ((u.filterMap Sum.getLeft?).reverse ++ rA)
            ((u.filterMap Sum.getRight?).reverse ++ rC) [] []⟩ := fun u ↦ by
      induction u with
      | nil => intro rA rC; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
               simp [bstep, BaseOracleStmt.step, m', BaseOracleStmt.stepAux, mkScr, v₀, mkStk]
      | cons x xs ih =>
        intro rA rC; rw [List.length_cons, Nat.add_right_comm]; rcases x with a' | c'
        · have hd := sampleOpt_isSome a'; rcases hda : sampleOpt αΓ with _ | d
          · rw [hda] at hd; cases hd
          · simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, List.reverse_cons,
              List.append_assoc, List.singleton_append]
            refine exists_iterate_step ?_ (ih (a' :: rA) rC)
            simp [bstep, BaseOracleStmt.step, m', hda, BaseOracleStmt.stepAux, mkScr, v₀, mkStk,
              hupd0, hupd1]
        · have hd := sampleOpt_isSome c'; rcases hdc : sampleOpt γΓ with _ | d
          · rw [hdc] at hd; cases hd
          · simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.reverse_cons,
              List.append_assoc, List.singleton_append]
            refine exists_iterate_step ?_ (ih rA (c' :: rC))
            simp [bstep, BaseOracleStmt.step, m', hdc, BaseOracleStmt.stepAux, mkScr, v₀, mkStk,
              hupd0, hupd2]
    have hp0 := hsplit (encodeProdList ea ec (a, c)) [] []
    have hfl : (encodeProdList ea ec (a, c)).filterMap Sum.getLeft? = la := by
      rw [encodeProdList_apply, List.filterMap_append, List.filterMap_map, List.filterMap_map,
        show la.filterMap (Sum.getLeft? ∘ Sum.inl) = la by induction la <;> simp [*],
        show lc.filterMap (Sum.getLeft? ∘ Sum.inr) = [] by induction lc <;> simp [*],
        List.append_nil]
    have hfr : (encodeProdList ea ec (a, c)).filterMap Sum.getRight? = lc := by
      rw [encodeProdList_apply, List.filterMap_append, List.filterMap_map, List.filterMap_map,
        show la.filterMap (Sum.getRight? ∘ Sum.inl) = [] by induction la <;> simp [*],
        show lc.filterMap (Sum.getRight? ∘ Sum.inr) = lc by induction lc <;> simp [*],
        List.nil_append]
    rw [hfl, hfr, List.append_nil, List.append_nil, length_encodeProdList] at hp0
    let baseC := mkStk emptyG [] [] lc.reverse [] []
    have hhp1 := exists_iterate_bTransfer Od Of qA' aA' m' (.inr 1) (.inl G.k₀) (by simp)
      G.inA.symm (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun _ o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl (fun _ ↦ rfl) rfl
      (.inr 1) (some (.inl G.main)) (sampleOpt (G.Γ G.k₀)) sampleOpt_isSome rfl baseC la.reverse []
    rw [hupd1, hupdG, hupd1, hupdG, Function.update_eq_self_iff.mpr rfl, List.length_reverse,
      show Function.update emptyG G.k₀ (la.reverse.reverse.map G.inA.symm ++ []) =
        fun k ↦ @dite (List (G.Γ k)) (k = G.k₀) (G.KDecEq k G.k₀) (fun h ↦ h ▸ inG) (fun _ ↦ [])
      from funext fun k ↦ by dsimp only [Function.update]; by_cases hk : k = G.k₀ <;>
        [ (subst hk; simp [inG, Equiv.invFun_as_coe]); simp [hk, emptyG] ]] at hhp1
    rcases G.run a with ⟨sG, hsG, hrG⟩
    have hp2 := BaseOracleStmt.iterate_lift Od Of G.qA qA' G.aA aA' Sum.inl (fun _ ↦ Equiv.refl _)
      Sum.inl (some (.inr 2)) Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun SG ↦ mkStk SG [] [] lc.reverse [] []) (fun _ _ ↦ by simp [mkStk])
      (fun SG k u ↦ by simpa using hupdG SG [] [] lc.reverse [] [] k u) (fun _ ↦ rfl) rfl
      (fun k hk hk' b ↦ by have : aA' (.inl k) hk' = G.aA k hk := rfl; simp [this])
      G.m m' (fun _ ↦ rfl) sG hrG
    dsimp only [liftGCfg] at hp2
    have hhp3 := exists_iterate_bTransfer Od Of qA' aA' m' (.inl G.k₁) (.inr 3) (by simp)
      G.outA (fun s ↦ match s.2 with | some (.inr (.inr (.inl b))) => some b | _ => none)
      (fun _ o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inl b)))) v₀ (fun _ ↦ rfl) rfl (fun _ ↦ rfl) rfl
      (.inr 2) (some (.inr 3)) (sampleOpt βΓ) sampleOpt_isSome rfl baseC outG []
    rw [hupdG, hupd3, hupdG, hupd3, Function.update_eq_self_iff.mpr rfl,
      show Function.update emptyG G.k₁ outG = fun k ↦ @dite (List (G.Γ k)) (k = G.k₁)
        (G.KDecEq k G.k₁) (fun h ↦ h ▸ outG) (fun _ ↦ []) from rfl,
      show outG.reverse.map G.outA ++ [] = lb.reverse by
        simp [outG, ← List.map_reverse, Equiv.invFun_as_coe]] at hhp3
    have hhp4 := exists_iterate_bTransfer Od Of qA' aA' m' (.inr 2) (.inr 4) (by simp)
      Sum.inr (fun s ↦ match s.2 with | some (.inr (.inr (.inr u))) => some u | _ => none)
      (fun _ o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr u)))) v₀ (fun _ ↦ rfl) rfl (fun _ ↦ rfl) rfl
      (.inr 3) (some (.inr 4)) (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
      (mkStk emptyG [] [] [] lb.reverse []) lc.reverse []
    rw [hupd2, hupd4, hupd2, hupd4, List.length_reverse, List.reverse_reverse, List.append_nil]
      at hhp4
    have hhp5 := exists_iterate_bTransfer Od Of qA' aA' m' (.inr 3) (.inr 4) (by simp)
      Sum.inl (fun s ↦ match s.2 with | some (.inr (.inr (.inr u))) => some u | _ => none)
      (fun _ o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr u)))) v₀ (fun _ ↦ rfl) rfl (fun _ ↦ rfl) rfl
      (.inr 4) none (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
      (mkStk emptyG [] [] [] [] []) lb.reverse (lc.map Sum.inr)
    rw [hupd3, hupd4, hupd3, hupd4, List.length_reverse, List.reverse_reverse] at hhp5
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans
      (exists_iterate_trans (exists_iterate_trans hp0 hhp1) ⟨sG, hsG, hp2⟩) hhp3) hhp4) hhp5
      with ⟨s, hs, hev⟩
    have hlen_outG : outG.length = lb.length := by simp [outG]
    have hlb : lb.length ≤ G.outB.eval (la.length + lc.length) :=
      (G.len_out a).trans (G.outB.monotone_eval_nat (Nat.le_add_right _ lc.length))
    have htG : G.time.eval la.length ≤ G.time.eval (la.length + lc.length) :=
      G.time.monotone_eval_nat (Nat.le_add_right la.length lc.length)
    have hlen_in : (encodeProdList ea ec (a, c)).length = la.length + lc.length :=
      length_encodeProdList ea ec (a, c)
    refine ⟨s, hs.trans (by
      dsimp only [la, lc] at hs hlb htG hlen_in ⊢
      simp only [pTime, hlen_outG, hlen_in, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega), ?_⟩
    have hinit : mkStk emptyG (encodeProdList ea ec (a, c)) [] [] [] [] =
        fun k' ↦ @dite (List (Γ' k')) (k' = .inr 0) ((inferInstance : DecidableEq K') k' (.inr 0))
          (fun h ↦ h ▸ (encodeProdList ea ec (a, c)).map (Equiv.refl _).invFun) (fun _ ↦ []) :=
      funext fun j ↦ by
        rcases j with _ | j <;> dsimp only [mkStk, emptyG]
        · rw [dite_eq_right (by rintro ⟨⟩)]
        · fin_cases j <;> first
            | (rw [dite_eq_left (congrArg Sum.inr (by decide))]; simp)
            | rw [dite_eq_right (fun h ↦ absurd (Sum.inr.inj h) (by decide))]
    have hhalt : mkStk emptyG [] [] [] [] (lb.map Sum.inl ++ lc.map Sum.inr) =
        fun k' ↦ @dite (List (Γ' k')) (k' = .inr 4) ((inferInstance : DecidableEq K') k' (.inr 4))
          (fun h ↦ h ▸ (encodeProdList eb ec (f a, c)).map (Equiv.refl _).invFun) (fun _ ↦ []) :=
      funext fun j ↦ by
        rcases j with _ | j <;> dsimp only [mkStk, emptyG]
        · rw [dite_eq_right (by rintro ⟨⟩)]
        · fin_cases j <;> first
            | (rw [dite_eq_left (congrArg Sum.inr (by decide))]
               simp [encodeProdList_apply, lb, lc])
            | rw [dite_eq_right (fun h ↦ absurd (Sum.inr.inj h) (by decide))]
    rw [← hinit, ← hhalt]; exact hev
private noncomputable def BaseOracleMachine.prodMk {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f₁ : α → β} {f₂ : α → γ} {Od : List Bool → Bool} {Of : List Bool → List Bool} {isFunc : Bool}
    (G₁ : BaseOracleMachine ea eb f₁ Od Of isFunc)
    (G₂ : BaseOracleMachine ea ec f₂ Od Of isFunc) :
    BaseOracleMachine ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) Od Of isFunc := by
  let _ := G₁.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ G₁.inA
  let Mdup := (Classical.choice (computableInPolyTime_iff.mp
    ((computableInPolyTime_id ea).prodMk (computableInPolyTime_id ea)))).toBase Od Of isFunc
  let Msw1 := (Classical.choice (computableInPolyTime_iff.mp
    ((computableInPolyTime_snd eb ea).prodMk (computableInPolyTime_fst eb ea)))).toBase Od Of isFunc
  let Msw2 := (Classical.choice (computableInPolyTime_iff.mp
    ((computableInPolyTime_snd ec eb).prodMk (computableInPolyTime_fst ec eb)))).toBase Od Of isFunc
  exact Mdup.comp ((G₁.prodMapId ea).comp (Msw1.comp ((G₂.prodMapId eb).comp Msw2)))
private noncomputable def singleQueryOracleTM2 (O : List Bool → Bool) :
    BoolOracleTM2ComputableInPolyTime O (id : List Bool → List Bool) encodeBool O := by
  let m : Bool → OracleTM2.Stmt (fun _ : Bool ↦ Bool) Bool (Bool × Bool) false := fun
    | false => .query (fun _ b ↦ (b, false)) (.goto fun _ ↦ true)
    | true => .pop false (fun s o ↦ (s.1, o.isSome)) (.branch (fun s ↦ s.2)
        (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ true))
        (.push true (fun s ↦ s.1) (.load (fun _ ↦ (false, false)) .halt)))
  let tm : BoolOracleFinTM2 :=
    { K := Bool, k₀ := false, k₁ := true, kq := false, Γ := fun _ ↦ Bool,
      queryAlpha := Equiv.refl Bool, Λ := Bool, main := false, σ := Bool × Bool,
      initialState := (false, false), m := m }
  refine { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
           time := Polynomial.X + Polynomial.C 2, outputsFun := fun w ↦ ?_ }
  have hdrain : ∀ (b : Bool) (u : List Bool), ∃ s ≤ u.length + 1,
      (flip bind (tm.step O))^[s] (some ⟨some true, (b, false), (fun | false => u | true => [])⟩) =
        some ⟨none, (false, false), (fun | false => [] | true => [b])⟩ := by
    intro b u; induction u with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      simp only [tm, m, BoolOracleFinTM2.step_def, OracleTM2.step_def, OracleTM2.stepAux_pop,
        OracleTM2.stepAux_branch, OracleTM2.stepAux_push, OracleTM2.stepAux_load,
        OracleTM2.stepAux_halt, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
      exact congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> simp [Function.update])
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm]; refine exists_iterate_step ?_ ih
      simp only [tm, m, BoolOracleFinTM2.step_def, OracleTM2.step_def, OracleTM2.stepAux_pop,
        OracleTM2.stepAux_branch, OracleTM2.stepAux_load, OracleTM2.stepAux_goto,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
      exact congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> simp [Function.update])
  have hr : ∃ s ≤ w.length + 1 + 1, (flip bind (tm.step O))^[s]
      (some ⟨some false, (false, false), (fun | false => w | true => [])⟩) =
      some ⟨none, (false, false), (fun | false => [] | true => [O w])⟩ :=
    exists_iterate_step (by simp [tm, m, BoolOracleFinTM2.step_def, OracleTM2.step_def])
      (hdrain (O w) w)
  have hi : tm.initList (w.map (Equiv.refl Bool).invFun) =
      ⟨some false, (false, false), (fun | false => w | true => [])⟩ :=
    cfg_ext rfl rfl fun k ↦ by cases k <;> simp [tm, BoolOracleFinTM2.initList_def]
  have hh : tm.haltList ((encodeBool (O w)).map (Equiv.refl Bool).invFun) =
      ⟨none, (false, false), (fun | false => [] | true => [O w])⟩ :=
    cfg_ext rfl rfl fun k ↦ by cases k <;> simp [tm, BoolOracleFinTM2.haltList_def, encodeBool]
  exact ⟨⟨Classical.choose hr, by
    change (flip bind (tm.step O))^[Classical.choose hr] (some (tm.initList _)) =
      some (tm.haltList _); dsimp only [id_eq]; rw [hi, hh]; exact (Classical.choose_spec hr).2⟩,
    (Classical.choose_spec hr).1.trans (by simp)⟩
private noncomputable def singleQueryFuncOracleTM2 (O : List Bool → List Bool) :
    FuncOracleTM2ComputableInPolyTime O (id : List Bool → List Bool)
      (id : List Bool → List Bool) O := by
  let m : Bool → FuncOracleTM2.Stmt (fun _ : Bool ↦ Bool) Bool Bool false true := fun
    | false => .fquery (.goto fun _ ↦ true)
    | true => .pop false (fun _ o ↦ o.isSome)
        (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ true)) (.load (fun _ ↦ false) .halt))
  let tm : FuncOracleFinTM2 :=
    { K := Bool, k₀ := false, k₁ := true, kq := false, ka := true,
      kq_ne_ka := by decide, Γ := fun _ ↦ Bool, queryAlpha := Equiv.refl Bool,
      answerAlpha := Equiv.refl Bool, Λ := Bool, main := false, σ := Bool, initialState := false,
      m := m }
  refine { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
           time := Polynomial.X + Polynomial.C 2, outputsFun := fun w ↦ ?_ }
  have hdrain : ∀ (u out : List Bool), ∃ s ≤ u.length + 1,
      (flip bind (tm.step O))^[s] (some ⟨some true, false, (fun | false => u | true => out)⟩) =
        some ⟨none, false, (fun | false => [] | true => out)⟩ := by
    intro u out; induction u with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      simp only [tm, m, FuncOracleFinTM2.step_def, FuncOracleTM2.step_def,
        FuncOracleTM2.stepAux_pop, FuncOracleTM2.stepAux_branch, FuncOracleTM2.stepAux_load,
        FuncOracleTM2.stepAux_halt, List.head?_nil, Option.isSome_none, id_eq, Bool.cond_false,
        List.tail_nil]
      exact congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> simp [Function.update])
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm]; refine exists_iterate_step ?_ ih
      simp only [tm, m, FuncOracleFinTM2.step_def, FuncOracleTM2.step_def,
        FuncOracleTM2.stepAux_pop, FuncOracleTM2.stepAux_branch, FuncOracleTM2.stepAux_load,
        FuncOracleTM2.stepAux_goto, List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true,
        List.tail_cons]
      exact congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> simp [Function.update])
  have hr : ∃ s ≤ w.length + 1 + 1, (flip bind (tm.step O))^[s]
      (some ⟨some false, false, (fun | false => w | true => [])⟩) =
      some ⟨none, false, (fun | false => [] | true => O w)⟩ := by
    refine exists_iterate_step ?_ (hdrain w (O w))
    simp only [tm, m, FuncOracleFinTM2.step_def, FuncOracleTM2.step_def,
      FuncOracleTM2.stepAux_fquery, FuncOracleTM2.stepAux_goto, Equiv.refl_symm]
    exact congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> simp [Function.update])
  have hi : tm.initList (w.map (Equiv.refl Bool).invFun) =
      ⟨some false, false, (fun | false => w | true => [])⟩ :=
    cfg_ext rfl rfl fun k ↦ by cases k <;> simp [tm, FuncOracleFinTM2.initList_def]
  have hh : tm.haltList ((O w).map (Equiv.refl Bool).invFun) =
      ⟨none, false, (fun | false => [] | true => O w)⟩ :=
    cfg_ext rfl rfl fun k ↦ by cases k <;> simp [tm, FuncOracleFinTM2.haltList_def]
  exact ⟨⟨Classical.choose hr, by
    change (flip bind (tm.step O))^[Classical.choose hr] (some (tm.initList _)) =
      some (tm.haltList _); dsimp only [id_eq]; rw [hi, hh]; exact (Classical.choose_spec hr).2⟩,
    (Classical.choose_spec hr).1.trans (by simp)⟩
private def OracleTM2.Stmt.negateOracle {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    OracleTM2.Stmt Γ Λ σ kq → OracleTM2.Stmt Γ Λ σ kq
  | .push k f q => .push k f q.negateOracle | .peek k f q => .peek k f q.negateOracle
  | .pop k f q => .pop k f q.negateOracle | .load a q => .load a q.negateOracle
  | .branch c q₁ q₂ => .branch c q₁.negateOracle q₂.negateOracle
  | .goto l => .goto l | .halt => .halt | .query f q => .query (fun v b ↦ f v (!b)) q.negateOracle
private noncomputable def compNotOracleTM2 {O : List Bool → Bool} {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : BoolOracleTM2ComputableInPolyTime O ea eb f) :
    BoolOracleTM2ComputableInPolyTime (fun w ↦ !(O w)) ea eb f where
  tm := { h.tm with m := fun l ↦ (h.tm.m l).negateOracle }
  inputAlphabet := h.inputAlphabet; outputAlphabet := h.outputAlphabet; time := h.time
  outputsFun a := by
    have haux : ∀ (s : OracleTM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ h.tm.kq) v S,
        OracleTM2.stepAux (fun w ↦ !(O w)) h.tm.queryAlpha s.negateOracle v S =
          OracleTM2.stepAux O h.tm.queryAlpha s v S := fun s ↦ by
      induction s with
      | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => intro v S; exact ih _ _
      | query _ _ ih => intro v S; simpa only [OracleTM2.Stmt.negateOracle, OracleTM2.stepAux_query,
          Bool.not_not] using ih _ S
      | branch c _ _ ih₁ ih₂ =>
        intro v S; simp only [OracleTM2.Stmt.negateOracle, OracleTM2.stepAux_branch]
        cases c v <;> [exact ih₂ v S; exact ih₁ v S]
      | goto _ | halt => intro _ _; rfl
    have hstep : OracleTM2.step (fun w ↦ !(O w)) h.tm.queryAlpha
        (fun l ↦ (h.tm.m l).negateOracle) = h.tm.step O := funext fun c ↦ by
      rcases c with ⟨_ | l, v, S⟩; · rfl
      · exact congrArg some (haux (h.tm.m l) v S)
    have hout := h.outputsFun a
    exact ⟨⟨hout.steps, by
      change (flip bind (OracleTM2.step (fun w ↦ !(O w)) _ _))^[hout.steps] _ = _
      rw [hstep]; exact hout.evals_in_steps⟩, hout.steps_le_m⟩
private def OracleTM2.Stmt.constFalse {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    OracleTM2.Stmt Γ Λ σ kq → TM2.Stmt Γ Λ σ
  | .push k f q => .push k f q.constFalse | .peek k f q => .peek k f q.constFalse
  | .pop k f q => .pop k f q.constFalse | .load a q => .load a q.constFalse
  | .branch c q₁ q₂ => .branch c q₁.constFalse q₂.constFalse
  | .goto l => .goto l | .halt => .halt | .query f q => .load (fun v ↦ f v false) q.constFalse
private noncomputable def constFalseOracleToTM2 {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} (h : BoolOracleTM2ComputableInPolyTime (fun _ ↦ false) ea eb f) :
    TM2ComputableInPolyTime ea eb f := by
  let tm' : FinTM2 :=
    { K := h.tm.K, kDecidableEq := h.tm.KDecidableEq, kFin := h.tm.KFin,
      k₀ := h.tm.k₀, k₁ := h.tm.k₁, Γ := h.tm.Γ, Γk₀Fin := h.tm.Γk₀Fin, Λ := h.tm.Λ,
      ΛFin := h.tm.ΛFin, main := h.tm.main, σ := h.tm.σ, σFin := h.tm.σFin,
      initialState := h.tm.initialState, m := fun l ↦ (h.tm.m l).constFalse }
  refine { tm := tm', inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
           time := h.time, outputsFun := fun a ↦ ?_ }
  have haux : ∀ (s : OracleTM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ h.tm.kq) v S,
      TM2.stepAux s.constFalse v S =
        OracleTM2.stepAux (fun _ ↦ false) h.tm.queryAlpha s v S := fun s ↦ by
    induction s with
    | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih | query _ _ ih =>
      intro v S; exact ih _ _
    | branch c _ _ ih₁ ih₂ =>
      intro v S; simp only [OracleTM2.Stmt.constFalse, TM2.stepAux, OracleTM2.stepAux_branch]
      cases c v <;> [exact ih₂ v S; exact ih₁ v S]
    | goto _ | halt => intro _ _; rfl
  have hstep : TM2.step tm'.m = h.tm.step (fun _ ↦ false) := funext fun c ↦ by
    rcases c with ⟨_ | l, v, S⟩; · rfl
    · exact congrArg some (haux (h.tm.m l) v S)
  have hout := h.outputsFun a
  have hi : initList tm' ((ea a).map h.inputAlphabet.invFun) =
      h.tm.initList ((ea a).map h.inputAlphabet.invFun) := cfg_ext rfl rfl fun k ↦ by
    simp only [initList, BoolOracleFinTM2.initList_def, tm']
    split_ifs with hk <;> [ (subst hk; rfl); rfl ]
  have hh : haltList tm' ((eb (f a)).map h.outputAlphabet.invFun) =
      h.tm.haltList ((eb (f a)).map h.outputAlphabet.invFun) := cfg_ext rfl rfl fun k ↦ by
    simp only [haltList, BoolOracleFinTM2.haltList_def, tm']
    split_ifs with hk <;> [ (subst hk; rfl); rfl ]
  exact ⟨⟨hout.steps, by
    change (flip bind (TM2.step tm'.m))^[hout.steps] (some (initList tm' _)) =
      some (haltList tm' _); rw [hstep, hi, hh]; exact hout.evals_in_steps⟩, hout.steps_le_m⟩

private noncomputable def inlineOracleTM2 {O O' : List Bool → Bool} {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hM : BoolOracleTM2ComputableInPolyTime O ea eb f)
    (hN : BoolOracleTM2ComputableInPolyTime O' (id : List Bool → List Bool) encodeBool O) :
    BoolOracleTM2ComputableInPolyTime O' ea eb f := by
  let A := hM.toAtomic
  let _ := A.tm.KDecidableEq; let _ := hN.tm.KDecidableEq
  let _ := A.tm.KFin; let _ := hN.tm.KFin; let _ := A.tm.ΛFin; let _ := hN.tm.ΛFin
  let _ := A.tm.σFin; let _ := hN.tm.σFin; let _ := A.tm.Γk₀Fin; let _ := hN.tm.Γk₀Fin
  let K' := (A.tm.K ⊕ hN.tm.K) ⊕ Bool
  let Γ' : K' → Type := fun
    | .inl (.inl k) => A.tm.Γ k | .inl (.inr k) => hN.tm.Γ k | .inr _ => Bool
  let σ' := A.tm.σ × hN.tm.σ × Option A.tm.Λ × Option Bool × Option (hN.tm.Γ hN.tm.k₀)
  let Λ' := (A.tm.Λ ⊕ hN.tm.Λ) ⊕ (Fin 4 ⊕ A.tm.Λ)
  let injKA : A.tm.K → K' := Sum.inl ∘ Sum.inl; let injKN : hN.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛA : A.tm.Λ → Λ' := Sum.inl ∘ Sum.inl; let injΛN : hN.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let qA' : Γ' (injKN hN.tm.kq) ≃ Bool := hN.tm.queryAlpha
  let mkσA : A.tm.σ → σ' := fun vA ↦ (vA, hN.tm.initialState, none, none, none)
  let mkσRet : A.tm.σ → A.tm.Λ → σ' := fun vA l ↦ (vA, hN.tm.initialState, some l, none, none)
  let applyQ : Option A.tm.Λ → A.tm.σ → Bool → A.tm.σ × A.tm.Λ := fun ret vA b ↦
    match ret with
    | none => (vA, A.tm.main)
    | some l => match A.prog l with | .query qf next => (qf vA b, next) | _ => (vA, A.tm.main)
  let mBase : Λ' → BaseOracleStmt Γ' Λ' σ' (injKN hN.tm.kq) none := fun
    | .inl (.inl l) => match A.prog l with
      | .push k fn n => .push (injKA k) (fun s ↦ fn s.1) (.goto fun _ ↦ injΛA n)
      | .peek k fn n => .peek (injKA k) (fun s o ↦ mkσA (fn s.1 o)) (.goto fun _ ↦ injΛA n)
      | .pop k fn n => .pop (injKA k) (fun s o ↦ mkσA (fn s.1 o)) (.goto fun _ ↦ injΛA n)
      | .load a n => .load (fun s ↦ mkσA (a s.1)) (.goto fun _ ↦ injΛA n)
      | .branch c n₁ n₂ =>
        .branch (fun s ↦ c s.1) (.goto fun _ ↦ injΛA n₁) (.goto fun _ ↦ injΛA n₂)
      | .goto fn => .goto (fun s ↦ injΛA (fn s.1)) | .halt => .halt
      | .query _ _ => .load (fun s ↦ mkσRet s.1 l) (.goto fun _ ↦ .inr (.inl 0))
    | .inr (.inl 0) =>
      .pop (injKA A.tm.kq) (fun s o ↦ (s.1, s.2.1, s.2.2.1, o.map A.tm.queryAlpha, none))
        (.branch (fun s ↦ s.2.2.2.1.isSome)
          (.push (.inr false) (fun s ↦ s.2.2.2.1.getD false)
            (.push (.inr true) (fun s ↦ s.2.2.2.1.getD false)
              (.load (fun s ↦ (s.1, s.2.1, s.2.2.1, none, none)) (.goto fun _ ↦ .inr (.inl 0)))))
          (.load (fun s ↦ (s.1, s.2.1, s.2.2.1, none, none)) (.goto fun _ ↦ .inr (.inl 1))))
    | .inr (.inl 1) => bTransfer (.inr false) (injKA A.tm.kq) A.tm.queryAlpha.symm
        (fun s ↦ s.2.2.2.1.map A.tm.queryAlpha.symm)
        (fun s o ↦ (s.1, s.2.1, s.2.2.1, o.map A.tm.queryAlpha, none))
        (.inr (.inl 1)) (some (.inr (.inl 2))) (some (A.tm.queryAlpha.symm false))
    | .inr (.inl 2) => bTransfer (.inr true) (injKN hN.tm.k₀) hN.inputAlphabet.symm
        (fun s ↦ s.2.2.2.2) (fun s o ↦ (s.1, s.2.1, s.2.2.1, none, o))
        (.inr (.inl 2)) (some (injΛN hN.tm.main)) (some (hN.inputAlphabet.symm false))
    | .inl (.inr lN) => (hN.tm.m lN).toBase.lift injKN (fun _ ↦ Equiv.refl _) injΛN
        (some (.inr (.inl 3))) (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
    | .inr (.inl 3) => .pop (injKN hN.tm.k₁)
        (fun s o ↦ let r := applyQ s.2.2.1 s.1 ((o.map hN.outputAlphabet).getD false)
                   (r.1, hN.tm.initialState, some r.2, none, none))
        (.goto fun s ↦ .inr (.inr (s.2.2.1.getD A.tm.main)))
    | .inr (.inr n) => .load (fun s ↦ mkσA s.1) (.goto fun _ ↦ injΛA n)
  let Lpoly : Polynomial ℕ := Polynomial.X + A.time
  let stepCostPoly : Polynomial ℕ := Polynomial.C 3 * Lpoly + Polynomial.C 6 + hN.time.comp Lpoly
  let noA : ∀ k, (none : Option K') = some k → Γ' k ≃ Bool := fun _ hk ↦ nomatch hk
  let bstep := BaseOracleStmt.step O' (fun _ ↦ []) qA' noA mBase
  let G' : BaseOracleMachine ea eb f O' (fun _ ↦ []) false :=
    { K := K', k₀ := injKA A.tm.k₀, k₁ := injKA A.tm.k₁, kq := injKN hN.tm.kq, ka := none,
      hka := rfl, hkq_ne_ka := by simp, Γ := Γ', Γk₀Fin := A.tm.Γk₀Fin, qA := qA', aA := noA,
      Λ := Λ', main := injΛA A.tm.main, v₀ := mkσA A.tm.initialState, m := mBase,
      inA := A.inputAlphabet, outA := A.outputAlphabet, time := A.time * stepCostPoly,
      outB := A.outputBoundPoly, len_out := A.length_output_le, run := fun a ↦ ?_ }
  · exact G'.toOracleTM2
  · let mkStk : (∀ k, List (A.tm.Γ k)) → (∀ k, List (hN.tm.Γ k)) → List Bool → List Bool →
        ∀ k', List (Γ' k') := fun SA SN b0 b1 ↦ fun
      | .inl (.inl k) => SA k | .inl (.inr k) => SN k | .inr false => b0 | .inr true => b1
    let emptyN : ∀ k, List (hN.tm.Γ k) := fun _ ↦ []
    let liftCfgA : A.tm.Cfg → TM2.Cfg Γ' Λ' σ' := fun c ↦
      ⟨c.l.map injΛA, mkσA c.var, mkStk c.stk emptyN [] []⟩
    have hupdA : ∀ SA SN b0 b1 k u, Function.update (mkStk SA SN b0 b1) (injKA k) u =
        mkStk (Function.update SA k u) SN b0 b1 := fun _ _ _ _ k _ ↦ funext fun j ↦ by
      rcases j with ((k' | _) | (_ | _)) <;>
        dsimp only [Function.update, mkStk, injKA, Function.comp_apply]
      · by_cases hk : k' = k
        · subst hk; rw [dite_eq_left rfl, dite_eq_left rfl]
        · rw [dite_eq_right (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))), dite_eq_right hk]
      · rw [dite_eq_right (by intro h; cases Sum.inl.inj h)]
      · rw [dite_eq_right (by rintro ⟨⟩)]
      · rw [dite_eq_right (by rintro ⟨⟩)]
    have hupdN : ∀ SA SN b0 b1 k u, Function.update (mkStk SA SN b0 b1) (injKN k) u =
        mkStk SA (Function.update SN k u) b0 b1 := fun _ _ _ _ k _ ↦ funext fun j ↦ by
      rcases j with ((_ | k') | (_ | _)) <;>
        dsimp only [Function.update, mkStk, injKN, Function.comp_apply]
      · rw [dite_eq_right (by intro h; cases Sum.inl.inj h)]
      · by_cases hk : k' = k
        · subst hk; rw [dite_eq_left rfl, dite_eq_left rfl]
        · rw [dite_eq_right (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))), dite_eq_right hk]
      · rw [dite_eq_right (by rintro ⟨⟩)]
      · rw [dite_eq_right (by rintro ⟨⟩)]
    have hupdB0 : ∀ SA SN b0 b1 u,
        Function.update (mkStk SA SN b0 b1) (.inr false) u = mkStk SA SN u b1 :=
      fun _ _ _ _ _ ↦ funext fun j ↦ by
        rcases j with ((_ | _) | (_ | _)) <;> dsimp only [Function.update, mkStk] <;>
          first | rw [dite_eq_left rfl] | rw [dite_eq_right (by rintro ⟨⟩)]
    have hupdB1 : ∀ SA SN b0 b1 u,
        Function.update (mkStk SA SN b0 b1) (.inr true) u = mkStk SA SN b0 u :=
      fun _ _ _ _ _ ↦ funext fun j ↦ by
        rcases j with ((_ | _) | (_ | _)) <;> dsimp only [Function.update, mkStk] <;>
          first | rw [dite_eq_left rfl] | rw [dite_eq_right (by rintro ⟨⟩)]
    have hstep1 : ∀ (l : A.tm.Λ) (vA : A.tm.σ) (SA : ∀ k, List (A.tm.Γ k)),
        ∃ s ≤ 3 * (SA A.tm.kq).length + 6 + hN.time.eval (SA A.tm.kq).length,
          (flip bind bstep)^[s] (some (liftCfgA ⟨some l, vA, SA⟩)) =
            some (liftCfgA (OracleTM2.stepAux O A.tm.queryAlpha (A.tm.m l) vA SA)) := by
      intro l vA SA; rw [A.hm l]
      cases hprog : A.prog l with
      | push _ _ _ | peek _ _ _ | pop _ _ _ | load _ _ | goto _ =>
        refine ⟨1, by omega, ?_⟩; change some ((mBase (injΛA l)).stepAux _ _ _ _ _ _) = _
        dsimp only [mBase, injΛA, Function.comp_apply]; rw [hprog]
        simp only [BaseOracleStmt.stepAux, AtomicInstr.toOracleStmt, OracleTM2.stepAux_push,
          OracleTM2.stepAux_peek, OracleTM2.stepAux_pop, OracleTM2.stepAux_load,
          OracleTM2.stepAux_goto, liftCfgA, mkσA, Option.map_some, hupdA]; rfl
      | halt =>
        refine ⟨1, by omega, ?_⟩; change some ((mBase (injΛA l)).stepAux _ _ _ _ _ _) = _
        dsimp only [mBase, injΛA, Function.comp_apply]; rw [hprog]
        simp only [BaseOracleStmt.stepAux, AtomicInstr.toOracleStmt, OracleTM2.stepAux_halt,
          liftCfgA, Option.map_none]
      | branch cf n₁ n₂ =>
        refine ⟨1, by omega, ?_⟩; change some ((mBase (injΛA l)).stepAux _ _ _ _ _ _) = _
        dsimp only [mBase, injΛA, Function.comp_apply]; rw [hprog]
        cases hcv : cf vA <;> (simp only [BaseOracleStmt.stepAux, AtomicInstr.toOracleStmt,
          OracleTM2.stepAux_branch, OracleTM2.stepAux_goto, liftCfgA, mkσA, hcv,
          Bool.cond_false, Bool.cond_true, Option.map_some]; rfl)
      | query qf n =>
        let w := SA A.tm.kq; let wb := w.map A.tm.queryAlpha
        have hp0 : bstep (liftCfgA ⟨some l, vA, SA⟩) =
            some ⟨some (.inr (.inl 0)), mkσRet vA l, mkStk SA emptyN [] []⟩ := by
          change some ((mBase (injΛA l)).stepAux _ _ _ _ _ _) = _
          dsimp only [mBase, injΛA, Function.comp_apply]; rw [hprog]
          simp only [BaseOracleStmt.stepAux, mkσA, mkσRet]
        have hdup : ∀ (u : List (A.tm.Γ A.tm.kq)) (r0 r1 : List Bool), ∃ s ≤ u.length + 1,
            (flip bind bstep)^[s] (some ⟨some (.inr (.inl 0)), mkσRet vA l,
              mkStk (Function.update SA A.tm.kq u) emptyN r0 r1⟩) =
              some ⟨some (.inr (.inl 1)), mkσRet vA l, mkStk (Function.update SA A.tm.kq []) emptyN
                ((u.map A.tm.queryAlpha).reverse ++ r0)
                ((u.map A.tm.queryAlpha).reverse ++ r1)⟩ := fun u ↦ by
          induction u with
          | nil =>
            intro r0 r1; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some ((mBase (.inr (.inl 0))).stepAux _ _ _ _ _ _) = _
            have h0 : mkStk (Function.update SA A.tm.kq []) emptyN r0 r1 (injKA A.tm.kq) = [] := by
              simp [mkStk, injKA]
            dsimp only [mBase, BaseOracleStmt.stepAux]; rw [hupdA, h0]
            simp [mkσRet, Function.update_idem]
          | cons x xs ih =>
            intro r0 r1; rw [List.length_cons, Nat.add_right_comm, List.map_cons, List.reverse_cons,
              List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append]
            have hst : bstep ⟨some (.inr (.inl 0)), mkσRet vA l,
                mkStk (Function.update SA A.tm.kq (x :: xs)) emptyN r0 r1⟩ =
                some ⟨some (.inr (.inl 0)), mkσRet vA l,
                  mkStk (Function.update SA A.tm.kq xs) emptyN
                    (A.tm.queryAlpha x :: r0) (A.tm.queryAlpha x :: r1)⟩ := by
              change some ((mBase (.inr (.inl 0))).stepAux _ _ _ _ _ _) = _
              have hx : mkStk (Function.update SA A.tm.kq (x :: xs)) emptyN r0 r1 (injKA A.tm.kq) =
                  x :: xs := by simp [mkStk, injKA]
              dsimp only [mBase, BaseOracleStmt.stepAux]; rw [hupdA, hx]
              simp only [List.head?_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
                Option.getD_some, List.tail_cons, Function.update_idem]
              rw [hupdB0, hupdB1]
            exact exists_iterate_step hst (ih (A.tm.queryAlpha x :: r0) (A.tm.queryAlpha x :: r1))
        have hp1 : ∃ s ≤ w.length + 1, (flip bind bstep)^[s]
            (some ⟨some (.inr (.inl 0)), mkσRet vA l, mkStk SA emptyN [] []⟩) =
            some ⟨some (.inr (.inl 1)), mkσRet vA l,
              mkStk (Function.update SA A.tm.kq []) emptyN wb.reverse wb.reverse⟩ := by
          simpa [Function.update_eq_self, wb, w] using hdup w [] []
        have hp2 := exists_iterate_bTransfer O' (fun _ ↦ []) qA' noA mBase
          (.inr false) (injKA A.tm.kq) (by simp [injKA]) A.tm.queryAlpha.symm
          (fun s ↦ s.2.2.2.1.map A.tm.queryAlpha.symm)
          (fun s o ↦ (s.1, s.2.1, s.2.2.1, o.map A.tm.queryAlpha, none)) (mkσRet vA l)
          (fun x ↦ by simp) (by simp) (fun _ ↦ rfl) rfl (.inr (.inl 1)) (some (.inr (.inl 2)))
          (some (A.tm.queryAlpha.symm false)) (fun _ ↦ rfl) rfl
          (mkStk (Function.update SA A.tm.kq []) emptyN [] wb.reverse) wb.reverse []
        rw [hupdB0, hupdA, hupdB0, hupdA, List.length_reverse, List.length_map,
          List.reverse_reverse, List.append_nil, Function.update_idem, Function.update_idem,
          show wb.map A.tm.queryAlpha.symm = w by simp [wb, Function.comp_def],
          Function.update_eq_self] at hp2
        have hp3 := exists_iterate_bTransfer O' (fun _ ↦ []) qA' noA mBase
          (.inr true) (injKN hN.tm.k₀) (by simp [injKN]) hN.inputAlphabet.symm
          (fun s ↦ s.2.2.2.2) (fun s o ↦ (s.1, s.2.1, s.2.2.1, none, o)) (mkσRet vA l)
          (fun _ ↦ rfl) rfl (fun _ ↦ rfl) rfl (.inr (.inl 2)) (some (injΛN hN.tm.main))
          (some (hN.inputAlphabet.symm false)) (fun _ ↦ rfl) rfl
          (mkStk SA emptyN [] []) wb.reverse []
        rw [hupdB1, hupdN, hupdB1, hupdN, List.length_reverse, List.length_map,
          List.reverse_reverse, List.append_nil, Function.update_eq_self_iff.mpr rfl,
          show Function.update emptyN hN.tm.k₀ (wb.map hN.inputAlphabet.symm) =
            (hN.tm.initList (wb.map hN.inputAlphabet.invFun)).stk from funext fun k ↦ by
            dsimp only [Function.update]; by_cases hk : k = hN.tm.k₀ <;>
              [ (subst hk; simp [BoolOracleFinTM2.initList_def, Equiv.invFun_as_coe]);
                simp [hk, emptyN, BoolOracleFinTM2.initList_def] ]] at hp3
        have hNout := hN.outputsFun wb
        have hNstep : BaseOracleStmt.step O' (fun _ ↦ []) hN.tm.queryAlpha
            (fun _ hk ↦ by cases hk) (fun lN ↦ (hN.tm.m lN).toBase) = hN.tm.step O' :=
          funext fun c ↦ by
            rcases c with ⟨_ | lN, vN, SN⟩; · rfl
            · exact congrArg some (OracleTM2.Stmt.stepAux_toBase O' _ hN.tm.queryAlpha
                (fun _ hk ↦ by cases hk) (hN.tm.m lN) vN SN)
        have hp4 : ∃ s ≤ hN.time.eval w.length, (flip bind bstep)^[s]
            (some ⟨some (injΛN hN.tm.main), mkσRet vA l,
              mkStk SA (hN.tm.initList (wb.map hN.inputAlphabet.invFun)).stk [] []⟩) =
            some ⟨some (.inr (.inl 3)), mkσRet vA l,
              mkStk SA (hN.tm.haltList
                ((encodeBool (O wb)).map hN.outputAlphabet.invFun)).stk [] []⟩ :=
          ⟨hNout.steps, by simpa [wb] using hNout.steps_le_m, by
            have h4 := BaseOracleStmt.iterate_lift O' (fun _ ↦ []) hN.tm.queryAlpha qA'
              (fun _ hk ↦ by cases hk) noA injKN (fun _ ↦ Equiv.refl _) injΛN
              (some (.inr (.inl 3))) (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
              (fun vN ↦ (vA, vN, some l, none, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
              (fun SN ↦ mkStk SA SN [] []) (fun _ _ ↦ by simp [mkStk, injKN])
              (fun SN k u ↦ by simpa using hupdN SA SN [] [] k u) (fun _ ↦ rfl) rfl
              (fun _ hk ↦ by cases hk) (fun lN ↦ (hN.tm.m lN).toBase) mBase (fun _ ↦ rfl)
              hNout.steps (by rw [hNstep]; exact hNout.evals_in_steps)
            simpa [liftGCfg, mkσRet, id_eq, BoolOracleFinTM2.initList_def,
              BoolOracleFinTM2.haltList_def] using h4⟩
        have hp5a : bstep ⟨some (.inr (.inl 3)), mkσRet vA l,
            mkStk SA (hN.tm.haltList
              ((encodeBool (O wb)).map hN.outputAlphabet.invFun)).stk [] []⟩ =
            some ⟨some (.inr (.inr n)), mkσRet (qf vA (O wb)) n, mkStk SA emptyN [] []⟩ := by
          have hk1 : (hN.tm.haltList ((encodeBool (O wb)).map hN.outputAlphabet.invFun)).stk
              hN.tm.k₁ = [hN.outputAlphabet.symm (O wb)] := by
            simp [BoolOracleFinTM2.haltList_def, encodeBool, Equiv.invFun_as_coe]
          have hSN : Function.update
              (hN.tm.haltList ((encodeBool (O wb)).map hN.outputAlphabet.invFun)).stk
              hN.tm.k₁ [] = emptyN := funext fun k ↦ by
            dsimp only [Function.update]; by_cases hk : k = hN.tm.k₁ <;>
              [ (subst hk; simp [emptyN]); simp [hk, emptyN, BoolOracleFinTM2.haltList_def] ]
          change some ((mBase (.inr (.inl 3))).stepAux _ _ _ _ _ _) = _
          dsimp only [mBase, BaseOracleStmt.stepAux]; rw [hupdN]
          have hstk1 : mkStk SA (hN.tm.haltList
              ((encodeBool (O wb)).map hN.outputAlphabet.invFun)).stk [] [] (injKN hN.tm.k₁) =
              [hN.outputAlphabet.symm (O wb)] := hk1
          rw [hstk1, List.tail_cons, hSN]; simp [mkσRet, applyQ, hprog]
        have hp5b : bstep ⟨some (.inr (.inr n)), mkσRet (qf vA (O wb)) n, mkStk SA emptyN [] []⟩ =
            some (liftCfgA ⟨some n, qf vA (O wb), SA⟩) := by rfl
        rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans
            (exists_iterate_step hp0 hp1) hp2) hp3)
            (exists_iterate_trans hp4 (exists_iterate_step hp5a
              (exists_iterate_step hp5b ⟨0, le_refl 0, rfl⟩))) with ⟨s, hs, hev⟩
        exact ⟨s, by dsimp only [w] at hs; omega,
          by simpa [AtomicInstr.toOracleStmt, wb, w] using hev⟩
    have hAout := A.outputsFun a; let inA := (ea a).map A.inputAlphabet.invFun
    have hrunA : ∀ (t : ℕ) {c : A.tm.Cfg}, t ≤ A.time.eval (ea a).length →
        (flip bind (A.tm.step O))^[t] (some (A.tm.initList inA)) = some c →
        ∃ s ≤ t * stepCostPoly.eval (ea a).length,
          (flip bind bstep)^[s] (some (liftCfgA (A.tm.initList inA))) = some (liftCfgA c) := by
      intro t; induction t with
      | zero => intro _ _ hc; obtain rfl := Option.some.inj hc; exact ⟨0, Nat.zero_le _, rfl⟩
      | succ t ih =>
        intro c ht hc; rw [Function.iterate_succ_apply'] at hc
        rcases hpre : (flip bind (A.tm.step O))^[t] (some (A.tm.initList inA)) with _ | c₀
        · rw [hpre] at hc; cases hc
        · rw [hpre] at hc; change A.tm.step O c₀ = some c at hc
          rcases ih (by omega) hpre with ⟨s₁, hs₁, hr₁⟩
          rcases c₀ with ⟨_ | l, vA, SA⟩; · simp [BoolOracleFinTM2.step_def] at hc
          · obtain rfl := Option.some.inj hc; rcases hstep1 l vA SA with ⟨s₂, hs₂, hr₂⟩
            have hinit_le : ((A.tm.initList inA).stk A.tm.kq).length ≤ (ea a).length := by
              have hcast : ∀ {k₁ k₂ : A.tm.K} (h : k₁ = k₂) (l : List (A.tm.Γ k₂)),
                  (h ▸ l : List (A.tm.Γ k₁)).length = l.length := by rintro _ _ rfl _; rfl
              simp only [BoolOracleFinTM2.initList_def]; split_ifs with hk
              · rw [hcast hk inA]; simp [inA]
              · simp
            have hkq_len : (SA A.tm.kq).length ≤ (ea a).length + A.time.eval (ea a).length := by
              have hl := A.tm.length_iterate_step_stk_le O t hpre A.tm.kq; dsimp only at hl
              have hmul : t * A.tm.stepPushBound ≤ t := by
                simpa using Nat.mul_le_mul_left t A.stepPushBound_le_one
              omega
            have hNmono : hN.time.eval (SA A.tm.kq).length ≤
                (hN.time.comp Lpoly).eval (ea a).length := by
              rw [Polynomial.eval_comp]
              exact hN.time.monotone_eval_nat (by simpa [Lpoly] using hkq_len)
            have hL : Lpoly.eval (ea a).length = (ea a).length + A.time.eval (ea a).length := by
              simp [Lpoly]
            have hsc : 3 * (SA A.tm.kq).length + 6 + hN.time.eval (SA A.tm.kq).length ≤
                stepCostPoly.eval (ea a).length := by
              simp only [stepCostPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
              omega
            rcases exists_iterate_trans ⟨s₁, hs₁, hr₁⟩ ⟨s₂, hs₂.trans hsc, hr₂⟩ with ⟨s, hs, hev⟩
            exact ⟨s, hs.trans (le_of_eq (Nat.succ_mul _ _).symm), hev⟩
    rcases hrunA hAout.steps hAout.steps_le_m hAout.evals_in_steps with ⟨s, hs, hev⟩
    have hstk_single : ∀ (k₀ : A.tm.K) (L₀ : List (A.tm.Γ k₀)),
        mkStk (fun k ↦ @dite (List (A.tm.Γ k)) (k = k₀) (A.tm.KDecidableEq k k₀)
            (fun h ↦ h ▸ L₀) (fun _ ↦ [])) emptyN [] [] =
          fun k' ↦ @dite (List (Γ' k')) (k' = injKA k₀)
            ((inferInstance : DecidableEq K') k' (injKA k₀)) (fun h ↦ h ▸ L₀) (fun _ ↦ []) :=
      fun k₀ L₀ ↦ funext fun j ↦ by
        rcases j with ((k | _) | (_ | _)) <;>
          dsimp only [mkStk, emptyN, injKA, Function.comp_apply]
        · by_cases hk : k = k₀
          · subst hk; rw [dite_eq_left rfl, dite_eq_left rfl]
          · rw [dite_eq_right (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))), dite_eq_right hk]
        · rw [dite_eq_right (by intro h; cases Sum.inl.inj h)]
        · rw [dite_eq_right (by rintro ⟨⟩)]
        · rw [dite_eq_right (by rintro ⟨⟩)]
    have hinitCfg : liftCfgA (A.tm.initList inA) =
        ⟨some (injΛA A.tm.main), mkσA A.tm.initialState,
          fun k' ↦ @dite (List (Γ' k')) (k' = injKA A.tm.k₀)
            ((inferInstance : DecidableEq K') k' (injKA A.tm.k₀)) (fun h ↦ h ▸ inA)
            (fun _ ↦ [])⟩ := by
      simp only [liftCfgA, BoolOracleFinTM2.initList_def]
      exact cfg_ext rfl rfl (fun j ↦ congrFun (hstk_single A.tm.k₀ inA) j)
    have hhaltCfg : liftCfgA (A.tm.haltList ((eb (f a)).map A.outputAlphabet.invFun)) =
        ⟨none, mkσA A.tm.initialState,
          fun k' ↦ @dite (List (Γ' k')) (k' = injKA A.tm.k₁)
            ((inferInstance : DecidableEq K') k' (injKA A.tm.k₁))
            (fun h ↦ h ▸ (eb (f a)).map A.outputAlphabet.invFun) (fun _ ↦ [])⟩ := by
      simp only [liftCfgA, BoolOracleFinTM2.haltList_def]
      exact cfg_ext rfl rfl (fun j ↦ congrFun (hstk_single A.tm.k₁ _) j)
    rw [hinitCfg, hhaltCfg] at hev
    exact ⟨s, hs.trans (by
      simp only [Polynomial.eval_mul]; exact Nat.mul_le_mul_right _ hAout.steps_le_m), hev⟩
end Turing
/-! ### Section 2: Public Oracle Combinators -/
namespace Computability
open Turing
section OracleCombinators
variable {α β γ αΓ βΓ γΓ : Type}
/-- Every polytime function is polytime relative to any decision oracle `O`. -/
theorem ComputableInPolyTime.toOracle {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (O : List Bool → Bool) (hf : ComputableInPolyTime ea eb f) :
    OracleComputableInPolyTime O ea eb f :=
  let ⟨M⟩ := computableInPolyTime_iff.mp hf; ⟨(M.toBase O (fun _ ↦ []) false).toOracleTM2⟩
/-- Extensionality in the oracle argument for `OracleComputableInPolyTime`. -/
theorem OracleComputableInPolyTime.of_oracle_eq {O₁ O₂ : List Bool → Bool} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} (h : ∀ w, O₁ w = O₂ w)
    (hf : OracleComputableInPolyTime O₁ ea eb f) : OracleComputableInPolyTime O₂ ea eb f := by
  have heq : O₁ = O₂ := funext h; rwa [← heq]
/-- Sequential composition of decision-oracle polynomial-time computable functions. -/
theorem OracleComputableInPolyTime.comp {O : List Bool → Bool} {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : OracleComputableInPolyTime O ea eb f) (hg : OracleComputableInPolyTime O eb ec g) :
    OracleComputableInPolyTime O ea ec (g ∘ f) := by
  rcases hf with ⟨M₁⟩; rcases hg with ⟨M₂⟩; exact ⟨(M₁.toBase.comp M₂.toBase).toOracleTM2⟩
/-- Cartesian pairing of decision-oracle polynomial-time computable functions. -/
theorem OracleComputableInPolyTime.prodMk {O : List Bool → Bool} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
    (hf₁ : OracleComputableInPolyTime O ea eb f₁) (hf₂ : OracleComputableInPolyTime O ea ec f₂) :
    OracleComputableInPolyTime O ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  have _ : Fintype βΓ := Fintype.ofFinite βΓ; have _ : Fintype γΓ := Fintype.ofFinite γΓ
  rcases hf₁ with ⟨M₁⟩; rcases hf₂ with ⟨M₂⟩; exact ⟨(M₁.toBase.prodMk M₂.toBase).toOracleTM2⟩
/-- A decision oracle `O` is computable in polynomial time relative to itself via one query. -/
theorem OracleComputableInPolyTime.singleQuery (O : List Bool → Bool) :
    OracleComputableInPolyTime O (id : List Bool → List Bool) encodeBool O :=
  ⟨singleQueryOracleTM2 O⟩
/-- Oracle inlining: if `O` is computable relative to `O'`, then `FP^O ⊆ FP^{O'}`. -/
theorem OracleComputableInPolyTime.inline {O O' : List Bool → Bool} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} (hM : OracleComputableInPolyTime O ea eb f)
    (hO : OracleComputableInPolyTime O' (id : List Bool → List Bool) encodeBool O) :
    OracleComputableInPolyTime O' ea eb f := by
  rcases hM with ⟨M⟩; rcases hO with ⟨N⟩; exact ⟨inlineOracleTM2 M N⟩
/-- Complement invariance of decision oracles (`O ↦ !O`). -/
theorem OracleComputableInPolyTime.comp_not_oracle {O : List Bool → Bool} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} (hf : OracleComputableInPolyTime O ea eb f) :
    OracleComputableInPolyTime (fun w ↦ !(O w)) ea eb f := by
  rcases hf with ⟨M⟩; exact ⟨compNotOracleTM2 M⟩
/-- Boolean negation preserves `OracleComputableInPolyTime`. -/
theorem OracleComputableInPolyTime.not {O : List Bool → Bool} {ea : α → List αΓ} {f : α → Bool}
    (hf : OracleComputableInPolyTime O ea encodeBool f) :
    OracleComputableInPolyTime O ea encodeBool (fun x ↦ !(f x)) :=
  hf.comp ((computableInPolyTime_iff.mpr ⟨notComputableInPolyTime⟩).toOracle O)
/-- Boolean conjunction preserves `OracleComputableInPolyTime`. -/
theorem OracleComputableInPolyTime.and {O : List Bool → Bool} {ea : α → List αΓ} {f g : α → Bool}
    (hf : OracleComputableInPolyTime O ea encodeBool f)
    (hg : OracleComputableInPolyTime O ea encodeBool g) :
    OracleComputableInPolyTime O ea encodeBool (fun x ↦ f x && g x) :=
  (hf.prodMk hg).comp ((computableInPolyTime_iff.mpr ⟨andComputableInPolyTime⟩).toOracle O)
/-- Boolean disjunction preserves `OracleComputableInPolyTime`. -/
theorem OracleComputableInPolyTime.or {O : List Bool → Bool} {ea : α → List αΓ} {f g : α → Bool}
    (hf : OracleComputableInPolyTime O ea encodeBool f)
    (hg : OracleComputableInPolyTime O ea encodeBool g) :
    OracleComputableInPolyTime O ea encodeBool (fun x ↦ f x || g x) :=
  (hf.prodMk hg).comp ((computableInPolyTime_iff.mpr ⟨orComputableInPolyTime⟩).toOracle O)
/-- Conditional branching `if c x then f x else g x` preserves `OracleComputableInPolyTime`. -/
theorem OracleComputableInPolyTime.ite {O : List Bool → Bool} [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} {c : α → Bool} {f g : α → β}
    (hc : OracleComputableInPolyTime O ea encodeBool c)
    (hf : OracleComputableInPolyTime O ea eb f) (hg : OracleComputableInPolyTime O ea eb g) :
    OracleComputableInPolyTime O ea eb (fun x ↦ if c x then f x else g x) :=
  let s := computableInPolyTime_snd encodeBool (encodeProdList eb eb)
  (hc.prodMk (hf.prodMk hg)).comp ((ComputableInPolyTime.ite
    (computableInPolyTime_fst encodeBool (encodeProdList eb eb))
    (s.comp (computableInPolyTime_fst eb eb)) (s.comp (computableInPolyTime_snd eb eb))).toOracle O)
/-- Every polytime function is polytime relative to any function oracle `O`. -/
theorem ComputableInPolyTime.toFuncOracle {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (O : List Bool → List Bool) (hf : ComputableInPolyTime ea eb f) :
    FuncOracleComputableInPolyTime O ea eb f :=
  let ⟨M⟩ := computableInPolyTime_iff.mp hf; ⟨(M.toBase (fun _ ↦ false) O true).toFuncOracleTM2⟩
/-- Extensionality in the oracle argument for `FuncOracleComputableInPolyTime`. -/
theorem FuncOracleComputableInPolyTime.of_oracle_eq {O₁ O₂ : List Bool → List Bool}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (h : ∀ w, O₁ w = O₂ w)
    (hf : FuncOracleComputableInPolyTime O₁ ea eb f) :
    FuncOracleComputableInPolyTime O₂ ea eb f := by have heq : O₁ = O₂ := funext h; rwa [← heq]
/-- Composition of function-oracle polytime functions under a polynomial oracle length bound. -/
theorem FuncOracleComputableInPolyTime.comp {O : List Bool → List Bool} {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hB : ∃ B : Polynomial ℕ, ∀ w, (O w).length ≤ B.eval w.length)
    (hf : FuncOracleComputableInPolyTime O ea eb f)
    (hg : FuncOracleComputableInPolyTime O eb ec g) :
    FuncOracleComputableInPolyTime O ea ec (g ∘ f) := by
  rcases hB with ⟨B, hB⟩; rcases hf with ⟨M₁⟩; rcases hg with ⟨M₂⟩
  exact ⟨((M₁.toBase B hB).comp (M₂.toBase B hB)).toFuncOracleTM2⟩
/-- Pairing of function-oracle polytime functions under a polynomial oracle length bound. -/
theorem FuncOracleComputableInPolyTime.prodMk {O : List Bool → List Bool} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
    (hB : ∃ B : Polynomial ℕ, ∀ w, (O w).length ≤ B.eval w.length)
    (hf₁ : FuncOracleComputableInPolyTime O ea eb f₁)
    (hf₂ : FuncOracleComputableInPolyTime O ea ec f₂) :
    FuncOracleComputableInPolyTime O ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  have _ : Fintype βΓ := Fintype.ofFinite βΓ; have _ : Fintype γΓ := Fintype.ofFinite γΓ
  rcases hB with ⟨B, hB⟩; rcases hf₁ with ⟨M₁⟩; rcases hf₂ with ⟨M₂⟩
  exact ⟨((M₁.toBase B hB).prodMk (M₂.toBase B hB)).toFuncOracleTM2⟩
/-- A function oracle `O` is computable in polynomial time relative to itself via one query. -/
theorem FuncOracleComputableInPolyTime.singleQuery (O : List Bool → List Bool) :
    FuncOracleComputableInPolyTime O (id : List Bool → List Bool) (id : List Bool → List Bool) O :=
  ⟨singleQueryFuncOracleTM2 O⟩
end OracleCombinators

/-! ### Section 3: Relativized Decision Classes and the Polynomial Hierarchy -/

section RelativizedDefs
variable {α β γ δ αΓ βΓ : Type}
/-- Characteristic decision oracle of a binary language `A : Set (List Bool)`. -/
noncomputable def setOracle (A : Set (List Bool)) : List Bool → Bool := by
  classical exact fun w ↦ decide (w ∈ A)
lemma setOracle_def (A : Set (List Bool)) (w : List Bool) :
    setOracle A w = @decide (w ∈ A) (Classical.propDecidable _) := by classical rfl
@[simp, grind =] lemma setOracle_eq_true_iff {A : Set (List Bool)} {w : List Bool} :
    setOracle A w = true ↔ w ∈ A := by classical simp [setOracle]
@[simp, grind =] lemma setOracle_eq_false_iff {A : Set (List Bool)} {w : List Bool} :
    setOracle A w = false ↔ w ∉ A := by classical simp [setOracle]
/-- Characteristic decision oracle of a language `A : Set β` encoded by `eb : β → List Bool`. -/
noncomputable def langOracle (eb : β → List Bool) (A : Set β) : List Bool → Bool := by
  classical exact fun w ↦ decide (∃ y : β, eb y = w ∧ y ∈ A)
lemma langOracle_def (eb : β → List Bool) (A : Set β) (w : List Bool) :
    langOracle eb A w = @decide (∃ y : β, eb y = w ∧ y ∈ A) (Classical.propDecidable _) := by
  classical rfl
@[simp, grind =] lemma langOracle_eq_true_iff {eb : β → List Bool} {A : Set β} {w : List Bool} :
    langOracle eb A w = true ↔ ∃ y : β, eb y = w ∧ y ∈ A := by classical simp [langOracle]
lemma langOracle_eq_setOracle_image (eb : β → List Bool) (A : Set β) :
    langOracle eb A = setOracle (eb '' A) := funext fun w ↦ Bool.eq_iff_iff.mpr <| by
  simp only [langOracle_eq_true_iff, setOracle_eq_true_iff, Set.mem_image]
  exact ⟨fun ⟨y, hy, hA⟩ ↦ ⟨y, hA, hy⟩, fun ⟨y, hA, hy⟩ ↦ ⟨y, hy, hA⟩⟩
@[simp, grind =] lemma langOracle_id (A : Set (List Bool)) :
    langOracle (id : List Bool → List Bool) A = setOracle A := by
  rw [langOracle_eq_setOracle_image, Set.image_id]
lemma langOracle_apply_of_injective {eb : β → List Bool} (hinj : Function.Injective eb)
    (A : Set β) (y : β) : langOracle eb A (eb y) = true ↔ y ∈ A := by
  simp only [langOracle_eq_true_iff]
  exact ⟨fun ⟨y', hy', hA⟩ ↦ hinj hy' ▸ hA, fun hA ↦ ⟨y, rfl, hA⟩⟩
/-- Canonical function oracle of `g : γ → δ` encoded by `ec, ed`, returning `[]` off `range ec`. -/
noncomputable def funcOracle (ec : γ → List Bool) (ed : δ → List Bool) (g : γ → δ) :
    List Bool → List Bool := by
  classical exact fun w ↦ if h : ∃ c : γ, ec c = w then ed (g h.choose) else []
lemma funcOracle_def (ec : γ → List Bool) (ed : δ → List Bool) (g : γ → δ) (w : List Bool) :
    funcOracle ec ed g w = @dite _ (∃ c : γ, ec c = w) (Classical.propDecidable _)
      (fun h ↦ ed (g h.choose)) (fun _ ↦ []) := by classical rfl
lemma funcOracle_apply_of_injective {ec : γ → List Bool} (hinj : Function.Injective ec)
    (ed : δ → List Bool) (g : γ → δ) (c : γ) : funcOracle ec ed g (ec c) = ed (g c) := by
  classical
  have hex : ∃ c' : γ, ec c' = ec c := ⟨c, rfl⟩
  simp only [funcOracle, dite_eq_left hex]; rw [hinj hex.choose_spec]
lemma funcOracle_eq_nil_of_not_mem_range (ec : γ → List Bool) (ed : δ → List Bool) (g : γ → δ)
    {w : List Bool} (hw : w ∉ Set.range ec) : funcOracle ec ed g w = [] := by
  classical simp only [funcOracle, dite_eq_right (show ¬ ∃ c : γ, ec c = w from hw)]
/-- Relativized deterministic polynomial time $\mathrm{P}^O_{e_\alpha}$. -/
def InPOracle (ea : α → List αΓ) (O : List Bool → Bool) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ OracleComputableInPolyTime O ea encodeBool d
lemma inPOracle_def (ea : α → List αΓ) (O : List Bool → Bool) (L : Set α) :
    InPOracle ea O L = (∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧
      OracleComputableInPolyTime O ea encodeBool d) := by rfl
@[simp, grind =] lemma inPOracle_iff {ea : α → List αΓ} {O : List Bool → Bool} {L : Set α} :
    InPOracle ea O L ↔ ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧
      OracleComputableInPolyTime O ea encodeBool d := Iff.rfl
/-- Relativized nondeterministic polynomial time $\mathrm{NP}^O_{e_\alpha}$ (fixed-length). -/
def InNPOracle (ea : α → List αΓ) (O : List Bool → Bool) (L : Set α) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    OracleComputableInPolyTime O (encodeProdList ea id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length = q.eval (ea x).length ∧ V (x, w) = true
lemma inNPOracle_def (ea : α → List αΓ) (O : List Bool → Bool) (L : Set α) :
    InNPOracle ea O L = (∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
      OracleComputableInPolyTime O (encodeProdList ea id) encodeBool V ∧
        ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length = q.eval (ea x).length ∧ V (x, w) = true) := by rfl
@[simp, grind =] lemma inNPOracle_iff {ea : α → List αΓ} {O : List Bool → Bool} {L : Set α} :
    InNPOracle ea O L ↔ ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
      OracleComputableInPolyTime O (encodeProdList ea id) encodeBool V ∧
        ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length = q.eval (ea x).length ∧ V (x, w) = true := Iff.rfl
/-- Relativized deterministic polynomial time $\mathrm{P}^{\mathcal{C}}_{e_\alpha}$. -/
def InPOracleClass (ea : α → List αΓ) (C : Set (Set (List Bool))) (L : Set α) : Prop :=
  ∃ A ∈ C, InPOracle ea (setOracle A) L
lemma inPOracleClass_def (ea : α → List αΓ) (C : Set (Set (List Bool))) (L : Set α) :
    InPOracleClass ea C L = (∃ A ∈ C, InPOracle ea (setOracle A) L) := by rfl
@[simp, grind =] lemma inPOracleClass_iff {ea : α → List αΓ} {C : Set (Set (List Bool))}
    {L : Set α} : InPOracleClass ea C L ↔ ∃ A ∈ C, InPOracle ea (setOracle A) L := Iff.rfl
/-- Relativized nondeterministic polynomial time $\mathrm{NP}^{\mathcal{C}}_{e_\alpha}$. -/
def InNPOracleClass (ea : α → List αΓ) (C : Set (Set (List Bool))) (L : Set α) : Prop :=
  ∃ A ∈ C, InNPOracle ea (setOracle A) L
lemma inNPOracleClass_def (ea : α → List αΓ) (C : Set (Set (List Bool))) (L : Set α) :
    InNPOracleClass ea C L = (∃ A ∈ C, InNPOracle ea (setOracle A) L) := by rfl
@[simp, grind =] lemma inNPOracleClass_iff {ea : α → List αΓ} {C : Set (Set (List Bool))}
    {L : Set α} : InNPOracleClass ea C L ↔ ∃ A ∈ C, InNPOracle ea (setOracle A) L := Iff.rfl
/-- Polynomial-time Turing reducibility $L_1 \le_T^{\mathrm{p}} L_2$ via `langOracle eb L₂`. -/
def PolyTimeTuringReducible (ea : α → List αΓ) (eb : β → List Bool)
    (L₁ : Set α) (L₂ : Set β) : Prop := InPOracle ea (langOracle eb L₂) L₁
lemma polyTimeTuringReducible_def (ea : α → List αΓ) (eb : β → List Bool) (L₁ : Set α)
    (L₂ : Set β) :
    PolyTimeTuringReducible ea eb L₁ L₂ = InPOracle ea (langOracle eb L₂) L₁ := by rfl
@[simp, grind =] lemma polyTimeTuringReducible_iff {ea : α → List αΓ} {eb : β → List Bool}
    {L₁ : Set α} {L₂ : Set β} :
    PolyTimeTuringReducible ea eb L₁ L₂ ↔ InPOracle ea (langOracle eb L₂) L₁ := Iff.rfl
/-- Polynomial-time function Turing reducibility $f \le_T^{\mathrm{p}} g$ via `funcOracle`. -/
def FuncPolyTimeTuringReducible (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List Bool) (ed : δ → List Bool) (f : α → β) (g : γ → δ) : Prop :=
  FuncOracleComputableInPolyTime (funcOracle ec ed g) ea eb f
lemma funcPolyTimeTuringReducible_def (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List Bool) (ed : δ → List Bool) (f : α → β) (g : γ → δ) :
    FuncPolyTimeTuringReducible ea eb ec ed f g =
      FuncOracleComputableInPolyTime (funcOracle ec ed g) ea eb f := by rfl
@[simp, grind =] lemma funcPolyTimeTuringReducible_iff {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List Bool} {ed : δ → List Bool} {f : α → β} {g : γ → δ} :
    FuncPolyTimeTuringReducible ea eb ec ed f g ↔
      FuncOracleComputableInPolyTime (funcOracle ec ed g) ea eb f := Iff.rfl
/-- Recursive oracle polynomial hierarchy $\Sigma_k^{\mathrm{p}}$. -/
def InSigmaP : ∀ {α αΓ : Type}, (α → List αΓ) → ℕ → Set α → Prop
  | _, _, ea, 0, L => InP ea L
  | _, _, ea, k + 1, L =>
    ∃ A : Set (List Bool), InSigmaP (id : List Bool → List Bool) k A ∧ InNPOracle ea (setOracle A) L
@[simp, grind =] lemma inSigmaP_zero {ea : α → List αΓ} {L : Set α} :
    InSigmaP ea 0 L ↔ InP ea L := Iff.rfl
@[simp, grind =] lemma inSigmaP_succ {ea : α → List αΓ} {k : ℕ} {L : Set α} :
    InSigmaP ea (k + 1) L ↔ ∃ A : Set (List Bool),
      InSigmaP (id : List Bool → List Bool) k A ∧ InNPOracle ea (setOracle A) L := Iff.rfl
/-- Universal level $\Pi_k^{\mathrm{p}}$ of the polynomial hierarchy. -/
def InPiP (ea : α → List αΓ) (k : ℕ) (L : Set α) : Prop := InSigmaP ea k Lᶜ
lemma inPiP_def (ea : α → List αΓ) (k : ℕ) (L : Set α) :
    InPiP ea k L = InSigmaP ea k Lᶜ := by rfl
@[simp, grind =] lemma inPiP_iff {ea : α → List αΓ} {k : ℕ} {L : Set α} :
    InPiP ea k L ↔ InSigmaP ea k Lᶜ := Iff.rfl
/-- The polynomial hierarchy $\mathrm{PH} = \bigcup_{k \in \mathbb{N}} \Sigma_k^{\mathrm{p}}$. -/
def InPH (ea : α → List αΓ) (L : Set α) : Prop := ∃ k : ℕ, InSigmaP ea k L
lemma inPH_def (ea : α → List αΓ) (L : Set α) :
    InPH ea L = (∃ k : ℕ, InSigmaP ea k L) := by rfl
@[simp, grind =] lemma inPH_iff {ea : α → List αΓ} {L : Set α} :
    InPH ea L ↔ ∃ k : ℕ, InSigmaP ea k L := Iff.rfl
/-- $\mathrm{PH}$-hardness under polynomial-time Turing reductions. -/
def IsPHHardTuring (eb : β → List Bool) (L : Set β) : Prop :=
  ∀ A : Set (List Bool), InPH (id : List Bool → List Bool) A → PolyTimeTuringReducible id eb A L
lemma isPHHardTuring_def (eb : β → List Bool) (L : Set β) :
    IsPHHardTuring eb L = (∀ A : Set (List Bool),
      InPH (id : List Bool → List Bool) A → PolyTimeTuringReducible id eb A L) := by rfl
@[simp, grind =] lemma isPHHardTuring_iff {eb : β → List Bool} {L : Set β} :
    IsPHHardTuring eb L ↔ ∀ A : Set (List Bool),
      InPH (id : List Bool → List Bool) A → PolyTimeTuringReducible id eb A L := Iff.rfl
end RelativizedDefs
/-! ### Section 4: Closure Properties, Transfer Theorems, and Non-Vacuity Witnesses -/
section ClosureTheorems
variable {α β γ αΓ βΓ : Type}
private lemma finite_of_oraclePoly {O : List Bool → Bool} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (hf : OracleComputableInPolyTime O ea eb f) : Finite αΓ := by
  rcases hf with ⟨M⟩; let _ := M.tm.Γk₀Fin; exact Finite.of_equiv _ M.inputAlphabet
private lemma finite_fst_of_oraclePoly_prod {O : List Bool → Bool} {ea : α → List αΓ}
    {f : α × List Bool → Bool}
    (hf : OracleComputableInPolyTime O (encodeProdList ea id) encodeBool f) : Finite αΓ := by
  have _ : Finite (αΓ ⊕ Bool) := finite_of_oraclePoly hf
  exact Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ Bool) Sum.inl_injective
/-- Bounded-length witness characterization of `InNPOracle`. -/
theorem inNPOracle_iff_le {ea : α → List αΓ} {O : List Bool → Bool} {L : Set α} :
    InNPOracle ea O L ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        OracleComputableInPolyTime O (encodeProdList ea id) encodeBool V ∧
          ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true := by
  constructor
  · rintro ⟨q, V, hVO, hVL⟩; have _ : Finite αΓ := finite_fst_of_oraclePoly_prod hVO
    let enc := encodeProdList ea (id : List Bool → List Bool)
    have hchk : ComputableInPolyTime enc encodeBool
        (fun p : α × List Bool ↦ decide (p.2.length = q.eval (ea p.1).length)) :=
      peq (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
        (pfst.comp (computableInPolyTime_evalPoly_unary ea q))
    refine ⟨q, fun p ↦ decide (p.2.length = q.eval (ea p.1).length) && V p,
      (hchk.toOracle O).and hVO, fun x ↦ (hVL x).trans
        ⟨fun ⟨w, hw, hV⟩ ↦ ⟨w, hw.le, by simp [hw, hV]⟩, fun ⟨w, _, hV⟩ ↦ by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hV; exact ⟨w, hV.1, hV.2⟩⟩⟩
  · rintro ⟨q, V, hVO, hVL⟩; have _ : Finite αΓ := finite_fst_of_oraclePoly_prod hVO
    let enc := encodeProdList ea (id : List Bool → List Bool)
    have hk : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ firstTrueIdx p.2) :=
      psnd.comp pfirstTrueIdx
    have hlenW : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ p.2.length) :=
      psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
    have hpayload : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun p : α × List Bool ↦ (p.2.drop (firstTrueIdx p.2 + 1)).take p.2.length) :=
      pslice psnd (hk.comp computableInPolyTime_succ_unary) hlenW
    let V' : α × List Bool → Bool := fun p ↦
      decide (firstTrueIdx p.2 < p.2.length) &&
        V (p.1, (p.2.drop (firstTrueIdx p.2 + 1)).take p.2.length)
    refine ⟨q + Polynomial.C 1, V',
      ((plt hk hlenW).toOracle O).and (((pfst.prodMk hpayload).toOracle O).comp hVO),
      fun x ↦ (hVL x).trans ?_⟩
    set B := q.eval (ea x).length
    have hB1 : (q + Polynomial.C 1).eval (ea x).length = B + 1 := by simp [B]
    rw [hB1]; constructor
    · rintro ⟨u, hu, hVu⟩; let k := B - u.length
      refine ⟨List.replicate k false ++ true :: u, by simp [k]; omega, ?_⟩
      have hidx := firstTrueIdx_replicate_false_cons_true k u
      have hdrop : ((List.replicate k false ++ true :: u).drop (k + 1)).take
          (List.replicate k false ++ true :: u).length = u := by
        have hd : (List.replicate k false ++ true :: u).drop (k + 1) = u := by
          rw [List.drop_append, List.length_replicate, show k + 1 - k = 1 by omega,
            List.drop_eq_nil_of_le (by simp)]; rfl
        rw [hd, List.take_of_length_le (by simp; omega)]
      simp only [V', hidx, hdrop, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by simp [k], hVu⟩
    · rintro ⟨w, hw, hVw⟩; simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hVw
      exact ⟨(w.drop (firstTrueIdx w + 1)).take w.length, by simp [hw], hVw.2⟩
/-- Extensionality in the oracle for `InPOracle`. -/
theorem InPOracle.of_oracle_eq {ea : α → List αΓ} {O₁ O₂ : List Bool → Bool} {L : Set α}
    (h : ∀ w, O₁ w = O₂ w) (hL : InPOracle ea O₁ L) : InPOracle ea O₂ L :=
  let ⟨d, hdL, hdO⟩ := hL; ⟨d, hdL, hdO.of_oracle_eq h⟩
/-- Every language in `InP ea` belongs to `InPOracle ea O` for any oracle `O`. -/
theorem InPOracle.of_inP {ea : α → List αΓ} {O : List Bool → Bool} {L : Set α}
    (hL : InP ea L) : InPOracle ea O L :=
  let ⟨d, hdL, hdP⟩ := inP_iff.mp hL; ⟨d, hdL, hdP.toOracle O⟩
/-- Transitivity of oracle computability ($\mathrm{P}^{\mathrm{P}^{O'}} = \mathrm{P}^{O'}$). -/
theorem InPOracle.trans {ea : α → List αΓ} {O' : List Bool → Bool} {A : Set (List Bool)}
    {L : Set α} (hA : InPOracle (id : List Bool → List Bool) O' A)
    (hL : InPOracle ea (setOracle A) L) : InPOracle ea O' L := by
  rcases hA with ⟨dA, hdAL, hdAO⟩; rcases hL with ⟨dL, hdLL, hdLO⟩
  exact ⟨dL, hdLL, hdLO.inline (hdAO.of_eq fun w ↦ Bool.eq_iff_iff.mpr (by simp [← hdAL w]))⟩
/-- Closure of `InPOracle` under complementation. -/
theorem InPOracle.compl {ea : α → List αΓ} {O : List Bool → Bool} {L : Set α}
    (hL : InPOracle ea O L) : InPOracle ea O Lᶜ :=
  let ⟨d, hdL, hdO⟩ := hL; ⟨fun x ↦ !(d x), fun x ↦ by simp [hdL x], hdO.not⟩
/-- Complement invariance of the oracle in `InPOracle`. -/
theorem InPOracle.compl_oracle {ea : α → List αΓ} {A : Set (List Bool)} {L : Set α}
    (hL : InPOracle ea (setOracle A) L) : InPOracle ea (setOracle Aᶜ) L :=
  let ⟨d, hdL, hdO⟩ := hL
  ⟨d, hdL, hdO.comp_not_oracle.of_oracle_eq fun w ↦ Bool.eq_iff_iff.mpr (by simp)⟩
/-- Downward closure of `InPOracle` under polynomial-time many-one reductions. -/
theorem InPOracle.of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ}
    {O : List Bool → Bool} {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : InPOracle eb O L₂) : InPOracle ea O L₁ := by
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨f, hfP, hfL⟩; rcases h₂ with ⟨d, hdL, hdO⟩
  exact ⟨d ∘ f, fun x ↦ (hfL x).trans (hdL (f x)), (hfP.toOracle O).comp hdO⟩
/-- Every language in `InPOracle ea O` belongs to `InNPOracle ea O`. -/
theorem InPOracle.inNPOracle {ea : α → List αΓ} {O : List Bool → Bool} {L : Set α}
    (hL : InPOracle ea O L) : InNPOracle ea O L := by
  rcases hL with ⟨d, hdL, hdO⟩; have _ : Finite αΓ := finite_of_oraclePoly hdO
  refine ⟨0, fun p ↦ d p.1, (pfst.toOracle O).comp hdO, fun x ↦ ?_⟩
  rw [hdL x]; exact ⟨fun h ↦ ⟨[], by simp, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
/-- Extensionality in the oracle for `InNPOracle`. -/
theorem InNPOracle.of_oracle_eq {ea : α → List αΓ} {O₁ O₂ : List Bool → Bool} {L : Set α}
    (h : ∀ w, O₁ w = O₂ w) (hL : InNPOracle ea O₁ L) : InNPOracle ea O₂ L :=
  let ⟨q, V, hVO, hVL⟩ := hL; ⟨q, V, hVO.of_oracle_eq h, hVL⟩
/-- Complement invariance of the oracle in `InNPOracle`. -/
theorem InNPOracle.compl_oracle {ea : α → List αΓ} {A : Set (List Bool)} {L : Set α}
    (hL : InNPOracle ea (setOracle A) L) : InNPOracle ea (setOracle Aᶜ) L :=
  let ⟨q, V, hVO, hVL⟩ := hL
  ⟨q, V, hVO.comp_not_oracle.of_oracle_eq fun w ↦ Bool.eq_iff_iff.mpr (by simp), hVL⟩
/-- Oracle inlining for $\mathrm{NP}$ ($\mathrm{NP}^{\mathrm{P}^{O'}} = \mathrm{NP}^{O'}$). -/
theorem InNPOracle.of_inPOracle_oracle {ea : α → List αΓ} {O' : List Bool → Bool}
    {A : Set (List Bool)} {L : Set α} (hA : InPOracle (id : List Bool → List Bool) O' A)
    (hL : InNPOracle ea (setOracle A) L) : InNPOracle ea O' L := by
  rcases hA with ⟨dA, hdAL, hdAO⟩; rcases hL with ⟨q, V, hVO, hVL⟩
  exact ⟨q, V, hVO.inline (hdAO.of_eq fun w ↦ Bool.eq_iff_iff.mpr (by simp [← hdAL w])), hVL⟩
/-- Every language in `InP ea` belongs to `InNPOracle ea O` for any oracle `O`. -/
theorem InNPOracle.of_inP {ea : α → List αΓ} {O : List Bool → Bool} {L : Set α}
    (hL : InP ea L) : InNPOracle ea O L := (InPOracle.of_inP hL).inNPOracle
/-- Every language in `InNP ea` belongs to `InNPOracle ea O` for any oracle `O`. -/
theorem InNPOracle.of_inNP {ea : α → List αΓ} {O : List Bool → Bool} {L : Set α}
    (hL : InNP ea L) : InNPOracle ea O L :=
  let ⟨q, V, hVP, hVL⟩ := inNP_iff.mp hL; inNPOracle_iff_le.mpr ⟨q, V, hVP.toOracle O, hVL⟩
/-- Downward closure of `InNPOracle` under polynomial-time many-one reductions. -/
theorem InNPOracle.of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ}
    {O : List Bool → Bool} {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : InNPOracle eb O L₂) :
    InNPOracle ea O L₁ := by
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨f, hfP, hfL⟩
  rcases inNPOracle_iff_le.mp h₂ with ⟨q, V, hVO, hVL⟩
  have _ : Finite αΓ := finite_of_polyTime hfP
  have _ : Finite βΓ := finite_fst_of_oraclePoly_prod hVO
  rcases hfP.exists_output_length_poly with ⟨B, hB⟩
  have hle : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool
      (fun p : α × List Bool ↦ decide (p.2.length ≤ q.eval (eb (f p.1)).length)) :=
    ple (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      ((pfst.comp hfP).comp (computableInPolyTime_evalPoly_unary eb q))
  refine inNPOracle_iff_le.mpr ⟨q.comp B, _,
    (hle.toOracle O).and ((((pfst.comp hfP).prodMk psnd).toOracle O).comp hVO),
    fun x ↦ (hfL x).trans ((hVL (f x)).trans ?_)⟩
  have hqB : q.eval (eb (f x)).length ≤ (q.comp B).eval (ea x).length := by
    rw [Polynomial.eval_comp]; exact q.monotone_eval_nat (hB x)
  exact ⟨fun ⟨w, hw, hV⟩ ↦ ⟨w, hw.trans hqB, by simp [hw, hV]⟩, fun ⟨w, _, hV⟩ ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hV; exact ⟨w, hV.1, hV.2⟩⟩
/-- Many-one reduction into an injectively binary-encoded target induces a Turing reduction. -/
theorem PolyTimeTuringReducible.of_manyOneReducible {ea : α → List αΓ} {eb : β → List Bool}
    {L₁ : Set α} {L₂ : Set β} (hinj : Function.Injective eb)
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) : PolyTimeTuringReducible ea eb L₁ L₂ := by
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨f, hfP, hfL⟩
  have hf_bits : ComputableInPolyTime ea (id : List Bool → List Bool) (eb ∘ f) :=
    hfP.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  exact ⟨fun x ↦ langOracle eb L₂ (eb (f x)),
    fun x ↦ by rw [hfL x, langOracle_apply_of_injective hinj],
    (hf_bits.toOracle (langOracle eb L₂)).comp (OracleComputableInPolyTime.singleQuery _)⟩
/-- Transitivity of polynomial-time Turing reducibility for surjective intermediate `eb`. -/
theorem PolyTimeTuringReducible.trans {ea : α → List αΓ} {eb : β → List Bool}
    {ec : γ → List Bool} {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ} (hsurj : Function.Surjective eb)
    (h₁₂ : PolyTimeTuringReducible ea eb L₁ L₂) (h₂₃ : PolyTimeTuringReducible eb ec L₂ L₃) :
    PolyTimeTuringReducible ea ec L₁ L₃ := by
  rcases h₁₂ with ⟨d₁, hd₁L, hd₁O⟩; rcases h₂₃ with ⟨d₂, hd₂L, ⟨M₂⟩⟩
  have hdec : OracleComputableInPolyTime (langOracle ec L₃) (id : List Bool → List Bool)
      encodeBool (langOracle eb L₂) := by
    refine ⟨{ M₂ with outputsFun := fun w ↦ ?_ }⟩
    let y := Classical.choose (hsurj w); have hy : eb y = w := Classical.choose_spec (hsurj w)
    have hO : langOracle eb L₂ w = d₂ y := by
      rw [← hy]; apply Bool.eq_iff_iff.mpr; simp only [langOracle_eq_true_iff, ← hd₂L y]
      refine ⟨fun ⟨y', hy', hL'⟩ ↦ ?_, fun hL ↦ ⟨y, rfl, hL⟩⟩
      have hout1 := M₂.outputsFun y; have hout2 := M₂.outputsFun y'; rw [hy'] at hout2
      have hhalt : M₂.tm.haltList ((encodeBool (d₂ y)).map M₂.outputAlphabet.invFun) =
          M₂.tm.haltList ((encodeBool (d₂ y')).map M₂.outputAlphabet.invFun) :=
        evalsTo_some_unique hout1.toEvalsTo hout2.toEvalsTo rfl rfl
      have hstk : (encodeBool (d₂ y)).map M₂.outputAlphabet.invFun =
          (encodeBool (d₂ y')).map M₂.outputAlphabet.invFun := by
        simpa [BoolOracleFinTM2.haltList_def] using
          congrArg (fun c : M₂.tm.Cfg ↦ c.stk M₂.tm.k₁) hhalt
      have hbd : d₂ y = d₂ y' := by
        simpa [encodeBool] using List.map_injective_iff.mpr M₂.outputAlphabet.symm.injective hstk
      exact (hd₂L y).mpr (hbd ▸ (hd₂L y').mp hL')
    simpa [hy, hO] using M₂.outputsFun y
  exact ⟨d₁, hd₁L, hd₁O.inline hdec⟩
/-- Upward transfer of `IsPHHardTuring` along a Turing reduction from a surjectively encoded set. -/
theorem IsPHHardTuring.of_turingReducible {eb : β → List Bool} {ec : γ → List Bool}
    {L₁ : Set β} {L₂ : Set γ} (hHard : IsPHHardTuring eb L₁) (hsurj : Function.Surjective eb)
    (hred : PolyTimeTuringReducible eb ec L₁ L₂) : IsPHHardTuring ec L₂ :=
  fun A hA ↦ (hHard A hA).trans hsurj hred
/-- Upward transfer of `IsPHHardTuring` along a many-one reduction (injective target encoding). -/
theorem IsPHHardTuring.of_manyOneReducible {eb : β → List Bool} {ec : γ → List Bool}
    {L₁ : Set β} {L₂ : Set γ} (hHard : IsPHHardTuring eb L₁) (hsurj : Function.Surjective eb)
    (hinj : Function.Injective ec) (hred : PolyTimeManyOneReducible eb ec L₁ L₂) :
    IsPHHardTuring ec L₂ :=
  hHard.of_turingReducible hsurj (PolyTimeTuringReducible.of_manyOneReducible hinj hred)
/-- First level of the oracle polynomial hierarchy coincides with $\mathrm{NP}$. -/
theorem inSigmaP_one_iff_inNP {ea : α → List αΓ} {L : Set α} : InSigmaP ea 1 L ↔ InNP ea L := by
  constructor
  · rintro ⟨A, hAP, hL⟩
    rcases inNPOracle_iff_le.mp (hL.of_inPOracle_oracle (InPOracle.of_inP hAP))
      with ⟨q, V, ⟨MV⟩, hVL⟩
    exact inNP_iff.mpr ⟨q, V, computableInPolyTime_iff.mpr ⟨constFalseOracleToTM2 MV⟩, hVL⟩
  · intro hL; exact ⟨∅, InP.empty (id : List Bool → List Bool), InNPOracle.of_inNP hL⟩
/-- Monotonicity of the polynomial hierarchy levels. -/
theorem inSigmaP_mono {ea : α → List αΓ} {k₁ k₂ : ℕ} {L : Set α} (hk : k₁ ≤ k₂) :
    InSigmaP ea k₁ L → InSigmaP ea k₂ L := by
  have hstep : ∀ {γ γΓ : Type} (eg : γ → List γΓ) (k : ℕ) (S : Set γ),
      InSigmaP eg k S → InSigmaP eg (k + 1) S := by
    intro γ γΓ eg k; induction k generalizing γ γΓ with
    | zero => intro S hS; exact ⟨∅, InP.empty (id : List Bool → List Bool), InNPOracle.of_inP hS⟩
    | succ k ih => intro S ⟨A, hA, hS⟩; exact ⟨A, ih (id : List Bool → List Bool) A hA, hS⟩
  intro hL; induction hk with | refl => exact hL | step _ ih => exact hstep ea _ L ih
/-- Downward closure of every level `InSigmaP _ k` under polynomial-time many-one reductions. -/
theorem inSigmaP_of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ} {k : ℕ}
    {L₁ : Set α} {L₂ : Set β} (hred : PolyTimeManyOneReducible ea eb L₁ L₂) :
    InSigmaP eb k L₂ → InSigmaP ea k L₁ := by
  cases k with
  | zero => exact fun h₂ ↦ h₂.of_manyOneReducible hred
  | succ k => rintro ⟨A, hA, h₂⟩; exact ⟨A, hA, h₂.of_manyOneReducible hred⟩
/-- Downward closure of `InPH` under polynomial-time many-one reductions. -/
theorem inPH_of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : InPH eb L₂) :
    InPH ea L₁ := let ⟨k, hk⟩ := h₂; ⟨k, inSigmaP_of_manyOneReducible hred hk⟩
/-- Non-vacuity witness: every binary language `A` lies in `InPOracle id (setOracle A)`. -/
theorem inPOracle_self (A : Set (List Bool)) :
    InPOracle (id : List Bool → List Bool) (setOracle A) A :=
  ⟨setOracle A, fun _ ↦ by simp, OracleComputableInPolyTime.singleQuery (setOracle A)⟩
/-- Non-vacuity witness: the empty binary language lies in `InSigmaP id 0`. -/
theorem inSigmaP_zero_empty : InSigmaP (id : List Bool → List Bool) 0 (∅ : Set (List Bool)) :=
  InP.empty (id : List Bool → List Bool)
/-- Non-vacuity witness: the empty binary language lies in `InPH id`. -/
theorem inPH_empty : InPH (id : List Bool → List Bool) (∅ : Set (List Bool)) :=
  ⟨0, inSigmaP_zero_empty⟩
/-- Positive and negative non-vacuity witness for `InPOracle`. -/
theorem exists_inPOracle_witness : ∃ A : Set (List Bool),
    InPOracle (id : List Bool → List Bool) (setOracle A) A ∧ [true] ∈ A ∧ [] ∉ A :=
  ⟨{w : List Bool | w.length = 1}, inPOracle_self _, rfl, by simp⟩
end ClosureTheorems
end Computability
