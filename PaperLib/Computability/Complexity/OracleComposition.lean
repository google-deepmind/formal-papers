module

public import PaperLib.Computability.Complexity.OracleSimulation

import all PaperLib.Computability.Complexity.OracleSimulation
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Oracle Subroutine Substitution, Branching, and `#P`-Hardness Transfer

Extends `PaperLib.Computability.Complexity.OracleSimulation` with bounded oracle-subroutine
substitution (`Computability.ComputableInPolyTimeWithOracle.comp_oracle`), closure combinators
and guarded conditional branching for `ComputableInPolyTimeWithOracle`, single-query bounded
oracle access (`Computability.ComputableInPolyTimeWithOracle.query_of_poly_bound`,
`Computability.ComputableInPolyTimeWithOracle.oracleOf_of_poly_bound`), transitivity of
polynomial-time Turing reducibility under polynomial-time encoding-range recognition
(`Computability.PolyTimeTuringReducibleFun.trans_of_inP_range`), upward `#P`-hardness and
`#P`-completeness transfer (`Computability.IsSharpPHard.of_polyTimeTuringReducible`,
`Computability.IsSharpPComplete.of_polyTimeTuringReducible`), and polynomial-time range
deciders for `Computability.encodeZeroOneMatrix` and `Computability.encodeBinaryNatList`.

## Main declarations

- **Oracle-subroutine substitution**:
  `Computability.ComputableInPolyTimeWithOracle.comp_oracle`.
- **Closure, branching, and single-query combinators**:
  `Computability.ComputableInPolyTimeWithOracle.of_eq`,
  `Computability.ComputableInPolyTimeWithOracle.reencode`,
  `Computability.ComputableInPolyTimeWithOracle.comp_poly_left`,
  `Computability.ComputableInPolyTimeWithOracle.comp_poly_right`,
  `Computability.ComputableInPolyTimeWithOracle.ite`,
  `Computability.ComputableInPolyTimeWithOracle.branch_of_decider`,
  `Computability.ComputableInPolyTimeWithOracle.query_of_poly_bound`,
  `Computability.ComputableInPolyTimeWithOracle.oracleOf_of_poly_bound`.
- **Turing-reduction transitivity, `#P`-hardness transfer, and range deciders**:
  `Computability.ComputableInPolyTimeWithOracle.oracleOf_of_polyTimeTuringReducible`,
  `Computability.PolyTimeTuringReducibleFun.trans_of_inP_range`,
  `Computability.IsSharpPHard.of_polyTimeTuringReducible`,
  `Computability.IsSharpPComplete.of_polyTimeTuringReducible`,
  `Computability.inP_range_encodeZeroOneMatrix`,
  `Computability.inP_range_encodeBinaryNatList`.

## References

* Anastasios Kyrillidis, Anshumali Shrivastava, Moshe Y. Vardi, Zhiwei Zhang, *FourierSAT: A
  Fourier Expansion-Based Algebraic Framework for Solving Hybrid Boolean Constraints*,
  arXiv:1912.01032 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace Turing

open Computability StateTransition

/-! ### Section 1: Oracle-Subroutine Substitution (`compOracle`) -/

private abbrev SubOK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6

private abbrev SubOΛ (Λ₁ Λ₂ : Type) := (Λ₁ × Fin 5) ⊕ (Λ₁ × Λ₂ × Fin 6)

private abbrev subOΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (qΓ₁ aΓ₁ qΓ₂ aΓ₂ : Type) : SubOK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr 0 => qΓ₁
  | .inr 1 => aΓ₁
  | .inr 2 | .inr 4 => qΓ₂
  | .inr 3 | .inr 5 => aΓ₂

private noncomputable def OracleTM2ComputableInPolyTime.compOracle
    {α β αΓ βΓ qΓ₁ aΓ₁ qΓ₂ aΓ₂ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ}
    {oracle₁ : List qΓ₁ → List aΓ₁} {oracle₂ : List qΓ₂ → List aΓ₂} {f : α → β}
    (h₁ : OracleTM2ComputableInPolyTime ea eb oracle₁ f)
    (h₂ : OracleTM2ComputableInPolyTime (id : List qΓ₁ → List qΓ₁) (id : List aΓ₁ → List aΓ₁)
      oracle₂ oracle₁) :
    OracleTM2ComputableInPolyTime ea eb oracle₂ f := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin; let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin; let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ := h₁.tm.ΓkQueryFin; let _ := h₁.tm.ΓkAnsFin
  let _ := h₂.tm.ΓkQueryFin; let _ := h₂.tm.ΓkAnsFin
  let _ : Fintype qΓ₁ := Fintype.ofEquiv _ h₁.queryAlphabet
  let _ : Fintype aΓ₁ := Fintype.ofEquiv _ h₁.answerAlphabet
  let _ : Fintype qΓ₂ := Fintype.ofEquiv _ h₂.queryAlphabet
  let _ : Fintype aΓ₂ := Fintype.ofEquiv _ h₂.answerAlphabet
  let K' := SubOK h₁.tm.K h₂.tm.K; let Γ' := subOΓ h₁.tm.Γ h₂.tm.Γ qΓ₁ aΓ₁ qΓ₂ aΓ₂
  let Λ' := SubOΛ h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option (qΓ₁ ⊕ aΓ₁ ⊕ qΓ₂ ⊕ aΓ₂)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let injK₁ : h₁.tm.K → K' := fun k ↦ .inl (.inl k)
  let injK₂ : h₂.tm.K → K' := fun k ↦ .inl (.inr k)
  let injΛ₁ : h₁.tm.Λ × Fin 5 → Λ' := Sum.inl
  let injΛ₂ : h₁.tm.Λ → h₂.tm.Λ × Fin 6 → Λ' := fun l₁ p ↦ .inr (l₁, p)
  let gQ₁ : σ' → Option qΓ₁ | (_, _, some (.inl x)) => some x | _ => none
  let sQ₁ : σ' → Option qΓ₁ → σ' := fun s o ↦ (s.1, s.2.1, o.map Sum.inl)
  let gA₁ : σ' → Option aΓ₁ | (_, _, some (.inr (.inl x))) => some x | _ => none
  let sA₁ : σ' → Option aΓ₁ → σ' := fun s o ↦ (s.1, s.2.1, o.map (Sum.inr ∘ Sum.inl))
  let gQ₂ : σ' → Option qΓ₂ | (_, _, some (.inr (.inr (.inl x)))) => some x | _ => none
  let sQ₂ : σ' → Option qΓ₂ → σ' :=
    fun s o ↦ (s.1, s.2.1, o.map (Sum.inr ∘ Sum.inr ∘ Sum.inl))
  let gA₂ : σ' → Option aΓ₂ | (_, _, some (.inr (.inr (.inr x)))) => some x | _ => none
  let sA₂ : σ' → Option aΓ₂ → σ' :=
    fun s o ↦ (s.1, s.2.1, o.map (Sum.inr ∘ Sum.inr ∘ Sum.inr))
  let dQ₁ := sampleOptO qΓ₁; let dA₁ := sampleOptO aΓ₁
  let dQ₂ := sampleOptO qΓ₂; let dA₂ := sampleOptO aΓ₂
  let m₁ : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ ⊕ h₁.tm.Λ := h₁.tm.m
  let m₂ : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ ⊕ h₂.tm.Λ := h₂.tm.m
  let hostBase : OracleFinTM2 :=
    { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₁ h₁.tm.k₁, kQuery := .inr 2, kAns := .inr 3
      Γ := Γ', Λ := Λ', main := injΛ₁ (h₁.tm.main, 0), σ := σ', initialState := v₀
      Γk₀Fin := h₁.tm.Γk₀Fin, ΓkQueryFin := inferInstanceAs (Fintype qΓ₂)
      ΓkAnsFin := inferInstanceAs (Fintype aΓ₂), m := fun l ↦ .inr l }
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' ⊕ Λ' := fun
    | .inl (l₁, 0) =>
      match m₁ l₁ with
      | .inl stmt =>
        .inl (oracleLiftStmt injK₁ (fun l' ↦ injΛ₁ (l', 0)) none (fun s ↦ s.1)
          (fun s v ↦ (v, s.2)) stmt)
      | .inr _ =>
        .inl (oracleMoveStmt (injK₁ h₁.tm.kQuery) (.inr 0) h₁.queryAlphabet id gQ₁ sQ₁
          (injΛ₁ (l₁, 0)) (some (injΛ₁ (l₁, 1))) dQ₁)
    | .inl (l₁, 1) =>
      .inl (oracleMoveStmt (.inr 0) (injK₂ h₂.tm.k₀) id h₂.inputAlphabet.symm gQ₁ sQ₁
        (injΛ₁ (l₁, 1)) (some (injΛ₂ l₁ (h₂.tm.main, 0))) dQ₁)
    | .inr (l₁, p) =>
      sameOracleStageStmt Γ' injK₂ h₂.tm.kQuery h₂.tm.kAns (.inr 2) (.inr 3) (.inr 4) (.inr 5)
        h₂.queryAlphabet id id id id id id h₂.answerAlphabet.symm
        (injΛ₂ l₁) (some (injΛ₁ (l₁, 2))) (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
        gQ₂ sQ₂ gA₂ sA₂ dQ₂ dA₂ m₂ p
    | .inl (l₁, 2) =>
      .inl (oracleDrainStmt (injK₁ h₁.tm.kAns) dA₁ gA₁ sA₁
        (injΛ₁ (l₁, 2)) (some (injΛ₁ (l₁, 3))))
    | .inl (l₁, 3) =>
      .inl (oracleMoveStmt (injK₂ h₂.tm.k₁) (.inr 1) h₂.outputAlphabet id gA₁ sA₁
        (injΛ₁ (l₁, 3)) (some (injΛ₁ (l₁, 4))) dA₁)
    | .inl (l₁, 4) =>
      let next := match m₁ l₁ with | .inr n => n | .inl _ => l₁
      .inl (oracleMoveStmt (.inr 1) (injK₁ h₁.tm.kAns) id h₁.answerAlphabet.symm gA₁ sA₁
        (injΛ₁ (l₁, 4)) (some (injΛ₁ (next, 0))) dA₁)
  let tm' : OracleFinTM2 := { hostBase with m := prog }
  let B₁ : Polynomial ℕ := Polynomial.X + Polynomial.C (max h₁.tm.stepPushBound 1) * h₁.time
  let T₂ : Polynomial ℕ := h₂.time.comp B₁
  let B₂ : Polynomial ℕ := B₁ + Polynomial.C (max h₂.tm.stepPushBound 1) * T₂
  let pStep : Polynomial ℕ :=
    Polynomial.C 3 * B₁ + Polynomial.C 7 + T₂ * (Polynomial.C 3 * B₂ + Polynomial.C 10)
  let pTime : Polynomial ℕ := h₁.time * pStep
  refine ⟨tm', h₁.inputAlphabet, h₁.outputAlphabet, Equiv.refl qΓ₂, Equiv.refl aΓ₂, pTime,
    fun a ↦ ?_⟩
  let orcHost : List (tm'.Γ tm'.kQuery) → List (tm'.Γ tm'.kAns) :=
    fun q ↦ (oracle₂ (q.map (Equiv.refl qΓ₂))).map (Equiv.refl aΓ₂).invFun
  have horcHost : orcHost = oracle₂ := funext fun q ↦ by simp [orcHost]
  let orc₁ : List (h₁.tm.Γ h₁.tm.kQuery) → List (h₁.tm.Γ h₁.tm.kAns) :=
    fun q ↦ (oracle₁ (q.map h₁.queryAlphabet)).map h₁.answerAlphabet.invFun
  let orc₂ : List (h₂.tm.Γ h₂.tm.kQuery) → List (h₂.tm.Γ h₂.tm.kAns) :=
    fun q ↦ (oracle₂ (q.map h₂.queryAlphabet)).map h₂.answerAlphabet.invFun
  let in₁ := (ea a).map h₁.inputAlphabet.invFun
  let out₁ := (eb (f a)).map h₁.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (Γ' (injK₁ k))) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr _ => []
  let M₁ := mkSubOracleTM2 injK₁ h₁.tm.k₀ h₁.tm.k₁ h₁.tm.kQuery h₁.tm.kAns
    h₁.tm.main h₁.tm.initialState h₁.tm.Γk₀Fin h₁.tm.ΓkQueryFin h₁.tm.ΓkAnsFin m₁
  let M₂ := mkSubOracleTM2 injK₂ h₂.tm.k₀ h₂.tm.k₁ h₂.tm.kQuery h₂.tm.kAns
    h₂.tm.main h₂.tm.initialState h₂.tm.Γk₀Fin h₂.tm.ΓkQueryFin h₂.tm.ΓkAnsFin m₂
  have hout₁ := h₁.outputsFun a
  have hB₁_bd := subOracle_B_bd M₁ orc₁ in₁ h₁.tm.stepPushBound hout₁
    (by simp [in₁] : in₁.length ≤ (ea a).length) rfl
  rw [show (ea a).length + max h₁.tm.stepPushBound 1 * h₁.time.eval (ea a).length =
      B₁.eval (ea a).length by simp [B₁]] at hB₁_bd
  have hmk₁_upd : ∀ (S : ∀ k, List (Γ' (injK₁ k))) (k : h₁.tm.K) (u : List (Γ' (injK₁ k))),
      Function.update (mkStk₁ S) (injK₁ k) u = mkStk₁ (Function.update S k u) := by
    intro S k u; funext j; rcases j with ((k' | _) | _) <;> [skip; rfl; rfl]
    by_cases hk : k' = k
    · subst hk; simp [mkStk₁, injK₁]
    · dsimp only [mkStk₁, injK₁]
      rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
        Function.update_of_ne hk]
  have hphase : ∀ (t : ℕ) (c₁ c₂ : M₁.Cfg),
      (∀ k, (c₁.stk k).length + M₁.runCost orc₁ t c₁ * max M₁.stepPushBound 1 ≤
        B₁.eval (ea a).length) →
      (flip bind (M₁.stepCfg orc₁))^[t] (some c₁) = some c₂ →
      ∃ s', (flip bind (tm'.stepCfg orcHost))^[s']
          (some (oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) none
            (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ c₁)) =
          some (oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) none
            (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ c₂) ∧
        tm'.runCost orcHost s'
          (oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) none
            (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ c₁) ≤
          M₁.runCost orc₁ t c₁ * pStep.eval (ea a).length := by
    intro t; induction t with
    | zero =>
      intro c₁ c₂ _ heq; obtain rfl := Option.some.inj heq
      exact ⟨0, rfl, by simp⟩
    | succ t ih =>
      intro c₁ c₂ hB heq
      rcases c₁ with ⟨_ | l₁, v₁, S₁⟩
      · rw [Function.iterate_succ_apply] at heq
        change (flip bind (M₁.stepCfg orc₁))^[t] (M₁.stepCfg orc₁ ⟨none, v₁, S₁⟩) =
          some c₂ at heq
        rw [show M₁.stepCfg orc₁ ⟨none, v₁, S₁⟩ = none by rfl, iterate_bind_none_o] at heq
        cases heq
      · rcases hs : M₁.step orc₁ ⟨some l₁, v₁, S₁⟩ with _ | ⟨c₁', cost⟩
        · simp [OracleFinTM2.step_def] at hs
        · have hstepCfg : M₁.stepCfg orc₁ ⟨some l₁, v₁, S₁⟩ = some c₁' := by
            simp [OracleFinTM2.stepCfg_def, hs]
          rw [Function.iterate_succ_apply] at heq
          change (flip bind (M₁.stepCfg orc₁))^[t] (M₁.stepCfg orc₁ ⟨some l₁, v₁, S₁⟩) =
            some c₂ at heq
          rw [hstepCfg] at heq
          have hcostPos : 1 ≤ cost := oracle_step_cost_pos M₁ orc₁ hs
          have hrc : M₁.runCost orc₁ (t + 1) ⟨some l₁, v₁, S₁⟩ = cost + M₁.runCost orc₁ t c₁' :=
            OracleFinTM2.runCost_step_some _ _ _ hs
          have hB' : ∀ k, (c₁'.stk k).length + M₁.runCost orc₁ t c₁' * max M₁.stepPushBound 1 ≤
              B₁.eval (ea a).length := fun k ↦ by
            have hstk := oracle_length_step_stk_le M₁ orc₁ hs k
            have h1 := hB k; rw [hrc, Nat.add_mul] at h1; omega
          obtain ⟨sTail, hitTail, hcoTail⟩ := ih c₁' c₂ hB' heq
          have h1step : ∃ s₁,
              (flip bind (tm'.stepCfg orcHost))^[s₁]
                (some (oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) none
                  (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ ⟨some l₁, v₁, S₁⟩)) =
                some (oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) none
                  (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ c₁') ∧
              tm'.runCost orcHost s₁
                (oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) none
                  (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ ⟨some l₁, v₁, S₁⟩) ≤
                cost * pStep.eval (ea a).length := by
            rcases hm : m₁ l₁ with stmt | next
            · have hsEq : c₁' = TM2.stepAux stmt v₁ S₁ ∧ cost = 1 := by
                simp only [OracleFinTM2.step_def, M₁, mkSubOracleTM2, hm, Option.some.injEq,
                  Prod.mk.injEq] at hs
                exact ⟨hs.1.symm, hs.2.symm⟩
              rcases hsEq with ⟨rfl, rfl⟩
              have hstHost : tm'.step orcHost
                  (oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) none
                    (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ ⟨some l₁, v₁, S₁⟩) =
                  some (oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) none
                    (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁
                    (TM2.stepAux stmt v₁ S₁), 1) := by
                simp only [OracleFinTM2.step_def, oracleLiftCfg, tm', prog, injΛ₁]
                rw [hm]
                exact congrArg (fun c ↦ some (c, 1))
                  (stepAux_oracleLiftStmt injK₁ (fun l' ↦ injΛ₁ (l', 0)) none (fun s : σ' ↦ s.1)
                    (fun (s : σ') v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none))
                    (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl) hmk₁_upd stmt v₁ S₁)
              refine ⟨1, oracleRun_step_o tm' orcHost hstHost, ?_⟩
              rw [OracleFinTM2.runCost_step_some _ _ _ hstHost, OracleFinTM2.runCost_zero]
              have hp1 : 1 ≤ pStep.eval (ea a).length := by simp [pStep]; omega
              omega
            · have hsEq : c₁' = ⟨some next, v₁,
                  Function.update (Function.update S₁ h₁.tm.kQuery []) h₁.tm.kAns
                    (orc₁ (S₁ h₁.tm.kQuery))⟩ ∧
                  cost = 1 + (orc₁ (S₁ h₁.tm.kQuery)).length := by
                simp only [OracleFinTM2.step_def, M₁, mkSubOracleTM2, hm, Option.some.injEq,
                  Prod.mk.injEq] at hs
                exact ⟨hs.1.symm, hs.2.symm⟩
              rcases hsEq with ⟨rfl, rfl⟩
              set q := S₁ h₁.tm.kQuery
              set q₁ : List qΓ₁ := q.map h₁.queryAlphabet
              set in₂ : List (h₂.tm.Γ h₂.tm.k₀) := q₁.map h₂.inputAlphabet.invFun
              set ans₁ : List aΓ₁ := oracle₁ q₁
              set out₂ : List (h₂.tm.Γ h₂.tm.k₁) := ans₁.map h₂.outputAlphabet.invFun
              set ans : List (h₁.tm.Γ h₁.tm.kAns) := ans₁.map h₁.answerAlphabet.invFun
              have hansEq : orc₁ q = ans := rfl
              let S₁c := Function.update S₁ h₁.tm.kQuery []
              have hlenQ : q.length ≤ B₁.eval (ea a).length :=
                le_trans (Nat.le_add_right _ _) (hB h₁.tm.kQuery)
              have hlenA0 : (S₁c h₁.tm.kAns).length ≤ B₁.eval (ea a).length := by
                by_cases hqa : h₁.tm.kAns = h₁.tm.kQuery
                · rw [hqa]; simp [S₁c]
                · simp only [S₁c, Function.update_of_ne hqa]
                  exact le_trans (Nat.le_add_right _ _) (hB h₁.tm.kAns)
              let vM : σ' := (v₁, h₂.tm.initialState, none)
              have hmk₀ : mkStk₁ S₁ =
                  Function.update (mkStk₁ S₁c) (injK₁ h₁.tm.kQuery) q := by
                rw [hmk₁_upd]; refine congrArg mkStk₁ (funext fun k ↦ ?_)
                by_cases hkq : k = h₁.tm.kQuery <;> [ (subst hkq; simp [q]); simp [S₁c, hkq] ]
              have hm0 : tm'.m (injΛ₁ (l₁, 0)) = .inl (oracleMoveStmt (injK₁ h₁.tm.kQuery)
                  (.inr 0) h₁.queryAlphabet id gQ₁ sQ₁ (injΛ₁ (l₁, 0))
                  (some (injΛ₁ (l₁, 1))) dQ₁) := by simp only [tm', prog, injΛ₁, hm]
              have hm1 : tm'.m (injΛ₁ (l₁, 1)) = .inl (oracleMoveStmt (.inr 0) (injK₂ h₂.tm.k₀)
                  id h₂.inputAlphabet.symm gQ₁ sQ₁ (injΛ₁ (l₁, 1))
                  (some (injΛ₂ l₁ (h₂.tm.main, 0))) dQ₁) := by simp only [tm', prog, injΛ₁]
              have htrQ := transfer_two_step tm' orcHost (injK₁ h₁.tm.kQuery) (.inr 0)
                (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h) (fun h ↦ nomatch h) (fun h ↦ nomatch h)
                h₁.queryAlphabet id id h₂.inputAlphabet.symm gQ₁ sQ₁ vM rfl (fun _ ↦ rfl)
                (fun _ ↦ rfl) rfl (injΛ₁ (l₁, 0)) (injΛ₁ (l₁, 1))
                (some (injΛ₂ l₁ (h₂.tm.main, 0))) dQ₁
                (fun x ↦ sampleOptO_isSome (h₁.queryAlphabet x))
                (fun x ↦ sampleOptO_isSome x)
                (fun x ↦ sampleOptO_isSome (h₂.inputAlphabet x))
                hm0 hm1 (mkStk₁ S₁c) rfl rfl q
              rw [← hmk₀, show Function.update (mkStk₁ S₁c) (injK₁ h₁.tm.kQuery) [] = mkStk₁ S₁c
                  from by rw [hmk₁_upd]; simp [S₁c]] at htrQ
              let mkStk₂ : (∀ k, List (Γ' (injK₂ k))) → ∀ k', List (Γ' k') :=
                fun S₂ ↦ fun
                  | .inl (.inl k) => S₁c k | .inl (.inr k) => S₂ k | .inr _ => []
              have hmapIn₂ : q.map (h₂.inputAlphabet.symm ∘ id ∘ id ∘ h₁.queryAlphabet) = in₂ := by
                simp [in₂, q₁, Function.comp_def]
              rw [hmapIn₂] at htrQ
              have hlift₂ : (⟨some (injΛ₂ l₁ (h₂.tm.main, 0)), vM,
                  Function.update (mkStk₁ S₁c) (injK₂ h₂.tm.k₀) in₂⟩ : tm'.Cfg) =
                  oracleLiftCfg injK₂ (fun l ↦ injΛ₂ l₁ (l, 0)) (some (injΛ₁ (l₁, 2)))
                    (fun v ↦ (v₁, v, none)) mkStk₂ (M₂.initList in₂) := by
                refine cfg_ext_o rfl rfl fun j ↦ ?_
                rcases j with ((k | k) | j)
                · dsimp only [oracleLiftCfg, mkStk₂, mkStk₁, injK₂]
                  rw [Function.update_of_ne (mt Sum.inl.inj Sum.inl_ne_inr)]
                · dsimp only [oracleLiftCfg, mkStk₂, injK₂]
                  by_cases hk : k = h₂.tm.k₀
                  · subst hk; rw [Function.update_self]; exact (initList_stk_self M₂ in₂).symm
                  · rw [Function.update_of_ne (mt (Sum.inr.inj ∘ Sum.inl.inj) hk),
                      initList_stk_ne _ _ (show k ≠ M₂.k₀ from hk)]
                · dsimp only [oracleLiftCfg, mkStk₂, mkStk₁, injK₂]
                  rw [Function.update_of_ne Sum.inr_ne_inl]
              rw [hlift₂] at htrQ
              have hout₂ := h₂.outputsFun q₁
              have hout₂Mono : OracleTM2OutputsInTime M₂ orc₂ in₂ (some out₂)
                  (T₂.eval (ea a).length) :=
                hout₂.mono (by
                  rw [show T₂.eval (ea a).length = h₂.time.eval (B₁.eval (ea a).length) by
                    simp [T₂, Polynomial.eval_comp]]
                  exact h₂.time.monotone_eval_nat (by simpa [q₁] using hlenQ))
              have hB₂_bd := subOracle_B_bd M₂ orc₂ in₂ h₂.tm.stepPushBound hout₂Mono
                (by simpa [in₂, q₁] using hlenQ) rfl
              rw [show B₁.eval (ea a).length +
                    max h₂.tm.stepPushBound 1 * T₂.eval (ea a).length =
                  B₂.eval (ea a).length by simp [B₂]] at hB₂_bd
              have hmk₂_upd : ∀ (S₂ : ∀ k, List (Γ' (injK₂ k))) (k : h₂.tm.K)
                  (u : List (Γ' (injK₂ k))),
                  Function.update (mkStk₂ S₂) (injK₂ k) u = mkStk₂ (Function.update S₂ k u) := by
                intro S₂ k u; funext j; rcases j with ((_ | k') | _) <;> [rfl; skip; rfl]
                by_cases hk : k' = k
                · subst hk; simp [mkStk₂, injK₂]
                · dsimp only [mkStk₂, injK₂]
                  rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
                    Function.update_of_ne hk]
              have hp2 := run_sameOraclePhase tm' injK₂ h₂.tm.k₀ h₂.tm.k₁ h₂.tm.kQuery
                h₂.tm.kAns h₂.tm.main h₂.tm.initialState h₂.tm.Γk₀Fin h₂.tm.ΓkQueryFin
                h₂.tm.ΓkAnsFin m₂ (.inr 4) (.inr 5) h₂.queryAlphabet id id id id id id
                h₂.answerAlphabet.symm (fun _ ↦ rfl) (fun _ ↦ rfl) orcHost orc₂
                (fun q' ↦ by simp [orc₂, horcHost]) (injΛ₂ l₁) (some (injΛ₁ (l₁, 2)))
                (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) gQ₂ sQ₂ gA₂ sA₂
                (fun v ↦ (v₁, v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
                (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
                (fun _ _ ↦ rfl) (fun _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl) (fun _ ↦ rfl)
                (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hmk₂_upd
                (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
                (fun _ h ↦ nomatch h) (mt Sum.inr.inj (by decide)) (mt Sum.inr.inj (by decide))
                dQ₂ dA₂ (fun x ↦ sampleOptO_isSome (h₂.queryAlphabet x))
                (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x)
                (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x)
                (fun x ↦ sampleOptO_isSome (h₂.answerAlphabet x))
                (fun l₂ st ↦ by simp [tm', prog, hostBase, injΛ₂])
                hout₂Mono.steps (B₂.eval (ea a).length) (M₂.initList in₂) (M₂.haltList out₂)
                hB₂_bd hout₂Mono.evals_in_steps
              have hlift₂End : oracleLiftCfg injK₂ (fun l ↦ injΛ₂ l₁ (l, 0))
                  (some (injΛ₁ (l₁, 2))) (fun v ↦ (v₁, v, none)) mkStk₂ (M₂.haltList out₂) =
                  ⟨some (injΛ₁ (l₁, 2)), vM,
                    Function.update (Function.update (mkStk₁ S₁c) (injK₂ h₂.tm.k₁) out₂)
                      (injK₁ h₁.tm.kAns) (S₁c h₁.tm.kAns)⟩ := by
                refine cfg_ext_o rfl rfl fun j ↦ ?_
                rcases j with ((k | k) | j)
                · dsimp only [oracleLiftCfg, mkStk₂, mkStk₁, injK₁, injK₂]
                  by_cases hk : k = h₁.tm.kAns
                  · subst hk; simp
                  · rw [Function.update_of_ne (mt (Sum.inl.inj ∘ Sum.inl.inj) hk),
                      Function.update_of_ne (mt Sum.inl.inj Sum.inl_ne_inr)]
                · dsimp only [oracleLiftCfg, mkStk₂, injK₁, injK₂]
                  rw [Function.update_of_ne (mt Sum.inl.inj Sum.inr_ne_inl)]
                  by_cases hk : k = h₂.tm.k₁
                  · subst hk; rw [Function.update_self]; exact haltList_stk_self M₂ out₂
                  · rw [Function.update_of_ne (mt (Sum.inr.inj ∘ Sum.inl.inj) hk),
                      haltList_stk_ne _ _ (show k ≠ M₂.k₁ from hk)]
                · dsimp only [oracleLiftCfg, mkStk₂, mkStk₁, injK₁, injK₂]
                  rw [Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl]
              rw [hlift₂End] at hp2
              have hm2 : tm'.m (injΛ₁ (l₁, 2)) = .inl (oracleDrainStmt (injK₁ h₁.tm.kAns)
                  dA₁ gA₁ sA₁ (injΛ₁ (l₁, 2)) (some (injΛ₁ (l₁, 3)))) := by
                simp only [tm', prog, injΛ₁]
              have hdrain := exists_oracleDrainStmt tm' orcHost (injK₁ h₁.tm.kAns) dA₁ gA₁ sA₁
                vM rfl (fun x ↦ sampleOptO_isSome (h₁.answerAlphabet x)) (fun _ ↦ rfl)
                (fun _ ↦ rfl) rfl (injΛ₁ (l₁, 2)) (some (injΛ₁ (l₁, 3))) hm2
                (Function.update (mkStk₁ S₁c) (injK₂ h₂.tm.k₁) out₂) (S₁c h₁.tm.kAns)
              let S₁d := Function.update S₁c h₁.tm.kAns []
              have hdrainEnd : Function.update (Function.update (mkStk₁ S₁c) (injK₂ h₂.tm.k₁) out₂)
                  (injK₁ h₁.tm.kAns) [] = Function.update (mkStk₁ S₁d) (injK₂ h₂.tm.k₁) out₂ := by
                rw [Function.update_comm (mt Sum.inl.inj Sum.inr_ne_inl), hmk₁_upd]
              rw [hdrainEnd] at hdrain
              have hm3 : tm'.m (injΛ₁ (l₁, 3)) = .inl (oracleMoveStmt (injK₂ h₂.tm.k₁) (.inr 1)
                  h₂.outputAlphabet id gA₁ sA₁ (injΛ₁ (l₁, 3)) (some (injΛ₁ (l₁, 4))) dA₁) := by
                simp only [tm', prog, injΛ₁]
              have hm4 : tm'.m (injΛ₁ (l₁, 4)) = .inl (oracleMoveStmt (.inr 1)
                  (injK₁ h₁.tm.kAns) id h₁.answerAlphabet.symm gA₁ sA₁
                  (injΛ₁ (l₁, 4)) (some (injΛ₁ (next, 0))) dA₁) := by
                simp only [tm', prog, injΛ₁, hm]
              have htrA := transfer_two_step tm' orcHost (injK₂ h₂.tm.k₁) (.inr 1)
                (injK₁ h₁.tm.kAns) (fun h ↦ nomatch h) (fun h ↦ nomatch h) (fun h ↦ nomatch h)
                h₂.outputAlphabet id id h₁.answerAlphabet.symm gA₁ sA₁ vM rfl (fun _ ↦ rfl)
                (fun _ ↦ rfl) rfl (injΛ₁ (l₁, 3)) (injΛ₁ (l₁, 4)) (some (injΛ₁ (next, 0))) dA₁
                (fun x ↦ sampleOptO_isSome (h₂.outputAlphabet x)) (fun x ↦ sampleOptO_isSome x)
                (fun x ↦ sampleOptO_isSome (h₁.answerAlphabet x))
                hm3 hm4 (mkStk₁ S₁d) rfl (by simp [mkStk₁, injK₁, S₁d]) out₂
              have hmapAns : out₂.map (h₁.answerAlphabet.symm ∘ id ∘ id ∘ h₂.outputAlphabet) =
                  ans := by simp [out₂, ans, Function.comp_def]
              have hclearK₂ : Function.update (mkStk₁ S₁d) (injK₂ h₂.tm.k₁) [] = mkStk₁ S₁d := by
                funext j; rcases j with ((_ | k) | _) <;> [rfl; skip; rfl]
                by_cases hk : k = h₂.tm.k₁ <;> [ (subst hk; simp [mkStk₁, injK₂]);
                  rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))] ]
              rw [hmapAns, hclearK₂, hmk₁_upd] at htrA
              rcases hp2 with ⟨s2, hit2, hco2⟩
              have htr0123 := exists_oracleRun_trans tm' orcHost
                (exists_oracleRun_trans tm' orcHost
                  (exists_oracleRun_trans tm' orcHost htrQ
                    ⟨s2, le_rfl, hit2, hco2.trans (Nat.mul_le_mul_right _ hout₂Mono.cost_le_m)⟩)
                  hdrain) htrA
              rcases htr0123 with ⟨s₁, _, hit₁, hco₁⟩
              have hfinEq : Function.update S₁d h₁.tm.kAns ans =
                  Function.update (Function.update S₁ h₁.tm.kQuery []) h₁.tm.kAns ans := by
                simp [S₁d, S₁c]
              have hansLen : ans.length = out₂.length := by simp [ans, out₂]
              refine ⟨s₁, by simpa [oracleLiftCfg, hfinEq, hansEq] using hit₁, hco₁.trans ?_⟩
              rw [← hansLen]
              have hStepEq : pStep.eval (ea a).length = 3 * B₁.eval (ea a).length + 7 +
                  T₂.eval (ea a).length * (3 * B₂.eval (ea a).length + 10) := by simp [pStep]
              have hA_le : 2 * ans.length ≤ ans.length * pStep.eval (ea a).length := by
                rw [hStepEq, mul_comm 2]; exact Nat.mul_le_mul_left ans.length (by omega)
              have hP1 : (2 * q.length + 2) +
                  T₂.eval (ea a).length * (3 * B₂.eval (ea a).length + 10) +
                  ((S₁c h₁.tm.kAns).length + 1) + (2 * ans.length + 2) ≤
                  pStep.eval (ea a).length + 2 * ans.length := by rw [hStepEq]; omega
              rw [hansEq, Nat.add_mul, one_mul]; omega
          obtain ⟨s₁, hit₁, hco₁⟩ := h1step
          have htot := oracleRun_trans_o tm' orcHost hit₁ hitTail
          refine ⟨sTail + s₁, htot.1, ?_⟩
          rw [htot.2, hrc, Nat.add_mul]; exact Nat.add_le_add hco₁ hcoTail
  have hpFinal := hphase hout₁.steps (M₁.initList in₁) (M₁.haltList out₁) hB₁_bd
    hout₁.evals_in_steps
  have hinitCfg : oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) none
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ (M₁.initList in₁) = tm'.initList in₁ := by
    refine cfg_ext_o rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [oracleLiftCfg, mkStk₁]
        by_cases hk : k = h₁.tm.k₀
        · subst hk; rw [initList_stk_self M₁ in₁]; exact (initList_stk_self tm' in₁).symm
        · rw [initList_stk_ne M₁ in₁ (show k ≠ M₁.k₀ from hk)]
          exact (initList_stk_ne tm' in₁ (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))).symm
      | .inl (.inr _) => (initList_stk_ne tm' in₁ (mt Sum.inl.inj Sum.inr_ne_inl)).symm
      | .inr _ => (initList_stk_ne tm' in₁ Sum.inr_ne_inl).symm
  have hhaltCfg : oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) none
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ (M₁.haltList out₁) = tm'.haltList out₁ := by
    refine cfg_ext_o rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [oracleLiftCfg, mkStk₁]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; rw [haltList_stk_self M₁ out₁]; exact (haltList_stk_self tm' out₁).symm
        · rw [haltList_stk_ne M₁ out₁ (show k ≠ M₁.k₁ from hk)]
          exact (haltList_stk_ne tm' out₁ (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))).symm
      | .inl (.inr _) => (haltList_stk_ne tm' out₁ (mt Sum.inl.inj Sum.inr_ne_inl)).symm
      | .inr _ => (haltList_stk_ne tm' out₁ Sum.inr_ne_inl).symm
  rw [hinitCfg, hhaltCfg] at hpFinal
  refine oracleOutputsInTimeOfExists tm' orcHost in₁ out₁ (pTime.eval (ea a).length)
    (tm'.initList in₁) (tm'.haltList out₁)
    ⟨rfl, rfl, initList_stk_self tm' in₁, fun _ hk ↦ initList_stk_ne tm' in₁ hk⟩
    ⟨rfl, rfl, haltList_stk_self tm' out₁, fun _ hk ↦ haltList_stk_ne tm' out₁ hk⟩ ?_
  rcases hpFinal with ⟨s, hit, hco⟩
  refine ⟨s, hit, hco.trans ?_⟩
  have hm1 : M₁.runCost orc₁ hout₁.steps (M₁.initList in₁) ≤ h₁.time.eval (ea a).length :=
    hout₁.cost_le_m
  simp only [pTime, Polynomial.eval_mul]; exact Nat.mul_le_mul_right _ hm1

end Turing

namespace Computability

open Turing

/-! ### Section 2: Closure, Branching, and Single-Query Combinators -/

/-- Extensionality for `ComputableInPolyTimeWithOracle`. -/
theorem ComputableInPolyTimeWithOracle.of_eq {α β αΓ βΓ qΓ aΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {oracle : List qΓ → List aΓ} {f g : α → β}
    (hf : ComputableInPolyTimeWithOracle ea eb oracle f) (h : ∀ x, f x = g x) :
    ComputableInPolyTimeWithOracle ea eb oracle g := by
  have hfg : f = g := funext h; rwa [← hfg]

/-- Re-encoding transfer for `ComputableInPolyTimeWithOracle`. -/
theorem ComputableInPolyTimeWithOracle.reencode {α β αΓ βΓ qΓ aΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {oracle : List qΓ → List aΓ}
    {f : α → β} {g : List αΓ → List βΓ}
    (hg : ComputableInPolyTimeWithOracle (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      oracle g)
    (heq : ∀ x, eb (f x) = g (ea x)) :
    ComputableInPolyTimeWithOracle ea eb oracle f := by
  rcases computableInPolyTimeWithOracle_iff.mp hg with ⟨M⟩
  exact computableInPolyTimeWithOracle_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (ea a) }⟩

/-- Left precomposition of an oracle computation with an oracle-free polynomial-time function. -/
theorem ComputableInPolyTimeWithOracle.comp_poly_left {α β γ αΓ βΓ γΓ qΓ aΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {oracle : List qΓ → List aΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTime ea eb f)
    (hg : ComputableInPolyTimeWithOracle eb ec oracle g) :
    ComputableInPolyTimeWithOracle ea ec oracle (g ∘ f) := by
  rcases hg with ⟨Mg⟩
  let _ := Mg.tm.ΓkQueryFin; let _ := Mg.tm.ΓkAnsFin
  have _ : Finite qΓ := Fintype.finite (Fintype.ofEquiv _ Mg.queryAlphabet)
  have _ : Finite aΓ := Fintype.finite (Fintype.ofEquiv _ Mg.answerAlphabet)
  exact (hf.computableInPolyTimeWithOracle oracle).comp ⟨Mg⟩

/-- Right postcomposition of an oracle computation with an oracle-free polynomial-time function. -/
theorem ComputableInPolyTimeWithOracle.comp_poly_right {α β γ αΓ βΓ γΓ qΓ aΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {oracle : List qΓ → List aΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTimeWithOracle ea eb oracle f)
    (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTimeWithOracle ea ec oracle (g ∘ f) := by
  rcases hf with ⟨Mf⟩
  let _ := Mf.tm.ΓkQueryFin; let _ := Mf.tm.ΓkAnsFin
  have _ : Finite qΓ := Fintype.finite (Fintype.ofEquiv _ Mf.queryAlphabet)
  have _ : Finite aΓ := Fintype.finite (Fintype.ofEquiv _ Mf.answerAlphabet)
  exact ComputableInPolyTimeWithOracle.comp ⟨Mf⟩ (hg.computableInPolyTimeWithOracle oracle)

/-- Closure of `ComputableInPolyTimeWithOracle` under total Boolean-guarded conditionals
`if c x then f x else g x` (evaluating condition and both branches). -/
theorem ComputableInPolyTimeWithOracle.ite {α β αΓ βΓ qΓ aΓ : Type}
    [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ} {oracle : List qΓ → List aΓ}
    {c : α → Bool} {f g : α → β}
    (hc : ComputableInPolyTimeWithOracle ea encodeBool oracle c)
    (hf : ComputableInPolyTimeWithOracle ea eb oracle f)
    (hg : ComputableInPolyTimeWithOracle ea eb oracle g) :
    ComputableInPolyTimeWithOracle ea eb oracle (fun x ↦ if c x then f x else g x) := by
  let _ := Fintype.ofFinite βΓ
  have hPair : ComputableInPolyTimeWithOracle ea
      (encodeProdList encodeBool (encodeProdList eb eb)) oracle (fun x ↦ (c x, (f x, g x))) :=
    hc.prodMk (hf.prodMk hg)
  have hSel : ComputableInPolyTime (encodeProdList encodeBool (encodeProdList eb eb)) eb
      (fun p : Bool × (β × β) ↦ if p.1 then p.2.1 else p.2.2) :=
    ComputableInPolyTime.ite
      (computableInPolyTime_fst encodeBool (encodeProdList eb eb))
      ((computableInPolyTime_snd encodeBool (encodeProdList eb eb)).comp
        (computableInPolyTime_fst eb eb))
      ((computableInPolyTime_snd encodeBool (encodeProdList eb eb)).comp
        (computableInPolyTime_snd eb eb))
  exact (hPair.comp_poly_right hSel).of_eq fun _ ↦ rfl

private lemma run_liftFinTM2_phase {K₀ Λ₀ σ₀ : Type} [DecidableEq K₀]
    (host : OracleFinTM2) (orcHost : List (host.Γ host.kQuery) → List (host.Γ host.kAns))
    (injK : K₀ → host.K) (injΛ : Λ₀ → host.Λ) (onHalt : Option host.Λ)
    (getσ : host.σ → σ₀) (setσ : host.σ → σ₀ → host.σ) (mkσ : σ₀ → host.σ)
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (host.Γ (injK k))) → ∀ k', List (host.Γ k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (m₀ : Λ₀ → TM2.Stmt (fun k ↦ host.Γ (injK k)) Λ₀ σ₀)
    (hm : ∀ l, host.m (injΛ l) = .inl (oracleLiftStmt injK injΛ onHalt getσ setσ (m₀ l)))
    (s : ℕ) (c₁ c₂ : TM2.Cfg (fun k ↦ host.Γ (injK k)) Λ₀ σ₀)
    (heq : (flip bind (TM2.step m₀))^[s] (some c₁) = some c₂) :
    (flip bind (host.stepCfg orcHost))^[s]
        (some (oracleLiftCfg injK injΛ onHalt mkσ mkStk c₁)) =
      some (oracleLiftCfg injK injΛ onHalt mkσ mkStk c₂) ∧
      host.runCost orcHost s (oracleLiftCfg injK injΛ onHalt mkσ mkStk c₁) ≤ s := by
  let _ := host.kDecidableEq
  induction s generalizing c₁ with
  | zero => obtain rfl := Option.some.inj heq; exact ⟨rfl, le_rfl⟩
  | succ s ih =>
    rcases c₁ with ⟨_ | lbl, v, S⟩
    · rw [Function.iterate_succ_apply] at heq
      change (flip bind (TM2.step m₀))^[s] (TM2.step m₀ ⟨none, v, S⟩) = some c₂ at heq
      rw [show TM2.step m₀ ⟨none, v, S⟩ = none by rfl, iterate_bind_none_o] at heq
      cases heq
    · have hst0 : TM2.step m₀ ⟨some lbl, v, S⟩ = some (TM2.stepAux (m₀ lbl) v S) := rfl
      rw [Function.iterate_succ_apply] at heq
      change (flip bind (TM2.step m₀))^[s] (TM2.step m₀ ⟨some lbl, v, S⟩) = some c₂ at heq
      rw [hst0] at heq; obtain ⟨hiter, hcost⟩ := ih _ heq
      have hst1 : host.step orcHost (oracleLiftCfg injK injΛ onHalt mkσ mkStk ⟨some lbl, v, S⟩) =
          some (oracleLiftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (m₀ lbl) v S), 1) := by
        simp only [OracleFinTM2.step_def, oracleLiftCfg, hm lbl]
        exact congrArg (fun c ↦ some (c, 1))
          (stepAux_oracleLiftStmt injK injΛ onHalt getσ setσ mkσ hget hset
            mkStk hgetStk hupdStk (m₀ lbl) v S)
      have htr := oracleRun_trans_o host orcHost (oracleRun_step_o host orcHost hst1) hiter
      exact ⟨htr.1, by
        rw [htr.2, OracleFinTM2.runCost_step_some _ _ _ hst1, OracleFinTM2.runCost_zero]; omega⟩

private abbrev BranchK (K₀ KT KF : Type) := ((K₀ ⊕ KT) ⊕ KF) ⊕ Fin 9

private abbrev BranchΛ (Λ₀ ΛT ΛF : Type) := (Λ₀ ⊕ ((ΛT × Fin 6) ⊕ (ΛF × Fin 6))) ⊕ Fin 10

private abbrev branchΓ {K₀ KT KF : Type} (Γ₀ : K₀ → Type) (ΓT : KT → Type) (ΓF : KF → Type)
    (αΓ βΓ qΓ aΓ : Type) : BranchK K₀ KT KF → Type
  | .inl (.inl (.inl k)) => Γ₀ k
  | .inl (.inl (.inr k)) => ΓT k
  | .inl (.inr k) => ΓF k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => qΓ
  | .inr 4 => aΓ
  | .inr 5 => qΓ
  | .inr 6 => aΓ
  | .inr 7 | .inr 8 => βΓ

/-- **Guarded conditional branching**: given a polynomial-time decider `d : α → Bool` and two
oracle machines `hT` and `hF` verified only on the respective subtypes `{a // d a = true}` and
`{a // d a = false}`, constructs a polynomial-time oracle machine computing `if d a then fT a else
fF a` without executing the untaken branch on inputs where it may diverge. -/
theorem ComputableInPolyTimeWithOracle.branch_of_decider {α β αΓ βΓ qΓ aΓ : Type}
    [Finite αΓ] [Finite βΓ] [Finite qΓ] [Finite aΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {oracle : List qΓ → List aΓ}
    {d : α → Bool} {fT fF : α → β}
    (hd : ComputableInPolyTime ea encodeBool d)
    (hT : ComputableInPolyTimeWithOracle (ea ∘ Subtype.val) eb oracle
      (fun x : {a : α // d a = true} ↦ fT x.val))
    (hF : ComputableInPolyTimeWithOracle (ea ∘ Subtype.val) eb oracle
      (fun x : {a : α // d a = false} ↦ fF x.val)) :
    ComputableInPolyTimeWithOracle ea eb oracle (fun a ↦ if d a then fT a else fF a) := by
  classical
  rcases computableInPolyTime_iff.mp hd with ⟨Md⟩
  rcases computableInPolyTimeWithOracle_iff.mp hT with ⟨MT⟩
  rcases computableInPolyTimeWithOracle_iff.mp hF with ⟨MF⟩
  let _ := Md.tm.kDecidableEq; let _ := MT.tm.kDecidableEq; let _ := MF.tm.kDecidableEq
  let _ := Md.tm.kFin; let _ := MT.tm.kFin; let _ := MF.tm.kFin; let _ := Md.tm.ΛFin
  let _ := MT.tm.ΛFin; let _ := MF.tm.ΛFin; let _ := Md.tm.σFin; let _ := MT.tm.σFin
  let _ := MF.tm.σFin; let _ := Md.tm.Γk₀Fin; let _ := MT.tm.Γk₀Fin; let _ := MF.tm.Γk₀Fin
  let _ := MT.tm.ΓkQueryFin; let _ := MT.tm.ΓkAnsFin; let _ := MF.tm.ΓkQueryFin
  let _ := MF.tm.ΓkAnsFin; let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite βΓ
  let _ := Fintype.ofFinite qΓ; let _ := Fintype.ofFinite aΓ
  let K' := BranchK Md.tm.K MT.tm.K MF.tm.K
  let Γ' := branchΓ Md.tm.Γ MT.tm.Γ MF.tm.Γ αΓ βΓ qΓ aΓ
  let Λ' := BranchΛ Md.tm.Λ MT.tm.Λ MF.tm.Λ; let Scr := Option (αΓ ⊕ βΓ ⊕ qΓ ⊕ aΓ ⊕ Bool)
  let σ' := Md.tm.σ × MT.tm.σ × MF.tm.σ × Scr
  let v₀ : σ' := (Md.tm.initialState, MT.tm.initialState, MF.tm.initialState, none)
  let injK₀ : Md.tm.K → K' := fun k ↦ .inl (.inl (.inl k))
  let injKT : MT.tm.K → K' := fun k ↦ .inl (.inl (.inr k))
  let injKF : MF.tm.K → K' := fun k ↦ .inl (.inr k)
  let injΛ₀ : Md.tm.Λ → Λ' := fun l ↦ .inl (.inl l)
  let injΛT : MT.tm.Λ × Fin 6 → Λ' := fun p ↦ .inl (.inr (.inl p))
  let injΛF : MF.tm.Λ × Fin 6 → Λ' := fun p ↦ .inl (.inr (.inr p))
  let gA : σ' → Option αΓ | (_, _, _, some (.inl x)) => some x | _ => none
  let sA : σ' → Option αΓ → σ' := fun s o ↦ (s.1, s.2.1, s.2.2.1, o.map Sum.inl)
  let gB : σ' → Option βΓ | (_, _, _, some (.inr (.inl x))) => some x | _ => none
  let sB : σ' → Option βΓ → σ' := fun s o ↦ (s.1, s.2.1, s.2.2.1, o.map (Sum.inr ∘ Sum.inl))
  let gQ : σ' → Option qΓ | (_, _, _, some (.inr (.inr (.inl x)))) => some x | _ => none
  let sQ : σ' → Option qΓ → σ' :=
    fun s o ↦ (s.1, s.2.1, s.2.2.1, o.map (Sum.inr ∘ Sum.inr ∘ Sum.inl))
  let gAns : σ' → Option aΓ
    | (_, _, _, some (.inr (.inr (.inr (.inl x))))) => some x | _ => none
  let sAns : σ' → Option aΓ → σ' :=
    fun s o ↦ (s.1, s.2.1, s.2.2.1, o.map (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl))
  let sFlag : σ' → Option Bool → σ' :=
    fun s o ↦ (s.1, s.2.1, s.2.2.1, o.map (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr))
  let gFlag : σ' → Option Bool
    | (_, _, _, some (.inr (.inr (.inr (.inr b))))) => some b | _ => none
  let dA := sampleOptO αΓ; let dB := sampleOptO βΓ
  let dQ := sampleOptO qΓ; let dAns := sampleOptO aΓ
  let hostBase : OracleFinTM2 :=
    { K := K', k₀ := .inr 0, k₁ := .inr 7, kQuery := .inr 3, kAns := .inr 4
      Γ := Γ', Λ := Λ', main := .inr 0, σ := σ', initialState := v₀
      Γk₀Fin := inferInstanceAs (Fintype αΓ), ΓkQueryFin := inferInstanceAs (Fintype qΓ)
      ΓkAnsFin := inferInstanceAs (Fintype aΓ), m := fun l ↦ .inr l }
  let mT : MT.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injKT k)) MT.tm.Λ MT.tm.σ ⊕ MT.tm.Λ := MT.tm.m
  let mF : MF.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injKF k)) MF.tm.Λ MF.tm.σ ⊕ MF.tm.Λ := MF.tm.m
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' ⊕ Λ' := fun
    | .inr 0 =>
      .inl (oracleDupStmt (.inr 0) (.inr 1) (.inr 2) id id id gA sA (.inr 0) (some (.inr 1)) dA)
    | .inr 1 =>
      .inl (oracleMoveStmt (.inr 1) (injK₀ Md.tm.k₀) id Md.inputAlphabet.symm gA sA
        (.inr 1) (some (injΛ₀ Md.tm.main)) dA)
    | .inl (.inl l₀) =>
      .inl (oracleLiftStmt injK₀ injΛ₀ (some (.inr 2)) (fun s ↦ s.1)
        (fun s v ↦ (v, s.2)) (Md.tm.m l₀))
    | .inr 2 =>
      .inl (.pop (injK₀ Md.tm.k₁) (fun s o ↦ sFlag s (o.map Md.outputAlphabet))
        (.branch (fun s ↦ (gFlag s).getD false)
          (.load (fun s ↦ sFlag s none) (.goto fun _ ↦ .inr 3))
          (.load (fun s ↦ sFlag s none) (.goto fun _ ↦ .inr 6))))
    | .inr 3 =>
      .inl (oracleMoveStmt (.inr 2) (injKT MT.tm.k₀) id MT.inputAlphabet.symm gA sA
        (.inr 3) (some (injΛT (MT.tm.main, 0))) dA)
    | .inl (.inr (.inl p)) =>
      sameOracleStageStmt Γ' injKT MT.tm.kQuery MT.tm.kAns (.inr 3) (.inr 4) (.inr 5) (.inr 6)
        MT.queryAlphabet id id id id id id MT.answerAlphabet.symm
        injΛT (some (.inr 4)) (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
        gQ sQ gAns sAns dQ dAns mT p
    | .inr 4 =>
      .inl (oracleMoveStmt (injKT MT.tm.k₁) (.inr 8) MT.outputAlphabet id gB sB
        (.inr 4) (some (.inr 5)) dB)
    | .inr 5 =>
      .inl (oracleMoveStmt (.inr 8) (.inr 7) id id gB sB (.inr 5) none dB)
    | .inr 6 =>
      .inl (oracleMoveStmt (.inr 2) (injKF MF.tm.k₀) id MF.inputAlphabet.symm gA sA
        (.inr 6) (some (injΛF (MF.tm.main, 0))) dA)
    | .inl (.inr (.inr p)) =>
      sameOracleStageStmt Γ' injKF MF.tm.kQuery MF.tm.kAns (.inr 3) (.inr 4) (.inr 5) (.inr 6)
        MF.queryAlphabet id id id id id id MF.answerAlphabet.symm
        injΛF (some (.inr 7)) (fun s ↦ s.2.2.1) (fun s v ↦ (s.1, s.2.1, v, s.2.2.2))
        gQ sQ gAns sAns dQ dAns mF p
    | .inr 7 =>
      .inl (oracleMoveStmt (injKF MF.tm.k₁) (.inr 8) MF.outputAlphabet id gB sB
        (.inr 7) (some (.inr 8)) dB)
    | .inr 8 =>
      .inl (oracleMoveStmt (.inr 8) (.inr 7) id id gB sB (.inr 8) none dB)
    | .inr 9 => .inl .halt
  let tm' : OracleFinTM2 := { hostBase with m := prog }
  let BT : Polynomial ℕ := Polynomial.X + Polynomial.C (max MT.tm.stepPushBound 1) * MT.time
  let BF : Polynomial ℕ := Polynomial.X + Polynomial.C (max MF.tm.stepPushBound 1) * MF.time
  let pTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 10 + Md.time +
      MT.time * (Polynomial.C 3 * BT + Polynomial.C 10) + Polynomial.C 2 * BT +
      MF.time * (Polynomial.C 3 * BF + Polynomial.C 10) + Polynomial.C 2 * BF
  refine computableInPolyTimeWithOracle_iff.mpr ⟨⟨tm', Equiv.refl αΓ, Equiv.refl βΓ,
    Equiv.refl qΓ, Equiv.refl aΓ, pTime, fun a ↦ ?_⟩⟩
  let orcHost : List (tm'.Γ tm'.kQuery) → List (tm'.Γ tm'.kAns) :=
    fun q ↦ (oracle (q.map (Equiv.refl qΓ))).map (Equiv.refl aΓ).invFun
  have horcHost : orcHost = oracle := funext fun q ↦ by simp [orcHost]
  let L := ea a
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  have hp0 := exists_oracleDupStmt tm' orcHost (.inr 0) (.inr 1) (.inr 2)
    (mt Sum.inr.inj (by decide)) (mt Sum.inr.inj (by decide)) (mt Sum.inr.inj (by decide))
    id id id gA sA v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (.inr 0) (some (.inr 1)) dA
    (fun x ↦ sampleOptO_isSome x) rfl emptyStk L [] []
  rw [show Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 1) [])
      (.inr 2) [] = Function.update emptyStk (.inr 0) L from by
      funext j; rcases j with (((_ | _) | _) | j) <;> [rfl; rfl; rfl; (fin_cases j <;> rfl)],
    show Function.update (Function.update (Function.update emptyStk (.inr 0) []) (.inr 1)
      (L.reverse.map (id ∘ id) ++ [])) (.inr 2) (L.reverse.map (id ∘ id) ++ []) =
      Function.update (Function.update emptyStk (.inr 2) L.reverse) (.inr 1) L.reverse from by
      funext j; rcases j with (((_ | _) | _) | j) <;>
        [rfl; rfl; rfl; (fin_cases j <;> simp [emptyStk, Function.update, Fin.ext_iff])]] at hp0
  have hp1 := exists_oracleMoveStmt tm' orcHost (.inr 1) (injK₀ Md.tm.k₀) (fun h ↦ nomatch h)
    id Md.inputAlphabet.symm gA sA v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (.inr 1)
    (some (injΛ₀ Md.tm.main)) dA (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome (Md.inputAlphabet x)) rfl
    (Function.update emptyStk (.inr 2) L.reverse) L.reverse []
  let in₀ := L.map Md.inputAlphabet.invFun
  let out₀ := (encodeBool (d a)).map Md.outputAlphabet.invFun
  let mkStk₀ : (∀ k, List (Γ' (injK₀ k))) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl (.inl k)) => S k | .inr 2 => L.reverse | _ => []
  have hmk₀_upd : ∀ S k u,
      Function.update (mkStk₀ S) (injK₀ k) u = mkStk₀ (Function.update S k u) := by
    intro S k u; funext j; rcases j with (((k' | _) | _) | j) <;>
      [skip; rfl; rfl; (fin_cases j <;> rfl)]
    by_cases hk : k' = k
    · subst hk; simp [mkStk₀, injK₀]
    · dsimp only [mkStk₀, injK₀]
      rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))),
        Function.update_of_ne hk]
  have hp1End : Function.update (Function.update (Function.update emptyStk (.inr 2) L.reverse)
      (.inr 1) []) (injK₀ Md.tm.k₀) (L.reverse.reverse.map (Md.inputAlphabet.symm ∘ id) ++ []) =
      mkStk₀ (initList Md.tm in₀).stk := by
    funext j; rcases j with (((k | _) | _) | j) <;>
      [skip; rfl; rfl; (fin_cases j <;> simp [mkStk₀, emptyStk, injK₀, -dite_eq_right_iff])]
    dsimp only [mkStk₀, initList, injK₀]
    by_cases hk : k = Md.tm.k₀
    · subst hk; simp [in₀]
    · rw [Function.update_of_ne (mt (Sum.inl.inj ∘ Sum.inl.inj ∘ Sum.inl.inj) hk),
        Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr,
        dite_eq_right hk]
  rw [hp1End, List.length_reverse] at hp1
  have hhp1Start : Function.update (Function.update (Function.update emptyStk (.inr 2) L.reverse)
      (.inr 1) L.reverse) (injK₀ Md.tm.k₀) [] =
      Function.update (Function.update emptyStk (.inr 2) L.reverse) (.inr 1) L.reverse := by
    rw [← show Function.update (Function.update emptyStk (.inr 2) L.reverse)
      (.inr 1) L.reverse (injK₀ Md.tm.k₀) = [] from by simp [emptyStk, injK₀],
      Function.update_eq_self]
  rw [hhp1Start] at hp1
  have hout₀ := Md.outputsFun a
  have hex₀ : ∃ sd₀ ≤ Md.time.eval L.length,
      (flip bind (TM2.step Md.tm.m))^[sd₀] (some (initList Md.tm in₀)) =
        some (haltList Md.tm out₀) :=
    ⟨hout₀.steps, hout₀.steps_le_m, hout₀.evals_in_steps⟩
  let sd₀ := hex₀.choose
  have hsd₀ : sd₀ ≤ Md.time.eval L.length := hex₀.choose_spec.1
  obtain ⟨hit₀, hco₀⟩ := run_liftFinTM2_phase tm' orcHost injK₀ injΛ₀ (some (.inr 2))
    (fun s ↦ s.1) (fun s v ↦ (v, s.2))
    (fun v ↦ (v, MT.tm.initialState, MF.tm.initialState, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    mkStk₀ (fun _ _ ↦ rfl) hmk₀_upd (Md.tm.m : Md.tm.Λ →
      TM2.Stmt (fun k ↦ Γ' (injK₀ k)) Md.tm.Λ Md.tm.σ)
    (fun _ ↦ rfl) sd₀ (initList Md.tm in₀) (haltList Md.tm out₀) hex₀.choose_spec.2
  have hp2 : ∃ s ≤ sd₀,
      (flip bind (tm'.stepCfg orcHost))^[s]
          (some ⟨some (injΛ₀ Md.tm.main), v₀, mkStk₀ (initList Md.tm in₀).stk⟩) =
        some ⟨some (.inr 2), v₀,
          Function.update (Function.update emptyStk (.inr 2) L.reverse)
            (injK₀ Md.tm.k₁) out₀⟩ ∧
      tm'.runCost orcHost s
          ⟨some (injΛ₀ Md.tm.main), v₀, mkStk₀ (initList Md.tm in₀).stk⟩ ≤
        Md.time.eval L.length := by
    refine ⟨sd₀, le_rfl, ?_, hco₀.trans hsd₀⟩
    have hl0 : oracleLiftCfg injK₀ injΛ₀ (some (.inr 2))
        (fun v ↦ (v, MT.tm.initialState, MF.tm.initialState, none)) mkStk₀
          (haltList Md.tm out₀) =
        (⟨some (.inr 2), v₀, Function.update (Function.update emptyStk (.inr 2) L.reverse)
          (injK₀ Md.tm.k₁) out₀⟩ : tm'.Cfg) := by
      refine cfg_ext_o rfl rfl fun j ↦ ?_
      dsimp only [oracleLiftCfg, haltList]
      rcases j with (((k | _) | _) | j)
      · dsimp only [mkStk₀, injK₀]
        by_cases hk : k = Md.tm.k₁
        · subst hk; simp
        · rw [dite_eq_right hk,
            Function.update_of_ne (mt (Sum.inl.inj ∘ Sum.inl.inj ∘ Sum.inl.inj) hk),
            Function.update_of_ne Sum.inl_ne_inr]
      · dsimp only [mkStk₀, emptyStk, injK₀]
        rw [Function.update_of_ne (mt (Sum.inl.inj ∘ Sum.inl.inj) Sum.inr_ne_inl),
          Function.update_of_ne Sum.inl_ne_inr]
      · dsimp only [mkStk₀, emptyStk, injK₀]
        rw [Function.update_of_ne (mt Sum.inl.inj Sum.inr_ne_inl),
          Function.update_of_ne Sum.inl_ne_inr]
      · dsimp only [mkStk₀, emptyStk, injK₀]
        rw [Function.update_of_ne Sum.inr_ne_inl]
        fin_cases j <;> first
          | (change _ = Function.update emptyStk (.inr 2) L.reverse (.inr 2); simp)
          | (rw [Function.update_of_ne (mt Sum.inr.inj (by decide))]; rfl)
    rw [hl0] at hit₀
    dsimp only [oracleLiftCfg, initList] at hit₀; exact hit₀
  have hbrStep : ∀ (b : Bool), d a = b →
      tm'.step orcHost ⟨some (.inr 2), v₀,
        Function.update (Function.update emptyStk (.inr 2) L.reverse) (injK₀ Md.tm.k₁) out₀⟩ =
      some (⟨some (if b then .inr 3 else .inr 6), v₀,
        Function.update emptyStk (.inr 2) L.reverse⟩, 1) := by
    intro b hb
    have hout₀Val : out₀ = [Md.outputAlphabet.invFun b] := by simp [out₀, encodeBool, hb]
    simp only [OracleFinTM2.step_def, tm', hostBase, prog]
    dsimp only [TM2.stepAux]
    rw [hout₀Val, Function.update_self]
    simp only [List.head?_cons, Option.map_some, List.tail_cons]
    have hstkClear : Function.update
        (Function.update (Function.update emptyStk (.inr 2) L.reverse)
          (injK₀ Md.tm.k₁) [Md.outputAlphabet.invFun b])
        (injK₀ Md.tm.k₁) ([] : List (Md.tm.Γ Md.tm.k₁)) =
        Function.update emptyStk (.inr 2) L.reverse := by
      rw [Function.update_idem, ← show Function.update emptyStk (.inr 2) L.reverse
        (injK₀ Md.tm.k₁) = [] from by simp [emptyStk, injK₀], Function.update_eq_self]
    rw [hstkClear]; cases b <;> simp [gFlag, sFlag, v₀]
  have hp012' := exists_oracleRun_trans tm' orcHost
    (exists_oracleRun_trans tm' orcHost (exists_oracleRun_trans tm' orcHost hp0 hp1) hp2)
    (⟨1, le_rfl, oracleRun_step_o tm' orcHost (hbrStep (d a) rfl), by
      rw [OracleFinTM2.runCost_step_some _ _ _ (hbrStep (d a) rfl), OracleFinTM2.runCost_zero]⟩)
  have runArm : ∀ {KM ΛM σM : Type} [DecidableEq KM] [Fintype KM] [Fintype ΛM] [Fintype σM]
      (injK : KM → K') (injΛ : ΛM × Fin 6 → Λ')
      (k₀M k₁M kQM kAM : KM) (mainM : ΛM) (vInitM : σM)
      (inst₀ : Fintype (Γ' (injK k₀M))) (instQ : Fintype (Γ' (injK kQM)))
      (instA : Fintype (Γ' (injK kAM)))
      (mM : ΛM → TM2.Stmt (fun k ↦ Γ' (injK k)) ΛM σM ⊕ ΛM)
      (lStart lPhaseEnd lOutMid : Λ')
      (inAlph : Γ' (injK k₀M) ≃ αΓ) (outAlph : Γ' (injK k₁M) ≃ βΓ)
      (qAlph : Γ' (injK kQM) ≃ qΓ) (aAlph : Γ' (injK kAM) ≃ aΓ)
      (getσ : σ' → σM) (setσ : σ' → σM → σ') (mkσ : σM → σ')
      (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
      (y : List βΓ) (timeM B_M : Polynomial ℕ),
      (hm_start : tm'.m lStart = .inl (oracleMoveStmt (.inr 2) (injK k₀M) id inAlph.symm
        gA sA lStart (some (injΛ (mainM, 0))) dA)) →
      (hm_stage : ∀ l st, tm'.m (injΛ (l, st)) = sameOracleStageStmt Γ' injK kQM kAM
        (.inr 3) (.inr 4) (.inr 5) (.inr 6) qAlph id id id id id id aAlph.symm
        injΛ (some lPhaseEnd) getσ setσ gQ sQ gAns sAns dQ dAns mM (l, st)) →
      (hm_out1 : tm'.m lPhaseEnd = .inl (oracleMoveStmt (injK k₁M) (.inr 8) outAlph id
        gB sB lPhaseEnd (some lOutMid) dB)) →
      (hm_out2 : tm'.m lOutMid = .inl (oracleMoveStmt (.inr 8) (.inr 7) id id
        gB sB lOutMid none dB)) →
      (hmk_get : ∀ S k, mkStk S (injK k) = S k) →
      (hmk_non : ∀ S j, (∀ k, injK k ≠ j) → mkStk S j = []) →
      (hmk_upd : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u)) →
      (hDisj : ∀ (k : KM) (j : Fin 9), injK k ≠ .inr j) →
      (hinjK : Function.Injective injK) →
      (hmkσ : mkσ vInitM = v₀) →
      (hget : ∀ v, getσ (mkσ v) = v) → (hset : ∀ v w, setσ (mkσ v) w = mkσ w) →
      (hQ0 : ∀ v, gQ (mkσ v) = none) → (hQs : ∀ v x, gQ (sQ (mkσ v) (some x)) = some x) →
      (hQr : ∀ v x, sQ (sQ (mkσ v) (some x)) none = mkσ v) →
      (hQn : ∀ v, sQ (mkσ v) none = mkσ v) →
      (hA0 : ∀ v, gAns (mkσ v) = none) → (hAs : ∀ v x, gAns (sAns (mkσ v) (some x)) = some x) →
      (hAr : ∀ v x, sAns (sAns (mkσ v) (some x)) none = mkσ v) →
      (hAn : ∀ v, sAns (mkσ v) none = mkσ v) →
      (hInit : ∃ s ≤ L.length + 1 + (L.length + 1) + sd₀ + 1,
        (flip bind (tm'.stepCfg orcHost))^[s]
            (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
          some ⟨some lStart, v₀, Function.update emptyStk (.inr 2) L.reverse⟩ ∧
        tm'.runCost orcHost s ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩ ≤
          L.length + 1 + (L.length + 1) + Md.time.eval L.length + 1) →
      (hout : OracleTM2OutputsInTime
        (mkSubOracleTM2 injK k₀M k₁M kQM kAM mainM vInitM inst₀ instQ instA mM)
        (fun q ↦ (oracle (q.map qAlph)).map aAlph.invFun)
        (L.map inAlph.invFun) (some (y.map outAlph.invFun)) (timeM.eval L.length)) →
      (hB_eq : L.length + max (mkSubOracleTM2 injK k₀M k₁M kQM kAM mainM vInitM inst₀ instQ
        instA mM).stepPushBound 1 * timeM.eval L.length = B_M.eval L.length) →
      (hy_eq : y = eb (if d a then fT a else fF a)) →
      (hpoly : 3 * L.length + 10 + Md.time.eval L.length +
        timeM.eval L.length * (3 * B_M.eval L.length + 10) + 2 * B_M.eval L.length ≤
        pTime.eval L.length) →
      OracleTM2OutputsInTime tm' orcHost L (some (eb (if d a then fT a else fF a)))
        (pTime.eval L.length) := by
    intro KM ΛM σM _ _ _ _ injK injΛ k₀M k₁M kQM kAM mainM vInitM inst₀ instQ instA mM
      lStart lPhaseEnd lOutMid inAlph outAlph qAlph aAlph getσ setσ mkσ mkStk y timeM B_M
      hm_start hm_stage hm_out1 hm_out2 hmk_get hmk_non hmk_upd hDisj hinjK hmkσ hget hset
      hQ0 hQs hQr hQn hA0 hAs hAr hAn hInit hout hB_eq hy_eq hpoly
    let inM := L.map inAlph.invFun; let outM := y.map outAlph.invFun
    let M' := mkSubOracleTM2 injK k₀M k₁M kQM kAM mainM vInitM inst₀ instQ instA mM
    have hpStart := exists_oracleMoveStmt tm' orcHost (.inr 2) (injK k₀M)
      (fun h ↦ hDisj k₀M 2 h.symm) id inAlph.symm gA sA v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      rfl lStart (some (injΛ (mainM, 0))) dA (fun x ↦ sampleOptO_isSome x)
      (fun x ↦ sampleOptO_isSome (inAlph x)) hm_start emptyStk L.reverse []
    have hpStartEnd : Function.update (Function.update emptyStk (.inr 2) []) (injK k₀M)
        (L.reverse.reverse.map (inAlph.symm ∘ id) ++ []) = mkStk (M'.initList inM).stk := by
      funext j; by_cases hj : ∃ k, injK k = j
      · rcases hj with ⟨k, rfl⟩
        rw [hmk_get]
        by_cases hk : k = k₀M
        · rw [hk, Function.update_self,
            show (M'.initList inM).stk k₀M = inM from initList_stk_self M' inM]
          simp [inM]
        · rw [Function.update_of_ne (fun e ↦ hk (hinjK e)),
            Function.update_of_ne (hDisj k 2), initList_stk_ne _ _ hk]
      · have hne : ∀ k, injK k ≠ j := fun k e ↦ hj ⟨k, e⟩
        rw [hmk_non _ j hne, Function.update_of_ne (Ne.symm (hne k₀M))]
        by_cases hj2 : j = .inr 2
        · subst hj2; simp [emptyStk]
        · rw [Function.update_of_ne hj2]
    have hpStartClr : Function.update (Function.update emptyStk (.inr 2) L.reverse) (injK k₀M) [] =
        Function.update emptyStk (.inr 2) L.reverse := by
      rw [← show Function.update emptyStk (.inr 2) L.reverse (injK k₀M) = [] from by
        rw [Function.update_of_ne (hDisj k₀M 2)], Function.update_eq_self]
    rw [hpStartEnd, hpStartClr, List.length_reverse] at hpStart
    have hB_M := subOracle_B_bd M' _ inM M'.stepPushBound hout
      (by simp [inM, L] : inM.length ≤ L.length) rfl
    rw [hB_eq] at hB_M
    have hpMid := run_sameOraclePhase tm' injK k₀M k₁M kQM kAM mainM vInitM inst₀ instQ instA mM
      (.inr 5) (.inr 6) qAlph id id id id id id aAlph.symm (fun _ ↦ rfl) (fun _ ↦ rfl) orcHost
      (fun q ↦ (oracle (q.map qAlph)).map aAlph.invFun) (fun q ↦ by simp [horcHost])
      injΛ (some lPhaseEnd) getσ setσ gQ sQ gAns sAns mkσ hget hset hQ0 hQs hQr hQn hA0 hAs
      hAr hAn mkStk hmk_get (fun _ ↦ hmk_non _ _ fun k ↦ hDisj k 3)
      (fun _ ↦ hmk_non _ _ fun k ↦ hDisj k 4) (fun _ ↦ hmk_non _ _ fun k ↦ hDisj k 5)
      (fun _ ↦ hmk_non _ _ fun k ↦ hDisj k 6) hmk_upd (fun k ↦ hDisj k 3) (fun k ↦ hDisj k 4)
      (fun k ↦ hDisj k 5) (fun k ↦ hDisj k 6) (mt Sum.inr.inj (by decide))
      (mt Sum.inr.inj (by decide)) dQ dAns (fun x ↦ sampleOptO_isSome (qAlph x))
      (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x)
      (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome (aAlph x)) hm_stage hout.steps
      (B_M.eval L.length) (M'.initList inM) (M'.haltList outM) hB_M hout.evals_in_steps
    have hStartM : oracleLiftCfg injK (fun l ↦ injΛ (l, 0)) (some lPhaseEnd) mkσ mkStk
        (M'.initList inM) =
        (⟨some (injΛ (mainM, 0)), v₀, mkStk (M'.initList inM).stk⟩ : tm'.Cfg) :=
      cfg_ext_o rfl hmkσ fun _ ↦ rfl
    have hEndM : oracleLiftCfg injK (fun l ↦ injΛ (l, 0)) (some lPhaseEnd) mkσ mkStk
        (M'.haltList outM) =
        (⟨some lPhaseEnd, v₀, Function.update emptyStk (injK k₁M) outM⟩ : tm'.Cfg) := by
      refine cfg_ext_o rfl hmkσ fun j ↦ ?_
      dsimp only [oracleLiftCfg]
      by_cases hj : ∃ k, injK k = j
      · rcases hj with ⟨k, rfl⟩; rw [hmk_get]
        by_cases hk : k = k₁M
        · rw [hk, Function.update_self]; exact haltList_stk_self M' outM
        · rw [Function.update_of_ne (fun e ↦ hk (hinjK e)), haltList_stk_ne _ _ hk]
      · have hne : ∀ k, injK k ≠ j := fun k e ↦ hj ⟨k, e⟩
        rw [hmk_non _ j hne, Function.update_of_ne (Ne.symm (hne k₁M))]
    rw [hStartM, hEndM] at hpMid
    have hpOut := transfer_two_step tm' orcHost (injK k₁M) (.inr 8) (.inr 7)
      (hDisj k₁M 8) (mt Sum.inr.inj (by decide)) (hDisj k₁M 7)
      outAlph id id id gB sB v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
      lPhaseEnd lOutMid none dB (fun x ↦ sampleOptO_isSome (outAlph x))
      (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x) hm_out1 hm_out2 emptyStk
      rfl rfl outM
    have hmapM : outM.map (id ∘ id ∘ id ∘ outAlph) = y := by simp [outM, Function.comp_def]
    have hclrM : Function.update (Function.update emptyStk (injK k₁M) []) (.inr 7) y =
        Function.update emptyStk (.inr 7) y := by
      rw [← show emptyStk (injK k₁M) = [] from rfl, Function.update_eq_self]
    rw [hmapM, hclrM] at hpOut
    have hyLen : outM.length ≤ B_M.eval L.length := by
      have hl := hout.length_le
      simp only [outM, List.length_map] at hl ⊢
      rw [← hB_eq, mul_comm (max _ 1)]
      exact hl
    have hysim : y.length = outM.length := by simp [outM]
    refine oracleOutputsInTimeOfExists tm' orcHost L (eb (if d a then fT a else fF a))
      (pTime.eval L.length) ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
      ⟨none, v₀, Function.update emptyStk (.inr 7) y⟩
      ⟨rfl, rfl, rfl, fun j hj ↦ by rcases j with (((_ | _) | _) | j) <;>
        [rfl; rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]⟩
      ⟨rfl, rfl, by simp [tm', hostBase, hy_eq], fun j hj ↦ by rcases j with (((_ | _) | _) | j) <;>
        [rfl; rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]⟩ ?_
    rcases hpMid with ⟨sM, hitM, hcoM⟩
    rcases exists_oracleRun_trans tm' orcHost (exists_oracleRun_trans tm' orcHost
      (exists_oracleRun_trans tm' orcHost hInit hpStart)
      ⟨sM, le_rfl, hitM, hcoM.trans (Nat.mul_le_mul_right _ hout.cost_le_m)⟩) hpOut with
      ⟨s, _, hit, hco⟩
    exact ⟨s, by simpa [hy_eq] using hit, by omega⟩
  by_cases hda : d a = true
  · let mkStkT : (∀ k, List (Γ' (injKT k))) → ∀ k', List (Γ' k') :=
      fun S ↦ fun | .inl (.inl (.inr k)) => S k | _ => []
    have hres := runArm injKT injΛT MT.tm.k₀ MT.tm.k₁ MT.tm.kQuery MT.tm.kAns
      MT.tm.main MT.tm.initialState MT.tm.Γk₀Fin MT.tm.ΓkQueryFin MT.tm.ΓkAnsFin mT
      (.inr 3) (.inr 4) (.inr 5) MT.inputAlphabet MT.outputAlphabet MT.queryAlphabet
      MT.answerAlphabet (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
      (fun v ↦ (Md.tm.initialState, v, MF.tm.initialState, none)) mkStkT (eb (fT a)) MT.time BT
      rfl (fun _ _ ↦ rfl) rfl rfl (fun _ _ ↦ rfl)
      (fun S j h ↦ by rcases j with (((_ | k) | _) | _) <;> [rfl; exact (h k rfl).elim; rfl; rfl])
      (fun S k u ↦ by
        funext j; rcases j with (((_ | k') | _) | _) <;> [rfl; skip; rfl; rfl]
        by_cases hk : k' = k <;> [ (subst hk; simp [mkStkT, injKT]);
          (dsimp only [mkStkT, injKT]; rw [Function.update_of_ne
            (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))), Function.update_of_ne hk]) ])
      (fun _ _ h ↦ nomatch h) (fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))
      rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (by simpa [hda] using hp012') (MT.outputsFun ⟨a, hda⟩)
      (by simp only [BT, L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]; rfl)
      (by simp [hda]) (by simp [pTime, L]; omega)
    change OracleTM2OutputsInTime tm' orcHost ((L : List (tm'.Γ tm'.k₀)).map id)
      (some (((eb _ : List (tm'.Γ tm'.k₁))).map id)) (pTime.eval L.length)
    simpa only [List.map_id] using hres
  · have hdf : d a = false := Bool.eq_false_iff.mpr hda
    let mkStkF : (∀ k, List (Γ' (injKF k))) → ∀ k', List (Γ' k') :=
      fun S ↦ fun | .inl (.inr k) => S k | _ => []
    have hres := runArm injKF injΛF MF.tm.k₀ MF.tm.k₁ MF.tm.kQuery MF.tm.kAns
      MF.tm.main MF.tm.initialState MF.tm.Γk₀Fin MF.tm.ΓkQueryFin MF.tm.ΓkAnsFin mF
      (.inr 6) (.inr 7) (.inr 8) MF.inputAlphabet MF.outputAlphabet MF.queryAlphabet
      MF.answerAlphabet (fun s ↦ s.2.2.1) (fun s v ↦ (s.1, s.2.1, v, s.2.2.2))
      (fun v ↦ (Md.tm.initialState, MT.tm.initialState, v, none)) mkStkF (eb (fF a)) MF.time BF
      rfl (fun _ _ ↦ rfl) rfl rfl (fun _ _ ↦ rfl)
      (fun S j h ↦ by rcases j with (((_ | _) | k) | _) <;> [rfl; rfl; exact (h k rfl).elim; rfl])
      (fun S k u ↦ by
        funext j; rcases j with (((_ | _) | k') | _) <;> [rfl; rfl; skip; rfl]
        by_cases hk : k' = k <;> [ (subst hk; simp [mkStkF, injKF]);
          (dsimp only [mkStkF, injKF]; rw [Function.update_of_ne
            (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))), Function.update_of_ne hk]) ])
      (fun _ _ h ↦ nomatch h) (fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h))
      rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (by simpa [hdf] using hp012') (MF.outputsFun ⟨a, hdf⟩)
      (by simp only [BF, L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]; rfl)
      (by simp [hdf]) (by simp [pTime, L]; omega)
    change OracleTM2OutputsInTime tm' orcHost ((L : List (tm'.Γ tm'.k₀)).map id)
      (some (((eb _ : List (tm'.Γ tm'.k₁))).map id)) (pTime.eval L.length)
    simpa only [List.map_id] using hres

/-- **Single-query bounded oracle access**: if `h : α → List qΓ` is computable in polynomial
time and the oracle outputs `(oracle (h a)).length` admit a polynomial bound in `(ea a).length`,
then `fun a ↦ oracle (h a)` is computable in polynomial time with oracle `oracle`. -/
theorem ComputableInPolyTimeWithOracle.query_of_poly_bound {α αΓ qΓ aΓ : Type}
    [Finite qΓ] [Finite aΓ] {ea : α → List αΓ}
    (oracle : List qΓ → List aΓ) (h : α → List qΓ)
    (hh : ComputableInPolyTime ea (id : List qΓ → List qΓ) h)
    (hbound : ∃ B : Polynomial ℕ, ∀ a, (oracle (h a)).length ≤ B.eval (ea a).length) :
    ComputableInPolyTimeWithOracle ea (id : List aΓ → List aΓ) oracle (fun a ↦ oracle (h a)) := by
  classical
  rcases computableInPolyTime_iff.mp hh with ⟨Mh⟩; rcases hbound with ⟨B, hB⟩
  let _ := Mh.tm.kDecidableEq; let _ := Mh.tm.kFin; let _ := Mh.tm.ΛFin; let _ := Mh.tm.σFin
  let _ := Mh.tm.Γk₀Fin; let _ := Fintype.ofFinite qΓ; let _ := Fintype.ofFinite aΓ
  let K' := Mh.tm.K ⊕ Fin 3
  let Γ' : K' → Type := fun | .inl k => Mh.tm.Γ k | .inr 0 => qΓ | .inr 1 => aΓ | .inr 2 => qΓ
  let Λ' := Mh.tm.Λ ⊕ Fin 4; let σ' := Mh.tm.σ × Option qΓ
  let v₀ : σ' := (Mh.tm.initialState, none); let gQ : σ' → Option qΓ := Prod.snd
  let sQ : σ' → Option qΓ → σ' := fun s o ↦ (s.1, o); let dQ := sampleOptO qΓ
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' ⊕ Λ' := fun
    | .inl l => .inl (oracleLiftStmt Sum.inl Sum.inl (some (.inr 0)) Prod.fst
        (fun s v ↦ (v, s.2)) (Mh.tm.m l : TM2.Stmt (fun k ↦ Γ' (.inl k)) Mh.tm.Λ Mh.tm.σ))
    | .inr 0 => .inl (oracleMoveStmt (.inl Mh.tm.k₁) (.inr 2) Mh.outputAlphabet id gQ sQ
        (.inr 0) (some (.inr 1)) dQ)
    | .inr 1 => .inl (oracleMoveStmt (.inr 2) (.inr 0) id id gQ sQ (.inr 1) (some (.inr 2)) dQ)
    | .inr 2 => .inr (.inr 3) | .inr 3 => .inl .halt
  let tm' : OracleFinTM2 :=
    { K := K', k₀ := .inl Mh.tm.k₀, k₁ := .inr 1, kQuery := .inr 0, kAns := .inr 1
      Γ := Γ', Λ := Λ', main := .inl Mh.tm.main, σ := σ', initialState := v₀
      Γk₀Fin := Mh.tm.Γk₀Fin, ΓkQueryFin := inferInstanceAs (Fintype qΓ)
      ΓkAnsFin := inferInstanceAs (Fintype aΓ), m := prog }
  let Bh := Polynomial.X + Polynomial.C Mh.tm.stepPushBound * Mh.time
  let pTime : Polynomial ℕ := Mh.time + Polynomial.C 2 * Bh + B + Polynomial.C 4
  refine computableInPolyTimeWithOracle_iff.mpr ⟨⟨tm', Mh.inputAlphabet, Equiv.refl aΓ,
    Equiv.refl qΓ, Equiv.refl aΓ, pTime, fun a ↦ ?_⟩⟩
  let orcHost : List (tm'.Γ tm'.kQuery) → List (tm'.Γ tm'.kAns) :=
    fun q ↦ (oracle (q.map (Equiv.refl qΓ))).map (Equiv.refl aΓ).invFun
  have horcHost : orcHost = oracle := funext fun q ↦ by simp [orcHost]
  let in₀ := (ea a).map Mh.inputAlphabet.invFun; let out₀ := (h a).map Mh.outputAlphabet.invFun
  let mkStk : (∀ k, List (Γ' (.inl k))) → ∀ k', List (Γ' k') := fun | S, .inl k => S k | _, _ => []
  have hmk_upd : ∀ S k u, Function.update (mkStk S) (.inl k) u = mkStk (Function.update S k u) := by
    intro S k u; funext j; rcases j with k' | _
    · by_cases hk : k' = k
      · subst hk; simp [mkStk]
      · dsimp only [mkStk]
        rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h)), Function.update_of_ne hk]
    · dsimp only [mkStk]; rw [Function.update_of_ne Sum.inr_ne_inl]
  have hou := Mh.outputsFun a
  let init₀ : TM2.Cfg (fun k ↦ Γ' (.inl k)) Mh.tm.Λ Mh.tm.σ := initList Mh.tm in₀
  let halt₀ : TM2.Cfg (fun k ↦ Γ' (.inl k)) Mh.tm.Λ Mh.tm.σ := haltList Mh.tm out₀
  have hex₀ : ∃ s₀ ≤ Mh.time.eval (ea a).length,
      (flip bind (TM2.step Mh.tm.m))^[s₀] (some init₀) = some halt₀ :=
    ⟨hou.steps, hou.steps_le_m, hou.evals_in_steps⟩
  obtain ⟨hit₀, hco₀⟩ := run_liftFinTM2_phase tm' orcHost Sum.inl Sum.inl (some (.inr 0))
    Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    mkStk (fun _ _ ↦ rfl) hmk_upd
    (Mh.tm.m : Mh.tm.Λ → TM2.Stmt (fun k ↦ Γ' (.inl k)) Mh.tm.Λ Mh.tm.σ)
    (fun _ ↦ rfl) hex₀.choose init₀ halt₀ hex₀.choose_spec.2
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  have hi : oracleLiftCfg Sum.inl Sum.inl (some (.inr 0)) (fun v ↦ (v, none)) mkStk init₀ =
      tm'.initList in₀ := by
    refine cfg_ext_o rfl rfl fun
      | .inl k => ?_ | .inr _ => (initList_stk_ne tm' _ Sum.inr_ne_inl).symm
    dsimp only [oracleLiftCfg, mkStk, init₀, initList]; by_cases hk : k = Mh.tm.k₀
    · subst hk; simp only [dite_true]; exact (initList_stk_self tm' _).symm
    · rw [dite_eq_right hk]; exact (initList_stk_ne tm' _ (fun e ↦ hk (Sum.inl.inj e))).symm
  have hh : oracleLiftCfg Sum.inl Sum.inl (some (.inr 0)) (fun v ↦ (v, none)) mkStk halt₀ =
      (⟨some (.inr 0), v₀, Function.update emptyStk (.inl Mh.tm.k₁) out₀⟩ : tm'.Cfg) := by
    refine cfg_ext_o rfl rfl fun | .inl k => ?_ | .inr _ => rfl
    dsimp only [oracleLiftCfg, mkStk, halt₀, haltList, emptyStk]; by_cases hk : k = Mh.tm.k₁
    · subst hk; simp
    · rw [dite_eq_right hk, Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h))]
  rw [hi, hh] at hit₀; rw [hi] at hco₀
  have hp0 : ∃ s ≤ Mh.time.eval (ea a).length,
      (flip bind (tm'.stepCfg orcHost))^[s] (some (tm'.initList in₀)) =
        some ⟨some (.inr 0), v₀, Function.update emptyStk (.inl Mh.tm.k₁) out₀⟩ ∧
      tm'.runCost orcHost s (tm'.initList in₀) ≤ Mh.time.eval (ea a).length :=
    ⟨hex₀.choose, hex₀.choose_spec.1, hit₀, hco₀.trans hex₀.choose_spec.1⟩
  have htr := transfer_two_step tm' orcHost (.inl Mh.tm.k₁) (.inr 2) (.inr 0)
    (fun h ↦ nomatch h) (mt Sum.inr.inj (by decide)) (fun h ↦ nomatch h)
    Mh.outputAlphabet id id id gQ sQ v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
    (.inr 0) (.inr 1) (some (.inr 2)) dQ (fun x ↦ sampleOptO_isSome (Mh.outputAlphabet x))
    (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x) rfl rfl emptyStk rfl rfl out₀
  rw [show out₀.map (id ∘ id ∘ id ∘ Mh.outputAlphabet) = h a by simp [out₀, Function.comp_def],
    ← show emptyStk (.inl Mh.tm.k₁) = [] from rfl, Function.update_eq_self] at htr
  let ans := oracle (h a)
  have hst2 : tm'.step orcHost ⟨some (.inr 2), v₀, Function.update emptyStk (.inr 0) (h a)⟩ =
      some (⟨some (.inr 3), v₀, Function.update emptyStk (.inr 1) ans⟩, 1 + ans.length) := by
    simp only [OracleFinTM2.step_def, tm', prog]
    rw [Function.update_self, show orcHost (h a) = ans by simp [horcHost, ans]]
    refine congrArg (fun c ↦ some (c, 1 + ans.length)) (cfg_ext_o rfl rfl fun k ↦ ?_)
    rcases k with k | j
    · simp only [Function.update_of_ne Sum.inl_ne_inr]
    · fin_cases j <;> simp [emptyStk]
  have hst3 : tm'.step orcHost ⟨some (.inr 3), v₀, Function.update emptyStk (.inr 1) ans⟩ =
      some (tm'.haltList (ans.map (Equiv.refl aΓ).invFun), 1) := by
    simp only [OracleFinTM2.step_def, tm', prog, TM2.stepAux]
    refine congrArg (fun c ↦ some (c, 1)) (cfg_ext_o rfl rfl fun k ↦ ?_)
    rcases k with k | j
    · dsimp only; rw [Function.update_of_ne Sum.inl_ne_inr]
      exact (haltList_stk_ne tm' _ (k := .inl k) Sum.inl_ne_inr).symm
    · fin_cases j
      · dsimp only; rw [Function.update_of_ne (mt Sum.inr.inj (by decide))]
        exact (haltList_stk_ne tm' _ (k := .inr 0) (mt Sum.inr.inj (by decide))).symm
      · dsimp only
        change Function.update emptyStk (.inr 1) ans (.inr 1) =
          (tm'.haltList (ans.map (Equiv.refl aΓ).invFun)).stk tm'.k₁
        rw [Function.update_self]
        simpa using (haltList_stk_self tm' (ans.map (Equiv.refl aΓ).invFun)).symm
      · dsimp only; rw [Function.update_of_ne (mt Sum.inr.inj (by decide))]
        exact (haltList_stk_ne tm' _ (k := .inr 2) (mt Sum.inr.inj (by decide))).symm
  have hp2 : ∃ s ≤ 2, (flip bind (tm'.stepCfg orcHost))^[s]
          (some ⟨some (.inr 2), v₀, Function.update emptyStk (.inr 0) (h a)⟩) =
        some (tm'.haltList (ans.map (Equiv.refl aΓ).invFun)) ∧
      tm'.runCost orcHost s ⟨some (.inr 2), v₀, Function.update emptyStk (.inr 0) (h a)⟩ ≤
        2 + ans.length := by
    have h23 := oracleRun_trans_o tm' orcHost
      (oracleRun_step_o tm' orcHost hst2) (oracleRun_step_o tm' orcHost hst3)
    have hc2 := OracleFinTM2.runCost_step_some tm' orcHost 0 hst2
    have hc3 := OracleFinTM2.runCost_step_some tm' orcHost 0 hst3
    refine ⟨1 + 1, le_rfl, h23.1, ?_⟩
    rw [h23.2]; change tm'.runCost orcHost (0 + 1) _ + tm'.runCost orcHost (0 + 1) _ ≤ _
    rw [hc2, hc3]; simp only [OracleFinTM2.runCost_zero, add_zero]; omega
  have htot := exists_oracleRun_trans tm' orcHost (exists_oracleRun_trans tm' orcHost hp0 htr) hp2
  have hlenH : (h a).length ≤ Bh.eval (ea a).length := by
    have hl := hou.length_le
    simp only [List.length_map, id_eq] at hl; simpa [Bh, mul_comm] using hl
  have hlenAns : ans.length ≤ B.eval (ea a).length := hB a
  have hpoly : pTime.eval (ea a).length =
      Mh.time.eval (ea a).length + 2 * Bh.eval (ea a).length + B.eval (ea a).length + 4 := by
    simp [pTime]
  refine oracleOutputsInTimeOfExists tm' orcHost in₀ (ans.map (Equiv.refl aΓ).invFun)
    (pTime.eval (ea a).length) (tm'.initList in₀)
    (tm'.haltList (ans.map (Equiv.refl aΓ).invFun))
    ⟨rfl, rfl, initList_stk_self tm' in₀, fun _ hk ↦ initList_stk_ne tm' in₀ hk⟩
    ⟨rfl, rfl, haltList_stk_self tm' _, fun _ hk ↦ haltList_stk_ne tm' _ hk⟩ ?_
  have houtLen : out₀.length = (h a).length := by simp [out₀]
  rcases htot with ⟨s, _, hit, hco⟩; exact ⟨s, hit, hco.trans (by omega)⟩

/-- Evaluating `oracleOf eb g` at a polynomial-time computable instance `h : α → β` is
polynomial-time computable with oracle `oracleOf eb g` whenever `eb` is injective and the binary
output length `(encodeBinaryNat (g (h a))).length` admits a polynomial bound in `(ea a).length`. -/
theorem ComputableInPolyTimeWithOracle.oracleOf_of_poly_bound {α β αΓ βΓ : Type}
    [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (heb : Function.Injective eb) (g : β → ℕ) (h : α → β)
    (hh : ComputableInPolyTime ea eb h)
    (hbound : ∃ B : Polynomial ℕ, ∀ a, (encodeBinaryNat (g (h a))).length ≤ B.eval (ea a).length) :
    ComputableInPolyTimeWithOracle ea encodeBinaryNat (oracleOf eb g) (fun a ↦ g (h a)) := by
  have hq : ComputableInPolyTimeWithOracle ea (id : List Bool → List Bool) (oracleOf eb g)
      (fun a ↦ oracleOf eb g (eb (h a))) := by
    refine ComputableInPolyTimeWithOracle.query_of_poly_bound (oracleOf eb g) (eb ∘ h)
      (hh.comp (computableInPolyTime_encode_raw eb)) ?_
    rcases hbound with ⟨B, hB⟩
    exact ⟨B, fun a ↦ by simpa [oracleOf_apply_of_injective heb g (h a)] using hB a⟩
  have hev : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat evalBits :=
    computableInPolyTime_normBits.reencode (fun bs ↦ (normBits_eq_encodeBinaryNat bs).symm)
  exact (hq.comp_poly_right hev).of_eq fun a ↦ by
    simp [oracleOf_apply_of_injective heb g (h a), evalBits_encodeBinaryNat]

/-- Oracle-subroutine substitution for `ComputableInPolyTimeWithOracle`. -/
theorem ComputableInPolyTimeWithOracle.comp_oracle
    {α β αΓ βΓ qΓ₁ aΓ₁ qΓ₂ aΓ₂ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ}
    {oracle₁ : List qΓ₁ → List aΓ₁} {oracle₂ : List qΓ₂ → List aΓ₂} {f : α → β}
    (h₁ : ComputableInPolyTimeWithOracle ea eb oracle₁ f)
    (h₂ : ComputableInPolyTimeWithOracle
      (id : List qΓ₁ → List qΓ₁) (id : List aΓ₁ → List aΓ₁) oracle₂ oracle₁) :
    ComputableInPolyTimeWithOracle ea eb oracle₂ f :=
  let ⟨M₁⟩ := h₁; let ⟨M₂⟩ := h₂; ⟨M₁.compOracle M₂⟩

/-! ### Section 3: Turing-Reduction Transitivity, `#P`-Hardness Transfer, and Range Deciders -/

/-- If `g₁ ≤_T^p g₂` and `Set.range eb₁` is recognizable in polynomial time (`InP id`), then the
oracle function `oracleOf eb₁ g₁` is computable in polynomial time using `oracleOf eb₂ g₂`. -/
theorem ComputableInPolyTimeWithOracle.oracleOf_of_polyTimeTuringReducible
    {β₁ β₂ βΓ₁ βΓ₂ : Type} [Finite βΓ₁]
    {eb₁ : β₁ → List βΓ₁} {eb₂ : β₂ → List βΓ₂} {g₁ : β₁ → ℕ} {g₂ : β₂ → ℕ}
    (hRed : PolyTimeTuringReducibleFun eb₁ eb₂ g₁ g₂)
    (hRange : InP (id : List βΓ₁ → List βΓ₁) (Set.range eb₁)) :
    ComputableInPolyTimeWithOracle
      (id : List βΓ₁ → List βΓ₁) (id : List Bool → List Bool)
      (oracleOf eb₂ g₂) (oracleOf eb₁ g₁) := by
  classical
  rcases polyTimeTuringReducibleFun_iff.mp hRed with ⟨M⟩
  let _ := M.tm.ΓkQueryFin
  have _ : Finite βΓ₂ := Fintype.finite (Fintype.ofEquiv _ M.queryAlphabet)
  rcases inP_iff.mp hRange with ⟨dec, hdec_iff, hdecP⟩
  have hT : ComputableInPolyTimeWithOracle
      ((id : List βΓ₁ → List βΓ₁) ∘ Subtype.val) (id : List Bool → List Bool)
      (oracleOf eb₂ g₂) (fun x : {q : List βΓ₁ // dec q = true} ↦ oracleOf eb₁ g₁ x.val) := by
    refine computableInPolyTimeWithOracle_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet
         queryAlphabet := M.queryAlphabet, answerAlphabet := M.answerAlphabet, time := M.time
         outputsFun := fun x ↦ ?_ }⟩
    have hx : ∃ y : β₁, eb₁ y = x.val := (hdec_iff x.val).mpr x.property
    let y := hx.choose; have hy : eb₁ y = x.val := hx.choose_spec
    have horc : oracleOf eb₁ g₁ x.val = encodeBinaryNat (g₁ y) := by
      rw [oracleOf_def, dite_eq_left_of_eq_true (eq_true hx)]
    simpa [hy, horc] using M.outputsFun y
  have hF : ComputableInPolyTimeWithOracle
      ((id : List βΓ₁ → List βΓ₁) ∘ Subtype.val) (id : List Bool → List Bool)
      (oracleOf eb₂ g₂) (fun x : {q : List βΓ₁ // dec q = false} ↦ oracleOf eb₁ g₁ x.val) := by
    refine (ComputableInPolyTime.computableInPolyTimeWithOracle
      (computableInPolyTime_const _ (id : List Bool → List Bool) ([] : List Bool))
      (oracleOf eb₂ g₂)).of_eq fun x ↦ ?_
    exact (oracleOf_not_mem_range eb₁ g₁
        (by rw [hdec_iff]; exact Bool.eq_false_iff.mp x.property)).symm
  exact (ComputableInPolyTimeWithOracle.branch_of_decider hdecP hT hF).of_eq fun q ↦ by
    split_ifs <;> rfl

/-- Transitivity of polynomial-time Turing reducibility (`≤_T^p`) when the intermediate
encoding's image is polynomial-time decidable. -/
theorem PolyTimeTuringReducibleFun.trans_of_inP_range
    {α β₁ β₂ αΓ βΓ₁ βΓ₂ : Type} [Finite βΓ₁]
    {ea : α → List αΓ} {eb₁ : β₁ → List βΓ₁} {eb₂ : β₂ → List βΓ₂}
    {f : α → ℕ} {g₁ : β₁ → ℕ} {g₂ : β₂ → ℕ}
    (h₁ : PolyTimeTuringReducibleFun ea eb₁ f g₁)
    (h₂ : PolyTimeTuringReducibleFun eb₁ eb₂ g₁ g₂)
    (hRange : InP (id : List βΓ₁ → List βΓ₁) (Set.range eb₁)) :
    PolyTimeTuringReducibleFun ea eb₂ f g₂ :=
  (polyTimeTuringReducibleFun_iff.mp h₁).comp_oracle
    (ComputableInPolyTimeWithOracle.oracleOf_of_polyTimeTuringReducible h₂ hRange)

/-- Upward `#P`-hardness transfer along a polynomial-time Turing reduction when the source
encoding's image is polynomial-time decidable. -/
theorem IsSharpPHard.of_polyTimeTuringReducible
    {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → ℕ} {g : β → ℕ}
    (hf : IsSharpPHard ea f)
    (hred : PolyTimeTuringReducibleFun ea eb f g)
    (hRange : InP (id : List αΓ → List αΓ) (Set.range ea)) :
    IsSharpPHard eb g :=
  fun ec h hh ↦ (hf ec h hh).trans_of_inP_range hred hRange

/-- Upward `#P`-completeness transfer along a polynomial-time Turing reduction when `InP` holds for
`Set.range ea` and `InSharpP eb g` holds. -/
theorem IsSharpPComplete.of_polyTimeTuringReducible
    {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → ℕ} {g : β → ℕ}
    (hf : IsSharpPComplete ea f)
    (hred : PolyTimeTuringReducibleFun ea eb f g)
    (hRange : InP (id : List αΓ → List αΓ) (Set.range ea))
    (hg : InSharpP eb g) :
    IsSharpPComplete eb g :=
  ⟨hg, IsSharpPHard.of_polyTimeTuringReducible hf.2 hred hRange⟩

private lemma length_filterMap_le_self {α β : Type*} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with | nil => simp | cons a as ih => cases hfa : f a <;> simp [hfa] <;> omega

private lemma flatMap_finRange_getElem {n : ℕ} (f : Fin n → List Bool)
    (hlen : ∀ i : Fin n, (f i).length = n) (i j : Fin n) :
    ((List.finRange n).flatMap f)[i.val * n + j.val]'(by
        rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
          List.length_finRange, List.sum_replicate, smul_eq_mul]; nlinarith [i.isLt, j.isLt]) =
      (f i)[j.val]'(by rw [hlen i]; exact j.isLt) := by
  have haux : ∀ (L : List (Fin n)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * n + j.val]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.isLt]) =
        (f (L[k]'hk))[j.val]'(by rw [hlen]; exact j.isLt) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.isLt)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        simp only [show (k + 1) * n + j.val - (f a).length = k * n + j.val by
          rw [hlen, Nat.add_one_mul]; omega]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa using haux (List.finRange n) i.val (by simp)

private lemma zeroOneMat_range_iff (L : List (Bool ⊕ Unit)) :
    L ∈ Set.range encodeZeroOneMatrix ↔
      (L.filterMap Sum.getLeft?).length =
          (L.filterMap Sum.getRight?).length * (L.filterMap Sum.getRight?).length ∧
        ∀ j < L.length,
          (L.map (Sum.elim (fun _ ↦ true) (fun _ ↦ false))).getD j false =
            decide ((L.filterMap Sum.getRight?).length ≤ j) := by
  set n := (L.filterMap Sum.getRight?).length; set bits := L.filterMap Sum.getLeft?
  constructor
  · rintro ⟨M, rfl⟩
    let mbits : List Bool :=
      (List.finRange M.1).flatMap fun i ↦ (List.finRange M.1).map fun j ↦ M.2 i j
    have hmbits_len : mbits.length = M.1 * M.1 := by
      simp [mbits, List.length_flatMap, List.sum_replicate]
    have hL : encodeZeroOneMatrix M = List.replicate M.1 (.inr ()) ++ mbits.map .inl := by
      simp [encodeZeroOneMatrix_def, encodeProdList_apply, unaryUnit_def, List.map_append,
        List.map_map, Function.comp_def, mbits]
    have hn : (encodeZeroOneMatrix M |>.filterMap Sum.getRight?).length = M.1 := by
      simp [hL, List.filterMap_append, List.filterMap_replicate, List.filterMap_map,
        Function.comp_def]
    have hbits : (encodeZeroOneMatrix M |>.filterMap Sum.getLeft?) = mbits := by
      simp [hL, List.filterMap_append, List.filterMap_replicate, List.filterMap_map,
        Function.comp_def]
    refine ⟨by dsimp only [n, bits]; rw [hn, hbits, hmbits_len], fun j hj ↦ ?_⟩
    dsimp only [n]; simp only [hn]
    have hmap : (encodeZeroOneMatrix M).map (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) =
        List.replicate M.1 false ++ List.replicate mbits.length true := by
      rw [hL, List.map_append, List.map_replicate, List.map_map]; simp [Function.comp_def]
    have hj' : j < M.1 + mbits.length := by simpa [hL] using hj
    rw [hmap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj')]
    by_cases hjn : j < M.1
    · rw [List.getElem_append_left (by simpa using hjn), List.getElem_replicate]
      simp [show ¬ M.1 ≤ j by omega]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hjn), List.getElem_replicate]
      simp [show M.1 ≤ j by omega]
  · rintro ⟨hlen, hpos⟩
    have hn_le : n ≤ L.length := length_filterMap_le_self Sum.getRight? L
    have htake : L.take n = List.replicate n (.inr ()) := by
      refine List.ext_getElem (by simp [hn_le]) fun j hj1 _ ↦ ?_
      have hj1' : j < n := by simpa [hn_le] using hj1
      have hjL : j < L.length := lt_of_lt_of_le hj1' hn_le
      have hget := hpos j hjL
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjL] at hget
      simp only [Option.map_some, Option.getD_some, show ¬ n ≤ j by omega] at hget
      rw [List.getElem_take, List.getElem_replicate]
      rcases hx : L[j]'hjL with b | u
      · simp [hx] at hget
      · cases u; rfl
    have hdrop_map : ∀ x ∈ L.drop n, ∃ b : Bool, x = .inl b := fun x hx ↦ by
      obtain ⟨j, hj1, hj2⟩ := List.mem_iff_getElem.mp hx
      have hjn : n + j < L.length := by rw [List.length_drop] at hj1; omega
      have hget := hpos (n + j) hjn
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjn] at hget
      simp only [Option.map_some, Option.getD_some, show n ≤ n + j by omega, decide_true] at hget
      rw [List.getElem_drop] at hj2; rw [← hj2]
      rcases hx' : L[n + j]'hjn with b | u
      · exact ⟨b, rfl⟩
      · simp [hx'] at hget
    have hdrop_eq : L.drop n = ((L.drop n).filterMap Sum.getLeft?).map .inl := by
      have aux : ∀ l : List (Bool ⊕ Unit), (∀ x ∈ l, ∃ b, x = .inl b) →
          l = (l.filterMap Sum.getLeft?).map .inl := fun l hl ↦ by
        induction l with | nil => rfl | cons x xs ih =>
          obtain ⟨b, rfl⟩ := hl x (by simp)
          exact congrArg (.inl b :: ·) (ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
      exact aux _ hdrop_map
    have hdrop_bits : (L.drop n).filterMap Sum.getLeft? = bits := by
      have hsp := congrArg (List.filterMap Sum.getLeft?) (List.take_append_drop n L)
      rw [List.filterMap_append, htake, List.filterMap_replicate] at hsp
      simpa [Sum.getLeft?] using hsp
    have hL_eq : L = List.replicate n (.inr ()) ++ bits.map .inl := by
      calc L = L.take n ++ L.drop n := (List.take_append_drop n L).symm
        _ = List.replicate n (.inr ()) ++ bits.map .inl := by rw [htake, hdrop_eq, hdrop_bits]
    refine ⟨⟨n, Matrix.of fun i j ↦ bits.getD (i.val * n + j.val) false⟩, ?_⟩
    have hmbits : ((List.finRange n).flatMap fun i ↦
        (List.finRange n).map fun j ↦ bits.getD (i.val * n + j.val) false) = bits := by
      refine List.ext_getElem (by simp [List.length_flatMap, List.sum_replicate, hlen])
        fun idx h1 h2 ↦ ?_
      have hn0 : 0 < n := by
        by_contra h0; have : n = 0 := by omega
        simp [hlen, this] at h2
      let i : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by omega)⟩
      let j : Fin n := ⟨idx % n, Nat.mod_lt _ hn0⟩
      have hidx : i.val * n + j.val = idx := by dsimp [i, j]; rw [mul_comm, Nat.div_add_mod]
      have hg := flatMap_finRange_getElem
        (fun a : Fin n ↦ (List.finRange n).map fun b ↦ bits.getD (a.val * n + b.val) false)
        (fun _ ↦ by simp) i j
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast] at hg
      have hsub : ((List.finRange n).flatMap fun i ↦
          (List.finRange n).map fun j ↦ bits.getD (i.val * n + j.val) false)[idx]'h1 =
          bits.getD (i.val * n + j.val) false := by convert hg using 2; exact hidx.symm
      rw [hsub, hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [hL_eq]; simp only [encodeZeroOneMatrix_def, encodeProdList_apply, unaryUnit_def,
      List.map_append, List.map_map, Function.comp_def, Sum.swap_inl, Sum.swap_inr,
      List.map_replicate, Matrix.of_apply, hmbits]; rfl

/-- Polynomial-time decidability of the image `Set.range encodeZeroOneMatrix`. -/
theorem inP_range_encodeZeroOneMatrix :
    InP (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit)) (Set.range encodeZeroOneMatrix) := by
  let _ := Fintype.ofFinite (Bool ⊕ Unit); let enc : List (Bool ⊕ Unit) → List (Bool ⊕ Unit) := id
  have hn : ComputableInPolyTime enc unaryUnit (fun L ↦ (L.filterMap Sum.getRight?).length) :=
    (computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Unit → Option Unit)).comp
      (computableInPolyTime_length (id : List Unit → List Unit))
  have hbitsLen : ComputableInPolyTime enc unaryUnit
      (fun L ↦ (L.filterMap Sum.getLeft?).length) :=
    (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ Unit → Option Bool)).comp
      (computableInPolyTime_length (id : List Bool → List Bool))
  have hlenChk := (hbitsLen.prodMk ((hn.prodMk hn).comp computableInPolyTime_mul_unary)).comp
    computableInPolyTime_eq_unary
  have hmask : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun L ↦ L.map (Sum.elim (fun _ ↦ true) (fun _ ↦ false))) :=
    computableInPolyTime_map (Sum.elim (fun _ ↦ true) (fun _ ↦ false))
  have hlen := computableInPolyTime_length enc; have hfst := computableInPolyTime_fst enc unaryUnit
  have hsnd := computableInPolyTime_snd enc unaryUnit
  have hposChk : ComputableInPolyTime enc encodeBool
      (fun L ↦ (List.range L.length).all fun j ↦
        (L.map (Sum.elim (fun _ ↦ true) (fun _ ↦ false))).getD j false ==
          decide ((L.filterMap Sum.getRight?).length ≤ j)) :=
    hlen.forall_lt (((hfst.comp hmask).prodMk hsnd).comp computableInPolyTime_list_getD |>.beq_bool
      (((hfst.comp hn).prodMk hsnd).comp computableInPolyTime_le_unary))
  convert InP.of_bool_computableInPolyTime _ (hlenChk.and hposChk) using 1
  ext L; dsimp only [Function.comp_def]
  rw [zeroOneMat_range_iff, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  simp only [List.mem_range, beq_iff_eq]

/-- Polynomial-time decidability of the image `Set.range encodeBinaryNatList`. -/
theorem inP_range_encodeBinaryNatList :
    InP (id : List Bool → List Bool) (Set.range encodeBinaryNatList) := by
  let enc : List Bool → List Bool := id
  have hre : ComputableInPolyTime enc enc (fun w ↦ encodeBinaryNatList (decodeBinaryNatList w)) :=
    computableInPolyTime_decodeBinaryNatList.comp computableInPolyTime_encodeBinaryNatList_raw
  have hlen := computableInPolyTime_length enc
  have hlenEq := (hlen.prodMk (hre.comp hlen)).comp computableInPolyTime_eq_unary
  have hfst := computableInPolyTime_fst enc unaryUnit
  have hsnd := computableInPolyTime_snd enc unaryUnit
  have hgetEq : ComputableInPolyTime enc encodeBool
      (fun w ↦ (List.range w.length).all fun j ↦
        w.getD j false == (encodeBinaryNatList (decodeBinaryNatList w)).getD j false) :=
    hlen.forall_lt (((hfst.prodMk hsnd).comp computableInPolyTime_list_getD).beq_bool
      (((hfst.comp hre).prodMk hsnd).comp computableInPolyTime_list_getD))
  refine inP_iff.mpr ⟨_, fun w ↦ ?_, hlenEq.and hgetEq⟩
  have hiff : w = encodeBinaryNatList (decodeBinaryNatList w) ↔
      (decide (w.length = (encodeBinaryNatList (decodeBinaryNatList w)).length) &&
        (List.range w.length).all fun j ↦
          w.getD j false == (encodeBinaryNatList (decodeBinaryNatList w)).getD j false) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨fun heq ↦ by rw [← heq]; exact ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨hlen', hget⟩ ↦
      List.ext_getElem hlen' fun j hj1 hj2 ↦ ?_⟩
    simpa [List.getD_eq_getElem?_getD, hj1, hj2] using hget j hj1
  dsimp only [Function.comp_def, enc, id_eq]; rw [← hiff]
  exact ⟨fun ⟨ds, hds⟩ ↦ by rw [← hds, decodeBinaryNatList_encodeBinaryNatList],
    fun heq ↦ ⟨decodeBinaryNatList w, heq.symm⟩⟩

end Computability
