module

public import PaperLib.Computability.Complexity.SharpP

import Mathlib.Tactic.FinCases

/-!
# Oracle Multi-Stack Machine Simulation, Sequential Composition, and Pairing

Constructs core polynomial-time oracle multi-stack Turing machine (`Turing.OracleFinTM2`)
simulation and combination primitives under standard Lean axioms:

1. **Stack-lifting, reversible transfer, draining, duplication, and same-oracle phase simulation**:
   internal multi-stack statement lifters (`oracleLiftStmt`, `oracleLiftCfg`), single- and
   order-preserving two-step stack movers (`oracleMoveStmt`, `transfer_two_step`), stack drainers
   (`oracleDrainStmt`), stack duplicators (`oracleDupStmt`), and the uniform six-stage oracle
   submachine simulator (`run_sameOraclePhase`) preserving oracle-charged cost envelopes, together
   with private machine-level composition (`OracleTM2ComputableInPolyTime.comp`) and pairing
   (`OracleTM2ComputableInPolyTime.prodMk`).
2. **Closure of `ComputableInPolyTimeWithOracle`**:
   - `Computability.ComputableInPolyTimeWithOracle.comp`: sequential composition of two oracle
     computations sharing an oracle.
   - `Computability.ComputableInPolyTimeWithOracle.prodMk`: Cartesian pairing of two oracle
     computations sharing an oracle into `Computability.encodeProdList`.

## Main declarations

- `Computability.ComputableInPolyTimeWithOracle.comp`
- `Computability.ComputableInPolyTimeWithOracle.prodMk`

## References

* Anastasios Kyrillidis, Anshumali Shrivastava, Moshe Y. Vardi, Zhiwei Zhang, *FourierSAT: A
  Fourier Expansion-Based Algebraic Framework for Solving Hybrid Boolean Constraints*,
  arXiv:1912.01032 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace Turing

open Computability StateTransition

/-! ### Private Multi-Stack and Oracle Execution Primitives -/

private noncomputable def sampleOptO (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

private lemma sampleOptO_isSome {α : Type} (x : α) : (sampleOptO α).isSome := by
  classical simp [sampleOptO, show Nonempty α from ⟨x⟩]

private lemma cfg_ext_o {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterate_bind_none_o {α : Type*} (f : α → Option α) (t : ℕ) :
    (flip bind f)^[t] none = none := by
  induction t with | zero => rfl | succ _ ih => rw [Function.iterate_succ_apply]; exact ih

private lemma oracleRun_step_o (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) {c c' : tm.Cfg} {cost : ℕ}
    (h : tm.step orc c = some (c', cost)) :
    (flip bind (tm.stepCfg orc))^[1] (some c) = some c' := by
  rw [Function.iterate_one]
  change Option.bind (some c) (tm.stepCfg orc) = some c'
  rw [Option.bind_some, OracleFinTM2.stepCfg_def, h, Option.map_some]

private lemma oracleRun_trans_o (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) {c₁ c₂ c₃ : tm.Cfg} {s₁ s₂ : ℕ}
    (h₁ : (flip bind (tm.stepCfg orc))^[s₁] (some c₁) = some c₂)
    (h₂ : (flip bind (tm.stepCfg orc))^[s₂] (some c₂) = some c₃) :
    (flip bind (tm.stepCfg orc))^[s₂ + s₁] (some c₁) = some c₃ ∧
      tm.runCost orc (s₂ + s₁) c₁ = tm.runCost orc s₁ c₁ + tm.runCost orc s₂ c₂ := by
  refine ⟨by rw [Function.iterate_add_apply, h₁, h₂], ?_⟩
  induction s₁ generalizing c₁ with
  | zero => obtain rfl := Option.some.inj h₁; simp
  | succ s₁ ih =>
    rcases hs : tm.step orc c₁ with _ | ⟨c₁', cost⟩
    · rw [Function.iterate_succ_apply] at h₁
      change (flip bind (tm.stepCfg orc))^[s₁] (tm.stepCfg orc c₁) = some c₂ at h₁
      rw [show tm.stepCfg orc c₁ = none by simp [OracleFinTM2.stepCfg_def, hs],
        iterate_bind_none_o] at h₁
      cases h₁
    · rw [Function.iterate_succ_apply] at h₁
      change (flip bind (tm.stepCfg orc))^[s₁] (tm.stepCfg orc c₁) = some c₂ at h₁
      rw [show tm.stepCfg orc c₁ = some c₁' by simp [OracleFinTM2.stepCfg_def, hs]] at h₁
      have ih' := ih h₁
      rw [show s₂ + (s₁ + 1) = (s₂ + s₁) + 1 by omega, OracleFinTM2.runCost_step_some _ _ _ hs,
        OracleFinTM2.runCost_step_some _ _ _ hs, ih']; omega

private lemma exists_oracleRun_step (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    {c c' c'' : tm.Cfg} {cost sBd cBd : ℕ}
    (hst : tm.step orc c = some (c', cost))
    (hrest : ∃ s ≤ sBd, (flip bind (tm.stepCfg orc))^[s] (some c') = some c'' ∧
      tm.runCost orc s c' ≤ cBd) :
    ∃ s ≤ sBd + 1, (flip bind (tm.stepCfg orc))^[s] (some c) = some c'' ∧
      tm.runCost orc s c ≤ cBd + cost := by
  rcases hrest with ⟨s, hs, hit, hco⟩
  have htr := oracleRun_trans_o tm orc (oracleRun_step_o tm orc hst) hit
  exact ⟨s + 1, by omega, htr.1, by
    rw [htr.2, OracleFinTM2.runCost_step_some _ _ _ hst, OracleFinTM2.runCost_zero, add_zero]
    omega⟩

private lemma exists_oracleRun_trans (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    {c₁ c₂ c₃ : tm.Cfg} {s₁ s₂ b₁ b₂ : ℕ}
    (h₁ : ∃ s ≤ s₁,
      (flip bind (tm.stepCfg orc))^[s] (some c₁) = some c₂ ∧ tm.runCost orc s c₁ ≤ b₁)
    (h₂ : ∃ s ≤ s₂,
      (flip bind (tm.stepCfg orc))^[s] (some c₂) = some c₃ ∧ tm.runCost orc s c₂ ≤ b₂) :
    ∃ s ≤ s₁ + s₂, (flip bind (tm.stepCfg orc))^[s] (some c₁) = some c₃ ∧
      tm.runCost orc s c₁ ≤ b₁ + b₂ := by
  rcases h₁ with ⟨sa, hsa, hia, hca⟩; rcases h₂ with ⟨sb, hsb, hib, hcb⟩
  have htr := oracleRun_trans_o tm orc hia hib
  exact ⟨sb + sa, by omega, htr.1, by rw [htr.2]; omega⟩

private lemma oracleRun_chain3 (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    {c₀ c₁ c₂ c₃ : tm.Cfg} {b₁ b₂ b₃ : ℕ}
    (h₁ : ∃ s, (flip bind (tm.stepCfg orc))^[s] (some c₀) = some c₁ ∧ tm.runCost orc s c₀ ≤ b₁)
    (h₂ : ∃ s, (flip bind (tm.stepCfg orc))^[s] (some c₁) = some c₂ ∧ tm.runCost orc s c₁ ≤ b₂)
    (h₃ : ∃ s, (flip bind (tm.stepCfg orc))^[s] (some c₂) = some c₃ ∧ tm.runCost orc s c₂ ≤ b₃) :
    ∃ s, (flip bind (tm.stepCfg orc))^[s] (some c₀) = some c₃ ∧
      tm.runCost orc s c₀ ≤ b₁ + b₂ + b₃ := by
  rcases h₁ with ⟨_, i₁, c1⟩; rcases h₂ with ⟨_, i₂, c2⟩; rcases h₃ with ⟨_, i₃, c3⟩
  have a := oracleRun_trans_o tm orc i₁ i₂; have b := oracleRun_trans_o tm orc a.1 i₃
  exact ⟨_, b.1, by rw [b.2, a.2]; omega⟩

private lemma oracle_length_step_stk_le (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    {c c' : tm.Cfg} {cost : ℕ} (h : tm.step orc c = some (c', cost)) (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + cost * max tm.stepPushBound 1 := by
  let _ := tm.kDecidableEq; let _ := tm.ΛFin
  rcases c with ⟨_ | lbl, v, S⟩
  · simp [OracleFinTM2.step_def] at h
  · simp only [OracleFinTM2.step_def] at h
    rcases hm : tm.m lbl with stmt | next <;> rw [hm] at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
    · rcases h with ⟨rfl, rfl⟩
      have hpush := TM2.Stmt.length_stepAux_stk_le stmt v S k
      have hbd : stmt.pushBound ≤ tm.stepPushBound := by
        have hle := Finset.le_sup (f := fun l' ↦
          match tm.m l' with | .inl s => s.pushBound | .inr _ => 0) (Finset.mem_univ lbl)
        rw [hm] at hle; exact hle
      have hmax : tm.stepPushBound ≤ max tm.stepPushBound 1 := le_max_left _ _
      dsimp only; omega
    · rcases h with ⟨rfl, rfl⟩; dsimp only
      have hpos : 0 < max tm.stepPushBound 1 :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
      have hmul := Nat.le_mul_of_pos_right (1 + (orc (S tm.kQuery)).length) hpos
      by_cases hka : k = tm.kAns
      · subst hka; simp only [Function.update_self]; omega
      · rw [Function.update_of_ne hka]
        by_cases hkq : k = tm.kQuery
        · subst hkq; simp
        · rw [Function.update_of_ne hkq]; exact Nat.le_add_right _ _

private lemma oracle_step_cost_pos (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    {c c' : tm.Cfg} {cost : ℕ} (h : tm.step orc c = some (c', cost)) : 1 ≤ cost := by
  rcases c with ⟨_ | lbl, v, S⟩
  · simp [OracleFinTM2.step_def] at h
  · simp only [OracleFinTM2.step_def] at h
    rcases hm : tm.m lbl with stmt | next <;> rw [hm] at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at h <;> omega

private noncomputable def oracleOutputsInTimeOfExists
    (tm : OracleFinTM2) (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    (L : List (tm.Γ tm.k₀)) (L' : List (tm.Γ tm.k₁)) (t : ℕ)
    (c₀ c₁ : tm.Cfg)
    (hc₀ : c₀.l = some tm.main ∧ c₀.var = tm.initialState ∧ c₀.stk tm.k₀ = L ∧
      ∀ k, k ≠ tm.k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = tm.initialState ∧ c₁.stk tm.k₁ = L' ∧
      ∀ k, k ≠ tm.k₁ → c₁.stk k = [])
    (h : ∃ s, (flip bind (tm.stepCfg orc))^[s] (some c₀) = some c₁ ∧
      tm.runCost orc s c₀ ≤ t) :
    OracleTM2OutputsInTime tm orc L (some L') t := by
  let _ := tm.kDecidableEq
  have hinit : tm.initList L = c₀ := cfg_ext_o hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = tm.k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : tm.haltList L' = c₁ := cfg_ext_o hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = tm.k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨Classical.choose h, ?_, ?_⟩
  · change (flip bind (tm.stepCfg orc))^[Classical.choose h] (some (tm.initList L)) =
      some (tm.haltList L')
    rw [hinit, hhalt]; exact (Classical.choose_spec h).1
  · rw [hinit]; exact (Classical.choose_spec h).2

private lemma initList_stk_self (tm : OracleFinTM2) (s : List (tm.Γ tm.k₀)) :
    (tm.initList s).stk tm.k₀ = s := dite_eq_left_of_eq_true (eq_true rfl)

private lemma initList_stk_ne (tm : OracleFinTM2) (s : List (tm.Γ tm.k₀)) {k : tm.K}
    (hk : k ≠ tm.k₀) : (tm.initList s).stk k = [] := dite_eq_right_of_eq_false (eq_false hk)

private lemma haltList_stk_self (tm : OracleFinTM2) (s : List (tm.Γ tm.k₁)) :
    (tm.haltList s).stk tm.k₁ = s := dite_eq_left_of_eq_true (eq_true rfl)

private lemma haltList_stk_ne (tm : OracleFinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K}
    (hk : k ≠ tm.k₁) : (tm.haltList s).stk k = [] := dite_eq_right_of_eq_false (eq_false hk)

private def oracleLiftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q =>
    .push (injK k) (fun s ↦ f (getσ s)) (oracleLiftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o))
      (oracleLiftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o))
      (oracleLiftStmt injK injΛ onHalt getσ setσ q)
  | .load a q =>
    .load (fun s ↦ setσ s (a (getσ s))) (oracleLiftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (oracleLiftStmt injK injΛ onHalt getσ setσ q₁)
      (oracleLiftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

private def oracleLiftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

private lemma stepAux_oracleLiftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (oracleLiftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      oracleLiftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [oracleLiftStmt, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih =>
    simp only [oracleLiftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih =>
    simp only [oracleLiftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih =>
    simp only [oracleLiftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [oracleLiftStmt, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [oracleLiftStmt, TM2.stepAux, oracleLiftCfg, hget]
  | halt => cases onHalt <;> rfl

private def oracleMoveStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' γ : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → γ) (inv : γ → Γ' kDst)
    (getOpt : σ' → Option γ) (setOpt : σ' → Option γ → σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option γ) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun s o ↦ setOpt s (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ inv ((getOpt s).getD d))
          (.load (fun s ↦ setOpt s none) (.goto fun _ ↦ lLoop)))
        (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt))

private lemma exists_oracleMoveStmt (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) {γ : Type}
    (kSrc kDst : tm.K) (hne : kSrc ≠ kDst) (tr : tm.Γ kSrc → γ) (inv : γ → tm.Γ kDst)
    (getOpt : tm.σ → Option γ) (setOpt : tm.σ → Option γ → tm.σ)
    (vBase : tm.σ) (hvNone : getOpt vBase = none)
    (hget_some : ∀ x, getOpt (setOpt vBase (some x)) = some x)
    (hset_reset : ∀ x, setOpt (setOpt vBase (some x)) none = vBase)
    (hset_none : setOpt vBase none = vBase)
    (lLoop : tm.Λ) (onEmpty : Option tm.Λ) (dOpt : Option γ)
    (hdSrc : ∀ _ : tm.Γ kSrc, dOpt.isSome)
    (hdDst : ∀ _ : tm.Γ kDst, dOpt.isSome)
    (hm : tm.m lLoop = .inl (oracleMoveStmt kSrc kDst tr inv getOpt setOpt lLoop onEmpty dOpt))
    (S₀ : ∀ k, List (tm.Γ k)) (u : List (tm.Γ kSrc)) (acc : List (tm.Γ kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (tm.stepCfg orc))^[s]
          (some ⟨some lLoop, vBase, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, vBase,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map (inv ∘ tr)) ++ acc)⟩ ∧
      tm.runCost orc s
          ⟨some lLoop, vBase, Function.update (Function.update S₀ kSrc u) kDst acc⟩ ≤
        u.length + 1 := by
  let _ := tm.kDecidableEq
  have hstk_eq : ∀ (a : List (tm.Γ kSrc)) (b : List (tm.Γ kDst)) (k : tm.K),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil => cases acc with
      | nil =>
        have hst : tm.step orc ⟨some lLoop, vBase, Function.update (Function.update S₀ kSrc [])
            kDst []⟩ = some (⟨onEmpty, vBase, Function.update (Function.update S₀ kSrc [])
              kDst []⟩, 1) := by
          simp only [OracleFinTM2.step_def, hm, oracleMoveStmt, hd]; cases onEmpty <;> rfl
        exact ⟨1, le_rfl, oracleRun_step_o tm orc hst, by simp [hst]⟩
      | cons y _ => have h := hdDst y; rw [hd] at h; cases h
    | cons x _ => have h := hdSrc x; rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      have hksrc : Function.update (Function.update S₀ kSrc []) kDst acc kSrc = [] := by
        rw [Function.update_of_ne hne, Function.update_self]
      have hst : tm.step orc ⟨some lLoop, vBase, Function.update (Function.update S₀ kSrc [])
          kDst acc⟩ = some (⟨onEmpty, vBase, Function.update (Function.update S₀ kSrc [])
            kDst acc⟩, 1) := by
        simp only [OracleFinTM2.step_def, hm, oracleMoveStmt, hd]; dsimp only [TM2.stepAux]
        rw [hksrc]
        simp only [List.head?_nil, Option.map_none, hset_none, hvNone, Option.isSome_none,
          Bool.cond_false]
        cases onEmpty <;> exact congrArg (fun c ↦ some (c, 1)) (cfg_ext_o rfl rfl (hstk_eq [] acc))
      exact ⟨1, le_rfl, oracleRun_step_o tm orc hst, by simp [hst]⟩
    | cons x xs ih =>
      have hksrc : Function.update (Function.update S₀ kSrc (x :: xs)) kDst acc kSrc = x :: xs := by
        rw [Function.update_of_ne hne, Function.update_self]
      have hst : tm.step orc ⟨some lLoop, vBase, Function.update (Function.update S₀ kSrc
          (x :: xs)) kDst acc⟩ = some (⟨some lLoop, vBase, Function.update (Function.update S₀
            kSrc xs) kDst (inv (tr x) :: acc)⟩, 1) := by
        simp only [OracleFinTM2.step_def, hm, oracleMoveStmt, hd]; dsimp only [TM2.stepAux]
        rw [hksrc]
        simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
          Option.getD_some, hset_reset]
        refine congrArg (fun c ↦ some (c, 1)) (cfg_ext_o rfl rfl fun k ↦ ?_)
        dsimp only
        by_cases hk : k = kDst
        · subst hk; rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
            Function.update_self]
        · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
            Function.update_of_ne hk]; rfl
      rw [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
        List.map_cons, List.map_nil, List.singleton_append]
      exact exists_oracleRun_step tm orc hst (ih (inv (tr x) :: acc))

private def oracleDupStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' γ : Type}
    (kSrc kDst₁ kDst₂ : K') (hSrc : Γ' kSrc → γ) (h₁ : γ → Γ' kDst₁) (h₂ : γ → Γ' kDst₂)
    (getOpt : σ' → Option γ) (setOpt : σ' → Option γ → σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option γ) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun s o ↦ setOpt s (o.map hSrc))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst₁ (fun s ↦ h₁ ((getOpt s).getD d))
          (.push kDst₂ (fun s ↦ h₂ ((getOpt s).getD d))
            (.load (fun s ↦ setOpt s none) (.goto fun _ ↦ lLoop))))
        (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt))

private lemma exists_oracleDupStmt (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) {γ : Type}
    (kSrc kDst₁ kDst₂ : tm.K) (hne₁ : kSrc ≠ kDst₁) (hne₂ : kSrc ≠ kDst₂) (hne₁₂ : kDst₁ ≠ kDst₂)
    (hSrc : tm.Γ kSrc → γ) (h₁ : γ → tm.Γ kDst₁) (h₂ : γ → tm.Γ kDst₂)
    (getOpt : tm.σ → Option γ) (setOpt : tm.σ → Option γ → tm.σ)
    (vBase : tm.σ) (hvNone : getOpt vBase = none)
    (hget_some : ∀ x, getOpt (setOpt vBase (some x)) = some x)
    (hset_reset : ∀ x, setOpt (setOpt vBase (some x)) none = vBase)
    (hset_none : setOpt vBase none = vBase)
    (lLoop : tm.Λ) (onEmpty : Option tm.Λ) (dOpt : Option γ)
    (hdSrc : ∀ _ : tm.Γ kSrc, dOpt.isSome)
    (hm : tm.m lLoop = .inl
      (oracleDupStmt kSrc kDst₁ kDst₂ hSrc h₁ h₂ getOpt setOpt lLoop onEmpty dOpt))
    (S₀ : ∀ k, List (tm.Γ k)) (u : List (tm.Γ kSrc)) (r₁ : List (tm.Γ kDst₁))
    (r₂ : List (tm.Γ kDst₂)) :
    ∃ s ≤ u.length + 1,
      (flip bind (tm.stepCfg orc))^[s]
          (some ⟨some lLoop, vBase,
            Function.update (Function.update (Function.update S₀ kSrc u) kDst₁ r₁) kDst₂ r₂⟩) =
        some ⟨onEmpty, vBase,
          Function.update (Function.update (Function.update S₀ kSrc []) kDst₁
            (u.reverse.map (h₁ ∘ hSrc) ++ r₁)) kDst₂ (u.reverse.map (h₂ ∘ hSrc) ++ r₂)⟩ ∧
      tm.runCost orc s ⟨some lLoop, vBase, Function.update (Function.update
        (Function.update S₀ kSrc u) kDst₁ r₁) kDst₂ r₂⟩ ≤ u.length + 1 := by
  let _ := tm.kDecidableEq
  have hstk_eq : ∀ (a : List (tm.Γ kSrc)) (b₁ : List (tm.Γ kDst₁)) (b₂ : List (tm.Γ kDst₂))
      (k : tm.K), Function.update (Function.update (Function.update (Function.update S₀ kSrc a)
        kDst₁ b₁) kDst₂ b₂) kSrc a.tail k =
      Function.update (Function.update (Function.update S₀ kSrc a.tail) kDst₁ b₁) kDst₂ b₂ k :=
    fun a b₁ b₂ k ↦ by
      by_cases hk : k = kSrc; · subst hk; simp [hne₁, hne₂]
      · by_cases hk1 : k = kDst₁; · subst hk1; simp [hk, hne₁₂]
        · by_cases hk2 : k = kDst₂ <;> [ (subst hk2; simp [hk]); simp [hk, hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      have hst : tm.step orc ⟨some lLoop, vBase, Function.update (Function.update
          (Function.update S₀ kSrc []) kDst₁ r₁) kDst₂ r₂⟩ = some (⟨onEmpty, vBase,
            Function.update (Function.update (Function.update S₀ kSrc []) kDst₁ r₁)
              kDst₂ r₂⟩, 1) := by
        simp only [OracleFinTM2.step_def, hm, oracleDupStmt, hd]; cases onEmpty <;> rfl
      exact ⟨1, le_rfl, oracleRun_step_o tm orc hst, by simp [hst]⟩
    | cons x _ => have h := hdSrc x; rw [hd] at h; cases h
  · induction u generalizing r₁ r₂ with
    | nil =>
      have hksrc : Function.update (Function.update (Function.update S₀ kSrc []) kDst₁ r₁)
          kDst₂ r₂ kSrc = [] := by
        rw [Function.update_of_ne hne₂, Function.update_of_ne hne₁, Function.update_self]
      have hst : tm.step orc ⟨some lLoop, vBase, Function.update (Function.update
          (Function.update S₀ kSrc []) kDst₁ r₁) kDst₂ r₂⟩ = some (⟨onEmpty, vBase,
            Function.update (Function.update (Function.update S₀ kSrc []) kDst₁ r₁)
              kDst₂ r₂⟩, 1) := by
        simp only [OracleFinTM2.step_def, hm, oracleDupStmt, hd]; dsimp only [TM2.stepAux]
        rw [hksrc]
        simp only [List.head?_nil, Option.map_none, hset_none, hvNone, Option.isSome_none,
          Bool.cond_false]
        cases onEmpty <;>
          exact congrArg (fun c ↦ some (c, 1)) (cfg_ext_o rfl rfl (hstk_eq [] r₁ r₂))
      exact ⟨1, le_rfl, oracleRun_step_o tm orc hst, by simp [hst]⟩
    | cons x xs ih =>
      have hksrc : Function.update (Function.update (Function.update S₀ kSrc (x :: xs)) kDst₁ r₁)
          kDst₂ r₂ kSrc = x :: xs := by
        rw [Function.update_of_ne hne₂, Function.update_of_ne hne₁, Function.update_self]
      have hkd1 : Function.update (Function.update (Function.update (Function.update S₀ kSrc
          (x :: xs)) kDst₁ r₁) kDst₂ r₂) kSrc xs kDst₁ = r₁ := by
        rw [Function.update_of_ne hne₁.symm, Function.update_of_ne hne₁₂, Function.update_self]
      have hkd2 : Function.update (Function.update (Function.update (Function.update
          (Function.update S₀ kSrc (x :: xs)) kDst₁ r₁) kDst₂ r₂) kSrc xs)
          kDst₁ (h₁ (hSrc x) :: r₁) kDst₂ = r₂ := by
        rw [Function.update_of_ne hne₁₂.symm, Function.update_of_ne hne₂.symm, Function.update_self]
      have hst : tm.step orc ⟨some lLoop, vBase, Function.update (Function.update
          (Function.update S₀ kSrc (x :: xs)) kDst₁ r₁) kDst₂ r₂⟩ = some (⟨some lLoop, vBase,
            Function.update (Function.update (Function.update S₀ kSrc xs) kDst₁
              (h₁ (hSrc x) :: r₁)) kDst₂ (h₂ (hSrc x) :: r₂)⟩, 1) := by
        simp only [OracleFinTM2.step_def, hm, oracleDupStmt, hd]; dsimp only [TM2.stepAux]
        rw [hksrc]
        simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
          Option.getD_some, List.tail_cons, hkd1, hkd2, hset_reset]
        refine congrArg (fun c ↦ some (c, 1)) (cfg_ext_o rfl rfl fun k ↦ ?_); dsimp only
        by_cases hk2 : k = kDst₂; · subst hk2; simp
        · by_cases hk1 : k = kDst₁; · subst hk1; simp [hk2]
          · by_cases hk0 : k = kSrc <;> [ (subst hk0; simp [hk1, hk2]); simp [hk0, hk1, hk2] ]
      rw [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc, List.map_cons,
        List.map_nil, List.singleton_append, List.map_append, List.append_assoc, List.map_cons,
        List.map_nil, List.singleton_append]
      exact exists_oracleRun_step tm orc hst (ih (h₁ (hSrc x) :: r₁) (h₂ (hSrc x) :: r₂))

private def oracleDrainStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' γ : Type}
    (k : K') (dOpt : Option γ) (getOpt : σ' → Option γ) (setOpt : σ' → Option γ → σ')
    (lLoop : Λ') (onEmpty : Option Λ') : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop k (fun s o ↦ setOpt s (o.map fun _ ↦ d))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.load (fun s ↦ setOpt s none) (.goto fun _ ↦ lLoop))
        (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt))

private lemma exists_oracleDrainStmt (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) {γ : Type}
    (k : tm.K) (dOpt : Option γ) (getOpt : tm.σ → Option γ) (setOpt : tm.σ → Option γ → tm.σ)
    (vBase : tm.σ) (hvNone : getOpt vBase = none)
    (hdOpt : ∀ _ : tm.Γ k, dOpt.isSome)
    (hget_some : ∀ d, getOpt (setOpt vBase (some d)) = some d)
    (hset_reset : ∀ d, setOpt (setOpt vBase (some d)) none = vBase)
    (hset_none : setOpt vBase none = vBase)
    (lLoop : tm.Λ) (onEmpty : Option tm.Λ)
    (hm : tm.m lLoop = .inl (oracleDrainStmt k dOpt getOpt setOpt lLoop onEmpty))
    (S₀ : ∀ j, List (tm.Γ j)) (u : List (tm.Γ k)) :
    ∃ s ≤ u.length + 1,
      (flip bind (tm.stepCfg orc))^[s] (some ⟨some lLoop, vBase, Function.update S₀ k u⟩) =
        some ⟨onEmpty, vBase, Function.update S₀ k []⟩ ∧
      tm.runCost orc s ⟨some lLoop, vBase, Function.update S₀ k u⟩ ≤ u.length + 1 := by
  let _ := tm.kDecidableEq
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      have hst : tm.step orc ⟨some lLoop, vBase, Function.update S₀ k []⟩ =
          some (⟨onEmpty, vBase, Function.update S₀ k []⟩, 1) := by
        simp only [OracleFinTM2.step_def, hm, oracleDrainStmt, hd]; cases onEmpty <;> rfl
      exact ⟨1, le_rfl, oracleRun_step_o tm orc hst, by simp [hst]⟩
    | cons x _ => have h := hdOpt x; rw [hd] at h; cases h
  · induction u with
    | nil =>
      have hst : tm.step orc ⟨some lLoop, vBase, Function.update S₀ k []⟩ =
          some (⟨onEmpty, vBase, Function.update S₀ k []⟩, 1) := by
        simp only [OracleFinTM2.step_def, hm, oracleDrainStmt, hd]; dsimp only [TM2.stepAux]
        simp only [Function.update_self, List.head?_nil, Option.map_none, hset_none, hvNone,
          Option.isSome_none, Bool.cond_false, List.tail_nil, Function.update_idem]
        cases onEmpty <;> rfl
      exact ⟨1, le_rfl, oracleRun_step_o tm orc hst, by simp [hst]⟩
    | cons x xs ih =>
      have hst : tm.step orc ⟨some lLoop, vBase, Function.update S₀ k (x :: xs)⟩ =
          some (⟨some lLoop, vBase, Function.update S₀ k xs⟩, 1) := by
        simp only [OracleFinTM2.step_def, hm, oracleDrainStmt, hd]; dsimp only [TM2.stepAux]
        simp only [Function.update_self, List.head?_cons, Option.map_some, hget_some,
          Option.isSome_some, Bool.cond_true, hset_reset, List.tail_cons, Function.update_idem]
      rw [List.length_cons]; exact exists_oracleRun_step tm orc hst ih

private lemma transfer_two_step (tm : OracleFinTM2)
    (orc : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) {γ : Type}
    (kSrc kMid kDst : tm.K) (hSM : kSrc ≠ kMid) (hMD : kMid ≠ kDst) (_hSD : kSrc ≠ kDst)
    (tr₁ : tm.Γ kSrc → γ) (inv₁ : γ → tm.Γ kMid)
    (tr₂ : tm.Γ kMid → γ) (inv₂ : γ → tm.Γ kDst)
    (getOpt : tm.σ → Option γ) (setOpt : tm.σ → Option γ → tm.σ)
    (vBase : tm.σ) (hvNone : getOpt vBase = none)
    (hget_some : ∀ x, getOpt (setOpt vBase (some x)) = some x)
    (hset_reset : ∀ x, setOpt (setOpt vBase (some x)) none = vBase)
    (hset_none : setOpt vBase none = vBase)
    (l₁ l₂ : tm.Λ) (onDone : Option tm.Λ) (dOpt : Option γ)
    (hdSrc : ∀ _ : tm.Γ kSrc, dOpt.isSome)
    (hdMid : ∀ _ : tm.Γ kMid, dOpt.isSome)
    (hdDst : ∀ _ : tm.Γ kDst, dOpt.isSome)
    (hm₁ : tm.m l₁ = .inl (oracleMoveStmt kSrc kMid tr₁ inv₁ getOpt setOpt l₁ (some l₂) dOpt))
    (hm₂ : tm.m l₂ = .inl (oracleMoveStmt kMid kDst tr₂ inv₂ getOpt setOpt l₂ onDone dOpt))
    (S₀ : ∀ k, List (tm.Γ k)) (hMidEmpty : S₀ kMid = []) (hDstEmpty : S₀ kDst = [])
    (u : List (tm.Γ kSrc)) :
    ∃ s ≤ 2 * u.length + 2,
      (flip bind (tm.stepCfg orc))^[s] (some ⟨some l₁, vBase, Function.update S₀ kSrc u⟩) =
        some ⟨onDone, vBase,
          Function.update (Function.update S₀ kSrc []) kDst
            (u.map (inv₂ ∘ tr₂ ∘ inv₁ ∘ tr₁))⟩ ∧
      tm.runCost orc s ⟨some l₁, vBase, Function.update S₀ kSrc u⟩ ≤ 2 * u.length + 2 := by
  have hinit : Function.update S₀ kSrc u =
      Function.update (Function.update S₀ kSrc u) kMid [] := by
    funext k; by_cases hk : k = kMid
    · subst hk; rw [Function.update_self, Function.update_of_ne hSM.symm, hMidEmpty]
    · rw [Function.update_of_ne hk]
  have hp1 := exists_oracleMoveStmt tm orc kSrc kMid hSM tr₁ inv₁ getOpt setOpt vBase hvNone
    hget_some hset_reset hset_none l₁ (some l₂) dOpt hdSrc hdMid hm₁ S₀ u []
  rw [← hinit, List.append_nil] at hp1
  have hmid : Function.update (Function.update S₀ kSrc []) kMid (u.reverse.map (inv₁ ∘ tr₁)) =
      Function.update (Function.update (Function.update S₀ kSrc []) kMid
        (u.reverse.map (inv₁ ∘ tr₁))) kDst [] := by
    funext k; by_cases hk : k = kDst
    · subst hk
      rw [Function.update_self, Function.update_of_ne hMD.symm]
      by_cases hk2 : k = kSrc
      · subst hk2; simp
      · rw [Function.update_of_ne hk2, hDstEmpty]
    · rw [Function.update_of_ne hk]
  rw [hmid] at hp1
  have hp2 := exists_oracleMoveStmt tm orc kMid kDst hMD tr₂ inv₂ getOpt setOpt vBase hvNone
    hget_some hset_reset hset_none l₂ onDone dOpt hdMid hdDst hm₂
    (Function.update S₀ kSrc []) (u.reverse.map (inv₁ ∘ tr₁)) []
  have hrevmap : (u.reverse.map (inv₁ ∘ tr₁)).reverse.map (inv₂ ∘ tr₂) =
      u.map (inv₂ ∘ tr₂ ∘ inv₁ ∘ tr₁) := by
    simp only [List.map_reverse, List.reverse_reverse, List.map_map]; rfl
  rw [List.append_nil, hrevmap, List.length_map, List.length_reverse] at hp2
  have hclear : Function.update (Function.update (Function.update S₀ kSrc []) kMid []) kDst
      (u.map (inv₂ ∘ tr₂ ∘ inv₁ ∘ tr₁)) =
      Function.update (Function.update S₀ kSrc []) kDst
        (u.map (inv₂ ∘ tr₂ ∘ inv₁ ∘ tr₁)) := by
    funext k; by_cases hk : k = kDst
    · subst hk; simp
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      by_cases hk2 : k = kMid
      · subst hk2; rw [Function.update_self, Function.update_of_ne hSM.symm, hMidEmpty]
      · rw [Function.update_of_ne hk2]
  have hfin := exists_oracleRun_trans tm orc hp1 hp2
  rw [hclear] at hfin
  rcases hfin with ⟨s, hs, hit, hco⟩
  exact ⟨s, by omega, hit, by omega⟩

/-! ### Uniform Same-Oracle Phase Simulation (`run_sameOraclePhase`) -/

private noncomputable def sameOracleStageStmt
    {K₀ K' Λ₀ Λ' σ₀ σ' : Type} (Γ' : K' → Type) (injK : K₀ → K')
    (kQ₀ kA₀ : K₀) (kQHost kAHost scrQ scrA : K') {γQ γA : Type}
    (trQ₀ : Γ' (injK kQ₀) → γQ) (toSQ : γQ → Γ' scrQ)
    (trSQ : Γ' scrQ → γQ) (toHQ : γQ → Γ' kQHost)
    (trA : Γ' kAHost → γA) (toSA : γA → Γ' scrA)
    (trSA : Γ' scrA → γA) (toA₀ : γA → Γ' (injK kA₀))
    (injΛ : Λ₀ × Fin 6 → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ₀) (setσ : σ' → σ₀ → σ')
    (getOptQ : σ' → Option γQ) (setOptQ : σ' → Option γQ → σ')
    (getOptA : σ' → Option γA) (setOptA : σ' → Option γA → σ')
    (dQ : Option γQ) (dA : Option γA)
    (m₀ : Λ₀ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ₀ σ₀ ⊕ Λ₀) :
    Λ₀ × Fin 6 → TM2.Stmt Γ' Λ' σ' ⊕ Λ'
  | (l, 0) =>
    match m₀ l with
    | .inl stmt =>
      .inl (oracleLiftStmt injK (fun l' ↦ injΛ (l', 0)) onHalt getσ setσ stmt)
    | .inr _ =>
      .inl (oracleMoveStmt (injK kQ₀) scrQ trQ₀ toSQ getOptQ setOptQ
        (injΛ (l, 0)) (some (injΛ (l, 1))) dQ)
  | (l, 1) =>
    .inl (oracleMoveStmt scrQ kQHost trSQ toHQ getOptQ setOptQ
      (injΛ (l, 1)) (some (injΛ (l, 2))) dQ)
  | (l, 2) => .inr (injΛ (l, 3))
  | (l, 3) =>
    .inl (oracleDrainStmt (injK kA₀) dA getOptA setOptA (injΛ (l, 3)) (some (injΛ (l, 4))))
  | (l, 4) =>
    .inl (oracleMoveStmt kAHost scrA trA toSA getOptA setOptA
      (injΛ (l, 4)) (some (injΛ (l, 5))) dA)
  | (l, 5) =>
    let next := match m₀ l with | .inr n => n | .inl _ => l
    .inl (oracleMoveStmt scrA (injK kA₀) trSA toA₀ getOptA setOptA
      (injΛ (l, 5)) (some (injΛ (next, 0))) dA)

private abbrev mkSubOracleTM2 {K₀ K' Λ₀ σ₀ : Type} [DecidableEq K₀] [Fintype K₀] [Fintype Λ₀]
    [Fintype σ₀] {Γ' : K' → Type} (injK : K₀ → K') (k₀₀ k₁₀ kQ₀ kA₀ : K₀)
    (main₀ : Λ₀) (vInit₀ : σ₀) (inst₀ : Fintype (Γ' (injK k₀₀)))
    (instQ : Fintype (Γ' (injK kQ₀))) (instA : Fintype (Γ' (injK kA₀)))
    (m₀ : Λ₀ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ₀ σ₀ ⊕ Λ₀) : OracleFinTM2 :=
  { K := K₀, k₀ := k₀₀, k₁ := k₁₀, kQuery := kQ₀, kAns := kA₀,
    Γ := fun k ↦ Γ' (injK k), Λ := Λ₀, main := main₀, σ := σ₀,
    initialState := vInit₀, Γk₀Fin := inst₀, ΓkQueryFin := instQ, ΓkAnsFin := instA, m := m₀ }

private lemma run_sameOraclePhase
    {K₀ Λ₀ σ₀ : Type} [DecidableEq K₀] [Fintype K₀] [Fintype Λ₀] [Fintype σ₀]
    (host : OracleFinTM2) (injK : K₀ → host.K)
    (k₀₀ k₁₀ kQ₀ kA₀ : K₀) (main₀ : Λ₀) (vInit₀ : σ₀)
    (inst₀ : Fintype (host.Γ (injK k₀₀))) (instQ : Fintype (host.Γ (injK kQ₀)))
    (instA : Fintype (host.Γ (injK kA₀)))
    (m₀ : Λ₀ → TM2.Stmt (fun k ↦ host.Γ (injK k)) Λ₀ σ₀ ⊕ Λ₀)
    {γQ γA : Type} (scrQ scrA : host.K)
    (trQ₀ : host.Γ (injK kQ₀) → γQ) (toSQ : γQ → host.Γ scrQ)
    (trSQ : host.Γ scrQ → γQ) (toHQ : γQ → host.Γ host.kQuery)
    (trA : host.Γ host.kAns → γA) (toSA : γA → host.Γ scrA)
    (trSA : host.Γ scrA → γA) (toA₀ : γA → host.Γ (injK kA₀))
    (hQid : ∀ x, toHQ (trSQ (toSQ (trQ₀ x))) = toHQ (trQ₀ x))
    (hAid : ∀ y, toA₀ (trSA (toSA (trA y))) = toA₀ (trA y))
    (orcHost : List (host.Γ host.kQuery) → List (host.Γ host.kAns))
    (orc₀ : List (host.Γ (injK kQ₀)) → List (host.Γ (injK kA₀)))
    (horc : ∀ q, orc₀ q = (orcHost (q.map (toHQ ∘ trQ₀))).map (toA₀ ∘ trA))
    (injΛ : Λ₀ × Fin 6 → host.Λ) (onHalt : Option host.Λ)
    (getσ : host.σ → σ₀) (setσ : host.σ → σ₀ → host.σ)
    (getOptQ : host.σ → Option γQ) (setOptQ : host.σ → Option γQ → host.σ)
    (getOptA : host.σ → Option γA) (setOptA : host.σ → Option γA → host.σ)
    (mkσ : σ₀ → host.σ)
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (hgetOptQ_none : ∀ v, getOptQ (mkσ v) = none)
    (hgetOptQ_some : ∀ v x, getOptQ (setOptQ (mkσ v) (some x)) = some x)
    (hsetOptQ_reset : ∀ v x, setOptQ (setOptQ (mkσ v) (some x)) none = mkσ v)
    (hsetOptQ_none : ∀ v, setOptQ (mkσ v) none = mkσ v)
    (hgetOptA_none : ∀ v, getOptA (mkσ v) = none)
    (hgetOptA_some : ∀ v x, getOptA (setOptA (mkσ v) (some x)) = some x)
    (hsetOptA_reset : ∀ v x, setOptA (setOptA (mkσ v) (some x)) none = mkσ v)
    (hsetOptA_none : ∀ v, setOptA (mkσ v) none = mkσ v)
    (mkStk : (∀ k, List (host.Γ (injK k))) → ∀ k', List (host.Γ k'))
    (hStk_inj : ∀ S k, mkStk S (injK k) = S k)
    (hStk_Q : ∀ S, mkStk S host.kQuery = []) (hStk_A : ∀ S, mkStk S host.kAns = [])
    (hStk_SQ : ∀ S, mkStk S scrQ = []) (hStk_SA : ∀ S, mkStk S scrA = [])
    (hStk_upd : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (hDisjQ : ∀ k, injK k ≠ host.kQuery) (hDisjA : ∀ k, injK k ≠ host.kAns)
    (hDisjSQ : ∀ k, injK k ≠ scrQ) (hDisjSA : ∀ k, injK k ≠ scrA)
    (hQSQ : host.kQuery ≠ scrQ) (hASA : host.kAns ≠ scrA)
    (dQ : Option γQ) (dA : Option γA)
    (hdQ_src : ∀ _ : host.Γ (injK kQ₀), dQ.isSome)
    (hdQ_sq : ∀ _ : host.Γ scrQ, dQ.isSome)
    (hdQ_hq : ∀ _ : host.Γ host.kQuery, dQ.isSome)
    (hdA_ha : ∀ _ : host.Γ host.kAns, dA.isSome)
    (hdA_sa : ∀ _ : host.Γ scrA, dA.isSome)
    (hdA_ans : ∀ _ : host.Γ (injK kA₀), dA.isSome)
    (hm_stage : ∀ l stage,
      host.m (injΛ (l, stage)) =
        sameOracleStageStmt host.Γ injK kQ₀ kA₀ host.kQuery host.kAns scrQ scrA trQ₀ toSQ
          trSQ toHQ trA toSA trSA toA₀ injΛ onHalt getσ setσ getOptQ setOptQ getOptA setOptA
          dQ dA m₀ (l, stage))
    (t B : ℕ) (c₁ c₂ : TM2.Cfg (fun k ↦ host.Γ (injK k)) Λ₀ σ₀)
    (hB : ∀ k, (c₁.stk k).length +
      (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA m₀).runCost orc₀ t
        c₁ * max (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA
          m₀).stepPushBound 1 ≤ B)
    (heq : (flip bind ((mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA
      m₀).stepCfg orc₀))^[t] (some c₁) = some c₂) :
    ∃ s', (flip bind (host.stepCfg orcHost))^[s']
        (some (oracleLiftCfg injK (fun l ↦ injΛ (l, 0)) onHalt mkσ mkStk c₁)) =
        some (oracleLiftCfg injK (fun l ↦ injΛ (l, 0)) onHalt mkσ mkStk c₂) ∧
      host.runCost orcHost s'
        (oracleLiftCfg injK (fun l ↦ injΛ (l, 0)) onHalt mkσ mkStk c₁) ≤
        (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA m₀).runCost orc₀ t
          c₁ * (3 * B + 10) := by
  let _ := host.kDecidableEq
  induction t generalizing B c₁ c₂ with
  | zero => obtain rfl := Option.some.inj heq; exact ⟨0, rfl, by simp⟩
  | succ t ih =>
    rcases c₁ with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at heq
      change (flip bind ((mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA
        m₀).stepCfg orc₀))^[t]
          ((mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA m₀).stepCfg orc₀
            ⟨none, v, S⟩) = some c₂ at heq
      rw [show (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA m₀).stepCfg
          orc₀ ⟨none, v, S⟩ = none by rfl, iterate_bind_none_o] at heq
      cases heq
    · rcases hs : (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA m₀).step
          orc₀ ⟨some l, v, S⟩ with _ | ⟨c₁', cost⟩
      · simp [OracleFinTM2.step_def] at hs
      · have hstepCfg : (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA
            m₀).stepCfg orc₀ ⟨some l, v, S⟩ = some c₁' := by
          simp [OracleFinTM2.stepCfg_def, hs]
        rw [Function.iterate_succ_apply] at heq
        change (flip bind ((mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA
          m₀).stepCfg orc₀))^[t]
            ((mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA m₀).stepCfg
              orc₀ ⟨some l, v, S⟩) = some c₂ at heq
        rw [hstepCfg] at heq
        have hcostPos : 1 ≤ cost := oracle_step_cost_pos
          (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA m₀) orc₀ hs
        have hrc : (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA
            m₀).runCost orc₀ (t + 1) ⟨some l, v, S⟩ =
            cost + (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA m₀).runCost
              orc₀ t c₁' :=
          OracleFinTM2.runCost_step_some _ _ _ hs
        have hB' : ∀ k, (c₁'.stk k).length + (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀
            inst₀ instQ instA m₀).runCost orc₀ t c₁' * max (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀
              main₀ vInit₀ inst₀ instQ instA m₀).stepPushBound 1 ≤ B := fun k ↦ by
          have hstk := oracle_length_step_stk_le
            (mkSubOracleTM2 injK k₀₀ k₁₀ kQ₀ kA₀ main₀ vInit₀ inst₀ instQ instA m₀) orc₀ hs k
          have h1 := hB k; rw [hrc, Nat.add_mul] at h1; omega
        obtain ⟨sTail, hitTail, hcoTail⟩ := ih B c₁' c₂ hB' heq
        have h1step : ∃ s₁,
            (flip bind (host.stepCfg orcHost))^[s₁]
              (some (oracleLiftCfg injK (fun l ↦ injΛ (l, 0)) onHalt mkσ mkStk ⟨some l, v, S⟩)) =
              some (oracleLiftCfg injK (fun l ↦ injΛ (l, 0)) onHalt mkσ mkStk c₁') ∧
            host.runCost orcHost s₁
              (oracleLiftCfg injK (fun l ↦ injΛ (l, 0)) onHalt mkσ mkStk ⟨some l, v, S⟩) ≤
              cost * (3 * B + 10) := by
          rcases hm : m₀ l with stmt | next
          · rw [OracleFinTM2.step_def] at hs; dsimp only at hs
            rw [hm] at hs; cases hs
            have hstHost :
                host.step orcHost
                  (oracleLiftCfg injK (fun l ↦ injΛ (l, 0)) onHalt mkσ mkStk ⟨some l, v, S⟩) =
                some (oracleLiftCfg injK (fun l ↦ injΛ (l, 0)) onHalt mkσ mkStk
                  (TM2.stepAux stmt v S), 1) := by
              rw [OracleFinTM2.step_def]; dsimp only [oracleLiftCfg]
              rw [hm_stage l 0]; dsimp only [sameOracleStageStmt]; rw [hm]
              exact congrArg (fun c ↦ some (c, 1))
                (stepAux_oracleLiftStmt injK (fun l' ↦ injΛ (l', 0)) onHalt getσ setσ mkσ
                  hget hset mkStk hStk_inj hStk_upd stmt v S)
            exact ⟨1, oracleRun_step_o host orcHost hstHost, by
              rw [OracleFinTM2.runCost_step_some _ _ _ hstHost, OracleFinTM2.runCost_zero]; omega⟩
          · rw [OracleFinTM2.step_def] at hs; dsimp only at hs
            rw [hm] at hs; cases hs
            set q := S kQ₀
            set qHost : List (host.Γ host.kQuery) := q.map (toHQ ∘ trQ₀)
            set ansHost : List (host.Γ host.kAns) := orcHost qHost
            set ans : List (host.Γ (injK kA₀)) := ansHost.map (toA₀ ∘ trA)
            have hansEq : orc₀ q = ans := horc q
            have hlenQ : q.length ≤ B := le_trans (Nat.le_add_right _ _) (hB kQ₀)
            have hlenA0 : (Function.update S kQ₀ [] kA₀).length ≤ B := by
              by_cases hqa0 : kA₀ = kQ₀
              · subst hqa0; simp
              · rw [Function.update_of_ne hqa0]; exact le_trans (Nat.le_add_right _ _) (hB kA₀)
            have hmk₀ : mkStk S =
                Function.update (mkStk (Function.update S kQ₀ [])) (injK kQ₀) q := by
              rw [hStk_upd]; refine congrArg mkStk (funext fun k ↦ ?_)
              by_cases hkq : k = kQ₀
              · subst hkq; simp [q]
              · simp [hkq]
            have hm0 : host.m (injΛ (l, 0)) = .inl (oracleMoveStmt (injK kQ₀) scrQ
                trQ₀ toSQ getOptQ setOptQ (injΛ (l, 0)) (some (injΛ (l, 1))) dQ) := by
              rw [hm_stage l 0]; dsimp only [sameOracleStageStmt]; rw [hm]
            have hm1 : host.m (injΛ (l, 1)) = .inl (oracleMoveStmt scrQ host.kQuery
                trSQ toHQ getOptQ setOptQ (injΛ (l, 1)) (some (injΛ (l, 2))) dQ) := by
              rw [hm_stage l 1]; rfl
            have htrQ := transfer_two_step host orcHost (injK kQ₀) scrQ host.kQuery
              (hDisjSQ kQ₀) hQSQ.symm (hDisjQ kQ₀) trQ₀ toSQ trSQ toHQ
              getOptQ setOptQ (mkσ v) (hgetOptQ_none v) (hgetOptQ_some v)
              (hsetOptQ_reset v) (hsetOptQ_none v) (injΛ (l, 0)) (injΛ (l, 1)) (some (injΛ (l, 2)))
              dQ hdQ_src hdQ_sq hdQ_hq hm0 hm1 (mkStk (Function.update S kQ₀ []))
              (hStk_SQ _) (hStk_Q _) q
            rw [← hmk₀, show toHQ ∘ trSQ ∘ toSQ ∘ trQ₀ = toHQ ∘ trQ₀ from funext hQid] at htrQ
            have hclearQ : Function.update (Function.update (mkStk (Function.update S kQ₀ []))
                (injK kQ₀) []) host.kQuery qHost =
                Function.update (mkStk (Function.update S kQ₀ [])) host.kQuery qHost := by
              rw [hStk_upd, Function.update_idem]
            rw [hclearQ] at htrQ
            have hstOrc : host.step orcHost
                ⟨some (injΛ (l, 2)), mkσ v,
                  Function.update (mkStk (Function.update S kQ₀ [])) host.kQuery qHost⟩ =
                some (⟨some (injΛ (l, 3)), mkσ v,
                  Function.update (mkStk (Function.update S kQ₀ [])) host.kAns ansHost⟩,
                  1 + ansHost.length) := by
              simp only [OracleFinTM2.step_def, hm_stage l 2, sameOracleStageStmt]
              have hkQval : Function.update (mkStk (Function.update S kQ₀ [])) host.kQuery qHost
                  host.kQuery = qHost := Function.update_self _ _ _
              rw [hkQval]
              refine congrArg (fun c ↦ some (c, 1 + ansHost.length))
                (cfg_ext_o rfl rfl fun k ↦ ?_)
              dsimp only [ansHost]
              by_cases hka : k = host.kAns
              · subst hka; simp
              · rw [Function.update_of_ne hka, Function.update_of_ne hka]
                by_cases hkq : k = host.kQuery
                · subst hkq; rw [Function.update_self, hStk_Q]
                · rw [Function.update_of_ne hkq, Function.update_of_ne hkq]
            have hdrainPull :
                Function.update (mkStk (Function.update S kQ₀ [])) host.kAns ansHost =
                Function.update (Function.update (mkStk (Function.update (Function.update S kQ₀ [])
                  kA₀ [])) host.kAns ansHost) (injK kA₀) (Function.update S kQ₀ [] kA₀) := by
              rw [Function.update_comm (hDisjA kA₀).symm, hStk_upd, Function.update_idem,
                Function.update_eq_self]
            rw [hdrainPull] at hstOrc
            have htr1 := exists_oracleRun_trans host orcHost htrQ
              ⟨1, le_rfl, oracleRun_step_o host orcHost hstOrc, by
                rw [OracleFinTM2.runCost_step_some _ _ _ hstOrc, OracleFinTM2.runCost_zero]⟩
            have hm3 : host.m (injΛ (l, 3)) = .inl (oracleDrainStmt (injK kA₀) dA getOptA setOptA
                (injΛ (l, 3)) (some (injΛ (l, 4)))) := by rw [hm_stage l 3]; rfl
            have hdrain := exists_oracleDrainStmt host orcHost (injK kA₀) dA getOptA setOptA
              (mkσ v) (hgetOptA_none v) hdA_ans (hgetOptA_some v) (hsetOptA_reset v)
              (hsetOptA_none v) (injΛ (l, 3)) (some (injΛ (l, 4))) hm3
              (Function.update (mkStk (Function.update (Function.update S kQ₀ []) kA₀ []))
                host.kAns ansHost)
              (Function.update S kQ₀ [] kA₀)
            have hclearA0 : Function.update (Function.update
                (mkStk (Function.update (Function.update S kQ₀ []) kA₀ [])) host.kAns ansHost)
                (injK kA₀) [] =
                Function.update (mkStk (Function.update (Function.update S kQ₀ []) kA₀ []))
                  host.kAns ansHost := by
              rw [Function.update_comm (hDisjA kA₀).symm, hStk_upd, Function.update_idem]
            rw [hclearA0] at hdrain
            have htr2 := exists_oracleRun_trans host orcHost htr1 hdrain
            have hm4 : host.m (injΛ (l, 4)) = .inl (oracleMoveStmt host.kAns scrA
                trA toSA getOptA setOptA (injΛ (l, 4)) (some (injΛ (l, 5))) dA) := by
              rw [hm_stage l 4]; rfl
            have hm5 : host.m (injΛ (l, 5)) = .inl (oracleMoveStmt scrA (injK kA₀)
                trSA toA₀ getOptA setOptA (injΛ (l, 5)) (some (injΛ (next, 0))) dA) := by
              rw [hm_stage l 5]; dsimp only [sameOracleStageStmt]; rw [hm]
            have hA0empty : mkStk (Function.update (Function.update S kQ₀ []) kA₀ [])
                (injK kA₀) = [] := by rw [hStk_inj, Function.update_self]
            have htrA := transfer_two_step host orcHost host.kAns scrA (injK kA₀)
              hASA (hDisjSA kA₀).symm (hDisjA kA₀).symm trA toSA trSA toA₀
              getOptA setOptA (mkσ v) (hgetOptA_none v) (hgetOptA_some v)
              (hsetOptA_reset v) (hsetOptA_none v) (injΛ (l, 4)) (injΛ (l, 5))
              (some (injΛ (next, 0))) dA hdA_ha hdA_sa hdA_ans hm4 hm5
              (mkStk (Function.update (Function.update S kQ₀ []) kA₀ []))
              (hStk_SA _) hA0empty ansHost
            rw [show toA₀ ∘ trSA ∘ toSA ∘ trA = toA₀ ∘ trA from
              funext fun y ↦ by dsimp only [Function.comp_apply]; exact hAid y] at htrA
            have hclearAHost : Function.update (Function.update
                (mkStk (Function.update (Function.update S kQ₀ []) kA₀ [])) host.kAns [])
                (injK kA₀) (ansHost.map (toA₀ ∘ trA)) =
                mkStk (Function.update (Function.update S kQ₀ []) kA₀ (orc₀ q)) := by
              have hupdA : Function.update
                  (mkStk (Function.update (Function.update S kQ₀ []) kA₀ [])) host.kAns [] =
                  mkStk (Function.update (Function.update S kQ₀ []) kA₀ []) := by
                rw [← hStk_A (Function.update (Function.update S kQ₀ []) kA₀ []),
                  Function.update_eq_self]
              rw [hupdA, hStk_upd, Function.update_idem, ← horc q]
            rw [hclearAHost] at htrA
            rcases exists_oracleRun_trans host orcHost htr2 htrA with ⟨s₁, _, hit₁, hco₁⟩
            refine ⟨s₁, by simpa [oracleLiftCfg] using hit₁, hco₁.trans ?_⟩
            have hansLen : ansHost.length = (orc₀ q).length := by rw [hansEq]; simp [ans]
            rw [hansLen]
            nlinarith [hlenQ, hlenA0]
        obtain ⟨s₁, hit₁, hco₁⟩ := h1step
        have htot := oracleRun_trans_o host orcHost hit₁ hitTail
        exact ⟨sTail + s₁, htot.1, by
          rw [htot.2, hrc, Nat.add_mul]; exact Nat.add_le_add hco₁ hcoTail⟩

private lemma subOracle_B_bd (M₀ : OracleFinTM2)
    (orc₀ : List (M₀.Γ M₀.kQuery) → List (M₀.Γ M₀.kAns))
    (in₀ : List (M₀.Γ M₀.k₀)) {out₀ : Option (List (M₀.Γ M₀.k₁))}
    {tBd maxIn : ℕ} (maxPush : ℕ)
    (hout : OracleTM2OutputsInTime M₀ orc₀ in₀ out₀ tBd)
    (hin : in₀.length ≤ maxIn) (hsp : M₀.stepPushBound = maxPush) :
    ∀ k, ((M₀.initList in₀).stk k).length + M₀.runCost orc₀ hout.steps (M₀.initList in₀) *
      max M₀.stepPushBound 1 ≤ maxIn + max maxPush 1 * tBd := by
  let _ := M₀.kDecidableEq
  intro k
  have hinitLen : ((M₀.initList in₀).stk k).length ≤ maxIn := by
    by_cases hk : k = M₀.k₀
    · subst hk; rw [initList_stk_self]; exact hin
    · rw [initList_stk_ne _ _ hk]; simp
  have hmax : max M₀.stepPushBound 1 = max maxPush 1 := by rw [hsp]
  have hev := Nat.add_le_add hinitLen (Nat.mul_le_mul_right (max M₀.stepPushBound 1) hout.cost_le_m)
  rw [hmax] at hev; nlinarith

/-! ### Sequential Composition and Cartesian Pairing -/

private abbrev CompOK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 5

private abbrev CompOΛ (Λ₁ Λ₂ : Type) := ((Λ₁ × Fin 6) ⊕ (Λ₂ × Fin 6)) ⊕ Fin 2

private abbrev compOΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (qΓ aΓ βΓ : Type) : CompOK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 2 => qΓ | .inr 1 | .inr 3 => aΓ | .inr 4 => βΓ

private noncomputable def OracleTM2ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ qΓ aΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {oracle : List qΓ → List aΓ} {f : α → β} {g : β → γ}
    (h₁ : OracleTM2ComputableInPolyTime ea eb oracle f)
    (h₂ : OracleTM2ComputableInPolyTime eb ec oracle g) :
    OracleTM2ComputableInPolyTime ea ec oracle (g ∘ f) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq; let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin; let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin; let _ := h₁.tm.ΓkQueryFin
  let _ := h₁.tm.ΓkAnsFin; let _ := h₂.tm.ΓkQueryFin; let _ := h₂.tm.ΓkAnsFin
  let _ : Fintype qΓ := Fintype.ofEquiv _ h₁.queryAlphabet
  let _ : Fintype aΓ := Fintype.ofEquiv _ h₁.answerAlphabet
  let _ : Fintype βΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := CompOK h₁.tm.K h₂.tm.K; let Γ' := compOΓ h₁.tm.Γ h₂.tm.Γ qΓ aΓ βΓ
  let Λ' := CompOΛ h₁.tm.Λ h₂.tm.Λ; let σ' := h₁.tm.σ × h₂.tm.σ × Option (qΓ ⊕ aΓ ⊕ βΓ)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl; let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ × Fin 6 → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ × Fin 6 → Λ' := Sum.inl ∘ Sum.inr
  let getOptQ : σ' → Option qΓ | (_, _, some (.inl q)) => some q | _ => none
  let setOptQ : σ' → Option qΓ → σ' := fun s o ↦ (s.1, s.2.1, o.map Sum.inl)
  let getOptA : σ' → Option aΓ | (_, _, some (.inr (.inl a))) => some a | _ => none
  let setOptA : σ' → Option aΓ → σ' := fun s o ↦ (s.1, s.2.1, o.map (Sum.inr ∘ Sum.inl))
  let getOptB : σ' → Option βΓ | (_, _, some (.inr (.inr b))) => some b | _ => none
  let setOptB : σ' → Option βΓ → σ' := fun s o ↦ (s.1, s.2.1, o.map (Sum.inr ∘ Sum.inr))
  let dQ := sampleOptO qΓ; let dA := sampleOptO aΓ; let dB := sampleOptO βΓ
  let m₁ : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ ⊕ h₁.tm.Λ := h₁.tm.m
  let m₂ : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ ⊕ h₂.tm.Λ := h₂.tm.m
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' ⊕ Λ' := fun
    | .inl (.inl (l, stage)) =>
      sameOracleStageStmt Γ' injK₁ h₁.tm.kQuery h₁.tm.kAns (.inr 2) (.inr 3) (.inr 0) (.inr 1)
        h₁.queryAlphabet id id id id id id h₁.answerAlphabet.symm injΛ₁ (some (.inr 0))
        (fun s ↦ s.1) (fun s v ↦ (v, s.2)) getOptQ setOptQ getOptA setOptA dQ dA m₁ (l, stage)
    | .inr 0 => .inl (oracleMoveStmt (injK₁ h₁.tm.k₁) (.inr 4) h₁.outputAlphabet id
        getOptB setOptB (.inr 0) (some (.inr 1)) dB)
    | .inr 1 => .inl (oracleMoveStmt (.inr 4) (injK₂ h₂.tm.k₀) id h₂.inputAlphabet.symm
        getOptB setOptB (.inr 1) (some (injΛ₂ (h₂.tm.main, 0))) dB)
    | .inl (.inr (l, stage)) =>
      sameOracleStageStmt Γ' injK₂ h₂.tm.kQuery h₂.tm.kAns (.inr 2) (.inr 3) (.inr 0) (.inr 1)
        h₂.queryAlphabet id id id id id id h₂.answerAlphabet.symm injΛ₂ none
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) getOptQ setOptQ getOptA setOptA dQ dA
        m₂ (l, stage)
  let tm' : OracleFinTM2 :=
    { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, kQuery := .inr 2, kAns := .inr 3
      Γ := Γ', Λ := Λ', main := injΛ₁ (h₁.tm.main, 0), σ := σ', initialState := v₀
      Γk₀Fin := h₁.tm.Γk₀Fin, m := prog }
  let B₁ := Polynomial.X + Polynomial.C (max h₁.tm.stepPushBound 1) * h₁.time
  let T₂ := h₂.time.comp B₁
  let B₂ := B₁ + Polynomial.C (max h₂.tm.stepPushBound 1) * T₂
  let pTime := h₁.time * (Polynomial.C 3 * B₁ + Polynomial.C 10) + Polynomial.C 2 * B₁ +
    Polynomial.C 2 + T₂ * (Polynomial.C 3 * B₂ + Polynomial.C 10)
  refine ⟨tm', h₁.inputAlphabet, h₂.outputAlphabet, Equiv.refl qΓ, Equiv.refl aΓ, pTime,
    fun a ↦ ?_⟩
  let orcHost : List (tm'.Γ tm'.kQuery) → List (tm'.Γ tm'.kAns) :=
    fun q ↦ (oracle (q.map (Equiv.refl qΓ))).map (Equiv.refl aΓ).invFun
  have horcHost : orcHost = oracle := funext fun q ↦ by simp [orcHost]
  let in₁ := (ea a).map h₁.inputAlphabet.invFun; let out₁ := (eb (f a)).map h₁.outputAlphabet.invFun
  let in₂ := (eb (f a)).map h₂.inputAlphabet.invFun
  let out₂ := (ec (g (f a))).map h₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let mkStk₁ : (∀ k, List (Γ' (injK₁ k))) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr _ => []
  let mkStk₂ : (∀ k, List (Γ' (injK₂ k))) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr _ => []
  have hout₁ := h₁.outputsFun a; have hout₂ := h₂.outputsFun (f a)
  let M₁ := mkSubOracleTM2 injK₁ h₁.tm.k₀ h₁.tm.k₁ h₁.tm.kQuery h₁.tm.kAns
    h₁.tm.main h₁.tm.initialState h₁.tm.Γk₀Fin h₁.tm.ΓkQueryFin h₁.tm.ΓkAnsFin m₁
  let M₂ := mkSubOracleTM2 injK₂ h₂.tm.k₀ h₂.tm.k₁ h₂.tm.kQuery h₂.tm.kAns
    h₂.tm.main h₂.tm.initialState h₂.tm.Γk₀Fin h₂.tm.ΓkQueryFin h₂.tm.ΓkAnsFin m₂
  have hB₁_bd := subOracle_B_bd M₁ _ in₁ h₁.tm.stepPushBound hout₁
    (by simp [in₁] : in₁.length ≤ (ea a).length) rfl
  rw [show (ea a).length + max h₁.tm.stepPushBound 1 * h₁.time.eval (ea a).length =
      B₁.eval (ea a).length by simp [B₁]] at hB₁_bd
  have hp1 := run_sameOraclePhase tm' injK₁ h₁.tm.k₀ h₁.tm.k₁ h₁.tm.kQuery h₁.tm.kAns h₁.tm.main
    h₁.tm.initialState h₁.tm.Γk₀Fin h₁.tm.ΓkQueryFin h₁.tm.ΓkAnsFin m₁ (.inr 0) (.inr 1)
    h₁.queryAlphabet id id id id id id h₁.answerAlphabet.symm (fun _ ↦ rfl) (fun _ ↦ rfl)
    orcHost (fun q ↦ (oracle (q.map h₁.queryAlphabet)).map h₁.answerAlphabet.invFun)
    (fun q ↦ by simp [horcHost]) injΛ₁ (some (.inr 0)) (fun s ↦ s.1) (fun s v ↦ (v, s.2))
    getOptQ setOptQ getOptA setOptA (fun v ↦ (v, h₂.tm.initialState, none)) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun S k u ↦ by
      funext j; rcases j with ((k' | _) | _) <;> [skip; rfl; rfl]
      by_cases hk : k' = k <;> [ (subst hk; simp [mkStk₁, injK₁, Function.update]);
        (dsimp only [mkStk₁, injK₁, Function.comp_apply]; rw [Function.update_of_ne
          (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))), Function.update_of_ne hk]) ])
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (mt Sum.inr.inj (by decide)) (mt Sum.inr.inj (by decide)) dQ dA
    (fun x ↦ sampleOptO_isSome (h₁.queryAlphabet x)) (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome (h₁.answerAlphabet x)) (fun _ _ ↦ rfl) hout₁.steps
    (B₁.eval (ea a).length) (M₁.initList in₁) (M₁.haltList out₁) hB₁_bd hout₁.evals_in_steps
  have hcfg₁_end : oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) (some (.inr 0))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ (M₁.haltList out₁) =
      ⟨some (.inr 0), v₀, Function.update emptyStk (injK₁ h₁.tm.k₁) out₁⟩ := by
    refine cfg_ext_o rfl rfl fun | .inl (.inl k) => ?_ | .inl (.inr _) | .inr _ => rfl
    dsimp only [oracleLiftCfg, mkStk₁, emptyStk, injK₁, Function.comp_apply]
    by_cases hk : k = h₁.tm.k₁
    · subst hk; rw [Function.update_self]; exact haltList_stk_self M₁ out₁
    · rw [haltList_stk_ne M₁ out₁ hk]
      exact (Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))) out₁ emptyStk).symm
  rw [hcfg₁_end] at hp1
  have htr := transfer_two_step tm' orcHost (injK₁ h₁.tm.k₁) (.inr 4) (injK₂ h₂.tm.k₀)
    (fun h ↦ nomatch h) (fun h ↦ nomatch h) (fun h ↦ nomatch h) h₁.outputAlphabet id id
    h₂.inputAlphabet.symm getOptB setOptB v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (.inr 0) (.inr 1)
    (some (injΛ₂ (h₂.tm.main, 0))) dB (fun x ↦ sampleOptO_isSome (h₁.outputAlphabet x))
    (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome (h₂.inputAlphabet x)) rfl rfl
    emptyStk rfl rfl out₁
  have hin₂_map : out₁.map (h₂.inputAlphabet.symm ∘ id ∘ id ∘ h₁.outputAlphabet) = in₂ := by
    simp [out₁, in₂, Function.comp_def]
  rw [hin₂_map, ← show emptyStk (injK₁ h₁.tm.k₁) = [] from rfl, Function.update_eq_self] at htr
  have hcfg₂_start :
      (⟨some (injΛ₂ (h₂.tm.main, 0)), v₀, Function.update emptyStk (injK₂ h₂.tm.k₀) in₂⟩ :
        tm'.Cfg) = oracleLiftCfg injK₂ (fun l ↦ injΛ₂ (l, 0)) none
        (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ (M₂.initList in₂) := by
    refine cfg_ext_o rfl rfl fun | .inl (.inl _) | .inr _ => rfl | .inl (.inr k) => ?_
    dsimp only [oracleLiftCfg, mkStk₂, emptyStk, injK₂, Function.comp_apply]
    by_cases hk : k = h₂.tm.k₀
    · subst hk; rw [Function.update_self]; exact (initList_stk_self M₂ in₂).symm
    · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
      exact (initList_stk_ne M₂ in₂ hk).symm
  rw [hcfg₂_start] at htr
  have hout₁Len : (eb (f a)).length ≤ B₁.eval (ea a).length := by
    have hl := hout₁.length_le; simp only [List.length_map] at hl
    refine hl.trans_eq ?_; simp [B₁, mul_comm]
  have hout₂Mono : OracleTM2OutputsInTime M₂
      (fun q ↦ (oracle (q.map h₂.queryAlphabet)).map h₂.answerAlphabet.invFun) in₂
      (some out₂) (T₂.eval (ea a).length) :=
    hout₂.mono (by
      rw [show T₂.eval (ea a).length = h₂.time.eval (B₁.eval (ea a).length) by
        simp [T₂, Polynomial.eval_comp]]
      exact h₂.time.monotone_eval_nat hout₁Len)
  have hB₂_bd := subOracle_B_bd M₂ _ in₂ h₂.tm.stepPushBound hout₂Mono
    (by simpa [in₂] using hout₁Len) rfl
  rw [show B₁.eval (ea a).length + max h₂.tm.stepPushBound 1 * T₂.eval (ea a).length =
      B₂.eval (ea a).length by simp [B₂]] at hB₂_bd
  have hp2 := run_sameOraclePhase tm' injK₂ h₂.tm.k₀ h₂.tm.k₁ h₂.tm.kQuery h₂.tm.kAns h₂.tm.main
    h₂.tm.initialState h₂.tm.Γk₀Fin h₂.tm.ΓkQueryFin h₂.tm.ΓkAnsFin m₂ (.inr 0) (.inr 1)
    h₂.queryAlphabet id id id id id id h₂.answerAlphabet.symm (fun _ ↦ rfl) (fun _ ↦ rfl)
    orcHost (fun q ↦ (oracle (q.map h₂.queryAlphabet)).map h₂.answerAlphabet.invFun)
    (fun q ↦ by simp [horcHost]) injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
    getOptQ setOptQ getOptA setOptA (fun v ↦ (h₁.tm.initialState, v, none)) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun S k u ↦ by
      funext j; rcases j with ((_ | k') | _) <;> [rfl; skip; rfl]
      by_cases hk : k' = k <;> [ (subst hk; simp [mkStk₂, injK₂, Function.update]);
        (dsimp only [mkStk₂, injK₂, Function.comp_apply]; rw [Function.update_of_ne
          (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))), Function.update_of_ne hk]) ])
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (mt Sum.inr.inj (by decide)) (mt Sum.inr.inj (by decide)) dQ dA
    (fun x ↦ sampleOptO_isSome (h₂.queryAlphabet x)) (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome (h₂.answerAlphabet x)) (fun _ _ ↦ rfl) hout₂Mono.steps
    (B₂.eval (ea a).length) (M₂.initList in₂) (M₂.haltList out₂) hB₂_bd hout₂Mono.evals_in_steps
  refine oracleOutputsInTimeOfExists tm' orcHost in₁ out₂ (pTime.eval (ea a).length)
    (oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) (some (.inr 0))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ (M₁.initList in₁))
    (oracleLiftCfg injK₂ (fun l ↦ injΛ₂ (l, 0)) none
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ (M₂.haltList out₂))
    ⟨rfl, rfl, initList_stk_self M₁ in₁, fun
      | .inl (.inl k), hk => initList_stk_ne M₁ in₁ (fun h ↦ hk (h ▸ rfl))
      | .inl (.inr _), _ | .inr _, _ => rfl⟩
    ⟨rfl, rfl, haltList_stk_self M₂ out₂, fun
      | .inl (.inr k), hk => haltList_stk_ne M₂ out₂ (fun h ↦ hk (h ▸ rfl))
      | .inl (.inl _), _ | .inr _, _ => rfl⟩ ?_
  rcases hp1 with ⟨s₁, hit₁, hco₁⟩; rcases htr with ⟨sTr, _, hitTr, hcoTr⟩
  rcases hp2 with ⟨s₂, hit₂, hco₂⟩
  have h12 := oracleRun_trans_o tm' orcHost hit₁ hitTr
  have h123 := oracleRun_trans_o tm' orcHost h12.1 hit₂
  refine ⟨s₂ + (sTr + s₁), h123.1, ?_⟩
  rw [h123.2, h12.2]
  have hc1 := hco₁.trans (Nat.mul_le_mul_right _ hout₁.cost_le_m)
  have hc2 := hco₂.trans (Nat.mul_le_mul_right _ hout₂Mono.cost_le_m)
  have hout₁Len' : out₁.length ≤ B₁.eval (ea a).length := by
    simpa [out₁, B₁, mul_comm] using hout₁.length_le
  have hpoly : pTime.eval (ea a).length =
      h₁.time.eval (ea a).length * (3 * B₁.eval (ea a).length + 10) +
        (2 * B₁.eval (ea a).length + 2) +
        T₂.eval (ea a).length * (3 * B₂.eval (ea a).length + 10) := by simp [pTime]; ring
  exact (Nat.add_le_add (Nat.add_le_add hc1 hcoTr) hc2).trans (by rw [hpoly]; omega)

private abbrev ProdOK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 10

private abbrev ProdOΛ (Λ₁ Λ₂ : Type) := ((Λ₁ × Fin 6) ⊕ (Λ₂ × Fin 6)) ⊕ Fin 7

private abbrev prodOΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ qΓ aΓ : Type) : ProdOK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ | .inr 3 => βΓ | .inr 4 => γΓ | .inr 5 => βΓ ⊕ γΓ
  | .inr 6 | .inr 8 => qΓ | .inr 7 | .inr 9 => aΓ

private abbrev ProdOScratch (αΓ βΓ γΓ qΓ aΓ : Type) :=
  Option (αΓ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ) ⊕ qΓ ⊕ aΓ)

private noncomputable def OracleTM2ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ qΓ aΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {oracle : List qΓ → List aΓ} {f₁ : α → β} {f₂ : α → γ}
    (h₁ : OracleTM2ComputableInPolyTime ea eb oracle f₁)
    (h₂ : OracleTM2ComputableInPolyTime ea ec oracle f₂) :
    OracleTM2ComputableInPolyTime ea (encodeProdList eb ec) oracle (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq; let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin; let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin; let _ := h₁.tm.ΓkQueryFin
  let _ := h₁.tm.ΓkAnsFin; let _ := h₂.tm.ΓkQueryFin; let _ := h₂.tm.ΓkAnsFin
  let _ : Fintype αΓ := Fintype.ofEquiv _ h₁.inputAlphabet
  let _ : Fintype qΓ := Fintype.ofEquiv _ h₁.queryAlphabet
  let _ : Fintype aΓ := Fintype.ofEquiv _ h₁.answerAlphabet
  let K' := ProdOK h₁.tm.K h₂.tm.K; let Γ' := prodOΓ h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ qΓ aΓ
  let Λ' := ProdOΛ h₁.tm.Λ h₂.tm.Λ; let Scr := ProdOScratch αΓ βΓ γΓ qΓ aΓ
  let σ' := h₁.tm.σ × h₂.tm.σ × Scr; let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl; let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ × Fin 6 → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ × Fin 6 → Λ' := Sum.inl ∘ Sum.inr
  let gA : σ' → Option αΓ | (_, _, some (.inl x)) => some x | _ => none
  let sA : σ' → Option αΓ → σ' := fun s o ↦ (s.1, s.2.1, o.map Sum.inl)
  let gB : σ' → Option βΓ | (_, _, some (.inr (.inl x))) => some x | _ => none
  let sB : σ' → Option βΓ → σ' := fun s o ↦ (s.1, s.2.1, o.map (Sum.inr ∘ Sum.inl))
  let gC : σ' → Option γΓ | (_, _, some (.inr (.inr (.inl x)))) => some x | _ => none
  let sC : σ' → Option γΓ → σ' := fun s o ↦ (s.1, s.2.1, o.map (Sum.inr ∘ Sum.inr ∘ Sum.inl))
  let gP : σ' → Option (βΓ ⊕ γΓ) | (_, _, some (.inr (.inr (.inr (.inl x))))) => some x | _ => none
  let sP : σ' → Option (βΓ ⊕ γΓ) → σ' := fun s o ↦
    (s.1, s.2.1, o.map (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl))
  let gQ : σ' → Option qΓ | (_, _, some (.inr (.inr (.inr (.inr (.inl x)))))) => some x | _ => none
  let sQ : σ' → Option qΓ → σ' := fun s o ↦
    (s.1, s.2.1, o.map (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl))
  let gAns : σ' → Option aΓ
    | (_, _, some (.inr (.inr (.inr (.inr (.inr x)))))) => some x | _ => none
  let sAns : σ' → Option aΓ → σ' := fun s o ↦
    (s.1, s.2.1, o.map (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr))
  let dα := sampleOptO αΓ; let dβ := sampleOptO βΓ; let dγ := sampleOptO γΓ
  let dBC := sampleOptO (βΓ ⊕ γΓ); let dQ := sampleOptO qΓ; let dAns := sampleOptO aΓ
  let m₁ : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ ⊕ h₁.tm.Λ := h₁.tm.m
  let m₂ : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ ⊕ h₂.tm.Λ := h₂.tm.m
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' ⊕ Λ' := fun
    | .inr 0 => .inl (oracleDupStmt (.inr 0) (.inr 1) (.inr 2) id id id gA sA (.inr 0)
        (some (.inr 1)) dα)
    | .inr 1 => .inl (oracleMoveStmt (.inr 1) (injK₁ h₁.tm.k₀) id h₁.inputAlphabet.symm
        gA sA (.inr 1) (some (injΛ₁ (h₁.tm.main, 0))) dα)
    | .inl (.inl (l, stage)) =>
      sameOracleStageStmt Γ' injK₁ h₁.tm.kQuery h₁.tm.kAns (.inr 6) (.inr 7) (.inr 8) (.inr 9)
        h₁.queryAlphabet id id id id id id h₁.answerAlphabet.symm injΛ₁ (some (.inr 2))
        (fun s ↦ s.1) (fun s v ↦ (v, s.2)) gQ sQ gAns sAns dQ dAns m₁ (l, stage)
    | .inr 2 => .inl (oracleMoveStmt (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet id
        gB sB (.inr 2) (some (.inr 3)) dβ)
    | .inr 3 => .inl (oracleMoveStmt (.inr 2) (injK₂ h₂.tm.k₀) id h₂.inputAlphabet.symm
        gA sA (.inr 3) (some (injΛ₂ (h₂.tm.main, 0))) dα)
    | .inl (.inr (l, stage)) =>
      sameOracleStageStmt Γ' injK₂ h₂.tm.kQuery h₂.tm.kAns (.inr 6) (.inr 7) (.inr 8) (.inr 9)
        h₂.queryAlphabet id id id id id id h₂.answerAlphabet.symm injΛ₂ (some (.inr 4))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) gQ sQ gAns sAns dQ dAns m₂ (l, stage)
    | .inr 4 => .inl (oracleMoveStmt (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet id
        gC sC (.inr 4) (some (.inr 5)) dγ)
    | .inr 5 => .inl (oracleMoveStmt (.inr 4) (.inr 5) Sum.inr id
        gP sP (.inr 5) (some (.inr 6)) dBC)
    | .inr 6 => .inl (oracleMoveStmt (.inr 3) (.inr 5) Sum.inl id gP sP (.inr 6) none dBC)
  let tm' : OracleFinTM2 :=
    { K := K', k₀ := .inr 0, k₁ := .inr 5, kQuery := .inr 6, kAns := .inr 7
      Γ := Γ', Λ := Λ', main := .inr 0, σ := σ', initialState := v₀
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
  let B₁ := Polynomial.X + Polynomial.C (max h₁.tm.stepPushBound 1) * h₁.time
  let B₂ := Polynomial.X + Polynomial.C (max h₂.tm.stepPushBound 1) * h₂.time
  let pTime := Polynomial.C 3 * Polynomial.X + Polynomial.C 7 + Polynomial.C 2 * B₁ +
    Polynomial.C 2 * B₂ + h₁.time * (Polynomial.C 3 * B₁ + Polynomial.C 10) +
    h₂.time * (Polynomial.C 3 * B₂ + Polynomial.C 10)
  refine ⟨tm', Equiv.refl αΓ, Equiv.refl (βΓ ⊕ γΓ), Equiv.refl qΓ, Equiv.refl aΓ, pTime,
    fun a ↦ ?_⟩
  let orcHost : List (tm'.Γ tm'.kQuery) → List (tm'.Γ tm'.kAns) :=
    fun q ↦ (oracle (q.map (Equiv.refl qΓ))).map (Equiv.refl aΓ).invFun
  have horcHost : orcHost = oracle := funext fun q ↦ by simp [orcHost]
  let L := ea a; let y₁ := eb (f₁ a); let y₂ := ec (f₂ a)
  let in₁ := L.map h₁.inputAlphabet.invFun; let out₁ := y₁.map h₁.outputAlphabet.invFun
  let in₂ := L.map h₂.inputAlphabet.invFun; let out₂ := y₂.map h₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let mkStk₁ : (∀ k, List (Γ' (injK₁ k))) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k | .inr 2 => L.reverse | _ => []
  let mkStk₂ : (∀ k, List (Γ' (injK₂ k))) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inr k) => S k | .inr 3 => y₁.reverse | _ => []
  have hmapIn : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
  have hmapOut : List.map (Equiv.refl (βΓ ⊕ γΓ)).invFun (encodeProdList eb ec (f₁ a, f₂ a)) =
      y₁.map Sum.inl ++ y₂.map Sum.inr := by rw [encodeProdList_apply]; exact List.map_id _
  rw [hmapIn, hmapOut]
  let M₁ := mkSubOracleTM2 injK₁ h₁.tm.k₀ h₁.tm.k₁ h₁.tm.kQuery h₁.tm.kAns
    h₁.tm.main h₁.tm.initialState h₁.tm.Γk₀Fin h₁.tm.ΓkQueryFin h₁.tm.ΓkAnsFin m₁
  let M₂ := mkSubOracleTM2 injK₂ h₂.tm.k₀ h₂.tm.k₁ h₂.tm.kQuery h₂.tm.kAns
    h₂.tm.main h₂.tm.initialState h₂.tm.Γk₀Fin h₂.tm.ΓkQueryFin h₂.tm.ΓkAnsFin m₂
  have hout₁ := h₁.outputsFun a; have hout₂ := h₂.outputsFun a
  have hp0 := exists_oracleDupStmt tm' orcHost (.inr 0) (.inr 1) (.inr 2)
    (mt Sum.inr.inj (by decide)) (mt Sum.inr.inj (by decide)) (mt Sum.inr.inj (by decide))
    id id id gA sA v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (.inr 0) (some (.inr 1)) dα
    (fun x ↦ sampleOptO_isSome x) rfl emptyStk L [] []
  rw [show Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 1) [])
      (.inr 2) [] = Function.update emptyStk (.inr 0) L from by
      funext j; rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)],
    show Function.update (Function.update (Function.update emptyStk (.inr 0) []) (.inr 1)
      (L.reverse.map (id ∘ id) ++ [])) (.inr 2) (L.reverse.map (id ∘ id) ++ []) =
      Function.update (Function.update (Function.update emptyStk (.inr 2) L.reverse)
        (.inr 1) L.reverse) (injK₁ h₁.tm.k₀) [] from by
      funext j; rcases j with ((k | _) | j) <;> [skip; rfl; (fin_cases j <;>
        simp [emptyStk, injK₁, Function.update, Fin.ext_iff, -dite_eq_right_iff])]
      by_cases hk : k = h₁.tm.k₀ <;> [ (subst hk; simp [emptyStk, injK₁]);
        simp [emptyStk, injK₁, Function.update, hk, -dite_eq_right_iff] ]] at hp0
  have hp1 := exists_oracleMoveStmt tm' orcHost (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
    id h₁.inputAlphabet.symm gA sA v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (.inr 1)
    (some (injΛ₁ (h₁.tm.main, 0))) dα (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome (h₁.inputAlphabet x)) rfl
    (Function.update emptyStk (.inr 2) L.reverse) L.reverse []
  rw [show Function.update (Function.update (Function.update emptyStk (.inr 2) L.reverse)
      (.inr 1) []) (injK₁ h₁.tm.k₀) (L.reverse.reverse.map (h₁.inputAlphabet.symm ∘ id) ++ []) =
      mkStk₁ (M₁.initList in₁).stk from by
      funext j; rcases j with ((k | _) | j) <;> [skip; rfl; (fin_cases j <;>
        simp [mkStk₁, emptyStk, injK₁, Function.update, -dite_eq_right_iff])]
      dsimp only [mkStk₁, injK₁, Function.comp_apply]
      by_cases hk : k = h₁.tm.k₀
      · subst hk
        refine (Function.update_self (injK₁ h₁.tm.k₀) _ _).trans ?_
        exact (by simp [in₁] : _ = in₁).trans (initList_stk_self M₁ in₁).symm
      · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
          Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]
        exact (initList_stk_ne M₁ in₁ hk).symm, List.length_reverse] at hp1
  have hB₁_bd := subOracle_B_bd M₁ _ in₁ h₁.tm.stepPushBound hout₁
    (by simp [in₁, L] : in₁.length ≤ L.length) rfl
  rw [show L.length + max h₁.tm.stepPushBound 1 * h₁.time.eval (ea a).length =
      B₁.eval L.length by simp [B₁, L]] at hB₁_bd
  have hp2 := run_sameOraclePhase tm' injK₁ h₁.tm.k₀ h₁.tm.k₁ h₁.tm.kQuery h₁.tm.kAns h₁.tm.main
    h₁.tm.initialState h₁.tm.Γk₀Fin h₁.tm.ΓkQueryFin h₁.tm.ΓkAnsFin m₁ (.inr 8) (.inr 9)
    h₁.queryAlphabet id id id id id id h₁.answerAlphabet.symm (fun _ ↦ rfl) (fun _ ↦ rfl)
    orcHost (fun q ↦ (oracle (q.map h₁.queryAlphabet)).map h₁.answerAlphabet.invFun)
    (fun q ↦ by simp [horcHost]) injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2))
    gQ sQ gAns sAns (fun v ↦ (v, h₂.tm.initialState, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun S k u ↦ by
      funext j; rcases j with ((k' | _) | j) <;> [skip; rfl; (fin_cases j <;> rfl)]
      by_cases hk : k' = k <;> [ (subst hk; simp [mkStk₁, injK₁]);
        (dsimp only [mkStk₁, injK₁, Function.comp_apply]; rw [Function.update_of_ne
          (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))), Function.update_of_ne hk]) ])
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (mt Sum.inr.inj (by decide)) (mt Sum.inr.inj (by decide)) dQ dAns
    (fun x ↦ sampleOptO_isSome (h₁.queryAlphabet x)) (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome (h₁.answerAlphabet x)) (fun _ _ ↦ rfl) hout₁.steps
    (B₁.eval L.length) (M₁.initList in₁) (M₁.haltList out₁) hB₁_bd hout₁.evals_in_steps
  rw [show oracleLiftCfg injK₁ (fun l ↦ injΛ₁ (l, 0)) (some (.inr 2))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ (M₁.haltList out₁) =
      ⟨some (.inr 2), v₀, Function.update (Function.update
        (Function.update emptyStk (.inr 2) L.reverse) (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ from by
      refine cfg_ext_o rfl rfl fun j ↦ ?_
      rcases j with ((k | _) | j) <;> [skip; rfl; (fin_cases j <;>
        simp [mkStk₁, emptyStk, injK₁, Function.update, -dite_eq_right_iff] <;> rfl)]
      dsimp only [oracleLiftCfg, mkStk₁, emptyStk, injK₁, Function.comp_apply]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; refine (haltList_stk_self M₁ out₁).trans ?_
        rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_self]
      · rw [haltList_stk_ne M₁ out₁ hk, Function.update_of_ne Sum.inl_ne_inr,
          Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
          Function.update_of_ne Sum.inl_ne_inr]] at hp2
  have hp3 := exists_oracleMoveStmt tm' orcHost (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    h₁.outputAlphabet id gB sB v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (.inr 2) (some (.inr 3)) dβ
    (fun x ↦ sampleOptO_isSome (h₁.outputAlphabet x)) (fun x ↦ sampleOptO_isSome x) rfl
    (Function.update emptyStk (.inr 2) L.reverse) out₁ []
  rw [show Function.update (Function.update (Function.update emptyStk (.inr 2) L.reverse)
      (injK₁ h₁.tm.k₁) []) (.inr 3) (out₁.reverse.map (id ∘ h₁.outputAlphabet) ++ []) =
      Function.update (Function.update (Function.update emptyStk (.inr 3) y₁.reverse)
        (.inr 2) L.reverse) (injK₂ h₂.tm.k₀) [] from by
      funext j; rcases j with ((k | k) | j)
      · by_cases hk : k = h₁.tm.k₁ <;> [ (subst hk; simp [emptyStk, injK₁, injK₂]);
          simp [emptyStk, injK₁, injK₂, Function.update, hk, -dite_eq_right_iff] ]
      · by_cases hk : k = h₂.tm.k₀ <;> [ (subst hk; simp [emptyStk, injK₁, injK₂]);
          simp [emptyStk, injK₁, injK₂, Function.update, hk, -dite_eq_right_iff] ]
      · fin_cases j <;> simp [emptyStk, injK₁, injK₂, Function.update, out₁, y₁,
          ← List.map_reverse, Fin.ext_iff, -dite_eq_right_iff]] at hp3
  have hp4 := exists_oracleMoveStmt tm' orcHost (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    id h₂.inputAlphabet.symm gA sA v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (.inr 3)
    (some (injΛ₂ (h₂.tm.main, 0))) dα (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome (h₂.inputAlphabet x)) rfl
    (Function.update emptyStk (.inr 3) y₁.reverse) L.reverse []
  rw [show Function.update (Function.update (Function.update emptyStk (.inr 3) y₁.reverse)
      (.inr 2) []) (injK₂ h₂.tm.k₀) (L.reverse.reverse.map (h₂.inputAlphabet.symm ∘ id) ++ []) =
      mkStk₂ (M₂.initList in₂).stk from by
      funext j; rcases j with ((_ | k) | j) <;> [rfl; skip; (fin_cases j <;>
        simp [mkStk₂, emptyStk, injK₂, Function.update, -dite_eq_right_iff])]
      dsimp only [mkStk₂, injK₂, Function.comp_apply]
      by_cases hk : k = h₂.tm.k₀
      · subst hk
        refine (Function.update_self (injK₂ h₂.tm.k₀) _ _).trans ?_
        exact (by simp [in₂] : _ = in₂).trans (initList_stk_self M₂ in₂).symm
      · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
          Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]
        exact (initList_stk_ne M₂ in₂ hk).symm, List.length_reverse] at hp4
  have hB₂_bd := subOracle_B_bd M₂ _ in₂ h₂.tm.stepPushBound hout₂
    (by simp [in₂, L] : in₂.length ≤ L.length) rfl
  rw [show L.length + max h₂.tm.stepPushBound 1 * h₂.time.eval (ea a).length =
      B₂.eval L.length by simp [B₂, L]] at hB₂_bd
  have hp5 := run_sameOraclePhase tm' injK₂ h₂.tm.k₀ h₂.tm.k₁ h₂.tm.kQuery h₂.tm.kAns h₂.tm.main
    h₂.tm.initialState h₂.tm.Γk₀Fin h₂.tm.ΓkQueryFin h₂.tm.ΓkAnsFin m₂ (.inr 8) (.inr 9)
    h₂.queryAlphabet id id id id id id h₂.answerAlphabet.symm (fun _ ↦ rfl) (fun _ ↦ rfl)
    orcHost (fun q ↦ (oracle (q.map h₂.queryAlphabet)).map h₂.answerAlphabet.invFun)
    (fun q ↦ by simp [horcHost]) injΛ₂ (some (.inr 4)) (fun s ↦ s.2.1)
    (fun s v ↦ (s.1, v, s.2.2)) gQ sQ gAns sAns (fun v ↦ (h₁.tm.initialState, v, none))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun S k u ↦ by
      funext j; rcases j with ((_ | k') | j) <;> [rfl; skip; (fin_cases j <;> rfl)]
      by_cases hk : k' = k <;> [ (subst hk; simp [mkStk₂, injK₂]);
        (dsimp only [mkStk₂, injK₂, Function.comp_apply]; rw [Function.update_of_ne
          (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))), Function.update_of_ne hk]) ])
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (mt Sum.inr.inj (by decide)) (mt Sum.inr.inj (by decide)) dQ dAns
    (fun x ↦ sampleOptO_isSome (h₂.queryAlphabet x)) (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x) (fun x ↦ sampleOptO_isSome x)
    (fun x ↦ sampleOptO_isSome (h₂.answerAlphabet x)) (fun _ _ ↦ rfl) hout₂.steps
    (B₂.eval L.length) (M₂.initList in₂) (M₂.haltList out₂) hB₂_bd hout₂.evals_in_steps
  rw [show oracleLiftCfg injK₂ (fun l ↦ injΛ₂ (l, 0)) (some (.inr 4))
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ (M₂.haltList out₂) =
      ⟨some (.inr 4), v₀, Function.update (Function.update
        (Function.update emptyStk (.inr 3) y₁.reverse) (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ from by
      refine cfg_ext_o rfl rfl fun j ↦ ?_
      rcases j with ((_ | k) | j) <;> [rfl; skip; (fin_cases j <;>
        simp [mkStk₂, emptyStk, injK₂, Function.update, -dite_eq_right_iff] <;> rfl)]
      dsimp only [oracleLiftCfg, mkStk₂, emptyStk, injK₂, Function.comp_apply]
      by_cases hk : k = h₂.tm.k₁
      · subst hk; refine (haltList_stk_self M₂ out₂).trans ?_
        rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_self]
      · rw [haltList_stk_ne M₂ out₂ hk, Function.update_of_ne Sum.inl_ne_inr,
          Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
          Function.update_of_ne Sum.inl_ne_inr]] at hp5
  have hp6 := exists_oracleMoveStmt tm' orcHost (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    h₂.outputAlphabet id gC sC v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (.inr 4) (some (.inr 5)) dγ
    (fun x ↦ sampleOptO_isSome (h₂.outputAlphabet x)) (fun x ↦ sampleOptO_isSome x) rfl
    (Function.update emptyStk (.inr 3) y₁.reverse) out₂ []
  rw [show Function.update (Function.update (Function.update emptyStk (.inr 3) y₁.reverse)
      (injK₂ h₂.tm.k₁) []) (.inr 4) (out₂.reverse.map (id ∘ h₂.outputAlphabet) ++ []) =
      Function.update (Function.update (Function.update emptyStk (.inr 3) y₁.reverse)
        (.inr 4) y₂.reverse) (.inr 5) [] from by
      funext j; rcases j with ((_ | k) | j) <;> [rfl; skip; (fin_cases j <;>
        simp [emptyStk, injK₂, Function.update, out₂, y₂, ← List.map_reverse, Fin.ext_iff,
          -dite_eq_right_iff])]
      by_cases hk : k = h₂.tm.k₁ <;> [ (subst hk; simp [emptyStk, injK₂]);
        simp [emptyStk, injK₂, Function.update, hk, -dite_eq_right_iff] ]] at hp6
  have hp7 := exists_oracleMoveStmt tm' orcHost (.inr 4) (.inr 5) (mt Sum.inr.inj (by decide))
    Sum.inr id gP sP v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (.inr 5) (some (.inr 6)) dBC
    (fun x ↦ sampleOptO_isSome (Sum.inr x)) (fun x ↦ sampleOptO_isSome x) rfl
    (Function.update emptyStk (.inr 3) y₁.reverse) y₂.reverse []
  rw [show Function.update (Function.update (Function.update emptyStk (.inr 3) y₁.reverse)
      (.inr 4) []) (.inr 5) (y₂.reverse.reverse.map (id ∘ Sum.inr) ++ []) =
      Function.update (Function.update emptyStk (.inr 3) y₁.reverse) (.inr 5) (y₂.map Sum.inr)
      from by funext j; rcases j with ((_ | _) | j) <;>
        [rfl; rfl; (fin_cases j <;> simp [emptyStk, Fin.ext_iff])], List.length_reverse] at hp7
  have hp8 := exists_oracleMoveStmt tm' orcHost (.inr 3) (.inr 5) (mt Sum.inr.inj (by decide))
    Sum.inl id gP sP v₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (.inr 6) none dBC
    (fun x ↦ sampleOptO_isSome (Sum.inl x)) (fun x ↦ sampleOptO_isSome x) rfl
    emptyStk y₁.reverse (y₂.map Sum.inr)
  rw [show Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
      (y₁.reverse.reverse.map (id ∘ Sum.inl) ++ y₂.map Sum.inr) =
      Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) from by
      funext j; rcases j with ((_ | _) | j) <;>
        [rfl; rfl; (fin_cases j <;> simp [emptyStk, Fin.ext_iff])], List.length_reverse] at hp8
  refine oracleOutputsInTimeOfExists tm' orcHost L (y₁.map Sum.inl ++ y₂.map Sum.inr)
    (pTime.eval L.length) ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ by rcases j with ((_ | _) | j) <;>
      [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ by rcases j with ((_ | _) | j) <;>
      [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]⟩ ?_
  rcases hp2 with ⟨s2, hit2, hco2⟩; rcases hp5 with ⟨s5, hit5, hco5⟩
  have hc1 := hco2.trans (Nat.mul_le_mul_right _ hout₁.cost_le_m)
  have hc2 := hco5.trans (Nat.mul_le_mul_right _ hout₂.cost_le_m)
  rw [show (ea a).length = L.length from rfl] at hc1 hc2
  have h01 := exists_oracleRun_trans tm' orcHost hp0 hp1
  have h34 := exists_oracleRun_trans tm' orcHost hp3 hp4
  have h68 := exists_oracleRun_trans tm' orcHost (exists_oracleRun_trans tm' orcHost hp6 hp7) hp8
  rcases oracleRun_chain3 tm' orcHost (oracleRun_chain3 tm' orcHost
    ⟨_, h01.choose_spec.2⟩ ⟨s2, hit2, hc1⟩ ⟨_, h34.choose_spec.2⟩)
    ⟨s5, hit5, hc2⟩ ⟨_, h68.choose_spec.2⟩ with ⟨s, hit, hco⟩
  have hy₁Len : out₁.length ≤ B₁.eval L.length := by
    simpa [out₁, B₁, L, mul_comm] using hout₁.length_le
  have hy₂Len : out₂.length ≤ B₂.eval L.length := by
    simpa [out₂, B₂, L, mul_comm] using hout₂.length_le
  have : out₁.length = y₁.length ∧ out₂.length = y₂.length := by simp [out₁, out₂]
  have hpoly : pTime.eval L.length = 3 * L.length + 7 + 2 * B₁.eval L.length +
      2 * B₂.eval L.length + h₁.time.eval L.length * (3 * B₁.eval L.length + 10) +
      h₂.time.eval L.length * (3 * B₂.eval L.length + 10) := by simp [pTime]
  exact ⟨s, hit, hco.trans (by omega)⟩

end Turing

namespace Computability

open Turing

/-- Closure of `ComputableInPolyTimeWithOracle` under sequential composition. -/
theorem ComputableInPolyTimeWithOracle.comp {α β γ αΓ βΓ γΓ qΓ aΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {oracle : List qΓ → List aΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTimeWithOracle ea eb oracle f)
    (hg : ComputableInPolyTimeWithOracle eb ec oracle g) :
    ComputableInPolyTimeWithOracle ea ec oracle (g ∘ f) :=
  let ⟨Mf⟩ := hf; let ⟨Mg⟩ := hg; ⟨Mf.comp Mg⟩

/-- Closure of `ComputableInPolyTimeWithOracle` under Cartesian pairing into `encodeProdList`. -/
theorem ComputableInPolyTimeWithOracle.prodMk {α β γ αΓ βΓ γΓ qΓ aΓ : Type}
    [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {oracle : List qΓ → List aΓ} {f₁ : α → β} {f₂ : α → γ}
    (h₁ : ComputableInPolyTimeWithOracle ea eb oracle f₁)
    (h₂ : ComputableInPolyTimeWithOracle ea ec oracle f₂) :
    ComputableInPolyTimeWithOracle ea (encodeProdList eb ec) oracle (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := Fintype.ofFinite βΓ; let _ := Fintype.ofFinite γΓ
  rcases h₁ with ⟨M₁⟩; rcases h₂ with ⟨M₂⟩
  exact ⟨M₁.prodMk M₂⟩

end Computability
