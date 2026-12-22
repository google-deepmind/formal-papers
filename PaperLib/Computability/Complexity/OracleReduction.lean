module

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.SharpP

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Oracle Reduction Combinators, Transitivity, and Polynomial-Time Binary Arithmetic

Compositional infrastructure for polynomial-time oracle multi-stack Turing machines
(`Computability.ComputableInPolyTimeWithOracle`), polynomial-time Turing reductions
(`Computability.PolyTimeTuringReducibleFun`), `#P`-hardness transfer (`Computability.IsSharpPHard`),
polynomial-time arithmetic on LSB-first binary encodings (`Computability.encodeBinaryNat`), and
injective nonnegative rational encodings (`Computability.encodeNonnegRat`).

## References

* Weiming Feng, Yucheng Fu, Minji Yang, Anqi Zhang, *On Computing Total Variation Distance
  Between Mixtures of Product Distributions*, arXiv:2605.03839 (2026) (source licensed under CC
  BY 4.0).
-/
public section
namespace Computability
open Turing StateTransition
/-! ### Section 1: Internal `OracleFinTM2` Splicing Primitives -/
private abbrev Orc (tm : OracleFinTM2) := List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)
private abbrev OracleRunReach (tm : OracleFinTM2) (orc : Orc tm) (c₁ c₂ : tm.Cfg) (m : ℕ) : Prop :=
  ∃ s, (flip bind (tm.stepCfg orc))^[s] (some c₁) = some c₂ ∧ tm.runCost orc s c₁ ≤ m
private noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none
private lemma sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]
private lemma tmCfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*} {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩
private lemma iter_bind_none {α : Type*} (f : α → Option α) : ∀ t, (flip bind f)^[t] none = none
  | 0 => rfl | t + 1 => by rw [Function.iterate_succ_apply]; exact iter_bind_none f t
private lemma oracleStep_one (tm : OracleFinTM2) (orc : Orc tm) {c c' : tm.Cfg} {cost : ℕ}
    (h : tm.step orc c = some (c', cost)) :
    (flip bind (tm.stepCfg orc))^[1] (some c) = some c' ∧ tm.runCost orc 1 c = cost :=
  ⟨by rw [Function.iterate_one]; simp [flip, OracleFinTM2.stepCfg_def, h],
   by rw [OracleFinTM2.runCost_step_some _ _ _ h, OracleFinTM2.runCost_zero, add_zero]⟩
private lemma oracleRun_append (tm : OracleFinTM2) (orc : Orc tm) {c₁ c₂ c₃ : tm.Cfg} {s₁ s₂ : ℕ}
    (h₁ : (flip bind (tm.stepCfg orc))^[s₁] (some c₁) = some c₂)
    (h₂ : (flip bind (tm.stepCfg orc))^[s₂] (some c₂) = some c₃) :
    (flip bind (tm.stepCfg orc))^[s₂ + s₁] (some c₁) = some c₃ ∧
      tm.runCost orc (s₂ + s₁) c₁ = tm.runCost orc s₁ c₁ + tm.runCost orc s₂ c₂ := by
  refine ⟨by rw [Function.iterate_add_apply, h₁, h₂], ?_⟩; induction s₁ generalizing c₁ with
  | zero => obtain rfl := Option.some.inj h₁; simp
  | succ s₁ ih =>
    rw [Function.iterate_succ_apply] at h₁; rcases hs : tm.step orc c₁ with _ | ⟨c₁', cost⟩
    · rw [show flip bind (tm.stepCfg orc) (some c₁) = none by
        simp [flip, OracleFinTM2.stepCfg_def, hs], iter_bind_none] at h₁; cases h₁
    · rw [show flip bind (tm.stepCfg orc) (some c₁) = some c₁' by
        simp [flip, OracleFinTM2.stepCfg_def, hs]] at h₁
      rw [show s₂ + (s₁ + 1) = (s₂ + s₁) + 1 by omega, OracleFinTM2.runCost_step_some _ _ _ hs,
        OracleFinTM2.runCost_step_some _ _ _ hs, ih h₁]; omega
private lemma oracleChain {tm : OracleFinTM2} {orc : Orc tm} {c₁ c₂ c₃ : tm.Cfg} {m₁ m₂ : ℕ}
    (h₁ : OracleRunReach tm orc c₁ c₂ m₁) (h₂ : OracleRunReach tm orc c₂ c₃ m₂) :
    OracleRunReach tm orc c₁ c₃ (m₁ + m₂) := let ⟨s₁, he₁, _⟩ := h₁; let ⟨s₂, he₂, _⟩ := h₂
  let ⟨he, _⟩ := oracleRun_append tm orc he₁ he₂; ⟨s₂ + s₁, he, by omega⟩
private lemma oracleStepBound {tm : OracleFinTM2} {orc : Orc tm} {c c' : tm.Cfg} {cost : ℕ}
    (h : tm.step orc c = some (c', cost)) : OracleRunReach tm orc c c' cost :=
  let ⟨he, hc⟩ := oracleStep_one tm orc h; ⟨1, he, hc.le⟩
private lemma oracleStep_inl (tm : OracleFinTM2) (orc : Orc tm) (lbl : tm.Λ) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) (stmt : TM2.Stmt tm.Γ tm.Λ tm.σ) (hm : tm.m lbl = .inl stmt) :
    tm.step orc ⟨some lbl, v, S⟩ =
      some (@TM2.stepAux tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq stmt v S, 1) := by
  rw [OracleFinTM2.step_def]; dsimp only; rw [hm]
private lemma oracleStep_inr (tm : OracleFinTM2) (orc : Orc tm) (lbl next : tm.Λ) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) (hm : tm.m lbl = .inr next) : tm.step orc ⟨some lbl, v, S⟩ =
      some (⟨some next, v, @Function.update tm.K (fun k ↦ List (tm.Γ k)) tm.kDecidableEq
        (@Function.update tm.K (fun k ↦ List (tm.Γ k)) tm.kDecidableEq S tm.kQuery [])
        tm.kAns (orc (S tm.kQuery))⟩, 1 + (orc (S tm.kQuery)).length) := by
  rw [OracleFinTM2.step_def]; dsimp only; rw [hm]
private lemma initList_stk_self (tm : OracleFinTM2) (L : List (tm.Γ tm.k₀)) :
    (tm.initList L).stk tm.k₀ = L := by
  let _ := tm.kDecidableEq; change (if h : tm.k₀ = tm.k₀ then _ else []) = L; simp
private lemma initList_stk_ne (tm : OracleFinTM2) (L : List (tm.Γ tm.k₀)) {k : tm.K}
    (hk : k ≠ tm.k₀) : (tm.initList L).stk k = [] := by
  let _ := tm.kDecidableEq; change (if h : k = tm.k₀ then _ else []) = []; simp [hk]
private lemma haltList_stk_self (tm : OracleFinTM2) (L : List (tm.Γ tm.k₁)) :
    (tm.haltList L).stk tm.k₁ = L := by
  let _ := tm.kDecidableEq; change (if h : tm.k₁ = tm.k₁ then _ else []) = L; simp
private lemma haltList_stk_ne (tm : OracleFinTM2) (L : List (tm.Γ tm.k₁)) {k : tm.K}
    (hk : k ≠ tm.k₁) : (tm.haltList L).stk k = [] := by
  let _ := tm.kDecidableEq; change (if h : k = tm.k₁ then _ else []) = []; simp [hk]
private lemma oracleInitList_eq (tm : OracleFinTM2) (L : List (tm.Γ tm.k₀)) (c₀ : tm.Cfg)
    (hl : c₀.l = some tm.main) (hv : c₀.var = tm.initialState) (hs₀ : c₀.stk tm.k₀ = L)
    (hso : ∀ k, k ≠ tm.k₀ → c₀.stk k = []) : tm.initList L = c₀ :=
  tmCfg_ext hl.symm hv.symm fun k ↦ by
    by_cases hk : k = tm.k₀; · (subst hk; simp [initList_stk_self, hs₀])
    simp [initList_stk_ne tm L hk, hso k hk]
private lemma oracleHaltList_eq (tm : OracleFinTM2) (L' : List (tm.Γ tm.k₁)) (c₁ : tm.Cfg)
    (hl : c₁.l = none) (hv : c₁.var = tm.initialState) (hs₁ : c₁.stk tm.k₁ = L')
    (hso : ∀ k, k ≠ tm.k₁ → c₁.stk k = []) : tm.haltList L' = c₁ :=
  tmCfg_ext hl.symm hv.symm fun k ↦ by
    by_cases hk : k = tm.k₁; · (subst hk; simp [haltList_stk_self, hs₁])
    simp [haltList_stk_ne tm L' hk, hso k hk]
private def oPushBound (tm : OracleFinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ match tm.m l with | .inl s => s.pushBound | .inr _ => 0
private lemma oracleStep_stk_le (tm : OracleFinTM2) (orc : Orc tm) {c c' : tm.Cfg} {cost : ℕ}
    (h : tm.step orc c = some (c', cost)) (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + cost * max (oPushBound tm) 1 := by
  let _ := tm.kDecidableEq; let _ := tm.ΛFin; rcases c with ⟨_ | lbl, v, S⟩
  · simp [OracleFinTM2.step_def] at h
  rcases hm : tm.m lbl with stmt | next
  · rw [oracleStep_inl tm orc lbl v S stmt hm] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); have := stmt.length_stepAux_stk_le v S k
    have hbd : stmt.pushBound ≤ oPushBound tm := by
      have hle := Finset.le_sup (f := fun l' ↦
        match tm.m l' with | .inl s => s.pushBound | .inr _ => 0) (Finset.mem_univ lbl)
      rw [hm] at hle; exact hle
    have := le_max_left (oPushBound tm) 1; dsimp only; omega
  · rw [oracleStep_inr tm orc lbl next v S hm] at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; dsimp only
    have := Nat.le_mul_of_pos_right (1 + (orc (S tm.kQuery)).length)
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right (oPushBound tm) 1))
    by_cases hka : k = tm.kAns; · (subst hka; simp only [Function.update_self]; omega)
    rw [Function.update_of_ne hka]; by_cases hkq : k = tm.kQuery; · (subst hkq; simp)
    rw [Function.update_of_ne hkq]; omega
private def oLiftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type} (injK : K → K')
    (injΛ : Λ → Λ') (onHalt : Option Λ') (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (f ∘ getσ) (oLiftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q => .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o))
      (oLiftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q => .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o))
      (oLiftStmt injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (oLiftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ => .branch (c ∘ getσ)
      (oLiftStmt injK injΛ onHalt getσ setσ q₁) (oLiftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (injΛ ∘ l ∘ getσ)
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt
private def oLiftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type} (injK : K → K')
    (injΛ : Λ → Λ') (onHalt : Option Λ') (mkσ : σ → σ')
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩
private lemma stepAux_oLiftStmt {K K' : Type} [DecidableEq K] [DecidableEq K'] {Γ' : K' → Type}
    {Λ Λ' σ σ' : Type} (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ') (getσ : σ' → σ)
    (setσ : σ' → σ → σ') (mkσ : σ → σ') (hget : ∀ v, getσ (mkσ v) = v)
    (hset : ∀ v w, setσ (mkσ v) w = mkσ w) (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (oLiftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      oLiftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push _ _ _ ih =>
    simp only [oLiftStmt, TM2.stepAux, Function.comp_apply, hget, hgetStk, hupdStk]; exact ih v _
  | peek _ _ _ ih => simp only [oLiftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop _ _ _ ih => simp only [oLiftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load _ _ ih => simp only [oLiftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c _ _ ih₁ ih₂ => simp only [oLiftStmt, TM2.stepAux, Function.comp_apply, hget]
                            cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto _ => simp [oLiftStmt, TM2.stepAux, oLiftCfg, hget]
  | halt => cases onHalt <;> rfl
private lemma iterate_finTM2_in_oracle (tm' : OracleFinTM2) (orc : Orc tm') {K Λ σ : Type}
    [DecidableEq K] (injK : K → tm'.K) (injΛ : Λ → tm'.Λ) (onHalt : Option tm'.Λ)
    (getσ : tm'.σ → σ) (setσ : tm'.σ → σ → tm'.σ) (mkσ : σ → tm'.σ)
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (tm'.Γ (injK k))) → ∀ k', List (tm'.Γ k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ tm'.Γ (injK k)) Λ σ)
    (hM : ∀ l, tm'.m (injΛ l) = .inl (oLiftStmt injK injΛ onHalt getσ setσ (M₀ l))) (t : ℕ)
    {c c' : TM2.Cfg (fun k ↦ tm'.Γ (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (tm'.stepCfg orc))^[t] (some (oLiftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (oLiftCfg injK injΛ onHalt mkσ mkStk c') ∧
      tm'.runCost orc t (oLiftCfg injK injΛ onHalt mkσ mkStk c) = t := by
  let _ := tm'.kDecidableEq; induction t generalizing c with
  | zero => obtain rfl := Option.some.inj ht; exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply] at ht; rcases c with ⟨_ | l, v, S⟩
    · change (flip bind (TM2.step M₀))^[t] none = some c' at ht; rw [iter_bind_none] at ht; cases ht
    · have hst : tm'.step orc (oLiftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (oLiftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S), 1) := by
        dsimp only [oLiftCfg]; rw [oracleStep_inl tm' orc (injΛ l) _ _ _ (hM l)]
        exact congrArg (fun x ↦ some (x, 1)) (stepAux_oLiftStmt injK injΛ onHalt getσ setσ mkσ
          hget hset mkStk hgetStk hupdStk (M₀ l) v S)
      obtain ⟨he₁, _⟩ := oracleStep_one tm' orc hst; obtain ⟨he₂, _⟩ := ih ht
      obtain ⟨he, _⟩ := oracleRun_append tm' orc he₁ he₂; exact ⟨he, by omega⟩
private lemma iterate_oracle_step_sim (M₀ tm' : OracleFinTM2) (orc₀ : Orc M₀) (orc' : Orc tm')
    (liftC : M₀.Cfg → tm'.Cfg) (hstep : ∀ c c₁ cost, M₀.step orc₀ c = some (c₁, cost) →
      tm'.step orc' (liftC c) = some (liftC c₁, cost))
    (t : ℕ) {c c' : M₀.Cfg} (ht : (flip bind (M₀.stepCfg orc₀))^[t] (some c) = some c') :
    (flip bind (tm'.stepCfg orc'))^[t] (some (liftC c)) = some (liftC c') ∧
      tm'.runCost orc' t (liftC c) = M₀.runCost orc₀ t c := by
  induction t generalizing c with
  | zero => obtain rfl := Option.some.inj ht; exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply] at ht; rcases hs₀ : M₀.step orc₀ c with _ | ⟨c₁, cost⟩
    · rw [show flip bind (M₀.stepCfg orc₀) (some c) = none by
        simp [flip, OracleFinTM2.stepCfg_def, hs₀], iter_bind_none] at ht; cases ht
    · rw [show flip bind (M₀.stepCfg orc₀) (some c) = some c₁ by
        simp [flip, OracleFinTM2.stepCfg_def, hs₀]] at ht
      obtain ⟨he₁, _⟩ := oracleStep_one tm' orc' (hstep c c₁ cost hs₀); obtain ⟨he₂, _⟩ := ih ht
      obtain ⟨he, _⟩ := oracleRun_append tm' orc' he₁ he₂
      rw [OracleFinTM2.runCost_step_some _ _ _ hs₀]; exact ⟨he, by omega⟩
private def oTransferStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (kSrc kDst : K)
    (tr : Γ kSrc → Γ kDst) (getOpt : σ → Option (Γ kDst)) (setOpt : σ → Option (Γ kDst) → σ)
    (resetOpt : σ → σ) (lLoop : Λ) (onEmpty : Option Λ) (dOpt : Option (Γ kDst)) :
    TM2.Stmt Γ Λ σ := match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d => .pop kSrc (fun s o ↦ setOpt s (o.map tr)) (.branch (fun s ↦ (getOpt s).isSome)
      (.push kDst (fun s ↦ (getOpt s).getD d) (.load resetOpt (.goto fun _ ↦ lLoop)))
      (.load resetOpt (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))
private lemma oTransferStmt_eval (tm : OracleFinTM2) (orc : Orc tm) (kSrc kDst : tm.K)
    (hne : kSrc ≠ kDst) {tr : tm.Γ kSrc → tm.Γ kDst} {getOpt : tm.σ → Option (tm.Γ kDst)}
    {setOpt : tm.σ → Option (tm.Γ kDst) → tm.σ} {resetOpt : tm.σ → tm.σ} (v : tm.σ)
    (hget_some : ∀ x, getOpt (setOpt v (some x)) = some x)
    (hget_none : getOpt (setOpt v none) = none) (hreset : ∀ o, resetOpt (setOpt v o) = v)
    (lLoop : tm.Λ) {onEmpty : Option tm.Λ} {dOpt : Option (tm.Γ kDst)}
    (hdOpt : ∀ _ : tm.Γ kDst, dOpt.isSome)
    (hM : tm.m lLoop = .inl (oTransferStmt kSrc kDst tr getOpt setOpt resetOpt lLoop onEmpty dOpt))
    (S₀ : ∀ k, List (tm.Γ k)) (u : List (tm.Γ kSrc)) (acc : List (tm.Γ kDst)) :
    OracleRunReach tm orc ⟨some lLoop, v, Function.update (Function.update S₀ kSrc u) kDst acc⟩
      ⟨onEmpty, v, Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩
      (u.length + 1) := by
  let _ := tm.kDecidableEq; have hstk_eq : ∀ a b k,
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc; · (subst hk1; simp [hne])
    · by_cases hk2 : k = kDst <;> [subst hk2; skip] <;> simp [*]
  rcases hd : dOpt with _ | d
  · rcases u with _ | ⟨x, _⟩
    · rcases acc with _ | ⟨y, _⟩
      · refine oracleStepBound ?_; rw [oracleStep_inl tm orc lLoop _ _ _ hM, hd]
        cases onEmpty <;> rfl
      · have h := hdOpt y; rw [hd] at h; cases h
    · have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine oracleStepBound ?_; rw [oracleStep_inl tm orc lLoop _ _ _ hM, hd]
      dsimp only [oTransferStmt, TM2.stepAux]; rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        hreset, List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg (fun c ↦ some (c, 1)) (tmCfg_ext rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      have hst : tm.step orc
          ⟨some lLoop, v, Function.update (Function.update S₀ kSrc (x :: xs)) kDst acc⟩ =
          some (⟨some lLoop, v, Function.update (Function.update S₀ kSrc xs) kDst
            (tr x :: acc)⟩, 1) := by
        rw [oracleStep_inl tm orc lLoop _ _ _ hM, hd]; dsimp only [oTransferStmt, TM2.stepAux]
        rw [Function.update_of_ne hne, Function.update_self]
        simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
          Option.getD_some, hreset]
        refine congrArg (fun c ↦ some (c, 1)) (tmCfg_ext rfl rfl fun k ↦ ?_); dsimp only
        rw [funext (hstk_eq (x :: xs) acc), Function.update_self, Function.update_idem]; rfl
      obtain ⟨s, he, _⟩ := oracleChain (oracleStepBound hst) (ih (tr x :: acc))
      exact ⟨s, he, by omega⟩
private def oClearStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (kSrc : K) (getFlag : σ → Bool)
    (setFlag : σ → Bool → σ) (resetFlag : σ → σ) (lLoop : Λ) (onEmpty : Option Λ) :
    TM2.Stmt Γ Λ σ := .pop kSrc (fun s o ↦ setFlag s o.isSome) (.branch getFlag
      (.load resetFlag (.goto fun _ ↦ lLoop))
      (.load resetFlag (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))
private lemma oClearStmt_eval (tm : OracleFinTM2) (orc : Orc tm) (kSrc : tm.K)
    {getFlag : tm.σ → Bool} {setFlag : tm.σ → Bool → tm.σ} {resetFlag : tm.σ → tm.σ} (v : tm.σ)
    (hflag : ∀ b, getFlag (setFlag v b) = b) (hreset : ∀ b, resetFlag (setFlag v b) = v)
    (lLoop : tm.Λ) {onEmpty : Option tm.Λ}
    (hM : tm.m lLoop = .inl (oClearStmt kSrc getFlag setFlag resetFlag lLoop onEmpty))
    (S₀ : ∀ k, List (tm.Γ k)) (u : List (tm.Γ kSrc)) :
    OracleRunReach tm orc ⟨some lLoop, v, Function.update S₀ kSrc u⟩
      ⟨onEmpty, v, Function.update S₀ kSrc []⟩ (u.length + 1) := by
  let _ := tm.kDecidableEq; have hstep : ∀ w k,
      Function.update (Function.update S₀ kSrc w) kSrc w.tail k = Function.update S₀ kSrc w.tail k
    := fun w k ↦ by by_cases hk : k = kSrc <;> [subst hk; skip] <;> simp [*]
  induction u with
  | nil =>
    refine oracleStepBound ?_; rw [oracleStep_inl tm orc lLoop _ _ _ hM]
    dsimp only [oClearStmt, TM2.stepAux]
    rw [Function.update_self, List.head?_nil, Option.isSome_none, hflag, Bool.cond_false, hreset]
    cases onEmpty <;> exact congrArg (fun c ↦ some (c, 1)) (tmCfg_ext rfl rfl (hstep []))
  | cons x xs ih =>
    have hst : tm.step orc ⟨some lLoop, v, Function.update S₀ kSrc (x :: xs)⟩ =
        some (⟨some lLoop, v, Function.update S₀ kSrc xs⟩, 1) := by
      rw [oracleStep_inl tm orc lLoop _ _ _ hM]; dsimp only [oClearStmt, TM2.stepAux]
      rw [Function.update_self, List.head?_cons, Option.isSome_some, hflag, Bool.cond_true, hreset]
      exact congrArg (fun c ↦ some (c, 1)) (tmCfg_ext rfl rfl (hstep (x :: xs)))
    obtain ⟨s, he, _⟩ := oracleChain (oracleStepBound hst) ih
    exact ⟨s, he, by simp only [List.length_cons]; omega⟩
private noncomputable def oracleOutputsOfExists (tm : OracleFinTM2) (orc : Orc tm) (L) (L') (m : ℕ)
    (h : OracleRunReach tm orc (tm.initList L) (tm.haltList L') m) :
    OracleTM2OutputsInTime tm orc L (some L') m :=
  ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
private def mkSumStk {K₁ K₂ A : Type} {Γ : (K₁ ⊕ K₂) ⊕ A → Type}
    (f₁ : ∀ k, List (Γ (.inl (.inl k)))) (f₂ : ∀ k, List (Γ (.inl (.inr k))))
    (f₃ : ∀ a, List (Γ (.inr a))) : ∀ j, List (Γ j)
  | .inl (.inl j) => f₁ j | .inl (.inr j) => f₂ j | .inr a => f₃ a
private lemma mkSumStk_upd_inl_inl {K₁ K₂ A : Type} [DecidableEq K₁] [DecidableEq K₂]
    [DecidableEq A] {Γ : (K₁ ⊕ K₂) ⊕ A → Type} (S) (f₂) (f₃) (k : K₁) (u) :
    Function.update (mkSumStk (Γ := Γ) S f₂ f₃) (.inl (.inl k)) u =
      mkSumStk (Function.update S k u) f₂ f₃ := by
  funext j; rcases j with ((k' | _) | _) <;> try rfl
  by_cases hk : k' = k <;> [subst hk; skip] <;> simp [ne_eq, mkSumStk, *]
private lemma mkSumStk_upd_inl_inr {K₁ K₂ A : Type} [DecidableEq K₁] [DecidableEq K₂]
    [DecidableEq A] {Γ : (K₁ ⊕ K₂) ⊕ A → Type} (f₁) (S) (f₃) (k : K₂) (u) :
    Function.update (mkSumStk (Γ := Γ) f₁ S f₃) (.inl (.inr k)) u =
      mkSumStk f₁ (Function.update S k u) f₃ := by
  funext j; rcases j with ((_ | k') | _) <;> try rfl
  by_cases hk : k' = k <;> [subst hk; skip] <;> simp [ne_eq, mkSumStk, *]
private lemma upd_self_eq {α : Type*} [DecidableEq α] {β : α → Type*} {f : ∀ a, β a} {a : α}
    {x : β a} (h : f a = x) : Function.update f a x = f := by rw [← h, Function.update_eq_self]
private lemma upd_redundant_zero {α : Type*} [DecidableEq α] {β : α → Type*} (f : ∀ a, β a)
    {a b : α} {x : β a} {y : β b} (hb : f b = y) :
    Function.update (Function.update f b y) a x = Function.update f a x := by rw [upd_self_eq hb]
/-! ### Section 2: Single-Query Oracle Reduction, Transitivity, and `#P`-Hardness Transfer -/
private abbrev SingleQK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 5
private abbrev SingleQΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 6
private abbrev singleQΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (αΓ qΓ aΓ : Type) :
    SingleQK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k
  | .inr 0 => αΓ | .inr 1 | .inr 2 => qΓ | .inr 3 | .inr 4 => aΓ
private abbrev SingleQScratch (αΓ qΓ aΓ Γ₂₀ : Type) := Option ((αΓ ⊕ qΓ) ⊕ aΓ ⊕ Γ₂₀)
/-- Single-query oracle reduction combinator for `f x = post (x, oracle (qFn x))` when `qFn` and
`post` run in deterministic polynomial time and `(oracle (qFn x)).length` is poly-bounded. -/
theorem ComputableInPolyTimeWithOracle.of_singleQuery
    {α γ αΓ γΓ qΓ aΓ : Type} [Finite αΓ] [Finite qΓ] [Finite aΓ]
    {ea : α → List αΓ} {ec : γ → List γΓ} (oracle : List qΓ → List aΓ) {qFn : α → List qΓ}
    {post : α × List aΓ → γ} {f : α → γ} (hq : ComputableInPolyTime ea (id : List qΓ → List qΓ) qFn)
    (hpost : ComputableInPolyTime (encodeProdList ea (id : List aΓ → List aΓ)) ec post)
    (hans : ∃ pAns : Polynomial ℕ, ∀ x, (oracle (qFn x)).length ≤ pAns.eval (ea x).length)
    (hf : ∀ x, f x = post (x, oracle (qFn x))) :
    ComputableInPolyTimeWithOracle ea ec oracle f := by
  let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite qΓ; let _ := Fintype.ofFinite aΓ
  rcases computableInPolyTime_iff.mp ((computableInPolyTime_id ea).prodMk hq) with ⟨M₁⟩
  rcases computableInPolyTime_iff.mp hpost with ⟨M₂⟩; rcases hans with ⟨pAns, hpAns⟩
  let _ := M₁.tm.kDecidableEq; let _ := M₂.tm.kDecidableEq; let _ := M₁.tm.kFin; let _ := M₂.tm.kFin
  let _ := M₁.tm.ΛFin; let _ := M₂.tm.ΛFin; let _ := M₁.tm.σFin; let _ := M₂.tm.σFin
  let _ := M₁.tm.Γk₀Fin; let _ := M₂.tm.Γk₀Fin; let Λ' := SingleQΛ M₁.tm.Λ M₂.tm.Λ
  let Γ' := singleQΓ M₁.tm.Γ M₂.tm.Γ αΓ qΓ aΓ
  let Scratch := SingleQScratch αΓ qΓ aΓ (M₂.tm.Γ M₂.tm.k₀); let σ' := M₁.tm.σ × M₂.tm.σ × Scratch
  let v₀ : σ' := (M₁.tm.initialState, M₂.tm.initialState, none); let clr : σ' → σ' := fun _ ↦ v₀
  let mkScr (u : Scratch) : σ' := (M₁.tm.initialState, M₂.tm.initialState, u)
  let injK₁ (k : M₁.tm.K) : SingleQK M₁.tm.K M₂.tm.K := .inl (.inl k)
  let injK₂ (k : M₂.tm.K) : SingleQK M₁.tm.K M₂.tm.K := .inl (.inr k)
  let injΛ₁ (l : M₁.tm.Λ) : Λ' := .inl (.inl l); let injΛ₂ (l : M₂.tm.Λ) : Λ' := .inl (.inr l)
  let splitStmt : TM2.Stmt Γ' Λ' σ' :=
    let go0 : TM2.Stmt Γ' Λ' σ' := .load clr (.goto fun _ ↦ .inr 0);
    .pop (injK₁ M₁.tm.k₁) (fun _ o ↦ mkScr (o.map (Sum.inl ∘ M₁.outputAlphabet)))
      (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
        (.branch (fun s ↦ match s.2.2 with | some (.inl (.inl _)) => true | _ => false)
          (match sampleOpt αΓ with | none => go0 | some da => (.push (.inr 0)
            (fun s ↦ match s.2.2 with | some (.inl (.inl a)) => a | _ => da) go0))
          (match sampleOpt qΓ with | none => go0 | some dq => (.push (.inr 1)
            (fun s ↦ match s.2.2 with | some (.inl (.inr q)) => q | _ => dq) go0)))
        (.load clr (.goto fun _ ↦ .inr 1)))
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' ⊕ Λ' := fun
    | .inl (.inl l) => .inl <|
      oLiftStmt injK₁ injΛ₁ (some (.inr 0)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (M₁.tm.m l)
    | .inr 0 => .inl splitStmt
    | .inr 1 => .inl <| oTransferStmt (.inr 1) (.inr 2) id
      (fun s ↦ match s.2.2 with | some (.inl (.inr q)) => some q | _ => none)
      (fun _ o ↦ mkScr (o.map (Sum.inl ∘ Sum.inr))) clr (.inr 1) (some (.inr 2)) (sampleOpt qΓ)
    | .inr 2 => .inr (.inr 3)
    | .inr 3 => .inl <| oTransferStmt (.inr 3) (.inr 4) id
      (fun s ↦ match s.2.2 with | some (.inr (.inl b)) => some b | _ => none)
      (fun _ o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) clr (.inr 3) (some (.inr 4)) (sampleOpt aΓ)
    | .inr 4 => .inl <| oTransferStmt (.inr 4) (injK₂ M₂.tm.k₀) (M₂.inputAlphabet.symm ∘ Sum.inr)
      (fun s ↦ match s.2.2 with | some (.inr (.inr z)) => some z | _ => none)
      (fun _ o ↦ mkScr (o.map (Sum.inr ∘ Sum.inr))) clr (.inr 4) (some (.inr 5)) (sampleOpt _)
    | .inr 5 => .inl <| oTransferStmt (.inr 0) (injK₂ M₂.tm.k₀) (M₂.inputAlphabet.symm ∘ Sum.inl)
      (fun s ↦ match s.2.2 with | some (.inr (.inr z)) => some z | _ => none)
      (fun _ o ↦ mkScr (o.map (Sum.inr ∘ Sum.inr))) clr (.inr 5) (some (injΛ₂ M₂.tm.main))
      (sampleOpt _)
    | .inl (.inr l) => .inl <|
      oLiftStmt injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (M₂.tm.m l)
  let pTime : Polynomial ℕ := M₁.time + Polynomial.C 2 * M₁.outputBoundPoly +
    Polynomial.C 3 * pAns + Polynomial.X + M₂.time.comp (Polynomial.X + pAns) + Polynomial.C 8
  let tm' : OracleFinTM2 :=
    { K := SingleQK M₁.tm.K M₂.tm.K, kDecidableEq := inferInstance, k₀ := injK₁ M₁.tm.k₀,
      k₁ := injK₂ M₂.tm.k₁, kQuery := .inr 2, kAns := .inr 3, Γ := Γ', Λ := Λ',
      main := injΛ₁ M₁.tm.main, σ := σ', initialState := v₀, Γk₀Fin := M₁.tm.Γk₀Fin, m := prog,
      ΓkQueryFin := inferInstanceAs (Fintype qΓ), ΓkAnsFin := inferInstanceAs (Fintype aΓ) }
  refine computableInPolyTimeWithOracle_iff.mpr
    ⟨⟨tm', M₁.inputAlphabet, M₂.outputAlphabet, Equiv.refl qΓ, Equiv.refl aΓ, pTime, fun x ↦ ?_⟩⟩
  let orc : Orc tm' := fun q ↦ oracle q
  rw [show (fun q ↦ (oracle (q.map (Equiv.refl qΓ))).map (Equiv.refl aΓ).invFun) = orc by
    funext q; simp [orc]]; refine oracleOutputsOfExists tm' orc _ _ _ ?_
  let lx := ea x; let lq := qFn x; let ans := oracle lq; let in₁ := lx.map M₁.inputAlphabet.invFun
  let out₁ := (encodeProdList ea (id : List qΓ → List qΓ) (x, lq)).map M₁.outputAlphabet.invFun
  let in₂ := (encodeProdList ea (id : List aΓ → List aΓ) (x, ans)).map M₂.inputAlphabet.invFun
  let out₂ := (ec (post (x, ans))).map M₂.outputAlphabet.invFun
  let emp : ∀ k', List (Γ' k') := fun _ ↦ []; have hout₁ := M₁.outputsFun x
  let mkStk₁ (S : ∀ k, List (M₁.tm.Γ k)) := mkSumStk (Γ := Γ') S (fun _ ↦ []) (fun _ ↦ [])
  let mkStk₂ (S : ∀ k, List (M₂.tm.Γ k)) := mkSumStk (Γ := Γ') (fun _ ↦ []) S (fun _ ↦ [])
  have hpA_raw := iterate_finTM2_in_oracle tm' orc injK₁ injΛ₁ (some (.inr 0)) (fun s ↦ s.1)
    (fun s v ↦ (v, s.2)) (fun v ↦ (v, M₂.tm.initialState, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    mkStk₁ (fun _ _ ↦ rfl) (fun S k u ↦ mkSumStk_upd_inl_inl S _ _ k u) M₁.tm.m (fun _ ↦ rfl)
    hout₁.steps hout₁.evals_in_steps
  have hpA : OracleRunReach tm' orc (tm'.initList in₁)
      ⟨some (.inr 0), v₀, Function.update emp (injK₁ M₁.tm.k₁) out₁⟩ (M₁.time.eval lx.length) := by
    have hinit : tm'.initList in₁ = oLiftCfg (Γ' := Γ') injK₁ injΛ₁ (some (.inr 0))
        (fun v ↦ (v, M₂.tm.initialState, none)) mkStk₁ (initList M₁.tm in₁) :=
      oracleInitList_eq tm' in₁ _ rfl rfl
        (by simp [tm', oLiftCfg, mkStk₁, mkSumStk, initList, injK₁]) fun j hj ↦ by
          rcases j with ((k | _) | _) <;> try rfl
          simp [oLiftCfg, mkStk₁, mkSumStk, initList, show k ≠ M₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    have hhalt : oLiftCfg (Γ' := Γ') injK₁ injΛ₁ (some (.inr 0))
        (fun v ↦ (v, M₂.tm.initialState, none)) mkStk₁ (haltList M₁.tm out₁) =
        ⟨some (.inr 0), v₀, Function.update emp (injK₁ M₁.tm.k₁) out₁⟩ :=
      tmCfg_ext (K := SingleQK M₁.tm.K M₂.tm.K) (Γ := Γ') rfl rfl fun
        | .inl (.inl k) => by by_cases hk : k = M₁.tm.k₁ <;> [subst hk; skip] <;>
            simp [ne_eq, oLiftCfg, mkStk₁, mkSumStk, haltList, emp, injK₁, *]
        | .inl (.inr _) | .inr _ => rfl
    exact ⟨hout₁.steps, by rw [hinit, ← hhalt]; exact hpA_raw.1,
      by rw [hinit, hpA_raw.2]; exact hout₁.steps_le_m⟩
  let mk3 (ra : List αΓ) (rq : List qΓ) (u) : ∀ k', List (Γ' k') := Function.update
    (Function.update (Function.update emp (.inr 0) ra) (.inr 1) rq) (injK₁ M₁.tm.k₁) u
  have hsplit_loop : ∀ (u : List (M₁.tm.Γ M₁.tm.k₁)) (ra : List αΓ) (rq : List qΓ),
      OracleRunReach tm' orc ⟨some (.inr 0), v₀, mk3 ra rq u⟩
        ⟨some (.inr 1), v₀, Function.update (Function.update emp (.inr 0)
            ((u.filterMap (Sum.getLeft? ∘ M₁.outputAlphabet)).reverse ++ ra))
          (.inr 1) ((u.filterMap (Sum.getRight? ∘ M₁.outputAlphabet)).reverse ++ rq)⟩
        (u.length + 1) := by
    intro u; induction u with
    | nil =>
      intro ra rq; refine oracleStepBound ?_; rw [oracleStep_inl tm' orc (.inr 0) _ _ splitStmt rfl]
      dsimp only [splitStmt, TM2.stepAux, mk3, clr]; rw [Function.update_self]
      simp only [List.head?_nil, Option.map_none, mkScr, Bool.cond_false,
        List.filterMap_nil, List.reverse_nil, List.nil_append]
      exact congrArg (fun c : tm'.Cfg ↦ some (c, 1)) (tmCfg_ext rfl rfl fun
        | .inl (.inl k) => by by_cases hk : k = M₁.tm.k₁ <;> simp [ne_eq, tm', emp, injK₁, hk]
        | .inl (.inr _) => rfl
        | .inr j => by fin_cases j <;> simp [ne_eq, tm', emp, injK₁, Fin.ext_iff])
    | cons z zs ih =>
      intro ra rq; rcases hz : M₁.outputAlphabet z with a | q
      · obtain ⟨da, hda⟩ := Option.isSome_iff_exists.mp (sampleOpt_isSome a)
        have hst : tm'.step orc ⟨some (.inr 0), v₀, mk3 ra rq (z :: zs)⟩ =
            some (⟨some (.inr 0), v₀, mk3 (a :: ra) rq zs⟩, 1) := by
          rw [oracleStep_inl tm' orc (.inr 0) _ _ splitStmt rfl]
          dsimp only [splitStmt, TM2.stepAux, mk3, clr]; rw [Function.update_self]
          simp only [List.head?_cons, Option.map_some, Function.comp_apply, hz, mkScr,
            Bool.cond_true, hda]; dsimp only [TM2.stepAux]
          exact congrArg (fun c : tm'.Cfg ↦ some (c, 1)) (tmCfg_ext rfl rfl fun
            | .inl (.inl k) => by by_cases hk : k = M₁.tm.k₁ <;> simp [ne_eq, tm', emp, injK₁, hk]
            | .inl (.inr _) => rfl
            | .inr j => by fin_cases j <;> simp [ne_eq, tm', emp, injK₁, Fin.ext_iff])
        obtain ⟨s, he, _⟩ := oracleChain (oracleStepBound hst) (ih (a :: ra) rq)
        simp only [List.filterMap_cons, Function.comp_apply, hz, Sum.getLeft?_inl,
          Sum.getRight?_inl, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ⟨s, he, by simp only [List.length_cons]; omega⟩
      · obtain ⟨dq, hdq⟩ := Option.isSome_iff_exists.mp (sampleOpt_isSome q)
        have hst : tm'.step orc ⟨some (.inr 0), v₀, mk3 ra rq (z :: zs)⟩ =
            some (⟨some (.inr 0), v₀, mk3 ra (q :: rq) zs⟩, 1) := by
          rw [oracleStep_inl tm' orc (.inr 0) _ _ splitStmt rfl]
          dsimp only [splitStmt, TM2.stepAux, mk3, clr]; rw [Function.update_self]
          simp only [List.head?_cons, Option.map_some, Function.comp_apply, hz, mkScr,
            Bool.cond_true, Bool.cond_false, hdq]; dsimp only [TM2.stepAux]
          exact congrArg (fun c : tm'.Cfg ↦ some (c, 1)) (tmCfg_ext rfl rfl fun
            | .inl (.inl k) => by by_cases hk : k = M₁.tm.k₁ <;> simp [ne_eq, tm', emp, injK₁, hk]
            | .inl (.inr _) => rfl
            | .inr j => by fin_cases j <;> simp [ne_eq, tm', emp, injK₁, Fin.ext_iff])
        obtain ⟨s, he, _⟩ := oracleChain (oracleStepBound hst) (ih ra (q :: rq))
        simp only [List.filterMap_cons, Function.comp_apply, hz, Sum.getLeft?_inr,
          Sum.getRight?_inr, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ⟨s, he, by simp only [List.length_cons]; omega⟩
  let baseX := Function.update emp (.inr 0) (lx.reverse : List (Γ' (.inr 0)))
  have hpB := hsplit_loop out₁ [] []; dsimp only [mk3] at hpB
  rw [upd_redundant_zero (f := Function.update emp (.inr 0) ([] : List (Γ' (.inr 0))))
        (by simp [emp]), upd_redundant_zero (f := emp) rfl,
    show out₁.filterMap (Sum.getLeft? ∘ M₁.outputAlphabet) = lx by
      simp [out₁, encodeProdList_apply, List.filterMap_append, List.filterMap_map,
        Function.comp_def, Equiv.invFun_as_coe, lx],
    show out₁.filterMap (Sum.getRight? ∘ M₁.outputAlphabet) = lq by
      simp [out₁, encodeProdList_apply, List.filterMap_append, List.filterMap_map,
        Function.comp_def, Equiv.invFun_as_coe, lq], List.append_nil, List.append_nil,
    show Function.update (Function.update emp (.inr 0) lx.reverse) (.inr 1) lq.reverse =
      Function.update (Function.update baseX (.inr 1) (lq.reverse : List (Γ' (.inr 1)))) (.inr 2) []
      by exact (upd_self_eq (by simp [emp, Fin.ext_iff])).symm] at hpB
  have hpC := oTransferStmt_eval tm' orc (.inr 1) (.inr 2) (fun h ↦ by cases Sum.inr.inj h) v₀
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (.inr 1) sampleOpt_isSome rfl baseX lq.reverse []
  rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at hpC
  have hpD : OracleRunReach tm' orc
      ⟨some (.inr 2), v₀, Function.update (Function.update baseX (.inr 1) []) (.inr 2) lq⟩
      ⟨some (.inr 3), v₀, Function.update (Function.update baseX (.inr 3)
        (ans : List (Γ' (.inr 3)))) (.inr 4) []⟩ (1 + ans.length) := by
    refine oracleStepBound ?_; rw [oracleStep_inr tm' orc (.inr 2) (.inr 3) _ _ rfl,
      show Function.update (Function.update baseX (.inr 1) []) (.inr 2) lq tm'.kQuery = lq from
        Function.update_self _ _ _]
    exact congrArg (fun c : tm'.Cfg ↦ some (c, 1 + (orc lq).length)) (tmCfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [ne_eq, tm', baseX, emp, orc, ans, Fin.ext_iff])
  have hpE := oTransferStmt_eval tm' orc (.inr 3) (.inr 4) (fun h ↦ by cases Sum.inr.inj h) v₀
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (.inr 3) sampleOpt_isSome rfl baseX ans []
  rw [List.map_id, List.append_nil,
    show Function.update (Function.update baseX (.inr 3) []) (.inr 4) ans.reverse =
      Function.update (Function.update baseX (.inr 4) (ans.reverse : List (Γ' (.inr 4))))
        (injK₂ M₂.tm.k₀) [] by
      rw [upd_redundant_zero (f := baseX) (by simp [baseX, emp, Fin.ext_iff]),
        upd_self_eq (show Function.update baseX (.inr 4)
          (ans.reverse : List (Γ' (.inr 4))) (injK₂ M₂.tm.k₀) = [] by simp [baseX, emp])]] at hpE
  have hpF := oTransferStmt_eval tm' orc (.inr 4) (injK₂ M₂.tm.k₀) (fun h ↦ nomatch h) v₀
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (.inr 4) sampleOpt_isSome rfl baseX ans.reverse []
  let in₂_ans := ans.map (M₂.inputAlphabet.symm ∘ Sum.inr)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse,
    upd_redundant_zero (f := baseX) (show baseX (.inr 4) = [] by simp [baseX, emp, Fin.ext_iff]),
    show baseX = Function.update emp (.inr 0) (lx.reverse : List (Γ' (.inr 0))) from rfl] at hpF
  have hpG := oTransferStmt_eval tm' orc (.inr 0) (injK₂ M₂.tm.k₀) (fun h ↦ nomatch h) v₀
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (.inr 5) sampleOpt_isSome rfl emp lx.reverse in₂_ans
  rw [show lx.reverse.reverse.map (M₂.inputAlphabet.symm ∘ Sum.inl) ++ in₂_ans = in₂ by
      simp [in₂, in₂_ans, encodeProdList_apply, List.map_append, List.map_map, Function.comp_def,
        Equiv.invFun_as_coe, lx], List.length_reverse] at hpG
  have hout₂ := M₂.outputsFun (x, ans); let mkσ₂ (v : M₂.tm.σ) : σ' := (M₁.tm.initialState, v, none)
  have hpH_raw := iterate_finTM2_in_oracle tm' orc injK₂ injΛ₂ none (fun s ↦ s.2.1)
    (fun s v ↦ (s.1, v, s.2.2)) mkσ₂ (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
    (fun S k u ↦ mkSumStk_upd_inl_inr _ S _ k u) M₂.tm.m (fun _ ↦ rfl) hout₂.steps
    hout₂.evals_in_steps
  have hpH : OracleRunReach tm' orc ⟨some (injΛ₂ M₂.tm.main), v₀,
      Function.update (Function.update emp (.inr 0) []) (injK₂ M₂.tm.k₀) in₂⟩
      (tm'.haltList ((ec (f x)).map M₂.outputAlphabet.invFun))
      (M₂.time.eval (lx.length + ans.length)) := by
    have hcfgH_in : (⟨some (injΛ₂ M₂.tm.main), v₀,
        Function.update (Function.update emp (.inr 0) []) (injK₂ M₂.tm.k₀) in₂⟩ : tm'.Cfg) =
        oLiftCfg (Γ' := Γ') injK₂ injΛ₂ none mkσ₂ mkStk₂ (initList M₂.tm in₂) :=
      tmCfg_ext (K := SingleQK M₁.tm.K M₂.tm.K) (Γ := Γ') rfl rfl fun
        | .inl (.inl _) => by simp [ne_eq, tm', oLiftCfg, mkStk₂, mkSumStk, emp, injK₂]
        | .inr j => by fin_cases j <;> simp [ne_eq, tm', oLiftCfg, mkStk₂, mkSumStk, emp, injK₂]
        | .inl (.inr k) => by by_cases hk : k = M₂.tm.k₀ <;> [subst hk; skip] <;>
            simp [ne_eq, tm', oLiftCfg, mkStk₂, mkSumStk, initList, emp, injK₂, *]
    have hcfgH_out : oLiftCfg (Γ' := Γ') injK₂ injΛ₂ none mkσ₂ mkStk₂ (haltList M₂.tm out₂) =
        tm'.haltList ((ec (f x)).map M₂.outputAlphabet.invFun) := by
      rw [hf x]; exact (oracleHaltList_eq tm' out₂ _ rfl rfl
        (by simp [tm', oLiftCfg, mkStk₂, mkSumStk, haltList, injK₂]) fun j hj ↦ by
          rcases j with ((_ | k) | _) <;> try rfl
          simp [oLiftCfg, mkStk₂, mkSumStk, haltList,
            show k ≠ M₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]).symm
    exact ⟨hout₂.steps, by rw [hcfgH_in, ← hcfgH_out]; exact hpH_raw.1,
      by rw [hcfgH_in, hpH_raw.2]; exact hout₂.steps_le_m.trans_eq
           (congrArg (fun n ↦ M₂.time.eval n) (length_encodeProdList _ _ _))⟩
  obtain ⟨sTot, heTot, hcTot⟩ := oracleChain
    (oracleChain (oracleChain (oracleChain (oracleChain (oracleChain hpA hpB) hpC) hpD) hpE) hpF)
    (oracleChain hpG hpH)
  have : out₁.length ≤ M₁.outputBoundPoly.eval lx.length := by
    simpa [out₁, lx, lq] using M₁.length_output_le x
  have : lq.length ≤ out₁.length := by simp [out₁, encodeProdList_apply]
  have : ans.length ≤ pAns.eval lx.length := hpAns x
  have : M₂.time.eval (lx.length + ans.length) ≤
      (M₂.time.comp (Polynomial.X + pAns)).eval lx.length := by
    rw [Polynomial.eval_comp]; refine M₂.time.monotone_eval_nat ?_; simp; omega
  refine ⟨sTot, heTot, hcTot.trans ?_⟩; change _ ≤ pTime.eval lx.length
  simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private abbrev TransK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Bool
private abbrev TransΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7
private abbrev transΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (qΓ₁ aΓ₁ : Type) :
    TransK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr false => qΓ₁ | .inr true => aΓ₁
private abbrev TransScratch (qΓ₁ aΓ₁ Γ₁A Γ₂₀ : Type) := Option (Bool ⊕ qΓ₁ ⊕ Γ₂₀ ⊕ aΓ₁ ⊕ Γ₁A)
/-- Transitivity of polynomial-time oracle computability `ComputableInPolyTimeWithOracle` when
`oracle₁` is itself computable in polynomial time with `oracle₂`. -/
theorem ComputableInPolyTimeWithOracle.trans
    {α β αΓ βΓ qΓ₁ aΓ₁ qΓ₂ aΓ₂ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {oracle₁ : List qΓ₁ → List aΓ₁} {oracle₂ : List qΓ₂ → List aΓ₂} {f : α → β}
    (h₁ : ComputableInPolyTimeWithOracle ea eb oracle₁ f)
    (h₂ : ComputableInPolyTimeWithOracle (id : List qΓ₁ → List qΓ₁)
      (id : List aΓ₁ → List aΓ₁) oracle₂ oracle₁) :
    ComputableInPolyTimeWithOracle ea eb oracle₂ f := by
  rcases computableInPolyTimeWithOracle_iff.mp h₁ with ⟨M₁⟩
  rcases computableInPolyTimeWithOracle_iff.mp h₂ with ⟨M₂⟩
  let _ := M₁.tm.kDecidableEq; let _ := M₂.tm.kDecidableEq; let _ := M₁.tm.kFin; let _ := M₂.tm.kFin
  let _ := M₁.tm.ΛFin; let _ := M₂.tm.ΛFin; let _ := M₁.tm.σFin; let _ := M₂.tm.σFin
  let _ := M₁.tm.Γk₀Fin; let _ := M₁.tm.ΓkQueryFin; let _ := M₁.tm.ΓkAnsFin
  let _ := M₂.tm.Γk₀Fin; let _ := M₂.tm.ΓkQueryFin; let _ := M₂.tm.ΓkAnsFin
  let _ : Fintype qΓ₁ := Fintype.ofEquiv _ M₁.queryAlphabet
  let _ : Fintype aΓ₁ := Fintype.ofEquiv _ M₁.answerAlphabet
  let Γ' := transΓ M₁.tm.Γ M₂.tm.Γ qΓ₁ aΓ₁; let Λ' := TransΛ M₁.tm.Λ M₂.tm.Λ
  let Scratch := TransScratch qΓ₁ aΓ₁ (M₁.tm.Γ M₁.tm.kAns) (M₂.tm.Γ M₂.tm.k₀)
  let σ' := M₁.tm.σ × M₁.tm.Λ × M₂.tm.σ × Scratch
  let v₀ : σ' := (M₁.tm.initialState, M₁.tm.main, M₂.tm.initialState, none)
  let mkState (v₁ : M₁.tm.σ) (ret : M₁.tm.Λ) (scr : Scratch) : σ' :=
    (v₁, ret, M₂.tm.initialState, scr)
  let setScr (s : σ') (scr : Scratch) : σ' := mkState s.1 s.2.1 scr
  let resetScr (s : σ') : σ' := setScr s none
  let injK₁ (k : M₁.tm.K) : TransK M₁.tm.K M₂.tm.K := .inl (.inl k)
  let injK₂ (k : M₂.tm.K) : TransK M₁.tm.K M₂.tm.K := .inl (.inr k)
  let injΛ₁ (l : M₁.tm.Λ) : Λ' := .inl (.inl l); let injΛ₂ (l : M₂.tm.Λ) : Λ' := .inl (.inr l)
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' ⊕ Λ' := fun
    | .inl (.inl l) => match M₁.tm.m l with
      | .inl stmt => .inl <|
        oLiftStmt injK₁ injΛ₁ (some (.inr 6)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) stmt
      | .inr next => .inl <|
        .load (fun s ↦ (s.1, next, M₂.tm.initialState, none)) (.goto fun _ ↦ .inr 0)
    | .inr 0 => .inl <| oTransferStmt (injK₁ M₁.tm.kQuery) (.inr false) M₁.queryAlphabet
      (fun s ↦ match s.2.2.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun s o ↦ setScr s (o.map (.inr ∘ .inl))) resetScr (.inr 0) (some (.inr 1)) (sampleOpt _)
    | .inr 1 => .inl <| oClearStmt (injK₁ M₁.tm.kAns)
      (fun s ↦ match s.2.2.2 with | some (.inl b) => b | _ => false)
      (fun s b ↦ setScr s (some (.inl b))) resetScr (.inr 1) (some (.inr 2))
    | .inr 2 => .inl <| oTransferStmt (.inr false) (injK₂ M₂.tm.k₀) M₂.inputAlphabet.symm
      (fun s ↦ match s.2.2.2 with | some (.inr (.inr (.inl z))) => some z | _ => none)
      (fun s o ↦ setScr s (o.map fun z ↦ .inr (.inr (.inl z)))) resetScr
      (.inr 2) (some (injΛ₂ M₂.tm.main)) (sampleOpt _)
    | .inl (.inr l) => match M₂.tm.m l with
      | .inl stmt => .inl <| oLiftStmt injK₂ injΛ₂ (some (.inr 3)) (fun s ↦ s.2.2.1)
          (fun s v ↦ (s.1, s.2.1, v, s.2.2.2)) stmt
      | .inr next₂ => .inr (injΛ₂ next₂)
    | .inr 3 => .inl <| oTransferStmt (injK₂ M₂.tm.k₁) (.inr true) M₂.outputAlphabet
      (fun s ↦ match s.2.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
      (fun s o ↦ setScr s (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) resetScr
      (.inr 3) (some (.inr 4)) (sampleOpt _)
    | .inr 4 => .inl <| oTransferStmt (.inr true) (injK₁ M₁.tm.kAns) M₁.answerAlphabet.symm
      (fun s ↦ match s.2.2.2 with | some (.inr (.inr (.inr (.inr z)))) => some z | _ => none)
      (fun s o ↦ setScr s (o.map fun z ↦ .inr (.inr (.inr (.inr z))))) resetScr
      (.inr 4) (some (.inr 5)) (sampleOpt _)
    | .inr 5 => .inl (.goto fun s ↦ injΛ₁ s.2.1)
    | .inr 6 => .inl (.load (fun _ ↦ v₀) .halt)
  let b₁ := max (oPushBound M₁.tm) 1
  let B_stk : Polynomial ℕ := Polynomial.X + Polynomial.C b₁ * M₁.time
  let K_poly : Polynomial ℕ := Polynomial.C 3 * B_stk + M₂.time.comp B_stk + Polynomial.C 9
  let pTime : Polynomial ℕ := K_poly * M₁.time + Polynomial.C 1
  let tm' : OracleFinTM2 :=
    { K := TransK M₁.tm.K M₂.tm.K, kDecidableEq := inferInstance, k₀ := injK₁ M₁.tm.k₀,
      k₁ := injK₁ M₁.tm.k₁, kQuery := injK₂ M₂.tm.kQuery, kAns := injK₂ M₂.tm.kAns, Γ := Γ',
      Λ := Λ', main := injΛ₁ M₁.tm.main, σ := σ', initialState := v₀, Γk₀Fin := M₁.tm.Γk₀Fin,
      ΓkQueryFin := M₂.tm.ΓkQueryFin, ΓkAnsFin := M₂.tm.ΓkAnsFin, m := prog }
  refine computableInPolyTimeWithOracle_iff.mpr
    ⟨⟨tm', M₁.inputAlphabet, M₁.outputAlphabet, M₂.queryAlphabet, M₂.answerAlphabet, pTime,
      fun a ↦ oracleOutputsOfExists tm' _ _ _ _ ?_⟩⟩
  let orc₁ : Orc M₁.tm := fun q ↦ (oracle₁ (q.map M₁.queryAlphabet)).map M₁.answerAlphabet.invFun
  let orc₂ : Orc M₂.tm := fun q ↦ (oracle₂ (q.map M₂.queryAlphabet)).map M₂.answerAlphabet.invFun
  let mkStk₁ (S : ∀ k, List (M₁.tm.Γ k)) := mkSumStk (Γ := Γ') S (fun _ ↦ []) (fun _ ↦ [])
  let hupdStk₁ : ∀ S k u, Function.update (mkStk₁ S) (injK₁ k) u = mkStk₁ (Function.update S k u) :=
    fun S k u ↦ mkSumStk_upd_inl_inl S _ _ k u
  let liftC₁ (c : M₁.tm.Cfg) (ret : M₁.tm.Λ) : tm'.Cfg :=
    oLiftCfg injK₁ injΛ₁ (some (.inr 6)) (fun v ↦ mkState v ret none) mkStk₁ c
  let L_max : ℕ := B_stk.eval (ea a).length; let K_step : ℕ := K_poly.eval (ea a).length
  have hK_eq : K_step = 3 * L_max + (M₂.time.comp B_stk).eval (ea a).length + 9 := by
    simp [K_step, K_poly, L_max]
  have hsim_inr : ∀ (v₁ : M₁.tm.σ) (ret next : M₁.tm.Λ) (S₁ : ∀ k, List (M₁.tm.Γ k)),
      (∀ k, (S₁ k).length ≤ L_max) → let ans_raw := orc₁ (S₁ M₁.tm.kQuery)
      OracleRunReach tm' orc₂ ⟨some (.inr 0), mkState v₁ next none, mkStk₁ S₁⟩
        (liftC₁ ⟨some next, v₁,
          Function.update (Function.update S₁ M₁.tm.kQuery []) M₁.tm.kAns ans_raw⟩ next)
        (3 * L_max + (M₂.time.comp B_stk).eval (ea a).length + 2 * ans_raw.length + 7) := by
    intro v₁ _ next S₁ hS₁ ans_raw
    let q : List qΓ₁ := (S₁ M₁.tm.kQuery).map M₁.queryAlphabet; let ans : List aΓ₁ := oracle₁ q
    let S₁_noQ := Function.update S₁ M₁.tm.kQuery []
    let S₁_clr := Function.update S₁_noQ M₁.tm.kAns []
    let base_noQ := mkStk₁ S₁_noQ; let base_clr := mkStk₁ S₁_clr; let stN := mkState v₁ next none
    let base_q := Function.update base_clr (.inr false) (q.reverse : List (Γ' (.inr false)))
    have hp0 := oTransferStmt_eval tm' orc₂ (injK₁ M₁.tm.kQuery) (.inr false) (fun h ↦ nomatch h)
      stN (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (.inr 0) sampleOpt_isSome rfl base_noQ
      (S₁ M₁.tm.kQuery) []
    rw [show Function.update (Function.update base_noQ (injK₁ M₁.tm.kQuery) (S₁ M₁.tm.kQuery))
          (.inr false) [] = mkStk₁ S₁ by
        rw [hupdStk₁, show Function.update S₁_noQ M₁.tm.kQuery (S₁ M₁.tm.kQuery) = S₁ by
          simp [S₁_noQ], upd_self_eq (show mkStk₁ S₁ (.inr false) = [] from rfl)],
      show (S₁ M₁.tm.kQuery).reverse.map M₁.queryAlphabet ++ [] = q.reverse by
        simp [q, ← List.map_reverse],
      show Function.update (Function.update base_noQ (injK₁ M₁.tm.kQuery) []) (.inr false)
          q.reverse = Function.update base_q (injK₁ M₁.tm.kAns) (S₁_noQ M₁.tm.kAns) by
        dsimp only [base_q, base_noQ, base_clr]; rw [Function.update_comm
          (show (.inr false : TransK M₁.tm.K M₂.tm.K) ≠ injK₁ M₁.tm.kAns from fun h ↦ nomatch h),
          hupdStk₁, hupdStk₁,
          show Function.update S₁_clr M₁.tm.kAns (S₁_noQ M₁.tm.kAns) = S₁_noQ by simp [S₁_clr],
          upd_self_eq (show S₁_noQ M₁.tm.kQuery = [] by simp [S₁_noQ])]] at hp0
    have hp1 := oClearStmt_eval tm' orc₂ (injK₁ M₁.tm.kAns) stN (fun _ ↦ rfl) (fun _ ↦ rfl)
      (.inr 1) rfl base_q (S₁_noQ M₁.tm.kAns)
    rw [show Function.update base_q (injK₁ M₁.tm.kAns) [] =
        Function.update (Function.update base_clr (.inr false) (q.reverse : List (Γ' (.inr false))))
          (injK₂ M₂.tm.k₀) [] by
      dsimp only [base_q, base_clr]; rw [Function.update_comm
        (show (.inr false : TransK M₁.tm.K M₂.tm.K) ≠ injK₁ M₁.tm.kAns from fun h ↦ nomatch h),
        hupdStk₁, upd_self_eq (show S₁_clr M₁.tm.kAns = [] by simp [S₁_clr]),
        upd_self_eq (show Function.update (mkStk₁ S₁_clr) (.inr false)
          (q.reverse : List (Γ' (.inr false))) (injK₂ M₂.tm.k₀) = [] from rfl)]] at hp1
    have hp2 := oTransferStmt_eval tm' orc₂ (.inr false) (injK₂ M₂.tm.k₀) (fun h ↦ nomatch h) stN
      (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (.inr 2) sampleOpt_isSome rfl base_clr q.reverse []
    let in₂ := q.map M₂.inputAlphabet.invFun; let out₂ := ans.map M₂.outputAlphabet.invFun
    rw [show q.reverse.reverse.map M₂.inputAlphabet.symm ++ [] = in₂ by simp [in₂],
      List.length_reverse] at hp2
    let mkStk₂ (S₂ : ∀ k, List (M₂.tm.Γ k)) := mkSumStk (Γ := Γ') S₁_clr S₂ (fun _ ↦ [])
    let hupdStk₂ : ∀ S k u, Function.update (mkStk₂ S) (injK₂ k) u = mkStk₂ (Function.update S k u)
      := fun S k u ↦ mkSumStk_upd_inl_inr S₁_clr S _ k u
    let liftM₂ (x : M₂.tm.Cfg) : tm'.Cfg :=
      oLiftCfg injK₂ injΛ₂ (some (.inr 3)) (fun v ↦ (v₁, next, v, none)) mkStk₂ x
    have hout₂ := M₂.outputsFun q
    have hpM₂_raw := iterate_oracle_step_sim M₂.tm tm' orc₂ orc₂ liftM₂ (fun c c₁ cost hs₀ ↦ by
      rcases c with ⟨_ | l, v, S⟩; · simp [OracleFinTM2.step_def] at hs₀
      rcases hm : M₂.tm.m l with stmt | next₂
      · rw [oracleStep_inl M₂.tm orc₂ l v S stmt hm] at hs₀
        rcases Prod.mk.inj (Option.some.inj hs₀) with ⟨rfl, rfl⟩
        have hm' : tm'.m (injΛ₂ l) = .inl (oLiftStmt injK₂ injΛ₂ (some (.inr 3))
            (fun s ↦ s.2.2.1) (fun s w ↦ (s.1, s.2.1, w, s.2.2.2)) stmt) := by
          dsimp only [tm', prog, injΛ₂]; rw [hm]
        dsimp only [liftM₂, oLiftCfg]; rw [oracleStep_inl tm' orc₂ (injΛ₂ l) _ _ _ hm']
        exact congrArg (fun x ↦ some (x, 1)) (stepAux_oLiftStmt (Γ' := Γ') injK₂ injΛ₂
          (some (.inr 3)) (fun s : σ' ↦ s.2.2.1) (fun s w ↦ (s.1, s.2.1, w, s.2.2.2))
          (fun w ↦ (v₁, next, w, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
          mkStk₂ (fun _ _ ↦ rfl) hupdStk₂ stmt v S)
      · rw [oracleStep_inr M₂.tm orc₂ l next₂ v S hm] at hs₀
        rcases Prod.mk.inj (Option.some.inj hs₀) with ⟨rfl, rfl⟩
        have hm' : tm'.m (injΛ₂ l) = .inr (injΛ₂ next₂) := by dsimp only [tm', prog, injΛ₂]; rw [hm]
        dsimp only [liftM₂, oLiftCfg]; rw [oracleStep_inr tm' orc₂ (injΛ₂ l) (injΛ₂ next₂) _ _ hm',
          show mkStk₂ S tm'.kQuery = S M₂.tm.kQuery from rfl]
        refine congrArg (fun c ↦ some (c, 1 + (orc₂ (S M₂.tm.kQuery)).length))
          (tmCfg_ext (K := TransK M₁.tm.K M₂.tm.K) (Γ := Γ') rfl rfl fun j ↦ ?_)
        change Function.update (Function.update (mkStk₂ S) (injK₂ M₂.tm.kQuery) [])
          (injK₂ M₂.tm.kAns) (orc₂ (S M₂.tm.kQuery)) j = mkStk₂ (Function.update
            (Function.update S M₂.tm.kQuery []) M₂.tm.kAns (orc₂ (S M₂.tm.kQuery))) j
        rw [hupdStk₂, hupdStk₂]) hout₂.steps hout₂.evals_in_steps
    have hM₂_stk : ∀ (k₀ : M₂.tm.K) (u : List (M₂.tm.Γ k₀)) (S : ∀ k, List (M₂.tm.Γ k)),
        S k₀ = u → (∀ k, k ≠ k₀ → S k = []) → Function.update base_clr (injK₂ k₀) u = mkStk₂ S :=
      fun k₀ u S h0 hne ↦ by
        funext j; rcases j with ((k | k) | b)
        · simp [base_clr, mkStk₁, mkStk₂, mkSumStk, injK₂]
        · by_cases hk : k = k₀; · (subst hk; simp [mkStk₂, mkSumStk, injK₂, h0])
          rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
          simp [base_clr, mkStk₁, mkStk₂, mkSumStk, hne k hk]
        · simp [base_clr, mkStk₁, mkStk₂, mkSumStk, injK₂]
    have hpM₂ : OracleRunReach tm' orc₂ ⟨some (injΛ₂ M₂.tm.main), stN,
        Function.update (Function.update base_clr (.inr false) []) (injK₂ M₂.tm.k₀) in₂⟩
        ⟨some (.inr 3), stN,
          Function.update (Function.update base_clr (injK₂ M₂.tm.k₁) out₂) (.inr true) []⟩
        (M₂.time.eval q.length) := by
      have hcfgM₂_in : (⟨some (injΛ₂ M₂.tm.main), stN,
          Function.update (Function.update base_clr (.inr false) []) (injK₂ M₂.tm.k₀) in₂⟩ :
          tm'.Cfg) = liftM₂ (M₂.tm.initList in₂) := by
        rw [upd_redundant_zero (f := base_clr) (show base_clr (.inr false) = [] from rfl)]
        exact tmCfg_ext rfl rfl (congrFun (hM₂_stk M₂.tm.k₀ in₂ _ (initList_stk_self M₂.tm in₂)
          fun _ hk ↦ initList_stk_ne M₂.tm in₂ hk))
      have hcfgM₂_out : liftM₂ (M₂.tm.haltList out₂) = ⟨some (.inr 3), stN,
          Function.update (Function.update base_clr (injK₂ M₂.tm.k₁) out₂) (.inr true) []⟩ := by
        rw [upd_self_eq
          (show Function.update base_clr (injK₂ M₂.tm.k₁) out₂ (.inr true) = [] from rfl)]
        exact tmCfg_ext rfl rfl (congrFun (hM₂_stk M₂.tm.k₁ out₂ _ (haltList_stk_self M₂.tm out₂)
          fun _ hk ↦ haltList_stk_ne M₂.tm out₂ hk).symm)
      exact ⟨hout₂.steps, by rw [hcfgM₂_in, ← hcfgM₂_out]; exact hpM₂_raw.1,
        by rw [hcfgM₂_in]; exact hpM₂_raw.2.le.trans hout₂.cost_le_m⟩
    have hp3 := oTransferStmt_eval tm' orc₂ (injK₂ M₂.tm.k₁) (.inr true) (fun h ↦ nomatch h) stN
      (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (.inr 3) sampleOpt_isSome rfl base_clr out₂ []
    rw [show out₂.reverse.map M₂.outputAlphabet ++ [] = ans.reverse by
        simp [out₂, ← List.map_reverse],
      show Function.update (Function.update base_clr (injK₂ M₂.tm.k₁) []) (.inr true) ans.reverse =
          Function.update (Function.update base_clr (.inr true)
            (ans.reverse : List (Γ' (.inr true)))) (injK₁ M₁.tm.kAns) [] by
        rw [upd_redundant_zero (f := base_clr) (show base_clr (injK₂ M₂.tm.k₁) = [] from rfl),
          upd_self_eq (show Function.update base_clr (.inr true)
            (ans.reverse : List (Γ' (.inr true))) (injK₁ M₁.tm.kAns) = [] by
              simp [ne_eq, base_clr, mkStk₁, mkSumStk, S₁_clr, injK₁])]] at hp3
    have hp4 := oTransferStmt_eval tm' orc₂ (.inr true) (injK₁ M₁.tm.kAns) (fun h ↦ nomatch h) stN
      (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (.inr 4) sampleOpt_isSome rfl base_clr ans.reverse []
    rw [show ans.reverse.reverse.map M₁.answerAlphabet.symm ++ [] = ans_raw by
      simp [ans_raw, orc₁, ans, q], List.length_reverse] at hp4
    have hp5 : OracleRunReach tm' orc₂ ⟨some (.inr 5), stN,
        Function.update (Function.update base_clr (.inr true) []) (injK₁ M₁.tm.kAns) ans_raw⟩
        (liftC₁ ⟨some next, v₁,
          Function.update (Function.update S₁ M₁.tm.kQuery []) M₁.tm.kAns ans_raw⟩ next) 1 := by
      refine oracleStepBound ?_; rw [oracleStep_inl tm' orc₂ (.inr 5) _ _ _ rfl]
      dsimp only [TM2.stepAux, liftC₁, oLiftCfg, stN, mkState]
      exact congrArg (fun c : tm'.Cfg ↦ some (c, 1)) (tmCfg_ext rfl rfl fun
        | .inl (.inl k) => by by_cases hk : k = M₁.tm.kAns <;>
            simp [ne_eq, tm', base_clr, mkStk₁, mkSumStk, S₁_clr, S₁_noQ, injK₁, hk]
        | .inl (.inr _) => by simp [ne_eq, tm', base_clr, mkStk₁, mkSumStk, injK₁]
        | .inr b => by cases b <;> simp [ne_eq, tm', base_clr, mkStk₁, mkSumStk, injK₁])
    obtain ⟨sTot, heTot, hcTot⟩ := oracleChain (oracleChain (oracleChain (oracleChain
      (oracleChain (oracleChain hp0 hp1) hp2) hpM₂) hp3) hp4) hp5
    have hq_len : q.length ≤ L_max := by simp only [q, List.length_map]; exact hS₁ M₁.tm.kQuery
    have hclr_len : (S₁_noQ M₁.tm.kAns).length ≤ L_max := by
      dsimp only [S₁_noQ]; by_cases hk : M₁.tm.kAns = M₁.tm.kQuery; · (rw [hk]; simp)
      rw [Function.update_of_ne hk]; exact hS₁ M₁.tm.kAns
    have ht2_le : M₂.time.eval q.length ≤ (M₂.time.comp B_stk).eval (ea a).length := by
      rw [Polynomial.eval_comp]; exact M₂.time.monotone_eval_nat hq_len
    have : out₂.length = ans_raw.length := by simp [out₂, ans_raw, orc₁, ans, q]
    have : ans.length = ans_raw.length := by simp [ans_raw, orc₁, ans, q]
    exact ⟨sTot, heTot, hcTot.trans (by have := hS₁ M₁.tm.kQuery; omega)⟩
  have hsim_run : ∀ (s : ℕ) (c c' : M₁.tm.Cfg) (ret : M₁.tm.Λ),
      (flip bind (M₁.tm.stepCfg orc₁))^[s] (some c) = some c' →
      (∀ k, (c.stk k).length + M₁.tm.runCost orc₁ s c * b₁ ≤ L_max) →
      ∃ ret', OracleRunReach tm' orc₂ (liftC₁ c ret) (liftC₁ c' ret')
        (K_step * M₁.tm.runCost orc₁ s c) := by
    intro s; induction s with
    | zero => intro c c' ret heq _; obtain rfl := Option.some.inj heq; exact ⟨ret, 0, rfl, by simp⟩
    | succ s ih =>
      intro c c' ret heq hbd; rw [Function.iterate_succ_apply] at heq
      rcases hs₁ : M₁.tm.step orc₁ c with _ | ⟨c₁, cost₁⟩
      · rw [show flip bind (M₁.tm.stepCfg orc₁) (some c) = none by
          simp [flip, OracleFinTM2.stepCfg_def, hs₁], iter_bind_none] at heq; cases heq
      · rw [show flip bind (M₁.tm.stepCfg orc₁) (some c) = some c₁ by
          simp [flip, OracleFinTM2.stepCfg_def, hs₁]] at heq
        have hS_le : ∀ k, (c.stk k).length ≤ L_max := fun k ↦ by
          have hk := hbd k; rw [OracleFinTM2.runCost_step_some _ _ _ hs₁] at hk; omega
        have hbd' : ∀ k, (c₁.stk k).length + M₁.tm.runCost orc₁ s c₁ * b₁ ≤ L_max := fun k ↦ by
          have hk := hbd k; rw [OracleFinTM2.runCost_step_some _ _ _ hs₁, Nat.add_mul] at hk
          have := oracleStep_stk_le M₁.tm orc₁ hs₁ k; dsimp only [b₁] at hk ⊢; omega
        rcases c with ⟨_ | lbl, v₁, S₁⟩; · simp [OracleFinTM2.step_def] at hs₁
        have hs₁_cp := hs₁; rcases hm : M₁.tm.m lbl with stmt | next
        · rw [oracleStep_inl M₁.tm orc₁ lbl v₁ S₁ stmt hm] at hs₁
          rcases Prod.mk.inj (Option.some.inj hs₁) with ⟨rfl, rfl⟩
          have hm' : tm'.m (injΛ₁ lbl) = .inl (oLiftStmt injK₁ injΛ₁ (some (.inr 6))
              (fun s ↦ s.1) (fun s v ↦ (v, s.2)) stmt) := by dsimp only [tm', prog, injΛ₁]; rw [hm]
          have hst' : tm'.step orc₂ (liftC₁ ⟨some lbl, v₁, S₁⟩ ret) =
              some (liftC₁ (TM2.stepAux stmt v₁ S₁) ret, 1) := by
            dsimp only [liftC₁, oLiftCfg]; rw [oracleStep_inl tm' orc₂ (injΛ₁ lbl) _ _ _ hm']
            exact congrArg (fun x ↦ some (x, 1)) (stepAux_oLiftStmt (Γ' := Γ') injK₁ injΛ₁
              (some (.inr 6)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ mkState v ret none)
              (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl) hupdStk₁ stmt v₁ S₁)
          obtain ⟨ret', h₂⟩ := ih (TM2.stepAux stmt v₁ S₁) c' ret heq hbd'
          obtain ⟨sTot, heTot, hcTot⟩ := oracleChain (oracleStepBound hst') h₂
          rw [OracleFinTM2.runCost_step_some _ _ _ hs₁_cp, Nat.mul_add, Nat.mul_one]
          exact ⟨ret', sTot, heTot, hcTot.trans (by omega)⟩
        · rw [oracleStep_inr M₁.tm orc₁ lbl next v₁ S₁ hm] at hs₁
          rcases Prod.mk.inj (Option.some.inj hs₁) with ⟨rfl, rfl⟩
          have hm' : tm'.m (injΛ₁ lbl) = .inl (.load
              (fun s ↦ (s.1, next, M₂.tm.initialState, none)) (.goto fun _ ↦ .inr 0)) := by
            dsimp only [tm', prog, injΛ₁]; rw [hm]
          have hjmp : tm'.step orc₂ (liftC₁ ⟨some lbl, v₁, S₁⟩ ret) =
              some (⟨some (.inr 0), mkState v₁ next none, mkStk₁ S₁⟩, 1) := by
            dsimp only [liftC₁, oLiftCfg]; rw [oracleStep_inl tm' orc₂ (injΛ₁ lbl) _ _ _ hm']; rfl
          obtain ⟨ret', h₂⟩ := ih _ c' next heq hbd'
          obtain ⟨sTot, heTot, hcTot⟩ :=
            oracleChain (oracleChain (oracleStepBound hjmp) (hsim_inr v₁ ret next S₁ hS_le)) h₂
          rw [OracleFinTM2.runCost_step_some _ _ _ hs₁_cp, Nat.mul_add]
          have : K_step * (1 + (orc₁ (S₁ M₁.tm.kQuery)).length) ≥
              1 + (3 * L_max + (M₂.time.comp B_stk).eval (ea a).length +
                2 * (orc₁ (S₁ M₁.tm.kQuery)).length + 7) := by rw [hK_eq]; nlinarith
          exact ⟨ret', sTot, heTot, hcTot.trans (by omega)⟩
  let in₁ := (ea a).map M₁.inputAlphabet.invFun; let out₁ := (eb (f a)).map M₁.outputAlphabet.invFun
  have hout₁ := M₁.outputsFun a
  have hbd₀ : ∀ k, ((M₁.tm.initList in₁).stk k).length +
      M₁.tm.runCost orc₁ hout₁.steps (M₁.tm.initList in₁) * b₁ ≤ L_max := fun k ↦ by
    have hi : ((M₁.tm.initList in₁).stk k).length ≤ (ea a).length := by
      by_cases hk : k = M₁.tm.k₀ <;> [subst hk; skip] <;>
        simp [initList_stk_self, initList_stk_ne, in₁, *]
    have hc : M₁.tm.runCost orc₁ hout₁.steps (M₁.tm.initList in₁) * b₁ ≤
        b₁ * M₁.time.eval (ea a).length := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hout₁.cost_le_m
    simp only [L_max, B_stk, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]; omega
  obtain ⟨ret', hSim⟩ := hsim_run hout₁.steps _ _ M₁.tm.main hout₁.evals_in_steps hbd₀
  have hinit_eq : tm'.initList in₁ = liftC₁ (M₁.tm.initList in₁) M₁.tm.main :=
    oracleInitList_eq tm' in₁ _ rfl rfl
      (by simp [tm', liftC₁, oLiftCfg, mkStk₁, mkSumStk, injK₁, initList_stk_self]) fun j hj ↦ by
        rcases j with ((k | _) | _) <;> try rfl
        simp [liftC₁, oLiftCfg, mkStk₁, mkSumStk,
          initList_stk_ne M₁.tm in₁ (show k ≠ M₁.tm.k₀ from fun h ↦ hj (h ▸ rfl))]
  have hhalt_step : tm'.step orc₂ (liftC₁ (M₁.tm.haltList out₁) ret') =
      some (tm'.haltList out₁, 1) := by
    dsimp only [liftC₁, oLiftCfg]
    change tm'.step orc₂ ⟨some (.inr 6), mkState M₁.tm.initialState ret' none,
      mkStk₁ (M₁.tm.haltList out₁).stk⟩ = some (tm'.haltList out₁, 1)
    rw [oracleStep_inl tm' orc₂ (.inr 6) _ _ (.load (fun _ ↦ v₀) .halt) rfl]
    refine congrArg (fun c ↦ some (c, 1)) (oracleHaltList_eq tm' out₁ _ rfl rfl
      (by simp [tm', TM2.stepAux, mkStk₁, mkSumStk, injK₁, haltList_stk_self]) fun j hj ↦ by
        rcases j with ((k | _) | _) <;> try rfl
        simp [TM2.stepAux, mkStk₁, mkSumStk,
          haltList_stk_ne M₁.tm out₁ (show k ≠ M₁.tm.k₁ from fun h ↦ hj (h ▸ rfl))]).symm
  rw [← hinit_eq] at hSim
  obtain ⟨sFinal, heFinal, hcFinal⟩ := oracleChain hSim (oracleStepBound hhalt_step)
  refine ⟨sFinal, heFinal, hcFinal.trans ?_⟩; rw [show pTime.eval (ea a).length =
    K_step * M₁.time.eval (ea a).length + 1 by simp [pTime, K_step]]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left K_step hout₁.cost_le_m) 1
/-- Output-length bound for `oracleOf eb g` on all `q` when `encodeBinaryNat (g y)` is bounded. -/
theorem length_oracleOf_le_of_bound {β βΓ : Type} {eb : β → List βΓ} {g : β → ℕ}
    {pG : Polynomial ℕ} (hg : ∀ y, (encodeBinaryNat (g y)).length ≤ pG.eval (eb y).length)
    (q : List βΓ) : (oracleOf eb g q).length ≤ pG.eval q.length := by
  classical rw [oracleOf_def]; split_ifs with h
  · exact (hg h.choose).trans_eq (by rw [h.choose_spec])
  · simp
/-- Every `InSharpP eb g` induces an `oracleOf eb g` with polynomially bounded answer length. -/
theorem InSharpP.exists_length_oracleOf_le_poly {β βΓ : Type} {eb : β → List βΓ} {g : β → ℕ}
    (hg : InSharpP eb g) : ∃ pG : Polynomial ℕ, ∀ q, (oracleOf eb g q).length ≤ pG.eval q.length :=
  let ⟨pG, hpG⟩ := hg.length_encodeBinaryNat_le_poly; ⟨pG, length_oracleOf_le_of_bound hpG⟩
/-- Transitivity of polynomial-time Turing reducibility `PolyTimeTuringReducibleFun`. -/
theorem PolyTimeTuringReducibleFun.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ}
    (hfg : PolyTimeTuringReducibleFun ea eb f g)
    (hgh : ComputableInPolyTimeWithOracle (id : List βΓ → List βΓ)
      (id : List Bool → List Bool) (oracleOf ec h) (oracleOf eb g)) :
    PolyTimeTuringReducibleFun ea ec f h := ComputableInPolyTimeWithOracle.trans hfg hgh
/-- Upward transfer of `#P`-hardness to any `oracle₂` computing `oracleOf eb g` in polytime. -/
theorem IsSharpPHard.of_oracle_reducible {β βΓ qΓ₂ aΓ₂ : Type}
    {eb : β → List βΓ} {g : β → ℕ} {oracle₂ : List qΓ₂ → List aΓ₂} (hg : IsSharpPHard eb g)
    (hred : ComputableInPolyTimeWithOracle (id : List βΓ → List βΓ)
      (id : List Bool → List Bool) oracle₂ (oracleOf eb g))
    {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (f : α → ℕ) (hf : InSharpP ea f) :
    ComputableInPolyTimeWithOracle ea encodeBinaryNat oracle₂ f :=
  ComputableInPolyTimeWithOracle.trans (hg ea f hf) hred
/-- Upward transfer of `#P`-hardness along a polytime oracle reduction for `oracleOf eb g`. -/
theorem IsSharpPHard.of_turingReducible {β γ βΓ γΓ : Type}
    {eb : β → List βΓ} {ec : γ → List γΓ} {g : β → ℕ} {h : γ → ℕ} (hg : IsSharpPHard eb g)
    (hred : ComputableInPolyTimeWithOracle (id : List βΓ → List βΓ)
      (id : List Bool → List Bool) (oracleOf ec h) (oracleOf eb g)) :
    IsSharpPHard ec h := fun ea f hf ↦ (hg ea f hf).trans hred
/-- Upward transfer of `#P`-completeness along a polytime oracle reduction when `InSharpP ec h`. -/
theorem IsSharpPComplete.of_turingReducible {β γ βΓ γΓ : Type}
    {eb : β → List βΓ} {ec : γ → List γΓ} {g : β → ℕ} {h : γ → ℕ}
    (hg : IsSharpPHard eb g) (hh : InSharpP ec h)
    (hred : ComputableInPolyTimeWithOracle (id : List βΓ → List βΓ)
      (id : List Bool → List Bool) (oracleOf ec h) (oracleOf eb g)) :
    IsSharpPComplete ec h := ⟨hh, hg.of_turingReducible hred⟩
/-- Single-query reduction for `oracleOf eb g` from a polytime range check `isValid`, query map
`qFn`, and postprocessor `post` when `eb` is injective. -/
theorem ComputableInPolyTimeWithOracle.oracleOf_of_singleQuery
    {β βΓ qΓ aΓ : Type} [Finite βΓ] [Finite qΓ] [Finite aΓ]
    {eb : β → List βΓ} {g : β → ℕ} (oracle : List qΓ → List aΓ) {isValid : List βΓ → Bool}
    {qFn : List βΓ → List qΓ} {post : List βΓ × List aΓ → List Bool} (heb : Function.Injective eb)
    (hisValid : ComputableInPolyTime (id : List βΓ → List βΓ) encodeBool isValid)
    (hvalid_iff : ∀ q, isValid q = true ↔ q ∈ Set.range eb)
    (hq : ComputableInPolyTime (id : List βΓ → List βΓ) (id : List qΓ → List qΓ) qFn)
    (hpost : ComputableInPolyTime
      (encodeProdList (id : List βΓ → List βΓ) (id : List aΓ → List aΓ))
      (id : List Bool → List Bool) post)
    (hans : ∃ pAns : Polynomial ℕ, ∀ q, (oracle (qFn q)).length ≤ pAns.eval q.length)
    (hg : ∀ y, encodeBinaryNat (g y) = post (eb y, oracle (qFn (eb y)))) :
    ComputableInPolyTimeWithOracle (id : List βΓ → List βΓ) (id : List Bool → List Bool)
      oracle (oracleOf eb g) := by
  let _ := Fintype.ofFinite βΓ; let _ := Fintype.ofFinite aΓ
  have hpost' : ComputableInPolyTime (encodeProdList (id : List βΓ → List βΓ)
      (id : List aΓ → List aΓ)) (id : List Bool → List Bool)
      (fun p ↦ if isValid p.1 then post p else []) :=
    .ite ((computableInPolyTime_fst _ _).comp hisValid) hpost (computableInPolyTime_const _ _ [])
  refine ComputableInPolyTimeWithOracle.of_singleQuery oracle hq hpost' hans fun q ↦ ?_
  by_cases hmem : q ∈ Set.range eb
  · rcases hmem with ⟨y, rfl⟩; rw [oracleOf_apply_of_injective heb,
      (hvalid_iff (eb y)).mpr ⟨y, rfl⟩, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hg y]
  · rw [oracleOf_not_mem_range eb g hmem,
      Bool.eq_false_iff.mpr fun ht ↦ hmem ((hvalid_iff q).mp ht)]; rfl
/-! ### Section 3: Polynomial-Time Binary Arithmetic on `encodeBinaryNat` -/
private abbrev idB : List Bool → List Bool := id
private abbrev encB2 := encodeProdList idB idB
private abbrev encStep2 := encodeProdList (encodeProdList encB2 unaryUnit) idB
private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b₀ : β) : ComputableInPolyTime ea eb (fun _ ↦ b₀) := computableInPolyTime_const ea eb b₀
private lemma pLenB : ComputableInPolyTime idB unaryUnit List.length :=
  computableInPolyTime_length idB
private lemma pSumLen2 : ComputableInPolyTime encB2 unaryUnit (fun p ↦ p.1.length + p.2.length) :=
  ((pfst.comp pLenB).prodMk (psnd.comp pLenB)).comp computableInPolyTime_add_unary
private lemma pStepLa : ComputableInPolyTime encStep2 idB (fun q ↦ q.1.1.1) :=
  (pfst.comp pfst).comp pfst
private lemma pStepLb : ComputableInPolyTime encStep2 idB (fun q ↦ q.1.1.2) :=
  (pfst.comp pfst).comp psnd
private lemma pStepK : ComputableInPolyTime encStep2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
private lemma pStepAi : ComputableInPolyTime encStep2 encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false)
    := (pStepLa.prodMk pStepK).comp computableInPolyTime_list_getD
private lemma pStepBi : ComputableInPolyTime encStep2 encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false)
    := (pStepLb.prodMk pStepK).comp computableInPolyTime_list_getD
private lemma pStepHead : ComputableInPolyTime encStep2 encodeBool (fun q ↦ q.2.headD false) :=
  psnd.comp computableInPolyTime_list_headD
private lemma encodeBinaryNat_eq_cons_priv (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega, Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]; rfl
/-- Canonical evaluation of a least-significant-bit-first Boolean list as a natural number. -/
def decodeBinaryNat : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeBinaryNat bs
@[simp, grind =] lemma decodeBinaryNat_nil : decodeBinaryNat [] = 0 := by rfl
@[simp, grind =] lemma decodeBinaryNat_cons (b : Bool) (bs : List Bool) :
    decodeBinaryNat (b :: bs) = b.toNat + 2 * decodeBinaryNat bs := by rfl
/-- Left-inverse law `decodeBinaryNat (encodeBinaryNat n) = n` for all `n : ℕ`. -/
@[simp, grind =] theorem decodeBinaryNat_encodeBinaryNat (n : ℕ) :
    decodeBinaryNat (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn; · simp
    rw [encodeBinaryNat_eq_cons_priv n hn, decodeBinaryNat_cons,
      ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega
private lemma decodeBinaryNat_append (u v : List Bool) :
    decodeBinaryNat (u ++ v) = decodeBinaryNat u + 2 ^ u.length * decodeBinaryNat v := by
  induction u with | nil => simp | cons x xs ih => simp [ih, pow_succ']; ring
private lemma decodeBinaryNat_lt_two_pow (L : List Bool) : decodeBinaryNat L < 2 ^ L.length := by
  induction L with | nil => simp | cons b bs ih => cases b <;> simp [pow_succ'] <;> omega
private lemma decodeBinaryNat_take_succ (L : List Bool) (k : ℕ) : decodeBinaryNat (L.take (k + 1)) =
    decodeBinaryNat (L.take k) + 2 ^ k * (L.getD k false).toNat := by
  induction L generalizing k with
  | nil => simp
  | cons b bs ih => cases k with | zero => simp | succ k => simp [ih k, pow_succ']; ring
private lemma decodeBinaryNat_replicate_false (k : ℕ) :
    decodeBinaryNat (List.replicate k false) = 0 := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
private lemma length_encodeBinaryNat_le_of_lt_two_pow :
    ∀ (d m : ℕ), m < 2 ^ d → (encodeBinaryNat m).length ≤ d
  | 0, m, h => by simp [show m = 0 by omega]
  | d + 1, m, h => by
    rcases eq_or_ne m 0 with rfl | hm; · simp
    rw [encodeBinaryNat_eq_cons_priv m hm, List.length_cons]
    exact Nat.succ_le_succ (length_encodeBinaryNat_le_of_lt_two_pow d (m / 2)
      (by rw [pow_succ'] at h; omega))
private def bitCons (b : Bool) (acc : List Bool) : List Bool :=
  if !b && decide (acc.length = 0) then [] else b :: acc
private lemma bitCons_length_le (b : Bool) (u : List Bool) : (bitCons b u).length ≤ u.length + 1 :=
  by dsimp only [bitCons]; split_ifs <;> simp
private lemma bitCons_encodeBinaryNat (b : Bool) (n : ℕ) :
    bitCons b (encodeBinaryNat n) = encodeBinaryNat (b.toNat + 2 * n) := by
  rcases eq_or_ne n 0 with rfl | hn; · cases b <;> simp [bitCons, encodeBinaryNat_def, Nat.one_bits]
  have hlen : ¬ (encodeBinaryNat n).length = 0 := fun h ↦
    hn (encodeBinaryNat_injective (by simpa [List.length_eq_zero_iff] using h))
  rw [encodeBinaryNat_eq_cons_priv _ (by omega : b.toNat + 2 * n ≠ 0)]
  cases b <;> simp [bitCons, hlen, show (1 + 2 * n) % 2 = 1 by omega,
    show (1 + 2 * n) / 2 = n by omega, show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega]
private lemma computableInPolyTime_bitCons :
    ComputableInPolyTime (encodeProdList encodeBool idB) idB (fun p ↦ bitCons p.1 p.2) :=
  .ite (pfst.not.and (((psnd.comp pLenB).prodMk (pconst 0)).comp computableInPolyTime_eq_unary))
    (pconst []) computableInPolyTime_list_cons
private def normBits (L : List Bool) : List Bool := iterUnary
  (fun q ↦ bitCons (q.1.1.getD (q.1.1.length - 1 - q.1.2) false) q.2) (fun _ ↦ []) L L.length
private lemma drop_sub_succ_eq_cons (L : List Bool) {k : ℕ} (hk : k + 1 ≤ L.length) :
    L.drop (L.length - (k + 1)) = L.getD (L.length - 1 - k) false :: L.drop (L.length - k) := by
  have hidx : L.length - 1 - k < L.length := by omega
  rw [show L.length - (k + 1) = L.length - 1 - k by omega, List.drop_eq_getElem_cons hidx,
    show L.length - 1 - k + 1 = L.length - k by omega, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hidx, Option.getD_some]
private lemma normBits_eq_encodeBinaryNat (L : List Bool) :
    normBits L = encodeBinaryNat (decodeBinaryNat L) := by
  have hinv : ∀ k ≤ L.length, iterUnary (fun q : (List Bool × ℕ) × List Bool ↦
      bitCons (q.1.1.getD (q.1.1.length - 1 - q.1.2) false) q.2) (fun _ ↦ []) L k =
      encodeBinaryNat (decodeBinaryNat (L.drop (L.length - k))) := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih => intro hk; rw [iterUnary_succ, ih (by omega), bitCons_encodeBinaryNat,
        drop_sub_succ_eq_cons L hk, decodeBinaryNat_cons]
  simpa [normBits] using hinv L.length le_rfl
private lemma normBits_length_le (u : List Bool) : (normBits u).length ≤ u.length := by
  rw [normBits_eq_encodeBinaryNat]
  exact length_encodeBinaryNat_le_of_lt_two_pow u.length _ (decodeBinaryNat_lt_two_pow u)
private lemma computableInPolyTime_normBits : ComputableInPolyTime idB idB normBits := by
  let enc := encodeProdList (encodeProdList idB unaryUnit) idB
  have hL : ComputableInPolyTime enc idB (fun q ↦ q.1.1) := pfst.comp pfst
  have hidx := ((((hL.comp pLenB).prodMk (pconst 1)).comp computableInPolyTime_sub_unary).prodMk
    (pfst.comp psnd)).comp computableInPolyTime_sub_unary
  exact pLenB.iterate_unary (pconst [])
    ((((hL.prodMk hidx).comp computableInPolyTime_list_getD).prodMk psnd).comp
      computableInPolyTime_bitCons) Polynomial.X fun L j hj ↦ by
    have hbd : ∀ k, (iterUnary (fun q : (List Bool × ℕ) × List Bool ↦
        bitCons (q.1.1.getD (q.1.1.length - 1 - q.1.2) false) q.2) (fun _ ↦ []) L k).length ≤ k :=
      fun k ↦ by induction k with
        | zero => simp
        | succ k ih => rw [iterUnary_succ]; exact (bitCons_length_le _ _).trans (by dsimp; omega)
    exact (hbd j).trans (by simpa [idB] using hj)
/-- Converting `encodeBinaryNat` to a raw `List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_encodeBinaryNat_to_list :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id idB).reencode fun _ ↦ rfl
/-- Evaluating a raw LSB-first `List Bool` into `ℕ` (`encodeBinaryNat`) is polytime computable. -/
theorem computableInPolyTime_decodeBinaryNat :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat decodeBinaryNat :=
  computableInPolyTime_normBits.reencode fun L ↦ (normBits_eq_encodeBinaryNat L).symm
/-- Single-query Turing reduction `f ≤_T^p g` from typed `qFn : α → β` and `post : α × ℕ → ℕ`. -/
theorem PolyTimeTuringReducibleFun.of_singleQuery
    {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → ℕ} {g : β → ℕ} {qFn : α → β} {post : α × ℕ → ℕ}
    (heb : Function.Injective eb) (hq : ComputableInPolyTime ea eb qFn)
    (hpost : ComputableInPolyTime (encodeProdList ea encodeBinaryNat) encodeBinaryNat post)
    (hg_len : ∃ pG : Polynomial ℕ, ∀ y, (encodeBinaryNat (g y)).length ≤ pG.eval (eb y).length)
    (hf : ∀ x, f x = post (x, g (qFn x))) : PolyTimeTuringReducibleFun ea eb f g := by
  have hq_raw : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (qFn x)) :=
    let ⟨Mq⟩ := computableInPolyTime_iff.mp hq
    computableInPolyTime_iff.mpr ⟨{ Mq with outputsFun := fun a ↦ Mq.outputsFun a }⟩
  rcases hg_len with ⟨pG, hpG⟩; rcases hq_raw.exists_output_length_poly with ⟨Bq, hBq⟩
  refine ComputableInPolyTimeWithOracle.of_singleQuery (oracleOf eb g) hq_raw
    ((pfst.prodMk (psnd.comp computableInPolyTime_decodeBinaryNat)).comp hpost)
    ⟨pG.comp Bq, fun x ↦ (length_oracleOf_le_of_bound hpG _).trans
      (by rw [Polynomial.eval_comp]; exact pG.monotone_eval_nat (hBq x))⟩ fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [oracleOf_apply_of_injective heb, decodeBinaryNat_encodeBinaryNat, hf x]
private lemma liftBinaryOp2 {γ γΓ : Type} {ec : γ → List γΓ} {f : ℕ × ℕ → γ}
    {raw : List Bool × List Bool → List γΓ}
    (hraw : ComputableInPolyTime encB2 (id : List γΓ → List γΓ) raw)
    (heq : ∀ a b, ec (f (a, b)) = raw (encodeBinaryNat a, encodeBinaryNat b)) :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) ec f := by
  refine (((computableInPolyTime_filterMap Sum.getLeft?).prodMk
    (computableInPolyTime_filterMap Sum.getRight?)).comp hraw).reencode fun ⟨a, b⟩ ↦ ?_
  simp [heq a b, encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
/-- Power-of-two map `n ↦ 2 ^ n` from `unaryUnit` to `encodeBinaryNat` is polytime computable. -/
theorem computableInPolyTime_twoPow_unary_binary :
    ComputableInPolyTime unaryUnit encodeBinaryNat (fun n ↦ 2 ^ n) := by
  rcases computableInPolyTime_iff.mp
    (((((computableInPolyTime_id unaryUnit).prodMk (pconst false)).comp
      computableInPolyTime_list_replicate).prodMk (pconst [true])).comp
      (computableInPolyTime_list_append.comp computableInPolyTime_normBits)) with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun n ↦ ?_ }⟩
  simpa [normBits_eq_encodeBinaryNat, decodeBinaryNat_append, decodeBinaryNat_replicate_false] using
    M.outputsFun n
private def rawLeStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let ai := q.1.1.1.getD q.1.2 false; let bi := q.1.1.2.getD q.1.2 false
  [(!ai && bi) || ((ai == bi) && q.2.headD false)]
private def rawLe (p : List Bool × List Bool) : Bool :=
  (iterUnary rawLeStep (fun _ ↦ [true]) p (p.1.length + p.2.length)).headD false
private lemma rawLe_eq_decide_le (la lb : List Bool) :
    rawLe (la, lb) = decide (decodeBinaryNat la ≤ decodeBinaryNat lb) := by
  have hinv : ∀ k, iterUnary rawLeStep (fun _ ↦ [true]) (la, lb) k =
      [decide (decodeBinaryNat (la.take k) ≤ decodeBinaryNat (lb.take k))] := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [rawLeStep, List.headD_cons]
      rw [decodeBinaryNat_take_succ, decodeBinaryNat_take_succ]
      have := (decodeBinaryNat_lt_two_pow (la.take k)).trans_le
        (Nat.pow_le_pow_right (by decide) (List.length_take_le k la))
      have := (decodeBinaryNat_lt_two_pow (lb.take k)).trans_le
        (Nat.pow_le_pow_right (by decide) (List.length_take_le k lb))
      cases la.getD k false <;> cases lb.getD k false <;> simp <;> omega
  dsimp only [rawLe]; rw [hinv (la.length + lb.length), List.headD_cons,
    List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
private lemma computableInPolyTime_rawLe : ComputableInPolyTime encB2 encodeBool rawLe :=
  (pSumLen2.iterate_unary (pconst [true])
    ((((pStepAi.not.and pStepBi).or ((pStepAi.beq_bool pStepBi).and pStepHead)).prodMk
      (pconst [])).comp computableInPolyTime_list_cons) (Polynomial.C 1) fun _ j _ ↦ by
        cases j with | zero => simp | succ j => rw [iterUnary_succ]; simp).comp
    computableInPolyTime_list_headD
private def rippleStep (bitFn carryFn : ((List Bool × List Bool) × ℕ) × List Bool → Bool)
    (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool := carryFn q :: bitFn q :: q.2.tail
private lemma pRippleIter {bitFn carryFn : ((List Bool × List Bool) × ℕ) × List Bool → Bool}
    (hbit : ComputableInPolyTime encStep2 encodeBool bitFn)
    (hcarry : ComputableInPolyTime encStep2 encodeBool carryFn) :
    ComputableInPolyTime encB2 idB (fun p ↦ iterUnary (rippleStep bitFn carryFn) (fun _ ↦ [false]) p
      (p.1.length + p.2.length)) := by
  have hstep : ComputableInPolyTime encStep2 idB (rippleStep bitFn carryFn) :=
    ((hcarry.prodMk ((hbit.prodMk (psnd.comp computableInPolyTime_list_tail)).comp
      computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons).of_eq fun _ ↦ rfl
  refine pSumLen2.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1)
    fun p j hj ↦ ?_
  have hlen : ∀ k, (iterUnary (rippleStep bitFn carryFn) (fun _ ↦ [false]) p k).length = k + 1 :=
    fun k ↦ by induction k with
      | zero => simp
      | succ k ih => rw [iterUnary_succ]; dsimp only [rippleStep]; simp [List.length_tail, ih]
  rw [hlen j]; simp only [encB2, idB, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    length_encodeProdList, id_eq]; omega
private def rawSubStep := rippleStep
  (fun q ↦ (!(q.1.1.1.getD q.1.2 false == q.1.1.2.getD q.1.2 false)) != q.2.headD false)
  (fun q ↦ (!(q.1.1.1.getD q.1.2 false) && (q.1.1.2.getD q.1.2 false || q.2.headD false)) ||
    (q.1.1.1.getD q.1.2 false && q.1.1.2.getD q.1.2 false && q.2.headD false))
private def rawSub (p : List Bool × List Bool) : List Bool := if rawLe p then [] else
  normBits (iterUnary rawSubStep (fun _ ↦ [false]) p (p.1.length + p.2.length)).tail.reverse
private lemma rawSub_eq_encodeBinaryNat (la lb : List Bool) :
    rawSub (la, lb) = encodeBinaryNat (decodeBinaryNat la - decodeBinaryNat lb) := by
  dsimp only [rawSub]; rw [rawLe_eq_decide_le]
  by_cases hle : decodeBinaryNat la ≤ decodeBinaryNat lb; · simp [hle]
  simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hinv : ∀ k, ∃ br rev, iterUnary rawSubStep (fun _ ↦ [false]) (la, lb) k = br :: rev ∧
      rev.length = k ∧ decodeBinaryNat (la.take k) + 2 ^ k * br.toNat =
        decodeBinaryNat rev.reverse + decodeBinaryNat (lb.take k) := fun k ↦ by
    induction k with
    | zero => exact ⟨false, [], iterUnary_zero _ _ _, rfl, by simp⟩
    | succ k ih =>
      rcases ih with ⟨br, rev, heq, hlen, hval⟩
      let ai := la.getD k false; let bi := lb.getD k false; let d := (!(ai == bi)) != br
      let br' := (!ai && (bi || br)) || (ai && bi && br)
      have hbit : ai.toNat + 2 * br'.toNat = d.toNat + bi.toNat + br.toNat := by
        dsimp only [d, br']; cases ai <;> cases bi <;> cases br <;> decide
      refine ⟨br', d :: rev, by rw [iterUnary_succ, heq]; rfl, by simp [hlen], ?_⟩
      rw [List.reverse_cons, decodeBinaryNat_append, List.length_reverse, hlen,
        decodeBinaryNat_cons, decodeBinaryNat_nil, decodeBinaryNat_take_succ,
        decodeBinaryNat_take_succ, pow_succ']; have := congrArg (2 ^ k * ·) hbit; linarith
  let N := la.length + lb.length; rcases hinv N with ⟨br, rev, heq, hlen, hval⟩
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hval
  have hbr : br.toNat = 0 := by
    cases br; · rfl
    have := (decodeBinaryNat_lt_two_pow la).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : la.length ≤ N))
    have : decodeBinaryNat rev.reverse < 2 ^ N := by
      simpa [hlen] using decodeBinaryNat_lt_two_pow rev.reverse
    simp only [Bool.toNat_true, mul_one] at hval; omega
  rw [hbr, mul_zero, add_zero] at hval
  rw [heq, List.tail_cons, normBits_eq_encodeBinaryNat]; congr 1; omega
private lemma computableInPolyTime_rawSub : ComputableInPolyTime encB2 idB rawSub :=
  .ite computableInPolyTime_rawLe (pconst []) ((((pRippleIter
    ((pStepAi.beq_bool pStepBi).not.beq_bool pStepHead).not
    ((pStepAi.not.and (pStepBi.or pStepHead)).or ((pStepAi.and pStepBi).and pStepHead))).comp
    computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).comp
    computableInPolyTime_normBits)
private def bitSlice (u : List Bool) (off len : ℕ) : List Bool :=
  (List.range len).map fun i ↦ u.getD (off + i) false
private lemma bitSlice_length (u : List Bool) (off len : ℕ) : (bitSlice u off len).length = len :=
  by simp [bitSlice]
private lemma bitSlice_append_left (u v : List Bool) : bitSlice (u ++ v) 0 u.length = u := by
  refine List.ext_getElem (by simp [bitSlice]) fun i hi _ ↦ ?_
  simp only [bitSlice, List.length_map, List.length_range] at hi ⊢
  rw [List.getElem_map, List.getElem_range, zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]
private lemma normBits_bitSlice_append_right (u v : List Bool) {m : ℕ} (hv : v.length ≤ m) :
    normBits (bitSlice (u ++ v) u.length m) = encodeBinaryNat (decodeBinaryNat v) := by
  have htake : bitSlice (u ++ v) u.length m = v ++ List.replicate (m - v.length) false := by
    refine List.ext_getElem (by simp [bitSlice]; omega) fun i hi _ ↦ ?_
    simp only [bitSlice, List.length_map, List.length_range] at hi ⊢
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right u.length i), Nat.add_sub_cancel_left]
    by_cases hir : i < v.length
    · rw [List.getElem?_eq_getElem hir, Option.getD_some, List.getElem_append_left hir]
    · rw [List.getElem?_eq_none (by omega), Option.getD_none,
        List.getElem_append_right (by omega), List.getElem_replicate]
  rw [normBits_eq_encodeBinaryNat, htake, decodeBinaryNat_append, decodeBinaryNat_replicate_false,
    mul_zero, add_zero]
private lemma pBitSlice {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {u : α → List Bool}
    {off len : α → ℕ} (hu : ComputableInPolyTime ea idB u)
    (hoff : ComputableInPolyTime ea unaryUnit off) (hlen : ComputableInPolyTime ea unaryUnit len) :
    ComputableInPolyTime ea idB (fun x ↦ bitSlice (u x) (off x) (len x)) :=
  hlen.build_bool_list (((pfst.comp hu).prodMk
    (((pfst.comp hoff).prodMk psnd).comp computableInPolyTime_add_unary)).comp
      computableInPolyTime_list_getD)
private def rawDivModStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let n := q.1.1.1.length; let k := n - 1 - q.1.2; let qPart := bitSlice q.2 0 n
  let r1 := bitCons (q.1.1.1.getD k false) (normBits (bitSlice q.2 n (q.1.1.2.length + 1)))
  if decide (0 < (normBits q.1.1.2).length) && rawLe (q.1.1.2, r1) then
    qPart.set k true ++ rawSub (r1, q.1.1.2) else qPart ++ r1
private lemma divMod_arith (m0 b bit : ℕ) (hb : 0 < b) (hbit : bit ≤ 1) :
    let r1 := bit + 2 * (m0 % b)
    (b ≤ r1 → (bit + 2 * m0) / b = 1 + 2 * (m0 / b) ∧ (bit + 2 * m0) % b = r1 - b) ∧
    (¬ b ≤ r1 → (bit + 2 * m0) / b = 2 * (m0 / b) ∧ (bit + 2 * m0) % b = r1) := by
  intro r1; have := Nat.mod_lt m0 hb
  have heq : bit + 2 * m0 = b * (2 * (m0 / b)) + r1 := by
    have := Nat.div_add_mod m0 b; dsimp only [r1]; linarith
  refine ⟨fun hle ↦ ?_, fun hlt' ↦ ?_⟩
  · have heq' : bit + 2 * m0 = b * (1 + 2 * (m0 / b)) + (r1 - b) := by
      (have : b * (1 + 2 * (m0 / b)) = b + b * (2 * (m0 / b)) := by ring); omega
    have hlt : r1 - b < b := by dsimp only [r1]; omega
    rw [heq', Nat.mul_add_div hb, Nat.mul_add_mod, Nat.div_eq_of_lt hlt,
      Nat.mod_eq_of_lt hlt, add_zero]; exact ⟨rfl, rfl⟩
  · have hlt : r1 < b := by omega
    rw [heq, Nat.mul_add_div hb, Nat.mul_add_mod, Nat.div_eq_of_lt hlt,
      Nat.mod_eq_of_lt hlt, add_zero]; exact ⟨rfl, rfl⟩
private lemma rawDivModStep_inv (la lb : List Bool) (hb : 0 < decodeBinaryNat lb) {k : ℕ}
    (hk : k ≤ la.length) : ∃ qBits : List Bool, qBits.length = la.length ∧
      (∀ i < la.length - k, qBits.getD i false = false) ∧
      decodeBinaryNat (qBits.drop (la.length - k)) =
        decodeBinaryNat (la.drop (la.length - k)) / decodeBinaryNat lb ∧
      iterUnary rawDivModStep (fun p ↦ List.replicate p.1.length false) (la, lb) k = qBits ++
        encodeBinaryNat (decodeBinaryNat (la.drop (la.length - k)) % decodeBinaryNat lb) := by
  induction k with
  | zero =>
    refine ⟨List.replicate la.length false, List.length_replicate, fun i hi ↦ ?_, by simp, by simp⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]; simp
  | succ k ih =>
    rcases ih (by omega) with ⟨qBits, hqlen, hqzero, hqval, heq⟩
    let m0 := decodeBinaryNat (la.drop (la.length - k)); let b := decodeBinaryNat lb
    let idx := la.length - 1 - k; let r1 := (la.getD idx false).toNat + 2 * (m0 % b)
    have hrem_len : (encodeBinaryNat (m0 % decodeBinaryNat lb)).length ≤ lb.length :=
      length_encodeBinaryNat_le_of_lt_two_pow lb.length _
        ((Nat.mod_lt m0 hb).trans (decodeBinaryNat_lt_two_pow lb))
    have hb_pos : decide (0 < (normBits lb).length) = true := by
      rw [normBits_eq_encodeBinaryNat, decide_eq_true_eq]
      exact Nat.pos_of_ne_zero fun h ↦ (Nat.ne_of_gt hb)
        (encodeBinaryNat_injective (by simpa [List.length_eq_zero_iff] using h))
    have hstep_eq : iterUnary rawDivModStep (fun p ↦ List.replicate p.1.length false) (la, lb)
        (k + 1) = if b ≤ r1 then qBits.set idx true ++ encodeBinaryNat (r1 - b)
          else qBits ++ encodeBinaryNat r1 := by
      rw [iterUnary_succ, heq]
      have hqP : bitSlice (qBits ++ encodeBinaryNat (m0 % decodeBinaryNat lb)) 0 la.length =
          qBits := by rw [← hqlen, bitSlice_append_left]
      have hrP : normBits (bitSlice (qBits ++ encodeBinaryNat (m0 % decodeBinaryNat lb))
          la.length (lb.length + 1)) = encodeBinaryNat (m0 % decodeBinaryNat lb) := by
        rw [← hqlen, normBits_bitSlice_append_right qBits _ (by omega),
          decodeBinaryNat_encodeBinaryNat]
      dsimp only [rawDivModStep]; rw [hqP, hrP, hb_pos, Bool.true_and, bitCons_encodeBinaryNat,
        rawLe_eq_decide_le, decodeBinaryNat_encodeBinaryNat, rawSub_eq_encodeBinaryNat,
        decodeBinaryNat_encodeBinaryNat]; simp [b, r1, idx]
    have harith := divMod_arith m0 b (la.getD idx false).toNat hb
      (by cases la.getD idx false <;> decide)
    have hval_new : decodeBinaryNat (la.drop (la.length - (k + 1))) =
        (la.getD idx false).toNat + 2 * m0 := by
      rw [drop_sub_succ_eq_cons la hk, decodeBinaryNat_cons]
    by_cases hle : b ≤ r1
    · obtain ⟨hdiv, hmod⟩ := harith.1 hle
      refine ⟨qBits.set idx true, by simp [hqlen], fun i hi ↦ ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : idx ≠ i)]
        exact hqzero i (by omega)
      · have hset_drop : (qBits.set idx true).drop (la.length - (k + 1)) =
            true :: qBits.drop (la.length - k) := by
          rw [show la.length - (k + 1) = idx by omega,
            List.drop_eq_getElem_cons (by simp [hqlen]; omega), List.getElem_set_self,
            show idx + 1 = la.length - k by omega]
          congr 1; refine List.ext_getElem (by simp [hqlen]) fun j hj _ ↦ ?_
          rw [List.getElem_drop, List.getElem_drop, List.getElem_set_ne (by omega)]
        rw [hset_drop, decodeBinaryNat_cons, Bool.toNat_true, hqval, hval_new, hdiv]
      · rw [hstep_eq, ite_eq_left_iff.mpr fun h ↦ (h hle).elim, hval_new, hmod]
    · obtain ⟨hdiv, hmod⟩ := harith.2 hle
      have hq_drop : qBits.drop (la.length - (k + 1)) = false :: qBits.drop (la.length - k) := by
        rw [← hqlen, drop_sub_succ_eq_cons qBits (by omega), hqlen, hqzero _ (by omega)]
      refine ⟨qBits, hqlen, fun i hi ↦ hqzero i (by omega), ?_, ?_⟩
      · rw [hq_drop, decodeBinaryNat_cons, Bool.toNat_false, zero_add, hqval, hval_new, hdiv]
      · rw [hstep_eq, ite_eq_right_iff.mpr fun h ↦ (hle h).elim, hval_new, hmod]
private lemma rawDivModStep_len_bound (la lb : List Bool) (j : ℕ) (hj : j ≤ la.length) :
    (iterUnary rawDivModStep (fun p ↦ List.replicate p.1.length false) (la, lb) j).length ≤
      la.length + lb.length + 2 := by
  by_cases hb : 0 < decodeBinaryNat lb
  · rcases rawDivModStep_inv la lb hb hj with ⟨qBits, hqlen, _, _, heq⟩
    rw [heq, List.length_append, hqlen]
    have := length_encodeBinaryNat_le_of_lt_two_pow lb.length
      (decodeBinaryNat (la.drop (la.length - j)) % decodeBinaryNat lb)
      ((Nat.mod_lt _ hb).trans (decodeBinaryNat_lt_two_pow lb)); omega
  · have hnb : (normBits lb).length = 0 := by
      simp [normBits_eq_encodeBinaryNat, show decodeBinaryNat lb = 0 by omega]
    cases j with
    | zero => simp; omega
    | succ j =>
      rw [iterUnary_succ]; dsimp only [rawDivModStep]
      simp only [hnb, lt_self_iff_false, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, List.length_append, bitSlice_length]
      set u := iterUnary rawDivModStep (fun p ↦ List.replicate p.1.length false) (la, lb) j
      have := bitCons_length_le (la.getD (la.length - 1 - j) false)
        (normBits (bitSlice u la.length (lb.length + 1)))
      have h2 := normBits_length_le (bitSlice u la.length (lb.length + 1))
      rw [bitSlice_length] at h2; omega
private lemma computableInPolyTime_rawDivModLoop : ComputableInPolyTime encB2 idB
    (fun p ↦ iterUnary rawDivModStep (fun q ↦ List.replicate q.1.length false) p p.1.length) := by
  have hn : ComputableInPolyTime encStep2 unaryUnit (fun q ↦ q.1.1.1.length) := pStepLa.comp pLenB
  have hidx := (((hn.prodMk (pconst 1)).comp computableInPolyTime_sub_unary).prodMk pStepK).comp
    computableInPolyTime_sub_unary
  have hqPart := pBitSlice (ea := encStep2) psnd (pconst 0) hn
  have hr1 := (((pStepLa.prodMk hidx).comp computableInPolyTime_list_getD).prodMk
    ((pBitSlice (ea := encStep2) psnd hn ((pStepLb.comp pLenB).comp
      computableInPolyTime_succ_unary)).comp computableInPolyTime_normBits)).comp
    computableInPolyTime_bitCons
  have hcond := ((((pconst (eb := unaryUnit) 0).prodMk
    ((pStepLb.comp computableInPolyTime_normBits).comp pLenB)).comp
    computableInPolyTime_lt_unary).and ((pStepLb.prodMk hr1).comp computableInPolyTime_rawLe))
  exact (pfst.comp pLenB).iterate_unary
    (((pfst.comp pLenB).prodMk (pconst false)).comp computableInPolyTime_list_replicate)
    (ComputableInPolyTime.ite hcond
      (((((hqPart.prodMk hidx).prodMk (pconst true)).comp computableInPolyTime_list_set).prodMk
        ((hr1.prodMk pStepLb).comp computableInPolyTime_rawSub)).comp
          computableInPolyTime_list_append)
      ((hqPart.prodMk hr1).comp computableInPolyTime_list_append)) (Polynomial.X + Polynomial.C 2)
    fun ⟨la, lb⟩ j hj ↦ (rawDivModStep_len_bound la lb j (by simpa using hj)).trans (by
      simp only [idB, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, id_eq]; omega)
/-- Binary division `(a, b) ↦ a / b` on `encodeBinaryNat` (`a / 0 = 0`) is polytime computable. -/
theorem computableInPolyTime_div_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 / p.2) := by
  refine liftBinaryOp2 (ComputableInPolyTime.ite
    ((((psnd.comp computableInPolyTime_normBits).comp pLenB).prodMk
      (pconst (eb := unaryUnit) 0)).comp computableInPolyTime_eq_unary) (pconst [])
    ((pBitSlice (ea := encB2) computableInPolyTime_rawDivModLoop (pconst 0)
      (pfst.comp pLenB)).comp computableInPolyTime_normBits)) fun a b ↦ ?_
  dsimp only [Function.comp_apply]; by_cases hb : b = 0
  · subst hb; simp [normBits_eq_encodeBinaryNat]
  have hbp : 0 < decodeBinaryNat (encodeBinaryNat b) := by
    rw [decodeBinaryNat_encodeBinaryNat]; exact Nat.pos_of_ne_zero hb
  have hne : (normBits (encodeBinaryNat b)).length ≠ 0 := by
    rw [normBits_eq_encodeBinaryNat, decodeBinaryNat_encodeBinaryNat]
    exact fun h ↦ hb (encodeBinaryNat_injective (by simpa [List.length_eq_zero_iff] using h))
  simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
  rcases rawDivModStep_inv (encodeBinaryNat a) (encodeBinaryNat b) hbp le_rfl with
    ⟨qBits, hqlen, _, hqval, heq⟩
  rw [heq, ← hqlen, bitSlice_append_left, normBits_eq_encodeBinaryNat]; congr 1
  simpa [hqlen] using hqval.symm
/-- Binary remainder `(a, b) ↦ a % b` on `encodeBinaryNat` is computable in polynomial time. -/
theorem computableInPolyTime_mod_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 % p.2) :=
  ((pfst.prodMk ((psnd.prodMk computableInPolyTime_div_binary).comp
    computableInPolyTime_mul_binary)).comp computableInPolyTime_sub_binary).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only [Function.comp_apply]; have := Nat.div_add_mod a b; omega
/-! ### Section 4: Nonnegative Rational Encoding and Non-Vacuity / Sharpness Witnesses -/
/-- Canonical injective encoding of `{q : ℚ // 0 ≤ q}` as `(q.1.num.natAbs, q.1.den)` in binary. -/
def encodeNonnegRat (q : {q : ℚ // 0 ≤ q}) : List (Bool ⊕ Bool) :=
  encodeProdList encodeBinaryNat encodeBinaryNat (q.val.num.natAbs, q.val.den)
lemma encodeNonnegRat_def (q : {q : ℚ // 0 ≤ q}) : encodeNonnegRat q =
    encodeProdList encodeBinaryNat encodeBinaryNat (q.val.num.natAbs, q.val.den) := by rfl
/-- `encodeNonnegRat` is injective on `{q : ℚ // 0 ≤ q}`. -/
theorem encodeNonnegRat_injective : Function.Injective encodeNonnegRat := by
  intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
  have hL := congrArg (List.filterMap Sum.getLeft?) heq
  have hR := congrArg (List.filterMap Sum.getRight?) heq
  simp only [encodeNonnegRat_def, encodeProdList_apply, List.filterMap_append, List.filterMap_map,
    Function.comp_def, Sum.getLeft?_inl, Sum.getLeft?_inr, Sum.getRight?_inl, Sum.getRight?_inr,
    List.filterMap_some, List.filterMap_none, List.append_nil, List.nil_append] at hL hR
  have hnum_abs : q₁.num.natAbs = q₂.num.natAbs := encodeBinaryNat_injective hL
  have := Rat.num_nonneg.mpr hq₁; have := Rat.num_nonneg.mpr hq₂
  have hnum : q₁.num = q₂.num := by omega
  exact Subtype.ext (Rat.ext hnum (encodeBinaryNat_injective hR))
/-- Extracting `q.1.num.natAbs` in binary from `encodeNonnegRat q` is computable in poly time. -/
theorem computableInPolyTime_nonnegRat_num :
    ComputableInPolyTime encodeNonnegRat encodeBinaryNat (fun q ↦ q.val.num.natAbs) :=
  let ⟨M⟩ := computableInPolyTime_iff.mp (computableInPolyTime_fst encodeBinaryNat encodeBinaryNat)
  computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun q ↦ M.outputsFun (q.val.num.natAbs, q.val.den) }⟩
/-- Extracting `q.1.den` in binary from `encodeNonnegRat q` is computable in polynomial time. -/
theorem computableInPolyTime_nonnegRat_den :
    ComputableInPolyTime encodeNonnegRat encodeBinaryNat (fun q ↦ q.val.den) :=
  let ⟨M⟩ := computableInPolyTime_iff.mp (computableInPolyTime_snd encodeBinaryNat encodeBinaryNat)
  computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun q ↦ M.outputsFun (q.val.num.natAbs, q.val.den) }⟩
/-- Without injectivity of `eb`, `oracleOf eb g (eb y)` need not equal `encodeBinaryNat (g y)`. -/
theorem exists_oracleOf_ne_of_not_injective :
    ∃ (eb : Bool → List Bool) (g : Bool → ℕ) (y : Bool),
      oracleOf eb g (eb y) ≠ encodeBinaryNat (g y) := by
  refine ⟨fun _ ↦ [], fun b ↦ if b then 1 else 0, ?_⟩
  by_cases h : oracleOf (fun _ : Bool ↦ ([] : List Bool)) (fun b ↦ if b then 1 else 0) [] = []
  · exact ⟨true, by simp [h, encodeBinaryNat_def, Nat.one_bits]⟩
  · exact ⟨false, by simpa using h⟩
/-- Concrete non-vacuity witness: `0`, `1/2`, and `3/2` receive distinct `encodeNonnegRat` codes. -/
theorem exists_encodeNonnegRat_ne :
    encodeNonnegRat ⟨0, le_rfl⟩ ≠ encodeNonnegRat ⟨(1 : ℚ) / 2, by norm_num⟩ ∧
      encodeNonnegRat ⟨(1 : ℚ) / 2, by norm_num⟩ ≠ encodeNonnegRat ⟨(3 : ℚ) / 2, by norm_num⟩ :=
  ⟨fun h ↦ by have := congrArg Subtype.val (encodeNonnegRat_injective h); norm_num at this,
   fun h ↦ by have := congrArg Subtype.val (encodeNonnegRat_injective h); norm_num at this⟩
/-- End-to-end non-vacuity witness: `M ↦ 2 * zeroOnePermCount M` reduces to `zeroOnePermCount`. -/
theorem polyTimeTuringReducibleFun_scaled_zeroOnePermCount :
    PolyTimeTuringReducibleFun encodeZeroOneMatrix encodeZeroOneMatrix
      (fun M ↦ 2 * zeroOnePermCount M) zeroOnePermCount :=
  PolyTimeTuringReducibleFun.of_singleQuery encodeZeroOneMatrix_injective
    (computableInPolyTime_id encodeZeroOneMatrix)
    (((pconst 2).prodMk psnd).comp computableInPolyTime_mul_binary)
    zeroOnePermCount_inSharpP.length_encodeBinaryNat_le_poly fun _ ↦ rfl
end Computability
