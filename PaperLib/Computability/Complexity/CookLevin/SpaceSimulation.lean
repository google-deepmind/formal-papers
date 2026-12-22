module

public import PaperLib.Computability.Complexity.CookLevin.MicroMachine

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Space-Bounded Micro-Step Simulation Soundness for `Turing.FinTM2`

Establishes space-bounded micro-step simulation soundness (`Computability.compileFinTM2_sim_space`)
for the uniform finite-stack micro-machine compilation `Computability.compileFinTM2`: if a finite
multi-stack Turing machine `tm` halts on input `L` with output `L'` while maintaining total stack
length at most `S` at every macro-step, then `compileFinTM2 tm` reaches a halted micro-configuration
producing `L'.head?` while keeping every stack of length at most `S + (compileFinTM2 tm).maxDepth`
at every micro-step.

## Main declarations

- `Computability.compileFinTM2_sim_space`

## References

* Kuize Zhang, *A remark on diagnosability verification*, arXiv:2606.07701 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open Turing StateTransition

private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

private lemma microStep_compilePos {K Λ σ Sym PC : Type} [DecidableEq K]
    (entry : Λ → PC) (prog : PC → MicroOp K PC σ Sym)
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) (emb : StmtPos q → PC)
    (hprog : ∀ p, prog (emb p) = compilePos entry q emb p)
    (v : σ) (S : K → List Sym) :
    ∃ d, 1 ≤ d ∧ d ≤ stmtDepth q ∧
      (microStep prog)^[d] (some (emb (.here q)), v, S) =
        let res := TM2.stepAux q v S
        (res.l.map entry, res.var, res.stk) := by
  induction q generalizing v S with
  | push k f q ih =>
    have hp : prog (emb (.here (.push k f q))) = .push k f (emb (.push (.here q))) :=
      hprog (.here _)
    have h0 : microStep prog (some (emb (.here (.push k f q))), v, S) =
        (some (emb (.push (.here q))), v, Function.update S k (f v :: S k)) := by
      simp only [microStep_def, microStepCtrl_def, hp]
      congr 1; congr 1; funext k'
      simp only [microStepStk_def, hp]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .push) (fun p ↦ hprog (.push p)) v (Function.update S k (f v :: S k))
      with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, ?_, ?_⟩
    · rw [stmtDepth_def]; dsimp only; omega
    · rw [Function.iterate_succ_apply, h0]; exact hrun
  | peek k f q ih =>
    have hp : prog (emb (.here (.peek k f q))) = .peek k f (emb (.peek (.here q))) :=
      hprog (.here _)
    have h0 : microStep prog (some (emb (.here (.peek k f q))), v, S) =
        (some (emb (.peek (.here q))), f v (S k).head?, S) := by
      simp [microStep_def, microStepCtrl_def, microReadHead_def, microStepStk_def, hp]
    rcases ih (emb ∘ .peek) (fun p ↦ hprog (.peek p)) (f v (S k).head?) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, ?_, ?_⟩
    · rw [stmtDepth_def]; dsimp only; omega
    · rw [Function.iterate_succ_apply, h0]; exact hrun
  | pop k f q ih =>
    have hp : prog (emb (.here (.pop k f q))) = .pop k f (emb (.pop (.here q))) := hprog (.here _)
    have h0 : microStep prog (some (emb (.here (.pop k f q))), v, S) =
        (some (emb (.pop (.here q))), f v (S k).head?, Function.update S k (S k).tail) := by
      simp only [microStep_def, microStepCtrl_def, microReadHead_def, hp]
      congr 1; congr 1; funext k'
      simp only [microStepStk_def, hp]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .pop) (fun p ↦ hprog (.pop p)) (f v (S k).head?)
      (Function.update S k (S k).tail) with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, ?_, ?_⟩
    · rw [stmtDepth_def]; dsimp only; omega
    · rw [Function.iterate_succ_apply, h0]; exact hrun
  | load a q ih =>
    have hp : prog (emb (.here (.load a q))) = .load a (emb (.load (.here q))) := hprog (.here _)
    have h0 : microStep prog (some (emb (.here (.load a q))), v, S) =
        (some (emb (.load (.here q))), a v, S) := by
      simp [microStep_def, microStepCtrl_def, microStepStk_def, hp]
    rcases ih (emb ∘ .load) (fun p ↦ hprog (.load p)) (a v) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, ?_, ?_⟩
    · rw [stmtDepth_def]; dsimp only; omega
    · rw [Function.iterate_succ_apply, h0]; exact hrun
  | branch c q₁ q₂ ih₁ ih₂ =>
    have hp : prog (emb (.here (.branch c q₁ q₂))) =
        .branch c (emb (.branchL (.here q₁))) (emb (.branchR (.here q₂))) := hprog (.here _)
    cases hcv : c v
    · have h0 : microStep prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.branchR (.here q₂))), v, S) := by
        simp [microStep_def, microStepCtrl_def, microStepStk_def, hp, hcv]
      rcases ih₂ (emb ∘ .branchR) (fun p ↦ hprog (.branchR p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, ?_, ?_⟩
      · rw [stmtDepth_def]; dsimp only; omega
      · rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
    · have h0 : microStep prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.branchL (.here q₁))), v, S) := by
        simp [microStep_def, microStepCtrl_def, microStepStk_def, hp, hcv]
      rcases ih₁ (emb ∘ .branchL) (fun p ↦ hprog (.branchL p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, ?_, ?_⟩
      · rw [stmtDepth_def]; dsimp only; omega
      · rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
  | goto l =>
    have hp : prog (emb (.here (.goto l))) = .goto (entry ∘ l) := hprog (.here _)
    refine ⟨1, le_rfl, ?_, ?_⟩
    · rw [stmtDepth_def]
    · simp [microStep_def, microStepCtrl_def, microStepStk_def, hp, TM2.stepAux]
  | halt =>
    have hp : prog (emb (.here .halt)) = .halt := hprog (.here _)
    refine ⟨1, le_rfl, ?_, ?_⟩
    · rw [stmtDepth_def]
    · simp [microStep_def, microStepCtrl_def, microStepStk_def, hp, TM2.stepAux]

private lemma stepAux_compileStmtUni {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (q : TM2.Stmt Γ Λ σ) (mkC : Fin (stmtPushCount q) × σ → Fin C)
    (hmk : ∀ (i : Fin (stmtPushCount q)) (s : σ) (k : K),
      ev k (mkC (i, s)) = stmtPushLookup k q i s)
    (v : Fin nσ) (S : Fin nK → List (Fin C))
    (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
    (∀ k c, c ∈ (TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) v S).stk (eK k) →
      (ev k c).isSome) ∧
    decodeUniCfg eK eΛ eσ ev (TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) v S) =
      TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
  induction q generalizing v S with
  | push k f q ih =>
    have hpushL :
        TM2.stepAux (compileStmtUni eK eΛ eσ ev (.push k f q) mkC) v S =
          TM2.stepAux (compileStmtUni eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2))) v
            (Function.update S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k))) := rfl
    have hpushR :
        TM2.stepAux (.push k f q) (eσ.symm v) (fun k' ↦ (S (eK k')).filterMap (ev k')) =
          TM2.stepAux q (eσ.symm v)
            (Function.update (fun k' ↦ (S (eK k')).filterMap (ev k')) k
              (f (eσ.symm v) :: (S (eK k)).filterMap (ev k))) := rfl
    rw [hpushL, hpushR]
    have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
      have h0 := hmk (Fin.last (stmtPushCount q)) (eσ.symm v) k
      have h1 : stmtPushLookup k (.push k f q) (Fin.last (stmtPushCount q)) (eσ.symm v) =
          some (f (eσ.symm v)) := by
        change Fin.lastCases (motive := fun _ ↦ Option (Γ k))
          (if h : k = k then some (h ▸ f (eσ.symm v)) else none) _ (Fin.last _) = _
        rw [Fin.lastCases_last]; exact dite_eq_left rfl
      exact h0.trans h1
    have hS' : ∀ k' c,
        c ∈ Function.update S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') →
        (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have hmk' : ∀ (j : Fin (stmtPushCount q)) (s : σ) (k' : K),
        ev k' ((fun p : Fin (stmtPushCount q) × σ ↦ mkC (p.1.castSucc, p.2)) (j, s)) =
          stmtPushLookup k' q j s := fun j s k' ↦ by
      have h0 := hmk j.castSucc s k'
      have h1 : stmtPushLookup k' (.push k f q) j.castSucc s = stmtPushLookup k' q j s :=
        Fin.lastCases_castSucc j
      exact h0.trans h1
    have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2)) hmk' v _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    congr 1; funext k'
    by_cases hk : k' = k
    · subst hk
      simp only [Function.update_self, List.filterMap_cons_some hev_last]
    · simp only [Function.update_of_ne hk, Function.update_of_ne (eK.injective.ne hk)]
  | peek k f q ih =>
    have hpeekL :
        TM2.stepAux (compileStmtUni eK eΛ eσ ev (.peek k f q) mkC) v S =
          TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC)
            (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S := rfl
    have hpeekR :
        TM2.stepAux (.peek k f q) (eσ.symm v) (fun k' ↦ (S (eK k')).filterMap (ev k')) =
          TM2.stepAux q (f (eσ.symm v) ((S (eK k)).filterMap (ev k)).head?)
            (fun k' ↦ (S (eK k')).filterMap (ev k')) := rfl
    rw [hpeekL, hpeekR]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, hhead])⟩
  | pop k f q ih =>
    have hpopL :
        TM2.stepAux (compileStmtUni eK eΛ eσ ev (.pop k f q) mkC) v S =
          TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC)
            (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k))))
            (Function.update S (eK k) (S (eK k)).tail) := rfl
    have hpopR :
        TM2.stepAux (.pop k f q) (eσ.symm v) (fun k' ↦ (S (eK k')).filterMap (ev k')) =
          TM2.stepAux q (f (eσ.symm v) ((S (eK k)).filterMap (ev k)).head?)
            (Function.update (fun k' ↦ (S (eK k')).filterMap (ev k')) k
              ((S (eK k)).filterMap (ev k)).tail) := rfl
    rw [hpopL, hpopR]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have htail : ((S (eK k)).tail).filterMap (ev k) = ((S (eK k)).filterMap (ev k)).tail := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have hS' : ∀ k' c, c ∈ Function.update S (eK k) (S (eK k)).tail (eK k') → (ev k' c).isSome := by
      intro k' c hc
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ :=
      ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    rw [Equiv.symm_apply_apply, hhead]
    congr 1; funext k'
    by_cases hk : k' = k
    · subst hk; simp only [Function.update_self, htail]
    · simp only [Function.update_of_ne hk, Function.update_of_ne (eK.injective.ne hk)]
  | load a q ih =>
    have hloadL :
        TM2.stepAux (compileStmtUni eK eΛ eσ ev (.load a q) mkC) v S =
          TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) (eσ (a (eσ.symm v))) S := rfl
    have hloadR :
        TM2.stepAux (.load a q) (eσ.symm v) (fun k' ↦ (S (eK k')).filterMap (ev k')) =
          TM2.stepAux q (a (eσ.symm v)) (fun k' ↦ (S (eK k')).filterMap (ev k')) := rfl
    rw [hloadL, hloadR]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hc : c (eσ.symm v)
    · have hbranchL :
          TM2.stepAux (compileStmtUni eK eΛ eσ ev (.branch c q₁ q₂) mkC) v S =
            TM2.stepAux (compileStmtUni eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
              v S := by
        change cond (c (eσ.symm v)) _ _ = _
        rw [hc]; rfl
      have hbranchR :
          TM2.stepAux (.branch c q₁ q₂) (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) =
            TM2.stepAux q₂ (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
        change cond (c (eσ.symm v)) _ _ = _
        rw [hc]; rfl
      rw [hbranchL, hbranchR]
      refine ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      have h0 := hmk (Fin.natAdd (stmtPushCount q₁) j) s k'
      have h1 : stmtPushLookup k' (.branch c q₁ q₂) (Fin.natAdd (stmtPushCount q₁) j) s =
          stmtPushLookup k' q₂ j s := Fin.addCases_right j
      exact h0.trans h1
    · have hbranchL :
          TM2.stepAux (compileStmtUni eK eΛ eσ ev (.branch c q₁ q₂) mkC) v S =
            TM2.stepAux (compileStmtUni eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
              v S := by
        change cond (c (eσ.symm v)) _ _ = _
        rw [hc]; rfl
      have hbranchR :
          TM2.stepAux (.branch c q₁ q₂) (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) =
            TM2.stepAux q₁ (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
        change cond (c (eσ.symm v)) _ _ = _
        rw [hc]; rfl
      rw [hbranchL, hbranchR]
      refine ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      have h0 := hmk (Fin.castAdd (stmtPushCount q₂) j) s k'
      have h1 : stmtPushLookup k' (.branch c q₁ q₂) (Fin.castAdd (stmtPushCount q₂) j) s =
          stmtPushLookup k' q₁ j s := Fin.addCases_left j
      exact h0.trans h1
  | goto l =>
    exact ⟨hS, cfg_ext
      (by change (some (eΛ (l (eσ.symm v)))).map eΛ.symm = some (l (eσ.symm v)); simp)
      (by change eσ.symm v = eσ.symm v; rfl) (fun _ ↦ rfl)⟩
  | halt => exact ⟨hS, rfl⟩

/-- Space-bounded simulation soundness for `compileFinTM2`: if `tm` halts on `L` with `L'` in
`steps` macro-steps while keeping total stack length `∑ k, (c.stk k).length ≤ S` at every step,
then `compileFinTM2 tm` reaches a halted configuration in `d` micro-steps whose intermediate
configurations all have every stack of length at most `S + (compileFinTM2 tm).maxDepth`. -/
theorem compileFinTM2_sim_space {tm : FinTM2} {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)}
    {steps S : ℕ}
    (heval : (flip bind (TM2.step tm.m))^[steps] (some (initList tm L)) = some (haltList tm L'))
    (hspace : let _ := tm.kFin
      ∀ t ≤ steps, ∀ c, (flip bind (TM2.step tm.m))^[t] (some (initList tm L)) = some c →
        (∑ k : tm.K, (c.stk k).length) ≤ S) :
    let M := compileFinTM2 tm
    ∃ d : ℕ,
      let res := (microStep M.prog)^[d] (M.initMicro L)
      res.1 = none ∧ (res.2.2 (M.eK tm.k₁)).head?.bind (M.ev tm.k₁) = L'.head? ∧
        ∀ t ≤ d, ∀ k : Fin M.nK, (((microStep M.prog)^[t] (M.initMicro L)).2.2 k).length ≤
          S + M.maxDepth := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : RawSym tm ≃ Fin (Fintype.card (RawSym tm)) := Fintype.equivFin (RawSym tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, StmtPos (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, stmtDepth (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ stmtDepth (mUni l')) (Finset.mem_univ l)
  let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  have hinSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a := fun a ↦ by
    change evalRawSym tm tm.k₀ (eC.symm (eC (.inl a))) = some a
    rw [Equiv.symm_apply_apply]
    change (let _ := tm.kDecidableEq; if h : tm.k₀ = tm.k₀ then some (h ▸ a) else none) = some a
    exact dite_eq_left rfl
  have hlen_filter : ∀ (k : tm.K) (xs : List (Fin C)),
      (∀ c ∈ xs, (ev k c).isSome) → (xs.filterMap (ev k)).length = xs.length := by
    intro k xs; induction xs with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro hcs
      have hc : (ev k c).isSome := hcs c (by simp)
      rcases hev : ev k c with _ | a
      · rw [hev] at hc; cases hc
      · rw [List.filterMap_cons_some hev, List.length_cons, List.length_cons,
          ih (fun c' hc' ↦ hcs c' (by simp [hc']))]
  have hsingle_le : ∀ (f : tm.K → ℕ) (k : tm.K), f k ≤ ∑ k₀ : tm.K, f k₀ := by
    intro f k
    have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
    omega
  have hsim : ∀ (s : ℕ) (ol : Option (Fin nΛ)) (v : Fin nσ) (S_uni : Fin nK → List (Fin C)),
      (∀ k c, c ∈ S_uni (eK k) → (ev k c).isSome) →
      (∀ k', (S_uni k').length ≤ S) →
      (∀ t ≤ s, ∀ c, (flip bind tm.step)^[t] (some (decodeUniCfg eK eΛ eσ ev ⟨ol, v, S_uni⟩)) =
        some c → (∑ k : tm.K, (c.stk k).length) ≤ S) →
      (flip bind tm.step)^[s] (some (decodeUniCfg eK eΛ eσ ev ⟨ol, v, S_uni⟩)) =
        some (haltList tm L') →
      ∃ d : ℕ,
        let res := (microStep prog)^[d] (ol.map entry, v, S_uni)
        res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
          (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L' ∧
          ∀ t ≤ d, ∀ k' : Fin nK,
            (((microStep prog)^[t] (ol.map entry, v, S_uni)).2.2 k').length ≤ S + maxDepth := by
    intro s; induction s with
    | zero =>
      intro ol v S_uni hS hlen _ h0
      have hcfg : decodeUniCfg eK eΛ eσ ev ⟨ol, v, S_uni⟩ = haltList tm L' := Option.some.inj h0
      cases ol with
      | none =>
        refine ⟨0, rfl, hS, ?_, fun t ht k' ↦ ?_⟩
        · have hstk := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk tm.k₁) hcfg
          change (S_uni (eK tm.k₁)).filterMap (ev tm.k₁) =
            (let _ := tm.kDecidableEq; if h : tm.k₁ = tm.k₁ then h ▸ L' else []) at hstk
          exact hstk.trans (dite_eq_left rfl)
        · obtain rfl := Nat.eq_zero_of_le_zero ht
          exact (hlen k').trans (Nat.le_add_right S maxDepth)
      | some l =>
        have hl := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.l) hcfg
        change (some l).map eΛ.symm = none at hl
        cases hl
    | succ s ih =>
      intro ol v S_uni hS hlen hsp hst
      cases ol with
      | none =>
        rw [Function.iterate_succ_apply] at hst
        have hs0 : flip bind tm.step (some (decodeUniCfg eK eΛ eσ ev ⟨none, v, S_uni⟩)) = none :=
          rfl
        rw [hs0, iterate_bind_none] at hst; cases hst
      | some l =>
        have hmk : ∀ (i : Fin (stmtPushCount (tm.m (eΛ.symm l)))) (st : tm.σ) (k : tm.K),
            ev k (eC (.inr ⟨eΛ.symm l, i, st⟩)) = stmtPushLookup k (tm.m (eΛ.symm l)) i st :=
          fun i st k ↦ by
            change evalRawSym tm k (eC.symm (eC (.inr ⟨eΛ.symm l, i, st⟩))) = _
            rw [Equiv.symm_apply_apply]; rfl
        have ⟨hinv, hdec⟩ := stepAux_compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
          (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S_uni hS
        have hs1 : tm.step (decodeUniCfg eK eΛ eσ ev ⟨some l, v, S_uni⟩) =
            some (decodeUniCfg eK eΛ eσ ev (TM2.stepAux (mUni l) v S_uni)) := by
          change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
            (fun k ↦ (S_uni (eK k)).filterMap (ev k))) = _
          exact congrArg some hdec.symm
        rw [iterate_bind_some_step tm.step s hs1] at hst
        have hprog_l : ∀ p : StmtPos (mUni l),
            prog (ePC ⟨l, p⟩) = compilePos entry (mUni l) (fun q ↦ ePC ⟨l, q⟩) p := fun p ↦ by
          dsimp only [prog]; rw [Equiv.symm_apply_apply]
        obtain ⟨d₁, _, hd₁, hmicro₁⟩ := microStep_compilePos entry prog (mUni l)
          (fun p ↦ ePC ⟨l, p⟩) hprog_l v S_uni
        set nxt := TM2.stepAux (mUni l) v S_uni
        have hsp_nxt : ∀ t ≤ s, ∀ c,
            (flip bind tm.step)^[t] (some (decodeUniCfg eK eΛ eσ ev nxt)) = some c →
            (∑ k : tm.K, (c.stk k).length) ≤ S := by
          intro t ht c hc
          apply hsp (t + 1) (by omega) c
          rw [iterate_bind_some_step tm.step t hs1]
          exact hc
        have hnxt_sum : (∑ k : tm.K, ((decodeUniCfg eK eΛ eσ ev nxt).stk k).length) ≤ S :=
          hsp_nxt 0 (Nat.zero_le s) _ rfl
        have hnxt_len : ∀ k' : Fin nK, (nxt.stk k').length ≤ S := by
          intro k'
          let k := eK.symm k'
          have hk' : eK k = k' := eK.apply_symm_apply k'
          have h1 : (nxt.stk (eK k)).length = ((decodeUniCfg eK eΛ eσ ev nxt).stk k).length :=
            (hlen_filter k (nxt.stk (eK k)) (hinv k)).symm
          have h2 := hsingle_le (fun k₀ ↦ ((decodeUniCfg eK eΛ eσ ev nxt).stk k₀).length) k
          rw [← hk', h1]
          exact h2.trans hnxt_sum
        obtain ⟨d₂, hpc₂, hinv₂, hflt₂, hlen₂⟩ := ih nxt.l nxt.var nxt.stk hinv hnxt_len
          hsp_nxt hst
        refine ⟨d₁ + d₂, ?_, ?_, ?_, ?_⟩
        · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
          have hmicro₁' :
              (microStep prog)^[d₁] (Option.map entry (some l), v, S_uni) =
                (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
          rw [hmicro₁']; exact hpc₂
        · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
          have hmicro₁' :
              (microStep prog)^[d₁] (Option.map entry (some l), v, S_uni) =
                (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
          rw [hmicro₁']; exact hinv₂
        · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
          have hmicro₁' :
              (microStep prog)^[d₁] (Option.map entry (some l), v, S_uni) =
                (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
          rw [hmicro₁']; exact hflt₂
        · intro t ht k'
          by_cases htd₁ : t ≤ d₁
          · have hstep_le := length_iterate_microStep_le prog
              (Option.map entry (some l), v, S_uni) t k'
            have hd₁_max : d₁ ≤ maxDepth := hd₁.trans (hDepth_ge l)
            have hk_le := hlen k'
            dsimp only at hstep_le ⊢
            omega
          · have hsplit : t = (t - d₁) + d₁ := by omega
            rw [hsplit, Function.iterate_add_apply]
            have hmicro₁' :
                (microStep prog)^[d₁] (Option.map entry (some l), v, S_uni) =
                  (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
            rw [hmicro₁']
            exact hlen₂ (t - d₁) (by omega) k'
  let initS : Fin nK → List (Fin C) := fun k ↦ if k = eK tm.k₀ then L.map inSym else []
  have hinit_inv : ∀ k c, c ∈ initS (eK k) → (ev k c).isSome := fun k c hc ↦ by
    dsimp only [initS] at hc
    by_cases hk : k = tm.k₀
    · subst hk; rw [ite_eq_left rfl] at hc
      rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; simp [hinSym_ev]
    · rw [ite_eq_right (eK.injective.ne hk)] at hc; cases hc
  have hinit_dec : decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩ =
      initList tm L := by
    refine cfg_ext
      (by change (some (eΛ tm.main)).map eΛ.symm = some tm.main; simp)
      (by change eσ.symm (eσ tm.initialState) = tm.initialState; simp) fun k ↦ ?_
    by_cases hk : k = tm.k₀
    · subst hk
      have h1 : (decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩).stk
          tm.k₀ = (L.map inSym).filterMap (ev tm.k₀) := by
        change (if eK tm.k₀ = eK tm.k₀ then L.map inSym else []).filterMap (ev tm.k₀) = _
        rw [ite_eq_left rfl]
      have hflt : L.filterMap (ev tm.k₀ ∘ inSym) = L := by
        have hgo : ∀ xs : List (tm.Γ tm.k₀), xs.filterMap (ev tm.k₀ ∘ inSym) = xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as ih => rw [List.filterMap_cons_some (by simpa using hinSym_ev a), ih]
        exact hgo L
      rw [h1, List.filterMap_map, hflt]; simp [initList]
    · have h1 : (decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩).stk k =
          [] := by
        change (if eK k = eK tm.k₀ then L.map inSym else []).filterMap (ev k) = []
        rw [ite_eq_right (eK.injective.ne hk)]; rfl
      rw [h1]; simp [initList, hk]
  have hinit_sum : (∑ k : tm.K, ((initList tm L).stk k).length) ≤ S :=
    hspace 0 (Nat.zero_le steps) (initList tm L) rfl
  have hinit_len : ∀ k' : Fin nK, (initS k').length ≤ S := by
    intro k'
    dsimp only [initS]
    by_cases hk : k' = eK tm.k₀
    · subst hk; rw [ite_eq_left rfl, List.length_map]
      have h1 := hsingle_le (fun k₀ ↦ ((initList tm L).stk k₀).length) tm.k₀
      have h2 : ((initList tm L).stk tm.k₀).length = L.length := by simp [initList]
      omega
    · rw [ite_eq_right hk]; simp
  have hout_eq : (flip bind tm.step)^[steps]
      (some (decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
      some (haltList tm L') := by
    rw [hinit_dec]; exact heval
  have hsp_eq : ∀ t ≤ steps, ∀ c,
      (flip bind tm.step)^[t]
        (some (decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
        some c → (∑ k : tm.K, (c.stk k).length) ≤ S := by
    intro t ht c hc; rw [hinit_dec] at hc; exact hspace t ht c hc
  obtain ⟨d, hpc, hres_inv, hres_flt, hlen_all⟩ :=
    hsim steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hinit_len hsp_eq hout_eq
  dsimp only [Option.map] at hpc hres_inv hres_flt hlen_all
  refine ⟨d, hpc, ?_, hlen_all⟩
  change (((microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2
    (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head?
  rw [← hres_flt]
  rcases hSk : ((microStep prog)^[d]
      (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁) with _ | ⟨c, cs⟩
  · rfl
  · have hc : (ev tm.k₁ c).isSome := hres_inv tm.k₁ c (by simp [hSk])
    rcases hev : ev tm.k₁ c with _ | x
    · rw [hev] at hc; cases hc
    · rw [List.filterMap_cons_some hev]
      simp only [List.head?_cons, Option.bind_some]
      exact hev

end Computability
