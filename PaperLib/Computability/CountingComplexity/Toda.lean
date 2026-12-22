module

public import PaperLib.Computability.CountingComplexity.Tarui

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Toda's Theorem and $\mathrm{PP}$-Hardness Transfer

This module develops a bounded unary iteration combinator for polynomial-time decision-oracle
multi-stack Turing machines (`Computability.OracleComputableInPolyTime.iterate_unary`), applies it
to perform binary search against a $\mathrm{PP}$ oracle over the modulus-amplified $\#\mathrm{P}$
witness from `Tarui.lean` to prove **Toda's theorem**
($\mathrm{PH} \subseteq \mathrm{P}^{\mathrm{PP}}$), and derives the $\mathrm{PP}$-hardness to
$\mathrm{PH}$-Turing-hardness transfer theorems (both for universal $\mathrm{PP}$-hardness over
injective binary encodings and for same-encoding $\mathrm{PP}$-hardness over bijective binary
encodings, including `id`). All results are proved strictly under standard Lean axioms.

## Main declarations

- **Oracle iteration combinator**: `Computability.OracleComputableInPolyTime.iterate_unary`.
- **Toda's theorem**: `Computability.inPH_inPOracleClass_PP`.
- **Hardness transfer**: `Computability.isUniversalPPHard_isPHHardTuring`,
  `Computability.isPPHard_isPHHardTuring`, `Computability.isPPHard_id_isPHHardTuring`.
- **Non-vacuity witness**: `Computability.exists_toda_witness`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Oracle Multi-Stack Bounded Unary Iteration (`iterate_unary`) -/

section OracleIterate

open Turing StateTransition

private lemma ocfg_ext {K : Type} {Γ : K → Type} {Λ σ : Type} {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at hl hv hs; cases hl; cases hv; congr; exact funext hs

private lemma ostepOne {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    ∃ s ≤ 1, (flip bind f)^[s] (some a) = some b := ⟨1, le_rfl, h⟩

private lemma oexists_iterate_trans {α : Type} {f : α → Option α} {a b c : α} {m₁ m₂ : ℕ}
    (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = some c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = some c := by
  rcases h₁ with ⟨s₁, hs₁, he₁⟩; rcases h₂ with ⟨s₂, hs₂, he₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, he₁, he₂]⟩

private lemma oexists_iterate_step {α : Type} {f : α → Option α} {a b c : α} {m : ℕ}
    (h1 : f a = some b) (h2 : ∃ s ≤ m, (flip bind f)^[s] (some b) = some c) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some a) = some c := by
  rcases h2 with ⟨s, hs, he⟩
  refine ⟨s + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply]; change (flip bind f)^[s] (f a) = some c; rw [h1]; exact he

private lemma ostepTrans {α : Type} {f : α → Option α} {a b c : α} {m : ℕ}
    (h2 : ∃ s ≤ m, (flip bind f)^[s] (some b) = some c) (h1 : f a = some b) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some a) = some c := oexists_iterate_step h1 h2

private noncomputable def osampleOpt (α : Type) : Option α :=
  @dite _ (Nonempty α) (Classical.propDecidable _)
    (fun h ↦ some (Classical.choice h)) (fun _ ↦ none)

private lemma osampleOpt_isSome {α : Type} (a : α) : (osampleOpt α).isSome := by
  have h : Nonempty α := ⟨a⟩; simp [osampleOpt, h]

private abbrev OIterK (K : Type) := K ⊕ Fin 8

private abbrev OIterΛ (Λ : Type) := Λ ⊕ Fin 11

private abbrev oiterΓ {K : Type} (Γ : K → Type) (αΓ : Type) : OIterK K → Type
  | .inl k => Γ k | .inr 0 => (αΓ ⊕ Unit) ⊕ Bool | .inr 1 | .inr 2 => αΓ
  | .inr 3 | .inr 4 | .inr 5 => Unit | .inr 6 | .inr 7 => Bool

private abbrev OIterScratch (αΓ Γ₀ : Type) := Option (((αΓ ⊕ Unit) ⊕ Bool) ⊕ Γ₀)

private def liftOracleStmt {K : Type} {Γ : K → Type} {Λ σ αΓ Γ₀ : Type} {kq : K} :
    OracleTM2.Stmt Γ Λ σ kq →
      OracleTM2.Stmt (oiterΓ Γ αΓ) (OIterΛ Λ) (σ × OIterScratch αΓ Γ₀) (.inl kq)
  | .push k f q => .push (.inl k) (fun s ↦ f s.1) (liftOracleStmt q)
  | .peek k f q => .peek (.inl k) (fun s o ↦ (f s.1 o, s.2)) (liftOracleStmt q)
  | .pop k f q => .pop (.inl k) (fun s o ↦ (f s.1 o, s.2)) (liftOracleStmt q)
  | .load a q => .load (fun s ↦ (a s.1, s.2)) (liftOracleStmt q)
  | .branch c q₁ q₂ => .branch (fun s ↦ c s.1) (liftOracleStmt q₁) (liftOracleStmt q₂)
  | .goto l => .goto (fun s ↦ .inl (l s.1))
  | .halt => .goto (fun _ ↦ .inr 7)
  | .query f q => .query (fun s b ↦ (f s.1 b, s.2)) (liftOracleStmt q)

private def liftOracleCfg {K : Type} {Γ : K → Type} {Λ σ αΓ Γ₀ : Type}
    (mkStk : (∀ k : K, List (Γ k)) → ∀ k' : OIterK K, List (oiterΓ Γ αΓ k'))
    (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (oiterΓ Γ αΓ) (OIterΛ Λ) (σ × OIterScratch αΓ Γ₀) :=
  ⟨c.l.elim (some (.inr 7)) (fun l ↦ some (.inl l)), (c.var, none), mkStk c.stk⟩

private lemma stepAux_liftOracleStmt {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ αΓ Γ₀ : Type} {kq : K} (O : List Bool → Bool) (qA : Γ kq ≃ Bool)
    (mkStk : (∀ k : K, List (Γ k)) → ∀ k' : OIterK K, List (oiterΓ Γ αΓ k'))
    (hmk : ∀ S k, mkStk S (.inl k) = S k)
    (hupd : ∀ S k u, Function.update (mkStk S) (.inl k) u = mkStk (Function.update S k u))
    (st : OracleTM2.Stmt Γ Λ σ kq) (v : σ) (S : ∀ k : K, List (Γ k)) :
    OracleTM2.stepAux (Γ := oiterΓ Γ αΓ) (kq := .inl kq) O qA
        (liftOracleStmt (αΓ := αΓ) (Γ₀ := Γ₀) st) (v, none) (mkStk S) =
      liftOracleCfg mkStk (OracleTM2.stepAux O qA st v S) := by
  induction st generalizing v S with
  | push k f q ih =>
    simp only [liftOracleStmt, OracleTM2.stepAux_push, hmk, hupd]; exact ih v _
  | peek k f q ih =>
    simp only [liftOracleStmt, OracleTM2.stepAux_peek, hmk]; exact ih _ S
  | pop k f q ih =>
    simp only [liftOracleStmt, OracleTM2.stepAux_pop, hmk, hupd]; exact ih _ _
  | load a q ih =>
    simp only [liftOracleStmt, OracleTM2.stepAux_load]; exact ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftOracleStmt, OracleTM2.stepAux_branch]
    cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l =>
    simp only [liftOracleStmt, OracleTM2.stepAux_goto, liftOracleCfg, Option.elim_some]
  | halt =>
    simp only [liftOracleStmt, OracleTM2.stepAux_goto, OracleTM2.stepAux_halt, liftOracleCfg,
      Option.elim_none]
  | query f q ih =>
    simp only [liftOracleStmt, OracleTM2.stepAux_query, hmk]; exact ih _ S

private lemma iterate_liftOracleStmt {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ αΓ Γ₀ : Type} {kq : K} (O : List Bool → Bool) (qA : Γ kq ≃ Bool)
    (mkStk : (∀ k : K, List (Γ k)) → ∀ k' : OIterK K, List (oiterΓ Γ αΓ k'))
    (hmk : ∀ S k, mkStk S (.inl k) = S k)
    (hupd : ∀ S k u, Function.update (mkStk S) (.inl k) u = mkStk (Function.update S k u))
    (progM : Λ → OracleTM2.Stmt Γ Λ σ kq)
    (prog' : OIterΛ Λ → OracleTM2.Stmt (oiterΓ Γ αΓ) (OIterΛ Λ) (σ × OIterScratch αΓ Γ₀) (.inl kq))
    (hprog : ∀ l, prog' (.inl l) = liftOracleStmt (progM l)) :
    ∀ t {c c' : TM2.Cfg Γ Λ σ},
      (flip bind (OracleTM2.step O qA progM))^[t] (some c) = some c' →
      (flip bind (OracleTM2.step (Γ := oiterΓ Γ αΓ) (kq := .inl kq) O qA prog'))^[t]
          (some (liftOracleCfg mkStk c)) =
        some (liftOracleCfg mkStk c') := by
  intro t; induction t with
  | zero => intro c c' h; cases Option.some.inj h; rfl
  | succ t ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind (OracleTM2.step O qA progM))^[t]
        (OracleTM2.step O qA progM ⟨none, v, S⟩) = some c' at h
      rw [OracleTM2.step_none] at h
      have hnone : ∀ n, (flip bind (OracleTM2.step O qA progM))^[n] none = none := fun n ↦ by
        induction n with | zero => rfl | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
      rw [hnone] at h; cases h
    · change (flip bind (OracleTM2.step O qA progM))^[t]
        (OracleTM2.step O qA progM ⟨some l, v, S⟩) = some c' at h
      rw [OracleTM2.step_some] at h
      have h1 : OracleTM2.step (Γ := oiterΓ Γ αΓ) (kq := .inl kq) O qA prog'
            (liftOracleCfg mkStk ⟨some l, v, S⟩) =
          some (liftOracleCfg mkStk (OracleTM2.stepAux O qA (progM l) v S)) := by
        simp only [liftOracleCfg, Option.elim_some, OracleTM2.step_some, hprog]
        exact congrArg some (stepAux_liftOracleStmt O qA mkStk hmk hupd (progM l) v S)
      change (flip bind (OracleTM2.step (Γ := oiterΓ Γ αΓ) (kq := .inl kq) O qA prog'))^[t]
        (OracleTM2.step (Γ := oiterΓ Γ αΓ) (kq := .inl kq) O qA prog'
          (liftOracleCfg mkStk ⟨some l, v, S⟩)) = _
      rw [h1]; exact ih h

private def oiterStk {K : Type} {Γ : K → Type} {αΓ : Type}
    (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xRev xFwd : List αΓ)
    (nRem nIdx nTmp : ℕ) (stRev out : List Bool) : ∀ k' : OIterK K, List (oiterΓ Γ αΓ k')
  | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xRev | .inr 2 => xFwd
  | .inr 3 => List.replicate nRem () | .inr 4 => List.replicate nIdx ()
  | .inr 5 => List.replicate nTmp () | .inr 6 => stRev | .inr 7 => out

private def oiterCfg {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} (k₀ : K) (v₀ : σ)
    (l : Option (OIterΛ Λ)) (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool))
    (xRev xFwd : List αΓ) (nRem nIdx nTmp : ℕ) (stRev out : List Bool) :
    TM2.Cfg (oiterΓ Γ αΓ) (OIterΛ Λ) (σ × OIterScratch αΓ (Γ k₀)) :=
  ⟨l, (v₀, none), oiterStk ms u₀ xRev xFwd nRem nIdx nTmp stRev out⟩

private def oiterProg {K : Type} {Γ : K → Type} {Λ σ : Type} (k₀ k₁ kq : K) (main : Λ) (v₀ : σ)
    (m : Λ → OracleTM2.Stmt Γ Λ σ kq) (αΓ : Type)
    (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :
    OIterΛ Λ → OracleTM2.Stmt (oiterΓ Γ αΓ) (OIterΛ Λ) (σ × OIterScratch αΓ (Γ k₀)) (.inl kq)
  | .inl l => liftOracleStmt (m l)
  | .inr l =>
    let go (i : Fin 11) := OracleTM2.Stmt.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr i)
    match l with
    | 0 => match aOpt with
      | none => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
            (.push (.inr 3) (fun _ ↦ ()) (go 0))
            (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
              (go 0))) (go 1))
      | some d => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inl _))) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 0))
            (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
              (.push (.inr 3) (fun _ ↦ ()) (go 0))
              (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
                (go 0)))) (go 1))
    | 1 => .pop (.inr 3) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 2) (go 8))
    | 2 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inr (inA.symm (.inr b))))
        (.branch (fun s ↦ match s.2 with | some (.inr _) => true | _ => false)
          (.push (.inl k₀)
            (fun s ↦ match s.2 with | some (.inr z) => z | _ => inA.symm (.inr false)) (go 2))
          (go 3))
    | 3 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 5) (fun _ ↦ ()) (.push (.inl k₀) (fun _ ↦ inA.symm (.inl (.inr ()))) (go 3)))
          (.push (.inr 5) (fun _ ↦ ()) (go 4)))
    | 4 => .pop (.inr 5) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (.push (.inr 4) (fun _ ↦ ()) (go 4)) (go 5))
    | 5 => match aOpt with
      | none => .goto fun _ ↦ .inr 6
      | some d => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 2) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (.push (.inl k₀) (fun s ↦ inA.symm (.inl (.inl
                  (match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)))) (go 5)))
            (go 6))
    | 6 => match aOpt with
      | none => .goto fun _ ↦ .inl main
      | some d => .pop (.inr 2) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 6))
            (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
    | 7 => .pop (.inl k₁) (fun _ o ↦ (v₀, o.map fun z ↦ .inl (.inr (outA z))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 7))
          (go 1))
    | 8 => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
        (.branch (fun s ↦ s.2.isSome) (go 8) (go 9))
    | 9 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 9) (go 10))
    | 10 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inl (.inr b)))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 7) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 10))
          (.load (fun _ ↦ (v₀, none)) .halt))

private abbrev oiterStep {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type}
    (O : List Bool → Bool) (k₀ k₁ kq : K) (qA : Γ kq ≃ Bool) (main : Λ) (v₀ : σ)
    (progM : Λ → OracleTM2.Stmt Γ Λ σ kq) (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool)
    (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :=
  OracleTM2.step (Γ := oiterΓ Γ αΓ) (kq := .inl kq) O qA
    (oiterProg k₀ k₁ kq main v₀ progM αΓ inA outA aOpt)

private lemma oiterStep_eq {K : Type} {Γ : K → Type} {Λ σ' αΓ : Type}
    {c₁ c₂ : TM2.Cfg (oiterΓ Γ αΓ) (OIterΛ Λ) σ'}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (h₁ : ∀ j, c₁.stk (.inl j) = c₂.stk (.inl j))
    (h₂ : ∀ j, c₁.stk (.inr j) = c₂.stk (.inr j)) : some c₁ = some c₂ :=
  congrArg some (ocfg_ext hl hv fun | .inl j => h₁ j | .inr j => h₂ j)

private lemma oiterStep_eq_at {K : Type} {Γ : K → Type} {Λ σ' αΓ : Type}
    {c₁ c₂ : TM2.Cfg (oiterΓ Γ αΓ) (OIterΛ Λ) σ'} (ku : K)
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (heq : c₁.stk (.inl ku) = c₂.stk (.inl ku))
    (hne : ∀ j, j ≠ ku → c₁.stk (.inl j) = c₂.stk (.inl j))
    (h₂ : ∀ j, c₁.stk (.inr j) = c₂.stk (.inr j)) : some c₁ = some c₂ := by
  refine oiterStep_eq hl hv (fun j ↦ ?_) h₂
  by_cases hj : j = ku
  · subst hj; exact heq
  · exact hne j hj

section OIterHelpers
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type}
  (O : List Bool → Bool) (k₀ k₁ kq : K) (qA : Γ kq ≃ Bool) (main : Λ) (v₀ : σ)
  (progM : Λ → OracleTM2.Stmt Γ Λ σ kq) (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool)
  (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ)

private lemma oiterStep_some (l : OIterΛ Λ) (ms : ∀ k : K, List (Γ k))
    (s0 : List ((αΓ ⊕ Unit) ⊕ Bool)) (s1 s2 : List αΓ) (s3 s4 s5 : ℕ) (s6 s7 : List Bool) :
    oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt
      (oiterCfg k₀ v₀ (some l) ms s0 s1 s2 s3 s4 s5 s6 s7) =
    some (OracleTM2.stepAux (Γ := oiterΓ Γ αΓ) (kq := .inl kq) O qA
      (oiterProg k₀ k₁ kq main v₀ progM αΓ inA outA aOpt l)
      (v₀, none) (oiterStk ms s0 s1 s2 s3 s4 s5 s6 s7)) := by
  rw [oiterStep, oiterCfg, OracleTM2.step_some]

private lemma oiterProg_split (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xr : List αΓ) (nr : ℕ)
    (sr : List Bool) (haOpt : ∀ _ : αΓ, aOpt.isSome) :
    ∃ s ≤ u₀.length + 1,
      (flip bind (oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt))^[s]
        (some (oiterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) u₀ xr [] nr 0 0 sr [])) =
        some (oiterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) []
          ((u₀.filterMap fun | .inl (.inl a) => some a | _ => none).reverse ++ xr) []
          (nr + (u₀.filter fun | .inl (.inr _) => true | _ => false).length) 0 0
          ((u₀.filterMap fun | .inr b => some b | _ => none).reverse ++ sr) []) := by
  let stp := oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt
  let c (l : Option (OIterΛ Λ)) (u : List ((αΓ ⊕ Unit) ⊕ Bool)) (x : List αΓ) (n : ℕ)
      (s : List Bool) := oiterCfg (Γ := Γ) k₀ v₀ l (fun _ ↦ []) u x [] n 0 0 s []
  have hnil : ∀ x n s, stp (c (some (.inr 0)) [] x n s) = some (c (some (.inr 1)) [] x n s) :=
    fun _ _ _ ↦ by
      cases aOpt <;>
        (dsimp only [stp, c]; rw [oiterStep_some]; simp [oiterProg, oiterCfg, oiterStk])
  have hun : ∀ cs x n s, stp (c (some (.inr 0)) (.inl (.inr ()) :: cs) x n s) =
      some (c (some (.inr 0)) cs x (n + 1) s) := fun _ _ _ _ ↦ by
    cases aOpt
    all_goals
      dsimp only [stp, c]; rw [oiterStep_some]
      exact oiterStep_eq (by simp [oiterProg, oiterCfg, oiterStk])
        (by simp [oiterProg, oiterCfg, oiterStk]) (fun _ ↦ by simp [oiterProg, oiterCfg, oiterStk])
        (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk, List.replicate_succ])
  have hbo : ∀ b cs x n s, stp (c (some (.inr 0)) (.inr b :: cs) x n s) =
      some (c (some (.inr 0)) cs x n (b :: s)) := fun _ _ _ _ _ ↦ by
    cases aOpt
    all_goals
      dsimp only [stp, c]; rw [oiterStep_some]
      exact oiterStep_eq (by simp [oiterProg, oiterCfg, oiterStk])
        (by simp [oiterProg, oiterCfg, oiterStk]) (fun _ ↦ by simp [oiterProg, oiterCfg, oiterStk])
        (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk])
  have hal : ∀ a cs x n s, stp (c (some (.inr 0)) (.inl (.inl a) :: cs) x n s) =
      some (c (some (.inr 0)) cs (a :: x) n s) := fun a _ _ _ _ ↦ by
    rcases ha : aOpt with _ | d
    · have := haOpt a; rw [ha] at this; cases this
    · dsimp only [stp, c]; rw [ha, oiterStep_some]
      exact oiterStep_eq (by simp [oiterProg, oiterCfg, oiterStk])
        (by simp [oiterProg, oiterCfg, oiterStk]) (fun _ ↦ by simp [oiterProg, oiterCfg, oiterStk])
        (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk])
  induction u₀ generalizing xr nr sr with
  | nil => exact ostepOne (hnil xr nr sr)
  | cons ch cs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    rcases ch with (a | ⟨⟩) | b
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact oexists_iterate_step (hal a cs xr nr sr) (ih (a :: xr) nr sr)
    · simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, List.length_cons]
      rw [show nr + ((cs.filter fun | .inl (.inr _) => true | _ => false).length + 1) =
        (nr + 1) + (cs.filter fun | .inl (.inr _) => true | _ => false).length by omega]
      exact oexists_iterate_step (hun cs xr nr sr) (ih xr (nr + 1) sr)
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact oexists_iterate_step (hbo b cs xr nr sr) (ih xr nr (b :: sr))

private lemma oiterProg_push_state (xr : List αΓ) (m k : ℕ) (st : List Bool) (acc : List (Γ k₀)) :
    ∃ s ≤ st.length + 1,
      (flip bind (oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt))^[s]
        (some (oiterCfg k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k 0 st [])) =
        some (oiterCfg k₀ v₀ (some (.inr 3))
          (Function.update (fun _ ↦ []) k₀ (st.reverse.map (inA.symm ∘ Sum.inr) ++ acc))
          [] xr [] m k 0 [] []) := by
  induction st generalizing acc with
  | nil => refine ostepOne ?_; rw [oiterStep_some]; simp [oiterProg, oiterCfg, oiterStk]
  | cons b _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine ostepTrans (ih (inA.symm (.inr b) :: acc)) ?_; rw [oiterStep_some]
    exact oiterStep_eq_at k₀ (by simp [oiterProg, oiterCfg, oiterStk])
      (by simp [oiterProg, oiterCfg, oiterStk]) (by simp [oiterProg, oiterCfg, oiterStk])
      (fun _ h ↦ by simp [oiterProg, oiterCfg, oiterStk, h])
      (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk])

private lemma oiterProg_dup_idx (xr : List αΓ) (m k t : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ k + 1,
      (flip bind (oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt))^[s]
        (some (oiterCfg k₀ v₀ (some (.inr 3)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k t [] [])) =
        some (oiterCfg k₀ v₀ (some (.inr 4))
          (Function.update (fun _ ↦ []) k₀
            (List.replicate k (inA.symm (.inl (.inr ()))) ++ acc))
          [] xr [] m 0 (t + k + 1) [] []) := by
  induction k generalizing t acc with
  | zero =>
    refine ostepOne ?_; rw [oiterStep_some]
    exact oiterStep_eq (by simp [oiterProg, oiterCfg, oiterStk])
      (by simp [oiterProg, oiterCfg, oiterStk]) (fun _ ↦ by simp [oiterProg, oiterCfg, oiterStk])
      (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk, List.replicate_succ])
  | succ k ih =>
    rw [Nat.add_right_comm, show t + (k + 1) + 1 = (t + 1) + k + 1 by omega]
    have hrec := ih (t + 1) (inA.symm (.inl (.inr ())) :: acc)
    rw [show List.replicate k (inA.symm (.inl (.inr ()))) ++ inA.symm (.inl (.inr ())) :: acc =
        List.replicate (k + 1) (inA.symm (.inl (.inr ()))) ++ acc by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
        List.replicate_succ]] at hrec
    refine ostepTrans hrec ?_; rw [oiterStep_some]
    exact oiterStep_eq_at k₀ (by simp [oiterProg, oiterCfg, oiterStk])
      (by simp [oiterProg, oiterCfg, oiterStk]) (by simp [oiterProg, oiterCfg, oiterStk])
      (fun _ h ↦ by simp [oiterProg, oiterCfg, oiterStk, h])
      (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk, List.replicate_succ])

private lemma oiterProg_rest_idx (ms : ∀ k : K, List (Γ k)) (xr : List αΓ) (m t i : ℕ) :
    ∃ s ≤ t + 1,
      (flip bind (oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt))^[s]
        (some (oiterCfg k₀ v₀ (some (.inr 4)) ms [] xr [] m i t [] [])) =
        some (oiterCfg k₀ v₀ (some (.inr 5)) ms [] xr [] m (i + t) 0 [] []) := by
  induction t generalizing i with
  | zero => refine ostepOne ?_; rw [oiterStep_some]; simp [oiterProg, oiterCfg, oiterStk]
  | succ t ih =>
    rw [Nat.add_right_comm, show i + (t + 1) = (i + 1) + t by omega]
    refine ostepTrans (ih (i + 1)) ?_; rw [oiterStep_some]
    exact oiterStep_eq (by simp [oiterProg, oiterCfg, oiterStk])
      (by simp [oiterProg, oiterCfg, oiterStk]) (fun _ ↦ by simp [oiterProg, oiterCfg, oiterStk])
      (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk, List.replicate_succ])

private lemma oiterProg_dup_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (xr xf : List αΓ) (m k : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ xr.length + 1,
      (flip bind (oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt))^[s]
        (some (oiterCfg k₀ v₀ (some (.inr 5)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr xf m k 0 [] [])) =
        some (oiterCfg k₀ v₀ (some (.inr 6))
          (Function.update (fun _ ↦ []) k₀
            (xr.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc))
          [] [] (xr.reverse ++ xf) m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xr with
    | nil => refine ostepOne ?_; rw [oiterStep_some]; simp [oiterProg, oiterCfg]
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xr generalizing xf acc with
    | nil => refine ostepOne ?_; rw [oiterStep_some]; simp [oiterProg, oiterCfg, oiterStk]
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.singleton_append]
      refine ostepTrans (ih (a :: xf) (inA.symm (.inl (.inl a)) :: acc)) ?_; rw [oiterStep_some]
      exact oiterStep_eq_at k₀ (by simp [oiterProg, oiterCfg, oiterStk])
        (by simp [oiterProg, oiterCfg, oiterStk]) (by simp [oiterProg, oiterCfg, oiterStk])
        (fun _ h ↦ by simp [oiterProg, oiterCfg, oiterStk, h])
        (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk])

private lemma oiterProg_rest_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (ms : ∀ k : K, List (Γ k)) (xr xf : List αΓ) (m k : ℕ) :
    ∃ s ≤ xf.length + 1,
      (flip bind (oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt))^[s]
        (some (oiterCfg k₀ v₀ (some (.inr 6)) ms [] xr xf m k 0 [] [])) =
        some (oiterCfg k₀ v₀ (some (.inl main)) ms [] (xf.reverse ++ xr) [] m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xf with
    | nil => refine ostepOne ?_; rw [oiterStep_some]; simp [oiterProg, oiterCfg]
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xf generalizing xr with
    | nil => refine ostepOne ?_; rw [oiterStep_some]; simp [oiterProg, oiterCfg, oiterStk]
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      refine ostepTrans (ih (a :: xr)) ?_; rw [oiterStep_some]
      exact oiterStep_eq (by simp [oiterProg, oiterCfg, oiterStk])
        (by simp [oiterProg, oiterCfg, oiterStk]) (fun _ ↦ by simp [oiterProg, oiterCfg, oiterStk])
        (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk])

private lemma oiterProg_collect_out (xr : List αΓ) (m k : ℕ) (u : List (Γ k₁)) (acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt))^[s]
        (some (oiterCfg k₀ v₀ (some (.inr 7)) (Function.update (fun _ ↦ []) k₁ u)
          [] xr [] m k 0 acc [])) =
        some (oiterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
          [] xr [] m k 0 (u.reverse.map outA ++ acc) []) := by
  induction u generalizing acc with
  | nil => refine ostepOne ?_; rw [oiterStep_some]; simp [oiterProg, oiterCfg, oiterStk]
  | cons z _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine ostepTrans (ih (outA z :: acc)) ?_; rw [oiterStep_some]
    exact oiterStep_eq_at k₁ (by simp [oiterProg, oiterCfg, oiterStk])
      (by simp [oiterProg, oiterCfg, oiterStk]) (by simp [oiterProg, oiterCfg, oiterStk])
      (fun _ h ↦ by simp [oiterProg, oiterCfg, oiterStk, h])
      (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk])

private lemma oiterProg_cleanup (xr : List αΓ) (k : ℕ) (st : List Bool) :
    ∃ s ≤ xr.length + k + st.length + 3,
      (flip bind (oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt))^[s]
        (some (oiterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ []) [] xr [] 0 k 0 st [])) =
        some (oiterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] st.reverse) := by
  let stp := oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt
  let c (l : Option (OIterΛ Λ)) (x : List αΓ) (n : ℕ) (u o : List Bool) :=
    oiterCfg (Γ := Γ) k₀ v₀ l (fun _ ↦ []) [] x [] 0 n 0 u o
  have h8 : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
      (flip bind stp)^[s] (some (c (some (.inr 8)) u k st [])) =
        some (c (some (.inr 9)) [] k st []) := fun u ↦ by
    induction u with
    | nil =>
      refine ostepOne ?_; dsimp only [stp, c]; rw [oiterStep_some]
      simp [oiterProg, oiterCfg, oiterStk]
    | cons _ _ ih =>
      rw [List.length_cons, Nat.add_right_comm]
      refine ostepTrans ih ?_; dsimp only [stp, c]; rw [oiterStep_some]
      exact oiterStep_eq (by simp [oiterProg, oiterCfg, oiterStk])
        (by simp [oiterProg, oiterCfg, oiterStk]) (fun _ ↦ by simp [oiterProg, oiterCfg, oiterStk])
        (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk])
  have h9 : ∀ n : ℕ, ∃ s ≤ n + 1,
      (flip bind stp)^[s] (some (c (some (.inr 9)) [] n st [])) =
        some (c (some (.inr 10)) [] 0 st []) := fun n ↦ by
    induction n with
    | zero =>
      refine ostepOne ?_; dsimp only [stp, c]; rw [oiterStep_some]
      simp [oiterProg, oiterCfg, oiterStk]
    | succ _ ih =>
      rw [Nat.add_right_comm]
      refine ostepTrans ih ?_; dsimp only [stp, c]; rw [oiterStep_some]
      exact oiterStep_eq (by simp [oiterProg, oiterCfg, oiterStk])
        (by simp [oiterProg, oiterCfg, oiterStk]) (fun _ ↦ by simp [oiterProg, oiterCfg, oiterStk])
        (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk])
  have h10 : ∀ u acc : List Bool, ∃ s ≤ u.length + 1,
      (flip bind stp)^[s] (some (c (some (.inr 10)) [] 0 u acc)) =
        some (c none [] 0 [] (u.reverse ++ acc)) := fun u ↦ by
    induction u with
    | nil =>
      intro _; refine ostepOne ?_; dsimp only [stp, c]; rw [oiterStep_some]
      simp [oiterProg, oiterCfg, oiterStk]
    | cons b _ ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      refine ostepTrans (ih (b :: acc)) ?_; dsimp only [stp, c]; rw [oiterStep_some]
      exact oiterStep_eq (by simp [oiterProg, oiterCfg, oiterStk])
        (by simp [oiterProg, oiterCfg, oiterStk]) (fun _ ↦ by simp [oiterProg, oiterCfg, oiterStk])
        (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk])
  have h10s := h10 st []; rw [List.append_nil] at h10s
  rcases oexists_iterate_trans (oexists_iterate_trans (h8 xr) (h9 k)) h10s with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

private lemma oiterProg_prep_step (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (L : List αΓ) (m k : ℕ) (sk : List Bool) :
    let inStep :=
      (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
        sk.map Sum.inr).map inA.symm
    ∃ s ≤ 2 * L.length + 2 * k + sk.length + 7,
      (flip bind (oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt))^[s]
        (some (oiterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0
          sk.reverse [])) =
        some (oiterCfg k₀ v₀ (some (.inl main)) (Function.update (fun _ ↦ []) k₀ inStep)
          [] L.reverse [] m (k + 1) 0 [] []) := by
  intro inStep
  have hs1 : oiterStep O k₀ k₁ kq qA main v₀ progM inA outA aOpt
      (oiterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0 sk.reverse []) =
      some (oiterCfg k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ [])
        [] L.reverse [] m k 0 sk.reverse []) := by
    rw [oiterStep_some, Function.update_eq_self]
    exact oiterStep_eq (by simp [oiterProg, oiterCfg, oiterStk])
      (by simp [oiterProg, oiterCfg, oiterStk]) (fun _ ↦ by simp [oiterProg, oiterCfg, oiterStk])
      (fun j ↦ by fin_cases j <;> simp [oiterProg, oiterCfg, oiterStk])
  have hp2 := oiterProg_push_state O k₀ k₁ kq qA main v₀ progM inA outA aOpt L.reverse m k
    sk.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
  have hp3 := oiterProg_dup_idx O k₀ k₁ kq qA main v₀ progM inA outA aOpt L.reverse m k 0
    (sk.map (inA.symm ∘ Sum.inr))
  rw [Nat.zero_add] at hp3
  let acc3 := List.replicate k (inA.symm (.inl (.inr ()))) ++ sk.map (inA.symm ∘ Sum.inr)
  have hp4 := oiterProg_rest_idx O k₀ k₁ kq qA main v₀ progM inA outA aOpt
    (Function.update (fun _ ↦ []) k₀ acc3) L.reverse m (k + 1) 0
  rw [Nat.zero_add] at hp4
  have hp5 := oiterProg_dup_x O k₀ k₁ kq qA main v₀ progM inA outA aOpt haOpt
    L.reverse [] m (k + 1) acc3
  have hin : L.reverse.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc3 = inStep := by
    simp [inStep, acc3, List.map_append, List.map_map, List.append_assoc, Function.comp_def]
  rw [hin, List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
  have hp6 := oiterProg_rest_x O k₀ k₁ kq qA main v₀ progM inA outA aOpt haOpt
    (Function.update (fun _ ↦ []) k₀ inStep) [] L m (k + 1)
  rw [List.append_nil] at hp6
  rcases oexists_iterate_step hs1 (oexists_iterate_trans (oexists_iterate_trans
    (oexists_iterate_trans (oexists_iterate_trans hp2 hp3) hp4) hp5) hp6) with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

end OIterHelpers

private noncomputable def oiterCoreComputableInPolyTime {O : List Bool → Bool} {α αΓ : Type}
    [Fintype αΓ] {ea : α → List αΓ} (bound : α → ℕ) (init : α → List Bool)
    {step : (α × ℕ) × List Bool → List Bool}
    (Mstep : BoolOracleTM2ComputableInPolyTime O
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    BoolOracleTM2ComputableInPolyTime O
      (fun x ↦ encodeProdList (encodeProdList ea unaryUnit)
        (id : List Bool → List Bool) ((x, bound x), init x))
      (id : List Bool → List Bool) (fun x ↦ iterUnary step init x (bound x)) := by
  let _ := Mstep.tm.KDecidableEq; let _ := Mstep.tm.KFin
  let _ := Mstep.tm.ΛFin; let _ := Mstep.tm.σFin; let _ := Mstep.tm.Γk₀Fin
  let k₀ := Mstep.tm.k₀; let k₁ := Mstep.tm.k₁; let kq := Mstep.tm.kq
  let qA := Mstep.tm.queryAlpha; let main := Mstep.tm.main
  let v₀ := Mstep.tm.initialState; let pm := Mstep.tm.m
  let inA := Mstep.inputAlphabet; let outA := Mstep.outputAlphabet
  let prog := oiterProg k₀ k₁ kq main v₀ pm αΓ inA outA (osampleOpt αΓ)
  let stp := oiterStep O k₀ k₁ kq qA main v₀ pm inA outA (osampleOpt αΓ)
  let pIter : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * S + Polynomial.C 9 +
    Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)
  let pTime : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) + Polynomial.X * pIter +
    (Polynomial.C 2 * Polynomial.X + S + Polynomial.C 4)
  let tmIter : BoolOracleFinTM2 :=
    { K := OIterK Mstep.tm.K, k₀ := .inr 0, k₁ := .inr 7, kq := .inl kq,
      Γ := oiterΓ Mstep.tm.Γ αΓ, Γk₀Fin := inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool)),
      queryAlpha := qA, Λ := OIterΛ Mstep.tm.Λ, main := .inr 0,
      σ := Mstep.tm.σ × OIterScratch αΓ (Mstep.tm.Γ k₀), initialState := (v₀, none), m := prog }
  refine
    { tm := tmIter, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl Bool,
      time := pTime, outputsFun := fun x ↦ ?_ }
  let L := ea x; let B := bound x; let s₀ := init x
  let W := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool) ((x, B), s₀)
  have hN : W.length = L.length + B + s₀.length := by
    simp [W, L, B, s₀, length_unaryUnit]; omega
  have hS_mono : ∀ j ≤ B, (iterUnary step init x j).length ≤ S.eval W.length := fun j hj ↦
    (hS x j hj).trans (S.monotone_eval_nat (by change L.length ≤ W.length; omega))
  have hp0 := oiterProg_split O k₀ k₁ kq qA main v₀ pm inA outA (osampleOpt αΓ)
    W [] 0 [] osampleOpt_isSome
  have hW_x : (W.filterMap fun | .inl (.inl a) => some a | _ => none) = L := by
    simp [W, L, encodeProdList_apply, unaryUnit_def, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hW_b : (W.filter fun | .inl (.inr _) => true | _ => false).length = B := by
    simp [W, encodeProdList_apply, unaryUnit_def, List.map_append, List.map_map,
      List.filter_append, List.filter_map, Function.comp_def]
  have hW_s : (W.filterMap fun | .inr b => some b | _ => none) = s₀ := by
    simp [W, encodeProdList_apply, unaryUnit_def, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [List.append_nil, List.append_nil, Nat.zero_add, hW_x, hW_b, hW_s] at hp0
  have hOneIter : ∀ (k m : ℕ), k + (m + 1) = B →
      ∃ s ≤ pIter.eval W.length,
        (flip bind stp)^[s]
          (some (oiterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] (m + 1) k 0 (iterUnary step init x k).reverse [])) =
          some (oiterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m (k + 1) 0 (iterUnary step init x (k + 1)).reverse []) := by
    intro k m hkm
    let sk := iterUnary step init x k; let sk1 := iterUnary step init x (k + 1)
    let inStep : List (Mstep.tm.Γ k₀) :=
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
        ((x, k), sk)).map inA.invFun
    let outStep : List (Mstep.tm.Γ k₁) := sk1.map outA.invFun
    have hprep := oiterProg_prep_step O k₀ k₁ kq qA main v₀ pm inA outA (osampleOpt αΓ)
      osampleOpt_isSome L m k sk
    have hin_eq :
        (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
          sk.map Sum.inr).map inA.symm = inStep := by
      simp [inStep, L, encodeProdList_apply, unaryUnit_def, List.map_append, List.map_map,
        Function.comp_def]
    dsimp only at hprep; rw [hin_eq] at hprep
    let mkStk : (∀ j, List (Mstep.tm.Γ j)) → ∀ k', List (oiterΓ Mstep.tm.Γ αΓ k') :=
      fun S ↦ oiterStk S [] L.reverse [] m (k + 1) 0 [] []
    let initM : Mstep.tm.Cfg := Mstep.tm.initList inStep
    let haltM : Mstep.tm.Cfg := Mstep.tm.haltList outStep
    rw [show oiterCfg k₀ v₀ (some (.inl main))
          (Function.update (fun _ ↦ []) k₀ inStep) [] L.reverse [] m (k + 1) 0 [] [] =
        liftOracleCfg mkStk initM from
      ocfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
            simp [liftOracleCfg, mkStk, initM, BoolOracleFinTM2.initList_def,
              oiterCfg, oiterStk, k₀, *]
        | .inr j => by fin_cases j <;> rfl] at hprep
    have hout := Mstep.outputsFun ((x, k), sk)
    have hout_ev :
        (flip bind (OracleTM2.step O qA pm))^[hout.steps] (some initM) = some haltM := by
      have h : (flip bind (Mstep.tm.step O))^[hout.steps] (some initM) = some haltM := by
        have he := hout.evals_in_steps
        simp only [Option.map_some, id_eq] at he
        simpa only [initM, haltM, inStep, outStep, sk1, sk, iterUnary_succ] using he
      generalize hout.steps = n at h ⊢
      rwa [BoolOracleFinTM2.step_def] at h
    have hrun : ∃ s ≤ Mstep.time.eval
        (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
          ((x, k), sk)).length,
        (flip bind stp)^[s] (some (liftOracleCfg mkStk initM)) =
          some (liftOracleCfg mkStk haltM) :=
      ⟨hout.steps, hout.steps_le_m, iterate_liftOracleStmt O qA mkStk (fun _ _ ↦ rfl)
        (fun S j u ↦ funext fun
          | .inl j' => by
            by_cases hj : j' = j
            · subst hj; simp [mkStk, oiterStk]
            · rw [Function.update_of_ne (a := (Sum.inl j' : OIterK Mstep.tm.K))
                (a' := Sum.inl j) (fun h ↦ hj (Sum.inl.inj h))]; simp [mkStk, oiterStk, hj]
          | .inr j' => by fin_cases j' <;> rfl)
        pm prog (fun _ ↦ rfl) hout.steps hout_ev⟩
    rw [show liftOracleCfg mkStk haltM =
        oiterCfg k₀ v₀ (some (.inr 7))
          (Function.update (fun _ ↦ []) k₁ outStep) [] L.reverse [] m (k + 1) 0 [] [] from
      ocfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
            simp [liftOracleCfg, mkStk, haltM, BoolOracleFinTM2.haltList_def,
              oiterCfg, oiterStk, k₁, *]
        | .inr j => by fin_cases j <;> rfl] at hrun
    have hp7 := oiterProg_collect_out O k₀ k₁ kq qA main v₀ pm inA outA (osampleOpt αΓ)
      L.reverse m (k + 1) outStep []
    rw [show outStep.reverse.map outA ++ [] = sk1.reverse by
      simp [outStep, ← List.map_reverse]] at hp7
    rcases oexists_iterate_trans (oexists_iterate_trans hprep hrun) hp7 with ⟨s, hs, h⟩
    have hsk_le : sk.length ≤ S.eval W.length := hS_mono k (by omega)
    have hsk1_le : sk1.length ≤ S.eval W.length := hS_mono (k + 1) (by omega)
    have hout_len : outStep.length = sk1.length := by simp [outStep]
    have hMstep_time : Mstep.time.eval (encodeProdList (encodeProdList ea unaryUnit)
          (id : List Bool → List Bool) ((x, k), sk)).length ≤
        (Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)).eval W.length := by
      rw [Polynomial.eval_comp]; refine Mstep.time.monotone_eval_nat ?_
      simp only [length_encodeProdList, length_unaryUnit, id_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      change L.length + k + sk.length ≤ 2 * W.length + S.eval W.length; omega
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pIter, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  have hLoop : ∀ (m k : ℕ), k + m = B →
      ∃ s ≤ m * pIter.eval W.length + 1,
        (flip bind stp)^[s]
          (some (oiterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m k 0 (iterUnary step init x k).reverse [])) =
          some (oiterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ [])
            [] L.reverse [] 0 B 0 (iterUnary step init x B).reverse []) := by
    intro m; induction m with
    | zero =>
      intro k hkm; obtain rfl : k = B := by omega
      rw [Nat.zero_mul, Nat.zero_add]
      refine ostepOne ?_; dsimp only [stp]; rw [oiterStep_some]
      simp [oiterProg, oiterCfg, oiterStk]
    | succ m ih =>
      intro k hkm
      rcases oexists_iterate_trans (hOneIter k m hkm) (ih (k + 1) (by omega)) with ⟨s, hs, h⟩
      exact ⟨s, hs.trans (by rw [Nat.add_one_mul]; omega), h⟩
  have hpClean := oiterProg_cleanup O k₀ k₁ kq qA main v₀ pm inA outA (osampleOpt αΓ)
    L.reverse B (iterUnary step init x B).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_reverse] at hpClean
  have hev : ∃ s ≤ pTime.eval W.length,
      (flip bind stp)^[s]
        (some (oiterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])) =
        some (oiterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B)) := by
    have hLoop0 := hLoop B 0 (by omega)
    rw [iterUnary_zero] at hLoop0
    rcases oexists_iterate_trans (oexists_iterate_trans hp0 hLoop0) hpClean with ⟨s, hs, h⟩
    have hmul : B * pIter.eval W.length ≤ W.length * pIter.eval W.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hfin : (iterUnary step init x B).length ≤ S.eval W.length := hS_mono B le_rfl
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  have hinit_eq : tmIter.initList (List.map (Equiv.refl _).invFun W) =
      oiterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [] :=
    ocfg_ext rfl rfl fun
      | .inl _ => by simp [tmIter, BoolOracleFinTM2.initList_def, oiterCfg, oiterStk]
      | .inr j => by
          fin_cases j <;> simp [tmIter, BoolOracleFinTM2.initList_def, oiterCfg, oiterStk]
  have hhalt_eq : tmIter.haltList (List.map (Equiv.refl Bool).invFun (iterUnary step init x B)) =
      oiterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B) :=
    ocfg_ext rfl rfl fun
      | .inl _ => by simp [tmIter, BoolOracleFinTM2.haltList_def, oiterCfg, oiterStk]
      | .inr j => by
          fin_cases j <;> simp [tmIter, BoolOracleFinTM2.haltList_def, oiterCfg, oiterStk]
  exact ⟨⟨hev.choose, by
    change (flip bind stp)^[hev.choose]
      (some (tmIter.initList (List.map (Equiv.refl _).invFun W))) =
      some (tmIter.haltList (List.map (Equiv.refl Bool).invFun (iterUnary step init x B)))
    rw [hinit_eq, hhalt_eq]; exact hev.choose_spec.2⟩, hev.choose_spec.1⟩

/-- Bounded unary iteration combinator for polynomial-time decision-oracle machines: if `bound`,
`init`, and `step` are computable in polynomial time with decision oracle `O`, and every
intermediate state `iterUnary step init x j` (`j ≤ bound x`) has length at most
`S.eval (ea x).length` for a fixed `S : Polynomial ℕ`, then `x ↦ iterUnary step init x (bound x)`
is computable in polynomial time with oracle `O`. -/
theorem OracleComputableInPolyTime.iterate_unary {O : List Bool → Bool} {α αΓ : Type}
    {ea : α → List αΓ} {bound : α → ℕ} {init : α → List Bool}
    {step : (α × ℕ) × List Bool → List Bool}
    (hbound : OracleComputableInPolyTime O ea unaryUnit bound)
    (hinit : OracleComputableInPolyTime O ea (id : List Bool → List Bool) init)
    (hstep : OracleComputableInPolyTime O
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    OracleComputableInPolyTime O ea (id : List Bool → List Bool)
      (fun x ↦ iterUnary step init x (bound x)) := by
  rcases oracleComputableInPolyTime_iff.mp hbound with ⟨Mb⟩
  rcases oracleComputableInPolyTime_iff.mp hstep with ⟨Mstep⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let ea' : α → List ((αΓ ⊕ Unit) ⊕ Bool) := fun x ↦
    encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool) ((x, bound x), init x)
  have hprep : OracleComputableInPolyTime O ea ea' id := by
    rcases oracleComputableInPolyTime_iff.mp
      ((((computableInPolyTime_id ea).toOracle O).prodMk
        (oracleComputableInPolyTime_iff.mpr ⟨Mb⟩)).prodMk hinit) with ⟨Mp⟩
    exact oracleComputableInPolyTime_iff.mpr ⟨{ Mp with outputsFun := fun a ↦ Mp.outputsFun a }⟩
  exact hprep.comp (oracleComputableInPolyTime_iff.mpr
    ⟨oiterCoreComputableInPolyTime bound init Mstep S hS⟩)

end OracleIterate

/-! ### Section 2: Toda's Theorem ($\mathrm{PH} \subseteq \mathrm{P}^{\mathrm{PP}}$) -/

section TodaMain

private lemma tpfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma tpsnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma tpconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma tpsub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma tpappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma tpgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma inPH_inPOracleClass_PP_bool {L : Set (List Bool)}
    (hL : InPH (id : List Bool → List Bool) L) :
    InPOracleClass (id : List Bool → List Bool)
      {A : Set (List Bool) | InPP (id : List Bool → List Bool) A} L := by
  rcases exists_toda_sharpP_witness hL with ⟨r, B, H, hH, hRB, hspec⟩
  let gPP : List Bool → ℤ := fun w ↦
    (H (decPairBoolFst w) : ℤ) - (valMSB (decPairBoolSnd w) : ℤ)
  let A : Set (List Bool) := {w : List Bool | 0 ≤ gPP w}
  have hA : InPP (id : List Bool → List Bool) A := inPP_iff.mpr ⟨gPP, inExactGapP_iff.mpr
    ⟨H ∘ decPairBoolFst, valMSB ∘ decPairBoolSnd,
      hH.comp computableInPolyTime_decPairBoolFst,
      inSharpP_valMSB.comp computableInPolyTime_decPairBoolSnd, fun _ ↦ rfl⟩,
    fun _ ↦ Iff.rfl⟩
  let O := setOracle A
  have hO_iff : ∀ x t, O (encPairBool x t) = true ↔ valMSB t ≤ H x := fun x t ↦ by
    simp only [O, setOracle_eq_true_iff, A, Set.mem_ofPred_eq, gPP,
      decPairBoolFst_encPairBool, decPairBoolSnd_encPairBool, sub_nonneg, Int.ofNat_le]
  let step : (List Bool × ℕ) × List Bool → List Bool := fun p ↦
    let x := p.1.1; let j := p.1.2; let s := p.2
    let t := s ++ [true] ++ List.replicate (B.eval x.length - 1 - j) false
    s ++ [O (encPairBool x t)]
  have hinv : ∀ x j, j ≤ B.eval x.length →
      let s := iterUnary step (fun _ ↦ []) x j
      s.length = j ∧
      valMSB s * 2 ^ (B.eval x.length - j) ≤ H x ∧
      H x < (valMSB s + 1) * 2 ^ (B.eval x.length - j) := by
    intro x j hj
    rcases hspec x with ⟨_, _, _, hHlt, _, _⟩
    have hHltB : H x < 2 ^ (B.eval x.length) := by omega
    induction j with
    | zero =>
      simp only [iterUnary_zero, List.length_nil, valMSB_nil, Nat.sub_zero, zero_mul, zero_add,
        one_mul, Nat.zero_le, hHltB, and_self]
    | succ j ih =>
      rcases ih (by omega) with ⟨hlen, hlo, hhi⟩
      rw [iterUnary_succ]; dsimp only [step]
      set s := iterUnary step (fun _ ↦ []) x j
      set m := B.eval x.length - 1 - j
      have hm : B.eval x.length - (j + 1) = m := by omega
      have hmj : B.eval x.length - j = m + 1 := by omega
      have hpow : 2 ^ (B.eval x.length - j) = 2 * 2 ^ m := by rw [hmj, pow_succ']
      let t := s ++ [true] ++ List.replicate m false
      have htval : valMSB t = (2 * valMSB s + 1) * 2 ^ m := by
        dsimp only [t]
        rw [valMSB_append_replicate_false, valMSB_append]
        simp only [List.length_cons, List.length_nil, zero_add, pow_one, valMSB_cons, pow_zero,
          valMSB_nil, add_zero, ↓reduceIte]
        ring
      have hvalF : valMSB (s ++ [false]) = 2 * valMSB s := by
        rw [valMSB_append]
        simp only [List.length_cons, List.length_nil, zero_add, pow_one, valMSB_cons,
          Bool.false_eq_true, ↓reduceIte, valMSB_nil, add_zero]
        ring
      have hvalT : valMSB (s ++ [true]) = 2 * valMSB s + 1 := by
        rw [valMSB_append]
        simp only [List.length_cons, List.length_nil, zero_add, pow_one, valMSB_cons, pow_zero,
          ↓reduceIte, valMSB_nil, add_zero]
        ring
      rw [hm]
      cases hq : O (encPairBool x t)
      · have hlt : H x < valMSB t := Nat.lt_of_not_le fun hle ↦ by
          have := (hO_iff x t).mpr hle; rw [hq] at this; cases this
        refine ⟨by simp [hlen], ?_, ?_⟩
        · rw [hvalF]; rw [hpow] at hlo; nlinarith
        · rw [hvalF]; rw [htval] at hlt; nlinarith
      · have hle : valMSB t ≤ H x := (hO_iff x t).mp hq
        refine ⟨by simp [hlen], ?_, ?_⟩
        · rw [hvalT]; rw [htval] at hle; nlinarith
        · rw [hvalT]; rw [hpow] at hhi; nlinarith
  have hstepO : OracleComputableInPolyTime O
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let encS := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
    have hBlen : ComputableInPolyTime encS unaryUnit
        (fun p : (List Bool × ℕ) × List Bool ↦ B.eval p.1.1.length - 1 - p.1.2) :=
      tpsub (tpsub ((tpfst.comp tpfst).comp (computableInPolyTime_evalPoly_unary id B))
        (tpconst 1)) (tpfst.comp tpsnd)
    have hrep : ComputableInPolyTime encS (id : List Bool → List Bool)
        (fun p : (List Bool × ℕ) × List Bool ↦
          List.replicate (B.eval p.1.1.length - 1 - p.1.2) false) :=
      (hBlen.prodMk (tpconst false)).comp computableInPolyTime_list_replicate
    have ht : ComputableInPolyTime encS (id : List Bool → List Bool)
        (fun p : (List Bool × ℕ) × List Bool ↦
          p.2 ++ [true] ++ List.replicate (B.eval p.1.1.length - 1 - p.1.2) false) :=
      tpappend (tpappend tpsnd (tpconst [true])) hrep
    have hqry : ComputableInPolyTime encS (id : List Bool → List Bool)
        (fun p : (List Bool × ℕ) × List Bool ↦
          encPairBool p.1.1 (p.2 ++ [true] ++
            List.replicate (B.eval p.1.1.length - 1 - p.1.2) false)) :=
      ((tpfst.comp tpfst).prodMk ht).comp computableInPolyTime_encPairBool
    have hans : OracleComputableInPolyTime O encS encodeBool
        (fun p : (List Bool × ℕ) × List Bool ↦
          O (encPairBool p.1.1 (p.2 ++ [true] ++
            List.replicate (B.eval p.1.1.length - 1 - p.1.2) false))) :=
      (hqry.toOracle O).comp (OracleComputableInPolyTime.singleQuery O)
    have hansList : OracleComputableInPolyTime O encS (id : List Bool → List Bool)
        (fun p : (List Bool × ℕ) × List Bool ↦
          [O (encPairBool p.1.1 (p.2 ++ [true] ++
            List.replicate (B.eval p.1.1.length - 1 - p.1.2) false))]) :=
      hans.comp ((((computableInPolyTime_id encodeBool).prodMk (tpconst ([] : List Bool))).comp
        computableInPolyTime_list_cons).toOracle O)
    exact ((tpsnd.toOracle O).prodMk hansList).comp (computableInPolyTime_list_append.toOracle O)
  let bitsH : List Bool → List Bool := fun x ↦ iterUnary step (fun _ ↦ []) x (B.eval x.length)
  have hbitsHO : OracleComputableInPolyTime O (id : List Bool → List Bool)
      (id : List Bool → List Bool) bitsH :=
    ((computableInPolyTime_evalPoly_unary (id : List Bool → List Bool) B).toOracle O).iterate_unary
      ((tpconst ([] : List Bool)).toOracle O) hstepO B fun x j hj ↦ by
        rw [(hinv x j hj).1]; exact hj
  let dec : List Bool → Bool := fun x ↦
    let s := bitsH x; let Bv := B.eval x.length; let R := r.eval x.length
    s.getD (Bv - 1 - R) false && !(s.getD (Bv - 1 - (R - 1)) false)
  have hdecO : OracleComputableInPolyTime O (id : List Bool → List Bool) encodeBool dec := by
    have hB : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
        (fun x ↦ B.eval x.length) := computableInPolyTime_evalPoly_unary id B
    have hR : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
        (fun x ↦ r.eval x.length) := computableInPolyTime_evalPoly_unary id r
    have hidx1 := (tpsub (tpsub hB (tpconst 1)) hR).toOracle O
    have hidx2 := (tpsub (tpsub hB (tpconst 1)) (tpsub hR (tpconst 1))).toOracle O
    have hb1 := (hbitsHO.prodMk hidx1).comp (computableInPolyTime_list_getD.toOracle O)
    have hb2 := (hbitsHO.prodMk hidx2).comp (computableInPolyTime_list_getD.toOracle O)
    exact hb1.and hb2.not
  refine inPOracleClass_iff.mpr ⟨A, hA, inPOracle_iff.mpr ⟨dec, fun x ↦ ?_, hdecO⟩⟩
  rcases hinv x (B.eval x.length) le_rfl with ⟨hslen, hslo, hshi⟩
  simp only [Nat.sub_self, pow_zero, mul_one] at hslo hshi
  have hsval : valMSB (bitsH x) = H x := by dsimp only [bitsH]; omega
  rcases hRB x.length with ⟨hR2, hRBlt⟩
  rcases hspec x with ⟨k, hkle, hdvd, _, hmem, hnmem⟩
  set R := r.eval x.length; set Bv := B.eval x.length; set q := 2 ^ (R - 2)
  have hslen' : (bitsH x).length = Bv := hslen
  have hqpos : 0 < q := Nat.two_pow_pos _
  have hpow1 : 2 ^ (R - 1) = 2 * q := by
    dsimp only [q]; conv_lhs => rw [show R - 1 = (R - 2) + 1 by omega, pow_add]
    ring
  have hpow2 : 2 ^ R = 4 * q := by
    dsimp only [q]; conv_lhs => rw [show R = (R - 2) + 2 by omega, pow_add]
    ring
  have hpow3 : 2 ^ (R + 1) = 8 * q := by rw [pow_succ, hpow2]; ring
  have hbitR := valMSB_div_pow_mod_two (bitsH x) R (by omega)
  have hbitR1 := valMSB_div_pow_mod_two (bitsH x) (R - 1) (by omega)
  rw [hsval, hslen'] at hbitR hbitR1
  have hdiv_mod : H x = (H x / (8 * q)) * (8 * q) + H x % (8 * q) := by
    have := Nat.div_add_mod (H x) (8 * q); rw [mul_comm] at this; omega
  set M := H x / (8 * q); set rem := H x % (8 * q)
  have hremlt : rem < 8 * q := Nat.mod_lt _ (by omega)
  have hdvd_rem : 8 * q ∣ rem + k := by
    rw [hpow3] at hdvd
    have hsplit : H x + k = M * (8 * q) + (rem + k) := by omega
    rw [hsplit] at hdvd
    exact (Nat.dvd_add_right ⟨M, by ring⟩).mp hdvd
  simp only [dec, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro hx
    have hklo : 3 * q ≤ k := hmem hx
    have hremk : rem + k = 8 * q := by
      rcases hdvd_rem with ⟨c, hc⟩
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun hc0 ↦ by rw [hc0, mul_zero] at hc; omega
      have hc2 : c < 2 := by
        by_contra hge; have : 8 * q * 2 ≤ 8 * q * c := Nat.mul_le_mul_left _ (by omega); omega
      have : c = 1 := by omega
      rw [this, mul_one] at hc; exact hc
    set r' := 4 * q - k
    have hrem_eq : rem = 4 * q + r' := by omega
    have hr'lt : r' < 2 * q := by omega
    have hHx1 : H x = (4 * q) * (2 * M + 1) + r' := by rw [hdiv_mod, hrem_eq]; ring
    have hHx2 : H x = (2 * q) * (4 * M + 2) + r' := by rw [hdiv_mod, hrem_eq]; ring
    have h1 : (H x / 2 ^ R) % 2 = 1 := by
      rw [hpow2, hHx1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]; omega
    have h2 : (H x / 2 ^ (R - 1)) % 2 = 0 := by
      rw [hpow1, hHx2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr'lt, add_zero]; omega
    rw [h1] at hbitR; rw [h2] at hbitR1
    constructor
    · cases hb : (bitsH x).getD (Bv - 1 - R) false
      · rw [hb] at hbitR; simp at hbitR
      · rfl
    · cases hb : (bitsH x).getD (Bv - 1 - (R - 1)) false
      · rfl
      · rw [hb] at hbitR1; simp at hbitR1
  · rintro ⟨hb1, hb2⟩
    by_contra hnx
    have hkhi : k ≤ q := hnmem hnx
    rw [hb1] at hbitR; rw [hb2] at hbitR1
    simp only [↓reduceIte, Bool.false_eq_true] at hbitR hbitR1
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hrem0 : rem = 0 := by
        rw [hk0, add_zero] at hdvd_rem
        rcases hdvd_rem with ⟨c, hc⟩
        rcases Nat.eq_zero_or_pos c with rfl | hp
        · simpa using hc
        · have : 8 * q ≤ 8 * q * c := Nat.le_mul_of_pos_right _ hp; omega
      have hHx0 : H x = (4 * q) * (2 * M) := by rw [hdiv_mod, hrem0]; ring
      rw [hpow2, hHx0, Nat.mul_div_right _ (by omega)] at hbitR; omega
    · have hremk : rem + k = 8 * q := by
        rcases hdvd_rem with ⟨c, hc⟩
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun hc0 ↦ by rw [hc0, mul_zero] at hc; omega
        have hc2 : c < 2 := by
          by_contra hge; have : 8 * q * 2 ≤ 8 * q * c := Nat.mul_le_mul_left _ (by omega); omega
        have : c = 1 := by omega
        rw [this, mul_one] at hc; exact hc
      set r' := 2 * q - k
      have hr'lt : r' < 2 * q := by omega
      have hrem_eq : rem = 6 * q + r' := by omega
      have hHx2 : H x = (2 * q) * (4 * M + 3) + r' := by rw [hdiv_mod, hrem_eq]; ring
      rw [hpow1, hHx2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr'lt, add_zero] at hbitR1
      omega

/-- **Toda's Theorem**: $\mathrm{PH} \subseteq \mathrm{P}^{\mathrm{PP}}$ over any
finite-alphabet encoding `ea`. -/
theorem inPH_inPOracleClass_PP {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InPH ea L) :
    InPOracleClass ea {A : Set (List Bool) | InPP (id : List Bool → List Bool) A} L := by
  rcases inPH_iff.mp hL with ⟨k, hk⟩
  rcases (inSigmaP_iff_inSigmaPAlt.mp hk).exists_bool_pushforward with ⟨enc, B, henc, hBalt, hLB⟩
  have hBPH : InPH (id : List Bool → List Bool) B :=
    inPH_iff.mpr ⟨k, inSigmaP_iff_inSigmaPAlt.mpr hBalt⟩
  rcases inPOracleClass_iff.mp (inPH_inPOracleClass_PP_bool hBPH) with ⟨A, hA, hBA⟩
  exact inPOracleClass_iff.mpr
    ⟨A, hA, hBA.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨enc, henc, hLB⟩)⟩

/-! ### Section 3: $\mathrm{PP}$-Hardness to $\mathrm{PH}$-Turing-Hardness Transfer -/

/-- **Toda Hardness Transfer (universal $\mathrm{PP}$-hardness)**: every universally
$\mathrm{PP}$-hard language over an injective binary encoding `eb : β → List Bool` is
$\mathrm{PH}$-hard under polynomial-time Turing reductions. -/
theorem isUniversalPPHard_isPHHardTuring {β : Type} {eb : β → List Bool} {L : Set β}
    (hinj : Function.Injective eb) (hHard : IsUniversalPPHard eb L) :
    IsPHHardTuring eb L := by
  refine isPHHardTuring_iff.mpr fun A hA ↦ ?_
  rcases inPOracleClass_iff.mp (inPH_inPOracleClass_PP hA) with ⟨B, hBPP, hAB⟩
  have hBred : PolyTimeTuringReducible (id : List Bool → List Bool) eb B L :=
    PolyTimeTuringReducible.of_manyOneReducible hinj
      (isUniversalPPHard_iff.mp hHard (id : List Bool → List Bool) B hBPP)
  exact polyTimeTuringReducible_iff.mpr ((polyTimeTuringReducible_iff.mp hBred).trans hAB)

/-- **Toda Hardness Transfer (bijective binary encoding)**: every same-encoding $\mathrm{PP}$-hard
language over a bijective binary encoding `eb : β → List Bool` is $\mathrm{PH}$-hard under
polynomial-time Turing reductions. -/
theorem isPPHard_isPHHardTuring {β : Type} {eb : β → List Bool} {L : Set β}
    (hbij : Function.Bijective eb) (hHard : IsPPHard eb L) :
    IsPHHardTuring eb L := by
  let e : β ≃ List Bool := Equiv.ofBijective eb hbij
  have hebP : ComputableInPolyTime eb (id : List Bool → List Bool) eb :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have heinvP : ComputableInPolyTime (id : List Bool → List Bool) eb e.symm :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun w ↦ e.apply_symm_apply w
  refine isPHHardTuring_iff.mpr fun A hA ↦ ?_
  rcases inPOracleClass_iff.mp (inPH_inPOracleClass_PP hA) with ⟨B, hBPP, hAB⟩
  have hprePP : InPP eb (eb ⁻¹' B) :=
    hBPP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨eb, hebP, fun _ ↦ Iff.rfl⟩)
  have hBtoPre : PolyTimeManyOneReducible (id : List Bool → List Bool) eb B (eb ⁻¹' B) :=
    polyTimeManyOneReducible_iff.mpr ⟨e.symm, heinvP, fun w ↦ by
      change w ∈ B ↔ eb (e.symm w) ∈ B; rw [show eb (e.symm w) = w from e.apply_symm_apply w]⟩
  have hBred : PolyTimeTuringReducible (id : List Bool → List Bool) eb B L :=
    PolyTimeTuringReducible.of_manyOneReducible hbij.1
      (hBtoPre.trans (isPPHard_iff.mp hHard (eb ⁻¹' B) hprePP))
  exact polyTimeTuringReducible_iff.mpr ((polyTimeTuringReducible_iff.mp hBred).trans hAB)

/-- **Toda Hardness Transfer on binary strings**: every `IsPPHard id` language is
`IsPHHardTuring id`. -/
theorem isPPHard_id_isPHHardTuring {L : Set (List Bool)}
    (hHard : IsPPHard (id : List Bool → List Bool) L) :
    IsPHHardTuring (id : List Bool → List Bool) L :=
  isPPHard_isPHHardTuring Function.bijective_id hHard

/-- Concrete non-vacuity witness for Toda's theorem: `{w : List Bool | w.length = 1}` belongs to
both `InPH id` and `InPOracleClass id {A | InPP id A}`, separating `[true]` from `[]`. -/
theorem exists_toda_witness :
    ∃ L : Set (List Bool),
      InPH (id : List Bool → List Bool) L ∧
      InPOracleClass (id : List Bool → List Bool)
        {A : Set (List Bool) | InPP (id : List Bool → List Bool) A} L ∧
      [true] ∈ L ∧ [] ∉ L := by
  have hP : InP (id : List Bool → List Bool) {w : List Bool | w.length = 1} :=
    inP_iff.mpr ⟨fun w ↦ decide (w.length = 1), fun _ ↦ by simp,
      ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk (tpconst 1)).comp
        computableInPolyTime_eq_unary⟩
  have hPH : InPH (id : List Bool → List Bool) {w : List Bool | w.length = 1} :=
    inPH_iff.mpr ⟨0, inSigmaP_zero.mpr hP⟩
  exact ⟨{w : List Bool | w.length = 1}, hPH, inPH_inPOracleClass_PP hPH, rfl, by simp⟩

end TodaMain

end Computability
