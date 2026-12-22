module

public import PaperLib.Computability.Complexity.PSPACEHardness.Defs

import PaperLib.Computability.Complexity.PSPACEHardness.Encoding
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import TauCeti.Computability.Primrec.Bitwise

/-!
# Universal Binary $\mathrm{PSPACE}$-Hardness via Space-and-Step-Guarded Simulation

Proves that any same-carrier $\mathrm{PSPACE}$-hard language on binary strings `List Bool` is
universally $\mathrm{PSPACE}$-hard across all finite-alphabet encodings
(`Computability.IsPSPACEHard.isUniversalPSPACEHard_of_boolList`,
`Computability.isUniversalPSPACEHard_iff_isPSPACEHard_boolList`) by constructing a universal
space-and-step-guarded multi-stack simulator (`guardTM`) under standard Lean axioms.

## Main declarations

- `Computability.IsPSPACEHard.isUniversalPSPACEHard_of_boolList`
- `Computability.isUniversalPSPACEHard_iff_isPSPACEHard_boolList`

## References

* Kuize Zhang, *A remark on diagnosability verification*, arXiv:2606.07701 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

section BoolListUniversality

open Turing StateTransition Computability.PSPACEHardnessInternal

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private def bitsOfNat (len n : ℕ) : List Bool := (List.range len).map (fun i ↦ Nat.testBit n i)

private lemma bitsOfNat_zero (len : ℕ) : bitsOfNat len 0 = List.replicate len false := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [bitsOfNat, List.range_succ_eq_map, List.map_cons, List.replicate_succ, List.map_map]
    have htl : ((fun i ↦ Nat.testBit 0 i) ∘ Nat.succ) = (fun i ↦ Nat.testBit 0 i) :=
      funext fun i ↦ by simp
    rw [htl]
    exact congrArg (false :: ·) ih

private lemma bitsOfNat_two_pow_sub_one (len : ℕ) :
    bitsOfNat len (2 ^ len - 1) = List.replicate len true := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [bitsOfNat, List.range_succ_eq_map, List.map_cons, List.replicate_succ, List.map_map]
    have h1 : 1 ≤ 2 ^ len := Nat.one_le_pow _ _ (by decide)
    have hodd : (2 ^ (len + 1) - 1) % 2 = 1 := by rw [pow_succ']; omega
    have hhead : Nat.testBit (2 ^ (len + 1) - 1) 0 = true := by
      rw [Nat.testBit_zero]; simp [hodd]
    have hdiv : (2 ^ (len + 1) - 1) / 2 = 2 ^ len - 1 := by rw [pow_succ']; omega
    have htl : ((fun i ↦ Nat.testBit (2 ^ (len + 1) - 1) i) ∘ Nat.succ) =
        (fun i ↦ Nat.testBit (2 ^ len - 1) i) := funext fun i ↦ by
      rw [Function.comp_apply, Nat.testBit_succ, hdiv]
    rw [hhead, htl]; exact congrArg (true :: ·) ih

private lemma bitsOfNat_succ_len (len n : ℕ) :
    bitsOfNat (len + 1) n = (n % 2 == 1) :: bitsOfNat len (n / 2) := by
  rw [bitsOfNat, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.testBit_zero]
  congr 1
  have htl : ((fun i ↦ Nat.testBit n i) ∘ Nat.succ) = (fun i ↦ Nat.testBit (n / 2) i) :=
    funext fun i ↦ by simp [Nat.testBit_succ]
  rw [htl]; rfl

private abbrev GuardK (tm : FinTM2) := tm.K ⊕ Fin 5

private abbrev GuardΓ (tm : FinTM2) : GuardK tm → Type
  | .inl k => tm.Γ k | .inr 0 => tm.Γ tm.k₀ ⊕ Unit | .inr 1 => tm.Γ tm.k₀
  | .inr 2 => Unit | .inr 3 | .inr 4 => Bool

private abbrev Guardσ (tm : FinTM2) (P : ℕ) :=
  Option tm.Λ × tm.σ × Bool × Fin (P + 2) × Option (tm.Γ tm.k₀ ⊕ Bool)

private abbrev GuardΛ (tm : FinTM2) :=
  tm.Λ ⊕ (Fin 9 ⊕ (Fin 2 × Fin (Fintype.card (GuardK tm))))

private def cleanupLbl (tm : FinTM2) (b : Fin 2) (i : ℕ) : GuardΛ tm :=
  if h : i < Fintype.card (GuardK tm) then .inr (.inr (b, ⟨i, h⟩)) else .inr (.inl 8)

private def pushNStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) (x : Γ k) :
    ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | n + 1, q => .push k (fun _ ↦ x) (pushNStmt k x n q)

private lemma stepAux_pushNStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (x : Γ k) (n : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushNStmt k x n q) v S =
      TM2.stepAux q v (Function.update S k (List.replicate n x ++ S k)) := by
  induction n generalizing S with
  | zero => simp [pushNStmt]
  | succ n ih =>
    simp only [pushNStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.replicate_succ', List.append_assoc, List.singleton_append]

private def clearOneStmt (tm : FinTM2) (P : ℕ) (k : GuardK tm) (lSelf lNext : GuardΛ tm) :
    TM2.Stmt (GuardΓ tm) (GuardΛ tm) (Guardσ tm P) :=
  .pop k (fun s o ↦ (s.1, s.2.1, s.2.2.1,
      ⟨if o.isSome then 1 else 0, by split_ifs <;> omega⟩, none))
    (.branch (fun s ↦ decide (s.2.2.2.1.val = 1))
      (.load (fun s ↦ (s.1, s.2.1, s.2.2.1, ⟨0, by omega⟩, none)) (.goto fun _ ↦ lSelf))
      (.load (fun s ↦ (s.1, s.2.1, s.2.2.1, ⟨0, by omega⟩, none)) (.goto fun _ ↦ lNext)))

private def moveStmt (tm : FinTM2) (P : ℕ)
    (kSrc kDst : GuardK tm) (toSum : GuardΓ tm kSrc → tm.Γ tm.k₀ ⊕ Bool)
    (ofSum : tm.Γ tm.k₀ ⊕ Bool → GuardΓ tm kDst)
    (lSelf : GuardΛ tm) (endVar : Guardσ tm P → Guardσ tm P)
    (next : Guardσ tm P → GuardΛ tm) :
    TM2.Stmt (GuardΓ tm) (GuardΛ tm) (Guardσ tm P) :=
  .pop kSrc (fun s o ↦ (s.1, s.2.1, o.isSome, ⟨0, by omega⟩, o.map toSum))
    (.branch (fun s ↦ s.2.2.1)
      (.push kDst (fun s ↦ ofSum (s.2.2.2.2.getD (.inr false)))
        (.load (fun s ↦ (s.1, s.2.1, false, ⟨0, by omega⟩, none)) (.goto fun _ ↦ lSelf)))
      (.load endVar (.goto next)))

private def liftGuardStmt (tm : FinTM2) (P : ℕ) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (GuardΓ tm) (GuardΛ tm) (Guardσ tm P)
  | .push k f q =>
    .pop (.inr 2) (fun s o ↦ (s.1, s.2.1, o.isSome, s.2.2.2))
      (.branch (fun s ↦ s.2.2.1)
        (.push (.inl k) (fun s ↦ f s.2.1) (liftGuardStmt tm P q))
        (.load (fun _ ↦ (none, tm.initialState, false, ⟨0, by omega⟩, none))
          (.goto fun _ ↦ cleanupLbl tm 1 0)))
  | .peek k f q => .peek (.inl k) (fun s o ↦ (s.1, f s.2.1 o, s.2.2)) (liftGuardStmt tm P q)
  | .pop k f q =>
    .pop (.inl k) (fun s o ↦ (s.1, f s.2.1 o, o.isSome, s.2.2.2))
      (.branch (fun s ↦ s.2.2.1)
        (.push (.inr 2) (fun _ ↦ ()) (liftGuardStmt tm P q))
        (liftGuardStmt tm P q))
  | .load a q => .load (fun s ↦ (s.1, a s.2.1, s.2.2)) (liftGuardStmt tm P q)
  | .branch c q₁ q₂ => .branch (fun s ↦ c s.2.1) (liftGuardStmt tm P q₁) (liftGuardStmt tm P q₂)
  | .goto l =>
    .load (fun s ↦ (some (l s.2.1), s.2.1, false, ⟨P, by omega⟩, none))
      (.goto fun _ ↦ .inr (.inl 4))
  | .halt =>
    .load (fun s ↦ (none, s.2.1, false, ⟨P, by omega⟩, none)) (.goto fun _ ↦ .inr (.inl 4))

private noncomputable def guardProg (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (C₀ stepFactor : ℕ) :
    GuardΛ tm → TM2.Stmt (GuardΓ tm) (GuardΛ tm) (Guardσ tm tm.stepPushBound) :=
  let P := tm.stepPushBound
  let eqGK : Fin (Fintype.card (GuardK tm)) ≃ GuardK tm := (Fintype.equivFin (GuardK tm)).symm
  let zP : Fin (P + 2) := ⟨0, by omega⟩
  let v₀ : Guardσ tm P := (some tm.main, tm.initialState, false, zP, none)
  let failLoad : Guardσ tm P → Guardσ tm P := fun _ ↦ (none, tm.initialState, false, zP, none)
  let ofK₀ : tm.Γ tm.k₀ ⊕ Bool → tm.Γ tm.k₀ := fun | .inl x => x | .inr _ => x₀
  let ofBool : tm.Γ tm.k₀ ⊕ Bool → Bool := fun | .inr b => b | .inl _ => false
  fun
  | .inl l => pushNStmt (.inr 2) () P (liftGuardStmt tm P (tm.m l))
  | .inr (.inl 0) =>
    .pop (.inr 0) (fun s o ↦ (s.1, s.2.1, o.isSome, zP,
      match o with | some (.inl x) => some (.inl x) | _ => none))
      (.branch (fun s ↦ s.2.2.1)
        (.branch (fun s ↦ s.2.2.2.2.isSome)
          (.push (.inr 1) (fun s ↦ ofK₀ (s.2.2.2.2.getD (.inr false)))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 0))))
          (.push (.inr 2) (fun _ ↦ ()) (pushNStmt (.inr 3) true stepFactor
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 0))))))
        (pushNStmt (.inr 3) true (C₀ + 1) (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 1)))))
  | .inr (.inl 1) =>
    .pop (.inr 1) (fun s o ↦ (s.1, s.2.1, o.isSome, zP, o.map Sum.inl))
      (.branch (fun s ↦ s.2.2.1)
        (.pop (.inr 2) (fun s o2 ↦ (s.1, s.2.1, o2.isSome, zP, s.2.2.2.2))
          (.branch (fun s ↦ s.2.2.1)
            (.push (.inl tm.k₀) (fun s ↦ ofK₀ (s.2.2.2.2.getD (.inr false)))
              (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 1))))
            (.load failLoad (.goto fun _ ↦ cleanupLbl tm 1 0))))
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 2))))
  | .inr (.inl 2) =>
    .pop (.inr 3) (fun s o ↦ (s.1, s.2.1, o.isSome,
      ⟨match o with | some true => 1 | _ => 0,
        by cases o with | none => simp | some b => cases b <;> simp⟩, none))
      (.branch (fun s ↦ s.2.2.1)
        (.branch (fun s ↦ decide (s.2.2.2.1.val = 1))
          (.push (.inr 4) (fun _ ↦ false)
            (.load (fun s ↦ (s.1, s.2.1, false, zP, none)) (.goto fun _ ↦ .inr (.inl 3))))
          (.push (.inr 4) (fun _ ↦ true)
            (.load (fun s ↦ (s.1, s.2.1, false, zP, none)) (.goto fun _ ↦ .inr (.inl 2)))))
        (.load failLoad (.goto fun _ ↦ cleanupLbl tm 1 0)))
  | .inr (.inl 3) =>
    moveStmt tm P (.inr 4) (.inr 3) Sum.inr ofBool (.inr (.inl 3))
      (fun s ↦ (s.1, s.2.1, false, zP, none))
      (fun s ↦ match s.1 with | some l => .inl l | none => .inr (.inl 5))
  | .inr (.inl 4) =>
    .branch (fun s ↦ decide (0 < s.2.2.2.1.val))
      (.pop (.inr 2) (fun s o ↦ (s.1, s.2.1, o.isSome, ⟨s.2.2.2.1.val - 1, by omega⟩, none))
        (.branch (fun s ↦ s.2.2.1)
          (.load (fun s ↦ (s.1, s.2.1, false, s.2.2.2.1, none)) (.goto fun _ ↦ .inr (.inl 4)))
          (.load failLoad (.goto fun _ ↦ cleanupLbl tm 1 0))))
      (.branch (fun s ↦ s.1.isSome)
        (.load (fun s ↦ (s.1, s.2.1, false, zP, none)) (.goto fun _ ↦ .inr (.inl 2)))
        (.load (fun s ↦ (s.1, s.2.1, false, zP, none)) (.goto fun _ ↦ .inr (.inl 5))))
  | .inr (.inl 5) => clearOneStmt tm P (.inr 3) (.inr (.inl 5)) (.inr (.inl 6))
  | .inr (.inl 6) =>
    moveStmt tm P (.inl tm.k₁) (.inr 3) (fun y ↦ .inr (decOut y)) ofBool (.inr (.inl 6))
      (fun s ↦ (s.1, s.2.1, false, zP, none)) (fun _ ↦ .inr (.inl 7))
  | .inr (.inl 7) =>
    moveStmt tm P (.inr 3) (.inr 4) Sum.inr ofBool (.inr (.inl 7))
      (fun _ ↦ (none, tm.initialState, true, zP, none)) (fun _ ↦ cleanupLbl tm 0 0)
  | .inr (.inl 8) =>
    .branch (fun s ↦ s.2.2.1) (.load (fun _ ↦ v₀) .halt)
      (.push (.inr 4) (fun _ ↦ false) (.load (fun _ ↦ v₀) .halt))
  | .inr (.inr (b, i)) =>
    if b = 0 ∧ eqGK i = .inr 4 then
      .load (fun s ↦ (s.1, s.2.1, s.2.2.1, zP, none)) (.goto fun _ ↦ cleanupLbl tm b (i.val + 1))
    else clearOneStmt tm P (eqGK i) (.inr (.inr (b, i))) (cleanupLbl tm b (i.val + 1))

private def guardCfg (tm : FinTM2) (P : ℕ) (l : Option (GuardΛ tm))
    (curL : Option tm.Λ) (curV : tm.σ) (ok : Bool) (cnt : Fin (P + 2))
    (stk : ∀ k : tm.K, List (tm.Γ k))
    (s0 : List (tm.Γ tm.k₀ ⊕ Unit)) (s1 : List (tm.Γ tm.k₀))
    (s2 : List Unit) (s3 s4 : List Bool) :
    TM2.Cfg (GuardΓ tm) (GuardΛ tm) (Guardσ tm P) :=
  ⟨l, (curL, curV, ok, cnt, none), fun
    | .inl k => stk k | .inr 0 => s0 | .inr 1 => s1 | .inr 2 => s2 | .inr 3 => s3 | .inr 4 => s4⟩

private lemma totalSpace_guardCfg (tm : FinTM2) (P : ℕ) (l : Option (GuardΛ tm))
    (curL : Option tm.Λ) (curV : tm.σ) (ok : Bool) (cnt : Fin (P + 2))
    (stk : ∀ k : tm.K, List (tm.Γ k))
    (s0 : List (tm.Γ tm.k₀ ⊕ Unit)) (s1 : List (tm.Γ tm.k₀))
    (s2 : List Unit) (s3 s4 : List Bool) :
    (guardCfg tm P l curL curV ok cnt stk s0 s1 s2 s3 s4).totalSpace =
      (∑ k : tm.K, (stk k).length) + s0.length + s1.length + s2.length + s3.length + s4.length := by
  simp only [TM2.Cfg.totalSpace_def, guardCfg, Fintype.sum_sum_type, Fin.sum_univ_five]; omega

private lemma update_guardCfg_inr (tm : FinTM2) (P : ℕ) (l : Option (GuardΛ tm))
    (curL : Option tm.Λ) (curV : tm.σ) (ok : Bool) (cnt : Fin (P + 2))
    (stk : ∀ k : tm.K, List (tm.Γ k)) (s0 : List (tm.Γ tm.k₀ ⊕ Unit)) (s1 : List (tm.Γ tm.k₀))
    (s2 : List Unit) (s3 s4 : List Bool) (r : Fin 5) (xs : List (GuardΓ tm (.inr r))) :
    Function.update (guardCfg tm P l curL curV ok cnt stk s0 s1 s2 s3 s4).stk (.inr r) xs =
      (guardCfg tm P l curL curV ok cnt stk
        (if h : r = 0 then cast (by rw [h]) xs else s0)
        (if h : r = 1 then cast (by rw [h]) xs else s1)
        (if h : r = 2 then cast (by rw [h]) xs else s2)
        (if h : r = 3 then cast (by rw [h]) xs else s3)
        (if h : r = 4 then cast (by rw [h]) xs else s4)).stk := by
  funext j; rcases j with k | i
  · rfl
  · fin_cases r <;> fin_cases i <;> simp [guardCfg]

private lemma update_guardCfg_inl (tm : FinTM2) (P : ℕ) (l : Option (GuardΛ tm))
    (curL : Option tm.Λ) (curV : tm.σ) (ok : Bool) (cnt : Fin (P + 2))
    (stk : ∀ k : tm.K, List (tm.Γ k)) (s0 : List (tm.Γ tm.k₀ ⊕ Unit)) (s1 : List (tm.Γ tm.k₀))
    (s2 : List Unit) (s3 s4 : List Bool) (k : tm.K) (xs : List (tm.Γ k)) :
    Function.update (guardCfg tm P l curL curV ok cnt stk s0 s1 s2 s3 s4).stk (.inl k) xs =
      (guardCfg tm P l curL curV ok cnt (Function.update stk k xs) s0 s1 s2 s3 s4).stk := by
  funext j; rcases j with k' | i
  · by_cases hk : k' = k <;> [subst hk; skip] <;> simp [guardCfg, *]
  · fin_cases i <;> simp [guardCfg]

private lemma stepAux_liftGuardStmt (tm : FinTM2) (P : ℕ)
    (stmt : TM2.Stmt tm.Γ tm.Λ tm.σ) (curL : Option tm.Λ) (v : tm.σ) (ok : Bool)
    (cnt : Fin (P + 2)) (stk : ∀ k : tm.K, List (tm.Γ k))
    (s0 : List (tm.Γ tm.k₀ ⊕ Unit)) (s1 : List (tm.Γ tm.k₀))
    (b : ℕ) (hb : stmt.pushBound ≤ b) (s3 s4 : List Bool) :
    TM2.stepAux (liftGuardStmt tm P stmt) (curL, v, ok, cnt, none)
      (guardCfg tm P (some (.inr (.inl 0))) curL v ok cnt stk s0 s1
        (List.replicate b ()) s3 s4).stk =
      let c := TM2.stepAux stmt v stk
      guardCfg tm P (some (.inr (.inl 4))) c.l c.var false ⟨P, by omega⟩ c.stk s0 s1
        (List.replicate (b + (∑ k, (stk k).length) - (∑ k, (c.stk k).length)) ()) s3 s4 := by
  induction stmt generalizing curL v ok cnt stk b with
  | push k f q ih =>
    simp only [TM2.Stmt.pushBound_push] at hb
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    let stk' := Function.update stk k (f v :: stk k)
    have hsum : (∑ j, (stk' j).length) = (∑ j, (stk j).length) + 1 := by
      have h1 := sum_length_update stk k (f v :: stk k)
      simp only [List.length_cons] at h1
      change (∑ j, (stk' j).length) + (stk k).length = _ at h1; omega
    have hhead : (guardCfg tm P (some (.inr (.inl 0))) curL v ok cnt stk s0 s1
        (List.replicate (b' + 1) ()) s3 s4).stk (.inr 2) = () :: List.replicate b' () := rfl
    simp only [liftGuardStmt, TM2.stepAux, hhead, List.head?_cons,
      Option.isSome_some, Bool.cond_true, List.tail_cons]
    rw [update_guardCfg_inr]
    dsimp only [dite_true, dite_false, cast_eq]
    change TM2.stepAux (liftGuardStmt tm P q) (curL, v, true, cnt, none)
      (Function.update (guardCfg tm P (some (.inr (.inl 0))) curL v true cnt stk s0 s1
        (List.replicate b' ()) s3 s4).stk (.inl k) (f v :: stk k)) = _
    rw [update_guardCfg_inl]
    have hq_le := sum_length_stepAux_le q v stk'
    have hdiff : b' + (∑ j, (stk' j).length) - (∑ j, ((TM2.stepAux q v stk').stk j).length) =
        b' + 1 + (∑ j, (stk j).length) - (∑ j, ((TM2.stepAux q v stk').stk j).length) := by omega
    simpa [stk', hdiff] using ih curL v true cnt stk' b' (by omega)
  | peek k f q ih =>
    simp only [TM2.Stmt.pushBound_peek] at hb; simp only [liftGuardStmt, TM2.stepAux, guardCfg]
    exact ih curL (f v (stk k).head?) ok cnt stk b hb
  | pop k f q ih =>
    simp only [TM2.Stmt.pushBound_pop] at hb
    rcases hsk : stk k with _ | ⟨x, xs⟩
    · have hstk_eq : Function.update stk k [] = stk := funext fun k' ↦ by
        by_cases hk : k' = k <;> [subst hk; skip] <;> simp [*]
      have hhead : (guardCfg tm P (some (.inr (.inl 0))) curL v ok cnt stk s0 s1
          (List.replicate b ()) s3 s4).stk (.inl k) = [] := hsk
      simp only [liftGuardStmt, TM2.stepAux, hhead, hsk, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      rw [update_guardCfg_inl, hstk_eq]; exact ih curL (f v none) false cnt stk b hb
    · let stk' := Function.update stk k xs
      have hsum : (∑ j, (stk' j).length) + 1 = ∑ j, (stk j).length := by
        have h1 := sum_length_update stk k xs; rw [hsk, List.length_cons] at h1
        change (∑ j, (stk' j).length) + _ = _ at h1; omega
      have hhead : (guardCfg tm P (some (.inr (.inl 0))) curL v ok cnt stk s0 s1
          (List.replicate b ()) s3 s4).stk (.inl k) = x :: xs := hsk
      simp only [liftGuardStmt, TM2.stepAux, hhead, hsk, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons]
      rw [update_guardCfg_inl]
      change TM2.stepAux (liftGuardStmt tm P q) (curL, f v (some x), true, cnt, none)
        (Function.update (guardCfg tm P (some (.inr (.inl 0))) curL (f v (some x)) true cnt stk'
          s0 s1 (List.replicate b ()) s3 s4).stk (.inr 2) (() :: List.replicate b ())) = _
      rw [update_guardCfg_inr]
      dsimp only [dite_true, dite_false, cast_eq]; rw [← List.replicate_succ]
      have hq_le := sum_length_stepAux_le q (f v (some x)) stk'
      have hdiff : b + 1 + (∑ j, (stk' j).length) -
          (∑ j, ((TM2.stepAux q (f v (some x)) stk').stk j).length) =
          b + (∑ j, (stk j).length) -
          (∑ j, ((TM2.stepAux q (f v (some x)) stk').stk j).length) := by omega
      simpa [stk', hdiff] using ih curL (f v (some x)) true cnt stk' (b + 1) (by omega)
  | load a q ih =>
    simp only [TM2.Stmt.pushBound_load] at hb; simp only [liftGuardStmt, TM2.stepAux]
    exact ih curL (a v) ok cnt stk b hb
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.Stmt.pushBound_branch, max_le_iff] at hb; simp only [liftGuardStmt, TM2.stepAux]
    cases c v <;> [exact ih₂ curL v ok cnt stk b hb.2; exact ih₁ curL v ok cnt stk b hb.1]
  | goto l | halt => simp [liftGuardStmt, TM2.stepAux, guardCfg]

private lemma reachesInSpace_clearOne (tm : FinTM2) (P : ℕ)
    (M : GuardΛ tm → TM2.Stmt (GuardΓ tm) (GuardΛ tm) (Guardσ tm P))
    (k : GuardK tm) (lSelf lNext : GuardΛ tm)
    (curL : Option tm.Λ) (curV : tm.σ) (ok : Bool)
    (hM : M lSelf = clearOneStmt tm P k lSelf lNext)
    (stk : ∀ k', List (GuardΓ tm k')) {B : ℕ}
    (hB : (∑ k', (stk k').length) ≤ B) :
    ReachesInSpace M ⟨some lSelf, (curL, curV, ok, ⟨0, by omega⟩, none), stk⟩
      ⟨some lNext, (curL, curV, ok, ⟨0, by omega⟩, none), Function.update stk k []⟩ B := by
  generalize hu : stk k = u
  induction u generalizing stk with
  | nil =>
    have hnil : Function.update stk k [] = stk := funext fun j ↦ by
      by_cases hj : j = k <;> [subst hj; skip] <;> simp [*]
    rw [hnil]
    refine ReachesInSpace.step (by rw [TM2.Cfg.totalSpace_def]; exact hB) ?_
      (ReachesInSpace.refl (by rw [TM2.Cfg.totalSpace_def]; exact hB))
    change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]; simp [clearOneStmt, TM2.stepAux, hu]
  | cons x xs ih =>
    let stk' := Function.update stk k xs
    have hstk' : (∑ k', (stk' k').length) ≤ B := by
      have h1 := sum_length_update stk k xs; rw [hu, List.length_cons] at h1
      change (∑ k', (stk' k').length) + _ = _ at h1; omega
    rw [show Function.update stk k [] = Function.update stk' k [] by
      simp [stk', Function.update_idem]]
    refine ReachesInSpace.step (by rw [TM2.Cfg.totalSpace_def]; exact hB) ?_
      (ih stk' hstk' (by simp [stk']))
    change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]; simp [clearOneStmt, TM2.stepAux, hu, stk']

private lemma reachesInSpace_move (tm : FinTM2) (P : ℕ)
    (M : GuardΛ tm → TM2.Stmt (GuardΓ tm) (GuardΛ tm) (Guardσ tm P))
    (kSrc kDst : GuardK tm) (hne : kSrc ≠ kDst)
    (toSum : GuardΓ tm kSrc → tm.Γ tm.k₀ ⊕ Bool)
    (ofSum : tm.Γ tm.k₀ ⊕ Bool → GuardΓ tm kDst)
    (tr : GuardΓ tm kSrc → GuardΓ tm kDst) (htr : ∀ x, ofSum (toSum x) = tr x)
    (lSelf : GuardΛ tm) (endVar : Guardσ tm P → Guardσ tm P)
    (next : Guardσ tm P → GuardΛ tm) (curL : Option tm.Λ) (curV : tm.σ)
    (endL : Option tm.Λ) (endV : tm.σ) (endOk : Bool)
    (hend : endVar (curL, curV, false, ⟨0, by omega⟩, none) =
      (endL, endV, endOk, ⟨0, by omega⟩, none))
    (hM : M lSelf = moveStmt tm P kSrc kDst toSum ofSum lSelf endVar next)
    (stk : ∀ k', List (GuardΓ tm k')) {B : ℕ}
    (hB : (∑ k', (stk k').length) ≤ B) :
    ReachesInSpace M ⟨some lSelf, (curL, curV, false, ⟨0, by omega⟩, none), stk⟩
      ⟨some (next (endVar (curL, curV, false, ⟨0, by omega⟩, none))),
        (endL, endV, endOk, ⟨0, by omega⟩, none),
        Function.update (Function.update stk kSrc []) kDst
          ((stk kSrc).reverse.map tr ++ stk kDst)⟩ B := by
  generalize hu : stk kSrc = u
  induction u generalizing stk with
  | nil =>
    have hnil1 : Function.update stk kSrc [] = stk := funext fun j ↦ by
      by_cases h2 : j = kSrc <;> [subst h2; skip] <;> simp [*]
    have hnil : Function.update (Function.update stk kSrc []) kDst
        (([] : List (GuardΓ tm kSrc)).reverse.map tr ++ stk kDst) = stk := funext fun j ↦ by
      by_cases h1 : j = kDst
      · subst h1; simp
      · rw [Function.update_of_ne h1]; by_cases h2 : j = kSrc
        · subst h2; simp [hu]
        · rw [Function.update_of_ne h2]
    rw [hnil]
    refine ReachesInSpace.step (by rw [TM2.Cfg.totalSpace_def]; exact hB) ?_
      (ReachesInSpace.refl (by rw [TM2.Cfg.totalSpace_def]; exact hB))
    change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]
    simp only [moveStmt, TM2.stepAux, hu, List.head?_nil, Option.isSome_none, Option.map_none,
      Bool.cond_false, List.tail_nil]
    rw [hend, hnil1]
  | cons x xs ih =>
    let stk' := Function.update (Function.update stk kSrc xs) kDst (tr x :: stk kDst)
    have hstk' : (∑ k', (stk' k').length) ≤ B := by
      have h1 := sum_length_update stk kSrc xs
      have h2 := sum_length_update (Function.update stk kSrc xs) kDst (tr x :: stk kDst)
      rw [Function.update_of_ne hne.symm, List.length_cons] at h2
      rw [hu, List.length_cons] at h1
      change (∑ k', (stk' k').length) + _ = _ at h2; omega
    have hfin : Function.update (Function.update stk' kSrc []) kDst
        (xs.reverse.map tr ++ stk' kDst) =
        Function.update (Function.update stk kSrc []) kDst
          ((x :: xs).reverse.map tr ++ stk kDst) :=
      funext fun j ↦ by
        by_cases h1 : j = kDst
        · subst h1; simp [stk', List.reverse_cons, List.map_append]
        · rw [Function.update_of_ne h1, Function.update_of_ne h1]
          by_cases h2 : j = kSrc
          · subst h2; simp
          · rw [Function.update_of_ne h2, Function.update_of_ne h2]; simp [stk', h1, h2]
    rw [← hfin]
    refine ReachesInSpace.step (by rw [TM2.Cfg.totalSpace_def]; exact hB) ?_
      (ih stk' hstk' (by simp [stk', hne]))
    change some (TM2.stepAux (M lSelf) _ _) = _
    rw [hM]; simp [moveStmt, TM2.stepAux, hu, htr, stk', Function.update_of_ne hne.symm]

private def cleanupTarget (tm : FinTM2) (ok : Bool) (s4 : List Bool) :
    (k : GuardK tm) → List (GuardΓ tm k)
  | .inl _ => []
  | .inr 0 => []
  | .inr 1 => []
  | .inr 2 => []
  | .inr 3 => []
  | .inr 4 => if ok then s4 else []

private lemma guard_cleanup_reaches (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (C₀ stepFactor : ℕ)
    (ok : Bool) (stk : ∀ k : tm.K, List (tm.Γ k))
    (s0 : List (tm.Γ tm.k₀ ⊕ Unit)) (s1 : List (tm.Γ tm.k₀))
    (s2 : List Unit) (s3 s4 : List Bool) {B : ℕ}
    (hB : (guardCfg tm tm.stepPushBound (some (cleanupLbl tm (if ok then 0 else 1) 0))
      none tm.initialState ok ⟨0, by omega⟩ stk s0 s1 s2 s3 s4).totalSpace ≤ B)
    (hB1 : 1 ≤ B) :
    ReachesInSpace (guardProg tm x₀ decOut C₀ stepFactor)
      (guardCfg tm tm.stepPushBound (some (cleanupLbl tm (if ok then 0 else 1) 0))
        none tm.initialState ok ⟨0, by omega⟩ stk s0 s1 s2 s3 s4)
      (guardCfg tm tm.stepPushBound none (some tm.main) tm.initialState false ⟨0, by omega⟩
        (fun _ ↦ []) [] [] [] [] (if ok then s4 else [false])) B := by
  let P := tm.stepPushBound; let GK := Fintype.card (GuardK tm)
  let eqGK : Fin GK ≃ GuardK tm := (Fintype.equivFin (GuardK tm)).symm
  let prog := guardProg tm x₀ decOut C₀ stepFactor; let bTag : Fin 2 := if ok then 0 else 1
  have hloop : ∀ (rem i : ℕ) (hrem : i + rem = GK)
      (cur : ∀ k : GuardK tm, List (GuardΓ tm k)),
      (∑ k, (cur k).length) ≤ B →
      (∀ j : Fin GK, j.val < i → cur (eqGK j) = cleanupTarget tm ok s4 (eqGK j)) →
      (ok = true → cur (.inr 4) = s4) →
      ReachesInSpace prog
        ⟨some (cleanupLbl tm bTag i), (none, tm.initialState, ok, ⟨0, by omega⟩, none), cur⟩
        (guardCfg tm P none (some tm.main) tm.initialState false ⟨0, by omega⟩
          (fun _ ↦ []) [] [] [] [] (if ok then s4 else [false])) B := by
    intro rem; induction rem with
    | zero =>
      intro i hrem cur hsp hinv _
      have hlbl : cleanupLbl tm bTag i = .inr (.inl 8) := by
        dsimp only [cleanupLbl]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      have hcur : ∀ k : GuardK tm, cur k = cleanupTarget tm ok s4 k := fun k ↦ by
        have hj := hinv (eqGK.symm k) (by have := (eqGK.symm k).isLt; omega)
        rw [Equiv.apply_symm_apply] at hj; exact hj
      have hsp8 : (⟨some (.inr (.inl 8)), (none, tm.initialState, ok, ⟨0, by omega⟩, none),
          cur⟩ : TM2.Cfg (GuardΓ tm) (GuardΛ tm) (Guardσ tm P)).totalSpace ≤ B := by
        rw [TM2.Cfg.totalSpace_def]; exact hsp
      rw [hlbl]; cases ok with
      | true =>
        have hsp_end : (guardCfg tm P none (some tm.main) tm.initialState false ⟨0, by omega⟩
            (fun _ ↦ []) [] [] [] [] s4).totalSpace ≤ B := by
          rw [totalSpace_guardCfg]
          rw [TM2.Cfg.totalSpace_def, Fintype.sum_sum_type, Fin.sum_univ_five] at hsp8
          simp only [hcur, cleanupTarget, List.length_nil, Finset.sum_const_zero, zero_add,
            ↓reduceIte] at hsp8 ⊢
          omega
        refine ReachesInSpace.step1 hsp8 hsp_end ?_
        change some (TM2.stepAux (prog (.inr (.inl 8))) _ _) = _
        dsimp only [prog, guardProg]; simp only [TM2.stepAux, ite_true]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with k | r
          · simp [guardCfg, hcur, cleanupTarget]
          · fin_cases r <;> simp [guardCfg, hcur, cleanupTarget])
      | false =>
        refine ReachesInSpace.step1 hsp8 (by simpa [totalSpace_guardCfg] using hB1) ?_
        change some (TM2.stepAux (prog (.inr (.inl 8))) _ _) = _
        dsimp only [prog, guardProg]; simp only [TM2.stepAux, Bool.false_eq_true, ite_false]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with k | r
          · simp [guardCfg, hcur, cleanupTarget]
          · fin_cases r <;> simp [guardCfg, hcur, cleanupTarget])
    | succ rem ih =>
      intro i hrem cur hsp hinv hs4
      have hi : i < GK := by omega
      have hlbl : cleanupLbl tm bTag i = .inr (.inr (bTag, ⟨i, hi⟩)) := by
        dsimp only [cleanupLbl]; rw [dite_eq_left_of_eq_true (eq_true hi)]
      rw [hlbl]; let idx : Fin GK := ⟨i, hi⟩
      have hsp_cur : (⟨some (.inr (.inr (bTag, idx))),
          (none, tm.initialState, ok, ⟨0, by omega⟩, none),
          cur⟩ : TM2.Cfg (GuardΓ tm) (GuardΛ tm) (Guardσ tm P)).totalSpace ≤ B := by
        rw [TM2.Cfg.totalSpace_def]; exact hsp
      by_cases hok4 : bTag = 0 ∧ eqGK idx = .inr 4
      · have hok : ok = true := by cases ok <;> simp [bTag] at hok4 ⊢
        refine ReachesInSpace.step hsp_cur ?_
          (ih (i + 1) (by omega) cur hsp (fun j hj ↦ ?_) hs4)
        · have h4 : bTag = 0 ∧ (Fintype.equivFin (GuardK tm)).symm idx = .inr 4 := hok4
          change some (TM2.stepAux (prog (.inr (.inr (bTag, idx)))) _ _) = _
          dsimp only [prog, guardProg, P, GK]
          simp only [h4]; rfl
        · by_cases hji : j = idx
          · subst hji; rw [hok4.2]; simp [cleanupTarget, hok, hs4 hok]
          · apply hinv j; have : j.val ≠ i := fun h ↦ hji (Fin.ext h); omega
      · have h4 : ¬(bTag = 0 ∧ (Fintype.equivFin (GuardK tm)).symm idx = .inr 4) := hok4
        have hc := reachesInSpace_clearOne tm P prog (eqGK idx) (.inr (.inr (bTag, idx)))
          (cleanupLbl tm bTag (i + 1)) none tm.initialState ok
          (by dsimp only [prog, guardProg, P, GK]; simp only [h4, ↓reduceIte]; rfl) cur hsp
        have hsp' : (∑ k, (Function.update cur (eqGK idx) [] k).length) ≤ B := by
          have h1 := sum_length_update cur (eqGK idx) []
          simp only [List.length_nil] at h1; omega
        refine hc.trans (ih (i + 1) (by omega) _ hsp' (fun j hj ↦ ?_) (fun hok ↦ ?_))
        · by_cases hji : j = idx
          · subst hji; rw [Function.update_self]
            rcases hgk : eqGK idx with k | r
            · rfl
            · fin_cases r
              · rfl
              · rfl
              · rfl
              · rfl
              · have hokf : ok = false := by
                  cases ok with | false => rfl | true => exact absurd ⟨rfl, hgk⟩ hok4
                simp [cleanupTarget, hokf]
          · rw [Function.update_of_ne (fun h ↦ hji (eqGK.injective h))]
            apply hinv j; have : j.val ≠ i := fun h ↦ hji (Fin.ext h); omega
        · have hne4 : (.inr 4 : GuardK tm) ≠ eqGK idx := fun h ↦
            hok4 ⟨by simp [bTag, hok], h.symm⟩
          rw [Function.update_of_ne hne4]; exact hs4 hok
  have hB_sum : (∑ k : GuardK tm, ((guardCfg tm P (some (cleanupLbl tm bTag 0))
      none tm.initialState ok ⟨0, by omega⟩ stk s0 s1 s2 s3 s4).stk k).length) ≤ B := by
    rw [← TM2.Cfg.totalSpace_def]; exact hB
  exact hloop GK 0 (by omega) _ hB_sum (fun j hj ↦ by omega) (fun _ ↦ rfl)

private lemma guard_init_reaches (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (C₀ stepFactor : ℕ)
    (u : List (tm.Γ tm.k₀)) (S : ℕ) {B : ℕ}
    (hB : u.length + (1 + stepFactor) * S + C₀ + 1 ≤ B) :
    let P := tm.stepPushBound; let len := C₀ + stepFactor * S + 1
    ReachesInSpace (guardProg tm x₀ decOut C₀ stepFactor)
      (guardCfg tm P (some (.inr (.inl 0))) (some tm.main) tm.initialState false ⟨0, by omega⟩
        (fun _ ↦ []) (u.map Sum.inl ++ List.replicate S (Sum.inr ())) [] [] [] [])
      (if u.length ≤ S then
        guardCfg tm P (some (.inr (.inl 2))) (some tm.main) tm.initialState false ⟨0, by omega⟩
          (fun k ↦ if h : k = tm.k₀ then h ▸ u else []) [] [] (List.replicate (S - u.length) ())
          (bitsOfNat len (2 ^ len - 1)) []
      else
        guardCfg tm P none (some tm.main) tm.initialState false ⟨0, by omega⟩
          (fun _ ↦ []) [] [] [] [] [false]) B := by
  let P := tm.stepPushBound; let len := C₀ + stepFactor * S + 1
  let prog := guardProg tm x₀ decOut C₀ stepFactor
  let emptyStk : ∀ k : tm.K, List (tm.Γ k) := fun _ ↦ []
  have hSF : (1 + stepFactor) * S = S + stepFactor * S := by ring
  have h1 : ∀ (us acc : List (tm.Γ tm.k₀)), us.length + acc.length = u.length →
      ReachesInSpace prog
        (guardCfg tm P (some (.inr (.inl 0))) (some tm.main) tm.initialState false ⟨0, by omega⟩
          emptyStk (us.map Sum.inl ++ List.replicate S (Sum.inr ())) acc [] [] [])
        (guardCfg tm P (some (.inr (.inl 0))) (some tm.main) tm.initialState false ⟨0, by omega⟩
          emptyStk (List.replicate S (Sum.inr ())) (us.reverse ++ acc) [] [] []) B := by
    intro us; induction us with
    | nil =>
      intro acc _
      exact ReachesInSpace.refl (by simp [totalSpace_guardCfg, emptyStk]; omega)
    | cons x xs ih =>
      intro acc hlen; simp only [List.length_cons] at hlen
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      refine ReachesInSpace.step (by simp [totalSpace_guardCfg, emptyStk]; omega) ?_
        (ih (x :: acc) (by simp only [List.length_cons]; omega))
      change some (TM2.stepAux (prog (.inr (.inl 0))) _ _) = _
      dsimp only [prog, guardProg]
      simp only [TM2.stepAux, guardCfg, List.map_cons, List.cons_append, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons]
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with k | i <;> [rfl; (fin_cases i <;> rfl)])
  have h2 : ∀ (rem b2 : ℕ), rem + b2 = S →
      ReachesInSpace prog
        (guardCfg tm P (some (.inr (.inl 0))) (some tm.main) tm.initialState false ⟨0, by omega⟩
          emptyStk (List.replicate rem (Sum.inr ())) u.reverse
          (List.replicate b2 ()) (List.replicate (stepFactor * b2) true) [])
        (guardCfg tm P (some (.inr (.inl 1))) (some tm.main) tm.initialState false ⟨0, by omega⟩
          emptyStk [] u.reverse (List.replicate S ()) (bitsOfNat len (2 ^ len - 1)) []) B := by
    intro rem; induction rem with
    | zero =>
      intro b2 hb2; subst hb2; simp only [Nat.zero_add] at hB hSF
      refine ReachesInSpace.step1 (by simp [totalSpace_guardCfg, emptyStk]; omega)
        (by simp [totalSpace_guardCfg, emptyStk, len, bitsOfNat_two_pow_sub_one]; omega) ?_
      change some (TM2.stepAux (prog (.inr (.inl 0))) _ _) = _
      dsimp only [prog, guardProg]
      simp only [TM2.stepAux, guardCfg, List.replicate_zero, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      rw [stepAux_pushNStmt]; simp only [TM2.stepAux]
      refine congrArg some (cfg_ext rfl rfl fun j ↦ ?_)
      rcases j with k | i <;> [rfl; (fin_cases i <;>
        simp [bitsOfNat_two_pow_sub_one, len, Nat.add_right_comm])]
    | succ rem ih =>
      intro b2 hb2
      have hsp : (guardCfg tm P (some (.inr (.inl 0))) (some tm.main) tm.initialState false
          ⟨0, by omega⟩ emptyStk (List.replicate (rem + 1) (Sum.inr ())) u.reverse
          (List.replicate b2 ()) (List.replicate (stepFactor * b2) true) []).totalSpace ≤ B := by
        simp only [totalSpace_guardCfg, emptyStk, Finset.sum_const_zero, List.length_replicate,
          List.length_reverse, List.length_nil]
        have : stepFactor * b2 ≤ stepFactor * (rem + 1 + b2) := Nat.mul_le_mul_left _ (by omega)
        have hS : u.length + (rem + 1 + b2) + stepFactor * (rem + 1 + b2) =
            u.length + (1 + stepFactor) * S := by rw [← hb2]; ring
        omega
      have hrec := ih (b2 + 1) (by omega)
      rw [show stepFactor * (b2 + 1) = stepFactor + stepFactor * b2 by ring] at hrec
      refine ReachesInSpace.step hsp ?_ hrec
      change some (TM2.stepAux (prog (.inr (.inl 0))) _ _) = _
      dsimp only [prog, guardProg]; simp only [TM2.stepAux, guardCfg, List.replicate_succ,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
      rw [stepAux_pushNStmt]; simp only [TM2.stepAux]
      refine congrArg some (cfg_ext rfl rfl fun j ↦ ?_)
      rcases j with k | i <;> [rfl; (fin_cases i <;> simp)]
  have h12 := (h1 u [] (by simp)).trans (by simpa using h2 S 0 (by omega))
  have hsum : ∀ acc : List (tm.Γ tm.k₀),
      (∑ k : tm.K, (if h : k = tm.k₀ then h ▸ acc else []).length) = acc.length := fun acc ↦ by
    rw [Finset.sum_eq_single tm.k₀]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrest : ∀ (xs acc : List (tm.Γ tm.k₀)) (b2 : ℕ), xs.length + acc.length = u.length →
      b2 ≤ S →
      ReachesInSpace prog
        (guardCfg tm P (some (.inr (.inl 1))) (some tm.main) tm.initialState false ⟨0, by omega⟩
          (fun k ↦ if h : k = tm.k₀ then h ▸ acc else []) [] xs (List.replicate b2 ())
          (bitsOfNat len (2 ^ len - 1)) [])
        (if xs.length ≤ b2 then
          guardCfg tm P (some (.inr (.inl 2))) (some tm.main) tm.initialState false ⟨0, by omega⟩
            (fun k ↦ if h : k = tm.k₀ then h ▸ (xs.reverse ++ acc) else []) [] []
            (List.replicate (b2 - xs.length) ()) (bitsOfNat len (2 ^ len - 1)) []
        else
          guardCfg tm P none (some tm.main) tm.initialState false ⟨0, by omega⟩
            emptyStk [] [] [] [] [false]) B := by
    intro xs; induction xs with
    | nil =>
      intro acc b2 hlen hb2; simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.reverse_nil,
        List.nil_append, Nat.sub_zero]
      refine ReachesInSpace.step1
        (by simp only [totalSpace_guardCfg, hsum, bitsOfNat_two_pow_sub_one, len,
          List.length_nil, List.length_replicate] at hlen ⊢; omega)
        (by simp only [totalSpace_guardCfg, hsum, bitsOfNat_two_pow_sub_one, len,
          List.length_nil, List.length_replicate] at hlen ⊢; omega) ?_
      change some (TM2.stepAux (prog (.inr (.inl 1))) _ _) = _
      dsimp only [prog, guardProg]
      simp only [TM2.stepAux, guardCfg, List.head?_nil, Option.map_none, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with k | i <;> [rfl; (fin_cases i <;> rfl)])
    | cons x xs ih =>
      intro acc b2 hlen hb2; simp only [List.length_cons] at hlen
      have hsp : (guardCfg tm P (some (.inr (.inl 1))) (some tm.main) tm.initialState false
          ⟨0, by omega⟩ (fun k ↦ if h : k = tm.k₀ then h ▸ acc else []) [] (x :: xs)
          (List.replicate b2 ()) (bitsOfNat len (2 ^ len - 1)) []).totalSpace ≤ B := by
        simp only [totalSpace_guardCfg, bitsOfNat_two_pow_sub_one, len, List.length_replicate,
          List.length_nil, List.length_cons, hsum]; omega
      cases b2 with
      | zero =>
        simp only [List.length_cons, List.replicate_zero,
          Nat.not_add_one_le_zero, ↓reduceIte] at hsp ⊢
        refine ReachesInSpace.step hsp ?_
          (guard_cleanup_reaches tm x₀ decOut C₀ stepFactor false
            (fun k ↦ if h : k = tm.k₀ then h ▸ acc else []) [] xs []
            (bitsOfNat len (2 ^ len - 1)) []
            (by simp only [totalSpace_guardCfg, hsum, bitsOfNat_two_pow_sub_one, len,
              List.length_nil, List.length_replicate] at hsp ⊢; omega) (by omega))
        change some (TM2.stepAux (prog (.inr (.inl 1))) _ _) = _
        dsimp only [prog, guardProg]
        simp only [TM2.stepAux, guardCfg, List.head?_cons, Option.map_some,
          Option.isSome_some, Bool.cond_true, List.tail_cons]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with k | i <;> [rfl; (fin_cases i <;> rfl)])
      | succ b2' =>
        simp only [List.length_cons, Nat.succ_le_succ_iff, Nat.succ_sub_succ, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        refine ReachesInSpace.step hsp ?_
          (ih (x :: acc) b2' (by simp only [List.length_cons]; omega) (by omega))
        change some (TM2.stepAux (prog (.inr (.inl 1))) _ _) = _
        dsimp only [prog, guardProg]
        simp only [TM2.stepAux, guardCfg, List.replicate_succ, List.head?_cons, Option.map_some,
          Option.isSome_some, Bool.cond_true, List.tail_cons]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with k | i
          · by_cases hk : k = tm.k₀
            · subst hk; simp
            · simp [hk]
          · fin_cases i <;> rfl)
  have h12' : ReachesInSpace prog
      (guardCfg tm P (some (.inr (.inl 0))) (some tm.main) tm.initialState false ⟨0, by omega⟩
        emptyStk (u.map Sum.inl ++ List.replicate S (Sum.inr ())) [] [] [] [])
      (guardCfg tm P (some (.inr (.inl 1))) (some tm.main) tm.initialState false ⟨0, by omega⟩
        (fun k ↦ if h : k = tm.k₀ then h ▸ [] else []) [] u.reverse
        (List.replicate S ()) (bitsOfNat len (2 ^ len - 1)) []) B :=
    reachesInSpace_congr_right h12 (cfg_ext rfl rfl fun j ↦ by
      rcases j with k | i
      · by_cases hk : k = tm.k₀
        · subst hk; simp [guardCfg, emptyStk]
        · simp [guardCfg, emptyStk, hk]
      · fin_cases i <;> rfl)
  have hrest' := hrest u.reverse [] S (by simp) le_rfl
  rw [List.length_reverse] at hrest'
  dsimp only [len] at hrest' ⊢
  by_cases hu : u.length ≤ S
  · simp only [hu, ↓reduceIte] at hrest' ⊢
    refine reachesInSpace_congr_right (h12'.trans hrest') (cfg_ext rfl rfl fun j ↦ ?_)
    rcases j with k | i
    · by_cases hk : k = tm.k₀
      · subst hk; simp [guardCfg]
      · simp [guardCfg, hk]
    · fin_cases i <;> rfl
  · simp only [hu, ↓reduceIte] at hrest' ⊢
    exact h12'.trans hrest'

private lemma guard_decCounter_zero (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (C₀ stepFactor : ℕ)
    (curL : Option tm.Λ) (curV : tm.σ) (stk : ∀ k : tm.K, List (tm.Γ k))
    (s2 : List Unit) (len : ℕ) (s4 : List Bool) {B : ℕ}
    (hB : (guardCfg tm tm.stepPushBound (some (.inr (.inl 2))) curL curV false ⟨0, by omega⟩
      stk [] [] s2 (bitsOfNat len 0) s4).totalSpace ≤ B)
    (hB1 : 1 ≤ B) :
    ReachesInSpace (guardProg tm x₀ decOut C₀ stepFactor)
      (guardCfg tm tm.stepPushBound (some (.inr (.inl 2))) curL curV false ⟨0, by omega⟩
        stk [] [] s2 (bitsOfNat len 0) s4)
      (guardCfg tm tm.stepPushBound none (some tm.main) tm.initialState false ⟨0, by omega⟩
        (fun _ ↦ []) [] [] [] [] [false]) B := by
  let P := tm.stepPushBound; let prog := guardProg tm x₀ decOut C₀ stepFactor
  induction len generalizing s4 with
  | zero =>
    refine ReachesInSpace.step hB ?_
      (guard_cleanup_reaches tm x₀ decOut C₀ stepFactor false stk [] [] s2 [] s4
        (by simp [totalSpace_guardCfg] at hB ⊢; omega) hB1)
    change some (TM2.stepAux (prog (.inr (.inl 2))) _ _) = _
    dsimp only [prog, guardProg]
    simp only [TM2.stepAux, guardCfg, bitsOfNat, List.range_zero, List.map_nil, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil]
    exact congrArg some (cfg_ext rfl rfl fun j ↦ by
      rcases j with k | i <;> [rfl; (fin_cases i <;> rfl)])
  | succ len ih =>
    have hsp' : (guardCfg tm P (some (.inr (.inl 2))) curL curV false ⟨0, by omega⟩
        stk [] [] s2 (bitsOfNat len 0) (true :: s4)).totalSpace ≤ B := by
      simp [totalSpace_guardCfg, bitsOfNat_zero] at hB ⊢; omega
    refine ReachesInSpace.step hB ?_ (ih (true :: s4) hsp')
    change some (TM2.stepAux (prog (.inr (.inl 2))) _ _) = _
    dsimp only [prog, guardProg]; rw [bitsOfNat_zero, List.replicate_succ]
    simp only [TM2.stepAux, guardCfg, List.head?_cons, Option.isSome_some, Bool.cond_true,
      List.tail_cons]
    exact congrArg some (cfg_ext rfl rfl fun j ↦ by
      rcases j with k | i <;> [rfl; (fin_cases i <;> simp [bitsOfNat_zero])])

private lemma guard_decCounter_succ (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (C₀ stepFactor : ℕ)
    (curL : Option tm.Λ) (curV : tm.σ) (stk : ∀ k : tm.K, List (tm.Γ k))
    (s2 : List Unit) (len m : ℕ) (revPref : List Bool) (hm : m + 1 < 2 ^ len) {B : ℕ}
    (hB : (guardCfg tm tm.stepPushBound (some (.inr (.inl 2))) curL curV false ⟨0, by omega⟩
      stk [] [] s2 (bitsOfNat len (m + 1)) revPref).totalSpace ≤ B) :
    ReachesInSpace (guardProg tm x₀ decOut C₀ stepFactor)
      (guardCfg tm tm.stepPushBound (some (.inr (.inl 2))) curL curV false ⟨0, by omega⟩
        stk [] [] s2 (bitsOfNat len (m + 1)) revPref)
      (guardCfg tm tm.stepPushBound
        (some (Option.elim curL (.inr (.inl 5)) Sum.inl))
        curL curV false ⟨0, by omega⟩ stk [] [] s2 (revPref.reverse ++ bitsOfNat len m) []) B := by
  let P := tm.stepPushBound; let prog := guardProg tm x₀ decOut C₀ stepFactor
  induction len generalizing m revPref with
  | zero => simp at hm
  | succ len ih =>
    rw [bitsOfNat_succ_len] at hB
    rw [bitsOfNat_succ_len, bitsOfNat_succ_len]
    have hbeq1 : (1 == 1) = true := rfl
    have hbeq0 : (0 == 1) = false := rfl
    by_cases hmod : (m + 1) % 2 = 1
    · have hm0 : m % 2 = 0 := by omega
      have hdiv : m / 2 = (m + 1) / 2 := by omega
      rw [hmod, hbeq1] at hB ⊢
      rw [hm0, hdiv, hbeq0]
      have hsp3 : (guardCfg tm P (some (.inr (.inl 3))) curL curV false ⟨0, by omega⟩
          stk [] [] s2 (bitsOfNat len ((m + 1) / 2)) (false :: revPref)).totalSpace ≤ B := by
        simp [totalSpace_guardCfg, bitsOfNat] at hB ⊢; omega
      have hmov := reachesInSpace_move tm P prog (.inr 4) (.inr 3) (fun h ↦ by cases h) Sum.inr
        (fun | .inr b => b | .inl _ => false) id (fun _ ↦ rfl) (.inr (.inl 3))
        (fun s ↦ (s.1, s.2.1, false, ⟨0, by omega⟩, none))
        (fun s ↦ match s.1 with | some l => .inl l | none => .inr (.inl 5))
        curL curV curL curV false rfl rfl
        (guardCfg tm P (some (.inr (.inl 3))) curL curV false ⟨0, by omega⟩
          stk [] [] s2 (bitsOfNat len ((m + 1) / 2)) (false :: revPref)).stk
        (B := B) (by rw [← TM2.Cfg.totalSpace_def]; exact hsp3)
      have hmov_stk : Function.update (Function.update
          (guardCfg tm P (some (.inr (.inl 3))) curL curV false ⟨0, by omega⟩
            stk [] [] s2 (bitsOfNat len ((m + 1) / 2)) (false :: revPref)).stk
          (.inr 4) []) (.inr 3)
          (((guardCfg tm P (some (.inr (.inl 3))) curL curV false ⟨0, by omega⟩
              stk [] [] s2 (bitsOfNat len ((m + 1) / 2)) (false :: revPref)).stk
            (.inr 4)).reverse.map id ++
            (guardCfg tm P (some (.inr (.inl 3))) curL curV false ⟨0, by omega⟩
              stk [] [] s2 (bitsOfNat len ((m + 1) / 2)) (false :: revPref)).stk (.inr 3)) =
          (guardCfg tm P (some (Option.elim curL (.inr (.inl 5)) Sum.inl))
            curL curV false ⟨0, by omega⟩ stk [] [] s2
            (revPref.reverse ++ false :: bitsOfNat len ((m + 1) / 2)) []).stk := by
        funext j; rcases j with k | i
        · rfl
        · fin_cases i <;> simp [guardCfg]
      have hlbl_eq : (match curL with
          | some l => (Sum.inl l : GuardΛ tm) | none => .inr (.inl 5)) =
          (Option.elim curL (.inr (.inl 5)) Sum.inl : GuardΛ tm) := by cases curL <;> rfl
      rw [hmov_stk, hlbl_eq] at hmov
      refine ReachesInSpace.step hB ?_ hmov
      change some (TM2.stepAux (prog (.inr (.inl 2))) _ _) = _
      dsimp only [prog, guardProg]
      simp only [TM2.stepAux, guardCfg, List.head?_cons,
        Option.isSome_some, Bool.cond_true, decide_true, List.tail_cons]
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with k | i <;> [rfl; (fin_cases i <;> rfl)])
    · have hmod0 : (m + 1) % 2 = 0 := by omega
      have hm1 : m % 2 = 1 := by omega
      obtain ⟨m', hm'⟩ : ∃ m', (m + 1) / 2 = m' + 1 ∧ m / 2 = m' := ⟨m / 2, by omega, rfl⟩
      have hm'_lt : m' + 1 < 2 ^ len := by rw [pow_succ'] at hm; omega
      rw [hmod0, hm'.1, hbeq0] at hB ⊢
      rw [hm1, hm'.2, hbeq1]
      have hsp' : (guardCfg tm P (some (.inr (.inl 2))) curL curV false ⟨0, by omega⟩
          stk [] [] s2 (bitsOfNat len (m' + 1)) (true :: revPref)).totalSpace ≤ B := by
        simp [totalSpace_guardCfg, bitsOfNat] at hB ⊢; omega
      have hrec := ih m' (true :: revPref) hm'_lt hsp'
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hrec
      refine ReachesInSpace.step hB ?_ hrec
      change some (TM2.stepAux (prog (.inr (.inl 2))) _ _) = _
      dsimp only [prog, guardProg]
      simp only [TM2.stepAux, guardCfg, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons]
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with k | i <;> [rfl; (fin_cases i <;> rfl)])

private lemma guard_checkBudget (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (C₀ stepFactor : ℕ)
    (curL : Option tm.Λ) (curV : tm.σ) (stk : ∀ k : tm.K, List (tm.Γ k))
    (k : ℕ) (hk : k ≤ tm.stepPushBound) (b : ℕ) (s3 : List Bool) {B : ℕ}
    (hB : (guardCfg tm tm.stepPushBound (some (.inr (.inl 4))) curL curV false ⟨k, by omega⟩
      stk [] [] (List.replicate b ()) s3 []).totalSpace ≤ B)
    (hB1 : 1 ≤ B) :
    ReachesInSpace (guardProg tm x₀ decOut C₀ stepFactor)
      (guardCfg tm tm.stepPushBound (some (.inr (.inl 4))) curL curV false ⟨k, by omega⟩
        stk [] [] (List.replicate b ()) s3 [])
      (if k ≤ b then
        guardCfg tm tm.stepPushBound
          (some (if curL.isSome then .inr (.inl 2) else .inr (.inl 5)))
          curL curV false ⟨0, by omega⟩ stk [] [] (List.replicate (b - k) ()) s3 []
      else
        guardCfg tm tm.stepPushBound none (some tm.main) tm.initialState false ⟨0, by omega⟩
          (fun _ ↦ []) [] [] [] [] [false]) B := by
  let P := tm.stepPushBound; let prog := guardProg tm x₀ decOut C₀ stepFactor
  induction k generalizing b with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    refine ReachesInSpace.step1 hB (by simpa [totalSpace_guardCfg] using hB) ?_
    change some (TM2.stepAux (prog (.inr (.inl 4))) _ _) = _
    dsimp only [prog, guardProg]
    cases curL <;> simp only [TM2.stepAux, guardCfg, lt_irrefl, decide_false, Bool.cond_false,
      Option.isSome_none, Option.isSome_some, Bool.cond_true] <;>
      exact congrArg some (cfg_ext rfl rfl fun _ ↦ rfl)
  | succ k ih =>
    cases b with
    | zero =>
      simp only [List.replicate_zero, Nat.not_add_one_le_zero, ↓reduceIte]
      refine ReachesInSpace.step hB ?_
        (guard_cleanup_reaches tm x₀ decOut C₀ stepFactor false stk [] [] [] s3 []
          (by simp [totalSpace_guardCfg] at hB ⊢; omega) hB1)
      change some (TM2.stepAux (prog (.inr (.inl 4))) _ _) = _
      dsimp only [prog, guardProg]
      simp only [TM2.stepAux, guardCfg, Nat.zero_lt_succ, decide_true, Bool.cond_true,
        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with k' | i <;> [rfl; (fin_cases i <;> rfl)])
    | succ b' =>
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ]
      have hsp' : (guardCfg tm P (some (.inr (.inl 4))) curL curV false ⟨k, by omega⟩
          stk [] [] (List.replicate b' ()) s3 []).totalSpace ≤ B := by
        simp [totalSpace_guardCfg] at hB ⊢; omega
      refine ReachesInSpace.step hB ?_ (ih (by omega) b' hsp')
      change some (TM2.stepAux (prog (.inr (.inl 4))) _ _) = _
      dsimp only [prog, guardProg]
      simp only [TM2.stepAux, guardCfg, Nat.zero_lt_succ, decide_true, Bool.cond_true,
        List.replicate_succ, List.head?_cons, Option.isSome_some, List.tail_cons,
        Nat.succ_sub_one]
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with k' | i <;> [rfl; (fin_cases i <;> rfl)])

private lemma guard_emit_reaches (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (C₀ stepFactor : ℕ)
    (curV : tm.σ) (stk : ∀ k : tm.K, List (tm.Γ k))
    (s2 : List Unit) (s3 : List Bool) {B : ℕ}
    (hB : (guardCfg tm tm.stepPushBound (some (.inr (.inl 5))) none curV false ⟨0, by omega⟩
      stk [] [] s2 s3 []).totalSpace ≤ B)
    (hB1 : 1 ≤ B) :
    ReachesInSpace (guardProg tm x₀ decOut C₀ stepFactor)
      (guardCfg tm tm.stepPushBound (some (.inr (.inl 5))) none curV false ⟨0, by omega⟩
        stk [] [] s2 s3 [])
      (guardCfg tm tm.stepPushBound none (some tm.main) tm.initialState false ⟨0, by omega⟩
        (fun _ ↦ []) [] [] [] [] ((stk tm.k₁).map decOut)) B := by
  let P := tm.stepPushBound; let prog := guardProg tm x₀ decOut C₀ stepFactor
  have hc5 := reachesInSpace_clearOne tm P prog (.inr 3) (.inr (.inl 5)) (.inr (.inl 6))
    none curV false rfl
    (guardCfg tm P (some (.inr (.inl 5))) none curV false ⟨0, by omega⟩ stk [] [] s2 s3 []).stk
    (B := B) (by rw [← TM2.Cfg.totalSpace_def]; exact hB)
  have hc5_eq : TM2.Cfg.mk (some (.inr (.inl 6))) (none, curV, false, ⟨0, by omega⟩, none)
      (Function.update (guardCfg tm P (some (.inr (.inl 5))) none curV false ⟨0, by omega⟩
        stk [] [] s2 s3 []).stk (.inr 3) []) =
      guardCfg tm P (some (.inr (.inl 6))) none curV false ⟨0, by omega⟩ stk [] [] s2 [] [] :=
    cfg_ext rfl rfl fun j ↦ by
      rcases j with k | i
      · rfl
      · fin_cases i <;> rfl
  rw [hc5_eq] at hc5
  have hsp6 : (guardCfg tm P (some (.inr (.inl 6))) none curV false ⟨0, by omega⟩
      stk [] [] s2 [] []).totalSpace ≤ B := by simp [totalSpace_guardCfg] at hB ⊢; omega
  have hm6 := reachesInSpace_move tm P prog (.inl tm.k₁) (.inr 3) (by simp)
    (fun y ↦ .inr (decOut y)) (fun | .inr b => b | .inl _ => false) decOut (fun _ ↦ rfl)
    (.inr (.inl 6)) (fun s ↦ (s.1, s.2.1, false, ⟨0, by omega⟩, none)) (fun _ ↦ .inr (.inl 7))
    none curV none curV false rfl rfl
    (guardCfg tm P (some (.inr (.inl 6))) none curV false ⟨0, by omega⟩ stk [] [] s2 [] []).stk
    (B := B) (by rw [← TM2.Cfg.totalSpace_def]; exact hsp6)
  have hm6_stk : Function.update (Function.update
      (guardCfg tm P (some (.inr (.inl 6))) none curV false ⟨0, by omega⟩ stk [] [] s2 [] []).stk
      (.inl tm.k₁) []) (.inr 3)
      (((guardCfg tm P (some (.inr (.inl 6))) none curV false ⟨0, by omega⟩ stk [] [] s2 [] []).stk
        (.inl tm.k₁)).reverse.map decOut ++
        (guardCfg tm P (some (.inr (.inl 6))) none curV false ⟨0, by omega⟩ stk [] [] s2 [] []).stk
          (.inr 3)) =
      (guardCfg tm P (some (.inr (.inl 7))) none curV false ⟨0, by omega⟩
        (Function.update stk tm.k₁ []) [] [] s2 ((stk tm.k₁).reverse.map decOut) []).stk := by
    funext j; rcases j with k | i
    · by_cases hk : k = tm.k₁
      · subst hk; simp [guardCfg]
      · simp [guardCfg, hk]
    · fin_cases i <;> simp [guardCfg]
  rw [hm6_stk] at hm6
  have hsp7 : (guardCfg tm P (some (.inr (.inl 7))) none curV false ⟨0, by omega⟩
      (Function.update stk tm.k₁ []) [] [] s2
      ((stk tm.k₁).reverse.map decOut) []).totalSpace ≤ B := by
    simp only [totalSpace_guardCfg, List.length_nil, List.length_map, List.length_reverse] at hsp6 ⊢
    have hle : (stk tm.k₁).length ≤ ∑ k, (stk k).length :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (stk j).length) (Finset.mem_univ tm.k₁)
    have := sum_length_update stk tm.k₁ []; simp only [List.length_nil] at this; omega
  have hm7 := reachesInSpace_move tm P prog (.inr 3) (.inr 4) (fun h ↦ by cases h) Sum.inr
    (fun | .inr b => b | .inl _ => false) id (fun _ ↦ rfl) (.inr (.inl 7))
    (fun _ ↦ (none, tm.initialState, true, ⟨0, by omega⟩, none))
    (fun _ ↦ cleanupLbl tm 0 0) none curV none tm.initialState true rfl rfl
    (guardCfg tm P (some (.inr (.inl 7))) none curV false ⟨0, by omega⟩
      (Function.update stk tm.k₁ []) [] [] s2 ((stk tm.k₁).reverse.map decOut) []).stk
    (B := B) (by rw [← TM2.Cfg.totalSpace_def]; exact hsp7)
  have hm7_stk : Function.update (Function.update
      (guardCfg tm P (some (.inr (.inl 7))) none curV false ⟨0, by omega⟩
        (Function.update stk tm.k₁ []) [] [] s2 ((stk tm.k₁).reverse.map decOut) []).stk
      (.inr 3) []) (.inr 4)
      (((guardCfg tm P (some (.inr (.inl 7))) none curV false ⟨0, by omega⟩
        (Function.update stk tm.k₁ []) [] [] s2 ((stk tm.k₁).reverse.map decOut) []).stk
        (.inr 3)).reverse.map id ++
        (guardCfg tm P (some (.inr (.inl 7))) none curV false ⟨0, by omega⟩
          (Function.update stk tm.k₁ []) [] [] s2 ((stk tm.k₁).reverse.map decOut) []).stk
          (.inr 4)) =
      (guardCfg tm P (some (cleanupLbl tm 0 0)) none tm.initialState true ⟨0, by omega⟩
        (Function.update stk tm.k₁ []) [] [] s2 [] ((stk tm.k₁).map decOut)).stk := by
    funext j; rcases j with k | i
    · rfl
    · fin_cases i <;> simp [guardCfg]
  rw [hm7_stk] at hm7
  have hcl := guard_cleanup_reaches tm x₀ decOut C₀ stepFactor true
    (Function.update stk tm.k₁ []) [] [] s2 [] ((stk tm.k₁).map decOut)
    (by
      simp only [totalSpace_guardCfg, List.length_nil, List.length_map,
        List.length_reverse] at hsp7 ⊢
      omega) hB1
  exact ((hc5.trans hm6).trans hm7).trans hcl

private def runBounded (tm : FinTM2) (S : ℕ) :
    ℕ → Option tm.Λ → tm.σ → (∀ k : tm.K, List (tm.Γ k)) → Option (List (tm.Γ tm.k₁))
  | _, none, _, stk => some (stk tm.k₁)
  | 0, some _, _, _ => none
  | n + 1, some l, v, stk =>
    let c := TM2.stepAux (tm.m l) v stk
    if (∑ k, (c.stk k).length) ≤ S then runBounded tm S n c.l c.var c.stk else none

private lemma runBounded_eq_of_steps (tm : FinTM2) (S : ℕ)
    (out : List (tm.Γ tm.k₁)) (steps : ℕ) :
    ∀ (m : ℕ) (curL : Option tm.Λ) (curV : tm.σ) (stk : ∀ k : tm.K, List (tm.Γ k)),
      steps < m →
      (flip bind (TM2.step tm.m))^[steps] (some ⟨curL, curV, stk⟩) = some (haltList tm out) →
      (∀ t ≤ steps, ∀ c, (flip bind (TM2.step tm.m))^[t] (some ⟨curL, curV, stk⟩) = some c →
        c.totalSpace ≤ S) →
      runBounded tm S m curL curV stk = some out := by
  induction steps with
  | zero =>
    intro m curL curV stk _ heval _
    obtain ⟨rfl, _, rfl⟩ : curL = none ∧ curV = tm.initialState ∧ stk = (haltList tm out).stk := by
      simpa [haltList, TM2.Cfg.mk.injEq] using (Option.some.inj heval)
    simp [runBounded, haltList]
  | succ s ih =>
    intro m curL curV stk hm heval hspace
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases curL with
    | none =>
      rw [Function.iterate_succ_apply,
        show flip bind (TM2.step tm.m) (some ⟨none, curV, stk⟩) = none from rfl,
        iterate_bind_none] at heval; cases heval
    | some l =>
      let c := TM2.stepAux (tm.m l) curV stk
      have hst : TM2.step tm.m ⟨some l, curV, stk⟩ = some c := rfl
      rw [iterate_bind_some_step _ s hst] at heval
      have hc_sp : (∑ k, (c.stk k).length) ≤ S := by
        simpa [TM2.Cfg.totalSpace_def] using hspace 1 (by omega) c hst
      dsimp only [c] at hc_sp
      simp only [runBounded, hc_sp, ↓reduceIte]
      exact ih m' c.l c.var c.stk (by omega) heval fun t ht c' hc' ↦
        hspace (t + 1) (by omega) c' (by rw [iterate_bind_some_step _ t hst]; exact hc')

private noncomputable def guardTM (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) : FinTM2 :=
  let C₀ := Fintype.card (Option tm.Λ) * Fintype.card tm.σ
  let stepFactor := (stepBoundBase tm + 2) ^ Fintype.card tm.K
  { K := GuardK tm, k₀ := .inr 0, k₁ := .inr 4, Γ := GuardΓ tm, Λ := GuardΛ tm,
    main := .inr (.inl 0), σ := Guardσ tm tm.stepPushBound,
    initialState := (some tm.main, tm.initialState, false, ⟨0, by omega⟩, none),
    m := guardProg tm x₀ decOut C₀ stepFactor }

private lemma guardCfg_eq_haltList (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (out : List Bool) :
    guardCfg tm tm.stepPushBound none (some tm.main) tm.initialState false ⟨0, by omega⟩
      (fun _ ↦ []) [] [] [] [] out = haltList (guardTM tm x₀ decOut) out :=
  cfg_ext rfl rfl fun j ↦ by rcases j with k | i <;> [rfl; (fin_cases i <;> rfl)]

private def guardOut (tm : FinTM2) (decOut : tm.Γ tm.k₁ → Bool) (S cnt : ℕ)
    (curL : Option tm.Λ) (curV : tm.σ) (stk : ∀ k : tm.K, List (tm.Γ k)) : List Bool :=
  if cnt = 0 then [false] else (runBounded tm S cnt curL curV stk).elim [false] (List.map decOut)

private lemma guardOut_succ (tm : FinTM2) (decOut : tm.Γ tm.k₁ → Bool) (S m : ℕ)
    (curL : Option tm.Λ) (curV : tm.σ) (stk : ∀ k : tm.K, List (tm.Γ k)) :
    guardOut tm decOut S (m + 1) curL curV stk =
      (runBounded tm S (m + 1) curL curV stk).elim [false] (List.map decOut) := rfl

private lemma guardOut_some (tm : FinTM2) (decOut : tm.Γ tm.k₁ → Bool) (S m : ℕ)
    (l : tm.Λ) (curV : tm.σ) (stk : ∀ k : tm.K, List (tm.Γ k)) :
    guardOut tm decOut S m (some l) curV stk =
      (runBounded tm S m (some l) curV stk).elim [false] (List.map decOut) := by
  cases m <;> rfl

private lemma guard_reaches_runBounded (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (u : List (tm.Γ tm.k₀)) (S : ℕ)
    (cnt : ℕ) (curL : Option tm.Λ) (curV : tm.σ) (stk : ∀ k : tm.K, List (tm.Γ k))
    (hS : (∑ k, (stk k).length) ≤ S)
    (hcnt : cnt < 2 ^ (Fintype.card (Option tm.Λ) * Fintype.card tm.σ +
      (stepBoundBase tm + 2) ^ Fintype.card tm.K * S + 1)) :
    ReachesInSpace (guardProg tm x₀ decOut
        (Fintype.card (Option tm.Λ) * Fintype.card tm.σ)
        ((stepBoundBase tm + 2) ^ Fintype.card tm.K))
      (guardCfg tm tm.stepPushBound (some (.inr (.inl 2))) curL curV false ⟨0, by omega⟩
        stk [] [] (List.replicate (S - ∑ k, (stk k).length) ())
        (bitsOfNat (Fintype.card (Option tm.Λ) * Fintype.card tm.σ +
          (stepBoundBase tm + 2) ^ Fintype.card tm.K * S + 1) cnt) [])
      (haltList (guardTM tm x₀ decOut) (guardOut tm decOut S cnt curL curV stk))
      (u.length + (2 + (stepBoundBase tm + 2) ^ Fintype.card tm.K) * S +
        tm.stepPushBound + Fintype.card (Option tm.Λ) * Fintype.card tm.σ + 1) := by
  let P := tm.stepPushBound; let C₀ := Fintype.card (Option tm.Λ) * Fintype.card tm.σ
  let stepFactor := (stepBoundBase tm + 2) ^ Fintype.card tm.K
  let len := C₀ + stepFactor * S + 1
  let B := u.length + (2 + stepFactor) * S + P + C₀ + 1
  let prog := guardProg tm x₀ decOut C₀ stepFactor
  have hSF : (2 + stepFactor) * S = S + S + stepFactor * S := by ring
  induction cnt generalizing curL curV stk with
  | zero =>
    exact reachesInSpace_congr_right
      (guard_decCounter_zero tm x₀ decOut C₀ stepFactor curL curV stk
        (List.replicate (S - ∑ k, (stk k).length) ()) len [] (B := B)
        (by simp [totalSpace_guardCfg, bitsOfNat_zero, len]; omega) (by omega))
      (guardCfg_eq_haltList tm x₀ decOut [false])
  | succ m ih =>
    have hdec := guard_decCounter_succ tm x₀ decOut C₀ stepFactor curL curV stk
      (List.replicate (S - ∑ k, (stk k).length) ()) len m [] hcnt (B := B)
      (by simp [totalSpace_guardCfg, bitsOfNat, len]; omega)
    simp only [List.reverse_nil, List.nil_append] at hdec
    cases curL with
    | none =>
      have hem := guard_emit_reaches tm x₀ decOut C₀ stepFactor curV stk
        (List.replicate (S - ∑ k, (stk k).length) ()) (bitsOfNat len m) (B := B)
        (by simp [totalSpace_guardCfg, bitsOfNat, len]; omega) (by omega)
      exact reachesInSpace_congr_right (hdec.trans hem)
        (guardCfg_eq_haltList tm x₀ decOut (List.map decOut (stk tm.k₁)))
    | some l =>
      let c := TM2.stepAux (tm.m l) curV stk
      have hpb : (tm.m l).pushBound ≤ P := tm.pushBound_le_stepPushBound l
      have hc_le : (∑ k, (c.stk k).length) ≤ (∑ k, (stk k).length) + P :=
        (sum_length_stepAux_le (tm.m l) curV stk).trans (by omega)
      have hstep_l : TM2.step prog (guardCfg tm P (some (.inl l)) (some l) curV false
          ⟨0, by omega⟩ stk [] [] (List.replicate (S - ∑ k, (stk k).length) ())
          (bitsOfNat len m) []) =
          some (guardCfg tm P (some (.inr (.inl 4))) c.l c.var false ⟨P, by omega⟩ c.stk [] []
            (List.replicate (S + P - ∑ k, (c.stk k).length) ()) (bitsOfNat len m) []) := by
        have hstep_eq : TM2.step prog (guardCfg tm P (some (.inl l)) (some l) curV false
            ⟨0, by omega⟩ stk [] [] (List.replicate (S - ∑ k, (stk k).length) ())
            (bitsOfNat len m) []) =
            some (TM2.stepAux (prog (.inl l)) (some l, curV, false, ⟨0, by omega⟩, none)
              (guardCfg tm P (some (.inl l)) (some l) curV false ⟨0, by omega⟩ stk [] []
                (List.replicate (S - ∑ k, (stk k).length) ()) (bitsOfNat len m) []).stk) := rfl
        rw [hstep_eq]
        have hprog_l : prog (.inl l) = pushNStmt (.inr 2) () P (liftGuardStmt tm P (tm.m l)) := rfl
        have hstk_inr2 : (guardCfg tm P (some (.inl l)) (some l) curV false ⟨0, by omega⟩ stk
            [] [] (List.replicate (S - ∑ k, (stk k).length) ()) (bitsOfNat len m) []).stk
            (.inr 2) = List.replicate (S - ∑ k, (stk k).length) () := rfl
        have hup : Function.update (guardCfg tm P (some (.inl l)) (some l) curV false
            ⟨0, by omega⟩ stk [] [] (List.replicate (S - ∑ k, (stk k).length) ())
            (bitsOfNat len m) []).stk (.inr 2)
            (List.replicate P () ++ List.replicate (S - ∑ k, (stk k).length) ()) =
            (guardCfg tm P (some (.inr (.inl 0))) (some l) curV false ⟨0, by omega⟩ stk [] []
              (List.replicate (P + (S - ∑ k, (stk k).length)) ()) (bitsOfNat len m) []).stk := by
          funext j; rcases j with k | i
          · rfl
          · fin_cases i <;> simp [guardCfg]
        rw [hprog_l, stepAux_pushNStmt, hstk_inr2, hup, stepAux_liftGuardStmt tm P (tm.m l)
          (some l) curV false ⟨0, by omega⟩ stk [] []
          (P + (S - ∑ k, (stk k).length)) (Nat.le_add_right_of_le hpb) (bitsOfNat len m) []]
        dsimp only
        have heq : P + (S - ∑ k, (stk k).length) + (∑ k, (stk k).length) -
            (∑ k, (c.stk k).length) = S + P - (∑ k, (c.stk k).length) := by omega
        rw [heq]
      have hsp_l : (guardCfg tm P (some (.inl l)) (some l) curV false ⟨0, by omega⟩ stk [] []
          (List.replicate (S - ∑ k, (stk k).length) ()) (bitsOfNat len m) []).totalSpace ≤ B := by
        simp [totalSpace_guardCfg, bitsOfNat, len]; omega
      have hsp_c : (guardCfg tm P (some (.inr (.inl 4))) c.l c.var false ⟨P, by omega⟩ c.stk
          [] [] (List.replicate (S + P - ∑ k, (c.stk k).length) ())
          (bitsOfNat len m) []).totalSpace ≤ B := by
        simp only [totalSpace_guardCfg, bitsOfNat, List.length_nil, List.length_replicate,
          List.length_map, List.length_range, len]; omega
      have hchk := guard_checkBudget tm x₀ decOut C₀ stepFactor c.l c.var c.stk P le_rfl
        (S + P - ∑ k, (c.stk k).length) (bitsOfNat len m) hsp_c (by omega)
      have hstep_full := (hdec.trans (ReachesInSpace.step1 hsp_l hsp_c hstep_l)).trans hchk
      have hrb_step : runBounded tm S (m + 1) (some l) curV stk =
          if (∑ k, (c.stk k).length) ≤ S then runBounded tm S m c.l c.var c.stk else none := rfl
      by_cases hcS : (∑ k, (c.stk k).length) ≤ S
      · have hP_le : P ≤ S + P - ∑ k, (c.stk k).length := by omega
        have hsub : S + P - ∑ k, (c.stk k).length - P = S - ∑ k, (c.stk k).length := by omega
        simp only [hP_le, hsub, ↓reduceIte] at hstep_full
        cases hcl : c.l with
        | none =>
          rw [hcl, Option.isSome_none] at hstep_full
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep_full
          have hem := guard_emit_reaches tm x₀ decOut C₀ stepFactor c.var c.stk
            (List.replicate (S - ∑ k, (c.stk k).length) ()) (bitsOfNat len m) (B := B)
            (by simp [totalSpace_guardCfg, bitsOfNat, len]; omega) (by omega)
          refine reachesInSpace_congr_right (hstep_full.trans hem)
            ((guardCfg_eq_haltList tm x₀ decOut _).trans
              (congrArg (haltList (guardTM tm x₀ decOut)) ?_))
          rw [guardOut_succ, hrb_step]
          simp only [hcS, ↓reduceIte, hcl, runBounded, Option.elim_some]; rfl
        | some l' =>
          rw [hcl, Option.isSome_some] at hstep_full
          simp only [↓reduceIte] at hstep_full
          have hrec := ih c.l c.var c.stk hcS (by omega)
          rw [hcl] at hrec
          refine reachesInSpace_congr_right (hstep_full.trans hrec)
            (congrArg (haltList (guardTM tm x₀ decOut)) ?_)
          rw [guardOut_succ, hrb_step]
          simp only [hcS, ↓reduceIte, hcl, ← guardOut_some]; rfl
      · have hnotP : ¬ (P ≤ S + P - ∑ k, (c.stk k).length) := by omega
        simp only [hnotP, ↓reduceIte] at hstep_full
        refine reachesInSpace_congr_right hstep_full
          ((guardCfg_eq_haltList tm x₀ decOut [false]).trans
            (congrArg (haltList (guardTM tm x₀ decOut)) ?_))
        rw [guardOut_succ, hrb_step]
        simp only [hcS, ↓reduceIte, Option.elim_none]; rfl

private lemma guardTM_reaches_eval (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (u : List (tm.Γ tm.k₀)) (S : ℕ) :
    let C₀ := Fintype.card (Option tm.Λ) * Fintype.card tm.σ
    let stepFactor := (stepBoundBase tm + 2) ^ Fintype.card tm.K
    let len := C₀ + stepFactor * S + 1
    let res := if u.length ≤ S then
      (runBounded tm S (2 ^ len - 1) (some tm.main) tm.initialState (initList tm u).stk).elim
        [false] (List.map decOut)
    else [false]
    TM2OutputsInSpace (guardTM tm x₀ decOut) (encodeProdList id unaryUnit (u, S)) (some res)
      (u.length + (2 + stepFactor) * S + tm.stepPushBound + C₀ + 1) := by
  dsimp only
  let P := tm.stepPushBound; let C₀ := Fintype.card (Option tm.Λ) * Fintype.card tm.σ
  let stepFactor := (stepBoundBase tm + 2) ^ Fintype.card tm.K
  let len := C₀ + stepFactor * S + 1
  let B := u.length + (2 + stepFactor) * S + P + C₀ + 1
  have hSF1 : (1 + stepFactor) * S = S + stepFactor * S := by ring
  have hSF2 : (2 + stepFactor) * S = S + S + stepFactor * S := by ring
  have hinit := guard_init_reaches tm x₀ decOut C₀ stepFactor u S (B := B) (by omega)
  dsimp only at hinit
  have hinit_cfg : initList (guardTM tm x₀ decOut) (encodeProdList id unaryUnit (u, S)) =
      guardCfg tm P (some (.inr (.inl 0))) (some tm.main) tm.initialState false ⟨0, by omega⟩
        (fun _ ↦ []) (u.map Sum.inl ++ List.replicate S (Sum.inr ())) [] [] [] [] :=
    cfg_ext rfl rfl fun j ↦ by
      rcases j with k | i
      · rfl
      · fin_cases i
        · dsimp only [initList, guardTM, guardCfg]
          split_ifs with h
          · simp [encodeProdList_apply, unaryUnit_def, List.map_replicate]
          · exact absurd rfl h
        · rfl
        · rfl
        · rfl
        · rfl
  rw [← hinit_cfg] at hinit
  have hinit_sp : (∑ k : tm.K, ((initList tm u).stk k).length) = u.length := by
    rw [Finset.sum_eq_single_of_mem tm.k₀ (Finset.mem_univ _) fun _ _ hk ↦ by simp [initList, hk]]
    simp [initList]
  by_cases huS : u.length ≤ S
  · simp only [huS, ↓reduceIte] at hinit ⊢
    have hpow : 1 ≤ 2 ^ len := Nat.one_le_pow _ _ (by decide)
    have hrun := guard_reaches_runBounded tm x₀ decOut u S (2 ^ len - 1) (some tm.main)
      tm.initialState (initList tm u).stk (by rw [hinit_sp]; exact huS)
      (Nat.sub_lt hpow Nat.zero_lt_one)
    have hstk_eq : (fun k : tm.K ↦ if h : k = tm.k₀ then h ▸ u else []) = (initList tm u).stk :=
      funext fun k ↦ by
        by_cases hk : k = tm.k₀
        · subst hk; simp [initList]
        · simp [initList, hk]
    dsimp only [len, stepFactor, C₀, B] at hinit hrun ⊢
    rw [hstk_eq] at hinit
    rw [hinit_sp] at hrun
    have hpow_ne : 2 ^ (C₀ + stepFactor * S + 1) - 1 ≠ 0 := by
      have h2 : 2 ≤ 2 ^ (C₀ + stepFactor * S + 1) :=
        Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left 1 (C₀ + stepFactor * S))
      omega
    have hout_eq : guardOut tm decOut S (2 ^ (C₀ + stepFactor * S + 1) - 1)
        (some tm.main) tm.initialState (initList tm u).stk =
        (runBounded tm S (2 ^ (C₀ + stepFactor * S + 1) - 1)
          (some tm.main) tm.initialState (initList tm u).stk).elim [false] (List.map decOut) := by
      simp only [guardOut, hpow_ne, ↓reduceIte]
    rw [hout_eq] at hrun
    exact tm2OutputsInSpace_iff.mpr (hinit.trans hrun)
  · simp only [huS, ↓reduceIte] at hinit ⊢
    dsimp only [len, stepFactor, C₀, B] at hinit ⊢
    rw [guardCfg_eq_haltList tm x₀ decOut [false]] at hinit
    exact tm2OutputsInSpace_iff.mpr hinit

private lemma guardTM_sim (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) (u : List (tm.Γ tm.k₀))
    (out : List (tm.Γ tm.k₁)) (S : ℕ) (h : TM2OutputsInSpace tm u (some out) S) :
    let C₀ := Fintype.card (Option tm.Λ) * Fintype.card tm.σ
    let stepFactor := (stepBoundBase tm + 2) ^ Fintype.card tm.K
    TM2OutputsInSpace (guardTM tm x₀ decOut) (encodeProdList id unaryUnit (u, S))
      (some (out.map decOut))
      (u.length + (2 + stepFactor) * S + tm.stepPushBound + C₀ + 1) := by
  dsimp only
  let C₀ := Fintype.card (Option tm.Λ) * Fintype.card tm.σ
  let stepFactor := (stepBoundBase tm + 2) ^ Fintype.card tm.K
  let len := C₀ + stepFactor * S + 1
  rcases tm2OutputsInSpace_steps_le tm u out S h with ⟨steps, hsteps_le, heval, hspace⟩
  have hinit_sp : (∑ k : tm.K, ((initList tm u).stk k).length) = u.length := by
    rw [Finset.sum_eq_single_of_mem tm.k₀ (Finset.mem_univ _) fun _ _ hk ↦ by simp [initList, hk]]
    simp [initList]
  have huS : u.length ≤ S := by
    calc u.length = ∑ k : tm.K, ((initList tm u).stk k).length := hinit_sp.symm
      _ = (initList tm u).totalSpace := (TM2.Cfg.totalSpace_def _).symm
      _ ≤ S := hspace 0 (Nat.zero_le _) (initList tm u) rfl
  have hpow_le : ∀ (a k : ℕ), 1 ≤ a → a ^ k ≤ 2 ^ (a * k) := fun a k ha ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ, pow_add]
      exact Nat.mul_le_mul ih (Nat.lt_two_pow_self (n := a)).le
  have hN_lt : C₀ * stepFactor ^ S < 2 ^ len - 1 := by
    have hsf1 : 1 ≤ stepFactor := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 2 ^ (C₀ + stepFactor * S) ≤ 2 ^ len - 1 := by
      dsimp only [len]; rw [pow_succ']
      have h1 : 1 ≤ 2 ^ (C₀ + stepFactor * S) := Nat.one_le_two_pow
      omega
    calc C₀ * stepFactor ^ S < 2 ^ C₀ * 2 ^ (stepFactor * S) :=
          Nat.mul_lt_mul_of_lt_of_le' (Nat.lt_two_pow_self (n := C₀))
            (hpow_le stepFactor S hsf1) (pow_pos (by omega) S)
      _ = 2 ^ (C₀ + stepFactor * S) := (pow_add 2 C₀ (stepFactor * S)).symm
      _ ≤ 2 ^ len - 1 := hpow2
  have hsteps_lt : steps < 2 ^ len - 1 := by
    calc steps ≤ C₀ * (stepBoundBase tm + 2) ^ (Fintype.card tm.K * S) := hsteps_le
      _ = C₀ * stepFactor ^ S := by rw [pow_mul]
      _ < 2 ^ len - 1 := hN_lt
  have hrb := runBounded_eq_of_steps tm S out steps (2 ^ len - 1) (some tm.main) tm.initialState
    (initList tm u).stk hsteps_lt heval hspace
  have hev := guardTM_reaches_eval tm x₀ decOut u S
  dsimp only [len, stepFactor, C₀] at hrb
  dsimp only at hev
  have hres : (if u.length ≤ S then
      (runBounded tm S (2 ^ (Fintype.card (Option tm.Λ) * Fintype.card tm.σ +
        (stepBoundBase tm + 2) ^ Fintype.card tm.K * S + 1) - 1)
        (some tm.main) tm.initialState (initList tm u).stk).elim [false] (List.map decOut)
    else [false]) = out.map decOut := by
    split_ifs
    rw [hrb]; rfl
  exact (congrArg (fun x ↦ TM2OutputsInSpace (guardTM tm x₀ decOut)
    (encodeProdList id unaryUnit (u, S)) (some x)
    (u.length + (2 + stepFactor) * S + tm.stepPushBound + C₀ + 1)) hres).mp hev

private noncomputable def guardFun (tm : FinTM2)
    (decOut : tm.Γ tm.k₁ → Bool) (p : List (tm.Γ tm.k₀) × ℕ) : List Bool :=
  let C₀ := Fintype.card (Option tm.Λ) * Fintype.card tm.σ
  let stepFactor := (stepBoundBase tm + 2) ^ Fintype.card tm.K
  let len := C₀ + stepFactor * p.2 + 1
  if p.1.length ≤ p.2 then
    (runBounded tm p.2 (2 ^ len - 1) (some tm.main) tm.initialState (initList tm p.1).stk).elim
      [false] (List.map decOut)
  else [false]

private lemma guardFun_computableInPolySpace (tm : FinTM2) (x₀ : tm.Γ tm.k₀)
    (decOut : tm.Γ tm.k₁ → Bool) :
    ComputableInPolySpace (encodeProdList id unaryUnit) (id : List Bool → List Bool)
      (guardFun tm decOut) := by
  let P := tm.stepPushBound; let C₀ := Fintype.card (Option tm.Λ) * Fintype.card tm.σ
  let stepFactor := (stepBoundBase tm + 2) ^ Fintype.card tm.K
  rw [computableInPolySpace_iff]
  refine ⟨Polynomial.C (2 + stepFactor) * Polynomial.X + Polynomial.C (P + C₀ + 1),
    computableInSpace_iff.mpr ⟨guardTM tm x₀ decOut,
      Equiv.refl (tm.Γ tm.k₀ ⊕ Unit), Equiv.refl Bool, fun p ↦ ?_⟩⟩
  rcases p with ⟨u, S⟩
  have h := guardTM_reaches_eval tm x₀ decOut u S
  dsimp only at h
  have hin : (encodeProdList id unaryUnit (u, S) :
      List ((guardTM tm x₀ decOut).Γ (guardTM tm x₀ decOut).k₀)) =
      List.map (Equiv.refl (tm.Γ tm.k₀ ⊕ Unit)) (encodeProdList id unaryUnit (u, S)) := by
    change encodeProdList id unaryUnit (u, S) = List.map id (encodeProdList id unaryUnit (u, S))
    rw [List.map_id]
  have hout : (some (if u.length ≤ S then
        (runBounded tm S (2 ^ (Fintype.card (Option tm.Λ) * Fintype.card tm.σ +
          (stepBoundBase tm + 2) ^ Fintype.card tm.K * S + 1) - 1)
          (some tm.main) tm.initialState (initList tm u).stk).elim [false] (List.map decOut)
      else [false]) : Option (List ((guardTM tm x₀ decOut).Γ (guardTM tm x₀ decOut).k₁))) =
      Option.map (List.map (Equiv.refl Bool).symm) (some (guardFun tm decOut (u, S))) := by
    change some _ = some (List.map id (guardFun tm decOut (u, S)))
    rw [List.map_id]; dsimp only [guardFun]; rfl
  refine (tm2OutputsInSpace_congr h hin hout).mono ?_
  simp only [encodeProdList_apply, id_eq, List.length_append, List.length_map, length_unaryUnit,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  dsimp only [stepFactor, P, C₀]
  have hulen : u.length ≤ (2 + (stepBoundBase tm + 2) ^ Fintype.card tm.K) * u.length :=
    Nat.le_mul_of_pos_left _ (by omega)
  have : (2 + (stepBoundBase tm + 2) ^ Fintype.card tm.K) * (u.length + S) =
      (2 + (stepBoundBase tm + 2) ^ Fintype.card tm.K) * u.length +
      (2 + (stepBoundBase tm + 2) ^ Fintype.card tm.K) * S := by ring
  omega

/-- **Universal binary hardness transfer**: any same-carrier $\mathrm{PSPACE}$-hard language `L`
on binary strings `List Bool` is universally $\mathrm{PSPACE}$-hard across all finite-alphabet
encodings. -/
theorem IsPSPACEHard.isUniversalPSPACEHard_of_boolList {L : Set (List Bool)}
    (hHard : IsPSPACEHard (id : List Bool → List Bool) L) :
    IsUniversalPSPACEHard (id : List Bool → List Bool) L := by
  intro α αΓ _ ea L' hL'
  let _ : Fintype αΓ := Fintype.ofFinite αΓ
  rcases inPSPACE_iff.mp hL' with ⟨d, hdL, hp⟩
  rcases computableInPolySpace_iff.mp hp with ⟨p, hpSpace⟩
  rcases computableInSpace_iff.mp hpSpace with ⟨tm, e₁, e₂, hout⟩
  by_cases hne : Nonempty αΓ
  · obtain ⟨a₀⟩ := hne
    let decOut : tm.Γ tm.k₁ → Bool := fun y ↦ e₂ y
    let g : List Bool → Bool := fun s ↦ (guardFun tm decOut
      ((decodeWord (αΓ := αΓ) s).map e₁.symm, p.eval (decodeWord (αΓ := αΓ) s).length)).headD false
    have hg_ps : ComputableInPolySpace (id : List Bool → List Bool) encodeBool g := by
      have h1 := (computableInPolyTime_decodeWord a₀).computableInPolySpace
      have h2 := ((computableInPolyTime_map e₁.symm).prodMk
        (computableInPolyTime_evalPoly_unary (id : List αΓ → List αΓ) p)).computableInPolySpace
      have h3 := guardFun_computableInPolySpace tm (e₁.symm a₀) decOut
      have h4 := computableInPolyTime_list_headD.computableInPolySpace
      exact h1.comp (h2.comp (h3.comp h4))
    obtain ⟨f, hfP, hfL⟩ := polyTimeManyOneReducible_iff.mp (hHard {s : List Bool | g s = true}
      (inPSPACE_iff.mpr ⟨g, fun _ ↦ Iff.rfl, hg_ps⟩))
    refine polyTimeManyOneReducible_iff.mpr ⟨fun x ↦ f (wordBits (ea x)),
      (computableInPolyTime_wordBits ea).comp hfP, fun x ↦ ?_⟩
    rw [hdL x, ← hfL (wordBits (ea x))]
    change d x = true ↔ g (wordBits (ea x)) = true
    have hsim := guardTM_sim tm (e₁.symm a₀) decOut ((ea x).map e₁.symm)
      ([d x].map e₂.invFun) (p.eval (ea x).length) (hout x)
    dsimp only at hsim
    have hev := guardTM_reaches_eval tm (e₁.symm a₀) decOut
      ((ea x).map e₁.symm) (p.eval (ea x).length)
    dsimp only at hev
    have huniq := tm2_halt_unique
      (Classical.choose_spec (tm2OutputsInSpace_iff.mp hev)).1
      (Classical.choose_spec (tm2OutputsInSpace_iff.mp hsim)).1
    have hgf : guardFun tm decOut ((ea x).map e₁.symm, p.eval (ea x).length) = [d x] := by
      have hrhs : ([d x].map e₂.invFun).map decOut = [d x] := by simp [decOut]
      exact huniq.trans hrhs
    simp [g, decodeWord_wordBits a₀, hgf]
  · by_cases hα : Nonempty α
    · obtain ⟨x₀⟩ := hα
      have hea_nil : ∀ x : α, ea x = [] := fun x ↦ by
        cases hea : ea x with
        | nil => rfl
        | cons c _ => exact (hne ⟨c⟩).elim
      have hd_const : ∀ x : α, d x = d x₀ := fun x ↦ by
        have hx := hout x; have hx₀ := hout x₀
        rw [hea_nil x] at hx; rw [hea_nil x₀] at hx₀
        have hu := tm2_halt_unique
          (Classical.choose_spec (tm2OutputsInSpace_iff.mp hx)).1
          (Classical.choose_spec (tm2OutputsInSpace_iff.mp hx₀)).1
        have hdec : ∀ b : Bool, [b].map e₂.invFun = (encodeBool b).map e₂.invFun := fun _ ↦ rfl
        rw [← hdec, ← hdec] at hu
        simp only [List.map_singleton, List.cons.injEq, and_true] at hu
        exact e₂.symm.injective hu
      let L₀ : Set (List Bool) := {s : List Bool | d x₀ = true}
      have hL₀ : InPSPACE (id : List Bool → List Bool) L₀ :=
        inPSPACE_iff.mpr ⟨fun _ ↦ d x₀, fun _ ↦ Iff.rfl, (computableInPolyTime_const
          (id : List Bool → List Bool) encodeBool (d x₀)).computableInPolySpace⟩
      obtain ⟨g, _, hgL⟩ := polyTimeManyOneReducible_iff.mp (hHard L₀ hL₀)
      refine polyTimeManyOneReducible_iff.mpr ⟨fun _ ↦ g [],
        computableInPolyTime_const ea (id : List Bool → List Bool) (g []), fun x ↦ ?_⟩
      rw [hdL x, hd_const x, ← hgL []]; rfl
    · refine polyTimeManyOneReducible_iff.mpr ⟨fun _ ↦ [],
        computableInPolyTime_const ea (id : List Bool → List Bool) [], fun x ↦ (hα ⟨x⟩).elim⟩

/-- Over binary strings `List Bool`, universal $\mathrm{PSPACE}$-hardness coincides with
same-carrier $\mathrm{PSPACE}$-hardness. -/
theorem isUniversalPSPACEHard_iff_isPSPACEHard_boolList {L : Set (List Bool)} :
    IsUniversalPSPACEHard (id : List Bool → List Bool) L ↔
      IsPSPACEHard (id : List Bool → List Bool) L :=
  ⟨fun h ↦ h.isPSPACEHard, IsPSPACEHard.isUniversalPSPACEHard_of_boolList⟩

end BoolListUniversality

end Computability
