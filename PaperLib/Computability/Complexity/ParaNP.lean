module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import PaperLib.Computability.ParameterizedComplexity.PromiseFPT
public import PaperLib.Computability.ParameterizedComplexity.WHierarchy

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
/-!
# The Class `para-NP`, FPT-Time Combinators, Slice Hardness, and Minimization Gap Inapproximability
Parameterized complexity class `para-NP`, `para-NP`-hardness and completeness under fpt-reductions,
FPT-time combinators (`prod`, `iterate_of_poly`, `toUnary_of_le`) on `Turing.FinTM2`, Flum–Grohe's
slice hardness criteria, `XP`/`FPT` collapse equivalences with `P = NP`, and integer-gap
multiplicative inapproximability for minimization objectives under standard Lean axioms.
## References
- J. Flum and M. Grohe, *Parameterized Complexity Theory*, Springer, 2006, Ch. 2,
  `doi:10.1007/3-540-29953-X`, ISBN 978-3-540-29952-3.
- M. Cygan et al., *Parameterized Algorithms*, Springer, 2015, Ch. 13,
  `doi:10.1007/978-3-319-21275-3`, ISBN 978-3-319-21274-6.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Ch. 2 & 11, ISBN 978-0-521-42426-4.
-/
public section
namespace PaperLib.Computability
open _root_.Computability Turing StateTransition
/-! ### 1. Global `P = NP` and universal `NP`-hardness -/
/-- The class `NP` as a set of languages relative to encoding `ea`. -/
@[expose] def NPClass {α αΓ : Type} (ea : α → List αΓ) : Set (Set α) := {A | InNP ea A}
/-- Universal `NP`-hardness across all finite-alphabet encodings. -/
@[expose] def NPHard {β βΓ : Type} (eb : β → List βΓ) (B : Set β) : Prop :=
  ∀ ⦃α αΓ : Type⦄ [Finite αΓ] (ea : α → List αΓ) (A : Set α),
    InNP ea A → PolyTimeManyOneReducible ea eb A B
/-- Canonical `3-SAT` is universally `NP`-hard. -/
theorem threeSAT_npHard : NPHard encodeThreeSAT threeSATLanguage :=
  fun _ _ _ _ _ hA ↦ polyTimeManyOneReducible_of_inNP_threeSAT hA
/-- Global statement of `P = NP` across all finite-alphabet encodings. -/
def PEqNP : Prop := ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ), PClass ea = NPClass ea
/-- Characterization of `PEqNP`. -/
theorem pEqNP_iff :
    PEqNP ↔ ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ), PClass ea = NPClass ea := Iff.rfl
/-- `P = NP` holds globally if and only if canonical `3-SAT` lies in `PClass encodeThreeSAT`. -/
theorem pEqNP_iff_ThreeSAT_mem_P : PEqNP ↔ threeSATLanguage ∈ PClass encodeThreeSAT :=
  ⟨fun h ↦ (h encodeThreeSAT).symm ▸ threeSATLanguage_inNP,
   fun hP _ _ _ _ ↦ Set.Subset.antisymm (fun _ hA ↦ InP.inNP hA) fun _ hA ↦
     InP.of_manyOneReducible (polyTimeManyOneReducible_of_inNP_threeSAT hA) hP⟩
/-- `P = NP` holds globally if and only if canonical `3-SAT` lies in `PClass encodeThreeSAT`. -/
theorem pEqNP_iff_SAT_mem_P : PEqNP ↔ threeSATLanguage ∈ PClass encodeThreeSAT :=
  pEqNP_iff_ThreeSAT_mem_P
/-- Any universally `NP`-hard problem lying in `PClass eb` implies `PEqNP`. -/
theorem pEqNP_of_npHard_of_mem_P {β βΓ : Type} {eb : β → List βΓ} {B : Set β}
    (hHard : NPHard eb B) (hP : B ∈ PClass eb) : PEqNP := pEqNP_iff_ThreeSAT_mem_P.mpr
  (InP.of_manyOneReducible (hHard encodeThreeSAT threeSATLanguage threeSATLanguage_inNP) hP)
/-! ### 2. Multi-stack Turing machine helpers and FPT-time combinators -/
section TM2Helpers
private lemma cfg_ext' {K : Type} {Γ : K → Type} {Λ σ : Type} {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩
private lemma iter_step' {σ : Type} {f : σ → Option σ} {c c' : σ} {d : Option σ} {m : ℕ}
    (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d :=
  let ⟨s, hs, hval⟩ := h
  ⟨s + 1, by omega, by
    rw [Function.iterate_succ_apply]; change (flip bind f)^[s] (f c) = d; rwa [hstep]⟩
private lemma iter_trans' {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c :=
  let ⟨s₁, hs₁, h₁⟩ := h₁; let ⟨s₂, hs₂, h₂⟩ := h₂
  ⟨s₁ + s₂, by omega, by rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]⟩
private noncomputable def outputsOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime { K, k₀, k₁, Γ, Λ, main, σ, initialState := v₀, m } L (some L') t := by
  let tm : FinTM2 := { K, k₀, k₁, Γ, Λ, main, σ, initialState := v₀, m }
  have hinit : initList tm L = c₀ := cfg_ext' hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k; split_ifs with hk
    exacts [by cases hk; exact hc₀.2.2.1.symm, (hc₀.2.2.2 k hk).symm]
  have hhalt : haltList tm L' = c₁ := cfg_ext' hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k; split_ifs with hk
    exacts [by cases hk; exact hc₁.2.2.1.symm, (hc₁.2.2.2 k hk).symm]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2
private def mergeStk {K E : Type} {Γ : K → Type} {ΓE : E → Type}
    (S : ∀ k, List (Γ k)) (eStk : ∀ e, List (ΓE e)) : ∀ x : K ⊕ E, List (Sum.elim Γ ΓE x)
  | .inl k => S k | .inr e => eStk e
private lemma update_mergeStk {K E : Type} [DecidableEq K] [DecidableEq E]
    {Γ : K → Type} {ΓE : E → Type} (S : ∀ k, List (Γ k)) (eStk : ∀ e, List (ΓE e))
    (k : K) (u : List (Γ k)) :
    Function.update (mergeStk S eStk) (.inl k) u = mergeStk (Function.update S k u) eStk :=
  funext fun | .inl j => by by_cases hj : j = k <;> [subst hj; skip] <;>
                              simp [Function.update, mergeStk, *]
             | .inr _ => by simp [Function.update, mergeStk]
private def liftStmtInl {K E Λ EΛ σ σ' : Type} {Γ : K → Type} {ΓE : E → Type}
    (onHalt : Option (Λ ⊕ EΛ)) (get : σ' → σ) (set : σ' → σ → σ') :
    TM2.Stmt Γ Λ σ → TM2.Stmt (Sum.elim Γ ΓE) (Λ ⊕ EΛ) σ'
  | .push k f q => .push (.inl k) (fun s ↦ f (get s)) (liftStmtInl onHalt get set q)
  | .peek k f q => .peek (.inl k) (fun s o ↦ set s (f (get s) o)) (liftStmtInl onHalt get set q)
  | .pop k f q => .pop (.inl k) (fun s o ↦ set s (f (get s) o)) (liftStmtInl onHalt get set q)
  | .load a q => .load (fun s ↦ set s (a (get s))) (liftStmtInl onHalt get set q)
  | .branch c q₁ q₂ => .branch (fun s ↦ c (get s))
      (liftStmtInl onHalt get set q₁) (liftStmtInl onHalt get set q₂)
  | .goto l => .goto (fun s ↦ .inl (l (get s)))
  | .halt => match onHalt with | none => .halt | some l' => .goto (fun _ ↦ l')
private def liftCfgInl {K E Λ EΛ σ σ' : Type} {Γ : K → Type} {ΓE : E → Type}
    (onHalt : Option (Λ ⊕ EΛ)) (embσ : σ → σ') (eStk : ∀ e, List (ΓE e))
    (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (Sum.elim Γ ΓE) (Λ ⊕ EΛ) σ' :=
  ⟨match c.l with | some l => some (.inl l) | none => onHalt, embσ c.var, mergeStk c.stk eStk⟩
private lemma stepAux_liftStmtInl {K E Λ EΛ σ σ' : Type} [DecidableEq K] [DecidableEq E]
    {Γ : K → Type} {ΓE : E → Type} (onHalt : Option (Λ ⊕ EΛ))
    (get : σ' → σ) (set : σ' → σ → σ') (embσ : σ → σ')
    (hget : ∀ v, get (embσ v) = v) (hset : ∀ v w, set (embσ v) w = embσ w)
    (eStk : ∀ e, List (ΓE e)) :
    ∀ (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)),
      TM2.stepAux (liftStmtInl (ΓE := ΓE) onHalt get set q) (embσ v) (mergeStk S eStk) =
        liftCfgInl onHalt embσ eStk (TM2.stepAux q v S)
  | .push k f q, v, S => by
    simp only [liftStmtInl, TM2.stepAux, hget, mergeStk]
    exact (update_mergeStk S eStk k (f v :: S k)).symm ▸
      stepAux_liftStmtInl onHalt get set embσ hget hset eStk q v _
  | .peek k f q, v, S => by
    simp only [liftStmtInl, TM2.stepAux, hget, hset, mergeStk]
    exact stepAux_liftStmtInl onHalt get set embσ hget hset eStk q _ S
  | .pop k f q, v, S => by
    simp only [liftStmtInl, TM2.stepAux, hget, hset, mergeStk]
    exact (update_mergeStk S eStk k (S k).tail).symm ▸
      stepAux_liftStmtInl onHalt get set embσ hget hset eStk q _ _
  | .load a q, v, S => by
    simp only [liftStmtInl, TM2.stepAux, hget, hset]
    exact stepAux_liftStmtInl onHalt get set embσ hget hset eStk q (a v) S
  | .branch c q₁ q₂, v, S => by
    simp only [liftStmtInl, TM2.stepAux, hget]; cases c v
    exacts [stepAux_liftStmtInl onHalt get set embσ hget hset eStk q₂ v S,
      stepAux_liftStmtInl onHalt get set embσ hget hset eStk q₁ v S]
  | .goto l, v, S => by simp [liftStmtInl, liftCfgInl, TM2.stepAux, hget]
  | .halt, v, S => by cases onHalt <;> simp [liftStmtInl, liftCfgInl, TM2.stepAux]
private lemma iterate_liftStmtInl {K E Λ EΛ σ σ' : Type} [DecidableEq K] [DecidableEq E]
    {Γ : K → Type} {ΓE : E → Type} (onHalt : Option (Λ ⊕ EΛ))
    (get : σ' → σ) (set : σ' → σ → σ') (embσ : σ → σ')
    (hget : ∀ v, get (embσ v) = v) (hset : ∀ v w, set (embσ v) w = embσ w)
    (eStk : ∀ e, List (ΓE e))
    (m : Λ → TM2.Stmt Γ Λ σ) (m' : Λ ⊕ EΛ → TM2.Stmt (Sum.elim Γ ΓE) (Λ ⊕ EΛ) σ')
    (hm : ∀ l, m' (.inl l) = liftStmtInl onHalt get set (m l)) :
    ∀ (s : ℕ) {c c₁ : TM2.Cfg Γ Λ σ},
      (flip bind (TM2.step m))^[s] (some c) = some c₁ →
      (flip bind (TM2.step m'))^[s] (some (liftCfgInl onHalt embσ eStk c)) =
        some (liftCfgInl onHalt embσ eStk c₁)
  | 0, _, _, h => by simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢; rw [h]
  | s + 1, ⟨ol, v, S⟩, c₁, h => by
    rw [Function.iterate_succ_apply] at h ⊢
    cases ol with
    | none =>
      have hnone : flip bind (TM2.step m) (some ⟨none, v, S⟩) = none := rfl
      rw [hnone, Function.iterate_fixed (by rfl)] at h; cases h
    | some l =>
      have h1 : flip bind (TM2.step m) (some ⟨some l, v, S⟩) = some (TM2.stepAux (m l) v S) := rfl
      have h2 : flip bind (TM2.step m') (some (liftCfgInl onHalt embσ eStk ⟨some l, v, S⟩)) =
          some (liftCfgInl onHalt embσ eStk (TM2.stepAux (m l) v S)) := by
        change some (TM2.stepAux (m' (.inl l)) (embσ v) (mergeStk S eStk)) = _
        rw [hm l, stepAux_liftStmtInl onHalt get set embσ hget hset eStk]
      rw [h1] at h; rw [h2]
      exact iterate_liftStmtInl onHalt get set embσ hget hset eStk m m' hm s h
end TM2Helpers
section FPTCombinators
variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {κ : α → ℕ}
/-- Pairing two fpt-time computable functions into `encodeProdList` is computable in fpt time. -/
theorem ComputableInFPTTime.prod [Finite βΓ] [Finite γΓ] {f : α → β} {g : α → γ}
    (hf : ComputableInFPTTime ea eb κ f) (hg : ComputableInFPTTime ea ec κ g) :
    ComputableInFPTTime ea (encodeProdList eb ec) κ (fun a ↦ (f a, g a)) := hf.prodMk hg
private lemma computable_add' {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun n ↦ f n + g n) := Primrec.nat_add.to_comp.comp hf hg
private lemma computable_mul' {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun n ↦ f n * g n) := Primrec.nat_mul.to_comp.comp hf hg
private lemma computable_pow_const' {f : ℕ → ℕ} (hf : Computable f) (c : ℕ) :
    Computable (fun n ↦ f n ^ c) := by
  induction c with
  | zero => simpa using Computable.const 1
  | succ k ih => simpa [pow_succ] using computable_mul' ih hf
private lemma le_sum_range_succ' (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    f a ≤ ∑ j ∈ Finset.range (b + 1), f j :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
private lemma polyTime_minBinUnary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) unaryUnit
      (fun p ↦ min p.1 p.2) := by
  let E := encodeProdList encodeBinaryNat unaryUnit
  have hP : ComputableInPolyTime (encodeProdList E unaryUnit) encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide (q.2 < q.1.1)) :=
    (((computableInPolyTime_snd E unaryUnit).comp computableInPolyTime_unary_to_bin).prodMk
      ((computableInPolyTime_fst E unaryUnit).comp
        (computableInPolyTime_fst encodeBinaryNat unaryUnit))).comp
      computableInPolyTime_lt_binNat
  refine ((computableInPolyTime_snd encodeBinaryNat unaryUnit).count_lt hP).of_eq fun ⟨n, b⟩ ↦ ?_
  induction b with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hk : k < n <;> simp [hk] <;> omega
/-- Converting a parameter-bounded binary natural number to unary runs in fpt time. -/
theorem ComputableInFPTTime.toUnary_of_le {f : α → ℕ}
    (hf : ComputableInFPTTime ea encodeBinaryNat κ f)
    {h : ℕ → ℕ} (hh : Computable h) (hb : ∀ a, f a ≤ h (κ a)) :
    ComputableInFPTTime ea unaryUnit κ f := by
  have hpad := computableInFPTTime_of_computableInPolyTime_pad (κ := id) polyTime_minBinUnary
    computableInPolyTime_bitLen_bin Computable.id
    (fun n ↦ length_encodeBinaryNat_le_of_lt_two_pow n n Nat.lt_two_pow_self)
  obtain ⟨g, c, hg, ⟨M⟩⟩ := computableInFPTTime_iff.mp hpad
  have hbinU : ComputableInFPTTime encodeBinaryNat unaryUnit id id :=
    computableInFPTTime_iff.mpr ⟨g, c, hg, ⟨{
      toTM2ComputableAux := M.toTM2ComputableAux
      outputsFun := fun n ↦ by
        simpa [Nat.min_eq_left (Nat.le_of_lt (lt_two_pow_length_encodeBinaryNat n))] using
          M.outputsFun n }⟩⟩
  exact hf.comp hbinU ⟨h, hh, hb⟩
section IterateStepTM
private abbrev IterEΓ : Fin 4 → Type | 0 => Bool ⊕ Unit | 1 => Unit | 2 => Bool | 3 => Bool
private def iterSProg {K Λ σ : Type} {Γ : K → Type} (k₀ k₁ : K) (main : Λ) (v₀ : σ)
    (pm : Λ → TM2.Stmt Γ Λ σ) (inA : Γ k₀ ≃ Bool) (outA : Γ k₁ ≃ Bool) :
    Λ ⊕ Fin 5 → TM2.Stmt (Sum.elim Γ IterEΓ) (Λ ⊕ Fin 5) (σ × Option (Bool ⊕ Unit))
  | .inl l => liftStmtInl (some (.inr 3)) Prod.fst (fun s v ↦ (v, s.2)) (pm l)
  | .inr 0 => .pop (.inr 0) (fun _ o ↦ (v₀, o)) (.branch (fun s ↦ s.2.isSome)
      (.branch (fun s ↦ match s.2 with | some (.inl _) => true | _ => false)
        (.push (.inr 2) (fun s ↦ match s.2 with | some (.inl b) => b | _ => false)
          (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr 0)))
        (.push (.inr 1) (fun _ ↦ ()) (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr 0))))
      (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr 1)))
  | .inr 1 => .pop (.inr 1) (fun _ o ↦ (v₀, o.map Sum.inr)) (.branch (fun s ↦ s.2.isSome)
      (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr 2))
      (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr 4)))
  | .inr 2 => .pop (.inr 2) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
      (.push (.inl k₀) (fun s ↦ inA.symm (match s.2 with | some (.inl b) => b | _ => false))
        (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr 2)))
      (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
  | .inr 3 => .pop (.inl k₁) (fun _ o ↦ (v₀, o.map (Sum.inl ∘ outA))) (.branch (fun s ↦ s.2.isSome)
      (.push (.inr 2) (fun s ↦ match s.2 with | some (.inl b) => b | _ => false)
        (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr 3)))
      (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr 1)))
  | .inr 4 => .pop (.inr 2) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
      (.push (.inr 3) (fun s ↦ match s.2 with | some (.inl b) => b | _ => false)
        (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr 4)))
      (.load (fun _ ↦ (v₀, none)) .halt))
private def iterSCfg {K Λ σ : Type} {Γ : K → Type} (v₀ : σ)
    (l : Option (Λ ⊕ Fin 5)) (ms : ∀ k, List (Γ k))
    (s0 : List (Bool ⊕ Unit)) (s1 : List Unit) (s2 s3 : List Bool) :
    TM2.Cfg (Sum.elim Γ IterEΓ) (Λ ⊕ Fin 5) (σ × Option (Bool ⊕ Unit)) :=
  ⟨l, (v₀, none), mergeStk ms fun | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3⟩
private noncomputable def iterStepTM {β : Type} {eb : β → List Bool} {step : β → β}
    (M : TM2ComputableInPolyTime eb eb step) (T : β × ℕ → ℕ)
    (hT : ∀ b₀ m, ((eb b₀).length + m + 1) +
        (∑ j ∈ Finset.range m, ((eb (step^[j] b₀)).length + M.time.eval (eb (step^[j] b₀)).length +
          (eb (step^[j + 1] b₀)).length + 3)) + ((eb (step^[m] b₀)).length + 2) ≤ T (b₀, m)) :
    TM2ComputableInParamTime (encodeProdList eb unaryUnit) eb T (fun p ↦ step^[p.2] p.1) := by
  let _ := M.tm.kDecidableEq; let _ := M.tm.kFin; let _ := M.tm.ΛFin
  let _ := M.tm.σFin; let _ := M.tm.Γk₀Fin
  let k₀ := M.tm.k₀; let k₁ := M.tm.k₁; let main := M.tm.main
  let v₀ := M.tm.initialState; let pm := M.tm.m
  let inA := M.inputAlphabet; let outA := M.outputAlphabet
  let prog := iterSProg k₀ k₁ main v₀ pm inA outA
  have hsplit : ∀ (u : List (Bool ⊕ Unit)) (c : List Unit) (st : List Bool),
      ∃ s ≤ u.length + 1, (flip bind (TM2.step prog))^[s]
        (some (iterSCfg v₀ (some (.inr 0)) (fun _ ↦ []) u c st [])) =
        some (iterSCfg v₀ (some (.inr 1)) (fun _ ↦ []) []
          ((u.filterMap fun | .inr x => some x | .inl _ => none).reverse ++ c)
          ((u.filterMap fun | .inl b => some b | .inr _ => none).reverse ++ st) []) := fun u ↦ by
    induction u with
    | nil =>
      intro c st; simp only [List.length_nil, List.filterMap_nil, List.reverse_nil, List.nil_append]
      refine iter_step' ?_ ⟨0, Nat.zero_le 0, rfl⟩
      exact congrArg some (cfg_ext' rfl rfl fun | .inl _ => rfl | .inr i => by fin_cases i <;> rfl)
    | cons x tl ih =>
      intro c st; rw [List.length_cons, Nat.add_right_comm]; cases x with
      | inl b =>
        refine iter_step' ?_ (by simpa [List.filterMap_cons, List.reverse_cons,
          List.append_assoc] using ih c (b :: st))
        exact congrArg some (cfg_ext' rfl rfl fun
          | .inl _ => rfl | .inr i => by fin_cases i <;> rfl)
      | inr u0 =>
        refine iter_step' ?_ (by simpa [List.filterMap_cons, List.reverse_cons,
          List.append_assoc] using ih (() :: c) st)
        exact congrArg some (cfg_ext' rfl rfl fun
          | .inl _ => rfl | .inr i => by fin_cases i <;> rfl)
  have hload : ∀ (st : List Bool) (c : List Unit) (acc : List (M.tm.Γ k₀)),
      ∃ s ≤ st.length + 1, (flip bind (TM2.step prog))^[s]
        (some (iterSCfg v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ acc) [] c st [])) =
        some (iterSCfg v₀ (some (.inl main))
          (Function.update (fun _ ↦ []) k₀ (st.reverse.map inA.symm ++ acc)) [] c [] []) := by
    intro st; induction st with
    | nil =>
      intro c acc; simp only [List.length_nil, List.reverse_nil, List.map_nil, List.nil_append]
      refine iter_step' ?_ ⟨0, Nat.zero_le 0, rfl⟩
      exact congrArg some (cfg_ext' rfl rfl fun | .inl _ => rfl | .inr i => by fin_cases i <;> rfl)
    | cons b tl ih =>
      intro c acc; rw [List.length_cons, Nat.add_right_comm]
      refine iter_step' ?_ (by simpa [List.reverse_cons, List.map_append,
        List.append_assoc] using ih c (inA.symm b :: acc))
      exact congrArg some (cfg_ext' rfl rfl fun
        | .inl k => by by_cases hk : k = k₀ <;> [subst hk; skip] <;>
            simp [prog, iterSProg, iterSCfg, mergeStk, TM2.stepAux, Function.update, *]
        | .inr i => by fin_cases i <;>
            simp [prog, iterSProg, iterSCfg, mergeStk, TM2.stepAux, Function.update])
  have hcol : ∀ (outL : List (M.tm.Γ k₁)) (c : List Unit) (acc : List Bool),
      ∃ s ≤ outL.length + 1, (flip bind (TM2.step prog))^[s]
        (some (iterSCfg v₀ (some (.inr 3)) (Function.update (fun _ ↦ []) k₁ outL) [] c acc [])) =
        some (iterSCfg v₀ (some (.inr 1)) (fun _ ↦ []) [] c (outL.reverse.map outA ++ acc) []) := by
    intro outL; induction outL with
    | nil =>
      intro c acc; simp only [List.length_nil, List.reverse_nil, List.map_nil, List.nil_append]
      refine iter_step' ?_ ⟨0, Nat.zero_le 0, rfl⟩
      exact congrArg some (cfg_ext'
        (by simp [prog, iterSProg, iterSCfg, mergeStk, TM2.stepAux, Function.update])
        (by simp [prog, iterSProg, iterSCfg, mergeStk, TM2.stepAux, Function.update]) fun
        | .inl k => by by_cases hk : k = k₁ <;> [subst hk; skip] <;>
            simp [prog, iterSProg, iterSCfg, mergeStk, TM2.stepAux, Function.update, *]
        | .inr i => by fin_cases i <;>
            simp [prog, iterSProg, iterSCfg, mergeStk, TM2.stepAux, Function.update])
    | cons x tl ih =>
      intro c acc; rw [List.length_cons, Nat.add_right_comm]
      refine iter_step' ?_ (by simpa [List.reverse_cons, List.map_append,
        List.append_assoc] using ih c (outA x :: acc))
      exact congrArg some (cfg_ext'
        (by simp [prog, iterSProg, iterSCfg, mergeStk, TM2.stepAux, Function.update])
        (by simp [prog, iterSProg, iterSCfg, mergeStk, TM2.stepAux, Function.update]) fun
        | .inl k => by by_cases hk : k = k₁ <;> [subst hk; skip] <;>
            simp [prog, iterSProg, iterSCfg, mergeStk, TM2.stepAux, Function.update, *]
        | .inr i => by fin_cases i <;>
            simp [prog, iterSProg, iterSCfg, mergeStk, TM2.stepAux, Function.update])
  have hemit : ∀ (st acc : List Bool),
      ∃ s ≤ st.length + 1, (flip bind (TM2.step prog))^[s]
        (some (iterSCfg v₀ (some (.inr 4)) (fun _ ↦ []) [] [] st acc)) =
        some (iterSCfg v₀ none (fun _ ↦ []) [] [] [] (st.reverse ++ acc)) := fun st ↦ by
    induction st with
    | nil =>
      intro acc; simp only [List.length_nil, List.reverse_nil, List.nil_append]
      refine iter_step' ?_ ⟨0, Nat.zero_le 0, rfl⟩
      exact congrArg some (cfg_ext' rfl rfl fun | .inl _ => rfl | .inr i => by fin_cases i <;> rfl)
    | cons b tl ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm]
      refine iter_step' ?_ (by simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc))
      exact congrArg some (cfg_ext' rfl rfl fun | .inl _ => rfl | .inr i => by fin_cases i <;> rfl)
  refine
    { tm := { K := M.tm.K ⊕ Fin 4, k₀ := .inr 0, k₁ := .inr 3, Γ := Sum.elim M.tm.Γ IterEΓ,
              Λ := M.tm.Λ ⊕ Fin 5, main := .inr 0,
              σ := M.tm.σ × Option (Bool ⊕ Unit), initialState := (v₀, none),
              Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Unit)), m := prog }
      inputAlphabet := Equiv.refl (Bool ⊕ Unit), outputAlphabet := Equiv.refl Bool
      outputsFun := fun ⟨b₀, m⟩ ↦ ?_ }
  let u := encodeProdList eb unaryUnit (b₀, m)
  have hrun_all : ∃ s ≤ T (b₀, m), (flip bind (TM2.step prog))^[s]
      (some (iterSCfg v₀ (some (.inr 0)) (fun _ ↦ []) u [] [] [])) =
      some (iterSCfg v₀ none (fun _ ↦ []) [] [] [] (eb (step^[m] b₀))) := by
    have huL : (u.filterMap fun | .inl b => some b | .inr _ => none) = eb b₀ := by
      simp [u, encodeProdList_apply, unaryUnit_def, List.filterMap_append, List.filterMap_map]
    have huR : (u.filterMap fun | .inr x => some x | .inl _ => none) = List.replicate m () := by
      simp [u, encodeProdList_apply, unaryUnit_def, List.filterMap_append, List.filterMap_map]
    have hp0 := hsplit u [] []
    rw [huL, huR, List.reverse_replicate, List.append_nil, List.append_nil,
      show u.length = (eb b₀).length + m by simp [u, length_unaryUnit]] at hp0
    have hloop : ∀ k ≤ m,
        ∃ s ≤ ∑ j ∈ Finset.range k, ((eb (step^[j] b₀)).length +
            M.time.eval (eb (step^[j] b₀)).length + (eb (step^[j + 1] b₀)).length + 3),
          (flip bind (TM2.step prog))^[s] (some (iterSCfg v₀ (some (.inr 1)) (fun _ ↦ []) []
              (List.replicate m ()) (eb b₀).reverse [])) =
            some (iterSCfg v₀ (some (.inr 1)) (fun _ ↦ []) []
              (List.replicate (m - k) ()) (eb (step^[k] b₀)).reverse []) := by
      intro k; induction k with
      | zero => intro _; exact ⟨0, by simp, by simp⟩
      | succ j ih =>
        intro hjm
        let bj := step^[j] b₀; let bj1 := step^[j + 1] b₀
        have hpop : TM2.step prog (iterSCfg v₀ (some (.inr 1)) (fun _ ↦ []) []
            (List.replicate (m - j) ()) (eb bj).reverse []) =
            some (iterSCfg v₀ (some (.inr 2)) (fun _ ↦ []) []
              (List.replicate (m - (j + 1)) ()) (eb bj).reverse []) := by
          rw [show m - j = (m - (j + 1)) + 1 by omega, List.replicate_succ]
          exact congrArg some (cfg_ext' rfl rfl fun
            | .inl _ => rfl | .inr i => by fin_cases i <;> rfl)
        have hld := hload (eb bj).reverse (List.replicate (m - (j + 1)) ()) []
        have hupd0 : Function.update (fun k : M.tm.K ↦ ([] : List (M.tm.Γ k))) k₀ [] =
            fun _ ↦ [] := Function.update_eq_self k₀ (fun k : M.tm.K ↦ ([] : List (M.tm.Γ k)))
        rw [hupd0, List.length_reverse, List.reverse_reverse, List.append_nil] at hld
        have hout := M.outputsFun bj
        let eStk : ∀ e : Fin 4, List (IterEΓ e)
          | 0 => [] | 1 => List.replicate (m - (j + 1)) () | 2 => [] | 3 => []
        have hlift := iterate_liftStmtInl (some (.inr 3)) Prod.fst (fun s v ↦ (v, s.2))
          (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl) eStk pm prog (fun _ ↦ rfl)
          hout.steps hout.evals_in_steps
        rw [show liftCfgInl (some (.inr 3)) (fun v ↦ (v, none)) eStk
              (initList M.tm ((eb bj).map inA.invFun)) = iterSCfg v₀ (some (.inl main))
              (Function.update (fun _ ↦ []) k₀ ((eb bj).map inA.symm)) []
              (List.replicate (m - (j + 1)) ()) [] [] from cfg_ext' rfl rfl fun
            | .inl k => by by_cases hk : k = k₀ <;> [subst hk; skip] <;>
                simp [liftCfgInl, initList, iterSCfg, mergeStk, k₀, inA, *]
            | .inr i => by fin_cases i <;> rfl,
          show liftCfgInl (some (.inr 3)) (fun v ↦ (v, none)) eStk
              (haltList M.tm ((eb (step bj)).map outA.invFun)) = iterSCfg v₀ (some (.inr 3))
              (Function.update (fun _ ↦ []) k₁ ((eb bj1).map outA.symm)) []
              (List.replicate (m - (j + 1)) ()) [] [] from cfg_ext' rfl rfl fun
            | .inl k => by by_cases hk : k = k₁ <;> [subst hk; skip] <;>
                simp [liftCfgInl, haltList, iterSCfg, mergeStk, k₁, outA, bj1, bj,
                  Function.iterate_succ_apply', *]
            | .inr i => by fin_cases i <;> rfl] at hlift
        have hcl := hcol ((eb bj1).map outA.symm) (List.replicate (m - (j + 1)) ()) []
        rw [List.length_map, ← List.map_reverse, List.map_map,
          show outA ∘ outA.symm = id from funext outA.apply_symm_apply,
          List.map_id, List.append_nil] at hcl
        obtain ⟨s, hs, hval⟩ := iter_trans' (ih (by omega))
          (iter_step' hpop (iter_trans' hld (iter_trans' ⟨hout.steps, hout.steps_le_m, hlift⟩ hcl)))
        exact ⟨s, hs.trans (by rw [Finset.sum_range_succ]; dsimp only [bj, bj1]; omega), hval⟩
    have hdone := hloop m le_rfl; rw [Nat.sub_self] at hdone
    have hgo4 : TM2.step prog
        (iterSCfg v₀ (some (.inr 1)) (fun _ ↦ []) [] [] (eb (step^[m] b₀)).reverse []) =
        some (iterSCfg v₀ (some (.inr 4)) (fun _ ↦ []) [] [] (eb (step^[m] b₀)).reverse []) :=
      congrArg some (cfg_ext' rfl rfl fun | .inl _ => rfl | .inr i => by fin_cases i <;> rfl)
    have hem := hemit (eb (step^[m] b₀)).reverse []
    rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hem
    obtain ⟨s, hs, hval⟩ := iter_trans' hp0 (iter_trans' hdone (iter_step' hgo4 hem))
    exact ⟨s, hs.trans (by have := hT b₀ m; omega), hval⟩
  let _ : Fintype (Sum.elim M.tm.Γ IterEΓ (.inr 0)) := inferInstanceAs (Fintype (Bool ⊕ Unit))
  exact outputsOfExists (K := M.tm.K ⊕ Fin 4) (.inr 0) (.inr 3) (Sum.elim M.tm.Γ IterEΓ)
    (M.tm.Λ ⊕ Fin 5) (.inr 0) (M.tm.σ × Option (Bool ⊕ Unit)) (v₀, none) prog
    (u.map (Equiv.refl _).invFun) ((eb (step^[m] b₀)).map (Equiv.refl _).invFun) (T (b₀, m))
    (iterSCfg v₀ (some (.inr 0)) (fun _ ↦ []) u [] [] [])
    (iterSCfg v₀ none (fun _ ↦ []) [] [] [] (eb (step^[m] b₀)))
    ⟨rfl, rfl, by simp [iterSCfg, mergeStk], fun k hk ↦ by
      cases k with | inl _ => rfl | inr i => fin_cases i <;> [exact (hk rfl).elim; rfl; rfl; rfl]⟩
    ⟨rfl, rfl, by simp [iterSCfg, mergeStk], fun k hk ↦ by
      cases k with | inl _ => rfl | inr i => fin_cases i <;> [rfl; rfl; rfl; exact (hk rfl).elim]⟩
    hrun_all
end IterateStepTM
/-- Iterating a polynomial-time step function a parameter-bounded number of times (with binary
count and FPT-bounded intermediate encoded state lengths) runs in fpt time. -/
theorem ComputableInFPTTime.iterate_of_poly
    {ea : α → List αΓ} {eb : β → List Bool} {κ : α → ℕ}
    {n : α → ℕ} {init : α → β} {step : β → β}
    (hn : ComputableInFPTTime ea encodeBinaryNat κ n)
    (hinit : ComputableInFPTTime ea eb κ init) (hstep : ComputableInPolyTime eb eb step)
    {hn_le : ℕ → ℕ} (hhn : Computable hn_le) (hnb : ∀ a, n a ≤ hn_le (κ a))
    {G : ℕ → ℕ} {e : ℕ} (hG : Computable G)
    (hstate : ∀ a, ∀ k ≤ n a, (eb (step^[k] (init a))).length ≤
      G (κ a) * ((ea a).length + 1) ^ e) :
    ComputableInFPTTime ea eb κ (fun a ↦ step^[n a] (init a)) := by
  obtain ⟨Fp, cp, hFp, ⟨Mp⟩⟩ := computableInFPTTime_iff.mp
    (hinit.prodMk (ComputableInFPTTime.toUnary_of_le hn hhn hnb))
  obtain ⟨Mstep⟩ := computableInPolyTime_iff.mp hstep
  let Titer : β × ℕ → ℕ := fun p ↦ ((eb p.1).length + p.2 + 1) +
    (∑ j ∈ Finset.range p.2, ((eb (step^[j] p.1)).length +
      Mstep.time.eval (eb (step^[j] p.1)).length + (eb (step^[j + 1] p.1)).length + 3)) +
    ((eb (step^[p.2] p.1)).length + 2)
  let Mcomp := Mp.comp (iterStepTM Mstep Titer (fun _ _ ↦ le_rfl))
  let d := Mstep.time.natDegree; let P1 := Mstep.time.eval 1
  let Bstep (k : ℕ) :=
    (G k + hn_le k + 1) + hn_le k * (2 * G k + P1 * (G k + 1) ^ d + 3) + (G k + 2)
  let Ftot (k : ℕ) := Fp k + 2 * (1 + Fp k * Mp.tm.stepPushBound) + 2 + Bstep k
  let ctot : ℕ := max (max cp 1) (e * d + e)
  have hFtot : Computable Ftot :=
    computable_add' (computable_add' (computable_add' hFp (computable_mul' (Computable.const 2)
      (computable_add' (Computable.const 1)
        (computable_mul' hFp (Computable.const Mp.tm.stepPushBound))))) (Computable.const 2))
      (computable_add' (computable_add' (computable_add' (computable_add' hG hhn)
        (Computable.const 1)) (computable_mul' hhn (computable_add' (computable_add'
          (computable_mul' (Computable.const 2) hG) (computable_mul' (Computable.const P1)
            (computable_pow_const' (computable_add' hG (Computable.const 1)) d)))
          (Computable.const 3)))) (computable_add' hG (Computable.const 2)))
  have hpoly_bd (x : ℕ) : Mstep.time.eval x ≤ P1 * (x + 1) ^ d := by
    rw [Polynomial.eval_eq_sum_range, show P1 = ∑ i ∈ Finset.range (d + 1), Mstep.time.coeff i by
      simp [P1, Polynomial.eval_eq_sum_range, d], Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ <|
      (Nat.pow_le_pow_left (Nat.le_succ x) i).trans
        (Nat.pow_le_pow_right (Nat.succ_pos x) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  refine computableInFPTTime_iff.mpr ⟨Ftot, ctot, hFtot, ⟨Mcomp.mono fun a ↦ ?_⟩⟩
  set L := (ea a).length + 1; have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLpow (m : ℕ) (hm : m ≤ ctot) : L ^ m ≤ L ^ ctot := Nat.pow_le_pow_right hL1 hm
  have hLct : 1 ≤ L ^ ctot := Nat.one_le_pow ctot L hL1
  have hstC : ∀ j ≤ n a, (eb (step^[j] (init a))).length ≤ G (κ a) * L ^ ctot := fun j hj ↦
    (hstate a j hj).trans (Nat.mul_le_mul_left _ (hLpow e (by omega)))
  have hsum : ∑ j ∈ Finset.range (n a), ((eb (step^[j] (init a))).length +
        Mstep.time.eval (eb (step^[j] (init a))).length + (eb (step^[j + 1] (init a))).length + 3) ≤
      hn_le (κ a) * (2 * G (κ a) + P1 * (G (κ a) + 1) ^ d + 3) * L ^ ctot := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hnb a)))
    have hjn : j < n a := Finset.mem_range.mp hj
    have h1 := hstC j (by omega); have h2 := hstC (j + 1) (by omega)
    have hle1 : (eb (step^[j] (init a))).length + 1 ≤ (G (κ a) + 1) * L ^ e := by
      have : (eb (step^[j] (init a))).length ≤ G (κ a) * L ^ e := hstate a j (by omega)
      have := Nat.one_le_pow e L hL1; nlinarith
    have h3 : Mstep.time.eval (eb (step^[j] (init a))).length ≤
        P1 * (G (κ a) + 1) ^ d * L ^ ctot :=
      (hpoly_bd _).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle1 d)).trans <| by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (hLpow (e * d) (by omega)))
    have : 3 ≤ 3 * L ^ ctot := Nat.le_mul_of_pos_right 3 hLct; nlinarith
  have h0 : (eb (init a)).length ≤ G (κ a) * L ^ ctot := by simpa using hstC 0 (Nat.zero_le _)
  have hm := hstC (n a) le_rfl
  have hnC : n a ≤ hn_le (κ a) * L ^ ctot := (hnb a).trans (Nat.le_mul_of_pos_right _ hLct)
  have h1 : Fp (κ a) * L ^ cp ≤ Fp (κ a) * L ^ ctot := Nat.mul_le_mul_left _ (hLpow cp (by omega))
  have hL_le : (ea a).length ≤ L ^ ctot :=
    (Nat.le_succ _).trans ((le_of_eq (pow_one L).symm).trans (hLpow 1 (by omega)))
  have h2 : Fp (κ a) * L ^ cp * Mp.tm.stepPushBound ≤
      Fp (κ a) * Mp.tm.stepPushBound * L ^ ctot := by
    rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_left _ (hLpow cp (by omega))
  have hlenP : (encodeProdList eb unaryUnit (init a, n a)).length ≤
      (ea a).length + Fp (κ a) * L ^ cp * Mp.tm.stepPushBound := Mp.length_output_le a
  change Fp (κ a) * L ^ cp + 2 * (encodeProdList eb unaryUnit (init a, n a)).length + 2 +
      Titer (init a, n a) ≤ Ftot (κ a) * L ^ ctot
  dsimp only [Titer, Ftot, Bstep]; nlinarith
end FPTCombinators
/-! ### 3. Slicewise polynomial time (`XP`), parameter slices, and `para-NP` -/
/-- Slicewise polynomial-time computability (`XP`-time functions) relative to `(ea, eb, κ)`. -/
def ComputableInXPTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (κ : α → ℕ) (f : α → β) : Prop :=
  ∃ F G : ℕ → ℕ,
    Nonempty (TM2ComputableInParamTime ea eb
      (fun a ↦ F (κ a) * ((ea a).length + 1) ^ G (κ a)) f)
/-- The parameterized decision class `XP` (slicewise polynomial time). -/
def XP {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ d : α → Bool, (∀ a, a ∈ A ↔ d a = true) ∧ ComputableInXPTime ea encodeBool κ d}
/-- Every problem in `FPT ea κ` belongs to `XP ea κ`. -/
theorem FPT_subset_XP {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} :
    FPT ea κ ⊆ XP ea κ := fun _ h ↦
  let ⟨d, hdA, hdF⟩ := inFPT_iff.mp h
  let ⟨F, c, _, ⟨M⟩⟩ := computableInFPTTime_iff.mp hdF
  ⟨d, hdA, F, fun _ ↦ c, ⟨M⟩⟩
/-- For any uniformly bounded parameter `κ a ≤ K`, `XP ea κ` coincides with `PClass ea`. -/
theorem XP_eq_P_of_le {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {K : ℕ}
    (hκ : ∀ a, κ a ≤ K) : XP ea κ = PClass ea := by
  refine Set.Subset.antisymm (fun A ⟨d, hdA, F, G, ⟨M⟩⟩ ↦ ?_)
    (fun _ hA ↦ FPT_subset_XP (InP.inFPT hA))
  let MF := ∑ j ∈ Finset.range (K + 1), F j; let MG := ∑ j ∈ Finset.range (K + 1), G j
  refine inP_iff.mpr ⟨d, hdA, computableInPolyTime_iff.mpr ⟨{
    toTM2ComputableAux := M.toTM2ComputableAux
    time := Polynomial.C MF * (Polynomial.X + 1) ^ MG
    outputsFun := fun a ↦ (M.outputsFun a).mono <| by
      simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] using
        Nat.mul_le_mul (le_sum_range_succ' F (hκ a))
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_sum_range_succ' G (hκ a))) }⟩⟩
/-- `XP` is downward closed under parameterized fpt-reductions. -/
theorem FPTReducible.mem_XP {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (hred : FPTReducible ea eb κA κB A B) (hB : B ∈ XP eb κB) : A ∈ XP ea κA := by
  obtain ⟨f, h, hf, _, hκ, hAB⟩ := fptReducible_iff.mp hred
  obtain ⟨Ff, cf, _, ⟨Mf⟩⟩ := computableInFPTTime_iff.mp hf
  obtain ⟨d, hdB, Fd, Gd, ⟨Md⟩⟩ := hB
  let c₁ := max cf 1
  let Gtot (k : ℕ) := c₁ * (∑ j ∈ Finset.range (h k + 1), Gd j) + c₁
  let Ftot (k : ℕ) := Ff k + 2 * (1 + Ff k * Mf.tm.stepPushBound) + 2 +
    (∑ j ∈ Finset.range (h k + 1), Fd j) *
      (2 + Ff k * Mf.tm.stepPushBound) ^ (∑ j ∈ Finset.range (h k + 1), Gd j)
  refine ⟨d ∘ f, fun a ↦ (hAB a).trans (hdB (f a)), Ftot, Gtot, ⟨(Mf.comp Md).mono fun a ↦ ?_⟩⟩
  set L := (ea a).length + 1; have hL1 : 1 ≤ L := Nat.succ_pos _
  set Mfd := ∑ j ∈ Finset.range (h (κA a) + 1), Fd j
  set Mgd := ∑ j ∈ Finset.range (h (κA a) + 1), Gd j
  have hLpow (m : ℕ) (hm : m ≤ Gtot (κA a)) : L ^ m ≤ L ^ Gtot (κA a) := Nat.pow_le_pow_right hL1 hm
  have hlenF : (eb (f a)).length ≤ (ea a).length + Ff (κA a) * L ^ cf * Mf.tm.stepPushBound :=
    Mf.length_output_le a
  have hout : (eb (f a)).length + 1 ≤ (2 + Ff (κA a) * Mf.tm.stepPushBound) * L ^ c₁ := by
    have hL_le : (ea a).length + 1 ≤ L ^ c₁ := by
      have := Nat.pow_le_pow_right hL1 (le_max_right cf 1); rw [pow_one] at this; exact this
    have hmul : Ff (κA a) * L ^ cf * Mf.tm.stepPushBound ≤
        Ff (κA a) * Mf.tm.stepPushBound * L ^ c₁ := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (le_max_left cf 1))
    nlinarith
  have hd_le : Fd (κB (f a)) * ((eb (f a)).length + 1) ^ Gd (κB (f a)) ≤
      Mfd * (2 + Ff (κA a) * Mf.tm.stepPushBound) ^ Mgd * L ^ Gtot (κA a) := by
    have h1 := Nat.pow_le_pow_right (Nat.succ_pos (eb (f a)).length) (le_sum_range_succ' Gd (hκ a))
    have h2 := (Nat.pow_le_pow_left hout Mgd).trans (by rw [Nat.mul_pow, ← Nat.pow_mul])
    exact (Nat.mul_le_mul (le_sum_range_succ' Fd (hκ a)) (h1.trans h2)).trans <| by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (hLpow (c₁ * Mgd) (by dsimp [Gtot, Mgd]; omega))
  have hLG : 1 ≤ L ^ Gtot (κA a) := Nat.one_le_pow _ L hL1
  have hcfG : L ^ cf ≤ L ^ Gtot (κA a) := hLpow cf (by dsimp [Gtot]; omega)
  have h1G : (ea a).length ≤ L ^ Gtot (κA a) := by
    have := hLpow 1 (by dsimp [Gtot]; omega); rw [pow_one] at this; omega
  have hfst : Ff (κA a) * L ^ cf ≤ Ff (κA a) * L ^ Gtot (κA a) := Nat.mul_le_mul_left _ hcfG
  have hmulG : Ff (κA a) * L ^ cf * Mf.tm.stepPushBound ≤
      Ff (κA a) * Mf.tm.stepPushBound * L ^ Gtot (κA a) := by
    rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_left _ hcfG
  change Ff (κA a) * L ^ cf + 2 * (eb (f a)).length + 2 +
      Fd (κB (f a)) * ((eb (f a)).length + 1) ^ Gd (κB (f a)) ≤
      (Ff (κA a) + 2 * (1 + Ff (κA a) * Mf.tm.stepPushBound) + 2 +
        Mfd * (2 + Ff (κA a) * Mf.tm.stepPushBound) ^ Mgd) * L ^ Gtot (κA a)
  nlinarith
/-- The `k`-th parameter slice `{a ∈ A | κ a = k}` of a parameterized problem `(A, κ)`. -/
@[expose] def paramSlice {α : Type*} (κ : α → ℕ) (A : Set α) (k : ℕ) : Set α := {a ∈ A | κ a = k}
/-- Membership in `paramSlice κ A k`. -/
theorem mem_paramSlice_iff {α : Type*} {κ : α → ℕ} {A : Set α} {k : ℕ} {a : α} :
    a ∈ paramSlice κ A k ↔ a ∈ A ∧ κ a = k := Iff.rfl
/-- The parameterized complexity class `para-NP` (Flum and Grohe, 2006). -/
def ParaNP {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ (β βΓ : Type) (_ : Finite βΓ) (eb : β → List βΓ) (B : Set β),
    InNP eb B ∧ FPTReducible ea eb κ (fun _ ↦ 0) A B}
/-- `para-NP`-hardness under fpt-reductions. -/
abbrev ParaNPHard {β βΓ : Type} (eb : β → List βΓ) (κ : β → ℕ) (B : Set β) : Prop :=
  FPTHard @ParaNP eb κ B
/-- `para-NP`-completeness under fpt-reductions. -/
@[expose] def ParaNPComplete {β βΓ : Type} (eb : β → List βΓ) (κ : β → ℕ) (B : Set β) : Prop :=
  B ∈ ParaNP eb κ ∧ ParaNPHard eb κ B
/-- Characterization of `ParaNPComplete`. -/
theorem paraNPComplete_iff {β βΓ : Type} {eb : β → List βΓ} {κ : β → ℕ} {B : Set β} :
    ParaNPComplete eb κ B ↔ B ∈ ParaNP eb κ ∧ ParaNPHard eb κ B := Iff.rfl
section ParaNPAPI
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {κA : α → ℕ} {κB : β → ℕ}
  {A : Set α} {B : Set β}
/-- Characterization of membership in `ParaNP` via fpt-time reductions to `NP`. -/
theorem mem_ParaNP_iff :
    A ∈ ParaNP ea κA ↔
      ∃ (γ γΓ : Type) (_ : Finite γΓ) (ec : γ → List γΓ) (C : Set γ), InNP ec C ∧
        ∃ f : α → γ, ComputableInFPTTime ea ec κA f ∧ ∀ a, a ∈ A ↔ f a ∈ C :=
  ⟨fun ⟨γ, γΓ, hFin, ec, C, hC, hred⟩ ↦
      let ⟨f, _, hf, _, _, h⟩ := fptReducible_iff.mp hred; ⟨γ, γΓ, hFin, ec, C, hC, f, hf, h⟩,
   fun ⟨γ, γΓ, hFin, ec, C, hC, f, hf, h⟩ ↦ ⟨γ, γΓ, hFin, ec, C, hC,
      fptReducible_iff.mpr ⟨f, fun _ ↦ 0, hf, Computable.const 0, fun _ ↦ le_rfl, h⟩⟩⟩
/-- Cook–Levin characterization of `ParaNP` via fpt-reductions to canonical `3-SAT`. -/
theorem mem_ParaNP_iff_fptReducible_SAT :
    A ∈ ParaNP ea κA ↔ FPTReducible ea encodeThreeSAT κA (fun _ ↦ 0) A threeSATLanguage :=
  ⟨fun ⟨_, _, _, _, _, hC, hAC⟩ ↦
    let ⟨_, hg, hgC⟩ :=
      polyTimeManyOneReducible_iff.mp (polyTimeManyOneReducible_of_inNP_threeSAT hC)
    hAC.trans (FPTReducible.of_polyTime hg (Computable.const 0) (fun _ ↦ le_rfl) hgC),
   fun h ↦ ⟨_, _, inferInstance, encodeThreeSAT, threeSATLanguage, threeSATLanguage_inNP, h⟩⟩
/-- `ParaNP` is closed under fpt-reductions. -/
theorem mem_ParaNP_of_fptReducible (hAB : FPTReducible ea eb κA κB A B)
    (hB : B ∈ ParaNP eb κB) : A ∈ ParaNP ea κA :=
  mem_ParaNP_iff_fptReducible_SAT.mpr (hAB.trans (mem_ParaNP_iff_fptReducible_SAT.mp hB))
/-- Monotone parameter change via a computable bound `κA a ≤ h (κ' a)` preserves `ParaNP`. -/
theorem ParaNP_subset_ParaNP_of_le_comp [Finite αΓ] {κ' : α → ℕ} {h : ℕ → ℕ} (hh : Computable h)
    (hκ : ∀ a, κA a ≤ h (κ' a)) : ParaNP ea κA ⊆ ParaNP ea κ' := fun _ hA ↦
  mem_ParaNP_of_fptReducible
    (FPTReducible.of_polyTime (computableInPolyTime_id ea) hh hκ fun _ ↦ Iff.rfl) hA
/-- Every classical `NP` problem belongs to `ParaNP` under any parameterization. -/
theorem NP_subset_ParaNP [Finite αΓ] : NPClass ea ⊆ ParaNP ea κA := fun A hA ↦
  ⟨α, αΓ, inferInstance, ea, A, hA, FPTReducible.of_polyTime (computableInPolyTime_id ea)
    (Computable.const 0) (fun _ ↦ le_rfl) fun _ ↦ Iff.rfl⟩
/-- Every classical `P` problem belongs to `ParaNP` under any parameterization. -/
theorem P_subset_ParaNP [Finite αΓ] : PClass ea ⊆ ParaNP ea κA := fun _ hA ↦
  NP_subset_ParaNP (InP.inNP hA)
/-- `FPT ⊆ ParaNP` for every encoding and parameter. -/
theorem FPT_subset_ParaNP : FPT ea κA ⊆ ParaNP ea κA := by
  intro A hA; obtain ⟨g, hgA, hg⟩ := inFPT_iff.mp hA
  have hbr : ComputableInPolyTime encodeBool encodeThreeSAT
      (fun b : Bool ↦ if b then satWitnessThreeSAT else unsatWitnessThreeSAT) :=
    (computableInPolyTime_id encodeBool).ite
      (computableInPolyTime_const encodeBool encodeThreeSAT satWitnessThreeSAT)
      (computableInPolyTime_const encodeBool encodeThreeSAT unsatWitnessThreeSAT)
  refine mem_ParaNP_iff_fptReducible_SAT.mpr (fptReducible_iff.mpr
    ⟨fun a ↦ if g a then satWitnessThreeSAT else unsatWitnessThreeSAT, fun _ ↦ 0,
      hg.comp (hbr.computableInFPTTime (κ := fun _ ↦ 0))
        ⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ le_rfl⟩,
      Computable.const 0, fun _ ↦ le_rfl, fun a ↦ by
        rw [hgA a]; cases hga : g a
        · simp only [hga, Bool.false_eq_true, ↓reduceIte, false_iff]
          exact unsatWitnessThreeSAT_not_mem
        · simp only [hga, ↓reduceIte, true_iff]; exact satWitnessThreeSAT_mem⟩)
private theorem computableInPolyTime_of_computableInFPTTime_of_le {f : α → β} {K : ℕ}
    (hf : ComputableInFPTTime ea eb κA f) (hκ : ∀ a, κA a ≤ K) :
    ComputableInPolyTime ea eb f := by
  obtain ⟨F, c, _, ⟨M⟩⟩ := computableInFPTTime_iff.mp hf
  let MF := ∑ j ∈ Finset.range (K + 1), F j
  refine computableInPolyTime_iff.mpr ⟨{
    toTM2ComputableAux := M.toTM2ComputableAux
    time := Polynomial.C MF * (Polynomial.X + 1) ^ c
    outputsFun := fun a ↦ (M.outputsFun a).mono <| by
      simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] using
        Nat.mul_le_mul_right (((ea a).length + 1) ^ c) (le_sum_range_succ' F (hκ a)) }⟩
/-- For any parameter bounded above by a constant `K`, `ParaNP` coincides with `NPClass`. -/
theorem ParaNP_eq_NP_of_le [Finite αΓ] {K : ℕ} (hκ : ∀ a, κA a ≤ K) :
    ParaNP ea κA = NPClass ea :=
  Set.Subset.antisymm (fun _ hA ↦
    let ⟨f, _, hf, _, _, hfA⟩ := fptReducible_iff.mp (mem_ParaNP_iff_fptReducible_SAT.mp hA)
    InNP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr
      ⟨f, computableInPolyTime_of_computableInFPTTime_of_le hf hκ, hfA⟩) threeSATLanguage_inNP)
    NP_subset_ParaNP
/-! ### 4. Inclusion `W[t] ⊆ para-NP` via gate-position and value certificates -/
private def gateStepLen (ds : List ℕ) (pos : ℕ) : ℕ :=
  let tag := ds.getD pos 0
  if tag ≤ 1 then 1 else if tag ≤ 3 then 2 else if tag ≤ 5 then 3
  else 2 + min (ds.getD (pos + 1) 0) ds.length
private def checkWCSGate (ds W : List ℕ) (k gC j : ℕ) : Bool :=
  let posB := W.getD (k + j) 0; let pos := min posB ds.length; let tag := ds.getD pos 0
  let vBit := decide (W.getD (k + gC + 1 + j) 0 = 1)
  let readV (g : ℕ) := decide (W.getD (k + gC + 1 + min g gC) 0 = 1)
  let hPos := decide (posB ≤ ds.length) && decide (W.getD (k + j + 1) 0 = pos + gateStepLen ds pos)
  let hGate := if tag = 0 then vBit == false else if tag = 1 then vBit == true
    else if tag = 2 then decide (ds.getD (pos + 1) 0 < ds.getD 1 0) &&
        (vBit == (List.range k).any fun r ↦ decide (W.getD r 0 = ds.getD (pos + 1) 0))
    else if tag = 3 then decide (ds.getD (pos + 1) 0 < j) && (vBit == !readV (ds.getD (pos + 1) 0))
    else if tag = 4 then decide (ds.getD (pos + 1) 0 < j) && decide (ds.getD (pos + 2) 0 < j) &&
        (vBit == (readV (ds.getD (pos + 1) 0) && readV (ds.getD (pos + 2) 0)))
    else if tag = 5 then decide (ds.getD (pos + 1) 0 < j) && decide (ds.getD (pos + 2) 0 < j) &&
        (vBit == (readV (ds.getD (pos + 1) 0) || readV (ds.getD (pos + 2) 0)))
    else let len := min (ds.getD (pos + 1) 0) ds.length
      ((List.range len).all fun r ↦ decide (ds.getD (pos + 2 + r) 0 < j)) &&
        if tag = 6 then vBit == (List.range len).all fun r ↦ readV (ds.getD (pos + 2 + r) 0)
        else vBit == (List.range len).any fun r ↦ readV (ds.getD (pos + 2 + r) 0)
  hPos && hGate
private lemma gates_length_le_ds (C : BoolCircuit) (w : ℕ) :
    C.gates.length ≤
      ([w, C.numInputs, C.gates.length] ++ C.gates.flatMap encodeBoolGate).length := by
  have h1 : ∀ gs : List BoolGate, gs.length ≤ (gs.flatMap encodeBoolGate).length := fun gs ↦ by
    induction gs with | nil => simp | cons g _ ih =>
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      have : 1 ≤ (encodeBoolGate g).length := by
        cases g with | const b => cases b <;> simp | _ => simp
      omega
  simp only [List.length_append, List.length_cons, List.length_nil]; have := h1 C.gates; omega
private lemma wcs_ds_slice (C : BoolCircuit) (w j : ℕ) (hj : j < C.gates.length) :
    let ds := [w, C.numInputs, C.gates.length] ++ C.gates.flatMap encodeBoolGate
    let pos := 3 + ((C.gates.take j).flatMap encodeBoolGate).length
    pos + (encodeBoolGate (C.gates[j]'hj)).length ≤ ds.length ∧
    gateStepLen ds pos = (encodeBoolGate (C.gates[j]'hj)).length ∧
    ∀ r (hr : r < (encodeBoolGate (C.gates[j]'hj)).length),
      ds.getD (pos + r) 0 = (encodeBoolGate (C.gates[j]'hj))[r]'hr := by
  intro ds pos
  have hsplit : C.gates = C.gates.take j ++ (C.gates[j]'hj :: C.gates.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j C.gates, List.drop_eq_getElem_cons hj]
  have hds_eq : ds = ([w, C.numInputs, C.gates.length] ++
      (C.gates.take j).flatMap encodeBoolGate) ++
      (encodeBoolGate (C.gates[j]'hj) ++ (C.gates.drop (j + 1)).flatMap encodeBoolGate) := by
    have hfl : C.gates.flatMap encodeBoolGate = (C.gates.take j).flatMap encodeBoolGate ++
        (encodeBoolGate (C.gates[j]'hj) ++ (C.gates.drop (j + 1)).flatMap encodeBoolGate) := by
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]
    simp [ds, hfl]
  have hpre : ([w, C.numInputs, C.gates.length] ++
      (C.gates.take j).flatMap encodeBoolGate).length = pos := by simp [pos]; omega
  have hle : pos + (encodeBoolGate (C.gates[j]'hj)).length ≤ ds.length := by
    rw [hds_eq, List.length_append, hpre, List.length_append]; omega
  have hget (r : ℕ) (hr : r < (encodeBoolGate (C.gates[j]'hj)).length) :
      ds.getD (pos + r) 0 = (encodeBoolGate (C.gates[j]'hj))[r]'hr := by
    rw [hds_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpre]; omega),
      show pos + r - ([w, C.numInputs, C.gates.length] ++
        (C.gates.take j).flatMap encodeBoolGate).length = r by omega,
      List.getElem?_append_left hr, List.getElem?_eq_getElem hr]; rfl
  refine ⟨hle, ?_, hget⟩
  have h0 : ds.getD pos 0 = (encodeBoolGate (C.gates[j]'hj))[0]'(by
      cases C.gates[j]'hj with | const b => cases b <;> simp | _ => simp) := hget 0 _
  unfold gateStepLen; rw [h0]
  cases hg : C.gates[j]'hj with
  | const b => cases b <;> simp
  | input _ | not _ | and2 _ _ | or2 _ _ => simp
  | bigAnd gs | bigOr gs =>
    have hgs : gs.length ≤ ds.length := by simp [hg] at hle; omega
    have h1 := hget 1 (by simp [hg]); rw [h1]; simp [hg, Nat.min_eq_left hgs]; omega
private lemma bigGate_iff {gs : List ℕ} {j : ℕ} {f g : ℕ → Bool} {c : ℕ → ℕ}
    (hc : ∀ r (hr : r < gs.length), c r = gs[r]'hr) (hfg : ∀ x < j, f x = g x) :
    ((∀ r < gs.length, c r < j) ↔ ∀ x ∈ gs, x < j) ∧
    ((∀ x ∈ gs, x < j) →
      ((List.range gs.length).all fun r ↦ f (c r)) =
        (gs.all fun x ↦ if x < j then g x else false) ∧
      ((List.range gs.length).any fun r ↦ f (c r)) =
        (gs.any fun x ↦ if x < j then g x else false)) := by
  refine ⟨⟨fun h x hxm ↦ let ⟨r, hr, e⟩ := List.getElem_of_mem hxm; e ▸ hc r hr ▸ h r hr,
     fun h r hr ↦ hc r hr ▸ h _ (List.getElem_mem hr)⟩, fun hwf ↦ ⟨?_, ?_⟩⟩
  · apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h x hxm ↦ let ⟨r, hr, e⟩ := List.getElem_of_mem hxm
        by have hx := hwf _ hxm; have := h r hr; rw [hc r hr, e, hfg x hx] at this; simpa [hx],
      fun h r hr ↦ by have hx := hwf _ (List.getElem_mem hr)
                      rw [hc r hr, hfg gs[r] hx]; simpa [hx] using h gs[r] (List.getElem_mem hr)⟩
  · apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
    exact ⟨fun ⟨r, hr, hv⟩ ↦ ⟨gs[r], List.getElem_mem hr, by
        have hx := hwf _ (List.getElem_mem hr); rw [hc r hr, hfg gs[r] hx] at hv; simpa [hx]⟩,
      fun ⟨x, hxm, hv⟩ ↦ let ⟨r, hr, e⟩ := List.getElem_of_mem hxm
        ⟨r, hr, by have hx := hwf _ hxm; rw [hc r hr, e, hfg x hx]; simpa [hx] using hv⟩⟩
private lemma checkWCSGate_iff (C : BoolCircuit) (w k : ℕ) (W : List ℕ) (j : ℕ)
    (hj : j < C.gates.length)
    (hPj : W.getD (k + j) 0 = 3 + ((C.gates.take j).flatMap encodeBoolGate).length)
    (hprev : ∀ g < j, decide (W.getD (k + C.gates.length + 1 + g) 0 = 1) =
      C.evalGate (fun i ↦ (List.range k).any fun r ↦ decide (W.getD r 0 = i.val)) g) :
    let ds := [w, C.numInputs, C.gates.length] ++ C.gates.flatMap encodeBoolGate
    let x : Fin C.numInputs → Bool := fun i ↦ (List.range k).any fun r ↦ decide (W.getD r 0 = i.val)
    checkWCSGate ds W k C.gates.length j = true ↔
      W.getD (k + j + 1) 0 = 3 + ((C.gates.take (j + 1)).flatMap encodeBoolGate).length ∧
      (C.gates[j]'hj).IsWellFormedAt C.numInputs j ∧
      decide (W.getD (k + C.gates.length + 1 + j) 0 = 1) = C.evalGate x j := by
  intro ds x
  obtain ⟨hle, hstep, hget⟩ := wcs_ds_slice C w j hj
  have htake : 3 + ((C.gates.take (j + 1)).flatMap encodeBoolGate).length =
      3 + ((C.gates.take j).flatMap encodeBoolGate).length +
        (encodeBoolGate (C.gates[j]'hj)).length := by
    rw [List.take_succ_eq_append_getElem hj, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append]; omega
  have hread (g : ℕ) (hg : g < j) :
      decide (W.getD (k + C.gates.length + 1 + min g C.gates.length) 0 = 1) = C.evalGate x g := by
    rw [Nat.min_eq_left (by omega)]; exact hprev g hg
  have hpos_le : 3 + ((C.gates.take j).flatMap encodeBoolGate).length ≤ ds.length :=
    Nat.le_trans (Nat.le_add_right _ _) hle
  unfold checkWCSGate; dsimp only
  rw [hPj, Nat.min_eq_left hpos_le, hstep, htake]
  simp only [hpos_le, Bool.and_eq_true, decide_eq_true_eq, true_and]
  refine and_congr Iff.rfl ?_
  rw [BoolCircuit.evalGate_def, List.getElem?_eq_getElem hj]
  have h0 : ds.getD (3 + ((C.gates.take j).flatMap encodeBoolGate).length) 0 =
      (encodeBoolGate (C.gates[j]'hj))[0]'(by
        cases C.gates[j]'hj with | const b => cases b <;> simp | _ => simp) := hget 0 _
  rw [h0]
  cases hg : C.gates[j]'hj with
  | const b => cases b <;> simp
  | input i =>
    have h1 := hget 1 (by simp [hg]); have hds1 : ds.getD 1 0 = C.numInputs := rfl; rw [h1, hds1]
    simp only [hg, encodeBoolGate_input, List.getElem_cons_zero, List.getElem_cons_succ,
      show (2 = 0) = False by decide, show (2 = 1) = False by decide, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, BoolGate.isWellFormedAt_input]
    exact ⟨fun ⟨hi, e⟩ ↦ ⟨hi, by simp only [hi, ↓reduceDIte, x]; exact e⟩,
      fun ⟨hi, e⟩ ↦ ⟨hi, by simpa only [hi, ↓reduceDIte, x] using e⟩⟩
  | not g =>
    have h1 := hget 1 (by simp [hg]); rw [h1]
    simp only [hg, encodeBoolGate_not, List.getElem_cons_zero, List.getElem_cons_succ,
      show (3 = 0) = False by decide, show (3 = 1) = False by decide,
      show (3 = 2) = False by decide, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      BoolGate.isWellFormedAt_not]
    exact ⟨fun ⟨h1, e⟩ ↦ ⟨h1, by simp only [h1, ↓reduceDIte, ← hread g h1]; exact e⟩,
      fun ⟨h1, e⟩ ↦ ⟨h1, by simpa only [h1, ↓reduceDIte, ← hread g h1] using e⟩⟩
  | and2 g₁ g₂ =>
    have h1 := hget 1 (by simp [hg]); have h2 := hget 2 (by simp [hg]); rw [h1, h2]
    simp only [hg, encodeBoolGate_and2, List.getElem_cons_zero, List.getElem_cons_succ,
      show (4 = 0) = False by decide, show (4 = 1) = False by decide,
      show (4 = 2) = False by decide, show (4 = 3) = False by decide, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, BoolGate.isWellFormedAt_and2]
    exact ⟨fun ⟨⟨h1, h2⟩, e⟩ ↦ ⟨⟨h1, h2⟩, by
        simp only [h1, h2, ↓reduceDIte, ← hread g₁ h1, ← hread g₂ h2]; exact e⟩,
      fun ⟨⟨h1, h2⟩, e⟩ ↦ ⟨⟨h1, h2⟩, by
        simpa only [h1, h2, ↓reduceDIte, ← hread g₁ h1, ← hread g₂ h2] using e⟩⟩
  | or2 g₁ g₂ =>
    have h1 := hget 1 (by simp [hg]); have h2 := hget 2 (by simp [hg]); rw [h1, h2]
    simp only [hg, encodeBoolGate_or2, List.getElem_cons_zero, List.getElem_cons_succ,
      show (5 = 0) = False by decide, show (5 = 1) = False by decide,
      show (5 = 2) = False by decide, show (5 = 3) = False by decide,
      show (5 = 4) = False by decide, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      BoolGate.isWellFormedAt_or2]
    exact ⟨fun ⟨⟨h1, h2⟩, e⟩ ↦ ⟨⟨h1, h2⟩, by
        simp only [h1, h2, ↓reduceDIte, ← hread g₁ h1, ← hread g₂ h2]; exact e⟩,
      fun ⟨⟨h1, h2⟩, e⟩ ↦ ⟨⟨h1, h2⟩, by
        simpa only [h1, h2, ↓reduceDIte, ← hread g₁ h1, ← hread g₂ h2] using e⟩⟩
  | bigAnd gs =>
    have hgs_le : gs.length ≤ ds.length := by
      have hle' : 3 + ((C.gates.take j).flatMap encodeBoolGate).length +
          (encodeBoolGate (C.gates[j]'hj)).length ≤ ds.length := hle
      simp [hg] at hle'; omega
    have h1 := hget 1 (by simp [hg]); rw [h1]
    have h2 (r : ℕ) (hr : r < gs.length) :
        ds.getD (3 + ((C.gates.take j).flatMap encodeBoolGate).length + 2 + r) 0 = gs[r]'hr := by
      have := hget (2 + r) (by simp [hg]; omega)
      rw [Nat.add_assoc]; simpa [hg, ds, Nat.add_comm 2 r] using this
    obtain ⟨hwf_iff, hev⟩ := bigGate_iff (f := fun g ↦
      decide (W.getD (k + C.gates.length + 1 + min g C.gates.length) 0 = 1))
      (g := C.evalGate x) h2 hread
    simp only [hg, encodeBoolGate_bigAnd, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.min_eq_left hgs_le,
      show (6 = 0) = False by decide, show (6 = 1) = False by decide,
      show (6 = 2) = False by decide, show (6 = 3) = False by decide,
      show (6 = 4) = False by decide, show (6 = 5) = False by decide, ↓reduceIte, Bool.and_eq_true,
      List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq,
      BoolGate.isWellFormedAt_bigAnd]
    exact ⟨fun ⟨hw, e⟩ ↦ ⟨hwf_iff.mp hw, e.trans (hev (hwf_iff.mp hw)).1⟩,
      fun ⟨hw, e⟩ ↦ ⟨hwf_iff.mpr hw, e.trans (hev hw).1.symm⟩⟩
  | bigOr gs =>
    have hgs_le : gs.length ≤ ds.length := by
      have hle' : 3 + ((C.gates.take j).flatMap encodeBoolGate).length +
          (encodeBoolGate (C.gates[j]'hj)).length ≤ ds.length := hle
      simp [hg] at hle'; omega
    have h1 := hget 1 (by simp [hg]); rw [h1]
    have h2 (r : ℕ) (hr : r < gs.length) :
        ds.getD (3 + ((C.gates.take j).flatMap encodeBoolGate).length + 2 + r) 0 = gs[r]'hr := by
      have := hget (2 + r) (by simp [hg]; omega)
      rw [Nat.add_assoc]; simpa [hg, ds, Nat.add_comm 2 r] using this
    obtain ⟨hwf_iff, hev⟩ := bigGate_iff (f := fun g ↦
      decide (W.getD (k + C.gates.length + 1 + min g C.gates.length) 0 = 1))
      (g := C.evalGate x) h2 hread
    simp only [hg, encodeBoolGate_bigOr, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.min_eq_left hgs_le,
      show (7 = 0) = False by decide, show (7 = 1) = False by decide,
      show (7 = 2) = False by decide, show (7 = 3) = False by decide,
      show (7 = 4) = False by decide, show (7 = 5) = False by decide,
      show (7 = 6) = False by decide, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, decide_eq_true_eq, beq_iff_eq, BoolGate.isWellFormedAt_bigOr]
    exact ⟨fun ⟨hw, e⟩ ↦ ⟨hwf_iff.mp hw, e.trans (hev (hwf_iff.mp hw)).2⟩,
      fun ⟨hw, e⟩ ↦ ⟨hwf_iff.mpr hw, e.trans (hev hw).2.symm⟩⟩
section WCSPolyTime
variable {α' αΓ' : Type} {ea' : α' → List αΓ'} {fl : α' → List ℕ} {fi f g : α' → ℕ}
private lemma pgetB (hl : ComputableInPolyTime ea' encodeBinaryNatList fl)
    (hi : ComputableInPolyTime ea' unaryUnit fi) :
    ComputableInPolyTime ea' encodeBinaryNat (fun x ↦ (fl x).getD (fi x) 0) :=
  (hl.prodMk hi).comp computableInPolyTime_getD_binNatList
private lemma peqB (hf : ComputableInPolyTime ea' encodeBinaryNat f)
    (hg : ComputableInPolyTime ea' encodeBinaryNat g) :
    ComputableInPolyTime ea' encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binNat
private lemma pltB (hf : ComputableInPolyTime ea' encodeBinaryNat f)
    (hg : ComputableInPolyTime ea' encodeBinaryNat g) :
    ComputableInPolyTime ea' encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_binNat
private lemma pleB (hf : ComputableInPolyTime ea' encodeBinaryNat f)
    (hg : ComputableInPolyTime ea' encodeBinaryNat g) :
    ComputableInPolyTime ea' encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binNat
private lemma polyTime_gateStepLen :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun p ↦ gateStepLen p.1 p.2) := by
  let E := encodeProdList encodeBinaryNatList unaryUnit
  have hds := computableInPolyTime_fst encodeBinaryNatList unaryUnit
  have hpos := computableInPolyTime_snd encodeBinaryNatList unaryUnit
  have htag := pgetB hds hpos
  have hmin := ((pgetB hds (polyTime_add hpos (computableInPolyTime_const E unaryUnit 1))).prodMk
    (hds.comp computableInPolyTime_length_binNatList)).comp polyTime_minBinUnary
  have hle (c : ℕ) := pleB htag (computableInPolyTime_const E encodeBinaryNat c)
  exact ((hle 1).ite (computableInPolyTime_const E unaryUnit 1)
    ((hle 3).ite (computableInPolyTime_const E unaryUnit 2)
      ((hle 5).ite (computableInPolyTime_const E unaryUnit 3)
        (polyTime_add (computableInPolyTime_const E unaryUnit 2) hmin)))).of_eq fun _ ↦ by
    simp only [Function.comp_apply, gateStepLen, decide_eq_true_eq]
private lemma polyTime_checkWCSGate :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList (encodeProdList encodeBinaryNatList
        encodeBinaryNatList) unaryUnit) unaryUnit) unaryUnit)
      encodeBool (fun q ↦ checkWCSGate q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  let E0 := encodeProdList encodeBinaryNatList encodeBinaryNatList
  let E1 := encodeProdList E0 unaryUnit; let E2 := encodeProdList E1 unaryUnit
  let E := encodeProdList E2 unaryUnit; let Er := encodeProdList E unaryUnit
  have hds : ComputableInPolyTime E encodeBinaryNatList (fun q ↦ q.1.1.1.1) :=
    (computableInPolyTime_fst E2 _).comp ((computableInPolyTime_fst E1 _).comp
      ((computableInPolyTime_fst E0 _).comp (computableInPolyTime_fst _ _)))
  have hW : ComputableInPolyTime E encodeBinaryNatList (fun q ↦ q.1.1.1.2) :=
    (computableInPolyTime_fst E2 _).comp ((computableInPolyTime_fst E1 _).comp
      ((computableInPolyTime_fst E0 _).comp (computableInPolyTime_snd _ _)))
  have hk : ComputableInPolyTime E unaryUnit (fun q ↦ q.1.1.2) :=
    (computableInPolyTime_fst E2 _).comp ((computableInPolyTime_fst E1 _).comp
      (computableInPolyTime_snd E0 _))
  have hgC : ComputableInPolyTime E unaryUnit (fun q ↦ q.1.2) :=
    (computableInPolyTime_fst E2 _).comp (computableInPolyTime_snd E1 _)
  have hj : ComputableInPolyTime E unaryUnit Prod.snd := computableInPolyTime_snd E2 _
  have hdsL := hds.comp computableInPolyTime_length_binNatList
  have hposB := pgetB hW (polyTime_add hk hj)
  have hpos := (hposB.prodMk hdsL).comp polyTime_minBinUnary
  have hPos := (pleB hposB (hdsL.comp computableInPolyTime_unary_to_bin)).and
    (peqB (pgetB hW (polyTime_add (polyTime_add hk hj) (computableInPolyTime_const E unaryUnit 1)))
      ((polyTime_add hpos ((hds.prodMk hpos).comp polyTime_gateStepLen)).comp
        computableInPolyTime_unary_to_bin))
  have htag := pgetB hds hpos
  have ha1 := pgetB hds (polyTime_add hpos (computableInPolyTime_const E unaryUnit 1))
  have ha2 := pgetB hds (polyTime_add hpos (computableInPolyTime_const E unaryUnit 2))
  have hbase := polyTime_add (polyTime_add hk hgC) (computableInPolyTime_const E unaryUnit 1)
  have hvBit := peqB (pgetB hW (polyTime_add hbase hj))
    (computableInPolyTime_const E encodeBinaryNat 1)
  have hreadV {α' αΓ' : Type} [Finite αΓ'] {ea' : α' → List αΓ'} {fW : α' → List ℕ}
      {fbase fgC fg : α' → ℕ} (hW' : ComputableInPolyTime ea' encodeBinaryNatList fW)
      (hb' : ComputableInPolyTime ea' unaryUnit fbase)
      (hgC' : ComputableInPolyTime ea' unaryUnit fgC)
      (hg' : ComputableInPolyTime ea' encodeBinaryNat fg) :
      ComputableInPolyTime ea' encodeBool
        (fun x ↦ decide ((fW x).getD (fbase x + min (fg x) (fgC x)) 0 = 1)) :=
    peqB (pgetB hW' (polyTime_add hb' ((hg'.prodMk hgC').comp polyTime_minBinUnary)))
      (computableInPolyTime_const ea' encodeBinaryNat 1)
  have hjB := hj.comp computableInPolyTime_unary_to_bin
  have hfstE := computableInPolyTime_fst E unaryUnit
  have hsndE := computableInPolyTime_snd E unaryUnit
  have hinp := (pltB ha1 (pgetB hds (computableInPolyTime_const E unaryUnit 1))).and
    (hvBit.beq_bool (hk.exists_lt (peqB (pgetB (hfstE.comp hW) hsndE) (hfstE.comp ha1))))
  have hv1 := hreadV hW hbase hgC ha1; have hv2 := hreadV hW hbase hgC ha2
  have hlt1 := pltB ha1 hjB; have hlt2 := pltB ha2 hjB
  have hlen := (ha1.prodMk hdsL).comp polyTime_minBinUnary
  have hgChild := pgetB (hfstE.comp hds) (polyTime_add (polyTime_add (hfstE.comp hpos)
      (computableInPolyTime_const Er unaryUnit 2)) hsndE)
  have hBigWF := hlen.forall_lt (pltB hgChild (hfstE.comp hjB))
  have hChildV := hreadV (hfstE.comp hW) (hfstE.comp hbase) (hfstE.comp hgC) hgChild
  have heq (c : ℕ) := peqB htag (computableInPolyTime_const E encodeBinaryNat c)
  have hGate := (heq 0).ite (hvBit.beq_bool (computableInPolyTime_const E encodeBool false))
    ((heq 1).ite (hvBit.beq_bool (computableInPolyTime_const E encodeBool true))
      ((heq 2).ite hinp ((heq 3).ite (hlt1.and (hvBit.beq_bool hv1.not))
        ((heq 4).ite ((hlt1.and hlt2).and (hvBit.beq_bool (hv1.and hv2)))
          ((heq 5).ite ((hlt1.and hlt2).and (hvBit.beq_bool (hv1.or hv2)))
            (hBigWF.and ((heq 6).ite (hvBit.beq_bool (hlen.forall_lt hChildV))
              (hvBit.beq_bool (hlen.exists_lt hChildV)))))))))
  exact (hPos.and hGate).of_eq fun _ ↦ by
    simp only [Function.comp_apply, id_eq, checkWCSGate, decide_eq_true_eq]
end WCSPolyTime
private lemma wcsLanguage_mem_ParaNP (t d : ℕ) :
    wcsLanguage t d ∈ ParaNP encodeWCSBounded wcsBoundedParam := by
  let encPad := encodeProdList (encodeWCSBounded (t := t) (d := d)) unaryUnit
  let PadWCS : Set (WCSBoundedInstance t d × ℕ) :=
    {p | p.1.val.weight = p.2 ∧ p.1.val.circuit.HasWeightSatisfyingAssignment p.2}
  let toDS (I : WCSBoundedInstance t d) : List ℕ :=
    [I.val.weight, I.val.circuit.numInputs, I.val.circuit.gates.length] ++
      I.val.circuit.gates.flatMap encodeBoolGate
  let V : (WCSBoundedInstance t d × ℕ) × List Bool → Bool := fun q ↦
    let ds := toDS q.1.1; let k := q.1.2; let W := decodeBinaryNatList q.2
    let gC := min (ds.getD 2 0) ds.length
    decide (ds.getD 0 0 = k) && decide (0 < gC) &&
    ((List.range k).all fun i ↦ decide (W.getD i 0 < ds.getD 1 0)) &&
    ((List.range (k - 1)).all fun i ↦ decide (W.getD i 0 < W.getD (i + 1) 0)) &&
    decide (W.getD k 0 = 3) && decide (W.getD (k + gC + 1 + (gC - 1)) 0 = 1) &&
    ((List.range gC).all fun j ↦ checkWCSGate ds W k gC j)
  have hPadNP : InNP encPad PadWCS := by
    refine inNP_iff.mpr ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, V, ?_, ?_⟩
    · let E := encodeProdList encPad (id : List Bool → List Bool)
      let E2 := encodeProdList E unaryUnit
      have hI := (computableInPolyTime_fst encPad (id : List Bool → List Bool)).comp
        (computableInPolyTime_fst encodeWCSBounded unaryUnit)
      have hk := (computableInPolyTime_fst encPad (id : List Bool → List Bool)).comp
        (computableInPolyTime_snd encodeWCSBounded unaryUnit)
      have hW := (computableInPolyTime_snd encPad (id : List Bool → List Bool)).comp
        computableInPolyTime_decodeBinaryNatList
      have hds : ComputableInPolyTime E encodeBinaryNatList (fun q ↦ toDS q.1.1) :=
        computableInPolyTime_of_raw
          (hI.comp (computableInPolyTime_encode_raw encodeWCSBounded)) fun _ ↦ by simp [toDS]
      have hgC := ((pgetB hds (computableInPolyTime_const E unaryUnit 2)).prodMk
        (hds.comp computableInPolyTime_length_binNatList)).comp polyTime_minBinUnary
      have hcW := peqB (pgetB hds (computableInPolyTime_const E unaryUnit 0))
        (hk.comp computableInPolyTime_unary_to_bin)
      have hfstE := computableInPolyTime_fst E unaryUnit
      have hsndE := computableInPolyTime_snd E unaryUnit
      have hcSlt := hk.forall_lt (pltB (pgetB (hfstE.comp hW) hsndE)
        (pgetB (hfstE.comp hds) (computableInPolyTime_const E2 unaryUnit 1)))
      have hcSinc := (polyTime_sub hk (computableInPolyTime_const E unaryUnit 1)).forall_lt
        (pltB (pgetB (hfstE.comp hW) hsndE) (pgetB (hfstE.comp hW)
          (polyTime_add hsndE (computableInPolyTime_const E2 unaryUnit 1))))
      have hcP0 := peqB (pgetB hW hk) (computableInPolyTime_const E encodeBinaryNat 3)
      have hcOut := peqB (pgetB hW (polyTime_add (polyTime_add (polyTime_add hk hgC)
        (computableInPolyTime_const E unaryUnit 1))
        (polyTime_sub hgC (computableInPolyTime_const E unaryUnit 1))))
        (computableInPolyTime_const E encodeBinaryNat 1)
      have hcAll := hgC.forall_lt ((((((hfstE.comp hds).prodMk (hfstE.comp hW)).prodMk
        (hfstE.comp hk)).prodMk (hfstE.comp hgC)).prodMk hsndE).comp polyTime_checkWCSGate)
      exact (((((hcW.and (polyTime_lt (computableInPolyTime_const E unaryUnit 0) hgC)).and
        hcSlt).and hcSinc).and hcP0).and hcOut).and hcAll
    · intro ⟨I, k⟩; set C := I.val.circuit; set ds := toDS I
      have hgc : min ((toDS I).getD 2 0) (toDS I).length = C.gates.length :=
        Nat.min_eq_left (gates_length_le_ds C I.val.weight)
      constructor
      · rintro ⟨hw_eq, hsat⟩
        obtain ⟨hwf, x, hxcard, hxeval⟩ :=
          (BoolCircuit.hasWeightSatisfyingAssignment_iff _ _).mp hsat
        have hwf' := (BoolCircuit.isWellFormed_iff _).mp hwf
        let fset : Finset ℕ :=
          (Finset.univ.filter fun i : Fin C.numInputs ↦ x i = true).image Fin.val
        let S : List ℕ := fset.sort (· ≤ ·)
        have hSlen : S.length = k := by
          rw [Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective, hxcard]
        have hSmem (v : ℕ) : v ∈ S ↔ ∃ h : v < C.numInputs, x ⟨v, h⟩ = true := by
          simp only [S, Finset.mem_sort, fset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨fun ⟨⟨u, hu⟩, hx, h⟩ ↦ h ▸ ⟨hu, hx⟩, fun ⟨hv, hx⟩ ↦ ⟨⟨v, hv⟩, hx, rfl⟩⟩
        let P := (List.range (C.gates.length + 1)).map
          fun j ↦ 3 + ((C.gates.take j).flatMap encodeBoolGate).length
        let Vls := (List.range C.gates.length).map fun j ↦ if C.evalGate x j then 1 else 0
        let W := S ++ P ++ Vls
        have hPlen : P.length = C.gates.length + 1 := by simp [P]
        have hVlen : Vls.length = C.gates.length := by simp [Vls]
        have hWS (i : ℕ) (hi : i < k) : W.getD i 0 = S[i]'(by omega) := by
          simp only [W, List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : i < S.length),
            List.getElem?_eq_getElem (by omega : i < S.length), Option.getD_some]
        have hWP (j : ℕ) (hj : j ≤ C.gates.length) :
            W.getD (k + j) 0 = 3 + ((C.gates.take j).flatMap encodeBoolGate).length := by
          rw [show W = S ++ (P ++ Vls) by simp [W], List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), show k + j - S.length = j by omega,
            List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]; simp [P]
        have hWV (j : ℕ) (hj : j < C.gates.length) :
            W.getD (k + C.gates.length + 1 + j) 0 = if C.evalGate x j then 1 else 0 := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [hSlen, hPlen]; omega),
            show k + C.gates.length + 1 + j - (S ++ P).length = j by simp [hSlen, hPlen]; omega,
            List.getElem?_eq_getElem (by omega)]; simp [Vls]
        let w := encodeBinaryNatList W
        have hw_len : w.length ≤
            (Polynomial.C 16 * (Polynomial.X + 1) ^ 2).eval (encPad (I, k)).length := by
          let M := max C.numInputs (max ds.length 1)
          have hWle : ∀ v ∈ W, v ≤ M := fun v hv ↦ by
            simp only [W, List.mem_append] at hv; rcases hv with (h | h) | h
            · exact (Nat.le_of_lt ((hSmem v).mp h).1).trans (le_max_left _ _)
            · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
              have htake : (C.gates.take j).flatMap encodeBoolGate ++
                  (C.gates.drop j).flatMap encodeBoolGate = C.gates.flatMap encodeBoolGate := by
                rw [← List.flatMap_append, List.take_append_drop]
              have : 3 + ((C.gates.take j).flatMap encodeBoolGate).length ≤ ds.length := by
                have := congrArg List.length htake
                simp only [ds, toDS, C, List.length_append, List.length_cons,
                  List.length_nil] at this ⊢; omega
              exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
              split_ifs <;>
                exact (by omega : _ ≤ 1).trans ((le_max_right _ _).trans (le_max_right _ _))
          have hbd := length_encodeBinaryNatList_le_of_forall_le W M hWle
          have hds_le : ds.length ≤ (encodeWCSBounded I).length := by
            have hll : ∀ l : List ℕ, l.length ≤ (encodeBinaryNatList l).length := fun l ↦ by
              induction l with | nil => simp | cons _ _ ih => simp; omega
            simpa [ds, toDS] using hll (toDS I)
          have hnum_le : (encodeBinaryNat C.numInputs).length ≤ (encodeWCSBounded I).length := by
            simp [C]; omega
          have hMlen : (encodeBinaryNat M).length ≤ (encodeWCSBounded I).length + 1 := by
            have h1 := length_encodeBinaryNat_le_of_lt_two_pow 1 1 (by decide)
            have h2 :=
              length_encodeBinaryNat_le_of_lt_two_pow ds.length ds.length Nat.lt_two_pow_self
            dsimp only [M]
            rcases max_choice C.numInputs (max ds.length 1) with hM | hM
            · rw [hM]; omega
            · rw [hM]; rcases max_choice ds.length 1 with h' | h' <;> rw [h'] <;> omega
          have hWlen : W.length ≤ 2 * (encPad (I, k)).length + 1 := by
            have hcg : C.gates.length ≤ ds.length := gates_length_le_ds C I.val.weight
            simp only [W, List.length_append, List.length_map, hSlen, hPlen, hVlen, encPad,
              encodeProdList_apply, length_unaryUnit]; omega
          have hpad_ge : (encodeWCSBounded I).length ≤ (encPad (I, k)).length := by
            simp [encPad, encodeProdList_apply, length_unaryUnit]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, w]; nlinarith
        have hx_eq : (fun i : Fin C.numInputs ↦
            (List.range k).any fun r ↦ decide (W.getD r 0 = i.val)) = x := by
          funext i; apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
          exact ⟨fun ⟨r, hr, hri⟩ ↦ by
              rw [hWS r hr] at hri; exact ((hSmem i.val).mp (hri ▸ List.getElem_mem (by omega))).2,
            fun hxi ↦ let ⟨r, hr, hri⟩ := List.getElem_of_mem ((hSmem i.val).mpr ⟨i.isLt, hxi⟩)
              ⟨r, by omega, by rw [hWS r (by omega)]; exact hri⟩⟩
        have hSstrict : S.Pairwise (· < ·) :=
          ((fset.pairwise_sort (· ≤ ·)).and (fset.sort_nodup (· ≤ ·))).imp fun h ↦
            lt_of_le_of_ne h.1 h.2
        have hdec : decodeBinaryNatList w = W := decodeBinaryNatList_encodeBinaryNatList W
        refine ⟨w, hw_len, ?_⟩
        simp only [V, hdec, hgc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range]
        refine ⟨⟨⟨⟨⟨⟨hw_eq, List.length_pos_of_ne_nil hwf'.1⟩, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩,
          by simpa using hWP 0 (Nat.zero_le _)⟩, ?_⟩, fun j hj ↦ ?_⟩
        · rw [hWS i hi]; exact ((hSmem _).mp (List.getElem_mem (by omega))).1
        · rw [hWS i (by omega), hWS (i + 1) (by omega)]
          exact List.pairwise_iff_getElem.mp hSstrict i (i + 1) (by omega) (by omega) (by omega)
        · rw [hWV (C.gates.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hwf'.1) Nat.one_pos)]
          simpa [BoolCircuit.eval_apply] using hxeval
        · exact (checkWCSGate_iff C I.val.weight k W j hj (hWP j (by omega)) fun g hg ↦ by
            rw [hx_eq, hWV g (by omega)]; cases C.evalGate x g <;> rfl).mpr
            ⟨by simpa [Nat.add_assoc] using hWP (j + 1) (by omega), hwf'.2 j hj,
             by rw [hx_eq, hWV j hj]; cases C.evalGate x j <;> rfl⟩
      · rintro ⟨w, _, hV⟩
        set W := decodeBinaryNatList w
        simp only [V, hgc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range] at hV
        obtain ⟨⟨⟨⟨⟨⟨hw_eq, hgpos⟩, hSlt⟩, hSinc⟩, hP0⟩, hOut⟩, hAll⟩ := hV
        let x : Fin C.numInputs → Bool :=
          fun i ↦ (List.range k).any fun r ↦ decide (W.getD r 0 = i.val)
        have hind : ∀ j, (hj : j ≤ C.gates.length) →
            W.getD (k + j) 0 = 3 + ((C.gates.take j).flatMap encodeBoolGate).length ∧
            ∀ g (hg : g < j), (C.gates[g]'(by omega)).IsWellFormedAt C.numInputs g ∧
              decide (W.getD (k + C.gates.length + 1 + g) 0 = 1) = C.evalGate x g := by
          intro j; induction j with
          | zero => intro _; exact ⟨by simpa using hP0, fun _ h ↦ by omega⟩
          | succ m ih =>
            intro hm; obtain ⟨hPm, hprev⟩ := ih (by omega)
            obtain ⟨hPm1, hwfm, hevm⟩ := (checkWCSGate_iff C I.val.weight k W m (by omega) hPm
              fun g hg ↦ (hprev g hg).2).mp (hAll m (by omega))
            refine ⟨by simpa [Nat.add_assoc] using hPm1, fun g hg ↦ ?_⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hg) with hlt | rfl
            exacts [hprev g hlt, ⟨hwfm, hevm⟩]
        have hmono : ∀ a b : ℕ, a < b → b < k → W.getD a 0 < W.getD b 0 := fun a b hab hbk ↦ by
          induction b, hab using Nat.le_induction with
          | base => exact hSinc a (by omega)
          | succ m _ ih => exact (ih (by omega)).trans (hSinc m (by omega))
        let emb : Fin k → Fin C.numInputs := fun r ↦ ⟨W.getD r.val 0, hSlt r.val r.isLt⟩
        have hemb_inj : Function.Injective emb := fun a b h ↦ by
          have hv : W.getD a.val 0 = W.getD b.val 0 := congrArg Fin.val h
          rcases lt_trichotomy a.val b.val with hlt | heq | hgt
          · exact absurd hv (ne_of_lt (hmono _ _ hlt b.isLt))
          · exact Fin.ext heq
          · exact absurd hv.symm (ne_of_lt (hmono _ _ hgt a.isLt))
        have hcard : (Finset.univ.filter fun i : Fin C.numInputs ↦ x i = true).card = k := by
          have hset : Finset.univ.filter (fun i : Fin C.numInputs ↦ x i = true) =
              Finset.univ.image emb := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              x, List.any_eq_true, List.mem_range, decide_eq_true_eq]
            exact ⟨fun ⟨r, hr, hri⟩ ↦ ⟨⟨r, hr⟩, Fin.ext hri⟩,
              fun ⟨r, hr⟩ ↦ ⟨r.val, r.isLt, congrArg Fin.val hr⟩⟩
          rw [hset, Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
        have hres := (hind C.gates.length le_rfl).2
        have hlast := (hres (C.gates.length - 1) (Nat.sub_lt hgpos Nat.one_pos)).2
        rw [decide_eq_true hOut] at hlast
        exact ⟨hw_eq, (BoolCircuit.hasWeightSatisfyingAssignment_iff _ _).mpr
          ⟨(BoolCircuit.isWellFormed_iff _).mpr
            ⟨List.ne_nil_of_length_pos hgpos, fun j hj ↦ (hres j hj).1⟩, x, hcard,
            (BoolCircuit.eval_apply C x).trans hlast.symm⟩⟩
  have hwtU : ComputableInFPTTime (encodeWCSBounded (t := t) (d := d)) unaryUnit wcsBoundedParam
      (fun I ↦ I.val.weight) :=
    ComputableInFPTTime.toUnary_of_le
      (((computableInPolyTime_of_raw (computableInPolyTime_encode_raw encodeWCSBounded)
        (f := toDS) fun _ ↦ by simp [toDS]).comp
        computableInPolyTime_headD_binNatList).computableInFPTTime)
      Computable.id (fun I ↦ (wcsBoundedParam_apply I).ge)
  exact ⟨WCSBoundedInstance t d × ℕ, Bool ⊕ Unit, inferInstance, encPad, PadWCS, hPadNP,
    fptReducible_iff.mpr ⟨fun I ↦ (I, I.val.weight), fun _ ↦ 0,
      (computableInPolyTime_id encodeWCSBounded).computableInFPTTime.prodMk hwtU,
      Computable.const 0, fun _ ↦ le_rfl, fun I ↦
        ⟨fun h ↦ ⟨rfl, (mem_wcsLanguage_iff I).mp h⟩, fun h ↦ (mem_wcsLanguage_iff I).mpr h.2⟩⟩⟩
/-- Every level `W[t]` of the `W`-hierarchy is contained in `ParaNP`. -/
theorem W_subset_ParaNP (t : ℕ) : W t ea κA ⊆ ParaNP ea κA := fun _ h ↦
  let ⟨d, hd⟩ := inW_iff.mp h; mem_ParaNP_of_fptReducible hd (wcsLanguage_mem_ParaNP t d)
/-! ### 5. Nondeterministic verifiers in FPT time (`para-NP`) -/
/-- Nondeterministic decision predicate within a time/guess budget `t : α → ℕ`. -/
@[expose] def NondetDecidesInTime {α αΓ : Type} (ea : α → List αΓ) (A : Set α) (t : α → ℕ)
    (V : α × List Bool → Bool) : Prop :=
  ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
    ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length ≤ t a ∧ V (a, w) = true
/-- Every problem decided by a nondeterministic verifier within an fpt-computable unary clock `t`
belongs to `ParaNP` (Flum and Grohe, Definition 2.11). -/
theorem mem_ParaNP_of_ntm_decidesInTime [Finite αΓ] {t : α → ℕ}
    (ht : ComputableInFPTTime ea unaryUnit κA t) {V : α × List Bool → Bool}
    (hdec : NondetDecidesInTime ea A t V) : A ∈ ParaNP ea κA := by
  let encPad := encodeProdList ea unaryUnit
  let PadA : Set (α × ℕ) := {p | ∃ w : List Bool, w.length ≤ p.2 ∧ V (p.1, w) = true}
  let V' : (α × ℕ) × List Bool → Bool := fun q ↦ decide (q.2.length ≤ q.1.2) && V (q.1.1, q.2)
  have hV' : ComputableInPolyTime (encodeProdList encPad (id : List Bool → List Bool))
      encodeBool V' := by
    have hfst := computableInPolyTime_fst encPad (id : List Bool → List Bool)
    have hsnd := computableInPolyTime_snd encPad (id : List Bool → List Bool)
    exact (polyTime_le (hsnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (hfst.comp (computableInPolyTime_snd ea unaryUnit))).and
      (((hfst.comp (computableInPolyTime_fst ea unaryUnit)).prodMk hsnd).comp hdec.1)
  have hPadNP : InNP encPad PadA := by
    refine inNP_iff.mpr ⟨Polynomial.X, V', hV', fun ⟨a, m⟩ ↦ ?_⟩
    simp only [PadA, Set.mem_ofPred_eq, V', Bool.and_eq_true, decide_eq_true_eq, Polynomial.eval_X]
    refine ⟨fun ⟨w, hw, hVw⟩ ↦ ⟨w, hw.trans ?_, hw, hVw⟩, fun ⟨w, _, hw, hVw⟩ ↦ ⟨w, hw, hVw⟩⟩
    simp [encPad, encodeProdList_apply, length_unaryUnit]
  exact ⟨α × ℕ, αΓ ⊕ Unit, inferInstance, encPad, PadA, hPadNP,
    fptReducible_iff.mpr ⟨fun a ↦ (a, t a), fun _ ↦ 0,
      (computableInPolyTime_id ea).computableInFPTTime.prodMk ht,
      Computable.const 0, fun _ ↦ le_rfl, fun a ↦ hdec.2 a⟩⟩
/-! ### 6. `para-NP`-hardness, Flum–Grohe slice theorem, and `XP`/`FPT` collapse -/
/-- `(B, κB)` is `para-NP`-hard iff canonical `3-SAT` (constant parameter) fpt-reduces to it. -/
theorem paraNPHard_iff_fptReducible_SAT :
    ParaNPHard eb κB B ↔ FPTReducible encodeThreeSAT eb (fun _ ↦ 0) κB threeSATLanguage B :=
  ⟨fun h ↦ h encodeThreeSAT (fun _ ↦ 0) threeSATLanguage (NP_subset_ParaNP threeSATLanguage_inNP),
    fun h _ _ _ _ _ hA ↦ (mem_ParaNP_iff_fptReducible_SAT.mp hA).trans h⟩
/-- **Flum–Grohe Slice Hardness (bounded parameter)** (Flum and Grohe, 2006, Theorem 2.14). -/
theorem ParaNPHard.of_bounded_param_reduction (hHard : NPHard ea A) {f : α → β} {K : ℕ}
    (hf : ComputableInPolyTime ea eb f) (hκ : ∀ a, κB (f a) ≤ K)
    (hfAB : ∀ a, a ∈ A ↔ f a ∈ B) : ParaNPHard eb κB B := by
  obtain ⟨g, hg, hgA⟩ := polyTimeManyOneReducible_iff.mp
    (hHard encodeThreeSAT threeSATLanguage threeSATLanguage_inNP)
  exact paraNPHard_iff_fptReducible_SAT.mpr
    (FPTReducible.of_polyTime (hg.comp hf) (Computable.const K) (fun Φ ↦ hκ (g Φ))
      fun Φ ↦ (hgA Φ).trans (hfAB (g Φ)))
/-- **Flum–Grohe Slice Hardness (constant parameter)** (Flum and Grohe, 2006, Theorem 2.14). -/
theorem ParaNPHard.of_const_param_reduction (hHard : NPHard ea A) {f : α → β} {k : ℕ}
    (hf : ComputableInPolyTime ea eb f) (hκ : ∀ a, κB (f a) = k)
    (hfAB : ∀ a, a ∈ A ↔ f a ∈ B) : ParaNPHard eb κB B :=
  ParaNPHard.of_bounded_param_reduction hHard hf (fun a ↦ (hκ a).le) hfAB
/-- **Flum–Grohe Slice Theorem** (Flum and Grohe, 2006, Theorem 2.14). -/
theorem ParaNPHard.of_slice_npHard {γ γΓ : Type} {ec : γ → List γΓ} {sliceSet : Set γ}
    (hHard : NPHard ec sliceSet) (embed : γ → β) {k : ℕ}
    (hembed : ComputableInPolyTime ec eb embed) (hκ : ∀ x, κB (embed x) = k)
    (hmem : ∀ x, x ∈ sliceSet ↔ embed x ∈ B) : ParaNPHard eb κB B :=
  ParaNPHard.of_const_param_reduction hHard hembed hκ hmem
private theorem ParaNPHard.of_filter_slice [Finite βΓ] {P : ℕ → Bool} {K : ℕ}
    (hP : ComputableInPolyTime encodeBinaryNat encodeBool P) (hPK : ∀ n, P n = true → n ≤ K)
    (hκ_poly : ComputableInPolyTime eb encodeBinaryNat κB) (hno : ∃ b₀ : β, b₀ ∉ B)
    (hslice : NPHard eb {b | b ∈ B ∧ P (κB b) = true}) : ParaNPHard eb κB B := by
  obtain ⟨b₀, hb₀⟩ := hno
  obtain ⟨g, hg, hgS⟩ := polyTimeManyOneReducible_iff.mp
    (hslice encodeThreeSAT threeSATLanguage threeSATLanguage_inNP)
  have hr : ComputableInPolyTime encodeThreeSAT eb (fun Φ ↦ if P (κB (g Φ)) then g Φ else b₀) :=
    ((hg.comp hκ_poly).comp hP).ite hg (computableInPolyTime_const encodeThreeSAT eb b₀)
  refine ParaNPHard.of_bounded_param_reduction threeSAT_npHard hr (K := max K (κB b₀))
    (fun Φ ↦ by split_ifs with h; exacts [(hPK _ h).trans (le_max_left _ _), le_max_right _ _])
    (fun Φ ↦ by rw [hgS Φ]; split_ifs with h
                · simp only [Set.mem_ofPred_eq, h, and_true]
                · simp only [Set.mem_ofPred_eq, h, Bool.false_eq_true, and_false, hb₀])
/-- **Flum–Grohe Slice Hardness (bounded-slice form)** (Flum and Grohe, 2006, Theorem 2.14). -/
theorem ParaNPHard.of_bounded_slice_npHard [Finite βΓ] {k₀ : ℕ}
    (hκ_poly : ComputableInPolyTime eb encodeBinaryNat κB)
    (hno : ∃ b₀ : β, b₀ ∉ B) (hslice : NPHard eb (B ∩ {b | κB b ≤ k₀})) : ParaNPHard eb κB B :=
  ParaNPHard.of_filter_slice (P := fun n ↦ decide (n ≤ k₀))
    (pleB (computableInPolyTime_id encodeBinaryNat)
      (computableInPolyTime_const encodeBinaryNat encodeBinaryNat k₀))
    (fun _ h ↦ decide_eq_true_eq.mp h) hκ_poly hno
    (by simpa only [Set.inter_def, Set.mem_ofPred_eq, decide_eq_true_eq] using hslice)
/-- **Flum–Grohe Slice Hardness (exact-slice form)** (Flum and Grohe, 2006, Theorem 2.14). -/
theorem ParaNPHard.of_paramSlice_npHard [Finite βΓ] {k : ℕ}
    (hκ_poly : ComputableInPolyTime eb encodeBinaryNat κB)
    (hno : ∃ b₀ : β, b₀ ∉ B) (hslice : NPHard eb (paramSlice κB B k)) : ParaNPHard eb κB B :=
  ParaNPHard.of_filter_slice (P := fun n ↦ decide (n = k))
    (peqB (computableInPolyTime_id encodeBinaryNat)
      (computableInPolyTime_const encodeBinaryNat encodeBinaryNat k))
    (fun _ h ↦ (decide_eq_true_eq.mp h).le) hκ_poly hno
    (by simpa only [paramSlice, decide_eq_true_eq] using hslice)
/-- **Collapse from `XP`** (Flum and Grohe, 2006, Corollary 2.13). -/
theorem ParaNPHard.pEqNP_of_mem_XP (hHard : ParaNPHard eb κB B) (hXP : B ∈ XP eb κB) : PEqNP :=
  pEqNP_iff_ThreeSAT_mem_P.mpr <|
    (XP_eq_P_of_le (ea := encodeThreeSAT) (κ := fun _ ↦ 0) (K := 0) fun _ ↦ le_rfl) ▸
      FPTReducible.mem_XP (paraNPHard_iff_fptReducible_SAT.mp hHard) hXP
/-- If a `para-NP`-hard problem belongs to `FPT`, then `P = NP`. -/
theorem ParaNPHard.pEqNP_of_mem_FPT (hHard : ParaNPHard eb κB B) (hFPT : B ∈ FPT eb κB) : PEqNP :=
  hHard.pEqNP_of_mem_XP (FPT_subset_XP hFPT)
/-- Assuming `¬ PEqNP`, no `para-NP`-hard problem belongs to `XP`. -/
theorem ParaNPHard.notMem_XP (hHard : ParaNPHard eb κB B) (hne : ¬ PEqNP) : B ∉ XP eb κB :=
  fun hXP ↦ hne (hHard.pEqNP_of_mem_XP hXP)
/-- Assuming `¬ PEqNP`, no `para-NP`-hard problem belongs to `FPT`. -/
theorem ParaNPHard.notMem_FPT (hHard : ParaNPHard eb κB B) (hne : ¬ PEqNP) : B ∉ FPT eb κB :=
  fun hFPT ↦ hne (hHard.pEqNP_of_mem_FPT hFPT)
/-- A `para-NP`-complete problem belongs to `FPT` if and only if `P = NP`. -/
theorem ParaNPComplete.mem_FPT_iff_pEqNP (hB : ParaNPComplete eb κB B) : B ∈ FPT eb κB ↔ PEqNP :=
  ⟨hB.2.pEqNP_of_mem_FPT, fun hEq ↦
    InFPT.of_fptReducible (mem_ParaNP_iff_fptReducible_SAT.mp hB.1)
      (InP.inFPT (pEqNP_iff_ThreeSAT_mem_P.mp hEq))⟩
/-- A `para-NP`-complete problem belongs to `XP` if and only if `P = NP`. -/
theorem ParaNPComplete.mem_XP_iff_pEqNP (hB : ParaNPComplete eb κB B) : B ∈ XP eb κB ↔ PEqNP :=
  ⟨hB.2.pEqNP_of_mem_XP, fun hEq ↦ FPT_subset_XP (hB.mem_FPT_iff_pEqNP.mpr hEq)⟩
end ParaNPAPI

/-! ### 7. Minimization gap problems and multiplicative inapproximability -/

namespace PromiseProblem

/-- Minimization gap promise problem `gapMin opt lo hi`. -/
@[expose] def gapMin {α : Type} (opt lo hi : α → ℝ) : PromiseProblem α where
  yes := {x | opt x ≤ lo x}
  no := {x | hi x ≤ opt x ∧ lo x < hi x}
  disjoint := Set.disjoint_left.mpr fun _ hy hn ↦ not_lt.mpr (hn.1.trans hy) hn.2
/-- Polynomial-time many-one reduction between promise problems. -/
def PolyTimeReducible {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (X : PromiseProblem α) (Y : PromiseProblem β) : Prop :=
  ∃ f : α → β, ComputableInPolyTime ea eb f ∧ Set.MapsTo f X.yes Y.yes ∧ Set.MapsTo f X.no Y.no
/-- Transitivity of polynomial-time promise reductions. -/
theorem PolyTimeReducible.trans {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {X : PromiseProblem α} {Y : PromiseProblem β} {Z : PromiseProblem γ}
    (hXY : PolyTimeReducible ea eb X Y) (hYZ : PolyTimeReducible eb ec Y Z) :
    PolyTimeReducible ea ec X Z :=
  let ⟨f, hf, hfy, hfn⟩ := hXY; let ⟨g, hg, hgy, hgn⟩ := hYZ
  ⟨g ∘ f, hf.comp hg, hgy.comp hfy, hgn.comp hfn⟩
/-- Universal `NP`-hardness of a promise problem `Y` under polynomial-time promise reductions. -/
def NPHard {β βΓ : Type} (eb : β → List βΓ) (Y : PromiseProblem β) : Prop :=
  ∀ ⦃α αΓ : Type⦄ [Finite αΓ] (ea : α → List αΓ) (A : Set α),
    InNP ea A → PolyTimeReducible ea eb (ofSet A) Y
/-- If an `NP`-hard promise problem belongs to `PromiseP`, then `P = NP`. -/
theorem NPHard.pEqNP_of_mem_PromiseP {β βΓ : Type} {eb : β → List βΓ} {Y : PromiseProblem β}
    (hHard : NPHard eb Y) (hP : Y ∈ PromiseP eb) : PEqNP := by
  obtain ⟨S, hSP, hyes, hno⟩ := hP; obtain ⟨g, hgS, hgP⟩ := inP_iff.mp hSP
  obtain ⟨f, hf, hfy, hfn⟩ := hHard encodeThreeSAT threeSATLanguage threeSATLanguage_inNP
  refine pEqNP_iff_ThreeSAT_mem_P.mpr (inP_iff.mpr ⟨g ∘ f, fun Φ ↦ ?_, hf.comp hgP⟩)
  exact ⟨fun hΦ ↦ (hgS (f Φ)).mp (hyes (hfy hΦ)),
    fun hgf ↦ by by_contra hnot; exact hno (hfn hnot) ((hgS (f Φ)).mpr hgf)⟩
end PromiseProblem
/-- Polynomial-time multiplicative `c`-approximation for a minimization objective `opt`. -/
def IsPolyTimeMinApprox {α αΓ : Type} (ea : α → List αΓ) (opt alg : α → ℕ) (c : ℝ) : Prop :=
  ComputableInPolyTime ea encodeBinaryNat alg ∧
    ∀ x, opt x ≤ alg x ∧ (alg x : ℝ) ≤ c * (opt x : ℝ)
/-- Characterization of `IsPolyTimeMinApprox`. -/
theorem isPolyTimeMinApprox_iff {α αΓ : Type} {ea : α → List αΓ} {opt alg : α → ℕ} {c : ℝ} :
    IsPolyTimeMinApprox ea opt alg c ↔
      ComputableInPolyTime ea encodeBinaryNat alg ∧
        ∀ x, opt x ≤ alg x ∧ (alg x : ℝ) ≤ c * (opt x : ℝ) := Iff.rfl
/-- Strict polynomial-time multiplicative `c`-approximation for a minimization objective `opt`. -/
def IsStrictPolyTimeMinApprox {α αΓ : Type} (ea : α → List αΓ) (opt alg : α → ℕ) (c : ℝ) : Prop :=
  ComputableInPolyTime ea encodeBinaryNat alg ∧
    ∀ x, opt x ≤ alg x ∧ (alg x : ℝ) ≤ c * (opt x : ℝ) ∧
      (0 < opt x → (alg x : ℝ) < c * (opt x : ℝ))
/-- Characterization of `IsStrictPolyTimeMinApprox`. -/
theorem isStrictPolyTimeMinApprox_iff {α αΓ : Type} {ea : α → List αΓ} {opt alg : α → ℕ} {c : ℝ} :
    IsStrictPolyTimeMinApprox ea opt alg c ↔
      ComputableInPolyTime ea encodeBinaryNat alg ∧
        ∀ x, opt x ≤ alg x ∧ (alg x : ℝ) ≤ c * (opt x : ℝ) ∧
          (0 < opt x → (alg x : ℝ) < c * (opt x : ℝ)) := Iff.rfl
/-- Every strict polynomial-time `c`-approximation is a non-strict `c`-approximation. -/
theorem IsStrictPolyTimeMinApprox.isPolyTimeMinApprox {α αΓ : Type} {ea : α → List αΓ}
    {opt alg : α → ℕ} {c : ℝ} (h : IsStrictPolyTimeMinApprox ea opt alg c) :
    IsPolyTimeMinApprox ea opt alg c := ⟨h.1, fun x ↦ ⟨(h.2 x).1, (h.2 x).2.1⟩⟩
/-- Monotonicity of `IsPolyTimeMinApprox` in the approximation factor `c`. -/
@[gcongr]
theorem IsPolyTimeMinApprox.mono {α αΓ : Type} {ea : α → List αΓ} {opt alg : α → ℕ} {c₁ c₂ : ℝ}
    (h : IsPolyTimeMinApprox ea opt alg c₁) (hc : c₁ ≤ c₂) : IsPolyTimeMinApprox ea opt alg c₂ :=
  ⟨h.1, fun x ↦ ⟨(h.2 x).1, (h.2 x).2.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))⟩⟩
/-- Monotonicity of `IsStrictPolyTimeMinApprox` in the approximation factor `c`. -/
@[gcongr]
theorem IsStrictPolyTimeMinApprox.mono {α αΓ : Type} {ea : α → List αΓ} {opt alg : α → ℕ}
    {c₁ c₂ : ℝ} (h : IsStrictPolyTimeMinApprox ea opt alg c₁) (hc : c₁ ≤ c₂) :
    IsStrictPolyTimeMinApprox ea opt alg c₂ :=
  ⟨h.1, fun x ↦ ⟨(h.2 x).1, (h.2 x).2.1.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)),
    fun hpos ↦ lt_of_lt_of_le ((h.2 x).2.2 hpos)
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))⟩⟩
/-- **Gap Promise `NP`-Hardness** from an integer-gap `[a, a + 1]` reduction. -/
theorem gapMin_npHard_of_nat_gap_reduction {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {A : Set α} (hHard : NPHard ea A) {opt : β → ℕ} {a : ℕ}
    {f : α → β} (hf : ComputableInPolyTime ea eb f)
    (hyes : ∀ x ∈ A, opt (f x) ≤ a) (hno : ∀ x, x ∉ A → a + 1 ≤ opt (f x)) :
    PromiseProblem.NPHard eb
      (PromiseProblem.gapMin (fun b ↦ (opt b : ℝ)) (fun _ ↦ (a : ℝ))
        (fun _ ↦ ((a + 1 : ℕ) : ℝ))) := by
  intro γ γΓ _ ec C hC
  obtain ⟨g, hg, hgC⟩ := polyTimeManyOneReducible_iff.mp (hHard ec C hC)
  exact ⟨f ∘ g, hg.comp hf,
    fun c hc ↦ by dsimp [PromiseProblem.gapMin]; exact Nat.cast_le.mpr (hyes (g c) ((hgC c).mp hc)),
    fun c hc ↦ by
      dsimp [PromiseProblem.gapMin]
      exact ⟨Nat.cast_le.mpr (hno (g c) fun h ↦ hc ((hgC c).mpr h)),
        Nat.cast_lt.mpr (Nat.lt_succ_self a)⟩⟩
section GapApprox
variable {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} {opt alg : β → ℕ} {a : ℕ}
private theorem gapMin_mem_PromiseP_of_alg (halg : ComputableInPolyTime eb encodeBinaryNat alg)
    (hlb : ∀ b, opt b ≤ alg b) (hy : ∀ b, opt b ≤ a → alg b ≤ a) :
    PromiseProblem.gapMin (fun b ↦ (opt b : ℝ)) (fun _ ↦ (a : ℝ))
      (fun _ ↦ ((a + 1 : ℕ) : ℝ)) ∈ PromiseP eb :=
  ⟨{b | decide (alg b ≤ a) = true}, inP_iff.mpr ⟨fun b ↦ decide (alg b ≤ a), fun _ ↦ Iff.rfl,
      pleB halg (computableInPolyTime_const eb encodeBinaryNat a)⟩,
    fun b h ↦ by dsimp [PromiseProblem.gapMin] at h; simp [hy b (Nat.cast_le.mp h)],
    fun b h ↦ by dsimp [PromiseProblem.gapMin] at h
                 simp [Nat.not_le.mpr ((Nat.cast_le.mp h.1).trans (hlb b))]⟩
/-- A `c`-approximation (`c < (a + 1) / a`, `0 < a`) solves `gapMin` in `PromiseP`. -/
theorem gapMin_mem_PromiseP_of_isPolyTimeMinApprox (ha : 0 < a)
    {c : ℝ} (hc : c < ((a + 1 : ℕ) : ℝ) / (a : ℝ)) (happrox : IsPolyTimeMinApprox eb opt alg c) :
    PromiseProblem.gapMin (fun b ↦ (opt b : ℝ)) (fun _ ↦ (a : ℝ))
      (fun _ ↦ ((a + 1 : ℕ) : ℝ)) ∈ PromiseP eb :=
  gapMin_mem_PromiseP_of_alg happrox.1 (fun b ↦ (happrox.2 b).1) fun b hy ↦ by
    by_cases hc0 : c ≤ 0
    · have h0 := (happrox.2 b).2.trans (mul_nonpos_of_nonpos_of_nonneg hc0 (Nat.cast_nonneg _))
      have : alg b = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
      omega
    · have har : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      have hlt : (alg b : ℝ) < ((a + 1 : ℕ) : ℝ) := ((happrox.2 b).2.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) (lt_of_not_ge hc0).le)).trans_lt
        ((mul_lt_mul_of_pos_right hc har).trans_eq (div_mul_cancel₀ _ har.ne'))
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
/-- A strict `((a + 1) / a)`-approximation (`0 < a`) solves `gapMin` in `PromiseP`. -/
theorem gapMin_mem_PromiseP_of_isStrictPolyTimeMinApprox (ha : 0 < a)
    (happrox : IsStrictPolyTimeMinApprox eb opt alg (((a + 1 : ℕ) : ℝ) / (a : ℝ))) :
    PromiseProblem.gapMin (fun b ↦ (opt b : ℝ)) (fun _ ↦ (a : ℝ))
      (fun _ ↦ ((a + 1 : ℕ) : ℝ)) ∈ PromiseP eb :=
  gapMin_mem_PromiseP_of_alg happrox.1 (fun b ↦ (happrox.2 b).1) fun b hy ↦ by
    rcases Nat.eq_zero_or_pos (opt b) with h0 | hpos
    · have hle0 : (alg b : ℝ) ≤ 0 := by simpa [h0] using (happrox.2 b).2.1
      have : alg b = 0 := by exact_mod_cast le_antisymm hle0 (Nat.cast_nonneg _)
      omega
    · have har : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      have hlt : (alg b : ℝ) < ((a + 1 : ℕ) : ℝ) := ((happrox.2 b).2.2 hpos).trans_le
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) (by positivity)).trans_eq
          (div_mul_cancel₀ _ har.ne'))
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
/-- `NP`-hard `gapMin` with a `c`-approximation (`c < (a + 1) / a`) implies `P = NP`. -/
theorem pEqNP_of_isPolyTimeMinApprox_of_gap_reduction (ha : 0 < a)
    (hGap : PromiseProblem.NPHard eb (PromiseProblem.gapMin (fun b ↦ (opt b : ℝ))
      (fun _ ↦ (a : ℝ)) (fun _ ↦ ((a + 1 : ℕ) : ℝ))))
    {c : ℝ} (hc : c < ((a + 1 : ℕ) : ℝ) / (a : ℝ)) (h : IsPolyTimeMinApprox eb opt alg c) :
    PEqNP := hGap.pEqNP_of_mem_PromiseP (gapMin_mem_PromiseP_of_isPolyTimeMinApprox ha hc h)
/-- Contrapositive inapproximability for `c < (a + 1) / a` under `¬ PEqNP`. -/
theorem not_isPolyTimeMinApprox_of_gap_reduction (ha : 0 < a)
    (hGap : PromiseProblem.NPHard eb (PromiseProblem.gapMin (fun b ↦ (opt b : ℝ))
      (fun _ ↦ (a : ℝ)) (fun _ ↦ ((a + 1 : ℕ) : ℝ))))
    {c : ℝ} (hc : c < ((a + 1 : ℕ) : ℝ) / (a : ℝ)) (hne : ¬ PEqNP) :
    ¬ IsPolyTimeMinApprox eb opt alg c :=
  fun h ↦ hne (pEqNP_of_isPolyTimeMinApprox_of_gap_reduction ha hGap hc h)
/-- `NP`-hard `gapMin` with a strict `((a + 1) / a)`-approximation implies `P = NP`. -/
theorem pEqNP_of_isStrictPolyTimeMinApprox_of_gap_reduction (ha : 0 < a)
    (hGap : PromiseProblem.NPHard eb (PromiseProblem.gapMin (fun b ↦ (opt b : ℝ))
      (fun _ ↦ (a : ℝ)) (fun _ ↦ ((a + 1 : ℕ) : ℝ))))
    (h : IsStrictPolyTimeMinApprox eb opt alg (((a + 1 : ℕ) : ℝ) / (a : ℝ))) : PEqNP :=
  hGap.pEqNP_of_mem_PromiseP (gapMin_mem_PromiseP_of_isStrictPolyTimeMinApprox ha h)
/-- Contrapositive strict inapproximability at `(a + 1) / a` under `¬ PEqNP`. -/
theorem not_isStrictPolyTimeMinApprox_of_gap_reduction (ha : 0 < a)
    (hGap : PromiseProblem.NPHard eb (PromiseProblem.gapMin (fun b ↦ (opt b : ℝ))
      (fun _ ↦ (a : ℝ)) (fun _ ↦ ((a + 1 : ℕ) : ℝ)))) (hne : ¬ PEqNP) :
    ¬ IsStrictPolyTimeMinApprox eb opt alg (((a + 1 : ℕ) : ℝ) / (a : ℝ)) :=
  fun h ↦ hne (pEqNP_of_isStrictPolyTimeMinApprox_of_gap_reduction ha hGap h)
end GapApprox
/-! ### 8. Internal non-vacuity and sharpness witnesses -/
private theorem threeSAT_paraNPComplete :
    ParaNPComplete encodeThreeSAT (fun _ ↦ 0) threeSATLanguage :=
  ⟨NP_subset_ParaNP threeSATLanguage_inNP, ParaNPHard.of_const_param_reduction threeSAT_npHard
    (computableInPolyTime_id encodeThreeSAT) (fun _ ↦ rfl) fun _ ↦ Iff.rfl⟩
private theorem nonStrict_boundary_sharpness {a : ℕ} (ha : 0 < a) :
    let opt : List Bool → ℕ := fun w ↦ if w.headD false then a else a + 1
    let alg : List Bool → ℕ := fun _ ↦ a + 1
    IsPolyTimeMinApprox (id : List Bool → List Bool) opt alg (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ∧
      ¬ IsStrictPolyTimeMinApprox (id : List Bool → List Bool) opt alg
          (((a + 1 : ℕ) : ℝ) / (a : ℝ)) := by
  intro opt alg; have har : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  exact ⟨⟨computableInPolyTime_const (id : List Bool → List Bool) encodeBinaryNat (a + 1),
      fun w ↦ ⟨by dsimp [opt, alg]; split_ifs <;> omega, by
        dsimp [opt, alg]; split_ifs; · rw [div_mul_cancel₀ _ har.ne']
        · simpa using mul_le_mul_of_nonneg_right
            ((one_le_div har).mpr (by exact_mod_cast Nat.le_succ a)) (Nat.cast_nonneg (a + 1))⟩⟩,
    fun hs ↦ lt_irrefl ((a + 1 : ℕ) : ℝ) <| by
      simpa [opt, alg, div_mul_cancel₀ _ har.ne'] using (hs.2 [true]).2.2 (by simpa [opt] using ha)⟩
end PaperLib.Computability
