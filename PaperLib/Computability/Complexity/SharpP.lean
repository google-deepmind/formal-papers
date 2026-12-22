module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Counting Complexity Class `#P`, Oracle Multi-Stack Machines, and the `(0, 1)`-Permanent

Formalizes the counting complexity class `#P` (`Computability.InSharpP`) via deterministic
polynomial-time verifiers over bounded Boolean witness lists (`Computability.allBoolListsLe`),
establishes its equivalence with `Nat.card`, its inclusion into `InNP` on positive-count instances
(`Computability.InSharpP.inNP_pos`), and its $2^{\mathrm{poly}}$ upper bound
(`Computability.InSharpP.le_two_pow_poly`). Develops polynomial-time oracle multi-stack Turing
machines (`Turing.OracleFinTM2`, `Turing.OracleTM2OutputsInTime`,
`Turing.OracleTM2ComputableInPolyTime`, `Computability.ComputableInPolyTimeWithOracle`), oracle
encodings (`Computability.oracleOf`), polynomial-time Turing reductions between counting functions
(`Computability.PolyTimeTuringReducibleFun`), and `#P`-hardness / `#P`-completeness
(`Computability.IsSharpPHard`, `Computability.IsSharpPComplete`) with reflexivity and oracle
congruence transfer. Finally, defines canonical `(0, 1)`-matrices (`Computability.ZeroOneMat`),
their unary-plus-row-major encoding (`Computability.encodeZeroOneMatrix`) and permanent counting
function (`Computability.zeroOnePermCount`), proves unconditional `#P`-membership
(`Computability.zeroOnePermCount_inSharpP`) using `ArrayMachine` combinators, and verifies concrete
`2 × 2` permanent witnesses.

## Main declarations

- **Bounded witness enumeration & `#P`**: `Computability.allBoolListsLe`,
  `Computability.nodup_allBoolListsLe`, `Computability.mem_allBoolListsLe`,
  `Computability.length_allBoolListsLe`, `Computability.countP_allBoolListsLe_eq_natCard`,
  `Computability.InSharpP`, `Computability.inSharpP_iff_natCard`,
  `Computability.InSharpP.inNP_pos`, `Computability.InSharpP.le_two_pow_poly`,
  `Computability.InSharpP.length_encodeBinaryNat_le_poly`,
  `Computability.InP.indicator_inSharpP`.
- **Oracle `FinTM2` & `#P`-completeness**: `Turing.OracleFinTM2`,
  `Turing.OracleFinTM2.step`, `Turing.OracleFinTM2.stepCfg`, `Turing.OracleFinTM2.runCost`,
  `Turing.FinTM2.toOracleFinTM2`, `Turing.OracleTM2OutputsInTime`,
  `Turing.OracleTM2OutputsInTime.length_le`, `Turing.OracleTM2ComputableInPolyTime`,
  `Computability.ComputableInPolyTimeWithOracle`,
  `Computability.ComputableInPolyTime.computableInPolyTimeWithOracle`,
  `Computability.oracleOf`, `Computability.PolyTimeTuringReducibleFun`,
  `Computability.IsSharpPHard`, `Computability.IsSharpPComplete`,
  `Computability.PolyTimeTuringReducibleFun.refl`,
  `Computability.PolyTimeTuringReducibleFun.refl_of_inSharpP`,
  `Computability.PolyTimeTuringReducibleFun.of_oracle_eq`,
  `Computability.IsSharpPHard.of_oracle_eq`,
  `Computability.IsSharpPComplete.of_oracle_eq`.
- **Canonical `(0, 1)`-matrix permanent & witnesses**: `Computability.ZeroOneMat`,
  `Computability.ZeroOneMat.ext`, `Computability.encodeZeroOneMatrix`,
  `Computability.length_encodeZeroOneMatrix`, `Computability.encodeZeroOneMatrix_injective`,
  `Computability.zeroOnePermCount`, `Computability.zeroOnePermCount_eq_natCard`,
  `Computability.zeroOnePermCount_inSharpP`, `Computability.zeroOnePermCount_pos_inNP`,
  `Computability.zeroOneMatId`, `Computability.zeroOneMatAllOnes`, `Computability.zeroOneMatZero`,
  `Computability.zeroOnePermCount_zeroOneMatId`,
  `Computability.zeroOnePermCount_zeroOneMatAllOnes`,
  `Computability.zeroOnePermCount_zeroOneMatZero`, `Computability.zeroOneMat_two_witnesses`.

## References

* Peter Kagey, *Ranking and Unranking Restricted Permutations*, arXiv:2210.17021 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Counting Class `#P` (`Computability.InSharpP`) -/

namespace Computability

/-- Enumerates all Boolean lists `w : List Bool` of length at most `B : ℕ`, without duplicates. -/
def allBoolListsLe : ℕ → List (List Bool)
  | 0 => [[]]
  | B + 1 => [] :: ((allBoolListsLe B).map (false :: ·) ++ (allBoolListsLe B).map (true :: ·))

lemma allBoolListsLe_def (B : ℕ) :
    allBoolListsLe B =
      match B with
      | 0 => [[]]
      | B' + 1 =>
        [] :: ((allBoolListsLe B').map (false :: ·) ++ (allBoolListsLe B').map (true :: ·)) := by
  cases B <;> rfl

@[simp, grind =] lemma allBoolListsLe_zero : allBoolListsLe 0 = [[]] := rfl

@[simp, grind =] lemma allBoolListsLe_succ (B : ℕ) :
    allBoolListsLe (B + 1) =
      [] :: ((allBoolListsLe B).map (false :: ·) ++ (allBoolListsLe B).map (true :: ·)) := rfl

/-- Every list `allBoolListsLe B` is duplicate-free. -/
theorem nodup_allBoolListsLe (B : ℕ) : (allBoolListsLe B).Nodup := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [allBoolListsLe_succ, List.nodup_cons]
    refine ⟨by simp, List.nodup_append.mpr ⟨ih.map List.cons_injective,
      ih.map List.cons_injective, fun u hu v hv heq ↦ ?_⟩⟩
    simp only [List.mem_map] at hu hv
    rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩; cases heq

/-- Membership in `allBoolListsLe B` holds if and only if `w.length ≤ B`. -/
@[simp, grind =]
theorem mem_allBoolListsLe {B : ℕ} {w : List Bool} :
    w ∈ allBoolListsLe B ↔ w.length ≤ B := by
  induction B generalizing w with
  | zero => simp [List.length_eq_zero_iff]
  | succ B ih =>
    rw [allBoolListsLe_succ, List.mem_cons, List.mem_append, List.mem_map, List.mem_map]
    cases w with
    | nil => simp
    | cons b u =>
      simp only [List.length_cons, Nat.succ_le_succ_iff, List.cons.injEq, false_or, reduceCtorEq]
      cases b
      · exact ⟨fun h ↦ h.elim (fun ⟨_, hu, _, he⟩ ↦ he ▸ ih.mp hu)
            (fun ⟨_, _, hf, _⟩ ↦ by cases hf), fun hu ↦ Or.inl ⟨u, ih.mpr hu, rfl, rfl⟩⟩
      · exact ⟨fun h ↦ h.elim (fun ⟨_, _, hf, _⟩ ↦ by cases hf)
            (fun ⟨_, hu, _, he⟩ ↦ he ▸ ih.mp hu), fun hu ↦ Or.inr ⟨u, ih.mpr hu, rfl, rfl⟩⟩

/-- Exact cardinality formula `(allBoolListsLe B).length = 2 ^ (B + 1) - 1`. -/
theorem length_allBoolListsLe (B : ℕ) : (allBoolListsLe B).length = 2 ^ (B + 1) - 1 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [allBoolListsLe_succ, List.length_cons, List.length_append, List.length_map,
      List.length_map, ih]
    have hpow : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ']; omega

/-- Counting `P` on `allBoolListsLe B` agrees with `Nat.card` of accepted witnesses of length
at most `B`. -/
theorem countP_allBoolListsLe_eq_natCard (B : ℕ) (P : List Bool → Bool) :
    (allBoolListsLe B).countP P = Nat.card {w : List Bool // w.length ≤ B ∧ P w = true} := by
  classical
  have hsub := Nat.subtype_card
    (p := fun w : List Bool ↦ w.length ≤ B ∧ P w = true)
    ((allBoolListsLe B).toFinset.filter fun w ↦ P w = true) (fun w ↦ by simp)
  rw [hsub, ← List.toFinset_filter, List.toFinset_card_of_nodup
    ((nodup_allBoolListsLe B).filter P), List.countP_eq_length_filter]

/-- Counting complexity class `#P` relative to encoding `ea : α → List αΓ`: `f : α → ℕ` belongs
to `InSharpP ea` if there exist a witness-length polynomial `q : Polynomial ℕ` and a polynomial-time
computable verifier `V : α × List Bool → Bool` such that `f x` equals the number of Boolean
witnesses `w` of length at most `q.eval (ea x).length` accepted by `V`. -/
def InSharpP {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
      ∀ x, f x = (allBoolListsLe (q.eval (ea x).length)).countP (fun w ↦ V (x, w))

lemma inSharpP_def {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) :
    InSharpP ea f =
      (∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
          ∀ x, f x = (allBoolListsLe (q.eval (ea x).length)).countP (fun w ↦ V (x, w))) := rfl

@[simp, grind =]
lemma inSharpP_iff {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ} :
    InSharpP ea f ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
          ∀ x, f x = (allBoolListsLe (q.eval (ea x).length)).countP (fun w ↦ V (x, w)) := Iff.rfl

/-- Equivalent `Nat.card` characterization of `#P`: `f x` counts the cardinality of
`{w : List Bool // w.length ≤ q.eval (ea x).length ∧ V (x, w) = true}`. -/
theorem inSharpP_iff_natCard {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ} :
    InSharpP ea f ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
          ∀ x, f x =
            Nat.card {w : List Bool // w.length ≤ q.eval (ea x).length ∧ V (x, w) = true} := by
  refine ⟨fun ⟨q, V, hV, hf⟩ ↦ ⟨q, V, hV, fun x ↦ ?_⟩,
    fun ⟨q, V, hV, hf⟩ ↦ ⟨q, V, hV, fun x ↦ ?_⟩⟩ <;> rw [hf x, countP_allBoolListsLe_eq_natCard]

/-- Positivity inclusion `#P ↦ NP`: if `f` lies in `InSharpP ea`, then `{x | 0 < f x}` lies
in `InNP ea`. -/
theorem InSharpP.inNP_pos {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : InSharpP ea f) : InNP ea {x | 0 < f x} := by
  rcases hf with ⟨q, V, hV, hcnt⟩
  refine inNP_iff.mpr ⟨q, V, hV, fun x ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hcnt x, List.countP_pos_iff, mem_allBoolListsLe]

/-- Exponential-of-polynomial upper bound: every function `f` in `InSharpP ea` satisfies
`f x ≤ 2 ^ p.eval (ea x).length` for a fixed `p : Polynomial ℕ`. -/
theorem InSharpP.le_two_pow_poly {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : InSharpP ea f) : ∃ p : Polynomial ℕ, ∀ x, f x ≤ 2 ^ p.eval (ea x).length := by
  rcases hf with ⟨q, V, _, hcnt⟩
  refine ⟨q + Polynomial.C 1, fun x ↦ ?_⟩
  rw [hcnt x, Polynomial.eval_add, Polynomial.eval_C]
  exact (List.countP_le_length).trans (by rw [length_allBoolListsLe]; exact Nat.sub_le _ _)

/-- Polynomial bit-length bound: every function `f` in `InSharpP ea` has binary encoding length
`(encodeBinaryNat (f x)).length` bounded by a polynomial in `(ea x).length`. -/
theorem InSharpP.length_encodeBinaryNat_le_poly {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : InSharpP ea f) :
    ∃ B : Polynomial ℕ, ∀ x, (encodeBinaryNat (f x)).length ≤ B.eval (ea x).length := by
  rcases hf.le_two_pow_poly with ⟨p, hp⟩
  refine ⟨p + Polynomial.C 1, fun x ↦ ?_⟩
  have hlog : Nat.log 2 (f x) ≤ p.eval (ea x).length := by
    rcases eq_or_ne (f x) 0 with h0 | _
    · simp [h0]
    · exact (Nat.log_mono_right (hp x)).trans_eq (Nat.log_pow (by decide) _)
  have hlen := length_encodeBinaryNat_le (f x)
  simp only [Polynomial.eval_add, Polynomial.eval_C]; omega

/-- Every `InP ea` decision language has its `{0, 1}`-valued indicator in `InSharpP ea`. -/
theorem InP.indicator_inSharpP {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {L : Set α}
    (hL : InP ea L) : InSharpP ea (fun x ↦ by classical exact if x ∈ L then 1 else 0) := by
  classical
  rcases inP_iff.mp hL with ⟨d, hdL, hdP⟩
  let _ := Fintype.ofFinite αΓ
  refine inSharpP_iff.mpr ⟨0, d ∘ Prod.fst, (computableInPolyTime_fst ea id).comp hdP, fun x ↦ ?_⟩
  simp only [Polynomial.eval_zero, allBoolListsLe_zero, List.countP_cons, List.countP_nil,
    Function.comp_apply]
  by_cases hx : x ∈ L
  · simp [hx, (hdL x).mp hx]
  · simp [hx, Bool.eq_false_iff.mpr (mt (hdL x).mpr hx)]

end Computability

/-! ### Section 2: Polynomial-Time Oracle `FinTM2` and `#P`-Hardness / `#P`-Completeness -/

namespace Turing

open Computability StateTransition

/-- A finite multi-stack Turing machine equipped with designated oracle query and answer stacks
`kQuery, kAns : K` whose transitions execute either a standard `TM2.Stmt` (at cost `1`) or an
oracle jump `.inr next` (at cost `1 + (oracle (S kQuery)).length`). -/
structure OracleFinTM2 where
  /-- Index type of stacks. -/ {K : Type} [kDecidableEq : DecidableEq K]
  /-- Finiteness of stack indices. -/ [kFin : Fintype K]
  /-- Input and output stack indices. -/ (k₀ k₁ : K)
  /-- Oracle query and answer stack indices. -/ (kQuery kAns : K)
  /-- Alphabet at each stack. -/ (Γ : K → Type)
  /-- Function label type. -/ (Λ : Type)
  /-- Initial label. -/ (main : Λ)
  /-- Finiteness of labels. -/ [ΛFin : Fintype Λ]
  /-- Internal finite-state memory. -/ (σ : Type)
  /-- Initial internal state. -/ (initialState : σ)
  /-- Finiteness of internal states. -/ [σFin : Fintype σ]
  /-- Finiteness of input stack alphabet. -/ [Γk₀Fin : Fintype (Γ k₀)]
  /-- Finiteness of oracle query alphabet. -/ [ΓkQueryFin : Fintype (Γ kQuery)]
  /-- Finiteness of oracle answer alphabet. -/ [ΓkAnsFin : Fintype (Γ kAns)]
  /-- Program mapping each label to a `TM2.Stmt` or an oracle-query jump label. -/
  (m : Λ → TM2.Stmt Γ Λ σ ⊕ Λ)

attribute [nolint docBlame] OracleFinTM2.kDecidableEq

namespace OracleFinTM2

/-- Decidable equality on stack indices of an `OracleFinTM2`. -/
instance decidableEqK (tm : OracleFinTM2) : DecidableEq tm.K := tm.kDecidableEq

/-- Inhabited instance on the internal state type of an `OracleFinTM2`. -/
instance inhabitedσ (tm : OracleFinTM2) : Inhabited tm.σ := ⟨tm.initialState⟩

/-- Configuration type for an `OracleFinTM2`. -/
abbrev Cfg (tm : OracleFinTM2) : Type := TM2.Cfg tm.Γ tm.Λ tm.σ

/-- Initial configuration of `tm : OracleFinTM2` on input `s : List (tm.Γ tm.k₀)`. -/
def initList (tm : OracleFinTM2) (s : List (tm.Γ tm.k₀)) : tm.Cfg where
  l := Option.some tm.main
  var := tm.initialState
  stk k :=
    @dite (List (tm.Γ k)) (k = tm.k₀) (tm.kDecidableEq k tm.k₀) (fun h ↦ by rw [h]; exact s)
      fun _ ↦ []

/-- Halting configuration of `tm : OracleFinTM2` with output `s : List (tm.Γ tm.k₁)`. -/
def haltList (tm : OracleFinTM2) (s : List (tm.Γ tm.k₁)) : tm.Cfg where
  l := Option.none
  var := tm.initialState
  stk k :=
    @dite (List (tm.Γ k)) (k = tm.k₁) (tm.kDecidableEq k tm.k₁) (fun h ↦ by rw [h]; exact s)
      fun _ ↦ []

/-- Single-step transition of `tm : OracleFinTM2` relative to `oracle`, returning `(nextCfg, cost)`:
`.inl stmt` executes `TM2.stepAux stmt` at cost `1`, while `.inr next` writes `oracle (S kQuery)`
to `kAns`, clears `kQuery`, and jumps to `some next` at cost `1 + (oracle (S kQuery)).length`. -/
def step (tm : OracleFinTM2) (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) :
    tm.Cfg → Option (tm.Cfg × ℕ)
  | ⟨none, _, _⟩ => none
  | ⟨some lbl, v, S⟩ =>
    some <| match tm.m lbl with
      | .inl stmt => let _ := tm.kDecidableEq; (TM2.stepAux stmt v S, 1)
      | .inr next =>
        let _ := tm.kDecidableEq
        let ans := oracle (S tm.kQuery)
        (⟨some next, v, Function.update (Function.update S tm.kQuery []) tm.kAns ans⟩,
          1 + ans.length)

/-- Configuration-only projection of `OracleFinTM2.step`. -/
def stepCfg (tm : OracleFinTM2) (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    (c : tm.Cfg) : Option tm.Cfg := (tm.step oracle c).map Prod.fst

/-- Total oracle-charged execution cost along `steps` transitions starting from `c`. -/
def runCost (tm : OracleFinTM2) (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) :
    ℕ → tm.Cfg → ℕ
  | 0, _ => 0
  | s + 1, c =>
    match tm.step oracle c with | none => 0 | some (c', cost) => cost + tm.runCost oracle s c'

lemma step_def (tm : OracleFinTM2) (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    (c : tm.Cfg) :
    tm.step oracle c = match c with
      | ⟨none, _, _⟩ => none
      | ⟨some lbl, v, S⟩ => some <| match tm.m lbl with
        | .inl stmt => let _ := tm.kDecidableEq; (TM2.stepAux stmt v S, 1)
        | .inr next =>
          let _ := tm.kDecidableEq; let ans := oracle (S tm.kQuery)
          (⟨some next, v, Function.update (Function.update S tm.kQuery []) tm.kAns ans⟩,
            1 + ans.length) := by cases c; rfl

lemma stepCfg_def (tm : OracleFinTM2) (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    (c : tm.Cfg) : tm.stepCfg oracle c = (tm.step oracle c).map Prod.fst := rfl

lemma runCost_def (tm : OracleFinTM2) (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    (s : ℕ) (c : tm.Cfg) :
    tm.runCost oracle s c = match s with
      | 0 => 0
      | s' + 1 => match tm.step oracle c with
        | none => 0 | some (c', cost) => cost + tm.runCost oracle s' c' := by cases s <;> rfl

@[simp, grind =] lemma runCost_zero (tm : OracleFinTM2)
    (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) (c : tm.Cfg) :
    tm.runCost oracle 0 c = 0 := rfl

@[simp, grind =] lemma runCost_succ (tm : OracleFinTM2)
    (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) (s : ℕ) (c : tm.Cfg) :
    tm.runCost oracle (s + 1) c = match tm.step oracle c with
      | none => 0 | some (c', cost) => cost + tm.runCost oracle s c' := rfl

lemma runCost_step_some (tm : OracleFinTM2)
    (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    (s : ℕ) {c c' : tm.Cfg} {cost : ℕ} (h : tm.step oracle c = some (c', cost)) :
    tm.runCost oracle (s + 1) c = cost + tm.runCost oracle s c' := by
  rw [runCost_succ, h]

/-- Maximum syntactic `pushBound` across all `.inl` statements of an `OracleFinTM2`. -/
def stepPushBound (tm : OracleFinTM2) : ℕ :=
  let _ := tm.ΛFin
  Finset.univ.sup fun l ↦ match tm.m l with | .inl stmt => stmt.pushBound | .inr _ => 0

private lemma length_step_stk_le (tm : OracleFinTM2)
    (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    {c c' : tm.Cfg} {cost : ℕ} (h : tm.step oracle c = some (c', cost)) (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + cost * max tm.stepPushBound 1 := by
  let _ := tm.kDecidableEq; let _ := tm.ΛFin
  rcases c with ⟨_ | lbl, v, S⟩
  · simp [step_def] at h
  · simp only [step_def] at h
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
      have hmul := Nat.le_mul_of_pos_right (1 + (oracle (S tm.kQuery)).length) hpos
      by_cases hka : k = tm.kAns
      · subst hka; simp only [Function.update_self]; omega
      · rw [Function.update_of_ne hka]
        by_cases hkq : k = tm.kQuery
        · subst hkq; simp
        · rw [Function.update_of_ne hkq]; omega

private lemma iterate_bind_none_eq {α : Type*} (f : α → Option α) (t : ℕ) :
    (flip bind f)^[t] none = none := by
  induction t with | zero => rfl | succ _ ih => rw [Function.iterate_succ_apply]; exact ih

private lemma length_runCost_stk_le (tm : OracleFinTM2)
    (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) (s : ℕ) {c c' : tm.Cfg}
    (h : (flip bind (tm.stepCfg oracle))^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tm.runCost oracle s c * max tm.stepPushBound 1 := by
  induction s generalizing c with
  | zero => obtain rfl := Option.some.inj h; simp
  | succ s ih =>
    rcases hs : tm.step oracle c with _ | ⟨c₁, cost⟩
    · rw [Function.iterate_succ_apply] at h
      change (flip bind (tm.stepCfg oracle))^[s] (tm.stepCfg oracle c) = some c' at h
      rw [show tm.stepCfg oracle c = none by simp [stepCfg_def, hs], iterate_bind_none_eq] at h
      cases h
    · rw [Function.iterate_succ_apply] at h
      change (flip bind (tm.stepCfg oracle))^[s] (tm.stepCfg oracle c) = some c' at h
      rw [show tm.stepCfg oracle c = some c₁ by simp [stepCfg_def, hs]] at h
      have h1 := tm.length_step_stk_le oracle hs k; have h2 := ih h
      rw [runCost_succ, hs, Nat.add_mul]; omega

end OracleFinTM2

/-- Embeds a standard `FinTM2` as an oracle-free `OracleFinTM2` (all labels use `.inl`). -/
def FinTM2.toOracleFinTM2 (tm : FinTM2) : OracleFinTM2 where
  K := tm.K; kDecidableEq := tm.kDecidableEq; kFin := tm.kFin
  k₀ := tm.k₀; k₁ := tm.k₁; kQuery := tm.k₀; kAns := tm.k₀
  Γ := tm.Γ; Λ := tm.Λ; main := tm.main; ΛFin := tm.ΛFin
  σ := tm.σ; initialState := tm.initialState; σFin := tm.σFin
  Γk₀Fin := tm.Γk₀Fin; ΓkQueryFin := tm.Γk₀Fin; ΓkAnsFin := tm.Γk₀Fin
  m := fun l ↦ .inl (tm.m l)

/-- Witness that `tm : OracleFinTM2` with `oracle` transforms input `l` into `l'` within total
oracle-charged cost at most `m`. -/
structure OracleTM2OutputsInTime (tm : OracleFinTM2)
    (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    (l : List (tm.Γ tm.k₀)) (l' : Option (List (tm.Γ tm.k₁))) (m : ℕ) where
  /-- Number of discrete machine transitions executed. -/ steps : ℕ
  /-- Evaluation reaches the target halting configuration in `steps` transitions. -/
  evals_in_steps :
    (flip bind (tm.stepCfg oracle))^[steps] (some (tm.initList l)) = Option.map tm.haltList l'
  /-- Total oracle-charged execution cost is at most `m`. -/
  cost_le_m : tm.runCost oracle steps (tm.initList l) ≤ m

/-- Monotone weakening of cost budgets for `OracleTM2OutputsInTime`. -/
def OracleTM2OutputsInTime.mono {tm : OracleFinTM2}
    {oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)}
    {l : List (tm.Γ tm.k₀)} {l' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : OracleTM2OutputsInTime tm oracle l l' m₁) (hm : m₁ ≤ m₂) :
    OracleTM2OutputsInTime tm oracle l l' m₂ := ⟨h.steps, h.evals_in_steps, h.cost_le_m.trans hm⟩

/-- Stack-growth bound for oracle computations: if `tm` outputs `L'` from `L` within cost `m`,
then `L'.length ≤ L.length + m * max tm.stepPushBound 1`. -/
theorem OracleTM2OutputsInTime.length_le {tm : OracleFinTM2}
    {oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)}
    {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {m : ℕ}
    (h : OracleTM2OutputsInTime tm oracle L (some L') m) :
    L'.length ≤ L.length + m * max tm.stepPushBound 1 := by
  let _ := tm.kDecidableEq
  have hiter := tm.length_runCost_stk_le oracle h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((tm.haltList L').stk tm.k₁) = L' := by simp [OracleFinTM2.haltList]
  have hinit : ((tm.initList L).stk tm.k₁).length ≤ L.length := by
    simp only [OracleFinTM2.initList]
    have hcast : ∀ (k : tm.K) (hk : k = tm.k₀),
        (@dite (List (tm.Γ k)) (k = tm.k₀) (tm.kDecidableEq k tm.k₀)
          (fun h ↦ by rw [h]; exact L) fun _ ↦ []).length ≤ L.length :=
      fun k hk ↦ by subst hk; simp
    by_cases hk : tm.k₁ = tm.k₀
    · exact hcast tm.k₁ hk
    · simp [hk]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add hinit (Nat.mul_le_mul_right _ h.cost_le_m))

/-- A polynomial-time oracle `FinTM2` computation of `f : α → β` with oracle `oracle : List qΓ →
List aΓ` relative to encodings `(ea, eb)`. -/
structure OracleTM2ComputableInPolyTime {α β αΓ βΓ qΓ aΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (oracle : List qΓ → List aΓ) (f : α → β) where
  /-- Underlying finite multi-stack oracle machine. -/ tm : OracleFinTM2
  /-- Alphabet equivalence for the input stack. -/ inputAlphabet : tm.Γ tm.k₀ ≃ αΓ
  /-- Alphabet equivalence for the output stack. -/ outputAlphabet : tm.Γ tm.k₁ ≃ βΓ
  /-- Alphabet equivalence for the oracle query stack. -/ queryAlphabet : tm.Γ tm.kQuery ≃ qΓ
  /-- Alphabet equivalence for the oracle answer stack. -/ answerAlphabet : tm.Γ tm.kAns ≃ aΓ
  /-- Polynomial bound on oracle-charged running cost. -/ time : Polynomial ℕ
  /-- Correctness and polynomial cost specification for every input `a : α`. -/
  outputsFun :
    ∀ a, OracleTM2OutputsInTime tm
      (fun q ↦ (oracle (q.map queryAlphabet)).map answerAlphabet.invFun)
      (List.map inputAlphabet.invFun (ea a))
      (Option.some (List.map outputAlphabet.invFun (eb (f a)))) (time.eval (ea a).length)

/-- Output-length polynomial envelope for `OracleTM2ComputableInPolyTime`. -/
theorem OracleTM2ComputableInPolyTime.exists_output_length_poly {α β αΓ βΓ qΓ aΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {oracle : List qΓ → List aΓ} {f : α → β}
    (h : OracleTM2ComputableInPolyTime ea eb oracle f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length := by
  refine ⟨Polynomial.X + Polynomial.C (max h.tm.stepPushBound 1) * h.time, fun a ↦ ?_⟩
  have hle := (h.outputsFun a).length_le
  simp only [List.length_map] at hle
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  linarith

end Turing

namespace Computability

open Turing

/-- Polynomial-time computability with oracle access (`ComputableInPolyTimeWithOracle`): `f : α → β`
is computable in polynomial time relative to `(ea, eb)` using `oracle : List qΓ → List aΓ` if
`OracleTM2ComputableInPolyTime ea eb oracle f` is nonempty. -/
def ComputableInPolyTimeWithOracle {α β αΓ βΓ qΓ aΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (oracle : List qΓ → List aΓ) (f : α → β) : Prop :=
  Nonempty (OracleTM2ComputableInPolyTime ea eb oracle f)

lemma computableInPolyTimeWithOracle_def {α β αΓ βΓ qΓ aΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (oracle : List qΓ → List aΓ) (f : α → β) :
    ComputableInPolyTimeWithOracle ea eb oracle f =
      Nonempty (OracleTM2ComputableInPolyTime ea eb oracle f) := rfl

@[simp, grind =]
lemma computableInPolyTimeWithOracle_iff {α β αΓ βΓ qΓ aΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {oracle : List qΓ → List aΓ} {f : α → β} :
    ComputableInPolyTimeWithOracle ea eb oracle f ↔
      Nonempty (OracleTM2ComputableInPolyTime ea eb oracle f) := Iff.rfl

private abbrev liftKΓ {K₁ : Type} (Γ₁ : K₁ → Type) (qΓ aΓ : Type) : K₁ ⊕ Fin 2 → Type
  | .inl k => Γ₁ k
  | .inr 0 => qΓ
  | .inr 1 => aΓ

private def liftStmtK {K₁ : Type} {Γ₁ : K₁ → Type} {qΓ aΓ Λ σ : Type} :
    TM2.Stmt Γ₁ Λ σ → TM2.Stmt (liftKΓ Γ₁ qΓ aΓ) Λ σ
  | .push k f q => .push (.inl k) f (liftStmtK q)
  | .peek k f q => .peek (.inl k) f (liftStmtK q)
  | .pop k f q => .pop (.inl k) f (liftStmtK q)
  | .load a q => .load a (liftStmtK q)
  | .branch c q₁ q₂ => .branch c (liftStmtK q₁) (liftStmtK q₂)
  | .goto l => .goto l
  | .halt => .halt

private def liftStk {K₁ : Type} {Γ₁ : K₁ → Type} {qΓ aΓ : Type}
    (S : ∀ k, List (Γ₁ k)) : ∀ k : K₁ ⊕ Fin 2, List (liftKΓ Γ₁ qΓ aΓ k)
  | .inl k => S k
  | .inr _ => []

private def liftCfgK {K₁ : Type} {Γ₁ : K₁ → Type} {qΓ aΓ Λ σ : Type}
    (c : TM2.Cfg Γ₁ Λ σ) : TM2.Cfg (liftKΓ Γ₁ qΓ aΓ) Λ σ :=
  ⟨c.l, c.var, liftStk c.stk⟩

private lemma liftStk_update {K₁ : Type} [DecidableEq K₁]
    {Γ₁ : K₁ → Type} {qΓ aΓ : Type} (S : ∀ k, List (Γ₁ k)) (k : K₁) (u : List (Γ₁ k)) :
    Function.update (liftStk (qΓ := qΓ) (aΓ := aΓ) S) (.inl k) u =
      liftStk (Function.update S k u) := by
  funext j; rcases j with j | _
  · by_cases hj : j = k
    · subst hj; simp [liftStk]
    · rw [Function.update_of_ne (fun h ↦ hj (Sum.inl.inj h))]; simp [liftStk, hj]
  · rw [Function.update_of_ne Sum.inr_ne_inl]; rfl

private lemma stepAux_liftStmtK {K₁ : Type} [DecidableEq K₁]
    {Γ₁ : K₁ → Type} {qΓ aΓ Λ σ : Type} (s : TM2.Stmt Γ₁ Λ σ) (v : σ)
    (S : ∀ k, List (Γ₁ k)) :
    TM2.stepAux (liftStmtK (qΓ := qΓ) (aΓ := aΓ) s) v (liftStk S) =
      liftCfgK (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [liftStmtK, TM2.stepAux, liftStk]
    rw [← show liftStk (qΓ := qΓ) (aΓ := aΓ) (Function.update S k (f v :: S k)) =
        Function.update (liftStk S) (.inl k) (f v :: S k) from (liftStk_update S k _).symm]
    exact ih v _
  | peek k f q ih =>
    simp only [liftStmtK, TM2.stepAux]
    exact ih (f v (liftStk (qΓ := qΓ) (aΓ := aΓ) S (.inl k)).head?) S
  | pop k f q ih =>
    simp only [liftStmtK, TM2.stepAux, liftStk]
    rw [← show liftStk (qΓ := qΓ) (aΓ := aΓ) (Function.update S k (S k).tail) =
        Function.update (liftStk S) (.inl k) (S k).tail from (liftStk_update S k _).symm]
    exact ih (f v (S k).head?) _
  | load a q ih => simpa only [liftStmtK, TM2.stepAux] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmtK, TM2.stepAux]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto _ | halt => rfl

/-- Every polynomial-time computable function `f` is polynomial-time computable with any
finite-alphabet oracle. -/
theorem ComputableInPolyTime.computableInPolyTimeWithOracle {α β αΓ βΓ qΓ aΓ : Type}
    [Finite qΓ] [Finite aΓ] {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : ComputableInPolyTime ea eb f) (oracle : List qΓ → List aΓ) :
    ComputableInPolyTimeWithOracle ea eb oracle f := by
  rcases computableInPolyTime_iff.mp hf with ⟨h⟩
  let _ := h.tm.kDecidableEq; let _ := h.tm.kFin; let _ := h.tm.ΛFin
  let _ := h.tm.σFin; let _ := h.tm.Γk₀Fin
  let _ := Fintype.ofFinite qΓ; let _ := Fintype.ofFinite aΓ
  let tm' : OracleFinTM2 :=
    { K := Sum h.tm.K (Fin 2), k₀ := .inl h.tm.k₀, k₁ := .inl h.tm.k₁
      kQuery := .inr 0, kAns := .inr 1, Γ := liftKΓ h.tm.Γ qΓ aΓ, Λ := h.tm.Λ
      main := h.tm.main, ΛFin := h.tm.ΛFin, σ := h.tm.σ, initialState := h.tm.initialState
      σFin := h.tm.σFin, Γk₀Fin := h.tm.Γk₀Fin
      ΓkQueryFin := inferInstanceAs (Fintype qΓ)
      ΓkAnsFin := inferInstanceAs (Fintype aΓ)
      m := fun l ↦ .inl (liftStmtK (qΓ := qΓ) (aΓ := aΓ) (h.tm.m l)) }
  let orc : List (tm'.Γ tm'.kQuery) → List (tm'.Γ tm'.kAns) := fun q ↦ oracle q
  refine ⟨⟨tm', h.inputAlphabet, h.outputAlphabet, Equiv.refl qΓ, Equiv.refl aΓ, h.time,
    fun a ↦ ?_⟩⟩
  have hout := h.outputsFun a
  have hsim : ∀ (s : ℕ) (c₁ c₂ : h.tm.Cfg),
      (flip bind h.tm.step)^[s] (some c₁) = some c₂ →
      (flip bind (tm'.stepCfg orc))^[s] (some (liftCfgK c₁)) = some (liftCfgK c₂) ∧
        tm'.runCost orc s (liftCfgK c₁) ≤ s := by
    intro s; induction s with
    | zero => intro c₁ c₂ heq; obtain rfl := Option.some.inj heq; exact ⟨rfl, le_rfl⟩
    | succ s ih =>
      intro c₁ c₂ heq; rcases c₁ with ⟨_ | lbl, v, S⟩
      · rw [Function.iterate_succ_apply] at heq
        change (flip bind h.tm.step)^[s] (h.tm.step ⟨none, v, S⟩) = some c₂ at heq
        rw [show h.tm.step ⟨none, v, S⟩ = none from rfl, OracleFinTM2.iterate_bind_none_eq] at heq
        cases heq
      · have hst0 : h.tm.step ⟨some lbl, v, S⟩ = some (TM2.stepAux (h.tm.m lbl) v S) := rfl
        rw [Function.iterate_succ_apply] at heq
        change (flip bind h.tm.step)^[s] (h.tm.step ⟨some lbl, v, S⟩) = some c₂ at heq
        rw [hst0] at heq; obtain ⟨hiter, hcost⟩ := ih _ _ heq
        have hst1 : tm'.step orc (liftCfgK (qΓ := qΓ) (aΓ := aΓ) ⟨some lbl, v, S⟩) =
            some (liftCfgK (qΓ := qΓ) (aΓ := aΓ) (TM2.stepAux (h.tm.m lbl) v S), 1) := by
          simp only [OracleFinTM2.step_def, liftCfgK, tm']
          exact congrArg (fun x ↦ some (x, 1))
            (stepAux_liftStmtK (qΓ := qΓ) (aΓ := aΓ) (h.tm.m lbl) v S)
        have hcfg1 : tm'.stepCfg orc (liftCfgK (qΓ := qΓ) (aΓ := aΓ) ⟨some lbl, v, S⟩) =
            some (liftCfgK (qΓ := qΓ) (aΓ := aΓ) (TM2.stepAux (h.tm.m lbl) v S)) := by
          simp [OracleFinTM2.stepCfg_def, hst1]
        refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ_apply]
          change (flip bind (tm'.stepCfg orc))^[s]
            (tm'.stepCfg orc (liftCfgK (qΓ := qΓ) (aΓ := aΓ) ⟨some lbl, v, S⟩)) = _
          rw [hcfg1]; exact hiter
        · rw [OracleFinTM2.runCost_step_some _ _ _ hst1]; omega
  have hinit : liftCfgK (qΓ := qΓ) (aΓ := aΓ)
      (initList h.tm ((ea a).map h.inputAlphabet.invFun)) =
      tm'.initList ((ea a).map h.inputAlphabet.invFun) := by
    refine congrArg (TM2.Cfg.mk (some tm'.main) tm'.initialState) (funext fun k ↦ ?_)
    rcases k with k | _
    · by_cases hk : k = h.tm.k₀
      · subst hk; simp [liftStk, initList, tm']
      · simp [liftStk, initList, tm', hk]
    · rfl
  have hhalt : liftCfgK (qΓ := qΓ) (aΓ := aΓ)
      (haltList h.tm ((eb (f a)).map h.outputAlphabet.invFun)) =
      tm'.haltList ((eb (f a)).map h.outputAlphabet.invFun) := by
    refine congrArg (TM2.Cfg.mk none tm'.initialState) (funext fun k ↦ ?_)
    rcases k with k | _
    · by_cases hk : k = h.tm.k₁
      · subst hk; simp [liftStk, haltList, tm']
      · simp [liftStk, haltList, tm', hk]
    · rfl
  obtain ⟨hiter, hcost⟩ := hsim hout.steps _ _ hout.evals_in_steps
  rw [hinit, hhalt] at hiter; rw [hinit] at hcost
  have hq : (fun q ↦ (oracle (q.map (Equiv.refl qΓ))).map (Equiv.refl aΓ).invFun) = orc := by
    funext q; simp [orc]
  exact ⟨hout.steps, by rw [hq]; exact hiter, by rw [hq]; exact hcost.trans hout.steps_le_m⟩

/-- Canonical oracle function induced by `(eb, g)`: maps valid encodings `eb y` to
`encodeBinaryNat (g y)` and returns `[]` off the range of `eb`. -/
noncomputable def oracleOf {β βΓ : Type} (eb : β → List βΓ) (g : β → ℕ) :
    List βΓ → List Bool := fun q ↦ by
  classical exact if h : ∃ y : β, eb y = q then encodeBinaryNat (g h.choose) else []

lemma oracleOf_def {β βΓ : Type} (eb : β → List βΓ) (g : β → ℕ) (q : List βΓ) :
    oracleOf eb g q = by
      classical exact if h : ∃ y : β, eb y = q then encodeBinaryNat (g h.choose) else [] := rfl

/-- On an injective encoding `eb`, `oracleOf eb g (eb y)` evaluates to `encodeBinaryNat (g y)`. -/
theorem oracleOf_apply_of_injective {β βΓ : Type} {eb : β → List βΓ}
    (heb : Function.Injective eb) (g : β → ℕ) (y : β) :
    oracleOf eb g (eb y) = encodeBinaryNat (g y) := by
  classical
  have hex : ∃ z : β, eb z = eb y := ⟨y, rfl⟩
  rw [oracleOf_def, dite_eq_left_of_eq_true (eq_true hex)]; congr 2; exact heb hex.choose_spec

/-- Off the range of `eb`, `oracleOf eb g q` returns `[]`. -/
theorem oracleOf_not_mem_range {β βΓ : Type} (eb : β → List βΓ) (g : β → ℕ) {q : List βΓ}
    (hq : q ∉ Set.range eb) : oracleOf eb g q = [] := by
  classical
  have hnex : ¬ ∃ y : β, eb y = q := fun ⟨y, hy⟩ ↦ hq ⟨y, hy⟩
  rw [oracleOf_def, dite_eq_right_of_eq_false (eq_false hnex)]

/-- Polynomial-time Turing reducibility between counting functions (`f ≤_T^p g`): `f` is
polynomial-time computable with oracle access to `oracleOf eb g`, producing
`encodeBinaryNat (f x)`. -/
def PolyTimeTuringReducibleFun {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → ℕ) (g : β → ℕ) : Prop :=
  ComputableInPolyTimeWithOracle ea encodeBinaryNat (oracleOf eb g) f

lemma polyTimeTuringReducibleFun_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → ℕ) (g : β → ℕ) :
    PolyTimeTuringReducibleFun ea eb f g =
      ComputableInPolyTimeWithOracle ea encodeBinaryNat (oracleOf eb g) f := rfl

@[simp, grind =]
lemma polyTimeTuringReducibleFun_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → ℕ} {g : β → ℕ} :
    PolyTimeTuringReducibleFun ea eb f g ↔
      ComputableInPolyTimeWithOracle ea encodeBinaryNat (oracleOf eb g) f := Iff.rfl

/-- `#P`-hardness of `g : β → ℕ` relative to encoding `eb : β → List βΓ`: every function
`f : α → ℕ` in `InSharpP ea` over any finite alphabet `αΓ` is polynomial-time Turing reducible to
`g`. -/
def IsSharpPHard {β βΓ : Type} (eb : β → List βΓ) (g : β → ℕ) : Prop :=
  ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (f : α → ℕ),
    InSharpP ea f → PolyTimeTuringReducibleFun ea eb f g

lemma isSharpPHard_def {β βΓ : Type} (eb : β → List βΓ) (g : β → ℕ) :
    IsSharpPHard eb g =
      (∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (f : α → ℕ),
        InSharpP ea f → PolyTimeTuringReducibleFun ea eb f g) := rfl

@[simp, grind =]
lemma isSharpPHard_iff {β βΓ : Type} {eb : β → List βΓ} {g : β → ℕ} :
    IsSharpPHard eb g ↔
      ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (f : α → ℕ),
        InSharpP ea f → PolyTimeTuringReducibleFun ea eb f g := Iff.rfl

/-- `#P`-completeness of `g : β → ℕ` relative to `eb : β → List βΓ`: `InSharpP eb g` together
with `IsSharpPHard eb g`. -/
def IsSharpPComplete {β βΓ : Type} (eb : β → List βΓ) (g : β → ℕ) : Prop :=
  InSharpP eb g ∧ IsSharpPHard eb g

lemma isSharpPComplete_def {β βΓ : Type} (eb : β → List βΓ) (g : β → ℕ) :
    IsSharpPComplete eb g = (InSharpP eb g ∧ IsSharpPHard eb g) := rfl

@[simp, grind =]
lemma isSharpPComplete_iff {β βΓ : Type} {eb : β → List βΓ} {g : β → ℕ} :
    IsSharpPComplete eb g ↔ InSharpP eb g ∧ IsSharpPHard eb g := Iff.rfl

private def moveStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (kSrc kDst : K) (dflt : Γ kDst)
    (tr : Γ kSrc → Γ kDst) (getOpt : σ → Option (Γ kDst)) (setOpt : Option (Γ kDst) → σ)
    (v₀ : σ) (lLoop lDone : Λ) : TM2.Stmt Γ Λ σ :=
  .pop kSrc (fun _ o ↦ setOpt (o.map tr))
    (.branch (fun s ↦ (getOpt s).isSome)
      (.push kDst (fun s ↦ (getOpt s).getD dflt) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ lDone)))

private lemma oracleRun_trans (tm : OracleFinTM2)
    (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) {c₁ c₂ c₃ : tm.Cfg} {s₁ s₂ : ℕ}
    (h₁ : (flip bind (tm.stepCfg oracle))^[s₁] (some c₁) = some c₂)
    (h₂ : (flip bind (tm.stepCfg oracle))^[s₂] (some c₂) = some c₃) :
    (flip bind (tm.stepCfg oracle))^[s₂ + s₁] (some c₁) = some c₃ ∧
      tm.runCost oracle (s₂ + s₁) c₁ = tm.runCost oracle s₁ c₁ + tm.runCost oracle s₂ c₂ := by
  refine ⟨by rw [Function.iterate_add_apply, h₁, h₂], ?_⟩
  induction s₁ generalizing c₁ with
  | zero => obtain rfl := Option.some.inj h₁; simp
  | succ s₁ ih =>
    rcases hs : tm.step oracle c₁ with _ | ⟨c₁', cost⟩
    · rw [Function.iterate_succ_apply] at h₁
      change (flip bind (tm.stepCfg oracle))^[s₁] (tm.stepCfg oracle c₁) = some c₂ at h₁
      rw [show tm.stepCfg oracle c₁ = none by simp [OracleFinTM2.stepCfg_def, hs],
        OracleFinTM2.iterate_bind_none_eq] at h₁
      cases h₁
    · rw [Function.iterate_succ_apply] at h₁
      change (flip bind (tm.stepCfg oracle))^[s₁] (tm.stepCfg oracle c₁) = some c₂ at h₁
      rw [show tm.stepCfg oracle c₁ = some c₁' by simp [OracleFinTM2.stepCfg_def, hs]] at h₁
      have ih' := ih h₁
      rw [show s₂ + (s₁ + 1) = (s₂ + s₁) + 1 by omega, OracleFinTM2.runCost_step_some _ _ _ hs,
        OracleFinTM2.runCost_step_some _ _ _ hs, ih']; omega

private lemma oracleCfg_ext {tm : OracleFinTM2} {c₁ c₂ : tm.Cfg}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma oracleRun_step (tm : OracleFinTM2)
    (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) {c c' : tm.Cfg} {cost : ℕ}
    (h : tm.step oracle c = some (c', cost)) :
    (flip bind (tm.stepCfg oracle))^[1] (some c) = some c' := by
  rw [Function.iterate_one]
  change Option.bind (some c) (tm.stepCfg oracle) = some c'
  rw [Option.bind_some, OracleFinTM2.stepCfg_def, h, Option.map_some]

private lemma moveStmt_eval (tm : OracleFinTM2)
    (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns))
    (kSrc kDst : tm.K) (hne : kSrc ≠ kDst) (dflt : tm.Γ kDst) (tr : tm.Γ kSrc → tm.Γ kDst)
    (getOpt : tm.σ → Option (tm.Γ kDst)) (setOpt : Option (tm.Γ kDst) → tm.σ)
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop lDone : tm.Λ)
    (hm : tm.m lLoop = .inl (moveStmt kSrc kDst dflt tr getOpt setOpt tm.initialState lLoop lDone))
    (S₀ : ∀ k, List (tm.Γ k)) (u : List (tm.Γ kSrc)) (acc : List (tm.Γ kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (tm.stepCfg oracle))^[s]
          (some ⟨some lLoop, tm.initialState,
            Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨some lDone, tm.initialState,
          Function.update (Function.update S₀ kSrc []) kDst (u.reverse.map tr ++ acc)⟩ ∧
      tm.runCost oracle s ⟨some lLoop, tm.initialState,
          Function.update (Function.update S₀ kSrc u) kDst acc⟩ ≤ u.length + 1 := by
  let _ := tm.kDecidableEq
  induction u generalizing acc with
  | nil =>
    have hksrc : Function.update (Function.update S₀ kSrc []) kDst acc kSrc = [] := by
      rw [Function.update_of_ne hne, Function.update_self]
    have hupd : Function.update (Function.update (Function.update S₀ kSrc []) kDst acc)
        kSrc [] = Function.update (Function.update S₀ kSrc []) kDst acc := by
      funext k; by_cases h1 : k = kDst
      · subst h1; simp [hne.symm]
      · rw [Function.update_of_ne h1]
        by_cases h2 : k = kSrc <;> [ (subst h2; simp); simp [h1, h2] ]
    have hst : tm.step oracle ⟨some lLoop, tm.initialState,
        Function.update (Function.update S₀ kSrc []) kDst acc⟩ =
        some (⟨some lDone, tm.initialState,
          Function.update (Function.update S₀ kSrc []) kDst acc⟩, 1) := by
      simp [OracleFinTM2.step_def, hm, moveStmt, TM2.stepAux, hksrc, hget_none, hupd]
    exact ⟨1, by simp, oracleRun_step tm oracle hst, by simp [hst]⟩
  | cons x xs ih =>
    have hksrc : Function.update (Function.update S₀ kSrc (x :: xs)) kDst acc kSrc = x :: xs := by
      rw [Function.update_of_ne hne, Function.update_self]
    have hkdst : Function.update (Function.update (Function.update S₀ kSrc (x :: xs)) kDst acc)
        kSrc xs kDst = acc := by rw [Function.update_of_ne hne.symm, Function.update_self]
    have hupd : Function.update (Function.update
        (Function.update (Function.update S₀ kSrc (x :: xs)) kDst acc) kSrc xs) kDst
        (tr x :: acc) = Function.update (Function.update S₀ kSrc xs) kDst (tr x :: acc) := by
      funext k; by_cases h1 : k = kDst
      · subst h1; simp
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        by_cases h2 : k = kSrc <;> [ (subst h2; simp); simp [h1, h2] ]
    have hst : tm.step oracle ⟨some lLoop, tm.initialState,
        Function.update (Function.update S₀ kSrc (x :: xs)) kDst acc⟩ =
        some (⟨some lLoop, tm.initialState,
          Function.update (Function.update S₀ kSrc xs) kDst (tr x :: acc)⟩, 1) := by
      simp [OracleFinTM2.step_def, hm, moveStmt, TM2.stepAux, hksrc, hkdst, hget_some, hupd]
    obtain ⟨s, hs, hiter, hcost⟩ := ih (tr x :: acc)
    have htr := oracleRun_trans tm oracle (s₁ := 1) (s₂ := s)
      (oracleRun_step tm oracle hst) hiter
    refine ⟨s + 1, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append]; exact htr.1
    · rw [htr.2, OracleFinTM2.runCost_step_some _ _ _ hst]; simp [List.length_cons]; omega

/-- Reflexivity of polynomial-time Turing reducibility on an injective finite-alphabet encoding
`ea : α → List αΓ`, for any function `f : α → ℕ` whose binary output length is polynomially bounded
in `(ea x).length`. -/
theorem PolyTimeTuringReducibleFun.refl {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (hea : Function.Injective ea) (f : α → ℕ)
    (hbound : ∃ B : Polynomial ℕ, ∀ x, (encodeBinaryNat (f x)).length ≤ B.eval (ea x).length) :
    PolyTimeTuringReducibleFun ea ea f f := by
  classical
  rcases hbound with ⟨B, hB⟩; let _ := Fintype.ofFinite αΓ
  rcases isEmpty_or_nonempty αΓ with hEmp | hNe
  · let Γ₀ : Fin 2 → Type := fun | 0 => αΓ | 1 => Bool
    let m₀ : Fin 2 → TM2.Stmt Γ₀ (Fin 2) Unit ⊕ Fin 2 := fun | 0 => .inr 1 | 1 => .inl .halt
    let tm₀ : OracleFinTM2 :=
      { K := Fin 2, k₀ := 0, k₁ := 1, kQuery := 0, kAns := 1, Γ := Γ₀, Λ := Fin 2, main := 0,
        σ := Unit, initialState := (), m := m₀ }
    refine polyTimeTuringReducibleFun_iff.mpr ⟨⟨tm₀, Equiv.refl αΓ, Equiv.refl Bool, Equiv.refl αΓ,
      Equiv.refl Bool, B + Polynomial.C 2, fun x ↦ ?_⟩⟩
    have hnil : ea x = [] := by cases h : ea x with | nil => rfl | cons a _ => exact hEmp.elim a
    let orc : List (tm₀.Γ tm₀.kQuery) → List (tm₀.Γ tm₀.kAns) := fun q ↦ oracleOf ea f q
    have horc : orc [] = encodeBinaryNat (f x) := by
      simpa [orc, hnil] using oracleOf_apply_of_injective hea f x
    have hstk : (tm₀.initList ((ea x).map (Equiv.refl αΓ).invFun)).stk tm₀.kQuery = [] := by
      simp [OracleFinTM2.initList, tm₀, hnil]
    let c₀Mid : tm₀.Cfg :=
      ⟨some 1, (), (fun | 0 => [] | 1 => encodeBinaryNat (f x) : ∀ k : Fin 2, List (Γ₀ k))⟩
    have hst0 : tm₀.step orc (tm₀.initList ((ea x).map (Equiv.refl αΓ).invFun)) =
        some (c₀Mid, 1 + (encodeBinaryNat (f x)).length) := by
      rw [OracleFinTM2.step_def]
      change some (TM2.Cfg.mk (some 1) () (Function.update (Function.update
        (tm₀.initList ((ea x).map (Equiv.refl αΓ).invFun)).stk tm₀.kQuery []) tm₀.kAns
        (orc ((tm₀.initList ((ea x).map (Equiv.refl αΓ).invFun)).stk tm₀.kQuery))),
        1 + (orc ((tm₀.initList ((ea x).map (Equiv.refl αΓ).invFun)).stk tm₀.kQuery)).length) = _
      rw [hstk, horc]
      refine congrArg (fun c : tm₀.Cfg ↦ some (c, 1 + (encodeBinaryNat (f x)).length))
        (oracleCfg_ext rfl rfl fun k ↦ ?_)
      fin_cases k <;> simp [tm₀, c₀Mid]
    have hst1 : tm₀.step orc c₀Mid =
        some (tm₀.haltList ((encodeBinaryNat (f x)).map (Equiv.refl Bool).invFun), 1) := by
      rw [OracleFinTM2.step_def]
      change some (TM2.stepAux TM2.Stmt.halt () c₀Mid.stk, 1) = _
      refine congrArg (fun c : tm₀.Cfg ↦ some (c, 1)) (oracleCfg_ext rfl rfl fun k ↦ ?_)
      fin_cases k <;> simp [OracleFinTM2.haltList, tm₀, c₀Mid]
    have hq : (fun q ↦ (oracleOf ea f (q.map (Equiv.refl αΓ))).map (Equiv.refl Bool).invFun) =
        orc := by funext q; simp [orc]
    have hrun := oracleRun_trans tm₀ orc (oracleRun_step tm₀ orc hst0) (oracleRun_step tm₀ orc hst1)
    have hmap1 : List.map (Equiv.refl αΓ).invFun (ea x) = ea x := List.map_id _
    have hmap2 : List.map (Equiv.refl Bool).invFun (encodeBinaryNat (f x)) =
        encodeBinaryNat (f x) := List.map_id _
    refine ⟨1 + 1, ?_, ?_⟩
    · rw [hq, hmap1, hmap2]
      simpa only [Option.map_some, hmap1, hmap2] using hrun.1
    · rw [hq, hrun.2, OracleFinTM2.runCost_step_some _ _ _ hst0,
        OracleFinTM2.runCost_step_some _ _ _ hst1]
      have hBx := hB x
      simp only [OracleFinTM2.runCost_zero, add_zero, Polynomial.eval_add, Polynomial.eval_C]
      omega
  · let a₀ : αΓ := Classical.choice hNe
    let Γ' : Fin 4 → Type := fun | 0 => αΓ | 1 => αΓ | 2 => Bool | 3 => αΓ
    let m' : Fin 4 → TM2.Stmt Γ' (Fin 4) (Option αΓ) ⊕ Fin 4 := fun
      | 0 => .inl (moveStmt (Γ := Γ') 0 3 a₀ id id (fun o ↦ o) none 0 1)
      | 1 => .inl (moveStmt (Γ := Γ') 3 1 a₀ id id (fun o ↦ o) none 1 2)
      | 2 => .inr 3 | 3 => .inl .halt
    let tm' : OracleFinTM2 :=
      { K := Fin 4, k₀ := 0, k₁ := 2, kQuery := 1, kAns := 2, Γ := Γ', Λ := Fin 4, main := 0,
        σ := Option αΓ, initialState := none, m := m' }
    refine polyTimeTuringReducibleFun_iff.mpr ⟨⟨tm', Equiv.refl αΓ, Equiv.refl Bool, Equiv.refl αΓ,
      Equiv.refl Bool, Polynomial.C 2 * Polynomial.X + B + Polynomial.C 4, fun x ↦ ?_⟩⟩
    let L := ea x
    let orc : List (tm'.Γ tm'.kQuery) → List (tm'.Γ tm'.kAns) := fun q ↦ oracleOf ea f q
    let emp : ∀ k : Fin 4, List (Γ' k) := fun _ ↦ []
    have hne03 : (0 : Fin 4) ≠ 3 := by decide
    have hne31 : (3 : Fin 4) ≠ 1 := by decide
    have h01 := moveStmt_eval tm' orc 0 3 hne03 a₀ id id (fun o ↦ o)
      (fun _ ↦ rfl) rfl 0 1 rfl emp L []
    have hc0 : ⟨some 0, (none : Option αΓ), Function.update (Function.update emp 0 L) 3 []⟩ =
        tm'.initList (L.map (Equiv.refl αΓ).invFun) :=
      oracleCfg_ext rfl rfl fun k ↦ by fin_cases k <;> simp [OracleFinTM2.initList, tm', emp]
    have hc1 : Function.update (Function.update emp 0 []) 3 (L.reverse.map id ++ []) =
        Function.update (Function.update emp 3 L.reverse) 1 [] := by
      refine funext fun k ↦ ?_; fin_cases k <;> simp [emp]
    rw [hc0, hc1] at h01
    let s₁ := Classical.choose h01
    have hiter₁ : (flip bind (tm'.stepCfg orc))^[s₁]
          (some (tm'.initList (L.map (Equiv.refl αΓ).invFun))) =
        some ⟨some 1, tm'.initialState, Function.update (Function.update emp 3 L.reverse) 1 []⟩ :=
      (Classical.choose_spec h01).2.1
    have hcost₁ : tm'.runCost orc s₁ (tm'.initList (L.map (Equiv.refl αΓ).invFun)) ≤
        (ea x).length + 1 := (Classical.choose_spec h01).2.2
    have h12 := moveStmt_eval tm' orc 3 1 hne31 a₀ id id (fun o ↦ o)
      (fun _ ↦ rfl) rfl 1 2 rfl emp L.reverse []
    let cMid : tm'.Cfg :=
      ⟨some 2, tm'.initialState,
        (fun | 0 => [] | 1 => L | 2 => [] | 3 => [] : ∀ k : Fin 4, List (Γ' k))⟩
    let cPost : tm'.Cfg :=
      ⟨some 3, tm'.initialState,
        (fun | 0 => [] | 1 => [] | 2 => encodeBinaryNat (f x) | 3 => [] :
          ∀ k : Fin 4, List (Γ' k))⟩
    have hc2 : Function.update (Function.update emp 3 []) 1 (L.reverse.reverse.map id ++ []) =
        cMid.stk := by
      refine funext fun k ↦ ?_; fin_cases k <;> simp [emp, cMid]
    rw [hc2] at h12
    let s₂ := Classical.choose h12
    have hiter₂ : (flip bind (tm'.stepCfg orc))^[s₂]
          (some ⟨some 1, tm'.initialState,
            Function.update (Function.update emp 3 L.reverse) 1 []⟩) = some cMid :=
      (Classical.choose_spec h12).2.1
    have hcost₂ : tm'.runCost orc s₂
          ⟨some 1, tm'.initialState, Function.update (Function.update emp 3 L.reverse) 1 []⟩ ≤
        (ea x).length + 1 :=
      (Classical.choose_spec h12).2.2.trans_eq (by simp [L])
    have horc : orc L = encodeBinaryNat (f x) := oracleOf_apply_of_injective hea f x
    have hst2 : tm'.step orc cMid = some (cPost, 1 + (encodeBinaryNat (f x)).length) := by
      rw [OracleFinTM2.step_def]
      change some (TM2.Cfg.mk (some 3) tm'.initialState (Function.update
        (Function.update cMid.stk tm'.kQuery []) tm'.kAns (orc L)),
        1 + (orc L).length) = _
      rw [horc]
      refine congrArg (fun c : tm'.Cfg ↦ some (c, 1 + (encodeBinaryNat (f x)).length))
        (oracleCfg_ext rfl rfl fun k ↦ ?_)
      fin_cases k <;> simp [tm', cMid, cPost]
    have hst3 : tm'.step orc cPost =
        some (tm'.haltList ((encodeBinaryNat (f x)).map (Equiv.refl Bool).invFun), 1) := by
      rw [OracleFinTM2.step_def]
      change some (TM2.stepAux TM2.Stmt.halt tm'.initialState cPost.stk, 1) = _
      refine congrArg (fun c : tm'.Cfg ↦ some (c, 1)) (oracleCfg_ext rfl rfl fun k ↦ ?_)
      fin_cases k <;> simp [OracleFinTM2.haltList, tm', cPost]
    have htr12 := oracleRun_trans tm' orc hiter₁ hiter₂
    have htr123 := oracleRun_trans tm' orc htr12.1 (oracleRun_step tm' orc hst2)
    have htr1234 := oracleRun_trans tm' orc htr123.1 (oracleRun_step tm' orc hst3)
    have hq : (fun q ↦ (oracleOf ea f (q.map (Equiv.refl αΓ))).map (Equiv.refl Bool).invFun) =
        orc := by funext q; simp [orc]
    have hmap1 : List.map (Equiv.refl αΓ).invFun (ea x) = ea x := List.map_id _
    have hmap2 : List.map (Equiv.refl Bool).invFun (encodeBinaryNat (f x)) =
        encodeBinaryNat (f x) := List.map_id _
    refine ⟨1 + (1 + (s₂ + s₁)), ?_, ?_⟩
    · rw [hq, hmap1, hmap2]
      simpa only [Option.map_some, L, hmap1, hmap2] using htr1234.1
    · rw [hq, htr1234.2, htr123.2, htr12.2, OracleFinTM2.runCost_step_some _ _ _ hst2,
        OracleFinTM2.runCost_step_some _ _ _ hst3]
      have hBx := hB x
      simp only [OracleFinTM2.runCost_zero, add_zero, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega

/-- Every `#P` function over an injective finite-alphabet encoding `ea` is polynomial-time Turing
reducible to itself. -/
theorem PolyTimeTuringReducibleFun.refl_of_inSharpP {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} (hea : Function.Injective ea) {f : α → ℕ} (hf : InSharpP ea f) :
    PolyTimeTuringReducibleFun ea ea f f :=
  PolyTimeTuringReducibleFun.refl ea hea f hf.length_encodeBinaryNat_le_poly

/-- Congruence transfer of `PolyTimeTuringReducibleFun` whenever
`oracleOf eb₁ g₁ = oracleOf eb₂ g₂`. -/
theorem PolyTimeTuringReducibleFun.of_oracle_eq {α β₁ β₂ αΓ βΓ : Type}
    {ea : α → List αΓ} {eb₁ : β₁ → List βΓ} {eb₂ : β₂ → List βΓ}
    {f : α → ℕ} {g₁ : β₁ → ℕ} {g₂ : β₂ → ℕ}
    (horacle : oracleOf eb₁ g₁ = oracleOf eb₂ g₂)
    (h : PolyTimeTuringReducibleFun ea eb₁ f g₁) :
    PolyTimeTuringReducibleFun ea eb₂ f g₂ := by
  rw [polyTimeTuringReducibleFun_def] at h ⊢; rwa [← horacle]

/-- Congruence transfer of `IsSharpPHard` whenever `oracleOf eb₁ g₁ = oracleOf eb₂ g₂`. -/
theorem IsSharpPHard.of_oracle_eq {β₁ β₂ βΓ : Type}
    {eb₁ : β₁ → List βΓ} {eb₂ : β₂ → List βΓ} {g₁ : β₁ → ℕ} {g₂ : β₂ → ℕ}
    (horacle : oracleOf eb₁ g₁ = oracleOf eb₂ g₂)
    (h : IsSharpPHard eb₁ g₁) : IsSharpPHard eb₂ g₂ :=
  fun ea f hf ↦ (h ea f hf).of_oracle_eq horacle

/-- Congruence transfer of `IsSharpPComplete` when `oracleOf eb₁ g₁ = oracleOf eb₂ g₂` and
`InSharpP eb₂ g₂` holds. -/
theorem IsSharpPComplete.of_oracle_eq {β₁ β₂ βΓ : Type}
    {eb₁ : β₁ → List βΓ} {eb₂ : β₂ → List βΓ} {g₁ : β₁ → ℕ} {g₂ : β₂ → ℕ}
    (horacle : oracleOf eb₁ g₁ = oracleOf eb₂ g₂) (hg₂ : InSharpP eb₂ g₂)
    (h : IsSharpPComplete eb₁ g₁) : IsSharpPComplete eb₂ g₂ :=
  ⟨hg₂, IsSharpPHard.of_oracle_eq horacle h.2⟩

end Computability

/-! ### Section 3: Canonical `(0, 1)`-Matrix Permanent, `#P`-Membership, and Witnesses -/

namespace Computability

/-- Canonical carrier for square `(0, 1)`-matrices: a dimension `n : ℕ` paired with an
`n × n` Boolean matrix `Matrix (Fin n) (Fin n) Bool`. -/
abbrev ZeroOneMat : Type := Σ n : ℕ, Matrix (Fin n) (Fin n) Bool

/-- Extensionality for `ZeroOneMat`. -/
@[ext (iff := false)]
theorem ZeroOneMat.ext {M₁ M₂ : ZeroOneMat} (hn : M₁.1 = M₂.1)
    (hentry : ∀ i j : Fin M₁.1, M₁.2 i j = M₂.2 (Fin.cast hn i) (Fin.cast hn j)) :
    M₁ = M₂ := by
  rcases M₁ with ⟨n₁, A₁⟩; rcases M₂ with ⟨n₂, A₂⟩
  dsimp only at hn; subst hn; exact Sigma.ext rfl (heq_of_eq (Matrix.ext hentry))

private def zeroOneMatBits (M : ZeroOneMat) : List Bool :=
  (List.finRange M.1).flatMap fun i ↦ (List.finRange M.1).map fun j ↦ M.2 i j

/-- Canonical encoding of `M : ZeroOneMat` into `List (Bool ⊕ Unit)` via
`encodeProdList unaryUnit id` applied to `(M.1, rowMajorBits M)` and mapped by `Sum.swap`
so `Bool` sits in `Sum.inl` and unary dimension tokens sit in `Sum.inr`. -/
def encodeZeroOneMatrix (M : ZeroOneMat) : List (Bool ⊕ Unit) :=
  (encodeProdList unaryUnit id
    (M.1, (List.finRange M.1).flatMap fun i ↦ (List.finRange M.1).map fun j ↦ M.2 i j)).map
    Sum.swap

lemma encodeZeroOneMatrix_def (M : ZeroOneMat) :
    encodeZeroOneMatrix M =
      (encodeProdList unaryUnit id
        (M.1, (List.finRange M.1).flatMap fun i ↦ (List.finRange M.1).map fun j ↦ M.2 i j)).map
        Sum.swap := rfl

@[simp, grind =]
lemma length_encodeZeroOneMatrix (M : ZeroOneMat) :
    (encodeZeroOneMatrix M).length = M.1 + M.1 * M.1 := by
  simp [encodeZeroOneMatrix_def, List.length_flatMap, List.sum_replicate]

private lemma zeroOneMatBits_length (M : ZeroOneMat) : (zeroOneMatBits M).length = M.1 * M.1 := by
  simp [zeroOneMatBits, List.length_flatMap, List.sum_replicate]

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
        have hsub : (k + 1) * n + j.val - (f a).length = k * n + j.val := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa using haux (List.finRange n) i.val (by simp)

private lemma zeroOneMatBits_getD (M : ZeroOneMat) (i j : Fin M.1) :
    (zeroOneMatBits M).getD (i.val * M.1 + j.val) false = M.2 i j := by
  have hidx : i.val * M.1 + j.val < (zeroOneMatBits M).length := by
    rw [zeroOneMatBits_length]; nlinarith [i.isLt, j.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  simpa [zeroOneMatBits] using
    flatMap_finRange_getElem (fun a ↦ (List.finRange M.1).map fun b ↦ M.2 a b)
      (fun _ ↦ by simp) i j

/-- `encodeZeroOneMatrix` is injective on `ZeroOneMat`. -/
theorem encodeZeroOneMatrix_injective : Function.Injective encodeZeroOneMatrix := by
  intro M₁ M₂ h
  have hswap : encodeProdList unaryUnit id (M₁.1, zeroOneMatBits M₁) =
      encodeProdList unaryUnit id (M₂.1, zeroOneMatBits M₂) := by
    simpa [encodeZeroOneMatrix_def, zeroOneMatBits, List.map_map, Function.comp_def] using
      congrArg (List.map Sum.swap) h
  have hn : M₁.1 = M₂.1 := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using
      congrArg (fun l : List (Unit ⊕ Bool) ↦ (l.filterMap Sum.getLeft?).length) hswap
  have hbits : zeroOneMatBits M₁ = zeroOneMatBits M₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getRight?) hswap
  refine ZeroOneMat.ext hn fun i j ↦ ?_
  have hidx : i.val * M₁.1 + j.val = (Fin.cast hn i).val * M₂.1 + (Fin.cast hn j).val := by
      simp [hn]
  rw [← zeroOneMatBits_getD M₁ i j, ← zeroOneMatBits_getD M₂ (Fin.cast hn i) (Fin.cast hn j),
    hbits, hidx]

/-- Exact permanent of a `(0, 1)`-matrix `M : ZeroOneMat`, computed over `ℕ`. -/
def zeroOnePermCount (M : ZeroOneMat) : ℕ :=
  ((M.2.map fun b ↦ if b then (1 : ℕ) else 0)).permanent

lemma zeroOnePermCount_def (M : ZeroOneMat) :
    zeroOnePermCount M = ((M.2.map fun b ↦ if b then (1 : ℕ) else 0)).permanent := rfl

/-- Cardinality characterization: `zeroOnePermCount M` equals `Nat.card` of permutations
`σ : Equiv.Perm (Fin M.1)` supported inside `M` (`∀ j, M.2 (σ j) j = true`). -/
theorem zeroOnePermCount_eq_natCard (M : ZeroOneMat) :
    zeroOnePermCount M = Nat.card {σ : Equiv.Perm (Fin M.1) // ∀ j, M.2 (σ j) j = true} := by
  classical
  rw [zeroOnePermCount_def, Matrix.permanent]
  have hprod : ∀ σ : Equiv.Perm (Fin M.1),
      (∏ j : Fin M.1, (if M.2 (σ j) j then (1 : ℕ) else 0)) =
        if (∀ j, M.2 (σ j) j = true) then 1 else 0 := fun σ ↦ by
    by_cases h : ∀ j, M.2 (σ j) j = true
    · simp [h]
    · rw [ite_eq_right h]; push Not at h; rcases h with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Bool.eq_false_iff.mpr hj])
  simp_rw [Matrix.map_apply, hprod]; rw [Finset.sum_boole, Nat.cast_id]
  exact (Nat.subtype_card (Finset.univ.filter fun σ : Equiv.Perm (Fin M.1) ↦
    ∀ j, M.2 (σ j) j = true) fun σ ↦ by simp).symm

section PermVerifierHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  ComputableInPolyTime.comp (ComputableInPolyTime.prodMk hf hg) computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  ComputableInPolyTime.comp (ComputableInPolyTime.prodMk hf hg) computableInPolyTime_mul_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  ComputableInPolyTime.comp (ComputableInPolyTime.prodMk hf hg) computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  ComputableInPolyTime.comp (ComputableInPolyTime.prodMk hf hg) computableInPolyTime_list_getD
end PermVerifierHelpers

private def permVerifier (p : ZeroOneMat × List Bool) : Bool :=
  let n := p.1.1; let w := p.2
  decide (w.length = n * n) &&
  ((List.range (n * n)).all fun idx ↦ !(w.getD idx false) || (zeroOneMatBits p.1).getD idx false) &&
  ((List.range n).all fun i ↦
    decide (((List.range n).filter fun j ↦ w.getD (i * n + j) false).length = 1)) &&
  ((List.range n).all fun j ↦
    decide (((List.range n).filter fun i ↦ w.getD (i * n + j) false).length = 1))

private lemma permVerifier_eq_true_iff (M : ZeroOneMat) (w : List Bool) :
    permVerifier (M, w) = true ↔
      w.length = M.1 * M.1 ∧
      (∀ idx < M.1 * M.1, w.getD idx false = true → (zeroOneMatBits M).getD idx false = true) ∧
      (∀ i < M.1, ((List.range M.1).filter fun j ↦ w.getD (i * M.1 + j) false).length = 1) ∧
      (∀ j < M.1, ((List.range M.1).filter fun i ↦ w.getD (i * M.1 + j) false).length = 1) := by
  simp only [permVerifier, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hlen, hsupp, hrow, hcol⟩
    refine ⟨hlen, fun idx hidx hw ↦ ?_, hrow, hcol⟩
    rcases hsupp idx hidx with hbf | hmb
    · exact absurd hw (by rw [hbf]; decide)
    · exact hmb
  · rintro ⟨hlen, hsupp, hrow, hcol⟩
    refine ⟨hlen, fun idx hidx ↦ ?_, hrow, hcol⟩
    by_cases hw : w.getD idx false = true
    · exact Or.inr (hsupp idx hidx hw)
    · exact Or.inl (Bool.eq_false_iff.mpr hw)

private lemma existsUnique_fin_of_filter_range_eq_one {n : ℕ} {P : ℕ → Bool}
    (h : ((List.range n).filter P).length = 1) : ∃! k : Fin n, P k.val = true := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
  obtain ⟨harn, hPa⟩ := List.mem_filter.mp (by rw [ha]; simp : a ∈ (List.range n).filter P)
  refine ⟨⟨a, List.mem_range.mp harn⟩, hPa, fun k hk ↦ ?_⟩
  have hkmem : k.val ∈ (List.range n).filter P :=
      List.mem_filter.mpr ⟨List.mem_range.mpr k.isLt, hk⟩
  rw [ha, List.mem_singleton] at hkmem; exact Fin.ext hkmem

private lemma length_filter_range_eq_one {n k : ℕ} (hk : k < n) :
    ((List.range n).filter fun j ↦ decide (j = k)).length = 1 := by
  induction n with
  | zero => simp at hk
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hkn : k = n
    · subst hkn
      have h0 : ((List.range k).filter fun j ↦ decide (j = k)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro j hj; simp [show j ≠ k by have := List.mem_range.mp hj; omega]
      simp [h0]
    · simp [ih (by omega : k < n), Ne.symm hkn]

private def permToBits {n : ℕ} (σ : Equiv.Perm (Fin n)) : List Bool :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ decide (σ j = i)

private lemma permToBits_length {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permToBits σ).length = n * n := by
  simp [permToBits, List.length_flatMap, List.sum_replicate]

private lemma permToBits_getD {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permToBits σ).getD (i.val * n + j.val) false = decide (σ j = i) := by
  have hidx : i.val * n + j.val < (permToBits σ).length := by
    rw [permToBits_length]; nlinarith [i.isLt, j.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  simpa [permToBits] using
    flatMap_finRange_getElem (fun a ↦ (List.finRange n).map fun b ↦ decide (σ b = a))
      (fun _ ↦ by simp) i j

private noncomputable def witnessToPerm (M : ZeroOneMat) (w : List Bool)
    (hw : permVerifier (M, w) = true) :
    {σ : Equiv.Perm (Fin M.1) // ∀ j, M.2 (σ j) j = true} := by
  classical
  obtain ⟨_, hsupp, hrow, hcol⟩ := (permVerifier_eq_true_iff M w).mp hw
  have hrowU : ∀ i : Fin M.1, ∃! j : Fin M.1, w.getD (i.val * M.1 + j.val) false = true :=
    fun i ↦ existsUnique_fin_of_filter_range_eq_one (hrow i.val i.isLt)
  have hcolU : ∀ j : Fin M.1, ∃! i : Fin M.1, w.getD (i.val * M.1 + j.val) false = true :=
    fun j ↦ existsUnique_fin_of_filter_range_eq_one (hcol j.val j.isLt)
  let f : Fin M.1 → Fin M.1 := fun j ↦ (hcolU j).exists.choose
  let g : Fin M.1 → Fin M.1 := fun i ↦ (hrowU i).exists.choose
  have hf : ∀ j, w.getD ((f j).val * M.1 + j.val) false = true :=
      fun j ↦ (hcolU j).exists.choose_spec
  have hg : ∀ i, w.getD (i.val * M.1 + (g i).val) false = true :=
      fun i ↦ (hrowU i).exists.choose_spec
  refine ⟨⟨f, g, fun j ↦ (hrowU (f j)).unique (hg (f j)) (hf j),
      fun i ↦ (hcolU (g i)).unique (hf (g i)) (hg i)⟩, fun j ↦ ?_⟩
  have hmb := hsupp ((f j).val * M.1 + j.val) (by nlinarith [(f j).isLt, j.isLt]) (hf j)
  rw [zeroOneMatBits_getD] at hmb; exact hmb

private lemma witnessToPerm_getD (M : ZeroOneMat) (w : List Bool)
    (hw : permVerifier (M, w) = true) (j : Fin M.1) :
    w.getD (((witnessToPerm M w hw).val j).val * M.1 + j.val) false = true := by
  classical
  dsimp only [witnessToPerm]
  exact (((existsUnique_fin_of_filter_range_eq_one
    (((permVerifier_eq_true_iff M w).mp hw).2.2.2 j.val j.isLt))).exists.choose_spec)

private noncomputable def permEquivWitness (M : ZeroOneMat) :
    {w : List Bool // permVerifier (M, w) = true} ≃
      {σ : Equiv.Perm (Fin M.1) // ∀ j, M.2 (σ j) j = true} := by
  let ofPerm (σ : {σ : Equiv.Perm (Fin M.1) // ∀ j, M.2 (σ j) j = true}) :
      {w : List Bool // permVerifier (M, w) = true} := by
    refine ⟨permToBits σ.val, (permVerifier_eq_true_iff M (permToBits σ.val)).mpr ?_⟩
    refine ⟨permToBits_length σ.val, fun idx hidx hw ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hn0 : 0 < M.1 := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
      let r : Fin M.1 := ⟨idx / M.1, Nat.div_lt_of_lt_mul (by omega)⟩
      let c : Fin M.1 := ⟨idx % M.1, Nat.mod_lt _ hn0⟩
      have hrc : r.val * M.1 + c.val = idx := by dsimp only [r, c]; rw [mul_comm, Nat.div_add_mod]
      rw [← hrc, permToBits_getD] at hw
      rw [← hrc, zeroOneMatBits_getD, ← of_decide_eq_true hw]; exact σ.property c
    · have hcongr : ((List.range M.1).filter fun j ↦
          (permToBits σ.val).getD (i * M.1 + j) false) =
          (List.range M.1).filter fun j ↦ decide (j = (σ.val.symm ⟨i, hi⟩).val) := by
        refine List.filter_congr fun j hj ↦ ?_
        have hjm : j < M.1 := List.mem_range.mp hj
        rw [permToBits_getD σ.val ⟨i, hi⟩ ⟨j, hjm⟩, decide_eq_decide]
        exact ⟨fun h ↦ congrArg Fin.val ((Equiv.eq_symm_apply σ.val).mpr h),
          fun h ↦ (Equiv.eq_symm_apply σ.val).mp (Fin.ext h)⟩
      rw [hcongr]; exact length_filter_range_eq_one (σ.val.symm ⟨i, hi⟩).isLt
    · have hcongr : ((List.range M.1).filter fun i ↦
          (permToBits σ.val).getD (i * M.1 + j) false) =
          (List.range M.1).filter fun i ↦ decide (i = (σ.val ⟨j, hj⟩).val) := by
        refine List.filter_congr fun i hi ↦ ?_
        have him : i < M.1 := List.mem_range.mp hi
        rw [permToBits_getD σ.val ⟨i, him⟩ ⟨j, hj⟩, decide_eq_decide]
        exact ⟨fun h ↦ congrArg Fin.val h.symm, fun h ↦ (Fin.ext h).symm⟩
      rw [hcongr]; exact length_filter_range_eq_one (σ.val ⟨j, hj⟩).isLt
  refine ⟨fun w ↦ witnessToPerm M w.val w.property, ofPerm, fun ⟨w, hw⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · obtain ⟨hlen, _, _, hcol⟩ := (permVerifier_eq_true_iff M w).mp hw
    apply Subtype.ext; dsimp only [ofPerm]
    refine List.ext_getElem (by rw [permToBits_length, hlen]) fun idx h1 h2 ↦ ?_
    have hidx : idx < M.1 * M.1 := by simpa [permToBits_length] using h1
    have hn0 : 0 < M.1 := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
    let r : Fin M.1 := ⟨idx / M.1, Nat.div_lt_of_lt_mul (by omega)⟩
    let c : Fin M.1 := ⟨idx % M.1, Nat.mod_lt _ hn0⟩
    have hrc : r.val * M.1 + c.val = idx := by dsimp only [r, c]; rw [mul_comm, Nat.div_add_mod]
    have hget_l : (permToBits (witnessToPerm M w hw).val)[idx]'h1 =
        (permToBits (witnessToPerm M w hw).val).getD (r.val * M.1 + c.val) false := by
      rw [hrc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
    have hget_r : w[idx]'h2 = w.getD (r.val * M.1 + c.val) false := by
      rw [hrc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [hget_l, hget_r, permToBits_getD]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    have hcolU := existsUnique_fin_of_filter_range_eq_one (hcol c.val c.isLt)
    have hf := witnessToPerm_getD M w hw c
    exact ⟨fun hr ↦ hr ▸ hf, fun hwt ↦ hcolU.unique hf hwt⟩
  · apply Subtype.ext; ext j
    have hcol := ((permVerifier_eq_true_iff M (permToBits σ)).mp
        (ofPerm ⟨σ, hσ⟩).property).2.2.2 j.val j.isLt
    have hcolU := existsUnique_fin_of_filter_range_eq_one hcol
    have h1 := witnessToPerm_getD M (permToBits σ) (ofPerm ⟨σ, hσ⟩).property j
    have h2 : (permToBits σ).getD ((σ j).val * M.1 + j.val) false = true := by
      rw [permToBits_getD]; simp
    exact congrArg Fin.val (hcolU.unique h1 h2)

/-- Unconditional `#P`-membership of the `(0, 1)`-matrix permanent (`zeroOnePermCount`). -/
theorem zeroOnePermCount_inSharpP : InSharpP encodeZeroOneMatrix zeroOnePermCount := by
  have hDim0 : ComputableInPolyTime encodeZeroOneMatrix unaryUnit (fun M ↦ M.1) := by
    rcases computableInPolyTime_iff.mp (ComputableInPolyTime.comp
      (computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Unit → Option Unit))
      (computableInPolyTime_length (id : List Unit → List Unit))) with ⟨Md⟩
    refine computableInPolyTime_iff.mpr ⟨{ Md with outputsFun := fun M ↦ ?_ }⟩
    have hout := Md.outputsFun (encodeZeroOneMatrix M)
    have heq : (List.filterMap Sum.getRight? (encodeZeroOneMatrix M)).length = M.1 := by
      simp [encodeZeroOneMatrix_def, List.filterMap_append, List.filterMap_map,
        Function.comp_def]
    simpa only [Function.comp_apply, id_eq, heq] using hout
  have hBits0 : ComputableInPolyTime encodeZeroOneMatrix (id : List Bool → List Bool)
      zeroOneMatBits := by
    refine (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ Unit → Option Bool)).reencode
      fun M ↦ ?_
    simp [encodeZeroOneMatrix_def, zeroOneMatBits, List.filterMap_append, List.filterMap_map,
      Function.comp_def]
  let enc := encodeProdList encodeZeroOneMatrix (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) := pfst.comp hDim0
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ zeroOneMatBits p.1) :=
    pfst.comp hBits0
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have hwLen : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.length) :=
    ComputableInPolyTime.comp hw (computableInPolyTime_length (id : List Bool → List Bool))
  have hnn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1 * p.1.1) := pmul hn hn
  have hLenChk := peq hwLen hnn
  have hSuppChk := hnn.forall_lt ((pgetD (pfst.comp hw) psnd).not.or
    (pgetD (pfst.comp hbits) psnd))
  have hRowCnt : ComputableInPolyTime enc1 unaryUnit
      (fun q : (ZeroOneMat × List Bool) × ℕ ↦
        ((List.range q.1.1.1).filter fun j ↦ q.1.2.getD (q.2 * q.1.1.1 + j) false).length) :=
    (pfst.comp hn).count_lt (pgetD (ComputableInPolyTime.comp (pfst.comp pfst) hw)
      (padd (pmul (pfst.comp psnd) (ComputableInPolyTime.comp (pfst.comp pfst) hn)) psnd))
  have hRowChk := hn.forall_lt (peq hRowCnt (pconst 1))
  have hColCnt : ComputableInPolyTime enc1 unaryUnit
      (fun q : (ZeroOneMat × List Bool) × ℕ ↦
        ((List.range q.1.1.1).filter fun i ↦ q.1.2.getD (i * q.1.1.1 + q.2) false).length) :=
    (pfst.comp hn).count_lt (pgetD (ComputableInPolyTime.comp (pfst.comp pfst) hw)
      (padd (pmul psnd (ComputableInPolyTime.comp (pfst.comp pfst) hn)) (pfst.comp psnd)))
  have hColChk := hn.forall_lt (peq hColCnt (pconst 1))
  have hV : ComputableInPolyTime enc encodeBool permVerifier :=
    (((hLenChk.and hSuppChk).and hRowChk).and hColChk).of_eq fun ⟨M, w⟩ ↦ by simp [permVerifier]
  refine inSharpP_iff.mpr ⟨Polynomial.X, permVerifier, hV, fun M ↦ ?_⟩
  rw [countP_allBoolListsLe_eq_natCard, zeroOnePermCount_eq_natCard]
  have heqSub : {w : List Bool // w.length ≤ Polynomial.X.eval (encodeZeroOneMatrix M).length ∧
      permVerifier (M, w) = true} ≃ {w : List Bool // permVerifier (M, w) = true} :=
    { toFun := fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, by
        have hlen := ((permVerifier_eq_true_iff M w).mp hw).1
        rw [hlen, Polynomial.eval_X, length_encodeZeroOneMatrix]; omega, hw⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (Nat.card_congr (heqSub.trans (permEquivWitness M))).symm

/-- The positive-permanent decision language `{M : ZeroOneMat | 0 < zeroOnePermCount M}` belongs
to `InNP encodeZeroOneMatrix`. -/
theorem zeroOnePermCount_pos_inNP :
    InNP encodeZeroOneMatrix {M : ZeroOneMat | 0 < zeroOnePermCount M} :=
  zeroOnePermCount_inSharpP.inNP_pos

/-- Canonical `n × n` identity `(0, 1)`-matrix `Iₙ`. -/
def zeroOneMatId (n : ℕ) : ZeroOneMat := ⟨n, Matrix.of fun i j ↦ decide (i = j)⟩

/-- Canonical `n × n` all-ones `(0, 1)`-matrix `Jₙ`. -/
def zeroOneMatAllOnes (n : ℕ) : ZeroOneMat := ⟨n, Matrix.of fun _ _ ↦ true⟩

/-- Canonical `n × n` all-zeros `(0, 1)`-matrix `0ₙ`. -/
def zeroOneMatZero (n : ℕ) : ZeroOneMat := ⟨n, Matrix.of fun _ _ ↦ false⟩

/-- The permanent of the `n × n` identity `(0, 1)`-matrix equals `1`. -/
theorem zeroOnePermCount_zeroOneMatId (n : ℕ) : zeroOnePermCount (zeroOneMatId n) = 1 := by
  change (Matrix.map (Matrix.of fun i j : Fin n ↦ decide (i = j))
    fun b ↦ if b then (1 : ℕ) else 0).permanent = 1
  have hm : (Matrix.map (Matrix.of fun i j : Fin n ↦ decide (i = j))
      fun b ↦ if b then (1 : ℕ) else 0) = (1 : Matrix (Fin n) (Fin n) ℕ) := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hm, Matrix.permanent_one]

/-- The permanent of the `n × n` all-ones `(0, 1)`-matrix equals `n!`. -/
theorem zeroOnePermCount_zeroOneMatAllOnes (n : ℕ) :
    zeroOnePermCount (zeroOneMatAllOnes n) = n.factorial := by
  change (Matrix.map (Matrix.of fun _ _ : Fin n ↦ true)
    fun b ↦ if b then (1 : ℕ) else 0).permanent = n.factorial
  rw [Matrix.permanent]
  simp [Fintype.card_perm]

/-- The permanent of the `n × n` zero `(0, 1)`-matrix equals `0` whenever `0 < n`. -/
theorem zeroOnePermCount_zeroOneMatZero {n : ℕ} (hn : 0 < n) :
    zeroOnePermCount (zeroOneMatZero n) = 0 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  change (Matrix.map (Matrix.of fun _ _ : Fin n ↦ false)
    fun b ↦ if b then (1 : ℕ) else 0).permanent = 0
  have hm : (Matrix.map (Matrix.of fun _ _ : Fin n ↦ false)
      fun b ↦ if b then (1 : ℕ) else 0) = (0 : Matrix (Fin n) (Fin n) ℕ) := by
    ext i j; simp
  rw [hm, Matrix.permanent_zero]

/-- Concrete `2 × 2` permanent witnesses: `perm(I₂) = 1`, `perm(J₂) = 2`, and `perm(0₂) = 0`. -/
theorem zeroOneMat_two_witnesses :
    zeroOnePermCount (zeroOneMatId 2) = 1 ∧
      zeroOnePermCount (zeroOneMatAllOnes 2) = 2 ∧
      zeroOnePermCount (zeroOneMatZero 2) = 0 :=
  ⟨zeroOnePermCount_zeroOneMatId 2,
   (zeroOnePermCount_zeroOneMatAllOnes 2).trans (by decide),
   zeroOnePermCount_zeroOneMatZero (by decide)⟩

end Computability
