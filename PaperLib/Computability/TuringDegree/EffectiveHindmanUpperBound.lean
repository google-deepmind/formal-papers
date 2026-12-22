/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Ramsey.FiniteSums
public import PaperLib.Computability.TuringDegree.Basic

import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import PaperLib.Computability.TuringDegree.BlockSeq
import PaperLib.Computability.TuringDegree.HindmanFullMatch
import PaperLib.Computability.TuringDegree.HindmanHalfMatch
import PaperLib.Computability.TuringDegree.UniformArithmetical
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Universal

/-!
# Blass–Hirst–Simpson $(\omega + 1)$-Jump Upper Bound for Hindman's Theorem

This module proves the Blass–Hirst–Simpson $(\omega + 1)$-jump upper bound for Hindman's Finite Sums
Theorem unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
following Henry Towsner, *A Simple Proof and Some Difficult Examples for Hindman's Theorem*,
Notre Dame Journal of Formal Logic **53** (2012), no. 1, 53–65 (Section 2, Lemma 2.7 and Theorem
2.8) on top of the effective half-matching and full-matching machinery from `HindmanHalfMatch` and
`HindmanFullMatch`.

## Main declarations

All public declarations live in `namespace PaperLib.Computability`:

- `blassHirstSimpson_omegaPlusOne_upperBound_proved`: for every finite palette size `r : ℕ` and
  every coloring `c : ℕ → Fin r`, there exists a subset `H : Set ℕ` of strictly positive integers
  that is a Hindman solution for `c` and satisfies
  `H.oracle ≤ᵀ (Set.funGraph fun n ↦ (c n).1).omegaJump.jump.oracle`.
-/

public section

open scoped Computability

namespace PaperLib.Computability

open Encodable Denumerable TauCeti.Oracle.Single

/-! ### 1. Total finite-level evaluation inside `Z.omegaJump` -/

private lemma pfun_bind_some {α β : Type} (a : α) (f : α →. β) :
    (Part.some a >>= f) = f a :=
  Part.bind_some a (fun x ↦ f x)

private lemma jump_iter_add_two (Z : Set ℕ) (k : ℕ) :
    Set.jump^[k + 2] Z = (Set.jump^[k] Z).jump.jump := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

private lemma jump_iter_add_three (Z : Set ℕ) (k : ℕ) :
    Set.jump^[k + 3] Z = (Set.jump^[k] Z).jump.jump.jump := by
  rw [Function.iterate_succ_apply', jump_iter_add_two]

private lemma computableIn_ite_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {g : α → Bool} {f₁ f₂ : α → β}
    (hg : ComputableIn O g) (hf₁ : ComputableIn O f₁) (hf₂ : ComputableIn O f₂) :
    ComputableIn O (fun a ↦ if g a then f₁ a else f₂ a) := by
  have h1 : Primrec fun p : (Bool × β) × β ↦ if p.1.1 then p.1.2 else p.2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const true))
      (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact h1.computableIn.comp ((hg.pair hf₁).pair hf₂)

private lemma eval_to_computableIn {O : Set ℕ} {e : Code} {f : ℕ → ℕ}
    (hf : ∀ n, Code.eval O.oracle e n = Part.some (f n)) :
    ComputableIn {O.oracle} f :=
  Code.turingReducible_iff_exists_code.mpr ⟨e, funext hf⟩

private lemma exists_code_of_computableIn {O : Set ℕ} {f : ℕ → ℕ}
    (hf : ComputableIn {O.oracle} f) :
    ∃ e : Code, ∀ n, Code.eval O.oracle e n = Part.some (f n) := by
  obtain ⟨e, he⟩ := Code.turingReducible_iff_exists_code.mp hf
  exact ⟨e, fun n ↦ congrFun he n⟩

open Classical in
/-- Total evaluation of a finite-jump-level computation inside `Z.omegaJump`, returning `0` when
the computation diverges. -/
private noncomputable def safeEvalLevel (Z : Set ℕ) (k : ℕ) (c : Code) (x : ℕ) : ℕ :=
  if h : (Code.eval (Set.jump^[k] Z).oracle c x).Dom then
    (Code.eval (Set.jump^[k] Z).oracle c x).get h
  else 0

private lemma safeEvalLevel_eq {Z : Set ℕ} {k : ℕ} {c : Code} {x y : ℕ}
    (h : Code.eval (Set.jump^[k] Z).oracle c x = Part.some y) :
    safeEvalLevel Z k c x = y := by
  have hdom : (Code.eval (Set.jump^[k] Z).oracle c x).Dom := by rw [h]; trivial
  simp only [safeEvalLevel, hdom, ↓reduceDIte]
  exact Part.get_eq_iff_eq_some.mpr h

private lemma computableIn_safeEvalLevel (Z : Set ℕ) :
    ComputableIn {Z.omegaJump.oracle}
      (fun p : ℕ × Code × ℕ ↦ safeEvalLevel Z p.1 p.2.1 p.2.2) := by
  let idxFn : ℕ → ℕ := fun n ↦
    let p : ℕ × Code × ℕ := ofNat (ℕ × Code × ℕ) n
    Nat.pair (p.1 + 1) (encode (Code.comp p.2.1 (constCode p.2.2)))
  have hidx_prim : Primrec idxFn := by
    have hp : Primrec fun n : ℕ ↦ ofNat (ℕ × Code × ℕ) n := Primrec.ofNat (ℕ × Code × ℕ)
    exact Primrec₂.natPair.comp
      (Primrec.succ.comp (Primrec.fst.comp hp))
      (Primrec.encode.comp
        (Code.primrec₂_comp.comp (Primrec.fst.comp (Primrec.snd.comp hp))
          (primrec_constCode.comp (Primrec.snd.comp (Primrec.snd.comp hp)))))
  let domCheck : ℕ → Bool := fun n ↦ decide (Z.omegaJump.indicator 1 (idxFn n) = 1)
  have hdom_comp : ComputableIn {Z.omegaJump.oracle} domCheck :=
    (PrimrecRel.decide (R := (· = ·)) Primrec.eq).computableIn.comp
      ((Z.omegaJump.computableIn_indicator.comp hidx_prim.computableIn).pair
        (ComputableIn.const 1))
  let callFn : ℕ → ℕ := fun n ↦
    let p : ℕ × Code × ℕ := ofNat (ℕ × Code × ℕ) n
    Nat.pair (encode (atOmegaJumpCode p.1 p.2.1)) p.2.2
  have hcall_prim : Primrec callFn := by
    have hp : Primrec fun n : ℕ ↦ ofNat (ℕ × Code × ℕ) n := Primrec.ofNat (ℕ × Code × ℕ)
    exact Primrec₂.natPair.comp
      (Primrec.encode.comp
        (primrec₂_atOmegaJumpCode.comp (Primrec.fst.comp hp)
          (Primrec.fst.comp (Primrec.snd.comp hp))))
      (Primrec.snd.comp (Primrec.snd.comp hp))
  have heval_raw : Nat.RecursiveIn {Z.omegaJump.oracle}
      (fun n ↦ Code.eval Z.omegaJump.oracle Code.universal (callFn n)) :=
    (Code.recursiveIn_eval Z.omegaJump.oracle Code.universal).comp_primrec
      (Primrec.nat_iff.mp hcall_prim)
  have hzero : Nat.RecursiveIn {Z.omegaJump.oracle} (fun _ : ℕ ↦ Part.some 0) :=
    (Nat.Primrec.const 0).recursiveIn
  have hcond := Nat.RecursiveIn.cond hdom_comp heval_raw hzero
  have hdom_iff : ∀ n : ℕ,
      let p : ℕ × Code × ℕ := ofNat (ℕ × Code × ℕ) n
      domCheck n = true ↔ (Code.eval (Set.jump^[p.1] Z).oracle p.2.1 p.2.2).Dom := by
    intro n
    set p : ℕ × Code × ℕ := ofNat (ℕ × Code × ℕ) n
    have hmem : idxFn n ∈ Z.omegaJump ↔ (Code.eval (Set.jump^[p.1] Z).oracle p.2.1 p.2.2).Dom := by
      dsimp only [idxFn]
      change Nat.pair (p.1 + 1) (encode (Code.comp p.2.1 (constCode p.2.2))) ∈ Z.omegaJump ↔ _
      rw [Set.pair_mem_omegaJump, Function.iterate_succ_apply', Set.mem_jump, ofNat_encode,
        Code.eval_comp, eval_constCode, pfun_bind_some]
    dsimp only [domCheck]
    rw [decide_eq_true_eq]
    by_cases hm : idxFn n ∈ Z.omegaJump
    · rw [Set.indicator_of_mem hm]
      simp only [Pi.one_apply, true_iff]
      exact hmem.mp hm
    · rw [Set.indicator_of_notMem hm]
      simp only [zero_ne_one, false_iff]
      exact mt hmem.mpr hm
  have hrec : Nat.RecursiveIn {Z.omegaJump.oracle}
      (fun n ↦ (decode (α := ℕ × Code × ℕ) n : Part (ℕ × Code × ℕ)).bind
        fun p ↦ Part.map encode (Part.some (safeEvalLevel Z p.1 p.2.1 p.2.2))) := by
    refine hcond.of_eq fun n ↦ ?_
    set p : ℕ × Code × ℕ := ofNat (ℕ × Code × ℕ) n
    have hdec : decode (α := ℕ × Code × ℕ) n = some p := by simp [p]
    rw [hdec]
    simp only [Part.coe_some, Part.bind_some, Part.map_some, encode_nat]
    by_cases hdom : (Code.eval (Set.jump^[p.1] Z).oracle p.2.1 p.2.2).Dom
    · have ht : domCheck n = true := (hdom_iff n).mpr hdom
      simp only [ht, Bool.cond_true, safeEvalLevel, hdom, ↓reduceDIte]
      change Code.eval Z.omegaJump.oracle Code.universal
        (Nat.pair (encode (atOmegaJumpCode p.1 p.2.1)) p.2.2) = _
      rw [eval_universal_set, ofNat_encode, eval_atOmegaJumpCode]
      exact (Part.some_get hdom).symm
    · have hf : domCheck n = false := Bool.eq_false_iff.mpr (mt (hdom_iff n).mp hdom)
      simp only [hf, Bool.cond_false, safeEvalLevel, hdom, ↓reduceDIte]
  exact hrec

/-- Total batch evaluation of a finite-jump-level program across a list inside `Z.omegaJump`. -/
private noncomputable def safeEvalList (Z : Set ℕ) (k : ℕ) (c : Code) (xs : List ℕ) : List ℕ :=
  ofNat (List ℕ) (safeEvalLevel Z k mapEvalCode (Nat.pair (encode c) (encode xs)))

private lemma safeEvalList_eq {Z : Set ℕ} {k : ℕ} {c : Code} {xs : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ xs, Code.eval (Set.jump^[k] Z).oracle c x = Part.some (f x)) :
    safeEvalList Z k c xs = xs.map f := by
  dsimp only [safeEvalList]
  rw [safeEvalLevel_eq (eval_mapEvalCode hf), ofNat_encode]

private lemma computableIn_safeEvalList (Z : Set ℕ) :
    ComputableIn {Z.omegaJump.oracle}
      (fun p : (ℕ × Code) × List ℕ ↦ safeEvalList Z p.1.1 p.1.2 p.2) := by
  have hk : Primrec fun p : (ℕ × Code) × List ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have harg : Primrec fun p : (ℕ × Code) × List ℕ ↦ Nat.pair (encode p.1.2) (encode p.2) :=
    Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.encode.comp Primrec.snd)
  exact (Primrec.ofNat (List ℕ)).computableIn.comp <|
    (computableIn_safeEvalLevel Z).comp <|
      hk.computableIn.pair ((ComputableIn.const mapEvalCode).pair harg.computableIn)

/-! ### 2. Effective Towsner Lemma 2.7 in `Z.omegaJump` -/

/-- State tuple for iterating Towsner's Lemma 2.6 at most `R₀` times inside `Z.omegaJump`:
`((done, isCaseA), (k, R)) × ((eH, ec), ((U_out, M_out), eT_out))`. -/
private abbrev Lemma27State :=
  ((Bool × Bool) × (ℕ × ℕ)) × ((Code × Code) × ((List ℕ × ℕ) × Code))

private noncomputable def lemma27Init (k₀ : ℕ) (ec₀ : Code) (R₀ : ℕ) : Lemma27State :=
  (((false, false), (k₀, R₀)), ((twoPowSeqCode, ec₀), (([], 0), twoPowSeqCode)))

private noncomputable def lemma27BranchB (Z : Set ℕ) (st : Lemma27State) : Lemma27State :=
  let k := st.1.2.1
  let R := st.1.2.2
  let eH := st.2.1.1
  let ec := st.2.1.2
  let m := safeEvalLevel Z (k + 2) (lemma26FindStageCode ec R) 0
  let s26 : Stage26State :=
    ofNat Stage26State (safeEvalLevel Z (k + 2) (stage26Code ec R) (Nat.pair 0 (m + 1)))
  let Uout := safeEvalList Z k (evalMaskCode eH) s26.2.1
  let Mout := Nat.log 2 (safeEvalLevel Z k eH (s26.1.2.2 - 1)) + 1
  let eTout := compBlockSeqCode eH s26.1.1.1
  (((true, false), (k, R)), ((eH, ec), ((Uout, Mout), eTout)))

private lemma computableIn_lemma27BranchB (Z : Set ℕ) :
    ComputableIn {Z.omegaJump.oracle} (lemma27BranchB Z) := by
  have hk : Primrec fun st : Lemma27State ↦ st.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hR : Primrec fun st : Lemma27State ↦ st.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have heH : Primrec fun st : Lemma27State ↦ st.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hec : Primrec fun st : Lemma27State ↦ st.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hk2 : Primrec fun st : Lemma27State ↦ st.1.2.1 + 2 :=
    Primrec.nat_add.comp hk (Primrec.const 2)
  have hm := (computableIn_safeEvalLevel Z).comp <|
    hk2.computableIn.pair
      ((primrec₂_lemma26FindStageCode.comp hec hR).computableIn.pair (ComputableIn.const 0))
  have hs26 := (Primrec.ofNat Stage26State).computableIn.comp <|
    (computableIn_safeEvalLevel Z).comp <|
      hk2.computableIn.pair
        ((primrec₂_stage26Code.comp hec hR).computableIn.pair
          (Primrec₂.natPair.computableIn.comp
            ((ComputableIn.const 0).pair (Primrec.succ.computableIn.comp hm))))
  have hUsub := (Primrec.fst.comp Primrec.snd).computableIn.comp hs26
  have hMsub := (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).computableIn.comp hs26
  have heTsub := (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).computableIn.comp hs26
  have hUout := (computableIn_safeEvalList Z).comp <|
    (hk.computableIn.pair (primrec_evalMaskCode.comp heH).computableIn).pair hUsub
  have hMout := (Primrec.succ.comp primrec_log_two).computableIn.comp <|
    (computableIn_safeEvalLevel Z).comp <|
      hk.computableIn.pair
        (heH.computableIn.pair
          ((Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).computableIn.comp hMsub))
  have heTout := primrec₂_compBlockSeqCode.computableIn.comp (heH.computableIn.pair heTsub)
  refine RecursiveIn.of_eq
    (((ComputableIn.const (true, false)).pair (hk.pair hR).computableIn).pair
      ((heH.pair hec).computableIn.pair ((hUout.pair hMout).pair heTout))) fun _ ↦ rfl

private noncomputable def lemma27BranchA (Z : Set ℕ) (st : Lemma27State) : Lemma27State :=
  let k := st.1.2.1
  let R := st.1.2.2
  let eH := st.2.1.1
  let ec := st.2.1.2
  let qs := (List.range R).map fun q ↦
    safeEvalLevel Z (k + 3) (isInfNodeCode (bounds26Code ec R) (avoidTree26Code ec R q))
      (encode ([] : List ℕ))
  let q := qs.findIdx (· == 1)
  let eh := leftmostPathCode (bounds26Code ec R) (avoidTree26Code ec R q)
  let eH' := compBlockSeqCode (liftCodeIter 3 eH) eh
  let ec' := reindexPullbackCode q (liftCodeIter 3 ec) eh
  (((false, false), (k + 3, R - 1)), ((eH', ec'), st.2.2))

private lemma computableIn_lemma27BranchA (Z : Set ℕ) :
    ComputableIn {Z.omegaJump.oracle} (lemma27BranchA Z) := by
  have hk : Primrec fun st : Lemma27State ↦ st.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hR : Primrec fun st : Lemma27State ↦ st.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have heH : Primrec fun st : Lemma27State ↦ st.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hec : Primrec fun st : Lemma27State ↦ st.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have htail : Primrec fun st : Lemma27State ↦ st.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hk3 : Primrec fun st : Lemma27State ↦ st.1.2.1 + 3 :=
    Primrec.nat_add.comp hk (Primrec.const 3)
  have hqEntry : ComputableIn₂ {Z.omegaJump.oracle} (fun (st : Lemma27State) (q : ℕ) ↦
      safeEvalLevel Z (st.1.2.1 + 3)
        (isInfNodeCode (bounds26Code st.2.1.2 st.1.2.2) (avoidTree26Code st.2.1.2 st.1.2.2 q))
        (encode ([] : List ℕ))) := by
    have harg : Primrec fun p : Lemma27State × ℕ ↦
        (p.1.1.2.1 + 3,
          (isInfNodeCode (bounds26Code p.1.2.1.2 p.1.1.2.2)
            (avoidTree26Code p.1.2.1.2 p.1.1.2.2 p.2),
          encode ([] : List ℕ))) :=
      (hk3.comp Primrec.fst).pair <|
        (primrec₂_isInfNodeCode.comp
          (primrec₂_bounds26Code.comp (hec.comp Primrec.fst) (hR.comp Primrec.fst))
          (primrec_avoidTree26Code.comp
            (((hec.comp Primrec.fst).pair (hR.comp Primrec.fst)).pair Primrec.snd))).pair
          (Primrec.const (encode ([] : List ℕ)))
    exact RecursiveIn.of_eq ((computableIn_safeEvalLevel Z).comp harg.computableIn) fun _ ↦ rfl
  have hqs := (ComputableIn₂.list_range_map hqEntry).comp (ComputableIn.id.pair hR.computableIn)
  have hq := (Primrec.list_findIdx Primrec.id
    (Primrec.beq.comp Primrec.snd (Primrec.const 1)).to₂).computableIn.comp hqs
  have heh := primrec₂_leftmostPathCode.computableIn.comp <|
    (primrec₂_bounds26Code.comp hec hR).computableIn.pair
      (primrec_avoidTree26Code.computableIn.comp ((hec.pair hR).computableIn.pair hq))
  have heH' := primrec₂_compBlockSeqCode.computableIn.comp <|
    ((primrec₂_liftCodeIter.comp (Primrec.const 3) heH).computableIn).pair heh
  have hec' := primrec_reindexPullbackCode.computableIn.comp <|
    hq.pair (((primrec₂_liftCodeIter.comp (Primrec.const 3) hec).computableIn).pair heh)
  refine RecursiveIn.of_eq
    (((ComputableIn.const (false, false)).pair
      (hk3.pair (Primrec.nat_sub.comp hR (Primrec.const 1))).computableIn).pair
      ((heH'.pair hec').pair htail.computableIn)) fun _ ↦ rfl

private noncomputable def lemma27Step (Z : Set ℕ) (st : Lemma27State) : Lemma27State :=
  if st.1.1.1 then st
  else if decide (st.1.2.2 ≤ 1) then
    (((true, true), (st.1.2.1, st.1.2.2)), ((st.2.1.1, st.2.1.2), st.2.2))
  else if decide
      (safeEvalLevel Z (st.1.2.1 + 3) (lemma26HasFullMatchCode st.2.1.2 st.1.2.2) 0 = 1) then
    lemma27BranchB Z st
  else
    lemma27BranchA Z st

private lemma computableIn_lemma27Step (Z : Set ℕ) :
    ComputableIn {Z.omegaJump.oracle} (lemma27Step Z) := by
  have hdone : Primrec fun st : Lemma27State ↦ st.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec fun st : Lemma27State ↦ st.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hR : Primrec fun st : Lemma27State ↦ st.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have heH : Primrec fun st : Lemma27State ↦ st.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hec : Primrec fun st : Lemma27State ↦ st.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have htail : Primrec fun st : Lemma27State ↦ st.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hk3 : Primrec fun st : Lemma27State ↦ st.1.2.1 + 3 :=
    Primrec.nat_add.comp hk (Primrec.const 3)
  have hRle1 : Primrec fun st : Lemma27State ↦ decide (st.1.2.2 ≤ 1) :=
    (PrimrecRel.decide (R := (· ≤ ·)) Primrec.nat_le).comp hR (Primrec.const 1)
  have hBaseCase : ComputableIn {Z.omegaJump.oracle}
      (fun st : Lemma27State ↦ (((true, true), (st.1.2.1, st.1.2.2)), ((st.2.1.1, st.2.1.2),
        st.2.2))) :=
    (((Primrec.const (true, true)).pair (hk.pair hR)).pair ((heH.pair hec).pair htail)).computableIn
  have hhasFM_val := (computableIn_safeEvalLevel Z).comp <|
    hk3.computableIn.pair
      ((primrec₂_lemma26HasFullMatchCode.comp hec hR).computableIn.pair (ComputableIn.const 0))
  have hhasFM := (PrimrecRel.decide (R := (· = ·)) Primrec.eq).computableIn.comp
    (hhasFM_val.pair (ComputableIn.const 1))
  have hInner := computableIn_ite_bool hhasFM
    (computableIn_lemma27BranchB Z) (computableIn_lemma27BranchA Z)
  have hOuter := computableIn_ite_bool hRle1.computableIn hBaseCase hInner
  exact RecursiveIn.of_eq (computableIn_ite_bool hdone.computableIn ComputableIn.id hOuter)
    fun _ ↦ rfl

private noncomputable def lemma27Iter (Z : Set ℕ) (k₀ : ℕ) (ec₀ : Code) (R₀ : ℕ) :
    ℕ → Lemma27State
  | 0 => lemma27Init k₀ ec₀ R₀
  | t + 1 => lemma27Step Z (lemma27Iter Z k₀ ec₀ R₀ t)

/-- Run at most `R₀` iterations of Towsner's Lemma 2.6 inside `Z.omegaJump` (Lemma 2.7). -/
private noncomputable def lemma27Run (Z : Set ℕ) (k₀ : ℕ) (ec₀ : Code) (R₀ : ℕ) : Lemma27State :=
  lemma27Iter Z k₀ ec₀ R₀ R₀

private lemma lemma27Iter_eq_natRec (Z : Set ℕ) (k₀ : ℕ) (ec₀ : Code) (R₀ t : ℕ) :
    lemma27Iter Z k₀ ec₀ R₀ t =
      Nat.rec (motive := fun _ ↦ Lemma27State) (lemma27Init k₀ ec₀ R₀)
        (fun _ st ↦ lemma27Step Z st) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [lemma27Iter, ih]

private lemma computableIn_lemma27Run (Z : Set ℕ) :
    ComputableIn {Z.omegaJump.oracle}
      (fun p : ℕ × Code × ℕ ↦ lemma27Run Z p.1 p.2.1 p.2.2) := by
  have hinit : Primrec fun p : ℕ × Code × ℕ ↦ lemma27Init p.1 p.2.1 p.2.2 :=
    ((Primrec.const (false, false)).pair (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))).pair
      (((Primrec.const twoPowSeqCode).pair (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.const (([], 0), twoPowSeqCode)))
  have hstep : ComputableIn₂ {Z.omegaJump.oracle}
      (fun (_ : ℕ × Code × ℕ) (q : ℕ × Lemma27State) ↦ lemma27Step Z q.2) :=
    (computableIn_lemma27Step Z).comp (ComputableIn.snd.comp ComputableIn.snd)
  refine RecursiveIn.of_eq
    (ComputableIn.nat_rec (Primrec.snd.comp Primrec.snd).computableIn
      hinit.computableIn hstep) fun p ↦ ?_
  simp only [lemma27Run, lemma27Iter_eq_natRec]

/-- **Effective Towsner Lemma 2.7**: given a finite-jump-level `k₀` program `ec₀` computing an
`R₀`-bounded coloring `c₀` (`0 < R₀`), `lemma27Run Z k₀ ec₀ R₀` terminates at a finite jump level
`k' ≥ k₀` with either Case A (monochromatic block sequence for `c₀`) or Case B (valid finite set
and full-matched block sequence for `c₀`). -/
private theorem lemma27Run_spec {Z : Set ℕ} {k₀ R₀ : ℕ} {ec₀ : Code} {c₀ : ℕ → ℕ}
    (hR₀ : 0 < R₀)
    (hc₀ : ∀ x, Code.eval (Set.jump^[k₀] Z).oracle ec₀ x = Part.some (c₀ x))
    (hbd₀ : ∀ x > 0, c₀ x < R₀) :
    let res := lemma27Run Z k₀ ec₀ R₀
    k₀ ≤ res.1.2.1 ∧
    (res.1.1.2 = true →
      ∃ H : ℕ → ℕ,
        (∀ i, Code.eval (Set.jump^[res.1.2.1] Z).oracle res.2.1.1 i = Part.some (H i)) ∧
        IsBlockSeq H ∧
        ∀ e > 0, c₀ (evalMask H e) = c₀ (H 0)) ∧
    (res.1.1.2 = false →
      ∃ T : ℕ → ℕ,
        ValidFinSet res.2.2.1.1 res.2.2.1.2 ∧
        (∀ i, Code.eval (Set.jump^[res.1.2.1] Z).oracle res.2.2.2 i = Part.some (T i)) ∧
        IsBlockSeq T ∧
        (∀ i, res.2.2.1.2 ≤ padicValNat 2 (T i)) ∧
        ∀ e > 0, FullMatches c₀ res.2.2.1.1 (evalMask T e)) := by
  let Inv : ℕ → Lemma27State → Prop := fun t st ↦
    k₀ ≤ st.1.2.1 ∧
    (st.1.1.1 = false →
      0 < st.1.2.2 ∧ st.1.2.2 + t ≤ R₀ ∧
      ∃ H c_cur : ℕ → ℕ,
        (∀ i, Code.eval (Set.jump^[st.1.2.1] Z).oracle st.2.1.1 i = Part.some (H i)) ∧
        (∀ x, Code.eval (Set.jump^[st.1.2.1] Z).oracle st.2.1.2 x = Part.some (c_cur x)) ∧
        IsBlockSeq H ∧
        (∀ e > 0, c_cur e < st.1.2.2) ∧
        ∀ e₁ e₂, 0 < e₁ → 0 < e₂ → c_cur e₁ = c_cur e₂ →
          c₀ (evalMask H e₁) = c₀ (evalMask H e₂)) ∧
    (st.1.1.1 = true → st.1.1.2 = true →
      ∃ H : ℕ → ℕ,
        (∀ i, Code.eval (Set.jump^[st.1.2.1] Z).oracle st.2.1.1 i = Part.some (H i)) ∧
        IsBlockSeq H ∧
        ∀ e > 0, c₀ (evalMask H e) = c₀ (H 0)) ∧
    (st.1.1.1 = true → st.1.1.2 = false →
      ∃ T : ℕ → ℕ,
        ValidFinSet st.2.2.1.1 st.2.2.1.2 ∧
        (∀ i, Code.eval (Set.jump^[st.1.2.1] Z).oracle st.2.2.2 i = Part.some (T i)) ∧
        IsBlockSeq T ∧
        (∀ i, st.2.2.1.2 ≤ padicValNat 2 (T i)) ∧
        ∀ e > 0, FullMatches c₀ st.2.2.1.1 (evalMask T e))
  have hInv : ∀ t : ℕ, Inv t (lemma27Iter Z k₀ ec₀ R₀ t) := by
    intro t
    induction t with
    | zero =>
      dsimp only [Inv, lemma27Iter, lemma27Init]
      refine ⟨le_rfl, fun _ ↦ ⟨hR₀, by omega, fun i ↦ 2 ^ i, c₀,
        fun i ↦ eval_twoPowSeqCode _ i, hc₀, isBlockSeq_two_pow, hbd₀,
        fun e₁ e₂ _ _ heq ↦ by rw [evalMask_two_pow_seq, evalMask_two_pow_seq, heq]⟩,
        fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true⟩
    | succ t ih =>
      set st := lemma27Iter Z k₀ ec₀ R₀ t
      change Inv (t + 1) (lemma27Step Z st)
      obtain ⟨hk_ge, hFalse, hTrueA, hTrueB⟩ := ih
      by_cases hdone : st.1.1.1 = true
      · have hstep : lemma27Step Z st = st := by simp [lemma27Step, hdone]
        rw [hstep]
        exact ⟨hk_ge, fun hf ↦ absurd (hf.symm.trans hdone) Bool.false_ne_true, hTrueA, hTrueB⟩
      · have hdone_f : st.1.1.1 = false := Bool.eq_false_iff.mpr hdone
        obtain ⟨hRpos, hRt, H, c_cur, hH_eval, hc_eval, hH_blk, hbd_cur, hcol_inj⟩ :=
          hFalse hdone_f
        by_cases hR1 : st.1.2.2 ≤ 1
        · have hstep : lemma27Step Z st =
              (((true, true), (st.1.2.1, st.1.2.2)), ((st.2.1.1, st.2.1.2), st.2.2)) := by
            simp [lemma27Step, hdone_f, hR1]
          rw [hstep]
          refine ⟨hk_ge, fun hf ↦ absurd hf Bool.false_ne_true.symm, fun _ _ ↦ ?_,
            fun _ hf ↦ absurd hf Bool.false_ne_true.symm⟩
          refine ⟨H, hH_eval, hH_blk, fun e he ↦ ?_⟩
          have hce : c_cur e = c_cur 1 := by
            have h1 := hbd_cur e he
            have h2 := hbd_cur 1 Nat.one_pos
            omega
          have h1 := hcol_inj e 1 he Nat.one_pos hce
          have h10 : evalMask H 1 = H 0 := by simpa using evalMask_two_pow H 0
          rwa [h10] at h1
        · have hR2 : 2 ≤ st.1.2.2 := by omega
          let O := Set.jump^[st.1.2.1] Z
          obtain ⟨b, hb_eval, hb_true, hb_false⟩ := lemma26_spec (O := O) hRpos hc_eval hbd_cur
          have hb_eval' :
              Code.eval (Set.jump^[st.1.2.1 + 3] Z).oracle
                (lemma26HasFullMatchCode st.2.1.2 st.1.2.2) 0 =
                Part.some (if b then 1 else 0) := by
            rw [jump_iter_add_three]; exact hb_eval
          have hhasFM_eq :
              safeEvalLevel Z (st.1.2.1 + 3) (lemma26HasFullMatchCode st.2.1.2 st.1.2.2) 0 =
                if b then 1 else 0 := safeEvalLevel_eq hb_eval'
          cases b with
          | true =>
            obtain ⟨m, s26, T_sub, hm_eval, hs26_eval, hVsub, hTsub_eval, hTsub_blk, hTsub_M,
              hTsub_fm⟩ := hb_true rfl
            have hm_eq : safeEvalLevel Z (st.1.2.1 + 2)
                (lemma26FindStageCode st.2.1.2 st.1.2.2) 0 = m :=
              safeEvalLevel_eq (by rw [jump_iter_add_two]; exact hm_eval)
            have hs26_eq : ofNat Stage26State
                (safeEvalLevel Z (st.1.2.1 + 2) (stage26Code st.2.1.2 st.1.2.2)
                  (Nat.pair 0 (m + 1))) = s26 := by
              rw [safeEvalLevel_eq (by rw [jump_iter_add_two]; exact hs26_eval), ofNat_encode]
            let Uout := s26.2.1.map (evalMask H)
            let Mout := Nat.log 2 (H (s26.1.2.2 - 1)) + 1
            have hUout_eq : safeEvalList Z st.1.2.1 (evalMaskCode st.2.1.1) s26.2.1 = Uout :=
              safeEvalList_eq fun u _ ↦ eval_evalMaskCode hH_eval u
            have hMout_eq :
                Nat.log 2 (safeEvalLevel Z st.1.2.1 st.2.1.1 (s26.1.2.2 - 1)) + 1 = Mout := by
              rw [safeEvalLevel_eq (hH_eval (s26.1.2.2 - 1))]
            have hstep : lemma27Step Z st =
                (((true, false), (st.1.2.1, st.1.2.2)),
                  ((st.2.1.1, st.2.1.2), ((Uout, Mout), compBlockSeqCode st.2.1.1 s26.1.1.1))) := by
              dsimp only [lemma27Step, lemma27BranchB]
              simp only [hdone_f, Bool.false_eq_true, ↓reduceIte, hR1, decide_false, hhasFM_eq,
                decide_true, hm_eq, hs26_eq, hUout_eq, hMout_eq]
            rw [hstep]
            refine ⟨hk_ge, fun hf ↦ absurd hf Bool.false_ne_true.symm,
              fun _ ht ↦ absurd ht Bool.false_ne_true, fun _ _ ↦ ?_⟩
            have hMsub_pos : 0 < s26.1.2.2 := hVsub.pos_bound
            have hUout_valid : ValidFinSet Uout Mout := by
              rw [validFinSet_iff]
              refine ⟨by simpa [Uout] using (validFinSet_iff.mp hVsub).1, fun x hx ↦ ?_⟩
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
              obtain ⟨hupos, hult⟩ := (validFinSet_iff.mp hVsub).2 u hu
              have hulog : Nat.log 2 u ≤ s26.1.2.2 - 1 := by
                have := (lt_two_pow_iff_log_lt hupos).mp hult; omega
              have hposH := evalMask_pos hH_blk hupos
              refine ⟨hposH, (lt_two_pow_iff_log_lt hposH).mpr ?_⟩
              rw [log_evalMask hH_blk hupos]
              exact Nat.lt_succ_of_le (Nat.log_mono_right (hH_blk.strictMono.monotone hulog))
            refine ⟨fun i ↦ evalMask H (T_sub i), hUout_valid,
              fun i ↦ eval_compBlockSeqCode hH_eval hTsub_eval i,
              isBlockSeq_comp hH_blk hTsub_blk, fun i ↦ ?_, fun e he ↦ ?_⟩
            · rw [padicValNat_evalMask hH_blk (hTsub_blk.pos i)]
              have hlt : s26.1.2.2 - 1 < padicValNat 2 (T_sub i) := by have := hTsub_M i; omega
              exact hH_blk.log_lt_padicValNat hlt
            · rw [fullMatches_iff]
              obtain ⟨u, hu, hc1, hc2⟩ := fullMatches_iff.mp (hTsub_fm e he)
              obtain ⟨hupos, hult⟩ := (validFinSet_iff.mp hVsub).2 u hu
              have hxpos : 0 < evalMask T_sub e := evalMask_pos hTsub_blk he
              have hlt_ux : Nat.log 2 u < padicValNat 2 (evalMask T_sub e) := by
                rw [padicValNat_evalMask hTsub_blk he]
                exact ((lt_two_pow_iff_log_lt hupos).mp hult).trans_le (hTsub_M _)
              have hcomp_e : evalMask (fun i ↦ evalMask H (T_sub i)) e =
                  evalMask H (evalMask T_sub e) := evalMask_comp hTsub_blk e
              have hadd_e : evalMask H (u + evalMask T_sub e) =
                  evalMask H u + evalMask H (evalMask T_sub e) := evalMask_add H hxpos hlt_ux
              refine ⟨evalMask H u, List.mem_map.mpr ⟨u, hu, rfl⟩, ?_, ?_⟩
              · rw [hcomp_e]
                exact hcol_inj (evalMask T_sub e) u hxpos hupos hc1
              · rw [hcomp_e, ← hadd_e]
                exact hcol_inj (evalMask T_sub e) (u + evalMask T_sub e) hxpos
                  (Nat.add_pos_left hupos _) hc2
          | false =>
            obtain ⟨⟨q₀, hq₀R, hq₀_1⟩, hq_all⟩ := hb_false rfl
            let qs : List ℕ := (List.range st.1.2.2).map fun q ↦
              safeEvalLevel Z (st.1.2.1 + 3)
                (isInfNodeCode (bounds26Code st.2.1.2 st.1.2.2)
                  (avoidTree26Code st.2.1.2 st.1.2.2 q))
                (encode ([] : List ℕ))
            let q := qs.findIdx (· == 1)
            have hq₀_val : safeEvalLevel Z (st.1.2.1 + 3)
                (isInfNodeCode (bounds26Code st.2.1.2 st.1.2.2)
                  (avoidTree26Code st.2.1.2 st.1.2.2 q₀))
                (encode ([] : List ℕ)) = 1 :=
              safeEvalLevel_eq (by rw [jump_iter_add_three]; exact hq₀_1)
            have hex_qs : ∃ y ∈ qs, (y == 1) = true :=
              ⟨1, List.mem_map.mpr ⟨q₀, List.mem_range.mpr hq₀R, hq₀_val⟩, rfl⟩
            have hq_lt_qs : q < qs.length := List.findIdx_lt_length.mpr hex_qs
            have hqR : q < st.1.2.2 := by simpa [qs] using hq_lt_qs
            have hq_spec : (qs[q] == 1) = true := List.findIdx_getElem (w := hq_lt_qs)
            have hq_val1 : safeEvalLevel Z (st.1.2.1 + 3)
                (isInfNodeCode (bounds26Code st.2.1.2 st.1.2.2)
                  (avoidTree26Code st.2.1.2 st.1.2.2 q))
                (encode ([] : List ℕ)) = 1 := by
              have h1 := beq_iff_eq.mp hq_spec
              simpa [qs] using h1
            obtain ⟨⟨bq, hbq_eval⟩, hq_extract⟩ := hq_all q hqR
            have hbq_t : bq = true := by
              have hval := safeEvalLevel_eq (by rw [jump_iter_add_three]; exact hbq_eval)
              rw [hq_val1] at hval
              cases bq <;> simp at hval ⊢
            subst hbq_t
            obtain ⟨h, hh_eval, hh_blk, hh_avoid, hre_eval, hre_lt⟩ :=
              hq_extract (by simpa using hbq_eval)
            let eh := leftmostPathCode (bounds26Code st.2.1.2 st.1.2.2)
              (avoidTree26Code st.2.1.2 st.1.2.2 q)
            have hstep : lemma27Step Z st =
                (((false, false), (st.1.2.1 + 3, st.1.2.2 - 1)),
                  ((compBlockSeqCode (liftCodeIter 3 st.2.1.1) eh,
                    reindexPullbackCode q (liftCodeIter 3 st.2.1.2) eh), st.2.2)) := by
              dsimp only [lemma27Step, lemma27BranchA]
              have h01 : decide (0 = 1) = false := by decide
              simp only [hdone_f, Bool.false_eq_true, ↓reduceIte, hR1, decide_false, hhasFM_eq,
                h01, qs, q, eh]
            rw [hstep]
            dsimp only [Inv]
            refine ⟨by omega, fun _ ↦ ?_,
              fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true⟩
            have hH_lift : ∀ i, Code.eval (Set.jump^[st.1.2.1 + 3] Z).oracle
                (liftCodeIter 3 st.2.1.1) i = Part.some (H i) := fun i ↦ by
              rw [eval_liftCodeIter, hH_eval i]
            have hh_eval' : ∀ i, Code.eval (Set.jump^[st.1.2.1 + 3] Z).oracle eh i =
                Part.some (h i) := fun i ↦ by rw [jump_iter_add_three]; exact hh_eval i
            have hre_eval' : ∀ e, Code.eval (Set.jump^[st.1.2.1 + 3] Z).oracle
                (reindexPullbackCode q (liftCodeIter 3 st.2.1.2) eh) e =
                Part.some (reindexColor q (c_cur (evalMask h e))) := fun e ↦ by
              rw [jump_iter_add_three]; exact hre_eval e
            refine ⟨by omega, by omega, fun i ↦ evalMask H (h i),
              fun e ↦ reindexColor q (c_cur (evalMask h e)),
              fun i ↦ eval_compBlockSeqCode hH_lift hh_eval' i, hre_eval',
              isBlockSeq_comp hH_blk hh_blk, hre_lt, fun e₁ e₂ he₁ he₂ heq ↦ ?_⟩
            have hc_eq : c_cur (evalMask h e₁) = c_cur (evalMask h e₂) :=
              reindexColor_injOn (hh_avoid e₁ he₁) (hh_avoid e₂ he₂) heq
            rw [evalMask_comp hh_blk e₁, evalMask_comp hh_blk e₂]
            exact hcol_inj _ _ (evalMask_pos hh_blk he₁) (evalMask_pos hh_blk he₂) hc_eq
  obtain ⟨hk_ge, hFalse, hTrueA, hTrueB⟩ := hInv R₀
  have hdone_true : (lemma27Run Z k₀ ec₀ R₀).1.1.1 = true := by
    by_contra hnot
    obtain ⟨hRpos, hRt, -⟩ := hFalse (Bool.eq_false_iff.mpr hnot)
    omega
  exact ⟨hk_ge, hTrueA hdone_true, hTrueB hdone_true⟩

/-! ### 3. Outer iteration (Towsner Theorem 2.8) and final König tree -/

/-- State tuple at stage `n` of Towsner's Theorem 2.8:
`((hitA, k), (eT, ec)) × ((R, M), B)`. -/
private abbrev Stage28State :=
  ((Bool × ℕ) × (Code × Code)) × ((ℕ × ℕ) × List ℕ)

private noncomputable def stage28Init (ec₀ : Code) (r : ℕ) : Stage28State :=
  (((false, 0), (twoPowSeqCode, ec₀)), ((r, 0), []))

private noncomputable def stage28BranchA (Z : Set ℕ) (st : Stage28State) : Stage28State :=
  let res := lemma27Run Z st.1.1.2 st.1.2.2 st.2.1.1
  let d := res.1.2.1 - st.1.1.2
  (((true, res.1.2.1),
    (compBlockSeqCode (liftCodeIter d st.1.2.1) res.2.1.1, liftCodeIter d st.1.2.2)), st.2)

private lemma computableIn_stage28BranchA (Z : Set ℕ) :
    ComputableIn {Z.omegaJump.oracle} (stage28BranchA Z) := by
  have hk : Primrec fun st : Stage28State ↦ st.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have heT : Primrec fun st : Stage28State ↦ st.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hec : Primrec fun st : Stage28State ↦ st.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hR : Primrec fun st : Stage28State ↦ st.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hres := (computableIn_lemma27Run Z).comp (hk.pair (hec.pair hR)).computableIn
  have hk' := (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).computableIn.comp hres
  have hd := Primrec.nat_sub.computableIn.comp (hk'.pair hk.computableIn)
  have heTl := primrec₂_liftCodeIter.computableIn.comp (hd.pair heT.computableIn)
  have hecl := primrec₂_liftCodeIter.computableIn.comp (hd.pair hec.computableIn)
  have heH := (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).computableIn.comp hres
  refine RecursiveIn.of_eq
    ((((ComputableIn.const true).pair hk').pair
      ((primrec₂_compBlockSeqCode.computableIn.comp (heTl.pair heH)).pair hecl)).pair
      ComputableIn.snd) fun _ ↦ rfl

private noncomputable def stage28BranchB (Z : Set ℕ) (st : Stage28State) : Stage28State :=
  let k := st.1.1.2
  let eT := st.1.2.1
  let ec := st.1.2.2
  let R := st.2.1.1
  let res := lemma27Run Z k ec R
  let k' := res.1.2.1
  let d := k' - k
  let eTl := liftCodeIter d eT
  let ecl := liftCodeIter d ec
  let Usub := res.2.2.1.1
  let Msub := res.2.2.1.2
  let eTsub := res.2.2.2
  let Bnext := safeEvalList Z k (evalMaskCode eT) Usub
  let Mnext := Nat.log 2 (safeEvalLevel Z k eT (Msub - 1)) + 1
  let eTnext := compBlockSeqCode eTl eTsub
  let ecnext := enrichFullMatchCode ecl eTsub Usub R
  let Rnext := Usub.length * R
  (((false, k'), (eTnext, ecnext)), ((Rnext, Mnext), Bnext))

private lemma computableIn_stage28BranchB (Z : Set ℕ) :
    ComputableIn {Z.omegaJump.oracle} (stage28BranchB Z) := by
  have hk : Primrec fun st : Stage28State ↦ st.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have heT : Primrec fun st : Stage28State ↦ st.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hec : Primrec fun st : Stage28State ↦ st.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hR : Primrec fun st : Stage28State ↦ st.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hres := (computableIn_lemma27Run Z).comp (hk.pair (hec.pair hR)).computableIn
  have hk' := (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).computableIn.comp hres
  have hd := Primrec.nat_sub.computableIn.comp (hk'.pair hk.computableIn)
  have heTl := primrec₂_liftCodeIter.computableIn.comp (hd.pair heT.computableIn)
  have hecl := primrec₂_liftCodeIter.computableIn.comp (hd.pair hec.computableIn)
  have hUsub :=
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).computableIn.comp hres
  have hMsub :=
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).computableIn.comp hres
  have heTsub := (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).computableIn.comp hres
  have hBnext := (computableIn_safeEvalList Z).comp <|
    (hk.computableIn.pair (primrec_evalMaskCode.comp heT).computableIn).pair hUsub
  have hMnext := (Primrec.succ.comp primrec_log_two).computableIn.comp <|
    (computableIn_safeEvalLevel Z).comp <|
      hk.computableIn.pair
        (heT.computableIn.pair
          ((Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).computableIn.comp hMsub))
  have heTnext := primrec₂_compBlockSeqCode.computableIn.comp (heTl.pair heTsub)
  have hecnext := primrec_enrichFullMatchCode.computableIn.comp
    ((hecl.pair heTsub).pair (hUsub.pair hR.computableIn))
  have hRnext := Primrec.nat_mul.computableIn.comp
    ((Primrec.list_length.computableIn.comp hUsub).pair hR.computableIn)
  refine RecursiveIn.of_eq
    ((((ComputableIn.const false).pair hk').pair (heTnext.pair hecnext)).pair
      ((hRnext.pair hMnext).pair hBnext)) fun _ ↦ rfl

private noncomputable def stage28Step (Z : Set ℕ) (st : Stage28State) : Stage28State :=
  if st.1.1.1 then st
  else if (lemma27Run Z st.1.1.2 st.1.2.2 st.2.1.1).1.1.2 then stage28BranchA Z st
  else stage28BranchB Z st

private lemma computableIn_stage28Step (Z : Set ℕ) :
    ComputableIn {Z.omegaJump.oracle} (stage28Step Z) := by
  have hhitA : Primrec fun st : Stage28State ↦ st.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec fun st : Stage28State ↦ st.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hec : Primrec fun st : Stage28State ↦ st.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hR : Primrec fun st : Stage28State ↦ st.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hres := (computableIn_lemma27Run Z).comp (hk.pair (hec.pair hR)).computableIn
  have hisA := (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).computableIn.comp hres
  have hInner := computableIn_ite_bool hisA
    (computableIn_stage28BranchA Z) (computableIn_stage28BranchB Z)
  exact RecursiveIn.of_eq (computableIn_ite_bool hhitA.computableIn ComputableIn.id hInner)
    fun _ ↦ rfl

private noncomputable def stage28Iter (Z : Set ℕ) (ec₀ : Code) (r : ℕ) : ℕ → Stage28State
  | 0 => stage28Init ec₀ r
  | n + 1 => stage28Step Z (stage28Iter Z ec₀ r n)

private lemma stage28Iter_eq_natRec (Z : Set ℕ) (ec₀ : Code) (r n : ℕ) :
    stage28Iter Z ec₀ r n =
      Nat.rec (motive := fun _ ↦ Stage28State) (stage28Init ec₀ r)
        (fun _ st ↦ stage28Step Z st) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stage28Iter, ih]

private lemma computableIn_stage28Iter (Z : Set ℕ) (ec₀ : Code) (r : ℕ) :
    ComputableIn {Z.omegaJump.oracle} (stage28Iter Z ec₀ r) := by
  have hstep : ComputableIn₂ {Z.omegaJump.oracle}
      (fun (_ : ℕ) (q : ℕ × Stage28State) ↦ stage28Step Z q.2) :=
    (computableIn_stage28Step Z).comp (ComputableIn.snd.comp ComputableIn.snd)
  refine RecursiveIn.of_eq
    (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const (stage28Init ec₀ r)) hstep)
    fun n ↦ ?_
  simp only [stage28Iter_eq_natRec, id_eq]

/-- Inductive invariant along every prefix of stages staying in Case B (`hitA = false`). -/
private theorem stage28_prefix_inv {r : ℕ} {c : ℕ → Fin r} {ec_init : Code}
    (hrpos : 0 < r)
    (hec_init : ∀ x, Code.eval (Set.funGraph fun n ↦ (c n).val).oracle ec_init x =
      Part.some (c x).val)
    (n : ℕ)
    (hno : ∀ m ≤ n, (stage28Iter (Set.funGraph fun k ↦ (c k).val) ec_init r m).1.1.1 = false) :
    let Z := Set.funGraph fun k ↦ (c k).val
    let st := stage28Iter Z ec_init r n
    ∃ T cn : ℕ → ℕ,
      (∀ i, Code.eval (Set.jump^[st.1.1.2] Z).oracle st.1.2.1 i = Part.some (T i)) ∧
      (∀ x, Code.eval (Set.jump^[st.1.1.2] Z).oracle st.1.2.2 x = Part.some (cn x)) ∧
      IsBlockSeq T ∧
      (∀ i, st.2.1.2 ≤ padicValNat 2 (T i)) ∧
      0 < st.2.1.1 ∧
      (∀ e > 0, cn e < st.2.1.1) ∧
      (∀ a b, 0 < a → 0 < b → cn a = cn b →
        (c (evalMask T a)).val = (c (evalMask T b)).val) ∧
      (0 < n → ValidFinSet st.2.2 st.2.1.2) := by
  let Z := Set.funGraph fun k ↦ (c k).val
  let st28 := stage28Iter Z ec_init r
  induction n with
  | zero =>
    refine ⟨fun k ↦ 2 ^ k, fun x ↦ (c x).val, fun i ↦ eval_twoPowSeqCode _ i,
      by simpa [st28, stage28Iter, stage28Init, Z] using hec_init, isBlockSeq_two_pow,
      fun _ ↦ Nat.zero_le _, hrpos, fun e _ ↦ (c e).isLt,
      fun a b _ _ hab ↦ by rw [evalMask_two_pow_seq, evalMask_two_pow_seq]; exact hab,
      fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
  | succ n ih =>
    have hno_n : ∀ m ≤ n, (st28 m).1.1.1 = false := fun m hm ↦ hno m (Nat.le_succ_of_le hm)
    obtain ⟨T, cn, hT_eval, hc_eval, hT_blk, hT_M, hRn, hc_bd, hcol_ref, -⟩ := ih hno_n
    have hhit_n : (st28 n).1.1.1 = false := hno_n n le_rfl
    have hhit_succ : (st28 (n + 1)).1.1.1 = false := hno (n + 1) le_rfl
    let res := lemma27Run Z (st28 n).1.1.2 (st28 n).1.2.2 (st28 n).2.1.1
    obtain ⟨hk_le, -, hB⟩ := lemma27Run_spec hRn hc_eval hc_bd
    have hisA_f : res.1.1.2 = false := by
      by_contra hnot
      have ht : res.1.1.2 = true := Bool.eq_true_of_not_eq_false hnot
      have hstep_t : (st28 (n + 1)).1.1.1 = true := by
        change (stage28Step Z (st28 n)).1.1.1 = true
        simp [stage28Step, stage28BranchA, hhit_n, res, ht]
      exact absurd (hstep_t.symm.trans hhit_succ) Bool.false_ne_true.symm
    obtain ⟨T_sub, hVsub, hTsub_eval, hTsub_blk, hTsub_M, hTsub_fm⟩ := hB hisA_f
    let k := (st28 n).1.1.2
    let k' := res.1.2.1
    let d := k' - k
    have hkd : k + d = k' := Nat.add_sub_of_le hk_le
    have hTl_eval : ∀ i, Code.eval (Set.jump^[k'] Z).oracle
        (liftCodeIter d (st28 n).1.2.1) i = Part.some (T i) := fun i ↦ by
      rw [← hkd, eval_liftCodeIter, hT_eval i]
    have hcl_eval : ∀ x, Code.eval (Set.jump^[k'] Z).oracle
        (liftCodeIter d (st28 n).1.2.2) x = Part.some (cn x) := fun x ↦ by
      rw [← hkd, eval_liftCodeIter, hc_eval x]
    obtain ⟨c', hc'_eval, hc'_spec⟩ := eval_enrichFullMatchCode hcl_eval hTsub_eval
      res.2.2.1.1 (st28 n).2.1.1
    let Bnext := res.2.2.1.1.map (evalMask T)
    let Mnext := Nat.log 2 (T (res.2.2.1.2 - 1)) + 1
    have hBnext_eq : safeEvalList Z k (evalMaskCode (st28 n).1.2.1) res.2.2.1.1 = Bnext :=
      safeEvalList_eq fun u _ ↦ eval_evalMaskCode hT_eval u
    have hMnext_eq :
        Nat.log 2 (safeEvalLevel Z k (st28 n).1.2.1 (res.2.2.1.2 - 1)) + 1 = Mnext := by
      rw [safeEvalLevel_eq (hT_eval (res.2.2.1.2 - 1))]
    have hst_succ : stage28Iter Z ec_init r (n + 1) =
        (((false, k'), (compBlockSeqCode (liftCodeIter d (st28 n).1.2.1) res.2.2.2,
          enrichFullMatchCode (liftCodeIter d (st28 n).1.2.2) res.2.2.2 res.2.2.1.1
            (st28 n).2.1.1)),
          ((res.2.2.1.1.length * (st28 n).2.1.1, Mnext), Bnext)) := by
      change stage28Step Z (st28 n) = _
      dsimp only [stage28Step, stage28BranchB]
      simp only [hhit_n, Bool.false_eq_true, ↓reduceIte, res, hisA_f, k, k', d, hBnext_eq,
        hMnext_eq]
    dsimp only []
    rw [show stage28Iter (Set.funGraph fun k ↦ (c k).val) ec_init r (n + 1) =
        stage28Iter Z ec_init r (n + 1) from rfl, hst_succ]
    have hMsub_pos : 0 < res.2.2.1.2 := hVsub.pos_bound
    have hBnext_valid : ValidFinSet Bnext Mnext := by
      rw [validFinSet_iff]
      refine ⟨by simpa [Bnext] using (validFinSet_iff.mp hVsub).1, fun x hx ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hupos, hult⟩ := (validFinSet_iff.mp hVsub).2 u hu
      have hulog : Nat.log 2 u ≤ res.2.2.1.2 - 1 := by
        have hlt_log : Nat.log 2 u < res.2.2.1.2 := (lt_two_pow_iff_log_lt hupos).mp hult
        omega
      have hposT := evalMask_pos hT_blk hupos
      refine ⟨hposT, (lt_two_pow_iff_log_lt hposT).mpr ?_⟩
      rw [log_evalMask hT_blk hupos]
      exact Nat.lt_succ_of_le (Nat.log_mono_right (hT_blk.strictMono.monotone hulog))
    refine ⟨fun i ↦ evalMask T (T_sub i), c',
      fun i ↦ eval_compBlockSeqCode hTl_eval hTsub_eval i, hc'_eval,
      isBlockSeq_comp hT_blk hTsub_blk, fun i ↦ ?_,
      Nat.mul_pos (List.length_pos_of_ne_nil (validFinSet_iff.mp hVsub).1) hRn,
      fun e he ↦ ?_, fun a b ha hb hab ↦ ?_, fun _ ↦ hBnext_valid⟩
    · rw [padicValNat_evalMask hT_blk (hTsub_blk.pos i)]
      have hlt : res.2.2.1.2 - 1 < padicValNat 2 (T_sub i) := by
        have hti : res.2.2.1.2 ≤ padicValNat 2 (T_sub i) := hTsub_M i
        omega
      exact hT_blk.log_lt_padicValNat hlt
    · obtain ⟨-, -, -, hlt, -, -⟩ := hc'_spec e (hc_bd _ (evalMask_pos hTsub_blk he))
        (hTsub_fm e he)
      exact hlt
    · obtain ⟨idxA, -, hca, -, -, -⟩ := hc'_spec a (hc_bd _ (evalMask_pos hTsub_blk ha))
        (hTsub_fm a ha)
      obtain ⟨idxB, -, hcb, -, -, -⟩ := hc'_spec b (hc_bd _ (evalMask_pos hTsub_blk hb))
        (hTsub_fm b hb)
      have hltA : cn (evalMask T_sub a) < (st28 n).2.1.1 := hc_bd _ (evalMask_pos hTsub_blk ha)
      have hltB : cn (evalMask T_sub b) < (st28 n).2.1.1 := hc_bd _ (evalMask_pos hTsub_blk hb)
      have hsame : idxA * (st28 n).2.1.1 + cn (evalMask T_sub a) =
          idxB * (st28 n).2.1.1 + cn (evalMask T_sub b) := by
        rw [← hca, hab, hcb]
      have hmod : cn (evalMask T_sub a) = cn (evalMask T_sub b) := by
        have h1 := congrArg (· % (st28 n).2.1.1) hsame
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hltA,
          Nat.mod_eq_of_lt hltB] at h1
        exact h1
      rw [evalMask_comp hTsub_blk a, evalMask_comp hTsub_blk b]
      exact hcol_ref _ _ (evalMask_pos hTsub_blk ha) (evalMask_pos hTsub_blk hb) hmod

/-- Case 1 of Theorem 2.8: some stage hits Case A of Lemma 2.7, producing a monochromatic block
sequence at a finite jump level of `Z`. -/
private theorem stage28_caseA_solution {r : ℕ} {c : ℕ → Fin r} {ec_init : Code}
    (hrpos : 0 < r)
    (hec_init : ∀ x, Code.eval (Set.funGraph fun n ↦ (c n).val).oracle ec_init x =
      Part.some (c x).val)
    (hA : ∃ n, (stage28Iter (Set.funGraph fun k ↦ (c k).val) ec_init r n).1.1.1 = true) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      H.oracle ≤ᵀ (Set.funGraph fun n ↦ (c n).val).omegaJump.jump.oracle := by
  classical
  let Z := Set.funGraph fun k ↦ (c k).val
  let st28 := stage28Iter Z ec_init r
  let n₀ := Nat.find hA
  have hn₀_t : (st28 n₀).1.1.1 = true := Nat.find_spec hA
  have hn₀_pos : 0 < n₀ := by
    rcases Nat.eq_zero_or_pos n₀ with h0 | hp
    · have hzero : (st28 0).1.1.1 = false := rfl
      rw [h0] at hn₀_t
      exact absurd (hn₀_t.symm.trans hzero) Bool.false_ne_true.symm
    · exact hp
  let n := n₀ - 1
  have hn_succ : n + 1 = n₀ := Nat.sub_add_cancel hn₀_pos
  have hno_n : ∀ m ≤ n, (st28 m).1.1.1 = false := fun m hm ↦
    Bool.eq_false_iff.mpr (Nat.find_min hA (by omega : m < n₀))
  obtain ⟨T, cn, hT_eval, hc_eval, hT_blk, -, hRn, hc_bd, hcol_ref, -⟩ :=
    stage28_prefix_inv hrpos hec_init n hno_n
  let res := lemma27Run Z (st28 n).1.1.2 (st28 n).1.2.2 (st28 n).2.1.1
  obtain ⟨hk_le, hCaseA, -⟩ := lemma27Run_spec hRn hc_eval hc_bd
  have hisA_t : res.1.1.2 = true := by
    by_contra hnot
    have hf : res.1.1.2 = false := Bool.eq_false_iff.mpr hnot
    have hstep_f : (st28 (n + 1)).1.1.1 = false := by
      change (stage28Step Z (st28 n)).1.1.1 = false
      simp [stage28Step, stage28BranchB, hno_n n le_rfl, res, hf]
    rw [hn_succ] at hstep_f
    exact absurd (hn₀_t.symm.trans hstep_f) Bool.false_ne_true.symm
  obtain ⟨H_sub, hHsub_eval, hHsub_blk, hHsub_mono⟩ := hCaseA hisA_t
  let k' := res.1.2.1
  let d := k' - (st28 n).1.1.2
  have hkd : (st28 n).1.1.2 + d = k' := Nat.add_sub_of_le hk_le
  have hTl_eval : ∀ i, Code.eval (Set.jump^[k'] Z).oracle
      (liftCodeIter d (st28 n).1.2.1) i = Part.some (T i) := fun i ↦ by
    rw [← hkd, eval_liftCodeIter, hT_eval i]
  let g : ℕ → ℕ := fun i ↦ evalMask T (H_sub i)
  have hg_blk : IsBlockSeq g := isBlockSeq_comp hT_blk hHsub_blk
  have hg_comp : ComputableIn {(Set.jump^[k'] Z).oracle} g :=
    eval_to_computableIn fun i ↦ eval_compBlockSeqCode hTl_eval hHsub_eval i
  have hg_mono : ∀ e > 0, c (evalMask g e) = c (g 0) := by
    intro e he
    apply Fin.ext
    rw [evalMask_comp hHsub_blk e]
    exact hcol_ref _ _ (evalMask_pos hHsub_blk he) (hHsub_blk.pos 0) (hHsub_mono e he)
  obtain ⟨hpos, hsol⟩ := isHindmanSolution_range_of_blockSeq hg_blk hg_mono
  have hred : (Set.range g).oracle ≤ᵀ Z.omegaJump.jump.oracle :=
    (turingReducible_range_of_strictMono hg_blk.strictMono hg_comp).trans <|
      (Set.turingReducible_iterate_jump_omegaJump Z k').trans Z.omegaJump.turingReducible_jump
  exact ⟨Set.range g, hpos, hsol, hred⟩

/-- Case 2 combinatorial core: when every stage stays in Case B, the finite lists `B_{n+1}` satisfy
the apartness and validity bounds and admit arbitrarily long monochromatic block-sum sequences. -/
private theorem stage28_caseB_data {r : ℕ} {c : ℕ → Fin r} {ec_init : Code}
    (hrpos : 0 < r)
    (hec_init : ∀ x, Code.eval (Set.funGraph fun n ↦ (c n).val).oracle ec_init x =
      Part.some (c x).val)
    (hnoA : ∀ n, (stage28Iter (Set.funGraph fun k ↦ (c k).val) ec_init r n).1.1.1 = false) :
    let st28 := stage28Iter (Set.funGraph fun k ↦ (c k).val) ec_init r
    (∀ n, 0 < n → ValidFinSet (st28 n).2.2 (st28 n).2.1.2) ∧
    (∀ n, ∀ b ∈ (st28 (n + 1)).2.2, (st28 n).2.1.2 ≤ padicValNat 2 b) ∧
    (∀ L : ℕ, ∃ (col0 : ℕ) (bs : List ℕ) (hlen : bs.length = L),
      (∀ i (hi : i < L), bs[i]'(hlen ▸ hi) ∈ (st28 (i + 1)).2.2) ∧
      ∀ u ∈ blockNU bs, (c u).val = col0) := by
  classical
  let Z := Set.funGraph fun k ↦ (c k).val
  let st28 := stage28Iter Z ec_init r
  have hall : ∀ n, ∃ T cn : ℕ → ℕ,
      (∀ i, Code.eval (Set.jump^[(st28 n).1.1.2] Z).oracle (st28 n).1.2.1 i = Part.some (T i)) ∧
      (∀ x, Code.eval (Set.jump^[(st28 n).1.1.2] Z).oracle (st28 n).1.2.2 x = Part.some (cn x)) ∧
      IsBlockSeq T ∧
      (∀ i, (st28 n).2.1.2 ≤ padicValNat 2 (T i)) ∧
      0 < (st28 n).2.1.1 ∧
      (∀ e > 0, cn e < (st28 n).2.1.1) ∧
      (0 < n → ValidFinSet (st28 n).2.2 (st28 n).2.1.2) := fun n ↦ by
    obtain ⟨T, cn, h1, h2, h3, h4, h5, h6, -, h8⟩ :=
      stage28_prefix_inv hrpos hec_init n (fun m _ ↦ hnoA m)
    exact ⟨T, cn, h1, h2, h3, h4, h5, h6, h8⟩
  let Tseq : ℕ → ℕ → ℕ := fun n ↦ (hall n).choose
  let cSeq : ℕ → ℕ → ℕ := fun n ↦ (hall n).choose_spec.choose
  have hT_eval : ∀ n i, Code.eval (Set.jump^[(st28 n).1.1.2] Z).oracle (st28 n).1.2.1 i =
      Part.some (Tseq n i) := fun n ↦ (hall n).choose_spec.choose_spec.1
  have hc_eval : ∀ n x, Code.eval (Set.jump^[(st28 n).1.1.2] Z).oracle (st28 n).1.2.2 x =
      Part.some (cSeq n x) := fun n ↦ (hall n).choose_spec.choose_spec.2.1
  have hT_blk : ∀ n, IsBlockSeq (Tseq n) := fun n ↦ (hall n).choose_spec.choose_spec.2.2.1
  have hT_M : ∀ n i, (st28 n).2.1.2 ≤ padicValNat 2 (Tseq n i) :=
    fun n ↦ (hall n).choose_spec.choose_spec.2.2.2.1
  have hR_pos : ∀ n, 0 < (st28 n).2.1.1 := fun n ↦ (hall n).choose_spec.choose_spec.2.2.2.2.1
  have hc_bd : ∀ n e, 0 < e → cSeq n e < (st28 n).2.1.1 :=
    fun n ↦ (hall n).choose_spec.choose_spec.2.2.2.2.2.1
  have hBV : ∀ n, 0 < n → ValidFinSet (st28 n).2.2 (st28 n).2.1.2 :=
    fun n ↦ (hall n).choose_spec.choose_spec.2.2.2.2.2.2
  have hT0_eq : ∀ i, Tseq 0 i = 2 ^ i := fun i ↦ by
    have h1 := hT_eval 0 i
    exact Part.some_inj.mp (h1.symm.trans (eval_twoPowSeqCode _ i))
  have hc0_eq : ∀ x, cSeq 0 x = (c x).val := fun x ↦ by
    have h1 := hc_eval 0 x
    exact Part.some_inj.mp
      (h1.symm.trans (by simpa [st28, stage28Iter, stage28Init] using hec_init x))
  have hstep_rel : ∀ n, ∃ (Usub : List ℕ) (Msub : ℕ) (Tsub : ℕ → ℕ),
      ValidFinSet Usub Msub ∧
      IsBlockSeq Tsub ∧
      (∀ i, Msub ≤ padicValNat 2 (Tsub i)) ∧
      (st28 (n + 1)).2.2 = Usub.map (evalMask (Tseq n)) ∧
      (∀ i, Tseq (n + 1) i = evalMask (Tseq n) (Tsub i)) ∧
      ∀ e > 0, ∃ (idx : ℕ) (hidx : idx < Usub.length),
        cSeq (n + 1) e = idx * (st28 n).2.1.1 + cSeq n (evalMask Tsub e) ∧
        cSeq n (Usub[idx]'hidx) = cSeq n (evalMask Tsub e) ∧
        cSeq n (Usub[idx]'hidx + evalMask Tsub e) = cSeq n (evalMask Tsub e) := by
    intro n
    let res := lemma27Run Z (st28 n).1.1.2 (st28 n).1.2.2 (st28 n).2.1.1
    obtain ⟨hk_le, -, hB⟩ := lemma27Run_spec (hR_pos n) (hc_eval n) (hc_bd n)
    have hno_st : ∀ n, (st28 n).1.1.1 = false := hnoA
    have hisA_f : res.1.1.2 = false := by
      by_contra hnot
      have ht : res.1.1.2 = true := Bool.eq_true_of_not_eq_false hnot
      have hstep_t : (st28 (n + 1)).1.1.1 = true := by
        change (stage28Step Z (st28 n)).1.1.1 = true
        simp [stage28Step, stage28BranchA, hno_st n, res, ht]
      exact absurd (hstep_t.symm.trans (hno_st (n + 1))) Bool.false_ne_true.symm
    obtain ⟨Tsub, hVsub, hTsub_eval, hTsub_blk, hTsub_M, hTsub_fm⟩ := hB hisA_f
    let k := (st28 n).1.1.2
    let k' := res.1.2.1
    let d := k' - k
    have hkd : k + d = k' := Nat.add_sub_of_le hk_le
    have hTl_eval : ∀ i, Code.eval (Set.jump^[k'] Z).oracle
        (liftCodeIter d (st28 n).1.2.1) i = Part.some (Tseq n i) := fun i ↦ by
      rw [← hkd, eval_liftCodeIter, hT_eval n i]
    have hcl_eval : ∀ x, Code.eval (Set.jump^[k'] Z).oracle
        (liftCodeIter d (st28 n).1.2.2) x = Part.some (cSeq n x) := fun x ↦ by
      rw [← hkd, eval_liftCodeIter, hc_eval n x]
    obtain ⟨c', hc'_eval, hc'_spec⟩ := eval_enrichFullMatchCode hcl_eval hTsub_eval
      res.2.2.1.1 (st28 n).2.1.1
    have hBnext_eq : safeEvalList Z k (evalMaskCode (st28 n).1.2.1) res.2.2.1.1 =
        res.2.2.1.1.map (evalMask (Tseq n)) :=
      safeEvalList_eq fun u _ ↦ eval_evalMaskCode (hT_eval n) u
    have hst_succ : st28 (n + 1) =
        (((false, k'), (compBlockSeqCode (liftCodeIter d (st28 n).1.2.1) res.2.2.2,
          enrichFullMatchCode (liftCodeIter d (st28 n).1.2.2) res.2.2.2 res.2.2.1.1
            (st28 n).2.1.1)),
          ((res.2.2.1.1.length * (st28 n).2.1.1,
            Nat.log 2 (safeEvalLevel Z k (st28 n).1.2.1 (res.2.2.1.2 - 1)) + 1),
            res.2.2.1.1.map (evalMask (Tseq n)))) := by
      change stage28Step Z (st28 n) = _
      dsimp only [stage28Step, stage28BranchB]
      simp only [hno_st n, Bool.false_eq_true, ↓reduceIte, res, hisA_f, k, k', d, hBnext_eq]
    refine ⟨res.2.2.1.1, res.2.2.1.2, Tsub, hVsub, hTsub_blk, hTsub_M, ?_, fun i ↦ ?_,
      fun e he ↦ ?_⟩
    · rw [hst_succ]
    · have h1 := hT_eval (n + 1) i
      rw [hst_succ] at h1
      exact Part.some_inj.mp (h1.symm.trans (eval_compBlockSeqCode hTl_eval hTsub_eval i))
    · have hc1 : cSeq (n + 1) e = c' e := by
        have h1 := hc_eval (n + 1) e
        rw [hst_succ] at h1
        exact Part.some_inj.mp (h1.symm.trans (hc'_eval e))
      obtain ⟨idx, hidx, heq, -, hfm1, hfm2⟩ :=
        hc'_spec e (hc_bd n _ (evalMask_pos hTsub_blk he)) (hTsub_fm e he)
      exact ⟨idx, hidx, hc1.trans heq, hfm1, hfm2⟩
  have hB_ge_M : ∀ n, ∀ b ∈ (st28 (n + 1)).2.2, (st28 n).2.1.2 ≤ padicValNat 2 b := by
    intro n b hb
    obtain ⟨Usub, _, _, hVsub, _, _, hBnext, _, _⟩ := hstep_rel n
    rw [hBnext] at hb
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    rw [padicValNat_evalMask (hT_blk n) ((validFinSet_iff.mp hVsub).2 u hu).1]
    exact hT_M n _
  have htel : ∀ n v, (∃ a > 0, cSeq n a = v) →
      ∃ (col0 : ℕ) (bs : List ℕ) (hlen : bs.length = n),
        (∀ i (hi : i < n), bs[i]'(hlen ▸ hi) ∈ (st28 (i + 1)).2.2) ∧
        (∀ u ∈ blockNU bs, (c u).val = col0) ∧
        ∀ a > 0, cSeq n a = v →
          (c (evalMask (Tseq n) a)).val = col0 ∧
          ∀ u ∈ blockNU bs, (c (u + evalMask (Tseq n) a)).val = col0 := by
    intro n
    induction n with
    | zero =>
      intro v ⟨a₀, ha₀, hca₀⟩
      refine ⟨v, [], rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun u hu ↦ ?_,
        fun a _ hca ↦ ?_⟩
      · obtain ⟨e, he, hlt, -⟩ := mem_blockNU_iff.mp hu
        simp at hlt; omega
      · have hTa : evalMask (Tseq 0) a = a := by
          have hfun : Tseq 0 = fun k ↦ 2 ^ k := funext hT0_eq
          rw [hfun, evalMask_two_pow_seq]
        refine ⟨by rw [hTa, ← hc0_eq, hca], fun u hu ↦ ?_⟩
        obtain ⟨e, he, hlt, -⟩ := mem_blockNU_iff.mp hu
        simp at hlt; omega
    | succ n ih =>
      intro v ⟨a₀, ha₀, hca₀⟩
      obtain ⟨Usub, Msub, Tsub, hVsub, hTsub_blk, hTsub_M, hBnext, hTsucc, hcsucc⟩ := hstep_rel n
      obtain ⟨idx₀, hidx₀, hca₀_eq, hfm1₀, -⟩ := hcsucc a₀ ha₀
      let v' := cSeq n (evalMask Tsub a₀)
      have hv'_ex : ∃ x > 0, cSeq n x = v' := ⟨evalMask Tsub a₀, evalMask_pos hTsub_blk ha₀, rfl⟩
      obtain ⟨col0, bs, hbs_len, hbs_mem, hbs_mono, hbs_prop⟩ := ih v' hv'_ex
      let ut := Usub[idx₀]'hidx₀
      let b := evalMask (Tseq n) ut
      have hut_pos : 0 < ut := ((validFinSet_iff.mp hVsub).2 ut (List.getElem_mem hidx₀)).1
      have hut_lt : ut < 2 ^ Msub := ((validFinSet_iff.mp hVsub).2 ut (List.getElem_mem hidx₀)).2
      have hb_mem : b ∈ (st28 (n + 1)).2.2 := by
        rw [hBnext]; exact List.mem_map.mpr ⟨ut, List.getElem_mem hidx₀, rfl⟩
      have hut_prop := hbs_prop ut hut_pos hfm1₀
      refine ⟨col0, bs ++ [b], by simp [hbs_len], fun i hi ↦ ?_, fun u hu ↦ ?_,
        fun a ha hca ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
        · simpa [List.getElem_append_left (by omega : i < bs.length)] using hbs_mem i hlt
        · subst hEq
          have hget : (bs ++ [b])[i]'(by simp [hbs_len]) = b := by
            rw [List.getElem_append_right (by omega)]; simp [hbs_len]
          rwa [hget]
      · rw [mem_blockNU_append_singleton_iff] at hu
        rcases hu with huPre | rfl | ⟨d, hdPre, rfl⟩
        · exact hbs_mono u huPre
        · exact hut_prop.1
        · exact hut_prop.2 d hdPre
      · obtain ⟨idx, hidx, hca_eq, -, hfm2⟩ := hcsucc a ha
        have hsame : idx * (st28 n).2.1.1 + cSeq n (evalMask Tsub a) =
            idx₀ * (st28 n).2.1.1 + v' := by
          rw [← hca_eq, hca, ← hca₀, hca₀_eq]
        have hlt1 : cSeq n (evalMask Tsub a) < (st28 n).2.1.1 :=
          hc_bd n _ (evalMask_pos hTsub_blk ha)
        have hlt2 : v' < (st28 n).2.1.1 := hc_bd n _ (evalMask_pos hTsub_blk ha₀)
        have hmod : cSeq n (evalMask Tsub a) = v' := by
          have h1 := congrArg (· % (st28 n).2.1.1) hsame
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt1,
            Nat.mod_eq_of_lt hlt2] at h1
          exact h1
        have hidx_eq : idx = idx₀ := by
          have hmul : idx * (st28 n).2.1.1 = idx₀ * (st28 n).2.1.1 := by omega
          exact Nat.eq_of_mul_eq_mul_right (hR_pos n) hmul
        subst hidx_eq
        have hx1_pos : 0 < evalMask Tsub a := evalMask_pos hTsub_blk ha
        have hlt_ut_x1 : Nat.log 2 ut < padicValNat 2 (evalMask Tsub a) := by
          rw [padicValNat_evalMask hTsub_blk ha]
          exact ((lt_two_pow_iff_log_lt hut_pos).mp hut_lt).trans_le (hTsub_M _)
        have hT_comp : evalMask (Tseq (n + 1)) a = evalMask (Tseq n) (evalMask Tsub a) := by
          have hfun : Tseq (n + 1) = fun i ↦ evalMask (Tseq n) (Tsub i) := funext hTsucc
          rw [hfun, evalMask_comp hTsub_blk]
        have hT_add : evalMask (Tseq n) (ut + evalMask Tsub a) = b + evalMask (Tseq (n + 1)) a :=
          by rw [evalMask_add (Tseq n) hx1_pos hlt_ut_x1, hT_comp]
        have hp1 := hbs_prop (evalMask Tsub a) hx1_pos hmod
        have hp2 := hbs_prop (ut + evalMask Tsub a) (Nat.add_pos_left hut_pos _) (hfm2.trans hmod)
        refine ⟨by rw [hT_comp]; exact hp1.1, fun u hu ↦ ?_⟩
        rw [mem_blockNU_append_singleton_iff] at hu
        rcases hu with huPre | rfl | ⟨d, hdPre, rfl⟩
        · rw [hT_comp]; exact hp1.2 u huPre
        · rw [← hT_add]; exact hp2.1
        · rw [add_assoc, ← hT_add]; exact hp2.2 d hdPre
  refine ⟨hBV, hB_ge_M, fun L ↦ ?_⟩
  obtain ⟨col0, bs, hbs_len, hbs_mem, hbs_mono, -⟩ := htel L (cSeq L 1) ⟨1, Nat.one_pos, rfl⟩
  exact ⟨col0, bs, hbs_len, hbs_mem, hbs_mono⟩

/-- Case 2 of Theorem 2.8: apply effective König's lemma in `Z.omegaJump.jump` to the infinite
monochromatic block-sum tree built in `Z.omegaJump`. -/
private theorem stage28_caseB_solution {r : ℕ} {c : ℕ → Fin r} {ec_init : Code}
    (hrpos : 0 < r)
    (hec_init : ∀ x, Code.eval (Set.funGraph fun n ↦ (c n).val).oracle ec_init x =
      Part.some (c x).val)
    (hnoA : ∀ n, (stage28Iter (Set.funGraph fun k ↦ (c k).val) ec_init r n).1.1.1 = false) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      H.oracle ≤ᵀ (Set.funGraph fun n ↦ (c n).val).omegaJump.jump.oracle := by
  let Z := Set.funGraph fun k ↦ (c k).val
  let st28 := stage28Iter Z ec_init r
  obtain ⟨hBV, hB_ge_M, hmono_fin⟩ := stage28_caseB_data hrpos hec_init hnoA
  have hst28_comp : ComputableIn {Z.omegaJump.oracle} st28 :=
    computableIn_stage28Iter Z ec_init r
  let boundsFinal : ℕ → List ℕ := fun n ↦ (st28 (n + 1)).2.2
  have hbounds_comp : ComputableIn {Z.omegaJump.oracle} boundsFinal :=
    ComputableIn.snd.comp (ComputableIn.snd.comp (hst28_comp.comp Primrec.succ.computableIn))
  let inTreeFinal : List ℕ → Bool := fun σ ↦
    ((List.range σ.length).all fun j ↦ (boundsFinal j).contains (σ.getD j 0)) &&
    ((blockNU σ).all fun u ↦ (c u).val == (c (σ.getD 0 0)).val)
  have hinTree_comp : ComputableIn {Z.omegaJump.oracle}
      (fun s : ℕ ↦ if inTreeFinal (ofNat (List ℕ) s) then 1 else 0) := by
    have hσ : Primrec fun s : ℕ ↦ ofNat (List ℕ) s := Primrec.ofNat (List ℕ)
    have hbf2 : ComputableIn₂ {Z.omegaJump.oracle} (fun (_ : ℕ) (j : ℕ) ↦ boundsFinal j) :=
      hbounds_comp.comp ComputableIn.snd
    have hbs : ComputableIn {Z.omegaJump.oracle}
        (fun s : ℕ ↦ (List.range (ofNat (List ℕ) s).length).map boundsFinal) :=
      (ComputableIn₂.list_range_map hbf2).comp
        (ComputableIn.id.pair (Primrec.list_length.comp hσ).computableIn)
    have hcheck1_prim : Primrec fun p : List ℕ × List (List ℕ) ↦
        (List.range p.1.length).all fun j ↦ (p.2.getD j []).contains (p.1.getD j 0) := by
      have hmem : Primrec₂ fun (p : List ℕ × List (List ℕ)) (j : ℕ) ↦
          (p.2.getD j []).contains (p.1.getD j 0) := by
        have hL : Primrec fun q : (List ℕ × List (List ℕ)) × ℕ ↦ q.1.2.getD q.2 [] :=
          (Primrec.list_getD ([] : List ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
        have hx : Primrec fun q : (List ℕ × List (List ℕ)) × ℕ ↦ q.1.1.getD q.2 0 :=
          (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
        exact (Primrec.list_any hL (Primrec.beq.comp Primrec.snd (hx.comp Primrec.fst)).to₂).of_eq
          fun q ↦ by apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]
      exact Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) hmem
    have hpart1 : ComputableIn {Z.omegaJump.oracle} (fun s : ℕ ↦
        (List.range (ofNat (List ℕ) s).length).all fun j ↦
          (boundsFinal j).contains ((ofNat (List ℕ) s).getD j 0)) := by
      refine RecursiveIn.of_eq (hcheck1_prim.computableIn.comp (hσ.computableIn.pair hbs))
        fun s ↦ ?_
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · have hget : ((List.range (ofNat (List ℕ) s).length).map boundsFinal).getD j [] =
            boundsFinal j := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by simpa using hj), List.getElem_range]
          simp
        have h' := h j hj; rwa [hget] at h'
      · have hget : ((List.range (ofNat (List ℕ) s).length).map boundsFinal).getD j [] =
            boundsFinal j := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by simpa using hj), List.getElem_range]
          simp
        have h' := h j hj; rwa [hget]
    have hys : ComputableIn {Z.omegaJump.oracle}
        (fun s : ℕ ↦ safeEvalList Z 0 ec_init (blockNU (ofNat (List ℕ) s))) :=
      (computableIn_safeEvalList Z).comp <|
        (ComputableIn.const (0, ec_init)).pair (primrec_blockNU.comp hσ).computableIn
    have hy0 : ComputableIn {Z.omegaJump.oracle}
        (fun s : ℕ ↦ safeEvalLevel Z 0 ec_init ((ofNat (List ℕ) s).getD 0 0)) :=
      (computableIn_safeEvalLevel Z).comp <|
        (ComputableIn.const 0).pair
          ((ComputableIn.const ec_init).pair
            (((Primrec.list_getD 0).comp hσ (Primrec.const 0)).computableIn))
    have hcheck2_prim : Primrec fun p : List ℕ × ℕ ↦ p.1.all (· == p.2) :=
      Primrec.list_all Primrec.fst
        (Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
    have hpart2 : ComputableIn {Z.omegaJump.oracle} (fun s : ℕ ↦
        (blockNU (ofNat (List ℕ) s)).all fun u ↦
          (c u).val == (c ((ofNat (List ℕ) s).getD 0 0)).val) := by
      refine RecursiveIn.of_eq (hcheck2_prim.computableIn.comp (hys.pair hy0)) fun s ↦ ?_
      have hys_eq : safeEvalList Z 0 ec_init (blockNU (ofNat (List ℕ) s)) =
          (blockNU (ofNat (List ℕ) s)).map fun u ↦ (c u).val :=
        safeEvalList_eq fun u _ ↦ hec_init u
      have hy0_eq : safeEvalLevel Z 0 ec_init ((ofNat (List ℕ) s).getD 0 0) =
          (c ((ofNat (List ℕ) s).getD 0 0)).val :=
        safeEvalLevel_eq (hec_init _)
      simp only [hys_eq, hy0_eq, List.all_map, Function.comp_def]
    have hbool := Primrec.and.computableIn.comp (hpart1.pair hpart2)
    have hite : Primrec fun b : Bool ↦ if b then 1 else 0 :=
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0)
    exact RecursiveIn.of_eq (hite.computableIn.comp hbool) fun _ ↦ rfl
  obtain ⟨eBoundsFinal, heBoundsFinal⟩ := exists_code_of_computableIn
    (Primrec.encode.computableIn.comp hbounds_comp)
  obtain ⟨eTreeFinal, heTreeFinal⟩ := exists_code_of_computableIn hinTree_comp
  have hTreeEval : ∀ σ : List ℕ,
      Code.eval Z.omegaJump.oracle eTreeFinal (encode σ) =
        Part.some (if inTreeFinal σ then 1 else 0) := fun σ ↦ by
    simpa using heTreeFinal (encode σ)
  have hPrefix : ∀ σ x, inTreeFinal (σ ++ [x]) = true → inTreeFinal σ = true := by
    intro σ x h
    simp only [inTreeFinal, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      List.contains_iff_mem, beq_iff_eq] at h ⊢
    refine ⟨fun j hj ↦ ?_, fun u hu ↦ ?_⟩
    · have h1 := h.1 j (by simp; omega)
      have hget : (σ ++ [x]).getD j 0 = σ.getD j 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      rwa [hget] at h1
    · cases σ with
      | nil =>
        obtain ⟨e, he, hlt, -⟩ := mem_blockNU_iff.mp hu
        simp at hlt; omega
      | cons a rest =>
        have h1 := h.2 u (mem_blockNU_append_singleton_iff.mpr (Or.inl hu))
        simpa using h1
  have hBounded : ∀ σ x, inTreeFinal (σ ++ [x]) = true → x ∈ boundsFinal σ.length := by
    intro σ x h
    simp only [inTreeFinal, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      List.contains_iff_mem] at h
    have h1 := h.1 σ.length (by simp)
    have hget : (σ ++ [x]).getD σ.length 0 = x := by simp [List.getD_eq_getElem?_getD]
    rwa [hget] at h1
  have hInf : ∀ L : ℕ, ∃ σ : List ℕ, σ.length = L ∧ inTreeFinal σ = true := by
    intro L
    obtain ⟨col0, bs, hbs_len, hbs_mem, hbs_mono⟩ := hmono_fin L
    refine ⟨bs, hbs_len, ?_⟩
    simp only [inTreeFinal, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      List.contains_iff_mem, beq_iff_eq]
    refine ⟨fun j hj ↦ ?_, fun u hu ↦ ?_⟩
    · have hj' : j < L := by omega
      have hget : bs.getD j 0 = bs[j]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hget]
      exact hbs_mem j hj'
    · rcases Nat.eq_zero_or_pos L with rfl | hLpos
      · rw [List.eq_nil_of_length_eq_zero hbs_len] at hu
        obtain ⟨e, he, hlt, -⟩ := mem_blockNU_iff.mp hu
        simp at hlt; omega
      · have h0mem : bs.getD 0 0 ∈ blockNU bs := by
          rw [mem_blockNU_iff]
          refine ⟨1, Nat.one_pos, ?_, by simp⟩
          have hpow : 1 < 2 ^ L := by
            calc 1 = 2 ^ 0 := rfl
              _ < 2 ^ L := Nat.pow_lt_pow_right (by decide) hLpos
          simpa [hbs_len] using hpow
        exact (hbs_mono u hu).trans (hbs_mono _ h0mem).symm
  obtain ⟨b, hb_eval, hb_in, hb_bd⟩ :=
    eval_leftmostPathCode heBoundsFinal hTreeEval hPrefix hBounded hInf
  have hb_blk : IsBlockSeq b := isBlockSeq_iff.mpr fun k ↦ by
    have hk1 : b k ∈ (st28 (k + 1)).2.2 := hb_bd k
    have hk2 : b (k + 1) ∈ (st28 (k + 2)).2.2 := hb_bd (k + 1)
    have hBVk := validFinSet_iff.mp (hBV (k + 1) (Nat.succ_pos k))
    have hpos_k : 0 < b k := (hBVk.2 (b k) hk1).1
    have hlt_k : b k < 2 ^ (st28 (k + 1)).2.1.2 := (hBVk.2 (b k) hk1).2
    exact ⟨hpos_k, ((lt_two_pow_iff_log_lt hpos_k).mp hlt_k).trans_le
      (hB_ge_M (k + 1) (b (k + 1)) hk2)⟩
  have hb_mono : ∀ e > 0, c (evalMask b e) = c (b 0) := by
    intro e he
    apply Fin.ext
    have hmem := evalMask_mem_blockNU_ofFn b he
    have hin := hb_in (Nat.log 2 e + 1)
    simp only [inTreeFinal, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hin
    have hget0 : (List.ofFn fun i : Fin (Nat.log 2 e + 1) ↦ b i).getD 0 0 = b 0 := by
      simp [List.getD_eq_getElem?_getD]
    have h1 := hin.2 _ hmem
    rwa [hget0] at h1
  have hb_comp : ComputableIn {Z.omegaJump.jump.oracle} b := eval_to_computableIn hb_eval
  obtain ⟨hpos, hsol⟩ := isHindmanSolution_range_of_blockSeq hb_blk hb_mono
  exact ⟨Set.range b, hpos, hsol, turingReducible_range_of_strictMono hb_blk.strictMono hb_comp⟩

/-- **Blass–Hirst–Simpson $(\omega + 1)$-Jump Upper Bound for Hindman's Theorem**, proved
unconditionally under standard Lean axioms via Towsner (2012, Section 2). -/
theorem blassHirstSimpson_omegaPlusOne_upperBound_proved (r : ℕ) (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      H.oracle ≤ᵀ (Set.funGraph fun n ↦ (c n).val).omegaJump.jump.oracle := by
  let Z : Set ℕ := Set.funGraph fun n ↦ (c n).val
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact Fin.elim0 (c 0)
  by_cases hr1 : r = 1
  · subst hr1
    let g : ℕ → ℕ := fun k ↦ 2 ^ k
    have hg_blk : IsBlockSeq g := isBlockSeq_two_pow
    have hg_mono : ∀ e > 0, c (evalMask g e) = c (g 0) := fun _ _ ↦ Subsingleton.elim _ _
    have hg_comp : ComputableIn {Z.omegaJump.jump.oracle} g :=
      (Primrec.nat_pow.comp (Primrec.const 2) Primrec.id).computableIn
    obtain ⟨hpos, hsol⟩ := isHindmanSolution_range_of_blockSeq hg_blk hg_mono
    exact ⟨Set.range g, hpos, hsol, turingReducible_range_of_strictMono hg_blk.strictMono hg_comp⟩
  obtain ⟨ec_init, hec_init⟩ :=
    exists_code_of_computableIn (O := Z) (Set.turingReducible_oracle_funGraph fun n ↦ (c n).val)
  by_cases hA : ∃ n, (stage28Iter Z ec_init r n).1.1.1 = true
  · exact stage28_caseA_solution hrpos hec_init hA
  · exact stage28_caseB_solution hrpos hec_init fun n ↦
      Bool.eq_false_iff.mpr fun ht ↦ hA ⟨n, ht⟩

end PaperLib.Computability
