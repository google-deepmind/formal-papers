/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.Computability.TuringDegree.SingleOracle.Substitution

import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Universal

/-!
# Uniform Single-Oracle Arithmetical Decision, Jump Lifting, and Effective König's Lemma

This module constructs oracle-independent primitive recursive program transformers on
`TauCeti.Oracle.Single.Code` for batch oracle evaluation, uniform Turing-jump lifting, uniform
$\omega$-jump slicing, uniform $\Sigma^0_1$ / $\Pi^0_1$ / $\Pi^0_2$ decision procedures, and
uniform effective König's lemma on finitely branching trees with computable level bounds.

All definitions and theorems live in `namespace PaperLib.Computability` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `idCode`, `constCode`, `primCode`, `rfindFromZeroCode`, `findTrueCode`: basic oracle-independent
  single-oracle program combinators.
- `mapEvalCode`, `queryBatchCode`: uniform batch evaluation of a single-oracle program across a
  computed list of inputs relative to any set oracle.
- `oracleFromJumpCode`, `liftCode`, `liftCodeIter`: oracle-independent lifting of a `Z`-program to
  a `Z.jump`-program (and iterated lifting across finite jump levels).
- `sliceCode`, `atOmegaJumpCode`: uniform evaluation of any finite jump level `Set.jump^[k] Z`
  inside `Z.omegaJump`.
- `decideExistsZeroCode`, `decideExistsCode`, `decideForallCode`, `decidePi2Code`: uniform
  primitive recursive program transformers deciding $\Sigma^0_1(Z)$, $\Pi^0_1(Z)$, and $\Pi^0_2(Z)$
  predicates relative to `Z.jump` and `Z.jump.jump`.
- `leftmostPathCode`: uniform effective König's lemma transformer producing an explicit
  `A.jump`-program for the leftmost infinite path through any `A`-computable infinite finitely
  branching tree with `A`-computable level bounds.
-/

public section

open scoped Computability

namespace PaperLib.Computability

open Encodable Denumerable TauCeti.Oracle.Single PaperLib.Oracle.Single

/-! ### 1. Basic oracle-independent program combinators -/

private lemma pfun_bind_some {α β : Type} (a : α) (f : α →. β) :
    (Part.some a >>= f) = f a :=
  Part.bind_some a (fun x ↦ f x)

/-- Identity single-oracle program `n ↦ n`. -/
def idCode : Code :=
  Code.pair Code.left Code.right

/-- `idCode` computes the identity function relative to every oracle. -/
@[simp]
theorem eval_idCode (O : ℕ →. ℕ) (n : ℕ) : Code.eval O idCode n = Part.some n := by
  simp [idCode]

/-- Query-free constant single-oracle program `n ↦ k`. -/
def constCode (k : ℕ) : Code :=
  (Nat.Partrec.Code.const k).toSingleOracleCode

/-- `constCode` is primitive recursive. -/
theorem primrec_constCode : Primrec constCode :=
  Nat.Partrec.Code.primrec_toSingleOracleCode.comp Nat.Partrec.Code.primrec_const

/-- `constCode k` returns `k` relative to every oracle. -/
@[simp]
theorem eval_constCode (O : ℕ →. ℕ) (k n : ℕ) : Code.eval O (constCode k) n = Part.some k := by
  simp [constCode, Nat.Partrec.Code.eval_const]

/-- A fixed oracle-independent single-oracle program computing a primitive recursive function. -/
noncomputable def primCode {f : ℕ → ℕ} (hf : Primrec f) : Code :=
  (Code.exists_forall_eval_eq_of_partrec
    (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hf))).choose

/-- `primCode hf` computes `f` relative to every oracle. -/
@[simp]
theorem eval_primCode {f : ℕ → ℕ} (hf : Primrec f) (O : ℕ →. ℕ) (n : ℕ) :
    Code.eval O (primCode hf) n = Part.some (f n) := by
  have h := (Code.exists_forall_eval_eq_of_partrec
    (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hf))).choose_spec O
  simpa [primCode] using congrFun h n

/-- Unbounded search from `0`: on input `a`, searches for the least `w` where `p` outputs `0` on
`Nat.pair a w`. -/
def rfindFromZeroCode (p : Code) : Code :=
  Code.comp (Code.rfind' p) (Code.pair idCode Code.zero)

/-- `rfindFromZeroCode` is primitive recursive. -/
theorem primrec_rfindFromZeroCode : Primrec rfindFromZeroCode :=
  Code.primrec₂_comp.comp Code.primrec_rfind' (Primrec.const (Code.pair idCode Code.zero))

/-- Domain characterization of `rfindFromZeroCode` when `p` is total on `Nat.pair a ·`. -/
theorem dom_eval_rfindFromZeroCode_iff {O : ℕ →. ℕ} {p : Code} {a : ℕ} {g : ℕ → ℕ}
    (hg : ∀ w, Code.eval O p (Nat.pair a w) = Part.some (g w)) :
    (Code.eval O (rfindFromZeroCode p) a).Dom ↔ ∃ w, g w = 0 := by
  have hev : Code.eval O (rfindFromZeroCode p) a =
      Nat.rfind fun w ↦ Part.some (decide (g w = 0)) := by
    rw [rfindFromZeroCode, Code.eval_comp, Code.eval_pair, eval_idCode, Code.eval_zero]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some, Code.eval_rfind']
    simp only [add_zero, hg]
    exact Part.map_id' (fun _ ↦ rfl) _
  rw [hev, Part.dom_iff_mem]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, of_decide_eq_true (Part.mem_some_iff.mp (Nat.mem_rfind.mp hw).1).symm⟩
  · intro hex
    refine ⟨Nat.find hex, Nat.mem_rfind.mpr ⟨?_, fun {m} hm ↦ ?_⟩⟩
    · exact Part.mem_some_iff.mpr (decide_eq_true (Nat.find_spec hex)).symm
    · exact Part.mem_some_iff.mpr (decide_eq_false (Nat.find_min hex hm)).symm

/-- Value characterization of `rfindFromZeroCode` when a witness `g w = 0` exists. -/
theorem eval_rfindFromZeroCode {O : ℕ →. ℕ} {p : Code} {a : ℕ} {g : ℕ → ℕ}
    (hg : ∀ w, Code.eval O p (Nat.pair a w) = Part.some (g w))
    (hex : ∃ w, g w = 0) :
    Code.eval O (rfindFromZeroCode p) a = Part.some (Nat.find hex) := by
  have hev : Code.eval O (rfindFromZeroCode p) a =
      Nat.rfind fun w ↦ Part.some (decide (g w = 0)) := by
    rw [rfindFromZeroCode, Code.eval_comp, Code.eval_pair, eval_idCode, Code.eval_zero]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some, Code.eval_rfind']
    simp only [add_zero, hg]
    exact Part.map_id' (fun _ ↦ rfl) _
  rw [hev]
  refine Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_, fun {m} hm ↦ ?_⟩)
  · exact Part.mem_some_iff.mpr (decide_eq_true (Nat.find_spec hex)).symm
  · exact Part.mem_some_iff.mpr (decide_eq_false (Nat.find_min hex hm)).symm

private lemma primrec_isNeOne : Primrec (fun y : ℕ ↦ if y = 1 then 0 else 1) :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const 0) (Primrec.const 1)

/-- Query-free program sending `1` to `0` and every other natural number to `1`. -/
noncomputable def isNeOneCode : Code :=
  primCode primrec_isNeOne

@[simp]
theorem eval_isNeOneCode (O : ℕ →. ℕ) (y : ℕ) :
    Code.eval O isNeOneCode y = Part.some (if y = 1 then 0 else 1) :=
  eval_primCode primrec_isNeOne O y

/-- Unbounded search from `0` for a witness where `p` outputs `1` (representing `true`). -/
noncomputable def findTrueCode (p : Code) : Code :=
  rfindFromZeroCode (Code.comp isNeOneCode p)

/-- `findTrueCode` is primitive recursive. -/
theorem primrec_findTrueCode : Primrec findTrueCode :=
  primrec_rfindFromZeroCode.comp (Code.primrec₂_comp.comp (Primrec.const isNeOneCode) Primrec.id)

/-- Value characterization of `findTrueCode` on a `0`/`1`-valued predicate with a witness. -/
theorem eval_findTrueCode {O : ℕ →. ℕ} {p : Code} {a : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hp : ∀ w, Code.eval O p (Nat.pair a w) = Part.some (if P w then 1 else 0))
    (hex : ∃ w, P w) :
    Code.eval O (findTrueCode p) a = Part.some (Nat.find hex) := by
  have hg : ∀ w, Code.eval O (Code.comp isNeOneCode p) (Nat.pair a w) =
      Part.some (if P w then 0 else 1) := by
    intro w
    rw [Code.eval_comp, hp w, pfun_bind_some, eval_isNeOneCode]
    by_cases hPw : P w <;> simp [hPw]
  have hex0 : ∃ w, (if P w then 0 else 1) = 0 := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨w, by simp [hw]⟩
  have hres := eval_rfindFromZeroCode hg hex0
  have hfind : Nat.find hex0 = Nat.find hex :=
    Nat.find_congr' (fun {w} ↦ by by_cases hPw : P w <;> simp [hPw])
  simpa [findTrueCode, hfind] using hres

/-! ### 2. Uniform batch oracle evaluation (`mapEvalCode` and `queryBatchCode`) -/

/-- Universal evaluation specialized to set oracles `Z.oracle`. -/
@[simp]
theorem eval_universal_set (Z : Set ℕ) (e x : ℕ) :
    Code.eval Z.oracle Code.universal (Nat.pair e x) = Code.eval Z.oracle (ofNat Code e) x := by
  have hZ : Z.oracle = ((Z.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) := funext Z.oracle_apply
  rw [hZ, Code.eval_universal]

private lemma primrec_mapEvalArg :
    Primrec fun p : ℕ ↦
      Nat.pair p.unpair.1.unpair.1
        ((ofNat (List ℕ) p.unpair.1.unpair.2).getD p.unpair.2.unpair.1 0) := by
  have ha : Primrec fun p : ℕ ↦ p.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hb : Primrec fun p : ℕ ↦ p.unpair.2 := Primrec.snd.comp Primrec.unpair
  have he : Primrec fun p : ℕ ↦ p.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp ha)
  have hxs : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.1.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp ha))
  have hk : Primrec fun p : ℕ ↦ p.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp hb)
  exact Primrec₂.natPair.comp he ((Primrec.list_getD 0).comp hxs hk)

private lemma primrec_mapEvalSnoc :
    Primrec fun p : ℕ ↦ encode (ofNat (List ℕ) p.unpair.1 ++ [p.unpair.2]) :=
  Primrec.encode.comp <|
    Primrec.list_concat.comp
      ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.snd.comp Primrec.unpair)

private lemma primrec_mapEvalInit :
    Primrec fun p : ℕ ↦ Nat.pair p (ofNat (List ℕ) p.unpair.2).length :=
  Primrec₂.natPair.comp Primrec.id
    (Primrec.list_length.comp ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)))

private noncomputable def mapEvalAux : Code :=
  Code.prec (constCode (encode ([] : List ℕ)))
    (Code.comp (primCode primrec_mapEvalSnoc)
      (Code.pair (Code.comp Code.right Code.right)
        (Code.comp Code.universal (primCode primrec_mapEvalArg))))

/-- Uniform single-oracle batch evaluator: on `Nat.pair (encode c) (encode xs)`, evaluates program
`c` at every element of `xs` relative to any set oracle and returns `encode (xs.map f)`. -/
noncomputable def mapEvalCode : Code :=
  Code.comp mapEvalAux (primCode primrec_mapEvalInit)

private lemma eval_mapEvalAux (Z : Set ℕ) (c : Code) (xs : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ xs, Code.eval Z.oracle c x = Part.some (f x)) :
    ∀ k ≤ xs.length,
      Code.eval Z.oracle mapEvalAux (Nat.pair (Nat.pair (encode c) (encode xs)) k) =
        Part.some (encode ((xs.take k).map f)) := by
  intro k hk
  induction k with
  | zero =>
    simp [mapEvalAux]
  | succ k ih =>
    have hk_lt : k < xs.length := hk
    have hget : xs.getD k 0 = xs[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
    have hfx : Code.eval Z.oracle c xs[k] = Part.some (f xs[k]) :=
      hf xs[k] (List.getElem_mem hk_lt)
    conv_lhs => unfold mapEvalAux
    rw [Code.eval_prec_succ]
    change Code.eval Z.oracle mapEvalAux (Nat.pair (Nat.pair (encode c) (encode xs)) k) >>= _ = _
    rw [ih (Nat.le_of_succ_le hk), Part.bind_eq_bind, Part.bind_some]
    rw [Code.eval_comp, Code.eval_pair, Code.eval_comp, Code.eval_right, pfun_bind_some,
      Code.eval_right, Code.eval_comp, eval_primCode, pfun_bind_some]
    simp only [Nat.unpair_pair, ofNat_encode, hget, eval_universal_set, hfx, Seq.seq,
      Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some, eval_primCode, Nat.unpair_pair, ofNat_encode,
      List.take_succ_eq_append_getElem hk_lt, List.map_append, List.map_cons, List.map_nil]

/-- Semantic correctness of `mapEvalCode` relative to every set oracle `Z`. -/
theorem eval_mapEvalCode {Z : Set ℕ} {c : Code} {xs : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ xs, Code.eval Z.oracle c x = Part.some (f x)) :
    Code.eval Z.oracle mapEvalCode (Nat.pair (encode c) (encode xs)) =
      Part.some (encode (xs.map f)) := by
  rw [mapEvalCode, Code.eval_comp, eval_primCode, pfun_bind_some, Nat.unpair_pair, ofNat_encode]
  simpa using eval_mapEvalAux Z c xs f hf xs.length le_rfl

/-- Batch query combinator: on input `x`, computes a list of queries via `qCode`, evaluates `ef`
at every query via `mapEvalCode`, and passes `Nat.pair x (encode results)` to `combCode`. -/
noncomputable def queryBatchCode (qCode combCode ef : Code) : Code :=
  Code.comp combCode
    (Code.pair idCode
      (Code.comp mapEvalCode
        (Code.pair (constCode (encode ef)) qCode)))

/-- `queryBatchCode` is primitive recursive in all three program arguments. -/
theorem primrec_queryBatchCode :
    Primrec fun p : (Code × Code) × Code ↦ queryBatchCode p.1.1 p.1.2 p.2 := by
  have hq : Primrec fun p : (Code × Code) × Code ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hc : Primrec fun p : (Code × Code) × Code ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have he : Primrec fun p : (Code × Code) × Code ↦ p.2 := Primrec.snd
  have hce : Primrec fun p : (Code × Code) × Code ↦ constCode (encode p.2) :=
    primrec_constCode.comp (Primrec.encode.comp he)
  exact Code.primrec₂_comp.comp hc
    (Code.primrec₂_pair.comp (Primrec.const idCode)
      (Code.primrec₂_comp.comp (Primrec.const mapEvalCode)
        (Code.primrec₂_pair.comp hce hq)))

/-- Semantic correctness of `queryBatchCode` relative to every set oracle `Z`. -/
theorem eval_queryBatchCode {Z : Set ℕ} {qCode combCode ef : Code}
    {q : List ℕ} {f : ℕ → ℕ} {x y : ℕ}
    (hq : Code.eval Z.oracle qCode x = Part.some (encode q))
    (hf : ∀ u ∈ q, Code.eval Z.oracle ef u = Part.some (f u))
    (hcomb : Code.eval Z.oracle combCode (Nat.pair x (encode (q.map f))) = Part.some y) :
    Code.eval Z.oracle (queryBatchCode qCode combCode ef) x = Part.some y := by
  rw [queryBatchCode, Code.eval_comp, Code.eval_pair, eval_idCode, Code.eval_comp, Code.eval_pair,
    eval_constCode, hq]
  simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
  rw [pfun_bind_some, eval_mapEvalCode hf]
  simp only [Part.map_some]
  rw [pfun_bind_some, hcomb]

/-! ### 3. Uniform jump lifting and $\omega$-jump slicing -/

private lemma primrec_oneSub : Primrec (fun y : ℕ ↦ 1 - y) :=
  Primrec.nat_sub.comp (Primrec.const 1) Primrec.id

private noncomputable def probeOracleCode : Code :=
  Code.rfind' (Code.comp (primCode primrec_oneSub) (Code.comp Code.oracle Code.left))

private noncomputable def embedJumpIdx (n : ℕ) : ℕ :=
  encode (Code.comp probeOracleCode (constCode (Nat.pair n 0)))

private lemma primrec_embedJumpIdx : Primrec embedJumpIdx :=
  Primrec.encode.comp <|
    Code.primrec₂_comp.comp (Primrec.const probeOracleCode)
      (primrec_constCode.comp (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)))

private lemma embedJumpIdx_mem_jump_iff (Z : Set ℕ) (n : ℕ) :
    embedJumpIdx n ∈ Z.jump ↔ n ∈ Z := by
  dsimp only [embedJumpIdx]
  rw [Set.mem_jump, ofNat_encode, Code.eval_comp, eval_constCode, pfun_bind_some]
  have hev : Code.eval Z.oracle probeOracleCode (Nat.pair n 0) =
      Nat.rfind fun _ ↦ Part.some (decide (1 - Z.indicator 1 n = 0)) := by
    simp only [probeOracleCode, Code.eval_rfind', add_zero, Code.eval_comp, Code.eval_left,
      Nat.unpair_pair, pfun_bind_some, Code.eval_oracle, Set.oracle_apply, eval_primCode,
      Part.map_eq_map, Part.map_some]
    exact Part.map_id' (fun _ ↦ rfl) _
  rw [hev, Part.dom_iff_mem]
  by_cases hn : n ∈ Z
  · simp only [hn, iff_true]
    refine ⟨0, Nat.mem_rfind.mpr ⟨?_, fun {m} hm ↦ absurd hm (Nat.not_lt_zero m)⟩⟩
    simp [Set.indicator_of_mem hn]
  · simp only [hn, iff_false]
    rintro ⟨w, hw⟩
    have h0 := (Nat.mem_rfind.mp hw).1
    simp [Set.indicator_of_notMem hn] at h0

/-- Oracle-independent program recovering `Z.oracle` from `Z.jump.oracle`. -/
noncomputable def oracleFromJumpCode : Code :=
  Code.comp Code.oracle (primCode primrec_embedJumpIdx)

/-- `oracleFromJumpCode` computes `Z.oracle` relative to `Z.jump.oracle` for every `Z`. -/
@[simp]
theorem eval_oracleFromJumpCode (Z : Set ℕ) :
    Code.eval Z.jump.oracle oracleFromJumpCode = Z.oracle := by
  ext n y
  rw [oracleFromJumpCode, Code.eval_comp, eval_primCode, pfun_bind_some, Code.eval_oracle,
    Set.oracle_apply, Set.oracle_apply]
  by_cases hn : n ∈ Z
  · have hj : embedJumpIdx n ∈ Z.jump := (embedJumpIdx_mem_jump_iff Z n).mpr hn
    simp [hn, hj]
  · have hj : embedJumpIdx n ∉ Z.jump := mt (embedJumpIdx_mem_jump_iff Z n).mp hn
    simp [hn, hj]

/-- Lift a single-oracle program one jump level higher via syntactic oracle substitution. -/
noncomputable def liftCode (c : Code) : Code :=
  Code.substOracle c oracleFromJumpCode

/-- `liftCode` is primitive recursive. -/
theorem primrec_liftCode : Primrec liftCode :=
  Code.primrec₂_substOracle.comp Primrec.id (Primrec.const oracleFromJumpCode)

/-- Evaluating `liftCode c` relative to `Z.jump` agrees with evaluating `c` relative to `Z`. -/
@[simp]
theorem eval_liftCode (Z : Set ℕ) (c : Code) :
    Code.eval Z.jump.oracle (liftCode c) = Code.eval Z.oracle c := by
  rw [liftCode, Code.eval_substOracle, eval_oracleFromJumpCode]

/-- Lift a single-oracle program `d` jump levels higher. -/
noncomputable def liftCodeIter (d : ℕ) (c : Code) : Code :=
  liftCode^[d] c

/-- `liftCodeIter` is primitive recursive in `(d, c)`. -/
theorem primrec₂_liftCodeIter : Primrec₂ liftCodeIter :=
  Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_liftCode.comp Primrec.snd).to₂

/-- Evaluating `liftCodeIter d c` at jump level `k + d` agrees with evaluating `c` at level `k`. -/
theorem eval_liftCodeIter (Z : Set ℕ) (k d : ℕ) (c : Code) :
    Code.eval (Set.jump^[k + d] Z).oracle (liftCodeIter d c) =
      Code.eval (Set.jump^[k] Z).oracle c := by
  induction d with
  | zero => simp [liftCodeIter]
  | succ d ih =>
    rw [liftCodeIter, Function.iterate_succ_apply', ← Nat.add_assoc, Function.iterate_succ_apply',
      eval_liftCode]
    exact ih

/-- Uniform `Z.omegaJump`-program evaluating the `k`-th slice `(Set.jump^[k] Z).oracle`. -/
def sliceCode (k : ℕ) : Code :=
  Code.comp Code.oracle (Code.curry idCode k)

/-- `sliceCode` is primitive recursive. -/
theorem primrec_sliceCode : Primrec sliceCode :=
  Code.primrec₂_comp.comp (Primrec.const Code.oracle)
    (Code.primrec₂_curry.comp (Primrec.const idCode) Primrec.id)

/-- `sliceCode k` computes `(Set.jump^[k] Z).oracle` relative to `Z.omegaJump.oracle`. -/
@[simp]
theorem eval_sliceCode (Z : Set ℕ) (k : ℕ) :
    Code.eval Z.omegaJump.oracle (sliceCode k) = (Set.jump^[k] Z).oracle := by
  ext x y
  rw [sliceCode, Code.eval_comp, Code.eval_curry, eval_idCode, pfun_bind_some, Code.eval_oracle,
    Set.oracle_apply, Set.oracle_apply]
  by_cases hx : x ∈ Set.jump^[k] Z
  · have hm : Nat.pair k x ∈ Z.omegaJump := (Z.pair_mem_omegaJump k x).mpr hx
    simp [hx, hm]
  · have hm : Nat.pair k x ∉ Z.omegaJump := mt (Z.pair_mem_omegaJump k x).mp hx
    simp [hx, hm]

/-- Translate a jump-level-`k` program `c` into an equivalent `Z.omegaJump`-program. -/
def atOmegaJumpCode (k : ℕ) (c : Code) : Code :=
  Code.substOracle c (sliceCode k)

/-- `atOmegaJumpCode` is primitive recursive. -/
theorem primrec₂_atOmegaJumpCode : Primrec₂ atOmegaJumpCode :=
  Code.primrec₂_substOracle.comp Primrec.snd (primrec_sliceCode.comp Primrec.fst)

/-- Evaluating `atOmegaJumpCode k c` relative to `Z.omegaJump` agrees with evaluating `c` relative
to `Set.jump^[k] Z`. -/
@[simp]
theorem eval_atOmegaJumpCode (Z : Set ℕ) (k : ℕ) (c : Code) :
    Code.eval Z.omegaJump.oracle (atOmegaJumpCode k c) = Code.eval (Set.jump^[k] Z).oracle c := by
  rw [atOmegaJumpCode, Code.eval_substOracle, eval_sliceCode]

/-- Evaluating a `Z.omegaJump`-computable family of jump-level-`k a` programs on `Z.omegaJump`-
computable inputs is `Z.omegaJump`-computable. -/
theorem computableIn_omegaJump_of_eval_level {α : Type*} [Primcodable α] {Z : Set ℕ}
    {lvl : α → ℕ} {prog : α → Code} {arg : α → ℕ} {f : α → ℕ}
    (hlvl : ComputableIn {Z.omegaJump.oracle} lvl)
    (hprog : ComputableIn {Z.omegaJump.oracle} prog)
    (harg : ComputableIn {Z.omegaJump.oracle} arg)
    (heval : ∀ a, Code.eval (Set.jump^[lvl a] Z).oracle (prog a) (arg a) = Part.some (f a)) :
    ComputableIn {Z.omegaJump.oracle} f := by
  have hpair : ComputableIn {Z.omegaJump.oracle}
      (fun a ↦ Nat.pair (encode (atOmegaJumpCode (lvl a) (prog a))) (arg a)) :=
    Primrec₂.natPair.computableIn.comp
      ((Primrec.encode.computableIn.comp
        (primrec₂_atOmegaJumpCode.computableIn.comp (hlvl.pair hprog))).pair harg)
  have hcomp : Nat.RecursiveIn {Z.omegaJump.oracle}
      (fun n ↦ (decode (α := α) n : Part α).bind
        fun a ↦ Part.map encode (Part.some (f a))) := by
    refine ((Code.recursiveIn_eval Z.omegaJump.oracle Code.universal).comp hpair).of_eq fun n ↦ ?_
    cases hdec : decode (α := α) n with
    | none =>
      refine Part.ext fun x ↦ ?_
      simp only [Part.coe_none, Part.mem_bind_iff, Part.notMem_none, false_and, exists_false,
        iff_false]
      intro hx
      obtain ⟨y, hy, -⟩ := Part.mem_bind_iff.mp hx
      simp at hy
    | some a =>
      simp only [Part.coe_some, Part.bind_some, Part.map_some, encode_nat]
      rw [pfun_bind_some, eval_universal_set, ofNat_encode, eval_atOmegaJumpCode, heval a]
  exact hcomp

/-! ### 4. Uniform $\Sigma^0_1$, $\Pi^0_1$, and $\Pi^0_2$ decision transformers -/

/-- Index encoding the halting of unbounded search `rfind' p` from `(a, 0)`. -/
def existsZeroIdx (p : Code) (a : ℕ) : ℕ :=
  encode (Code.comp (Code.rfind' p) (constCode (Nat.pair a 0)))

/-- `existsZeroIdx` is primitive recursive in `(p, a)`. -/
theorem primrec₂_existsZeroIdx : Primrec₂ existsZeroIdx :=
  Primrec.encode.comp <|
    Code.primrec₂_comp.comp (Code.primrec_rfind'.comp Primrec.fst)
      (primrec_constCode.comp (Primrec₂.natPair.comp Primrec.snd (Primrec.const 0)))

private lemma primrec_existsZeroIdx_unpaired :
    Primrec fun q : ℕ ↦ existsZeroIdx (ofNat Code q.unpair.1) q.unpair.2 :=
  primrec₂_existsZeroIdx.comp
    ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair)

private lemma existsZeroIdx_mem_jump_iff {Z : Set ℕ} {p : Code} {a : ℕ} {g : ℕ → ℕ}
    (hg : ∀ w, Code.eval Z.oracle p (Nat.pair a w) = Part.some (g w)) :
    existsZeroIdx p a ∈ Z.jump ↔ ∃ w, g w = 0 := by
  dsimp only [existsZeroIdx]
  rw [Set.mem_jump, ofNat_encode, Code.eval_comp, eval_constCode, pfun_bind_some]
  have hdom : (Code.eval Z.oracle (Code.rfind' p) (Nat.pair a 0)).Dom ↔
      (Code.eval Z.oracle (rfindFromZeroCode p) a).Dom := by
    rw [rfindFromZeroCode, Code.eval_comp, Code.eval_pair, eval_idCode, Code.eval_zero]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some]
  exact hdom.trans (dom_eval_rfindFromZeroCode_iff hg)

/-- Uniform `Z.jump`-program deciding `∃ w, eval Z.oracle p (Nat.pair a w) = Part.some 0`,
returning `1` for true and `0` for false. -/
noncomputable def decideExistsZeroCode (p : Code) : Code :=
  Code.comp Code.oracle (Code.curry (primCode primrec_existsZeroIdx_unpaired) (encode p))

/-- `decideExistsZeroCode` is primitive recursive. -/
theorem primrec_decideExistsZeroCode : Primrec decideExistsZeroCode :=
  Code.primrec₂_comp.comp (Primrec.const Code.oracle)
    (Code.primrec₂_curry.comp (Primrec.const (primCode primrec_existsZeroIdx_unpaired))
      Primrec.encode)

/-- Semantic correctness of `decideExistsZeroCode` relative to `Z.jump`. -/
theorem eval_decideExistsZeroCode {Z : Set ℕ} {p : Code} {a : ℕ} {g : ℕ → ℕ}
    (hg : ∀ w, Code.eval Z.oracle p (Nat.pair a w) = Part.some (g w)) :
    let _ := Classical.propDecidable
    Code.eval Z.jump.oracle (decideExistsZeroCode p) a =
      Part.some (if ∃ w, g w = 0 then 1 else 0) := by
  classical
  rw [decideExistsZeroCode, Code.eval_comp, Code.eval_curry, eval_primCode, pfun_bind_some,
    Nat.unpair_pair, ofNat_encode, Code.eval_oracle, Set.oracle_apply]
  by_cases hex : ∃ w, g w = 0
  · have hm : existsZeroIdx p a ∈ Z.jump := (existsZeroIdx_mem_jump_iff hg).mpr hex
    simp [hex, hm]
  · have hm : existsZeroIdx p a ∉ Z.jump := mt (existsZeroIdx_mem_jump_iff hg).mp hex
    simp [hex, hm]

/-- Uniform `Z.jump`-program deciding `∃ w, P w` from a `Z`-program computing `if P w then 1 else 0`
on `Nat.pair a w`. -/
noncomputable def decideExistsCode (p : Code) : Code :=
  decideExistsZeroCode (Code.comp isNeOneCode p)

/-- `decideExistsCode` is primitive recursive. -/
theorem primrec_decideExistsCode : Primrec decideExistsCode :=
  primrec_decideExistsZeroCode.comp
    (Code.primrec₂_comp.comp (Primrec.const isNeOneCode) Primrec.id)

/-- Semantic correctness of `decideExistsCode` relative to `Z.jump`. -/
theorem eval_decideExistsCode {Z : Set ℕ} {p : Code} {a : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hp : ∀ w, Code.eval Z.oracle p (Nat.pair a w) = Part.some (if P w then 1 else 0)) :
    let _ := Classical.propDecidable
    Code.eval Z.jump.oracle (decideExistsCode p) a = Part.some (if ∃ w, P w then 1 else 0) := by
  classical
  have hg : ∀ w, Code.eval Z.oracle (Code.comp isNeOneCode p) (Nat.pair a w) =
      Part.some (if P w then 0 else 1) := by
    intro w
    rw [Code.eval_comp, hp w, pfun_bind_some, eval_isNeOneCode]
    by_cases hPw : P w <;> simp [hPw]
  have hres := eval_decideExistsZeroCode hg
  have hiff : (∃ w, (if P w then 0 else 1) = 0) ↔ ∃ w, P w := by
    refine exists_congr fun w ↦ ?_
    by_cases hPw : P w <;> simp [hPw]
  simpa [decideExistsCode, hiff] using hres

/-- Uniform `Z.jump`-program deciding `∀ w, P w` from a `Z`-program computing `if P w then 1 else 0`
on `Nat.pair a w`. -/
noncomputable def decideForallCode (p : Code) : Code :=
  Code.comp isNeOneCode (decideExistsZeroCode p)

/-- `decideForallCode` is primitive recursive. -/
theorem primrec_decideForallCode : Primrec decideForallCode :=
  Code.primrec₂_comp.comp (Primrec.const isNeOneCode) primrec_decideExistsZeroCode

/-- Semantic correctness of `decideForallCode` relative to `Z.jump`. -/
theorem eval_decideForallCode {Z : Set ℕ} {p : Code} {a : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hp : ∀ w, Code.eval Z.oracle p (Nat.pair a w) = Part.some (if P w then 1 else 0)) :
    let _ := Classical.propDecidable
    Code.eval Z.jump.oracle (decideForallCode p) a = Part.some (if ∀ w, P w then 1 else 0) := by
  classical
  rw [decideForallCode, Code.eval_comp, eval_decideExistsZeroCode hp, pfun_bind_some,
    eval_isNeOneCode]
  have hiff : (∃ w, (if P w then 1 else 0) = 0) ↔ ¬ ∀ w, P w := by
    push Not
    refine exists_congr fun w ↦ ?_
    by_cases hPw : P w <;> simp [hPw]
  by_cases hall : ∀ w, P w
  · have hno : ¬ ∃ w, (if P w then 1 else 0) = 0 := by rwa [hiff, not_not]
    simp [hall]
  · have hyes : ∃ w, (if P w then 1 else 0) = 0 := hiff.mpr hall
    simp [hall]

private lemma primrec_reassocR :
    Primrec fun q : ℕ ↦ Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2) :=
  Primrec₂.natPair.comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
    (Primrec₂.natPair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair))

private noncomputable def reassocRCode : Code :=
  primCode primrec_reassocR

/-- Uniform `Z.jump.jump`-program deciding `∀ u, ∃ v, P u v` from a `Z`-program computing
`if P u v then 1 else 0` on `Nat.pair a (Nat.pair u v)`. -/
noncomputable def decidePi2Code (p : Code) : Code :=
  decideForallCode (decideExistsCode (Code.comp p reassocRCode))

/-- `decidePi2Code` is primitive recursive. -/
theorem primrec_decidePi2Code : Primrec decidePi2Code :=
  primrec_decideForallCode.comp <|
    primrec_decideExistsCode.comp <|
      Code.primrec₂_comp.comp Primrec.id (Primrec.const reassocRCode)

/-- Semantic correctness of `decidePi2Code` relative to `Z.jump.jump`. -/
theorem eval_decidePi2Code {Z : Set ℕ} {p : Code} {a : ℕ} {P : ℕ → ℕ → Prop}
    [∀ u, DecidablePred (P u)]
    (hp : ∀ u v, Code.eval Z.oracle p (Nat.pair a (Nat.pair u v)) =
      Part.some (if P u v then 1 else 0)) :
    let _ := Classical.propDecidable
    Code.eval Z.jump.jump.oracle (decidePi2Code p) a =
      Part.some (if ∀ u, ∃ v, P u v then 1 else 0) := by
  classical
  have hinner : ∀ u, Code.eval Z.jump.oracle (decideExistsCode (Code.comp p reassocRCode))
      (Nat.pair a u) = Part.some (if ∃ v, P u v then 1 else 0) := by
    intro u
    refine eval_decideExistsCode (P := P u) fun v ↦ ?_
    rw [Code.eval_comp, reassocRCode, eval_primCode, pfun_bind_some, Nat.unpair_pair,
      Nat.unpair_pair, hp u v]
  exact eval_decideForallCode (P := fun u ↦ ∃ v, P u v) hinner

/-! ### 5. Uniform Effective König's Lemma (`leftmostPathCode`) -/

private lemma primrec_extRange :
    Primrec fun q : ℕ ↦
      encode ((List.range q.unpair.2).map fun j ↦ (ofNat (List ℕ) q.unpair.1).length + j) := by
  have hlen : Primrec fun q : ℕ ↦ (ofNat (List ℕ) q.unpair.1).length :=
    Primrec.list_length.comp ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
  have hrng : Primrec fun q : ℕ ↦ List.range q.unpair.2 :=
    Primrec.list_range.comp (Primrec.snd.comp Primrec.unpair)
  exact Primrec.encode.comp <|
    Primrec.list_map hrng (Primrec.nat_add.comp (hlen.comp Primrec.fst) Primrec.snd).to₂

private lemma primrec_buildExtCands :
    Primrec fun q : ℕ ↦
      let σ : List ℕ := ofNat (List ℕ) q.unpair.1.unpair.1
      let bLists : List (List ℕ) := (ofNat (List ℕ) q.unpair.2).map (ofNat (List ℕ))
      encode ((List.sections bLists).map fun τ ↦ encode (σ ++ τ)) := by
  have hσ : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.1.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hraw : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  have hbLists : Primrec fun q : ℕ ↦ (ofNat (List ℕ) q.unpair.2).map (ofNat (List ℕ)) :=
    Primrec.list_map hraw ((Primrec.ofNat (List ℕ)).comp Primrec.snd).to₂
  have hsecs : Primrec fun q : ℕ ↦
      List.sections ((ofNat (List ℕ) q.unpair.2).map (ofNat (List ℕ))) :=
    Primrec.list_sections.comp hbLists
  exact Primrec.encode.comp <|
    Primrec.list_map hsecs
      (Primrec.encode.comp (Primrec.list_append.comp (hσ.comp Primrec.fst) Primrec.snd)).to₂

private lemma primrec_anyOne :
    Primrec fun q : ℕ ↦ if (ofNat (List ℕ) q.unpair.2).any (· == 1) then 1 else 0 := by
  have hany : Primrec fun q : ℕ ↦ (ofNat (List ℕ) q.unpair.2).any (· == 1) :=
    Primrec.list_any ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.beq.comp Primrec.snd (Primrec.const 1)).to₂
  exact Primrec.ite (Primrec.eq.comp hany (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)

private noncomputable def extCandsCode (eBounds : Code) : Code :=
  queryBatchCode (primCode primrec_extRange) (primCode primrec_buildExtCands) eBounds

private lemma primrec_extCandsCode : Primrec extCandsCode :=
  primrec_queryBatchCode.comp
    (Primrec.pair (Primrec.const (primCode primrec_extRange, primCode primrec_buildExtCands))
      Primrec.id)

/-- Uniform `A`-program deciding whether node `σ` admits a bounded in-tree extension of length `d`
on input `Nat.pair (encode σ) d`. -/
noncomputable def hasExtCode (eBounds eTree : Code) : Code :=
  queryBatchCode (extCandsCode eBounds) (primCode primrec_anyOne) eTree

/-- `hasExtCode` is primitive recursive in `(eBounds, eTree)`. -/
theorem primrec₂_hasExtCode : Primrec₂ hasExtCode :=
  primrec_queryBatchCode.comp
    (Primrec.pair (Primrec.pair (primrec_extCandsCode.comp Primrec.fst)
      (Primrec.const (primCode primrec_anyOne))) Primrec.snd)

/-- Uniform `A.jump`-program deciding whether node `σ` has bounded in-tree extensions of every
length `d`. -/
noncomputable def isInfNodeCode (eBounds eTree : Code) : Code :=
  decideForallCode (hasExtCode eBounds eTree)

/-- `isInfNodeCode` is primitive recursive in `(eBounds, eTree)`. -/
theorem primrec₂_isInfNodeCode : Primrec₂ isInfNodeCode :=
  primrec_decideForallCode.comp primrec₂_hasExtCode

private lemma primrec_listLenOfNat : Primrec fun s : ℕ ↦ (ofNat (List ℕ) s).length :=
  Primrec.list_length.comp (Primrec.ofNat (List ℕ))

private lemma primrec_childQueries :
    Primrec fun q : ℕ ↦
      let σ : List ℕ := ofNat (List ℕ) q.unpair.1
      let bs : List ℕ := ofNat (List ℕ) q.unpair.2
      encode (bs.map fun x ↦ encode (σ ++ [x])) := by
  have hσ : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair)
  have hbs : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  exact Primrec.encode.comp <|
    Primrec.list_map hbs
      (Primrec.encode.comp (Primrec.list_concat.comp (hσ.comp Primrec.fst) Primrec.snd)).to₂

private lemma primrec_pickFirstChild :
    Primrec fun q : ℕ ↦
      let σ : List ℕ := ofNat (List ℕ) q.unpair.1.unpair.1
      let bs : List ℕ := ofNat (List ℕ) q.unpair.1.unpair.2
      let rs : List ℕ := ofNat (List ℕ) q.unpair.2
      encode (σ ++ [bs.getD (rs.findIdx (· == 1)) 0]) := by
  have hσ : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.1.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hbs : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.1.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hrs : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  have hidx : Primrec fun q : ℕ ↦ (ofNat (List ℕ) q.unpair.2).findIdx (· == 1) :=
    Primrec.list_findIdx hrs (Primrec.beq.comp Primrec.snd (Primrec.const 1)).to₂
  exact Primrec.encode.comp <|
    Primrec.list_concat.comp hσ ((Primrec.list_getD 0).comp hbs hidx)

private lemma primrec_getLastD0 : Primrec fun s : ℕ ↦ (ofNat (List ℕ) s).getLastD 0 := by
  have h : Primrec fun s : ℕ ↦ ((ofNat (List ℕ) s).reverse.head?).getD 0 :=
    Primrec.option_getD.comp
      (Primrec.list_head?.comp (Primrec.list_reverse.comp (Primrec.ofNat (List ℕ))))
      (Primrec.const 0)
  refine h.of_eq fun s ↦ ?_
  generalize ofNat (List ℕ) s = l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x _ => simp

private noncomputable def extendStepCode (eBounds eTree : Code) : Code :=
  Code.comp
    (queryBatchCode (primCode primrec_childQueries) (primCode primrec_pickFirstChild)
      (isInfNodeCode eBounds eTree))
    (Code.pair idCode (Code.comp (liftCode eBounds) (primCode primrec_listLenOfNat)))

private lemma primrec₂_extendStepCode : Primrec₂ extendStepCode := by
  have hq : Primrec fun p : Code × Code ↦
      queryBatchCode (primCode primrec_childQueries) (primCode primrec_pickFirstChild)
        (isInfNodeCode p.1 p.2) :=
    primrec_queryBatchCode.comp
      (Primrec.pair
        (Primrec.const (primCode primrec_childQueries, primCode primrec_pickFirstChild))
        primrec₂_isInfNodeCode)
  have harg : Primrec fun p : Code × Code ↦
      Code.pair idCode (Code.comp (liftCode p.1) (primCode primrec_listLenOfNat)) :=
    Code.primrec₂_pair.comp (Primrec.const idCode)
      (Code.primrec₂_comp.comp (primrec_liftCode.comp Primrec.fst)
        (Primrec.const (primCode primrec_listLenOfNat)))
  exact Code.primrec₂_comp.comp hq harg

private noncomputable def leftmostPrefixCode (eBounds eTree : Code) : Code :=
  Code.prec (constCode (encode ([] : List ℕ)))
    (Code.comp (extendStepCode eBounds eTree) (Code.comp Code.right Code.right))

private lemma primrec₂_leftmostPrefixCode : Primrec₂ leftmostPrefixCode :=
  Code.primrec₂_prec.comp (Primrec.const (constCode (encode ([] : List ℕ))))
    (Code.primrec₂_comp.comp primrec₂_extendStepCode
      (Primrec.const (Code.comp Code.right Code.right)))

/-- **Uniform Effective König's Lemma**: given an `A`-program `eBounds` enumerating finite level
bounds `bounds : ℕ → List ℕ` and an `A`-program `eTree` deciding tree membership `inTree`, returns
an explicit `A.jump`-program computing the leftmost infinite path `f : ℕ → ℕ`. -/
noncomputable def leftmostPathCode (eBounds eTree : Code) : Code :=
  Code.comp (primCode primrec_getLastD0)
    (Code.comp (leftmostPrefixCode eBounds eTree) (Code.pair Code.zero Code.succ))

/-- `leftmostPathCode` is primitive recursive in `(eBounds, eTree)`. -/
theorem primrec₂_leftmostPathCode : Primrec₂ leftmostPathCode :=
  Code.primrec₂_comp.comp (Primrec.const (primCode primrec_getLastD0))
    (Code.primrec₂_comp.comp primrec₂_leftmostPrefixCode
      (Primrec.const (Code.pair Code.zero Code.succ)))

private lemma mem_sections_bounds_iff (bounds : ℕ → List ℕ) (k d : ℕ) (τ : List ℕ) :
    τ ∈ List.sections ((List.range d).map fun j ↦ bounds (k + j)) ↔
      ∃ hlen : τ.length = d, ∀ j (hj : j < d), τ[j]'(hlen ▸ hj) ∈ bounds (k + j) := by
  induction d generalizing k τ with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sections, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · rintro ⟨hlen, -⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | succ d ih =>
    have hmap : ((List.range (d + 1)).map fun j ↦ bounds (k + j)) =
        bounds k :: ((List.range d).map fun j ↦ bounds ((k + 1) + j)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [add_zero, List.cons.injEq, true_and]
      refine List.map_congr_left fun j _ ↦ by
        simp only [Function.comp_apply]
        congr 1
        omega
    rw [hmap, List.mem_sections]
    constructor
    · intro h
      cases h with
      | cons hx hrest =>
        have hrest' : _ ∈ List.sections ((List.range d).map fun j ↦ bounds ((k + 1) + j)) :=
          List.mem_sections.mpr hrest
        obtain ⟨hlen, hget⟩ := (ih (k + 1) _).mp hrest'
        refine ⟨by simp [hlen], fun j hj ↦ ?_⟩
        cases j with
        | zero => simpa using hx
        | succ j =>
          have h1 := hget j (Nat.lt_of_succ_lt_succ hj)
          have heq : k + (j + 1) = k + 1 + j := by omega
          simpa [heq] using h1
    · rintro ⟨hlen, hget⟩
      cases τ with
      | nil => simp at hlen
      | cons x rest =>
        have hlen' : rest.length = d := by simpa using hlen
        refine List.Forall₂.cons (by simpa using hget 0 (Nat.zero_lt_succ d)) ?_
        refine List.mem_sections.mp ((ih (k + 1) rest).mpr ⟨hlen', fun j hj ↦ ?_⟩)
        have h1 := hget (j + 1) (Nat.succ_lt_succ hj)
        have heq : k + (j + 1) = k + 1 + j := by omega
        simpa [heq] using h1

private lemma inTree_prefix {inTree : List ℕ → Bool}
    (hPrefix : ∀ σ x, inTree (σ ++ [x]) = true → inTree σ = true) :
    ∀ σ τ, inTree (σ ++ τ) = true → inTree σ = true := by
  intro σ τ h
  induction τ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton τ x ih =>
    rw [← List.append_assoc] at h
    exact ih (hPrefix (σ ++ τ) x h)

private lemma exists_bound_of_forall_mem_list {P : ℕ → ℕ → Prop} (l : List ℕ)
    (h : ∀ x ∈ l, ∃ d, P x d) : ∃ D, ∀ x ∈ l, ∃ d ≤ D, P x d := by
  induction l with
  | nil => exact ⟨0, fun _ hx ↦ absurd hx List.not_mem_nil⟩
  | cons a rest ih =>
    obtain ⟨da, hda⟩ := h a List.mem_cons_self
    obtain ⟨Dr, hDr⟩ := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    refine ⟨max da Dr, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact ⟨da, le_max_left da Dr, hda⟩
    · obtain ⟨dx, hdx, hPx⟩ := hDr x hxr
      exact ⟨dx, hdx.trans (le_max_right da Dr), hPx⟩

private lemma eval_hasExtCode {A : Set ℕ} {eBounds eTree : Code}
    {bounds : ℕ → List ℕ} {inTree : List ℕ → Bool}
    (hB : ∀ n, Code.eval A.oracle eBounds n = Part.some (encode (bounds n)))
    (hT : ∀ σ, Code.eval A.oracle eTree (encode σ) = Part.some (if inTree σ then 1 else 0))
    (σ : List ℕ) (d : ℕ) :
    let _ := Classical.propDecidable
    Code.eval A.oracle (hasExtCode eBounds eTree) (Nat.pair (encode σ) d) =
      Part.some (if ∃ τ ∈ List.sections ((List.range d).map fun j ↦ bounds (σ.length + j)),
        inTree (σ ++ τ) = true then 1 else 0) := by
  classical
  set secs := List.sections ((List.range d).map fun j ↦ bounds (σ.length + j))
  set cands : List ℕ := secs.map fun τ ↦ encode (σ ++ τ)
  have hcands : Code.eval A.oracle (extCandsCode eBounds) (Nat.pair (encode σ) d) =
      Part.some (encode cands) := by
    refine eval_queryBatchCode (q := (List.range d).map fun j ↦ σ.length + j)
      (f := fun n ↦ encode (bounds n)) ?_ (fun u _ ↦ hB u) ?_
    · rw [eval_primCode, Nat.unpair_pair, ofNat_encode]
    · rw [eval_primCode, Nat.unpair_pair, Nat.unpair_pair, ofNat_encode, ofNat_encode,
        List.map_map, List.map_map]
      have hsec_eq :
          (List.map (((ofNat (List ℕ)) ∘ fun n ↦ encode (bounds n)) ∘ fun j ↦ σ.length + j)
            (List.range d)) =
          (List.range d).map fun j ↦ bounds (σ.length + j) := by
        refine List.map_congr_left fun j _ ↦ by simp
      rw [hsec_eq]
  refine eval_queryBatchCode (q := cands)
    (f := fun s ↦ if inTree (ofNat (List ℕ) s) then 1 else 0) hcands ?_ ?_
  · intro u _
    have hu := hT (ofNat (List ℕ) u)
    simpa [encode_ofNat] using hu
  · rw [eval_primCode, Nat.unpair_pair, ofNat_encode]
    have hany : (cands.map fun s ↦ if inTree (ofNat (List ℕ) s) then 1 else 0).any (· == 1) = true ↔
        ∃ τ ∈ secs, inTree (σ ++ τ) = true := by
      simp only [cands, List.map_map, List.any_eq_true, List.mem_map, Function.comp_apply,
        ofNat_encode, beq_iff_eq]
      constructor
      · rintro ⟨_, ⟨τ, hτ, rfl⟩, h1⟩
        exact ⟨τ, hτ, by by_cases h : inTree (σ ++ τ) = true <;> simp [h] at h1 ⊢⟩
      · rintro ⟨τ, hτ, htrue⟩
        exact ⟨1, ⟨τ, hτ, by simp [htrue]⟩, rfl⟩
    by_cases hex : ∃ τ ∈ secs, inTree (σ ++ τ) = true
    · have ht : (cands.map fun s ↦ if inTree (ofNat (List ℕ) s) then 1 else 0).any (· == 1) =
          true := hany.mpr hex
      simp [hex, ht]
    · have hf' : (cands.map fun s ↦ if inTree (ofNat (List ℕ) s) then 1 else 0).any (· == 1) =
          false := Bool.eq_false_iff.mpr (mt hany.mp hex)
      simp [hex, hf']

/-- Relative to `A.jump`, `isInfNodeCode eBounds eTree` evaluated at `encode []` decides whether
the prefix-closed bounded tree `inTree` contains nodes of every length `L : ℕ`. -/
theorem eval_isInfNodeCode_nil {A : Set ℕ} {eBounds eTree : Code}
    {bounds : ℕ → List ℕ} {inTree : List ℕ → Bool}
    (hB : ∀ n, Code.eval A.oracle eBounds n = Part.some (encode (bounds n)))
    (hT : ∀ σ, Code.eval A.oracle eTree (encode σ) = Part.some (if inTree σ then 1 else 0))
    (hPrefix : ∀ σ x, inTree (σ ++ [x]) = true → inTree σ = true)
    (hBounded : ∀ σ x, inTree (σ ++ [x]) = true → x ∈ bounds σ.length) :
    let _ := Classical.propDecidable
    Code.eval A.jump.oracle (isInfNodeCode eBounds eTree) (encode ([] : List ℕ)) =
      Part.some (if ∀ L : ℕ, ∃ σ : List ℕ, σ.length = L ∧ inTree σ = true then 1 else 0) := by
  classical
  rw [isInfNodeCode]
  have h := @eval_decideForallCode A (hasExtCode eBounds eTree) (encode ([] : List ℕ))
    (fun d ↦ ∃ τ ∈ List.sections ((List.range d).map fun j ↦ bounds (([] : List ℕ).length + j)),
      inTree ([] ++ τ) = true)
    (fun _ ↦ Classical.propDecidable _) (eval_hasExtCode hB hT [])
  rw [h]
  congr 1
  refine if_congr ?_ rfl rfl
  constructor
  · intro hall L
    obtain ⟨τ, hτsec, hτin⟩ := hall L
    obtain ⟨hlen, -⟩ := (mem_sections_bounds_iff bounds 0 L τ).mp hτsec
    exact ⟨τ, hlen, by simpa using hτin⟩
  · intro hall d
    obtain ⟨σ, hlen, hmem⟩ := hall d
    refine ⟨σ, (mem_sections_bounds_iff bounds 0 d σ).mpr ⟨hlen, fun j hj ↦ ?_⟩,
      by simpa using hmem⟩
    have htake : inTree (σ.take j ++ [σ[j]'(by omega)]) = true := by
      have hsplit : σ = (σ.take j ++ [σ[j]'(by omega)]) ++ σ.drop (j + 1) := by
        rw [← List.take_succ_eq_append_getElem (by omega), List.take_append_drop]
      rw [hsplit] at hmem
      exact inTree_prefix hPrefix _ _ hmem
    have hbd := hBounded (σ.take j) (σ[j]'(by omega)) htake
    simpa [List.length_take, Nat.min_eq_left (by omega : j ≤ σ.length)] using hbd

/-- Semantic correctness of `leftmostPathCode`: relative to `A.jump`, it computes a total infinite
path `f : ℕ → ℕ` staying inside the tree `inTree` and respecting the level bounds `bounds`. -/
theorem eval_leftmostPathCode {A : Set ℕ} {eBounds eTree : Code}
    {bounds : ℕ → List ℕ} {inTree : List ℕ → Bool}
    (hB : ∀ n, Code.eval A.oracle eBounds n = Part.some (encode (bounds n)))
    (hT : ∀ σ, Code.eval A.oracle eTree (encode σ) = Part.some (if inTree σ then 1 else 0))
    (hPrefix : ∀ σ x, inTree (σ ++ [x]) = true → inTree σ = true)
    (hBounded : ∀ σ x, inTree (σ ++ [x]) = true → x ∈ bounds σ.length)
    (hInf : ∀ L : ℕ, ∃ σ : List ℕ, σ.length = L ∧ inTree σ = true) :
    ∃ f : ℕ → ℕ,
      (∀ n, Code.eval A.jump.oracle (leftmostPathCode eBounds eTree) n = Part.some (f n)) ∧
      (∀ n, inTree (List.ofFn fun i : Fin n ↦ f i) = true) ∧
      (∀ n, f n ∈ bounds n) := by
  classical
  let IsInf : List ℕ → Prop := fun σ ↦
    ∀ d : ℕ, ∃ τ ∈ List.sections ((List.range d).map fun j ↦ bounds (σ.length + j)),
      inTree (σ ++ τ) = true
  have hisInf_eval : ∀ σ : List ℕ,
      Code.eval A.jump.oracle (isInfNodeCode eBounds eTree) (encode σ) =
        Part.some (if IsInf σ then 1 else 0) := by
    intro σ
    rw [isInfNodeCode]
    exact @eval_decideForallCode A (hasExtCode eBounds eTree) (encode σ)
      (fun d ↦ ∃ τ ∈ List.sections ((List.range d).map fun j ↦ bounds (σ.length + j)),
        inTree (σ ++ τ) = true)
      (fun _ ↦ Classical.propDecidable _) (eval_hasExtCode hB hT σ)
  have hIsInf_nil : IsInf [] := by
    intro d
    obtain ⟨σ, hlen, hmem⟩ := hInf d
    refine ⟨σ, (mem_sections_bounds_iff bounds 0 d σ).mpr ⟨hlen, fun j hj ↦ ?_⟩,
      by simpa using hmem⟩
    have htake : inTree (σ.take j ++ [σ[j]'(by omega)]) = true := by
      have hsplit : σ = (σ.take j ++ [σ[j]'(by omega)]) ++ σ.drop (j + 1) := by
        rw [← List.take_succ_eq_append_getElem (by omega), List.take_append_drop]
      rw [hsplit] at hmem
      exact inTree_prefix hPrefix _ _ hmem
    have hbd := hBounded (σ.take j) (σ[j]'(by omega)) htake
    simpa [List.length_take, Nat.min_eq_left (by omega : j ≤ σ.length)] using hbd
  have hIsInf_step : ∀ σ : List ℕ, IsInf σ → ∃ x ∈ bounds σ.length, IsInf (σ ++ [x]) := by
    intro σ hσ
    by_contra hno
    push Not at hno
    have hex_d : ∀ x ∈ bounds σ.length,
        ∃ d, ¬ ∃ τ ∈ List.sections ((List.range d).map fun j ↦ bounds ((σ ++ [x]).length + j)),
          inTree ((σ ++ [x]) ++ τ) = true := by
      intro x hx
      have hnot := hno x hx
      dsimp only [IsInf] at hnot
      push Not at hnot
      exact ⟨hnot.choose, fun ⟨τ, hτ, ht⟩ ↦ absurd ht (hnot.choose_spec τ hτ)⟩
    obtain ⟨D, hD⟩ := exists_bound_of_forall_mem_list (bounds σ.length) hex_d
    obtain ⟨τ', hτ'sec, hτ'in⟩ := hσ (D + 1)
    obtain ⟨hτ'len, hτ'mem⟩ := (mem_sections_bounds_iff bounds σ.length (D + 1) τ').mp hτ'sec
    cases τ' with
    | nil => simp at hτ'len
    | cons x τ =>
      have hx_mem : x ∈ bounds σ.length := by
        simpa using hτ'mem 0 (Nat.zero_lt_succ D)
      obtain ⟨d, hdD, hno_d⟩ := hD x hx_mem
      have hτlen : τ.length = D := by simpa using hτ'len
      refine hno_d ⟨τ.take d, ?_, ?_⟩
      · rw [mem_sections_bounds_iff]
        refine ⟨by simp [List.length_take, hτlen, hdD], fun j hj ↦ ?_⟩
        have hj' : j + 1 < D + 1 := by omega
        have hmemj := hτ'mem (j + 1) hj'
        simp only [List.length_append, List.length_singleton]
        have hidx_eq : σ.length + 1 + j = σ.length + (j + 1) := by omega
        rw [hidx_eq]
        simpa [List.getElem_take] using hmemj
      · have hsplit : σ ++ x :: τ = ((σ ++ [x]) ++ τ.take d) ++ τ.drop d := by
          simp [List.append_assoc]
        rw [hsplit] at hτ'in
        exact inTree_prefix hPrefix _ _ hτ'in
  let nextElem : List ℕ → ℕ := fun σ ↦
    let bs := bounds σ.length
    let rs := bs.map fun x ↦ if IsInf (σ ++ [x]) then 1 else 0
    bs.getD (rs.findIdx (· == 1)) 0
  have hnext_spec : ∀ σ : List ℕ, IsInf σ →
      nextElem σ ∈ bounds σ.length ∧ IsInf (σ ++ [nextElem σ]) := by
    intro σ hσ
    obtain ⟨x₀, hx₀, hx₀Inf⟩ := hIsInf_step σ hσ
    let bs := bounds σ.length
    let rs := bs.map fun x ↦ if IsInf (σ ++ [x]) then 1 else 0
    have hex_rs : ∃ r ∈ rs, (r == 1) = true :=
      ⟨1, List.mem_map.mpr ⟨x₀, hx₀, by simp [hx₀Inf]⟩, rfl⟩
    have hidx_lt : rs.findIdx (· == 1) < rs.length := List.findIdx_lt_length.mpr hex_rs
    have hidx_lt_bs : rs.findIdx (· == 1) < bs.length := by simpa [rs] using hidx_lt
    have hget : nextElem σ = bs[rs.findIdx (· == 1)] := by
      dsimp only [nextElem, bs, rs]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt_bs, Option.getD_some]
    have hspec : (rs[rs.findIdx (· == 1)] == 1) = true := List.findIdx_getElem (w := hidx_lt)
    have hspec' : (if IsInf (σ ++ [bs[rs.findIdx (· == 1)]]) then 1 else 0) = 1 := by
      have h1 : rs[rs.findIdx (· == 1)] = 1 := beq_iff_eq.mp hspec
      simpa [rs] using h1
    have hInf_picked : IsInf (σ ++ [bs[rs.findIdx (· == 1)]]) := by
      by_contra hnot
      simp [hnot] at hspec'
    rw [hget]
    exact ⟨List.getElem_mem hidx_lt_bs, hInf_picked⟩
  have hextend_eval : ∀ σ : List ℕ,
      Code.eval A.jump.oracle (extendStepCode eBounds eTree) (encode σ) =
        Part.some (encode (σ ++ [nextElem σ])) := by
    intro σ
    rw [extendStepCode, Code.eval_comp, Code.eval_pair, eval_idCode, Code.eval_comp, eval_primCode,
      pfun_bind_some, ofNat_encode, eval_liftCode, hB σ.length]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some]
    let bs := bounds σ.length
    refine eval_queryBatchCode (q := bs.map fun x ↦ encode (σ ++ [x]))
      (f := fun s ↦ if IsInf (ofNat (List ℕ) s) then 1 else 0) ?_ ?_ ?_
    · rw [eval_primCode, Nat.unpair_pair, ofNat_encode, ofNat_encode]
    · intro u _
      have hu := hisInf_eval (ofNat (List ℕ) u)
      simpa [encode_ofNat] using hu
    · rw [eval_primCode, Nat.unpair_pair, Nat.unpair_pair, ofNat_encode, ofNat_encode,
        ofNat_encode, List.map_map]
      have hmap_eq : (bs.map ((fun s ↦ if IsInf (ofNat (List ℕ) s) then 1 else 0) ∘
          fun x ↦ encode (σ ++ [x]))) = bs.map fun x ↦ if IsInf (σ ++ [x]) then 1 else 0 := by
        refine List.map_congr_left fun x _ ↦ by simp
      simp only [nextElem, bs, hmap_eq]
  let pref : ℕ → List ℕ := fun n ↦ Nat.rec [] (fun _ σ ↦ σ ++ [nextElem σ]) n
  have hpref_eval : ∀ n, Code.eval A.jump.oracle (leftmostPrefixCode eBounds eTree) (Nat.pair 0 n) =
      Part.some (encode (pref n)) := by
    intro n
    induction n with
    | zero => simp [leftmostPrefixCode, pref]
    | succ n ih =>
      conv_lhs => unfold leftmostPrefixCode
      rw [Code.eval_prec_succ]
      change Code.eval A.jump.oracle (leftmostPrefixCode eBounds eTree) (Nat.pair 0 n) >>= _ = _
      rw [ih, Part.bind_eq_bind, Part.bind_some, Code.eval_comp, Code.eval_comp, Code.eval_right,
        pfun_bind_some, Code.eval_right, pfun_bind_some, Nat.unpair_pair, Nat.unpair_pair,
        hextend_eval (pref n)]
  have hpref_len : ∀ n, (pref n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [pref, ih]
  have hpref_inf : ∀ n, IsInf (pref n) := by
    intro n
    induction n with
    | zero => exact hIsInf_nil
    | succ n ih => exact (hnext_spec (pref n) ih).2
  let f : ℕ → ℕ := fun n ↦ nextElem (pref n)
  have hpref_ofFn : ∀ n, pref n = List.ofFn fun i : Fin n ↦ f i := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change pref n ++ [f n] = List.ofFn fun i : Fin (n + 1) ↦ f i
      rw [ih, List.ofFn_succ', List.concat_eq_append]
      rfl
  refine ⟨f, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [leftmostPathCode, Code.eval_comp, Code.eval_comp, Code.eval_pair, Code.eval_zero,
      Code.eval_succ]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some, hpref_eval (n + 1), pfun_bind_some, eval_primCode, ofNat_encode]
    change Part.some ((pref n ++ [f n]).getLastD 0) = Part.some (f n)
    simp
  · rw [← hpref_ofFn n]
    obtain ⟨τ, hτsec, hτin⟩ := hpref_inf n 0
    have hτnil : τ = [] := List.eq_nil_of_length_eq_zero
      ((mem_sections_bounds_iff bounds (pref n).length 0 τ).mp hτsec).1
    simpa [hτnil] using hτin
  · have hmem := (hnext_spec (pref n) (hpref_inf n)).1
    rwa [hpref_len n] at hmem

end PaperLib.Computability
