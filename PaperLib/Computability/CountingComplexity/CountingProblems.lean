module

public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Data.Fintype.Perm

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Canonical Counting Problems (`#CircuitSAT`, `#1-in-3SAT`, `#3DM`) and Unary Encodings

Formalizes self-contained prefix-free unary token coding (`encodeUnaryToken`, `decodeUnaryToken`,
`nthUnaryTok`) together with the canonical counting problems `#CircuitSAT` (`CircuitSATInstance`,
`countCircuitSAT`), `#1-in-3SAT` (`OneInThreeLiteral`, `OneInThreeClause`, `OneInThreeSATInstance`,
`countOneInThreeSAT`), and `#3DM` (`ThreeDMHypergraph`, `ThreeDMHypergraph.IsMatching`,
`ThreeDMHypergraph.Covers`, `countThreeDM`), their injective prefix-free unary encodings, and
polynomial-time token extractors.

## Main declarations

- **Prefix-free unary token coding**: `encodeUnaryToken`, `length_encodeUnaryToken`,
  `decodeUnaryToken`, `decodeUnaryToken_encodeUnaryToken_append`, `nthUnaryTok`,
  `nthUnaryTok_encodeUnaryToken_append`, `nthUnaryTok_flatMap_encodeUnaryToken`,
  `computableInPolyTime_encodeUnaryToken`, `computableInPolyTime_nthUnaryTok`.
- **`#CircuitSAT`**: `CircuitSATInstance`, `CircuitSATInstance.eval`, `countCircuitSAT`,
  `wireTokens`, `wireTokens_length`, `gateTokens`, `gateTokens_length`, `circuitSATTokens`,
  `encodeCircuitSAT`, `nthUnaryTok_encodeCircuitSAT`, `circuitSATTokens_gate_getD`,
  `encodeCircuitSAT_injective`, `circuitSAT_encode_id`,
  `computableInPolyTime_numInputs_circuitSAT`, `computableInPolyTime_size_circuitSAT`.
- **`#1-in-3SAT`**: `OneInThreeLiteral`, `OneInThreeClause`, `OneInThreeClause.Satisfies`,
  `OneInThreeSATInstance`, `countOneInThreeSAT`, `oneInThreeSATTokens`, `encodeOneInThreeSAT`,
  `nthUnaryTok_encodeOneInThreeSAT`, `encodeOneInThreeSAT_injective`, `oneInThreeSAT_encode_id`,
  `computableInPolyTime_numVars_oneInThreeSAT`, `computableInPolyTime_numClauses_oneInThreeSAT`,
  `oneInThreeLit1Var`, `oneInThreeLit1Pol`, `oneInThreeLit2Var`, `oneInThreeLit2Pol`,
  `oneInThreeLit3Var`, `oneInThreeLit3Pol`, and their `ComputableInPolyTime` extractors.
- **`#3DM`**: `ThreeDMHypergraph`, `ThreeDMHypergraph.IsMatching`, `ThreeDMHypergraph.Covers`,
  `countThreeDM`, `countThreeDM_eq_card_perm_pair`, `encodeThreeDMHypergraph`,
  `encodeThreeDMHypergraph_injective`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Local Polynomial-Time Combinators and Prefix-Free Unary Token Coding -/

section LocalCombinators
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
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Prefix-free unary bit-string encoding of `k : ℕ` as `k` copies of `true` terminated by
`false` (`1^k 0`). -/
def encodeUnaryToken (k : ℕ) : List Bool := List.replicate k true ++ [false]

lemma encodeUnaryToken_def (k : ℕ) :
    encodeUnaryToken k = List.replicate k true ++ [false] := rfl

@[simp, grind =] lemma length_encodeUnaryToken (k : ℕ) :
    (encodeUnaryToken k).length = k + 1 := by simp [encodeUnaryToken]

/-- Prefix-free decoder for a leading `encodeUnaryToken` numeral from a bit-string. -/
def decodeUnaryToken : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (decodeUnaryToken rest).map fun p ↦ (p.1 + 1, p.2)

lemma decodeUnaryToken_def (L : List Bool) :
    decodeUnaryToken L =
      match L with
      | [] => none
      | false :: rest => some (0, rest)
      | true :: rest => (decodeUnaryToken rest).map fun p ↦ (p.1 + 1, p.2) := by
  cases L with | nil => rfl | cons b _ => cases b <;> rfl

/-- Exact prefix-free decoding of `encodeUnaryToken k ++ rest`. -/
@[simp, grind =] theorem decodeUnaryToken_encodeUnaryToken_append (k : ℕ) (rest : List Bool) :
    decodeUnaryToken (encodeUnaryToken k ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [encodeUnaryToken, List.replicate_succ, List.cons_append, decodeUnaryToken] at ih ⊢
    rw [ih]; rfl

private def countFalseBefore (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD q false)).length

/-- Value of the `r`-th `false`-terminated unary token (`1^k 0`) in `L : List Bool`: counts `true`
bits in `L` having strictly `r` preceding `false` bits (`0` if `r` is out of range). -/
def nthUnaryTok (L : List Bool) (r : ℕ) : ℕ :=
  ((List.range L.length).filter fun p ↦
    L.getD p false &&
    decide (((List.range p).filter fun q ↦ !(L.getD q false)).length = r)).length

lemma nthUnaryTok_def (L : List Bool) (r : ℕ) :
    nthUnaryTok L r =
      ((List.range L.length).filter fun p ↦
        L.getD p false &&
        decide (((List.range p).filter fun q ↦ !(L.getD q false)).length = r)).length := rfl

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma getD_encodeUnaryToken_append_lt (k : ℕ) (rest : List Bool) {q : ℕ} (hq : q < k) :
    (encodeUnaryToken k ++ rest).getD q false = true := by
  rw [encodeUnaryToken_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hq]), List.getElem?_replicate]
  simp [hq]

private lemma getD_encodeUnaryToken_append_eq (k : ℕ) (rest : List Bool) :
    (encodeUnaryToken k ++ rest).getD k false = false := by
  rw [encodeUnaryToken_def, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

private lemma getD_encodeUnaryToken_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    (encodeUnaryToken k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp [show k + 1 + q - (k + 1) = q by omega]

private lemma countFalseBefore_append_le (k : ℕ) (rest : List Bool) {p : ℕ} (hp : p ≤ k) :
    countFalseBefore (encodeUnaryToken k ++ rest) p = 0 := by
  rw [countFalseBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  rw [getD_encodeUnaryToken_append_lt k rest ((List.mem_range.mp hq).trans_le hp)]; simp

private lemma countFalseBefore_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    countFalseBefore (encodeUnaryToken k ++ rest) (k + 1 + q) =
      countFalseBefore rest q + 1 := by
  rw [countFalseBefore, list_range_add (k + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have h1 : ((List.range k).filter fun i ↦ !((encodeUnaryToken k ++ rest).getD i false)).length =
      0 := countFalseBefore_append_le k rest le_rfl
  have h2 : ([k].filter fun i ↦ !((encodeUnaryToken k ++ rest).getD i false)).length = 1 := by
    rw [List.filter_cons, getD_encodeUnaryToken_append_eq]; simp
  have h3 : (((List.range q).map (k + 1 + ·)).filter
      fun i ↦ !((encodeUnaryToken k ++ rest).getD i false)).length = countFalseBefore rest q := by
    rw [List.filter_map, List.length_map, countFalseBefore]
    congr 1; refine List.filter_congr fun i _ ↦ ?_
    dsimp only [Function.comp_def]; rw [getD_encodeUnaryToken_append_add]
  omega

/-- Single-token reduction of `nthUnaryTok` on `encodeUnaryToken k ++ rest`. -/
theorem nthUnaryTok_encodeUnaryToken_append (k : ℕ) (rest : List Bool) (r : ℕ) :
    nthUnaryTok (encodeUnaryToken k ++ rest) r =
      match r with | 0 => k | r' + 1 => nthUnaryTok rest r' := by
  rw [nthUnaryTok_def, List.length_append, length_encodeUnaryToken, list_range_add (k + 1),
    List.range_succ, List.filter_append, List.filter_append, List.length_append,
    List.length_append]
  have hmid : ([k].filter fun p ↦ (encodeUnaryToken k ++ rest).getD p false &&
      decide (countFalseBefore (encodeUnaryToken k ++ rest) p = r)).length = 0 := by
    rw [List.filter_cons, getD_encodeUnaryToken_append_eq]; simp
  cases r with
  | zero =>
    have hpre : ((List.range k).filter fun p ↦ (encodeUnaryToken k ++ rest).getD p false &&
        decide (countFalseBefore (encodeUnaryToken k ++ rest) p = 0)).length = k := by
      rw [List.filter_eq_self.mpr fun p hp ↦ ?_, List.length_range]
      have hpk : p < k := List.mem_range.mp hp
      rw [getD_encodeUnaryToken_append_lt k rest hpk, countFalseBefore_append_le k rest hpk.le]
      rfl
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (encodeUnaryToken k ++ rest).getD p false &&
          decide (countFalseBefore (encodeUnaryToken k ++ rest) p = 0)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp; rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      simp [countFalseBefore_append_add]
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) hpre hmid) hpost).trans (by dsimp only; omega)
  | succ r' =>
    have hpre : ((List.range k).filter fun p ↦ (encodeUnaryToken k ++ rest).getD p false &&
        decide (countFalseBefore (encodeUnaryToken k ++ rest) p = r' + 1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp; simp [countFalseBefore_append_le k rest (List.mem_range.mp hp).le]
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (encodeUnaryToken k ++ rest).getD p false &&
          decide (countFalseBefore (encodeUnaryToken k ++ rest) p = r' + 1)).length =
        nthUnaryTok rest r' := by
      rw [List.filter_map, List.length_map, nthUnaryTok_def]
      congr 1; refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [getD_encodeUnaryToken_append_add, countFalseBefore_append_add]; simp [countFalseBefore]
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) hpre hmid) hpost).trans (by dsimp only; omega)

/-- Exact token recovery: `nthUnaryTok` extracts the `r`-th entry of
`ts.flatMap encodeUnaryToken`. -/
@[simp, grind =] theorem nthUnaryTok_flatMap_encodeUnaryToken (ts : List ℕ) (r : ℕ) :
    nthUnaryTok (ts.flatMap encodeUnaryToken) r = ts.getD r 0 := by
  induction ts generalizing r with
  | nil => simp [nthUnaryTok]
  | cons k ts ih =>
    rw [List.flatMap_cons, nthUnaryTok_encodeUnaryToken_append]
    cases r with
    | zero => rfl
    | succ r' => exact ih r'

/-- Prefix-free unary token encoding `encodeUnaryToken` is computable in polynomial time. -/
theorem computableInPolyTime_encodeUnaryToken :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeUnaryToken := by
  have hrep : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun k ↦ List.replicate k true) :=
    (computableInPolyTime_map (fun _ : Unit ↦ true)).reencode fun k ↦ by simp [unaryUnit_def]
  exact (papp hrep (pconst [false])).of_eq fun _ ↦ rfl

/-- Indexed unary token extraction `nthUnaryTok` is computable in polynomial time. -/
theorem computableInPolyTime_nthUnaryTok :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ nthUnaryTok p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hL : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hr : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hfb : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ countFalseBefore q.1.1 q.2) :=
    psnd.count_lt (pgetD (pfst.comp hL) psnd).not
  exact (hbound.count_lt ((pgetD hL psnd).and (peq hfb hr))).of_eq fun _ ↦ rfl

/-! ### Section 2: `#CircuitSAT` Carrier, Encoding, and Token Extractors -/

/-- A canonical `#CircuitSAT` instance: input arity `numInputs` and a straight-line De Morgan
circuit over `Fin numInputs`. -/
structure CircuitSATInstance where
  /-- Number of primary Boolean input wires. -/
  numInputs : ℕ
  /-- Straight-line De Morgan Boolean circuit over `Fin numInputs`. -/
  circuit : BooleanCircuit.Circuit (Fin numInputs)

/-- Extensionality for `CircuitSATInstance`. -/
@[ext] theorem CircuitSATInstance.ext {C₁ C₂ : CircuitSATInstance}
    (hn : C₁.numInputs = C₂.numInputs) (hc : HEq C₁.circuit C₂.circuit) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only at hn hc; subst hn; cases hc; rfl

namespace CircuitSATInstance
/-- Boolean evaluation of `C : CircuitSATInstance` on an input assignment `x`. -/
def eval (C : CircuitSATInstance) (x : Fin C.numInputs → Bool) : Bool := C.circuit.eval x

lemma eval_def (C : CircuitSATInstance) (x : Fin C.numInputs → Bool) :
    C.eval x = C.circuit.eval x := rfl

@[simp, grind =] lemma eval_mk (n : ℕ) (c : BooleanCircuit.Circuit (Fin n)) (x : Fin n → Bool) :
    (CircuitSATInstance.mk n c).eval x = c.eval x := rfl
end CircuitSATInstance

/-- Number of satisfying Boolean input assignments of `C : CircuitSATInstance`. -/
def countCircuitSAT (C : CircuitSATInstance) : ℕ :=
  (Finset.univ.filter fun x : Fin C.numInputs → Bool ↦ C.eval x = true).card

lemma countCircuitSAT_def (C : CircuitSATInstance) :
    countCircuitSAT C =
      (Finset.univ.filter fun x : Fin C.numInputs → Bool ↦ C.eval x = true).card := rfl

/-- Two-token encoding `(tag, idx)` of a stage-`k` wire over `Fin n`. -/
def wireTokens {n k : ℕ} : BooleanCircuit.Wire (Fin n) k → List ℕ
  | .const b => [0, cond b 1 0] | .input i => [1, i.val] | .gate j => [2, j.val]

@[simp, grind =] lemma wireTokens_const {n k : ℕ} (b : Bool) :
    wireTokens (.const b : BooleanCircuit.Wire (Fin n) k) = [0, cond b 1 0] := rfl

@[simp, grind =] lemma wireTokens_input {n k : ℕ} (i : Fin n) :
    wireTokens (.input i : BooleanCircuit.Wire (Fin n) k) = [1, i.val] := rfl

@[simp, grind =] lemma wireTokens_gate {n k : ℕ} (j : Fin k) :
    wireTokens (.gate j : BooleanCircuit.Wire (Fin n) k) = [2, j.val] := rfl

/-- Five-token encoding `(gtag, t1, i1, t2, i2)` of a stage-`k` De Morgan gate over `Fin n`. -/
def gateTokens {n k : ℕ} : BooleanCircuit.Gate (Fin n) k → List ℕ
  | .compl w => 0 :: wireTokens w ++ [0, 0]
  | .inf w₁ w₂ => 1 :: wireTokens w₁ ++ wireTokens w₂
  | .sup w₁ w₂ => 2 :: wireTokens w₁ ++ wireTokens w₂

@[simp, grind =] lemma gateTokens_compl {n k : ℕ} (w : BooleanCircuit.Wire (Fin n) k) :
    gateTokens (.compl w) = 0 :: wireTokens w ++ [0, 0] := rfl

@[simp, grind =] lemma gateTokens_inf {n k : ℕ} (w₁ w₂ : BooleanCircuit.Wire (Fin n) k) :
    gateTokens (.inf w₁ w₂) = 1 :: wireTokens w₁ ++ wireTokens w₂ := rfl

@[simp, grind =] lemma gateTokens_sup {n k : ℕ} (w₁ w₂ : BooleanCircuit.Wire (Fin n) k) :
    gateTokens (.sup w₁ w₂) = 2 :: wireTokens w₁ ++ wireTokens w₂ := rfl

/-- Flat token sequence `[numInputs, size, outTag, outIdx]` plus five tokens per gate. -/
def circuitSATTokens (C : CircuitSATInstance) : List ℕ :=
  [C.numInputs, C.circuit.size] ++ wireTokens C.circuit.output ++
    (List.finRange C.circuit.size).flatMap fun g ↦ gateTokens (C.circuit.gates g)

lemma circuitSATTokens_def (C : CircuitSATInstance) :
    circuitSATTokens C = [C.numInputs, C.circuit.size] ++ wireTokens C.circuit.output ++
      (List.finRange C.circuit.size).flatMap fun g ↦ gateTokens (C.circuit.gates g) := rfl

/-- Canonical prefix-free unary bit-string encoding of `C : CircuitSATInstance`. -/
def encodeCircuitSAT (C : CircuitSATInstance) : List Bool :=
  (circuitSATTokens C).flatMap encodeUnaryToken

lemma encodeCircuitSAT_def (C : CircuitSATInstance) :
    encodeCircuitSAT C = (circuitSATTokens C).flatMap encodeUnaryToken := rfl

/-- Length of `wireTokens w` is always `2`. -/
theorem wireTokens_length {n k : ℕ} (w : BooleanCircuit.Wire (Fin n) k) :
    (wireTokens w).length = 2 := by cases w <;> rfl

/-- Length of `gateTokens g` is always `5`. -/
theorem gateTokens_length {n k : ℕ} (g : BooleanCircuit.Gate (Fin n) k) :
    (gateTokens g).length = 5 := by
  cases g with
  | compl w => cases w <;> rfl
  | inf w₁ w₂ | sup w₁ w₂ => cases w₁ <;> cases w₂ <;> rfl

private lemma wireTokens_injective {n k : ℕ} : Function.Injective (@wireTokens n k) := by
  intro w₁ w₂ h; cases w₁ with
  | const b₁ => cases w₂ with
    | const b₂ => cases b₁ <;> cases b₂ <;> simp [wireTokens] at h ⊢
    | input _ | gate _ => simp [wireTokens] at h
  | input i₁ => cases w₂ with
    | input i₂ =>
      simp only [wireTokens, List.cons.injEq, and_true, true_and] at h
      exact congrArg _ (Fin.ext h)
    | const _ | gate _ => simp [wireTokens] at h
  | gate j₁ => cases w₂ with
    | gate j₂ =>
      simp only [wireTokens, List.cons.injEq, and_true, true_and] at h
      exact congrArg _ (Fin.ext h)
    | const _ | input _ => simp [wireTokens] at h

private lemma gateTokens_injective {n k : ℕ} : Function.Injective (@gateTokens n k) := by
  intro g₁ g₂ h; cases g₁ with
  | compl w₁ => cases g₂ with
    | compl w₂ =>
      simp only [gateTokens, List.cons_append, List.cons.injEq, true_and] at h
      exact congrArg _ (wireTokens_injective (List.append_inj_left' h rfl))
    | inf _ _ | sup _ _ => simp [gateTokens] at h
  | inf w₁ w₂ => cases g₂ with
    | inf u₁ u₂ =>
      simp only [gateTokens, List.cons_append, List.cons.injEq, true_and] at h
      have hl : (wireTokens w₁).length = (wireTokens u₁).length := by simp [wireTokens_length]
      exact congrArg₂ _ (wireTokens_injective (List.append_inj_left h hl))
        (wireTokens_injective (List.append_inj_right h hl))
    | compl _ | sup _ _ => simp [gateTokens] at h
  | sup w₁ w₂ => cases g₂ with
    | sup u₁ u₂ =>
      simp only [gateTokens, List.cons_append, List.cons.injEq, true_and] at h
      have hl : (wireTokens w₁).length = (wireTokens u₁).length := by simp [wireTokens_length]
      exact congrArg₂ _ (wireTokens_injective (List.append_inj_left h hl))
        (wireTokens_injective (List.append_inj_right h hl))
    | compl _ | inf _ _ => simp [gateTokens] at h

private lemma flatMap_fixed_getD {α : Type*} (k : ℕ) (f : α → List ℕ) (hf : ∀ a, (f a).length = k)
    (L : List α) (j r : ℕ) (hr : r < k) :
    (L.flatMap f).getD (k * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]; cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j' =>
      rw [List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega),
        show k * (j' + 1) + r - (f a).length = k * j' + r by rw [hf, Nat.mul_succ]; omega,
        ← List.getD_eq_getElem?_getD, ih j']; rfl

/-- Reading the `r`-th unary token of `encodeCircuitSAT C` recovers
`(circuitSATTokens C).getD r 0`. -/
theorem nthUnaryTok_encodeCircuitSAT (C : CircuitSATInstance) (r : ℕ) :
    nthUnaryTok (encodeCircuitSAT C) r = (circuitSATTokens C).getD r 0 := by
  rw [encodeCircuitSAT_def, nthUnaryTok_flatMap_encodeUnaryToken]

/-- Gate `g` token `r < 5` lies at index `4 + 5 * g.val + r` of `circuitSATTokens C`. -/
theorem circuitSATTokens_gate_getD (C : CircuitSATInstance) (g : Fin C.circuit.size)
    (r : ℕ) (hr : r < 5) : (circuitSATTokens C).getD (4 + 5 * g.val + r) 0 =
      (gateTokens (C.circuit.gates g)).getD r 0 := by
  unfold circuitSATTokens
  have hpre : ([C.numInputs, C.circuit.size] ++ wireTokens C.circuit.output).length = 4 := by
    simp [wireTokens_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    show 4 + 5 * g.val + r - ([C.numInputs, C.circuit.size] ++ wireTokens C.circuit.output).length =
      5 * g.val + r by omega, ← List.getD_eq_getElem?_getD,
    flatMap_fixed_getD 5 _ (fun _ ↦ gateTokens_length _) (List.finRange C.circuit.size) g.val r hr]
  simp

/-- `encodeCircuitSAT` is injective on `CircuitSATInstance`. -/
theorem encodeCircuitSAT_injective : Function.Injective encodeCircuitSAT := by
  intro ⟨n₁, c₁⟩ ⟨n₂, c₂⟩ heq
  have htok (r : ℕ) :
      (circuitSATTokens ⟨n₁, c₁⟩).getD r 0 = (circuitSATTokens ⟨n₂, c₂⟩).getD r 0 := by
    simpa [nthUnaryTok_encodeCircuitSAT] using congrArg (fun s ↦ nthUnaryTok s r) heq
  have hn : n₁ = n₂ := by simpa [circuitSATTokens] using htok 0
  have hs : c₁.size = c₂.size := by simpa [circuitSATTokens] using htok 1
  subst hn; cases c₁ with | mk s₁ g₁ o₁ => cases c₂ with | mk s₂ g₂ o₂ =>
  dsimp only at hs; subst hs; congr 1
  have hg_eq : g₁ = g₂ := funext fun g ↦ gateTokens_injective <|
    List.ext_getElem (by rw [gateTokens_length, gateTokens_length]) fun r hr₁ hr₂ ↦ by
      have hr : r < 5 := by rwa [gateTokens_length] at hr₁
      have hg := htok (4 + 5 * g.val + r)
      rw [circuitSATTokens_gate_getD ⟨n₁, ⟨s₁, g₁, o₁⟩⟩ g r hr,
        circuitSATTokens_gate_getD ⟨n₁, ⟨s₁, g₂, o₂⟩⟩ g r hr] at hg
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr₁,
        List.getElem?_eq_getElem hr₂] using hg
  have ho_eq : o₁ = o₂ := wireTokens_injective <|
    List.ext_getElem (by rw [wireTokens_length, wireTokens_length]) fun r hr₁ hr₂ ↦ by
      have hr : r < 2 := by rwa [wireTokens_length] at hr₁
      have ho := htok (2 + r)
      have hget (o : BooleanCircuit.Wire (Fin n₁) s₁)
          (gp : (k : Fin s₁) → BooleanCircuit.Gate (Fin n₁) k.val) :
          (circuitSATTokens ⟨n₁, ⟨s₁, gp, o⟩⟩).getD (2 + r) 0 = (wireTokens o).getD r 0 := by
        unfold circuitSATTokens
        rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
          show 2 + r - [n₁, s₁].length = r by simp,
          List.getElem?_append_left (by rw [wireTokens_length]; exact hr),
          ← List.getD_eq_getElem?_getD]
      rw [hget o₁ g₁, hget o₂ g₂] at ho
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr₁,
        List.getElem?_eq_getElem hr₂] using ho
  subst hg_eq ho_eq; rfl

/-- Viewing `encodeCircuitSAT C` directly as a bit-string is computable in polynomial time. -/
theorem circuitSAT_encode_id :
    ComputableInPolyTime encodeCircuitSAT (id : List Bool → List Bool) encodeCircuitSAT :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `C.numInputs` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numInputs_circuitSAT :
    ComputableInPolyTime encodeCircuitSAT unaryUnit (fun C ↦ C.numInputs) :=
  ((circuitSAT_encode_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryTok).of_eq
    fun C ↦ by dsimp only [Function.comp_apply]; rw [nthUnaryTok_encodeCircuitSAT]; rfl

/-- Extracting `C.circuit.size` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_size_circuitSAT :
    ComputableInPolyTime encodeCircuitSAT unaryUnit (fun C ↦ C.circuit.size) :=
  ((circuitSAT_encode_id.prodMk (pconst 1)).comp computableInPolyTime_nthUnaryTok).of_eq
    fun C ↦ by dsimp only [Function.comp_apply]; rw [nthUnaryTok_encodeCircuitSAT]; rfl

/-! ### Section 3: `#1-in-3SAT` Carrier, Encoding, and Token Extractors -/

/-- A signed literal `(v, pol)` over `n` Boolean variables indexed by `Fin n`. -/
abbrev OneInThreeLiteral (n : ℕ) : Type := Fin n × Bool

/-- A 1-in-3SAT clause consisting of three signed literals over `Fin n`. -/
abbrev OneInThreeClause (n : ℕ) : Type :=
  OneInThreeLiteral n × OneInThreeLiteral n × OneInThreeLiteral n

namespace OneInThreeClause
/-- Exact 1-in-3 satisfaction of a 3-literal clause `c` under truth assignment `τ`. -/
def Satisfies {n : ℕ} (c : OneInThreeClause n) (τ : Fin n → Bool) : Prop :=
  (τ c.1.1 = c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
  (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 = c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
  (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 = c.2.2.2)

lemma satisfies_def {n : ℕ} (c : OneInThreeClause n) (τ : Fin n → Bool) :
    c.Satisfies τ =
      ((τ c.1.1 = c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
       (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 = c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
       (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 = c.2.2.2)) := rfl

@[simp, grind =] lemma satisfies_iff {n : ℕ} {c : OneInThreeClause n} {τ : Fin n → Bool} :
    c.Satisfies τ ↔
      (τ c.1.1 = c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
      (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 = c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
      (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 = c.2.2.2) := Iff.rfl

/-- Decidability of `OneInThreeClause.Satisfies`. -/
instance instDecidableSatisfies {n : ℕ} (c : OneInThreeClause n) (τ : Fin n → Bool) :
    Decidable (c.Satisfies τ) :=
  inferInstanceAs (Decidable (
    (τ c.1.1 = c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
    (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 = c.2.1.2 ∧ τ c.2.2.1 ≠ c.2.2.2) ∨
    (τ c.1.1 ≠ c.1.2 ∧ τ c.2.1.1 ≠ c.2.1.2 ∧ τ c.2.2.1 = c.2.2.2)))
end OneInThreeClause

/-- A canonical instance of `#1-in-3SAT`: variable count `numVars` and exact-1-in-3 clauses. -/
structure OneInThreeSATInstance where
  /-- Number of Boolean variables in the instance. -/
  numVars : ℕ
  /-- List of 3-literal exact-1-in-3 clauses over `Fin numVars`. -/
  clauses : List (OneInThreeClause numVars)
  deriving DecidableEq

/-- Extensionality for `OneInThreeSATInstance`. -/
@[ext] theorem OneInThreeSATInstance.ext {Ψ₁ Ψ₂ : OneInThreeSATInstance}
    (hn : Ψ₁.numVars = Ψ₂.numVars) (hc : HEq Ψ₁.clauses Ψ₂.clauses) : Ψ₁ = Ψ₂ := by
  cases Ψ₁; cases Ψ₂; simp only at hn hc; subst hn; cases hc; rfl

/-- Number of satisfying Boolean truth assignments of `Ψ : OneInThreeSATInstance`. -/
def countOneInThreeSAT (Ψ : OneInThreeSATInstance) : ℕ :=
  (Finset.univ.filter fun τ : Fin Ψ.numVars → Bool ↦ ∀ c ∈ Ψ.clauses, c.Satisfies τ).card

lemma countOneInThreeSAT_def (Ψ : OneInThreeSATInstance) :
    countOneInThreeSAT Ψ =
      (Finset.univ.filter fun τ : Fin Ψ.numVars → Bool ↦ ∀ c ∈ Ψ.clauses, c.Satisfies τ).card :=
  rfl

/-- Flat token sequence `[numVars, numClauses]` followed by six tokens per clause
`(v1, p1, v2, p2, v3, p3)` of a `OneInThreeSATInstance`. -/
def oneInThreeSATTokens (Ψ : OneInThreeSATInstance) : List ℕ :=
  [Ψ.numVars, Ψ.clauses.length] ++ Ψ.clauses.flatMap fun c ↦
    [c.1.1.val, cond c.1.2 1 0, c.2.1.1.val, cond c.2.1.2 1 0, c.2.2.1.val, cond c.2.2.2 1 0]

lemma oneInThreeSATTokens_def (Ψ : OneInThreeSATInstance) :
    oneInThreeSATTokens Ψ = [Ψ.numVars, Ψ.clauses.length] ++ Ψ.clauses.flatMap fun c ↦
      [c.1.1.val, cond c.1.2 1 0, c.2.1.1.val, cond c.2.1.2 1 0, c.2.2.1.val, cond c.2.2.2 1 0] :=
  rfl

/-- Canonical prefix-free unary bit-string encoding of `Ψ : OneInThreeSATInstance`. -/
def encodeOneInThreeSAT (Ψ : OneInThreeSATInstance) : List Bool :=
  (oneInThreeSATTokens Ψ).flatMap encodeUnaryToken

lemma encodeOneInThreeSAT_def (Ψ : OneInThreeSATInstance) :
    encodeOneInThreeSAT Ψ = (oneInThreeSATTokens Ψ).flatMap encodeUnaryToken := rfl

/-- Reading the `r`-th unary token of `encodeOneInThreeSAT Ψ` recovers
`(oneInThreeSATTokens Ψ).getD r 0`. -/
theorem nthUnaryTok_encodeOneInThreeSAT (Ψ : OneInThreeSATInstance) (r : ℕ) :
    nthUnaryTok (encodeOneInThreeSAT Ψ) r = (oneInThreeSATTokens Ψ).getD r 0 := by
  rw [encodeOneInThreeSAT_def, nthUnaryTok_flatMap_encodeUnaryToken]

private def oneInThreeClauseRow {n : ℕ} (c : OneInThreeClause n) : List ℕ :=
  [c.1.1.val, cond c.1.2 1 0, c.2.1.1.val, cond c.2.1.2 1 0, c.2.2.1.val, cond c.2.2.2 1 0]

private lemma decide_cond_one_zero (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

private lemma oneInThreeClauseTok_getD (Ψ : OneInThreeSATInstance) (j r : ℕ) (hr : r < 6) :
    nthUnaryTok (encodeOneInThreeSAT Ψ) (2 + 6 * j + r) =
      (Ψ.clauses[j]?.map fun c ↦ (oneInThreeClauseRow c).getD r 0).getD 0 := by
  rw [nthUnaryTok_encodeOneInThreeSAT, oneInThreeSATTokens_def, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp; omega),
    show 2 + 6 * j + r - [Ψ.numVars, Ψ.clauses.length].length = 6 * j + r by simp; omega,
    ← List.getD_eq_getElem?_getD]
  exact flatMap_fixed_getD 6 oneInThreeClauseRow (fun _ ↦ rfl) Ψ.clauses j r hr

/-- `encodeOneInThreeSAT` is injective on `OneInThreeSATInstance`. -/
theorem encodeOneInThreeSAT_injective : Function.Injective encodeOneInThreeSAT := by
  intro ⟨n₁, cs₁⟩ ⟨n₂, cs₂⟩ heq
  have hn : n₁ = n₂ := by
    simpa [nthUnaryTok_encodeOneInThreeSAT, oneInThreeSATTokens] using
      congrArg (fun s ↦ nthUnaryTok s 0) heq
  have hlen : cs₁.length = cs₂.length := by
    simpa [nthUnaryTok_encodeOneInThreeSAT, oneInThreeSATTokens] using
      congrArg (fun s ↦ nthUnaryTok s 1) heq
  subst hn; congr 1
  refine List.ext_getElem hlen fun j hj1 hj2 ↦ ?_
  have hrow (r : ℕ) (hr : r < 6) :
      (oneInThreeClauseRow (cs₁[j]'hj1)).getD r 0 = (oneInThreeClauseRow (cs₂[j]'hj2)).getD r 0 :=
    by
      simpa [oneInThreeClauseTok_getD _ j r hr, List.getElem?_eq_getElem hj1,
        List.getElem?_eq_getElem hj2] using congrArg (fun s ↦ nthUnaryTok s (2 + 6 * j + r)) heq
  have hp (b₁ b₂ : Bool) (h : (cond b₁ 1 0 : ℕ) = cond b₂ 1 0) : b₁ = b₂ := by
    simpa [decide_cond_one_zero] using congrArg (fun x ↦ decide (x = 1)) h
  exact Prod.ext (Prod.ext (Fin.ext (hrow 0 (by omega))) (hp _ _ (hrow 1 (by omega))))
    (Prod.ext (Prod.ext (Fin.ext (hrow 2 (by omega))) (hp _ _ (hrow 3 (by omega))))
      (Prod.ext (Fin.ext (hrow 4 (by omega))) (hp _ _ (hrow 5 (by omega)))))

/-- Viewing `encodeOneInThreeSAT Ψ` directly as a bit-string is computable in polynomial time. -/
theorem oneInThreeSAT_encode_id :
    ComputableInPolyTime encodeOneInThreeSAT (id : List Bool → List Bool) encodeOneInThreeSAT :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `Ψ.numVars` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numVars_oneInThreeSAT :
    ComputableInPolyTime encodeOneInThreeSAT unaryUnit (fun Ψ ↦ Ψ.numVars) :=
  ((oneInThreeSAT_encode_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryTok).of_eq
    fun Ψ ↦ by dsimp only [Function.comp_apply]; rw [nthUnaryTok_encodeOneInThreeSAT]; rfl

/-- Extracting `Ψ.clauses.length` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numClauses_oneInThreeSAT :
    ComputableInPolyTime encodeOneInThreeSAT unaryUnit (fun Ψ ↦ Ψ.clauses.length) :=
  ((oneInThreeSAT_encode_id.prodMk (pconst 1)).comp computableInPolyTime_nthUnaryTok).of_eq
    fun Ψ ↦ by dsimp only [Function.comp_apply]; rw [nthUnaryTok_encodeOneInThreeSAT]; rfl

/-- Variable index of the first literal of clause `j` in `Ψ` (`0` if `j` is out of bounds). -/
def oneInThreeLit1Var (Ψ : OneInThreeSATInstance) (j : ℕ) : ℕ :=
  (Ψ.clauses[j]?.map fun c ↦ c.1.1.val).getD 0

/-- Polarity bit of the first literal of clause `j` in `Ψ` (`false` if `j` is out of bounds). -/
def oneInThreeLit1Pol (Ψ : OneInThreeSATInstance) (j : ℕ) : Bool :=
  (Ψ.clauses[j]?.map fun c ↦ c.1.2).getD false

/-- Variable index of the second literal of clause `j` in `Ψ` (`0` if `j` is out of bounds). -/
def oneInThreeLit2Var (Ψ : OneInThreeSATInstance) (j : ℕ) : ℕ :=
  (Ψ.clauses[j]?.map fun c ↦ c.2.1.1.val).getD 0

/-- Polarity bit of the second literal of clause `j` in `Ψ` (`false` if `j` is out of bounds). -/
def oneInThreeLit2Pol (Ψ : OneInThreeSATInstance) (j : ℕ) : Bool :=
  (Ψ.clauses[j]?.map fun c ↦ c.2.1.2).getD false

/-- Variable index of the third literal of clause `j` in `Ψ` (`0` if `j` is out of bounds). -/
def oneInThreeLit3Var (Ψ : OneInThreeSATInstance) (j : ℕ) : ℕ :=
  (Ψ.clauses[j]?.map fun c ↦ c.2.2.1.val).getD 0

/-- Polarity bit of the third literal of clause `j` in `Ψ` (`false` if `j` is out of bounds). -/
def oneInThreeLit3Pol (Ψ : OneInThreeSATInstance) (j : ℕ) : Bool :=
  (Ψ.clauses[j]?.map fun c ↦ c.2.2.2).getD false

lemma oneInThreeLit1Var_def (Ψ : OneInThreeSATInstance) (j : ℕ) :
    oneInThreeLit1Var Ψ j = (Ψ.clauses[j]?.map fun c ↦ c.1.1.val).getD 0 := rfl

lemma oneInThreeLit1Pol_def (Ψ : OneInThreeSATInstance) (j : ℕ) :
    oneInThreeLit1Pol Ψ j = (Ψ.clauses[j]?.map fun c ↦ c.1.2).getD false := rfl

lemma oneInThreeLit2Var_def (Ψ : OneInThreeSATInstance) (j : ℕ) :
    oneInThreeLit2Var Ψ j = (Ψ.clauses[j]?.map fun c ↦ c.2.1.1.val).getD 0 := rfl

lemma oneInThreeLit2Pol_def (Ψ : OneInThreeSATInstance) (j : ℕ) :
    oneInThreeLit2Pol Ψ j = (Ψ.clauses[j]?.map fun c ↦ c.2.1.2).getD false := rfl

lemma oneInThreeLit3Var_def (Ψ : OneInThreeSATInstance) (j : ℕ) :
    oneInThreeLit3Var Ψ j = (Ψ.clauses[j]?.map fun c ↦ c.2.2.1.val).getD 0 := rfl

lemma oneInThreeLit3Pol_def (Ψ : OneInThreeSATInstance) (j : ℕ) :
    oneInThreeLit3Pol Ψ j = (Ψ.clauses[j]?.map fun c ↦ c.2.2.2).getD false := rfl

@[simp, grind =] lemma oneInThreeLit1Var_of_lt {Ψ : OneInThreeSATInstance} {j : ℕ}
    (hj : j < Ψ.clauses.length) : oneInThreeLit1Var Ψ j = (Ψ.clauses[j]'hj).1.1.val := by
  simp [oneInThreeLit1Var, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma oneInThreeLit1Pol_of_lt {Ψ : OneInThreeSATInstance} {j : ℕ}
    (hj : j < Ψ.clauses.length) : oneInThreeLit1Pol Ψ j = (Ψ.clauses[j]'hj).1.2 := by
  simp [oneInThreeLit1Pol, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma oneInThreeLit2Var_of_lt {Ψ : OneInThreeSATInstance} {j : ℕ}
    (hj : j < Ψ.clauses.length) : oneInThreeLit2Var Ψ j = (Ψ.clauses[j]'hj).2.1.1.val := by
  simp [oneInThreeLit2Var, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma oneInThreeLit2Pol_of_lt {Ψ : OneInThreeSATInstance} {j : ℕ}
    (hj : j < Ψ.clauses.length) : oneInThreeLit2Pol Ψ j = (Ψ.clauses[j]'hj).2.1.2 := by
  simp [oneInThreeLit2Pol, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma oneInThreeLit3Var_of_lt {Ψ : OneInThreeSATInstance} {j : ℕ}
    (hj : j < Ψ.clauses.length) : oneInThreeLit3Var Ψ j = (Ψ.clauses[j]'hj).2.2.1.val := by
  simp [oneInThreeLit3Var, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma oneInThreeLit3Pol_of_lt {Ψ : OneInThreeSATInstance} {j : ℕ}
    (hj : j < Ψ.clauses.length) : oneInThreeLit3Pol Ψ j = (Ψ.clauses[j]'hj).2.2.2 := by
  simp [oneInThreeLit3Pol, List.getElem?_eq_getElem hj]

private lemma computableInPolyTime_oneInThreeClauseTok (off : ℕ) :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit) unaryUnit
      (fun p ↦ nthUnaryTok (encodeOneInThreeSAT p.1) (2 + 6 * p.2 + off)) :=
  ((pfst.comp oneInThreeSAT_encode_id).prodMk
    (padd (padd (pconst 2) (pmul (pconst 6) psnd)) (pconst off))).comp
      computableInPolyTime_nthUnaryTok

private lemma poly_oneInThreeVar (r : ℕ) (hr : r < 6) (f : OneInThreeSATInstance → ℕ → ℕ)
    (hf : ∀ Ψ j, f Ψ j = (Ψ.clauses[j]?.map fun c ↦ (oneInThreeClauseRow c).getD r 0).getD 0) :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit) unaryUnit
      (fun p ↦ f p.1 p.2) :=
  (computableInPolyTime_oneInThreeClauseTok r).of_eq fun ⟨Ψ, j⟩ ↦ by
    rw [hf, oneInThreeClauseTok_getD Ψ j r hr]

private lemma poly_oneInThreePol (r : ℕ) (hr : r < 6) (f : OneInThreeSATInstance → ℕ → Bool)
    (hf : ∀ Ψ j,
      f Ψ j = decide ((Ψ.clauses[j]?.map fun c ↦ (oneInThreeClauseRow c).getD r 0).getD 0 = 1)) :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit) encodeBool
      (fun p ↦ f p.1 p.2) :=
  (peq (computableInPolyTime_oneInThreeClauseTok r) (pconst 1)).of_eq fun ⟨Ψ, j⟩ ↦ by
    dsimp only; rw [hf, oneInThreeClauseTok_getD Ψ j r hr]

/-- Extracting `oneInThreeLit1Var` is computable in polynomial time. -/
theorem computableInPolyTime_oneInThreeLit1Var :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit) unaryUnit
      (fun p ↦ oneInThreeLit1Var p.1 p.2) :=
  poly_oneInThreeVar 0 (by omega) oneInThreeLit1Var fun _ _ ↦ rfl

/-- Extracting `oneInThreeLit1Pol` is computable in polynomial time. -/
theorem computableInPolyTime_oneInThreeLit1Pol :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit) encodeBool
      (fun p ↦ oneInThreeLit1Pol p.1 p.2) :=
  poly_oneInThreePol 1 (by omega) oneInThreeLit1Pol fun Ψ j ↦ by
    rw [oneInThreeLit1Pol_def]; cases Ψ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

/-- Extracting `oneInThreeLit2Var` is computable in polynomial time. -/
theorem computableInPolyTime_oneInThreeLit2Var :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit) unaryUnit
      (fun p ↦ oneInThreeLit2Var p.1 p.2) :=
  poly_oneInThreeVar 2 (by omega) oneInThreeLit2Var fun _ _ ↦ rfl

/-- Extracting `oneInThreeLit2Pol` is computable in polynomial time. -/
theorem computableInPolyTime_oneInThreeLit2Pol :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit) encodeBool
      (fun p ↦ oneInThreeLit2Pol p.1 p.2) :=
  poly_oneInThreePol 3 (by omega) oneInThreeLit2Pol fun Ψ j ↦ by
    rw [oneInThreeLit2Pol_def]; cases Ψ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

/-- Extracting `oneInThreeLit3Var` is computable in polynomial time. -/
theorem computableInPolyTime_oneInThreeLit3Var :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit) unaryUnit
      (fun p ↦ oneInThreeLit3Var p.1 p.2) :=
  poly_oneInThreeVar 4 (by omega) oneInThreeLit3Var fun _ _ ↦ rfl

/-- Extracting `oneInThreeLit3Pol` is computable in polynomial time. -/
theorem computableInPolyTime_oneInThreeLit3Pol :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit) encodeBool
      (fun p ↦ oneInThreeLit3Pol p.1 p.2) :=
  poly_oneInThreePol 5 (by omega) oneInThreeLit3Pol fun Ψ j ↦ by
    rw [oneInThreeLit3Pol_def]; cases Ψ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

/-! ### Section 4: `#3DM` Carrier, Counting Formula, and Encoding -/

/-- A canonical instance of `#3DM`: coordinate set size `k` and a finite hyperedge set
`edges ⊆ Fin k × Fin k × Fin k`. -/
structure ThreeDMHypergraph where
  /-- Size of each of the three coordinate sets `Fin k`. -/
  k : ℕ
  /-- Finite set of hyperedges in `Fin k × Fin k × Fin k`. -/
  edges : Finset (Fin k × Fin k × Fin k)
  deriving DecidableEq

/-- Extensionality for `ThreeDMHypergraph`. -/
@[ext] theorem ThreeDMHypergraph.ext {E₁ E₂ : ThreeDMHypergraph}
    (hk : E₁.k = E₂.k) (he : HEq E₁.edges E₂.edges) : E₁ = E₂ := by
  cases E₁; cases E₂; simp only at hk he; subst hk; cases he; rfl

namespace ThreeDMHypergraph
/-- Predicate asserting that `M` is a perfect 3-dimensional matching of `E`. -/
def IsMatching (E : ThreeDMHypergraph) (M : Finset (Fin E.k × Fin E.k × Fin E.k)) : Prop :=
  M ⊆ E.edges ∧ M.card = E.k ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2

lemma isMatching_def (E : ThreeDMHypergraph) (M : Finset (Fin E.k × Fin E.k × Fin E.k)) :
    E.IsMatching M = (M ⊆ E.edges ∧ M.card = E.k ∧
      ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2) := rfl

@[simp, grind =] lemma isMatching_iff {E : ThreeDMHypergraph}
    {M : Finset (Fin E.k × Fin E.k × Fin E.k)} :
    E.IsMatching M ↔ M ⊆ E.edges ∧ M.card = E.k ∧
      ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2 := Iff.rfl

/-- Decidability of `ThreeDMHypergraph.IsMatching`. -/
instance instDecidableIsMatching (E : ThreeDMHypergraph)
    (M : Finset (Fin E.k × Fin E.k × Fin E.k)) :
    Decidable (E.IsMatching M) :=
  inferInstanceAs (Decidable (M ⊆ E.edges ∧ M.card = E.k ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2))

/-- Covering condition: every coordinate value in `Fin E.k` appears in at least one hyperedge
in each of the three coordinates. -/
def Covers (E : ThreeDMHypergraph) : Prop :=
  (∀ x : Fin E.k, ∃ e ∈ E.edges, e.1 = x) ∧ (∀ y : Fin E.k, ∃ e ∈ E.edges, e.2.1 = y) ∧
  (∀ z : Fin E.k, ∃ e ∈ E.edges, e.2.2 = z)

lemma covers_def (E : ThreeDMHypergraph) :
    E.Covers = ((∀ x : Fin E.k, ∃ e ∈ E.edges, e.1 = x) ∧
      (∀ y : Fin E.k, ∃ e ∈ E.edges, e.2.1 = y) ∧ (∀ z : Fin E.k, ∃ e ∈ E.edges, e.2.2 = z)) := rfl

@[simp, grind =] lemma covers_iff {E : ThreeDMHypergraph} :
    E.Covers ↔ (∀ x : Fin E.k, ∃ e ∈ E.edges, e.1 = x) ∧
      (∀ y : Fin E.k, ∃ e ∈ E.edges, e.2.1 = y) ∧ (∀ z : Fin E.k, ∃ e ∈ E.edges, e.2.2 = z) :=
  Iff.rfl

/-- Decidability of `ThreeDMHypergraph.Covers`. -/
instance instDecidableCovers (E : ThreeDMHypergraph) : Decidable E.Covers :=
  inferInstanceAs (Decidable ((∀ x : Fin E.k, ∃ e ∈ E.edges, e.1 = x) ∧
    (∀ y : Fin E.k, ∃ e ∈ E.edges, e.2.1 = y) ∧ (∀ z : Fin E.k, ∃ e ∈ E.edges, e.2.2 = z)))
end ThreeDMHypergraph

/-- Number of perfect 3-dimensional matchings in `E : ThreeDMHypergraph`. -/
def countThreeDM (E : ThreeDMHypergraph) : ℕ :=
  (E.edges.powerset.filter fun M ↦ E.IsMatching M).card

lemma countThreeDM_def (E : ThreeDMHypergraph) :
    countThreeDM E = (E.edges.powerset.filter fun M ↦ E.IsMatching M).card := rfl

/-- Perfect 3-dimensional matchings of `E` correspond bijectively to pairs of permutations
`(σ, τ) ∈ S_k × S_k` satisfying `(x, σ x, τ x) ∈ E.edges` for all `x : Fin E.k`. -/
theorem countThreeDM_eq_card_perm_pair (E : ThreeDMHypergraph) :
    countThreeDM E = (Finset.univ.filter fun p : Equiv.Perm (Fin E.k) × Equiv.Perm (Fin E.k) ↦
      ∀ x : Fin E.k, (x, p.1 x, p.2 x) ∈ E.edges).card := by
  classical
  symm
  refine Finset.card_bij
    (fun (p : Equiv.Perm (Fin E.k) × Equiv.Perm (Fin E.k)) _ ↦
      Finset.univ.image fun x : Fin E.k ↦ (x, p.1 x, p.2 x)) ?_ ?_ ?_
  · intro ⟨σ, τ⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      ThreeDMHypergraph.isMatching_iff] at hp ⊢
    have hsub : (Finset.univ.image fun x : Fin E.k ↦ (x, σ x, τ x)) ⊆ E.edges := by
      intro e he; rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩; exact hp x
    refine ⟨hsub, hsub, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ fun x₁ x₂ h ↦ (Prod.mk.inj h).1]; simp
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp he₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨x₂, _, rfl⟩
      have hx : x₁ ≠ x₂ := fun h ↦ hne (by subst h; rfl)
      exact ⟨hx, σ.injective.ne hx, τ.injective.ne hx⟩
  · intro ⟨σ₁, τ₁⟩ _ ⟨σ₂, τ₂⟩ _ heq
    have hpt (x : Fin E.k) : (σ₁ x, τ₁ x) = (σ₂ x, τ₂ x) := by
      have hm : (x, σ₁ x, τ₁ x) ∈ Finset.univ.image fun y : Fin E.k ↦ (y, σ₂ y, τ₂ y) := by
        rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
      rcases Finset.mem_image.mp hm with ⟨y, _, hy⟩
      cases (Prod.mk.inj hy).1; exact (Prod.mk.inj hy).2.symm
    exact Prod.ext (Equiv.ext fun x ↦ (Prod.mk.inj (hpt x)).1)
      (Equiv.ext fun x ↦ (Prod.mk.inj (hpt x)).2)
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_powerset, ThreeDMHypergraph.isMatching_iff] at hM
    rcases hM with ⟨hsub, _, hcard, hdisj⟩
    have hfst_inj : Set.InjOn Prod.fst (M : Set (Fin E.k × Fin E.k × Fin E.k)) :=
      fun e₁ he₁ e₂ he₂ heq ↦ Classical.byContradiction fun hne ↦ (hdisj e₁ he₁ e₂ he₂ hne).1 heq
    have hfst_univ : M.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_image_of_injOn hfst_inj, hcard, Fintype.card_fin])
    have hex : ∀ x : Fin E.k, ∃ p : Fin E.k × Fin E.k, (x, p.1, p.2) ∈ M := fun x ↦ by
      have hx : x ∈ M.image Prod.fst := hfst_univ ▸ Finset.mem_univ x
      rcases Finset.mem_image.mp hx with ⟨⟨x', y, z⟩, heM, rfl⟩; exact ⟨(y, z), heM⟩
    let f : Fin E.k → Fin E.k := fun x ↦ (Classical.choose (hex x)).1
    let g : Fin E.k → Fin E.k := fun x ↦ (Classical.choose (hex x)).2
    have hfg_mem : ∀ x, (x, f x, g x) ∈ M := fun x ↦ Classical.choose_spec (hex x)
    have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ Classical.byContradiction fun hne ↦
      (hdisj _ (hfg_mem x₁) _ (hfg_mem x₂) fun he ↦ hne (Prod.mk.inj he).1).2.1 h
    have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Classical.byContradiction fun hne ↦
      (hdisj _ (hfg_mem x₁) _ (hfg_mem x₂) fun he ↦ hne (Prod.mk.inj he).1).2.2 h
    refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun x ↦ hsub (hfg_mem x)
    · refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
      · rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩; exact hfg_mem x
      · rw [hcard, Finset.card_image_of_injective _ fun x₁ x₂ h ↦ (Prod.mk.inj h).1]; simp

/-- Canonical prefix-free bit-string encoding of `E : ThreeDMHypergraph`: `E.k` as a unary token
followed by the `E.k³`-bit characteristic adjacency table in lexicographic order. -/
def encodeThreeDMHypergraph (E : ThreeDMHypergraph) : List Bool :=
  encodeUnaryToken E.k ++ (List.range (E.k * E.k * E.k)).map fun idx ↦
    if h : E.k = 0 then false
    else
      let x : Fin E.k := ⟨idx / (E.k * E.k) % E.k, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
      let y : Fin E.k := ⟨idx / E.k % E.k, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
      let z : Fin E.k := ⟨idx % E.k, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
      decide ((x, y, z) ∈ E.edges)

lemma encodeThreeDMHypergraph_def (E : ThreeDMHypergraph) :
    encodeThreeDMHypergraph E = encodeUnaryToken E.k ++ (List.range (E.k * E.k * E.k)).map fun idx ↦
      if h : E.k = 0 then false
      else
        let x : Fin E.k := ⟨idx / (E.k * E.k) % E.k, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
        let y : Fin E.k := ⟨idx / E.k % E.k, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
        let z : Fin E.k := ⟨idx % E.k, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
        decide ((x, y, z) ∈ E.edges) := rfl

private lemma idx3_coords {k : ℕ} (x y z : Fin k) :
    let idx := (x.val * k + y.val) * k + z.val
    idx < k * k * k ∧ idx / (k * k) % k = x.val ∧ idx / k % k = y.val ∧ idx % k = z.val := by
  intro idx; have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 x
  have hxy : x.val * k + y.val < k * k :=
    calc x.val * k + y.val < x.val * k + k := Nat.add_lt_add_left y.isLt _
      _ = (x.val + 1) * k := by rw [Nat.succ_mul]
      _ ≤ k * k := Nat.mul_le_mul_right k x.isLt
  have hlt : idx < k * k * k :=
    calc idx < (x.val * k + y.val) * k + k := Nat.add_lt_add_left z.isLt _
      _ = (x.val * k + y.val + 1) * k := by rw [Nat.succ_mul]
      _ ≤ (k * k) * k := Nat.mul_le_mul_right k hxy
  have hdivk : idx / k = x.val * k + y.val := by
    dsimp only [idx]
    rw [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt z.isLt, Nat.add_zero]
  have hdivk2 : idx / (k * k) = x.val := by
    rw [← Nat.div_div_eq_div_mul, hdivk, Nat.mul_comm _ k, Nat.mul_add_div hk,
      Nat.div_eq_of_lt y.isLt, Nat.add_zero]
  exact ⟨hlt, by rw [hdivk2, Nat.mod_eq_of_lt x.isLt],
    by rw [hdivk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.isLt],
    by simp only [idx, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.isLt]⟩

/-- `encodeThreeDMHypergraph` is injective on `ThreeDMHypergraph`. -/
theorem encodeThreeDMHypergraph_injective : Function.Injective encodeThreeDMHypergraph := by
  intro ⟨k₁, E₁⟩ ⟨k₂, E₂⟩ heq
  have hdec := congrArg decodeUnaryToken heq
  rw [encodeThreeDMHypergraph_def, encodeThreeDMHypergraph_def,
    decodeUnaryToken_encodeUnaryToken_append, decodeUnaryToken_encodeUnaryToken_append] at hdec
  have hp := Option.some.inj hdec; have hk : k₁ = k₂ := (Prod.mk.inj hp).1; subst hk
  congr 1; ext ⟨x, y, z⟩
  have hk0 : k₁ ≠ 0 := fun h ↦ by subst h; exact Fin.elim0 x
  have ⟨hlt, hx, hy, hz⟩ := idx3_coords x y z; let idx := (x.val * k₁ + y.val) * k₁ + z.val
  have hbit := congrArg (fun L : List Bool ↦ L.getD idx false) (Prod.mk.inj hp).2
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hlt)] at hbit
  simp only [List.getElem_range, Option.map_some, Option.getD_some] at hbit
  rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_right_of_eq_false (eq_false hk0),
    show (⟨idx / (k₁ * k₁) % k₁, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩ : Fin k₁) = x from
      Fin.ext hx,
    show (⟨idx / k₁ % k₁, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩ : Fin k₁) = y from Fin.ext hy,
    show (⟨idx % k₁, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩ : Fin k₁) = z from Fin.ext hz] at hbit
  exact decide_eq_decide.mp hbit

end Computability
