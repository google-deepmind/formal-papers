module

public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Decoding, Preprocessing Reduction, and Transfer for MNAE-3-SAT

Polynomial-time computability (`Computability.ComputableInPolyTime`), $\mathrm{NP}$-membership,
preprocessing reduction to simple minimum-degree-2 instances, and cross-encoding
$\mathrm{NP}$-hardness transfer to `SimpleGraph.FinGraph` for monotone not-all-equal 3-SAT
(`MNAE-3-SAT`).

Every machine is built purely by composing the strictly finite-alphabet combinators in
`PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine`, with zero bespoke `FinTM2`
definitions or infinite stack alphabets.

## Main declarations

- **Encoding transfer helper**: `Computability.ComputableInPolyTime.of_encode_eq`.
- **Unary bit-string decoding**: `Computability.falseBefore`, `Computability.nthUnaryToken`,
  `Computability.computableInPolyTime_falseBefore`,
  `Computability.computableInPolyTime_nthUnaryToken`,
  `Computability.computableInPolyTime_encodeUnaryNat`,
  `Computability.computableInPolyTime_numVars_mnae3`,
  `Computability.computableInPolyTime_numClauses_mnae3`,
  `Computability.computableInPolyTime_clauseVar1_mnae3`,
  `Computability.computableInPolyTime_clauseVar2_mnae3`,
  `Computability.computableInPolyTime_clauseVar3_mnae3`,
  `Computability.computableInPolyTime_clauseTriple_mnae3`,
  `Computability.computableInPolyTime_varDegree_mnae3`,
  `Computability.computableInPolyTime_hasAllEqualClause`,
  `Computability.computableInPolyTime_isSimpleMinDegTwo`.
- **Preprocessing reduction**: `Computability.computableInPolyTime_reduceToMinDegTwoMNAE3`,
  `Computability.polyTimeManyOneReducible_mnae3_to_minDegTwo`,
  `Computability.isNPHard_mnae3SATMinDegTwo_of_isNPHard`.
- **Section/retraction with `SimpleGraph.FinGraph`**:
  `Computability.computableInPolyTime_embedFinGraphToMNAE3`,
  `Computability.computableInPolyTime_retractMNAE3ToFinGraph`,
  `Computability.isNPHard_finGraph_of_mnae3_reducible`,
  `Computability.isNPHard_finGraph_of_minDegTwo_reducible`.
- **$\mathrm{NP}$ membership**: `Computability.mnae3SATLanguage_inNP`,
  `Computability.mnae3SATMinDegTwoLanguage_inNP`.

## References

* Dror Chawin, Ishay Haviv, *Improved Approximation Algorithms for Index Coding*,
  arXiv:2408.08382 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Encoding Transfer and Local Arithmetic Combinators -/

/-- Output-encoding transfer: if `g : α → List βΓ` is computable in polynomial time under `(ea, id)`
and agrees pointwise with `eb ∘ f`, then `f` is computable in polynomial time under `(ea, eb)`. -/
theorem ComputableInPolyTime.of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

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

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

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

/-! ### Section 2: Prefix-Free Unary Token Extraction on Bit-Strings -/

/-- Number of `false` delimiter bits strictly preceding index `p` in `L : List Bool`. -/
def falseBefore (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (fun q ↦ !(L.getD q false))).length

/-- Definitional unfolding of `Computability.falseBefore`. -/
lemma falseBefore_def (L : List Bool) (p : ℕ) :
    falseBefore L p = ((List.range p).filter (fun q ↦ !(L.getD q false))).length := rfl

/-- Value of the `r`-th `false`-terminated unary numeral (`1^k 0`) in `L : List Bool`
(counting `true` bits with exactly `r` preceding `false` bits; returns `0` if out of range). -/
def nthUnaryToken (L : List Bool) (r : ℕ) : ℕ :=
  ((List.range L.length).filter (fun p ↦ L.getD p false && decide (falseBefore L p = r))).length

/-- Definitional unfolding of `Computability.nthUnaryToken`. -/
lemma nthUnaryToken_def (L : List Bool) (r : ℕ) :
    nthUnaryToken L r =
      ((List.range L.length).filter
        (fun p ↦ L.getD p false && decide (falseBefore L p = r))).length := rfl

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma getD_encodeUnaryNat_append_lt (k : ℕ) (rest : List Bool) {q : ℕ} (hq : q < k) :
    (encodeUnaryNat k ++ rest).getD q false = true := by
  rw [encodeUnaryNat_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hq]), List.getElem?_replicate]
  simp [hq]

private lemma getD_encodeUnaryNat_append_eq (k : ℕ) (rest : List Bool) :
    (encodeUnaryNat k ++ rest).getD k false = false := by
  rw [encodeUnaryNat_def, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

private lemma getD_encodeUnaryNat_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    (encodeUnaryNat k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp [show k + 1 + q - (k + 1) = q by omega]

private lemma falseBefore_encodeUnaryNat_append_le (k : ℕ) (rest : List Bool) {p : ℕ}
    (hp : p ≤ k) : falseBefore (encodeUnaryNat k ++ rest) p = 0 := by
  rw [falseBefore_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have hqk : q < k := (List.mem_range.mp hq).trans_le hp
  rw [getD_encodeUnaryNat_append_lt k rest hqk]
  simp

private lemma falseBefore_encodeUnaryNat_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    falseBefore (encodeUnaryNat k ++ rest) (k + 1 + q) = falseBefore rest q + 1 := by
  rw [falseBefore_def, list_range_add (k + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have h1 : ((List.range k).filter fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length =
      0 := falseBefore_encodeUnaryNat_append_le k rest le_rfl
  have h2 : ([k].filter fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length = 1 := by
    rw [List.filter_cons, getD_encodeUnaryNat_append_eq]
    simp
  have h3 : (((List.range q).map (k + 1 + ·)).filter
      fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length = falseBefore rest q := by
    rw [List.filter_map, List.length_map, falseBefore_def]
    congr 1; refine List.filter_congr fun i _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [getD_encodeUnaryNat_append_add]
  omega

/-- Single-token reduction for `nthUnaryToken` on `encodeUnaryNat k ++ rest`. -/
theorem nthUnaryToken_encodeUnaryNat_append (k : ℕ) (rest : List Bool) (r : ℕ) :
    nthUnaryToken (encodeUnaryNat k ++ rest) r =
      match r with | 0 => k | r' + 1 => nthUnaryToken rest r' := by
  rw [nthUnaryToken_def, List.length_append, length_encodeUnaryNat, list_range_add (k + 1),
    List.range_succ, List.filter_append, List.filter_append, List.length_append,
    List.length_append]
  have hmid : ([k].filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
      decide (falseBefore (encodeUnaryNat k ++ rest) p = r)).length = 0 := by
    rw [List.filter_cons, getD_encodeUnaryNat_append_eq]
    simp
  cases r with
  | zero =>
    have hpre : ((List.range k).filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
        decide (falseBefore (encodeUnaryNat k ++ rest) p = 0)).length = k := by
      rw [List.filter_eq_self.mpr fun p hp ↦ ?_, List.length_range]
      have hpk : p < k := List.mem_range.mp hp
      rw [getD_encodeUnaryNat_append_lt k rest hpk,
        falseBefore_encodeUnaryNat_append_le k rest hpk.le]
      rfl
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (encodeUnaryNat k ++ rest).getD p false &&
          decide (falseBefore (encodeUnaryNat k ++ rest) p = 0)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      simp [falseBefore_encodeUnaryNat_append_add]
    dsimp only; omega
  | succ r' =>
    have hpre : ((List.range k).filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
        decide (falseBefore (encodeUnaryNat k ++ rest) p = r' + 1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      have hpk : p < k := List.mem_range.mp hp
      simp [falseBefore_encodeUnaryNat_append_le k rest hpk.le]
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (encodeUnaryNat k ++ rest).getD p false &&
          decide (falseBefore (encodeUnaryNat k ++ rest) p = r' + 1)).length =
        nthUnaryToken rest r' := by
      rw [List.filter_map, List.length_map, nthUnaryToken_def]
      congr 1; refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [getD_encodeUnaryNat_append_add, falseBefore_encodeUnaryNat_append_add]
      simp
    dsimp only; omega

/-- Exact recovery: `nthUnaryToken` extracts the `r`-th entry of `ts.flatMap encodeUnaryNat`. -/
@[simp, grind =] theorem nthUnaryToken_flatMap_encodeUnaryNat (ts : List ℕ) (r : ℕ) :
    nthUnaryToken (ts.flatMap encodeUnaryNat) r = ts.getD r 0 := by
  induction ts generalizing r with
  | nil => simp [nthUnaryToken]
  | cons k ts ih =>
    rw [List.flatMap_cons, nthUnaryToken_encodeUnaryNat_append]
    cases r with
    | zero => rfl
    | succ r' => exact ih r'

/-- `falseBefore` is computable in polynomial time. -/
theorem computableInPolyTime_falseBefore :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ falseBefore p.1 p.2) :=
  psnd.count_lt (pgetD (pfst.comp pfst) psnd).not

/-- `nthUnaryToken` is computable in polynomial time. -/
theorem computableInPolyTime_nthUnaryToken :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hL : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hr : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hfb : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ falseBefore q.1.1 q.2) :=
    (hL.prodMk psnd).comp computableInPolyTime_falseBefore
  exact hbound.count_lt ((pgetD hL psnd).and (peq hfb hr))

/-- Encoding a unary natural number `k ↦ encodeUnaryNat k = 1^k 0` is in `ComputableInPolyTime`. -/
theorem computableInPolyTime_encodeUnaryNat :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeUnaryNat :=
  papp (((computableInPolyTime_id unaryUnit).prodMk (pconst true)).comp
    computableInPolyTime_list_replicate) (pconst [false])

/-! ### Section 3: Decoding `MNAE3SATInstance` from `encodeMNAE3` -/

private def mnae3Tokens (Φ : MNAE3SATInstance) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap fun c ↦ [c.1.val, c.2.1.val, c.2.2.val]

private lemma encodeMNAE3_eq_flatMap_tokens (Φ : MNAE3SATInstance) :
    encodeMNAE3 Φ = (mnae3Tokens Φ).flatMap encodeUnaryNat := by
  rw [encodeMNAE3_def, mnae3Tokens, List.flatMap_cons, List.flatMap_assoc]
  congr 1; exact List.flatMap_congr fun c _ ↦ by simp [List.append_assoc]

private lemma filterMap_false_encodeUnaryNat (k : ℕ) :
    (encodeUnaryNat k).filterMap (fun b ↦ if b then none else some ()) = [()] := by
  rw [encodeUnaryNat_def, List.filterMap_append]
  have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  simp [hrep]

private lemma filterMap_false_flatMap_encodeUnaryNat (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length := by
  induction ts with
  | nil => simp [unaryUnit_zero]
  | cons k ts ih =>
    rw [List.flatMap_cons, List.filterMap_append, filterMap_false_encodeUnaryNat, ih,
      List.length_cons, unaryUnit_succ, List.singleton_append]

private lemma flatMap_triple_getD {n : ℕ} (cs : List (MNAE3Clause n)) (j : ℕ) :
    (cs.flatMap fun c ↦ [c.1.val, c.2.1.val, c.2.2.val]).getD (3 * j) 0 =
      (cs[j]?.map fun c ↦ c.1.val).getD 0 ∧
    (cs.flatMap fun c ↦ [c.1.val, c.2.1.val, c.2.2.val]).getD (3 * j + 1) 0 =
      (cs[j]?.map fun c ↦ c.2.1.val).getD 0 ∧
    (cs.flatMap fun c ↦ [c.1.val, c.2.1.val, c.2.2.val]).getD (3 * j + 2) 0 =
      (cs[j]?.map fun c ↦ c.2.2.val).getD 0 := by
  induction cs generalizing j with
  | nil => simp
  | cons c cs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      rw [show 3 * (j + 1) = (3 * j) + 3 by omega,
        show 3 * j + 3 + 1 = (3 * j + 1) + 3 by omega,
        show 3 * j + 3 + 2 = (3 * j + 2) + 3 by omega]
      exact ih j

private lemma mnae3_encode_id :
    ComputableInPolyTime encodeMNAE3 (id : List Bool → List Bool) encodeMNAE3 :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Decoding `Φ.numVars` from `encodeMNAE3 Φ` is computable in polynomial time. -/
theorem computableInPolyTime_numVars_mnae3 :
    ComputableInPolyTime encodeMNAE3 unaryUnit (fun Φ ↦ Φ.numVars) :=
  ((mnae3_encode_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun Φ ↦ by
    dsimp only [Function.comp_apply]
    rw [encodeMNAE3_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]
    rfl

/-- Decoding clause count `Φ.clauses.length` from `encodeMNAE3 Φ` is computable in poly time. -/
theorem computableInPolyTime_numClauses_mnae3 :
    ComputableInPolyTime encodeMNAE3 unaryUnit (fun Φ ↦ Φ.clauses.length) := by
  have htok : ComputableInPolyTime encodeMNAE3 unaryUnit (fun Φ ↦ 1 + 3 * Φ.clauses.length) :=
    (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
      fun Φ ↦ by
        rw [encodeMNAE3_eq_flatMap_tokens, filterMap_false_flatMap_encodeUnaryNat]
        congr 1; simp [mnae3Tokens, List.length_flatMap, List.map_const', List.sum_replicate,
          Nat.add_comm, Nat.mul_comm]
  exact (pdiv (psub htok (pconst 1)) (pconst 3)).of_eq fun Φ ↦ by omega

private lemma computableInPolyTime_clauseToken (off : ℕ) :
    ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken (encodeMNAE3 p.1) (3 * p.2 + off)) :=
  ((pfst.comp mnae3_encode_id).prodMk
    (padd (pmul (pconst 3) psnd) (pconst off))).comp computableInPolyTime_nthUnaryToken

/-- Extracting the first variable index of clause `j` from `encodeMNAE3 Φ` (`0` if out of range). -/
theorem computableInPolyTime_clauseVar1_mnae3 :
    ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit) unaryUnit
      (fun p ↦ (p.1.clauses[p.2]?.map fun c ↦ c.1.val).getD 0) :=
  (computableInPolyTime_clauseToken 1).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [encodeMNAE3_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]
    exact (flatMap_triple_getD Φ.clauses j).1

/-- Extracting the 2nd variable index of clause `j` from `encodeMNAE3 Φ` (`0` if out of range). -/
theorem computableInPolyTime_clauseVar2_mnae3 :
    ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit) unaryUnit
      (fun p ↦ (p.1.clauses[p.2]?.map fun c ↦ c.2.1.val).getD 0) :=
  (computableInPolyTime_clauseToken 2).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [encodeMNAE3_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]
    exact (flatMap_triple_getD Φ.clauses j).2.1

/-- Extracting the third variable index of clause `j` from `encodeMNAE3 Φ` (`0` if out of range). -/
theorem computableInPolyTime_clauseVar3_mnae3 :
    ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit) unaryUnit
      (fun p ↦ (p.1.clauses[p.2]?.map fun c ↦ c.2.2.val).getD 0) :=
  (computableInPolyTime_clauseToken 3).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [encodeMNAE3_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]
    exact (flatMap_triple_getD Φ.clauses j).2.2

/-- Extracting the triple of variable indices of clause `j` from `encodeMNAE3 Φ`
(`(0, 0, 0)` if `j` is out of range). -/
theorem computableInPolyTime_clauseTriple_mnae3 :
    ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit)
      (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))
      (fun p ↦ ((p.1.clauses[p.2]?.map fun c ↦ c.1.val).getD 0,
        (p.1.clauses[p.2]?.map fun c ↦ c.2.1.val).getD 0,
        (p.1.clauses[p.2]?.map fun c ↦ c.2.2.val).getD 0)) :=
  computableInPolyTime_clauseVar1_mnae3.prodMk
    (computableInPolyTime_clauseVar2_mnae3.prodMk computableInPolyTime_clauseVar3_mnae3)

/-- Detecting whether `Φ` contains a degenerate all-equal clause `(a, a, a)` is in poly time. -/
theorem computableInPolyTime_hasAllEqualClause :
    ComputableInPolyTime encodeMNAE3 encodeBool (fun Φ ↦ Φ.hasAllEqualClause) := by
  have hP := (peq computableInPolyTime_clauseVar1_mnae3 computableInPolyTime_clauseVar2_mnae3).and
    (peq computableInPolyTime_clauseVar2_mnae3 computableInPolyTime_clauseVar3_mnae3)
  refine (computableInPolyTime_numClauses_mnae3.exists_lt hP).of_eq fun Φ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    MNAE3SATInstance.hasAllEqualClause_eq_true_iff]
  constructor
  · rintro ⟨j, hj, h12, h23⟩
    have hget : Φ.clauses[j]? = some (Φ.clauses[j]'hj) := List.getElem?_eq_getElem hj
    simp only [hget, Option.map_some, Option.getD_some] at h12 h23
    exact ⟨Φ.clauses[j]'hj, List.getElem_mem hj, Fin.ext h12, Fin.ext h23⟩
  · rintro ⟨c, hc, h12, h23⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    refine ⟨j, hj, ?_⟩
    simp [List.getElem?_eq_getElem hj, h12, h23]

private lemma length_filter_eq_count_range {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length =
      ((List.range L.length).filter fun j ↦ (L[j]?.map p).getD false).length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    have hr : List.range (xs.length + 1) = 0 :: (List.range xs.length).map (1 + ·) := by
      rw [Nat.add_comm]; simpa using list_range_add 1 xs.length
    rw [List.length_cons, hr, List.filter_cons, List.filter_cons]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.filter_map]
    have hcongr : (List.range xs.length).filter (fun j ↦ ((a :: xs)[1 + j]?.map p).getD false) =
        (List.range xs.length).filter (fun j ↦ (xs[j]?.map p).getD false) :=
      List.filter_congr fun j _ ↦ by
        rw [show 1 + j = j + 1 by omega, List.getElem?_cons_succ]
    cases hp : p a <;> simp [Function.comp_def, hcongr, ih]

/-- Computing variable degree (number of clauses containing variable `v : ℕ`) is in poly time. -/
theorem computableInPolyTime_varDegree_mnae3 :
    ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit) unaryUnit
      (fun p ↦ (p.1.clauses.filter
        fun c ↦ decide (p.2 = c.1.val ∨ p.2 = c.2.1.val ∨ p.2 = c.2.2.val)).length) := by
  let enc := encodeProdList encodeMNAE3 unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p : MNAE3SATInstance × ℕ ↦ p.1.clauses.length) :=
    pfst.comp computableInPolyTime_numClauses_mnae3
  have hv : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (MNAE3SATInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hΦj : ComputableInPolyTime (encodeProdList enc unaryUnit)
      (encodeProdList encodeMNAE3 unaryUnit)
      (fun q : (MNAE3SATInstance × ℕ) × ℕ ↦ (q.1.1, q.2)) :=
    (pfst.comp pfst).prodMk psnd
  have h1 := hΦj.comp computableInPolyTime_clauseVar1_mnae3
  have h2 := hΦj.comp computableInPolyTime_clauseVar2_mnae3
  have h3 := hΦj.comp computableInPolyTime_clauseVar3_mnae3
  have hP := ((peq hv h1).or (peq hv h2)).or (peq hv h3)
  refine (hbound.count_lt hP).of_eq fun ⟨Φ, v⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  have heq : ∀ j ∈ List.range Φ.clauses.length,
      (decide (v = (Φ.clauses[j]?.map fun c ↦ c.1.val).getD 0) ||
       decide (v = (Φ.clauses[j]?.map fun c ↦ c.2.1.val).getD 0) ||
       decide (v = (Φ.clauses[j]?.map fun c ↦ c.2.2.val).getD 0)) =
      (Φ.clauses[j]?.map fun c ↦
        decide (v = c.1.val ∨ v = c.2.1.val ∨ v = c.2.2.val)).getD false := by
    intro j hj; have hjl := List.mem_range.mp hj
    simp only [List.getElem?_eq_getElem hjl, Option.map_some, Option.getD_some]
    apply Bool.eq_iff_iff.mpr; simp [or_assoc]
  rw [List.filter_congr heq]
  exact (length_filter_eq_count_range Φ.clauses _).symm

/-- Deciding `Φ.IsSimpleMinDegTwo` is computable in polynomial time. -/
theorem computableInPolyTime_isSimpleMinDegTwo :
    ComputableInPolyTime encodeMNAE3 encodeBool (fun Φ ↦ decide Φ.IsSimpleMinDegTwo) := by
  have h1 := ple (pconst 3) computableInPolyTime_numVars_mnae3
  have h2 := plt (pconst 0) computableInPolyTime_numClauses_mnae3
  have hdistP :=
    ((peq computableInPolyTime_clauseVar1_mnae3 computableInPolyTime_clauseVar2_mnae3).not.and
      (peq computableInPolyTime_clauseVar2_mnae3 computableInPolyTime_clauseVar3_mnae3).not).and
      (peq computableInPolyTime_clauseVar1_mnae3 computableInPolyTime_clauseVar3_mnae3).not
  have h3 := computableInPolyTime_numClauses_mnae3.forall_lt hdistP
  have hdegP := ple (pconst 2) computableInPolyTime_varDegree_mnae3
  have h4 := computableInPolyTime_numVars_mnae3.forall_lt hdegP
  refine (((h1.and h2).and h3).and h4).of_eq fun Φ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_false_iff_not, MNAE3SATInstance.isSimpleMinDegTwo_iff]
  constructor
  · rintro ⟨⟨⟨hn3, hm0⟩, hdist⟩, hdeg⟩
    refine ⟨hn3, fun hnil ↦ by simp [hnil] at hm0, fun c hc ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have h := hdist j hj
      simp only [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at h
      exact ⟨fun he ↦ h.1.1 (congrArg Fin.val he), fun he ↦ h.1.2 (congrArg Fin.val he),
        fun he ↦ h.2 (congrArg Fin.val he)⟩
    · have h := hdeg v.val v.isLt
      rw [MNAE3SATInstance.varDegree_def]
      convert h using 2
  · rintro ⟨hn3, hne, hdist, hdeg⟩
    refine ⟨⟨⟨hn3, List.length_pos_of_ne_nil hne⟩, fun j hj ↦ ?_⟩, fun v hv ↦ ?_⟩
    · have h := hdist (Φ.clauses[j]'hj) (List.getElem_mem hj)
      simp only [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
        MNAE3Clause.isDistinct_iff, ne_eq, Fin.ext_iff] at h ⊢
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · have h := hdeg ⟨v, hv⟩
      rw [MNAE3SATInstance.varDegree_def] at h
      convert h using 2

/-! ### Section 4: Polynomial-Time Preprocessing Reduction `reduceToMinDegTwoMNAE3` -/

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private def encTriple (a b c : ℕ) : List Bool :=
  encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c

private lemma pencTriple {α αΓ : Type} {ea : α → List αΓ} {a b c : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit a) (hb : ComputableInPolyTime ea unaryUnit b)
    (hc : ComputableInPolyTime ea unaryUnit c) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encTriple (a x) (b x) (c x)) :=
  papp (papp (ha.comp computableInPolyTime_encodeUnaryNat)
    (hb.comp computableInPolyTime_encodeUnaryNat)) (hc.comp computableInPolyTime_encodeUnaryNat)

private lemma encodeMNAE3_reduceGeneralMNAE3 (Φ : MNAE3SATInstance) :
    encodeMNAE3 (reduceGeneralMNAE3 Φ) =
      encodeUnaryNat (4 * Φ.numVars + 3 * Φ.clauses.length) ++
        (((List.finRange Φ.clauses.length).flatMap fun j ↦
            reduceClauseGadget Φ.numVars Φ.clauses.length j (Φ.clauses[j.val]'j.isLt)) ++
          ((List.finRange Φ.numVars).flatMap
            (reduceDegreeBooster Φ.numVars Φ.clauses.length))).flatMap
          fun c ↦ encTriple c.1.val c.2.1.val c.2.2.val := rfl

private lemma reduceClauseGadget_eq_pos {n m : ℕ} {j : Fin m} {c : MNAE3Clause n}
    (hd : c.IsDistinct) :
    reduceClauseGadget n m j c =
      let x : Fin (4 * n + 3 * m) := ⟨n + 3 * j.val, by omega⟩
      let y : Fin (4 * n + 3 * m) := ⟨n + 3 * j.val + 1, by omega⟩
      let z : Fin (4 * n + 3 * m) := ⟨n + 3 * j.val + 2, by omega⟩
      [(⟨c.1.val, by omega⟩, ⟨c.2.1.val, by omega⟩, ⟨c.2.2.val, by omega⟩),
        (x, y, z), (x, y, z), (x, y, z)] := ite_eq_left hd

private lemma reduceClauseGadget_eq_neg {n m : ℕ} {j : Fin m} {c : MNAE3Clause n}
    (hd : ¬c.IsDistinct) :
    reduceClauseGadget n m j c =
      let lift : Fin n → Fin (4 * n + 3 * m) := fun v ↦ ⟨v.val, by omega⟩
      let x : Fin (4 * n + 3 * m) := ⟨n + 3 * j.val, by omega⟩
      let y : Fin (4 * n + 3 * m) := ⟨n + 3 * j.val + 1, by omega⟩
      let z : Fin (4 * n + 3 * m) := ⟨n + 3 * j.val + 2, by omega⟩
      let w := if c.1 = c.2.1 then lift c.2.2 else lift c.2.1
      [(lift c.1, w, x), (lift c.1, w, y), (lift c.1, w, z), (x, y, z)] := ite_eq_right hd

private lemma reduceDegreeBooster_eq (n m : ℕ) (i : Fin n) :
    reduceDegreeBooster n m i =
      let p : Fin (4 * n + 3 * m) := ⟨n + 3 * m + 3 * i.val, by omega⟩
      let q : Fin (4 * n + 3 * m) := ⟨n + 3 * m + 3 * i.val + 1, by omega⟩
      let r : Fin (4 * n + 3 * m) := ⟨n + 3 * m + 3 * i.val + 2, by omega⟩
      [(⟨i.val, by omega⟩, p, q), (⟨i.val, by omega⟩, q, r), (p, q, r)] := rfl

/-- The preprocessing reduction `reduceToMinDegTwoMNAE3` is computable in polynomial time. -/
theorem computableInPolyTime_reduceToMinDegTwoMNAE3 :
    ComputableInPolyTime encodeMNAE3 encodeMNAE3 reduceToMinDegTwoMNAE3 := by
  have hgen : ComputableInPolyTime encodeMNAE3 encodeMNAE3 reduceGeneralMNAE3 := by
    let encPair := encodeProdList encodeMNAE3 unaryUnit
    have hnP : ComputableInPolyTime encPair unaryUnit
        (fun p : MNAE3SATInstance × ℕ ↦ p.1.numVars) :=
      pfst.comp computableInPolyTime_numVars_mnae3
    have hmP : ComputableInPolyTime encPair unaryUnit
        (fun p : MNAE3SATInstance × ℕ ↦ p.1.clauses.length) :=
      pfst.comp computableInPolyTime_numClauses_mnae3
    have hhdr := (padd (pmul (pconst 4) computableInPolyTime_numVars_mnae3)
      (pmul (pconst 3) computableInPolyTime_numClauses_mnae3)).comp
      computableInPolyTime_encodeUnaryNat
    have ha := computableInPolyTime_clauseVar1_mnae3
    have hb := computableInPolyTime_clauseVar2_mnae3
    have hc := computableInPolyTime_clauseVar3_mnae3
    have hx := padd hnP (pmul (pconst 3) psnd)
    have hy := padd hx (pconst 1)
    have hz := padd hx (pconst 2)
    have hxyz := pencTriple hx hy hz
    have hdist := ((peq ha hb).not.and (peq hb hc).not).and (peq ha hc).not
    have hw := ComputableInPolyTime.ite (peq ha hb) hc hb
    have hbranch1 := papp (papp (papp (pencTriple ha hb hc) hxyz) hxyz) hxyz
    have hbranch2 := papp (papp (papp (pencTriple ha hw hx) (pencTriple ha hw hy))
      (pencTriple ha hw hz)) hxyz
    have hpart1 := computableInPolyTime_numClauses_mnae3.build_flatMap_bool
      (ComputableInPolyTime.ite hdist hbranch1 hbranch2)
    have hp := padd (padd hnP (pmul (pconst 3) hmP)) (pmul (pconst 3) psnd)
    have hq := padd hp (pconst 1)
    have hr := padd hp (pconst 2)
    have hpart2 := computableInPolyTime_numVars_mnae3.build_flatMap_bool
      (papp (papp (pencTriple psnd hp hq) (pencTriple psnd hq hr)) (pencTriple hp hq hr))
    refine (papp (papp hhdr hpart1) hpart2).of_encode_eq fun Φ ↦ ?_
    rw [encodeMNAE3_reduceGeneralMNAE3, List.flatMap_append, ← List.append_assoc]
    dsimp only [Function.comp_apply]
    congr 1
    · congr 1
      rw [List.flatMap_assoc]
      refine flatMap_finRange_eq_range Φ.clauses.length _ _ fun j ↦ ?_
      set c := Φ.clauses[j.val]'j.isLt
      have hget : Φ.clauses[j.val]? = some c := List.getElem?_eq_getElem j.isLt
      by_cases hd : c.IsDistinct
      · have hd' : (!(decide (c.1.val = c.2.1.val)) && !(decide (c.2.1.val = c.2.2.val)) &&
            !(decide (c.1.val = c.2.2.val))) = true := by
          simp only [MNAE3Clause.isDistinct_iff, ne_eq, Fin.ext_iff] at hd
          simp [hd.1, hd.2.1, hd.2.2]
        rw [reduceClauseGadget_eq_pos hd]
        simp only [hget, Option.map_some, Option.getD_some, hd', ↓reduceIte,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      · have hd' : (!(decide (c.1.val = c.2.1.val)) && !(decide (c.2.1.val = c.2.2.val)) &&
            !(decide (c.1.val = c.2.2.val))) = false := by
          apply Bool.eq_false_iff.mpr; intro ht
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
          exact hd ⟨fun h ↦ ht.1.1 (congrArg Fin.val h), fun h ↦ ht.1.2 (congrArg Fin.val h),
            fun h ↦ ht.2 (congrArg Fin.val h)⟩
        rw [reduceClauseGadget_eq_neg hd]
        simp only [hget, Option.map_some, Option.getD_some, hd', Bool.false_eq_true, ↓reduceIte]
        by_cases h12 : c.1 = c.2.1
        · simp [h12, List.append_assoc]
        · have h12v : c.1.val ≠ c.2.1.val := Fin.val_ne_of_ne h12
          simp [h12, h12v, List.append_assoc]
    · rw [List.flatMap_assoc]
      refine flatMap_finRange_eq_range Φ.numVars _ _ fun i ↦ ?_
      rw [reduceDegreeBooster_eq]; simp [List.append_assoc]
  have hempty : ComputableInPolyTime encodeMNAE3 encodeBool (fun Φ ↦ Φ.clauses.isEmpty) :=
    (peq computableInPolyTime_numClauses_mnae3 (pconst 0)).of_eq fun Φ ↦ by
      cases Φ.clauses <;> rfl
  exact (ComputableInPolyTime.ite computableInPolyTime_hasAllEqualClause (pconst fanoPlaneInstance)
    (ComputableInPolyTime.ite hempty (pconst trivSatInstance) hgen)).of_eq fun Φ ↦ by
    rw [reduceToMinDegTwoMNAE3_def]

/-- `mnae3SATLanguage` is polynomial-time many-one reducible to `mnae3SATMinDegTwoLanguage`. -/
theorem polyTimeManyOneReducible_mnae3_to_minDegTwo :
    PolyTimeManyOneReducible encodeMNAE3 encodeMNAE3 mnae3SATLanguage mnae3SATMinDegTwoLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨reduceToMinDegTwoMNAE3, computableInPolyTime_reduceToMinDegTwoMNAE3,
      fun Φ ↦ (mem_mnae3SATMinDegTwoLanguage_reduceToMinDegTwoMNAE3_iff Φ).symm⟩

/-- Upward transfer of $\mathrm{NP}$-hardness from general `mnae3SATLanguage` to
`mnae3SATMinDegTwoLanguage`. -/
theorem isNPHard_mnae3SATMinDegTwo_of_isNPHard
    (hHard : IsNPHard encodeMNAE3 mnae3SATLanguage) :
    IsNPHard encodeMNAE3 mnae3SATMinDegTwoLanguage :=
  hHard.of_manyOneReducible polyTimeManyOneReducible_mnae3_to_minDegTwo

/-! ### Section 5: Section/Retraction with `SimpleGraph.FinGraph` and Cross-Encoding Transfer -/

/-- The canonical embedding `embedFinGraphToMNAE3` is computable in polynomial time. -/
theorem computableInPolyTime_embedFinGraphToMNAE3 :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeMNAE3 embedFinGraphToMNAE3 := by
  have hbits : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hlen := computableInPolyTime_length SimpleGraph.encodeFinGraph
  have hn : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
    (hlen.comp computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hhdr := (padd hn (pconst 2)).comp computableInPolyTime_encodeUnaryNat
  have hchunk := ComputableInPolyTime.ite (pgetD (pfst.comp hbits) psnd)
    (pconst (eb := (id : List Bool → List Bool)) [false, false, true, false])
    (pconst (eb := (id : List Bool → List Bool)) [false, false, false])
  have hbody := hlen.build_flatMap_bool hchunk
  refine (papp hhdr hbody).of_encode_eq fun I ↦ ?_
  rw [encodeMNAE3_embedFinGraphToMNAE3]; congr 1
  have hL : SimpleGraph.encodeFinGraph I =
      (List.range (SimpleGraph.encodeFinGraph I).length).map
        fun k ↦ (SimpleGraph.encodeFinGraph I).getD k false :=
    List.ext_getElem (by simp) fun k hk _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  conv_lhs => rw [hL]
  rw [List.flatMap_map]
  rfl

/-- The canonical retraction `retractMNAE3ToFinGraph` is computable in polynomial time. -/
theorem computableInPolyTime_retractMNAE3ToFinGraph :
    ComputableInPolyTime encodeMNAE3 SimpleGraph.encodeFinGraph retractMNAE3ToFinGraph := by
  have hn : ComputableInPolyTime encodeMNAE3 unaryUnit (fun Φ ↦ Φ.numVars - 2) :=
    psub computableInPolyTime_numVars_mnae3 (pconst 2)
  have hcond := (ple (pconst 2) computableInPolyTime_numVars_mnae3).and
    (peq computableInPolyTime_numClauses_mnae3 (pmul hn hn))
  let enc1 := encodeProdList encodeMNAE3 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hΦ2 : ComputableInPolyTime enc2 encodeMNAE3 (fun q : (MNAE3SATInstance × ℕ) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun q : (MNAE3SATInstance × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit (fun q : (MNAE3SATInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (MNAE3SATInstance × ℕ) × ℕ ↦ q.1.1.numVars - 2) := hΦ2.comp hn
  have hbij := peq ((hΦ2.prodMk (padd (pmul hi2 hn2) hj2)).comp
    computableInPolyTime_clauseVar3_mnae3) (pconst 1)
  have hbji := peq ((hΦ2.prodMk (padd (pmul hj2 hn2) hi2)).comp
    computableInPolyTime_clauseVar3_mnae3) (pconst 1)
  have hentry := ((peq hi2 hj2).not.and hbij).and hbji
  have hrow := (pfst.comp hn).build_bool_list hentry
  have hmat := hn.build_flatMap_bool hrow
  refine (ComputableInPolyTime.ite hcond hmat (pconst [])).of_encode_eq fun Φ ↦ ?_
  rw [encodeFinGraph_retractMNAE3ToFinGraph]
  by_cases hc : 2 ≤ Φ.numVars ∧ Φ.clauses.length = (Φ.numVars - 2) * (Φ.numVars - 2)
  · have hct : (decide (2 ≤ Φ.numVars) &&
        decide (Φ.clauses.length = (Φ.numVars - 2) * (Φ.numVars - 2))) = true := by
      simp [hc.1, hc.2]
    rw [ite_eq_left hc, ite_eq_left hct]
    refine flatMap_finRange_eq_range (Φ.numVars - 2) _ _ fun i ↦ ?_
    refine map_finRange_eq_range (Φ.numVars - 2) _ _ fun j ↦ ?_
    have hbound {a b n : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n :=
      calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
        _ = (a + 1) * n := by rw [Nat.succ_mul]
        _ ≤ n * n := Nat.mul_le_mul_right n ha
    have hij : i.val * (Φ.numVars - 2) + j.val < Φ.clauses.length := by
      rw [hc.2]; exact hbound i.isLt j.isLt
    have hji : j.val * (Φ.numVars - 2) + i.val < Φ.clauses.length := by
      rw [hc.2]; exact hbound j.isLt i.isLt
    have hget_ij : (Φ.clauses.map fun c ↦ decide (c.2.2.val = 1)).getD
        (i.val * (Φ.numVars - 2) + j.val) false =
        decide ((Φ.clauses[i.val * (Φ.numVars - 2) + j.val]?.map fun c ↦ c.2.2.val).getD 0 =
            1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hij]; rfl
    have hget_ji : (Φ.clauses.map fun c ↦ decide (c.2.2.val = 1)).getD
        (j.val * (Φ.numVars - 2) + i.val) false =
        decide ((Φ.clauses[j.val * (Φ.numVars - 2) + i.val]?.map fun c ↦ c.2.2.val).getD 0 =
            1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hji]; rfl
    rw [hget_ij, hget_ji]
    congr 2
  · have hcf : (decide (2 ≤ Φ.numVars) &&
        decide (Φ.clauses.length = (Φ.numVars - 2) * (Φ.numVars - 2))) = false := by
      apply Bool.eq_false_iff.mpr; intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact hc ht
    simp only [hc, ↓reduceIte, hcf, Bool.false_eq_true]

/-- Cross-encoding $\mathrm{NP}$-hardness transfer from `mnae3SATLanguage` (under `encodeMNAE3`)
to any graph property `𝒢 : Set SimpleGraph.FinGraph` (under `SimpleGraph.encodeFinGraph`). -/
theorem isNPHard_finGraph_of_mnae3_reducible {𝒢 : Set SimpleGraph.FinGraph}
    (hHard : IsNPHard encodeMNAE3 mnae3SATLanguage)
    (hRed : PolyTimeManyOneReducible encodeMNAE3 SimpleGraph.encodeFinGraph
      mnae3SATLanguage 𝒢) :
    IsNPHard SimpleGraph.encodeFinGraph 𝒢 :=
  hHard.of_retract_manyOneReducible hRed embedFinGraphToMNAE3 retractMNAE3ToFinGraph
    computableInPolyTime_embedFinGraphToMNAE3 computableInPolyTime_retractMNAE3ToFinGraph
    retractMNAE3ToFinGraph_embedFinGraphToMNAE3

/-- Cross-encoding $\mathrm{NP}$-hardness transfer from `mnae3SATLanguage` via a reduction out of
`mnae3SATMinDegTwoLanguage` into `𝒢 : Set SimpleGraph.FinGraph`. -/
theorem isNPHard_finGraph_of_minDegTwo_reducible {𝒢 : Set SimpleGraph.FinGraph}
    (hHard : IsNPHard encodeMNAE3 mnae3SATLanguage)
    (hRed : PolyTimeManyOneReducible encodeMNAE3 SimpleGraph.encodeFinGraph
      mnae3SATMinDegTwoLanguage 𝒢) :
    IsNPHard SimpleGraph.encodeFinGraph 𝒢 :=
  isNPHard_finGraph_of_mnae3_reducible hHard
    (polyTimeManyOneReducible_mnae3_to_minDegTwo.trans hRed)

/-! ### Section 6: $\mathrm{NP}$ Membership of `mnae3SATLanguage` and `mnae3SATMinDegTwoLanguage` -/

/-- `mnae3SATLanguage` belongs to `InNP encodeMNAE3`. -/
theorem mnae3SATLanguage_inNP : InNP encodeMNAE3 mnae3SATLanguage := by
  let enc := encodeProdList encodeMNAE3 (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit
  have hΦj : ComputableInPolyTime encJ (encodeProdList encodeMNAE3 unaryUnit)
      (fun q : (MNAE3SATInstance × List Bool) × ℕ ↦ (q.1.1, q.2)) :=
    (pfst.comp pfst).prodMk psnd
  have hw : ComputableInPolyTime encJ (id : List Bool → List Bool)
      (fun q : (MNAE3SATInstance × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hb1 := pgetD hw (hΦj.comp computableInPolyTime_clauseVar1_mnae3)
  have hb2 := pgetD hw (hΦj.comp computableInPolyTime_clauseVar2_mnae3)
  have hb3 := pgetD hw (hΦj.comp computableInPolyTime_clauseVar3_mnae3)
  have hsat := ((hb1.beq_bool hb2).and (hb2.beq_bool hb3)).not
  have hV := (pfst.comp computableInPolyTime_numClauses_mnae3).forall_lt hsat
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun Φ ↦ ?_⟩
  simp only [mem_mnae3SATLanguage_iff, MNAE3SATInstance.isFeasible_iff, Polynomial.eval_X,
    List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, Function.comp_apply]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨(List.finRange Φ.numVars).map τ, ?_, fun j hj ↦ ?_⟩
    · simp only [List.length_map, List.length_finRange]
      have := le_length_encodeMNAE3 Φ; omega
    · have hget : ∀ v : Fin Φ.numVars, ((List.finRange Φ.numVars).map τ).getD v.val false =
        τ v := by
        intro v; rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        simp
      have hcj := hτ (Φ.clauses[j]'hj) (List.getElem_mem hj)
      simp only [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, hget,
        MNAE3Clause.satisfies_iff] at hcj ⊢
      by_cases h12 : τ (Φ.clauses[j]'hj).1 = τ (Φ.clauses[j]'hj).2.1
      · exact Or.inr fun h23 ↦ hcj ⟨h12, h23⟩
      · exact Or.inl h12
  · rintro ⟨w, _, hw⟩
    refine ⟨fun v ↦ w.getD v.val false, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have h := hw j hj
    simp only [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at h
    intro ⟨h12, h23⟩
    rcases h with h | h <;> exact h (by assumption)

/-- `mnae3SATMinDegTwoLanguage` belongs to `InNP encodeMNAE3`. -/
theorem mnae3SATMinDegTwoLanguage_inNP : InNP encodeMNAE3 mnae3SATMinDegTwoLanguage := by
  have hP : InP encodeMNAE3 {Φ : MNAE3SATInstance | Φ.IsSimpleMinDegTwo} := by
    have := InP.of_bool_computableInPolyTime _ computableInPolyTime_isSimpleMinDegTwo
    convert this using 1; ext Φ; simp
  have hinter := mnae3SATLanguage_inNP.inter_inP hP
  convert hinter using 1; ext Φ; simp [Set.mem_inter_iff, and_comm]

end Computability
