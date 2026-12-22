module

public import PaperLib.Computability.Complexity.PvsNP
public import PaperLib.Computability.Complexity.OneWayFunctions.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Selman's Characterization and Average-to-Worst-Case One-Way Function Transfer

Formalizes prefix-free binary string pairing (`PaperLib.Computability.pairBit`) with
polynomial-time encoding and decoding (`PaperLib.Computability.splitPairIdx`,
`PaperLib.Computability.isValidPair`, `PaperLib.Computability.fstPair`,
`PaperLib.Computability.sndPair`), bounded prefix-search inversion in $\mathrm{NP}$
(`PaperLib.Computability.prefixPreimageLang`,
`PaperLib.Computability.exists_polyTime_preimage_solver`), Selman's equivalence between the
existence of honest worst-case one-way functions and $\mathrm{P} \neq \mathrm{NP}$
(`PaperLib.Computability.selman_exists_worstCaseOneWay_iff_not_pEqNP`), and the unconditional
length-padding transfer showing that any average-case one-way function yields an honest worst-case
one-way function (`PaperLib.Computability.IsAverageCaseOneWay.exists_worstCaseOneWay`).

## Main definitions

- `PaperLib.Computability.pairBit`, `PaperLib.Computability.splitPairIdx`,
  `PaperLib.Computability.isValidPair`, `PaperLib.Computability.fstPair`,
  `PaperLib.Computability.sndPair`: prefix-free binary string pairing and polynomial-time decoding.
- `PaperLib.Computability.prefixPreimageLang`: bounded prefix-search preimage language in
  $\mathrm{NP}$.

## Main results

- `PaperLib.Computability.pairBit_injective`, `PaperLib.Computability.computableInPolyTime_pairBit`,
  `PaperLib.Computability.computableInPolyTime_splitPairIdx`,
  `PaperLib.Computability.computableInPolyTime_isValidPair`,
  `PaperLib.Computability.computableInPolyTime_fstPair`,
  `PaperLib.Computability.computableInPolyTime_sndPair`,
  `PaperLib.Computability.pairBit_fstPair_sndPair_of_isValidPair`: polynomial-time prefix-free
  pairing and exact round-trip decoding.
- `PaperLib.Computability.inNP_prefixPreimageLang`,
  `PaperLib.Computability.exists_polyTime_preimage_solver`: $\mathrm{NP}$ membership of bounded
  prefix-preimage search and polynomial-time preimage inversion under `PEqNP`.
- `PaperLib.Computability.IsLengthWorstCaseOneWay.not_pEqNP`,
  `PaperLib.Computability.IsWorstCaseOneWay.not_pEqNP`,
  `PaperLib.Computability.IsAverageCaseOneWay.not_pEqNP`,
  `PaperLib.Computability.selman_worstCaseOneWay_of_not_pEqNP`,
  `PaperLib.Computability.selman_exists_worstCaseOneWay_iff_not_pEqNP`: Selman's equivalence
  between worst-case one-way functions and $\mathrm{P} \neq \mathrm{NP}$.
- `PaperLib.Computability.IsAverageCaseOneWay.pairBit_unaryOneString`,
  `PaperLib.Computability.IsAverageCaseOneWay.exists_worstCaseOneWay`: length-padding transfer from
  average-case to honest worst-case one-way functions.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN `978-0-521-42426-4`.
- L. A. Levin, "One way functions and pseudorandom generators," *Combinatorica* **7** (1987),
  357–363, DOI `10.1007/bf02579323`.
- L. A. Levin, "The Tale of One-Way Functions," *Probl. Inf. Transm.* **39** (2003), 92–103,
  DOI `10.1023/a:1023634616182`.
- A. L. Selman, "A survey of one-way functions in complexity theory," *Math. Systems Theory* **25**
  (1992), 203–221.
* Mandar Juvekar, David E. Narváez, Melissa Welsh, *On Arroyo-Figueroa's Proof that $\mathrm{P}
  \neq \mathrm{NP}$*, arXiv:2103.15246 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability

open _root_.Computability PaperLib.Computability.Complexity

/-! ### Local Polynomial-Time Combinator Helpers -/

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

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

private def listBoolEq (u v : List Bool) : Bool :=
  decide (u.length = v.length) &&
    (List.range u.length).all fun i ↦ u.getD i false == v.getD i false

private lemma listBoolEq_eq_true_iff (u v : List Bool) :
    listBoolEq u v = true ↔ u = v := by
  simp only [listBoolEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hget⟩
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    have hi := hget i hi₁
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hi₂] using hi
  · rintro rfl
    exact ⟨rfl, fun _ _ ↦ rfl⟩

private lemma computableInPolyTime_listBoolEq :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) encodeBool
      (fun p ↦ listBoolEq p.1 p.2) := by
  let idB := (id : List Bool → List Bool)
  have hlen1 : ComputableInPolyTime (encodeProdList idB idB) unaryUnit (fun p ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length idB)
  have hlen2 : ComputableInPolyTime (encodeProdList idB idB) unaryUnit (fun p ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length idB)
  have hbody : ComputableInPolyTime
      (encodeProdList (encodeProdList idB idB) unaryUnit) encodeBool
      (fun q : (List Bool × List Bool) × ℕ ↦
        q.1.1.getD q.2 false == q.1.2.getD q.2 false) :=
    (pgetD (pfst.comp pfst) psnd).beq_bool (pgetD (pfst.comp psnd) psnd)
  exact (peq hlen1 hlen2).and (hlen1.forall_lt hbody)

private def isPrefixBool (u x : List Bool) : Bool :=
  decide (u.length ≤ x.length) &&
    (List.range u.length).all fun i ↦ u.getD i false == x.getD i false

private lemma isPrefixBool_eq_true_iff (u x : List Bool) :
    isPrefixBool u x = true ↔ u <+: x := by
  simp only [isPrefixBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hget⟩
    refine ⟨x.drop u.length, List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_⟩
    by_cases hiu : i < u.length
    · rw [List.getElem_append_left hiu]
      have hi := hget i hiu
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiu,
        List.getElem?_eq_getElem hi₂] using hi
    · rw [List.getElem_append_right (Nat.le_of_not_lt hiu), List.getElem_drop]
      congr 1; omega
  · rintro ⟨t, rfl⟩
    refine ⟨by simp, fun i hi ↦ ?_⟩
    have hi2 : i < (u ++ t).length := by simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi2, Option.getD_some, List.getElem_append_left hi]

private lemma computableInPolyTime_isPrefixBool :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) encodeBool
      (fun p ↦ isPrefixBool p.1 p.2) := by
  let idB := (id : List Bool → List Bool)
  have hlen1 : ComputableInPolyTime (encodeProdList idB idB) unaryUnit (fun p ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length idB)
  have hlen2 : ComputableInPolyTime (encodeProdList idB idB) unaryUnit (fun p ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length idB)
  have hbody : ComputableInPolyTime
      (encodeProdList (encodeProdList idB idB) unaryUnit) encodeBool
      (fun q : (List Bool × List Bool) × ℕ ↦
        q.1.1.getD q.2 false == q.1.2.getD q.2 false) :=
    (pgetD (pfst.comp pfst) psnd).beq_bool (pgetD (pfst.comp psnd) psnd)
  exact (ple hlen1 hlen2).and (hlen1.forall_lt hbody)

/-! ### Section 1: Prefix-Free Binary String Pairing and Decoding -/

/-- Prefix-free binary string pairing $\langle x, w \rangle$: replaces each bit `b` of `x` with
`[true, b]`, followed by the delimiter `[false]` and the suffix `w`. -/
def pairBit (x w : List Bool) : List Bool :=
  x.flatMap (fun b ↦ [true, b]) ++ [false] ++ w

/-- Definitional unfolding of `PaperLib.Computability.pairBit`. -/
lemma pairBit_def (x w : List Bool) :
    pairBit x w = x.flatMap (fun b ↦ [true, b]) ++ [false] ++ w := by rfl

/-- `pairBit [] w` prepends `false` to `w`. -/
@[simp, grind =]
lemma pairBit_nil_left (w : List Bool) : pairBit [] w = false :: w := by rfl

/-- `pairBit (b :: x) w` prepends `true` and `b` to `pairBit x w`. -/
@[simp, grind =]
lemma pairBit_cons_left (b : Bool) (x w : List Bool) :
    pairBit (b :: x) w = true :: b :: pairBit x w := by rfl

/-- The length of `pairBit x w` equals `2 * x.length + 1 + w.length`. -/
@[simp, grind =]
theorem length_pairBit (x w : List Bool) :
    (pairBit x w).length = 2 * x.length + 1 + w.length := by
  induction x with
  | nil => simp; omega
  | cons b x ih => simp only [pairBit_cons_left, List.length_cons, ih]; omega

/-- `PaperLib.Computability.pairBit` is injective on pairs `(x, w) : List Bool × List Bool`. -/
theorem pairBit_injective {x₁ w₁ x₂ w₂ : List Bool}
    (h : pairBit x₁ w₁ = pairBit x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  induction x₁ generalizing x₂ with
  | nil =>
    cases x₂ with
    | nil => simpa using h
    | cons b₂ x₂ => simp at h
  | cons b₁ x₁ ih =>
    cases x₂ with
    | nil => simp at h
    | cons b₂ x₂ =>
      simp only [pairBit_cons_left, List.cons.injEq] at h
      rcases h with ⟨_, rfl, htail⟩
      rcases ih htail with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

/-- Equivalence characterization for equality of `pairBit` outputs. -/
@[simp, grind =]
lemma pairBit_eq_pairBit_iff (x₁ w₁ x₂ w₂ : List Bool) :
    pairBit x₁ w₁ = pairBit x₂ w₂ ↔ x₁ = x₂ ∧ w₁ = w₂ :=
  ⟨pairBit_injective, by rintro ⟨rfl, rfl⟩; rfl⟩

private lemma doubleBits_eq_flatMap (x : List Bool) :
    (List.range x.length).flatMap (fun i ↦ [true, x.getD i false]) =
      x.flatMap (fun b ↦ [true, b]) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]

/-- Prefix-free binary string pairing `(x, w) ↦ pairBit x w` is computable in polynomial time. -/
theorem computableInPolyTime_pairBit :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) id
      (fun p ↦ pairBit p.1 p.2) := by
  let idB := (id : List Bool → List Bool)
  have hchunk : ComputableInPolyTime (encodeProdList idB unaryUnit) idB
      (fun q : List Bool × ℕ ↦ [true, q.1.getD q.2 false]) :=
    ((pconst true).prodMk
      ((pgetD pfst psnd).comp computableInPolyTime_list_encodeBool_to_list)).comp
      computableInPolyTime_list_cons
  have hdouble : ComputableInPolyTime idB idB
      (fun x : List Bool ↦ x.flatMap (fun b ↦ [true, b])) :=
    ((computableInPolyTime_length idB).build_flatMap_bool hchunk).of_eq doubleBits_eq_flatMap
  exact (((pfst.comp hdouble).prodMk
    (((pconst false).prodMk psnd).comp computableInPolyTime_list_cons)).comp
    computableInPolyTime_list_append).of_eq fun ⟨x, w⟩ ↦ by
      simp [pairBit_def, List.append_assoc]

/-- Index of the first even position `2 * k < z.length` where `z[2 * k] = false` (or `z.length`
when no such index exists within range), computed as the count of prefixes whose even positions are
all `true`. -/
def splitPairIdx (z : List Bool) : ℕ :=
  ((List.range z.length).filter fun i ↦
    (List.range (i + 1)).all fun j ↦ decide (2 * j < z.length) && z.getD (2 * j) false).length

/-- Definitional unfolding of `PaperLib.Computability.splitPairIdx`. -/
lemma splitPairIdx_def (z : List Bool) :
    splitPairIdx z =
      ((List.range z.length).filter fun i ↦
        (List.range (i + 1)).all fun j ↦
          decide (2 * j < z.length) && z.getD (2 * j) false).length := by rfl

/-- Whether `z : List Bool` is a valid `pairBit`-encoded pair, i.e., `2 * splitPairIdx z <
z.length` and `z` has delimiter `false` at `2 * splitPairIdx z`. -/
def isValidPair (z : List Bool) : Bool :=
  decide (2 * splitPairIdx z < z.length) && !(z.getD (2 * splitPairIdx z) true)

/-- Definitional unfolding of `PaperLib.Computability.isValidPair`. -/
lemma isValidPair_def (z : List Bool) :
    isValidPair z =
      (decide (2 * splitPairIdx z < z.length) && !(z.getD (2 * splitPairIdx z) true)) := by rfl

/-- First decoded component of `z : List Bool` at odd indices `2 * i + 1` before
`splitPairIdx z`. -/
def fstPair (z : List Bool) : List Bool :=
  (List.range (splitPairIdx z)).map fun i ↦ z.getD (2 * i + 1) false

/-- Definitional unfolding of `PaperLib.Computability.fstPair`. -/
lemma fstPair_def (z : List Bool) :
    fstPair z = (List.range (splitPairIdx z)).map fun i ↦ z.getD (2 * i + 1) false := by rfl

/-- Second decoded component of `z : List Bool` after the delimiter at `2 * splitPairIdx z`. -/
def sndPair (z : List Bool) : List Bool :=
  (List.range (z.length - (2 * splitPairIdx z + 1))).map fun j ↦
    z.getD (2 * splitPairIdx z + 1 + j) false

/-- Definitional unfolding of `PaperLib.Computability.sndPair`. -/
lemma sndPair_def (z : List Bool) :
    sndPair z =
      (List.range (z.length - (2 * splitPairIdx z + 1))).map fun j ↦
        z.getD (2 * splitPairIdx z + 1 + j) false := by rfl

/-- `splitPairIdx` is computable in polynomial time. -/
theorem computableInPolyTime_splitPairIdx :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit splitPairIdx := by
  let idB := (id : List Bool → List Bool)
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have h2j : ComputableInPolyTime enc2 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ 2 * q.2) :=
    pmul (pconst 2) psnd
  have hzlen : ComputableInPolyTime enc2 unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1.length) :=
    (pfst.comp pfst).comp (computableInPolyTime_length idB)
  have hinner : ComputableInPolyTime enc2 encodeBool
      (fun q : (List Bool × ℕ) × ℕ ↦
        decide (2 * q.2 < q.1.1.length) && q.1.1.getD (2 * q.2) false) :=
    (plt h2j hzlen).and (pgetD (pfst.comp pfst) h2j)
  have hpred : ComputableInPolyTime enc1 encodeBool
      (fun p : List Bool × ℕ ↦
        (List.range (p.2 + 1)).all fun j ↦
          decide (2 * j < p.1.length) && p.1.getD (2 * j) false) :=
    (psnd.comp computableInPolyTime_succ_unary).forall_lt hinner
  exact ((computableInPolyTime_length idB).count_lt hpred).of_eq fun _ ↦ rfl

/-- `isValidPair` is computable in polynomial time. -/
theorem computableInPolyTime_isValidPair :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isValidPair := by
  let idB := (id : List Bool → List Bool)
  have hidx2 : ComputableInPolyTime idB unaryUnit (fun z ↦ 2 * splitPairIdx z) :=
    pmul (pconst 2) computableInPolyTime_splitPairIdx
  have hcmp : ComputableInPolyTime idB encodeBool
      (fun z ↦ decide (2 * splitPairIdx z < z.length)) :=
    plt hidx2 (computableInPolyTime_length idB)
  have hbit : ComputableInPolyTime idB encodeBool
      (fun z ↦ !(z.getD (2 * splitPairIdx z) false)) :=
    (pgetD (computableInPolyTime_id idB) hidx2).not
  refine (hcmp.and hbit).of_eq fun z ↦ ?_
  by_cases hlt : 2 * splitPairIdx z < z.length
  · simp only [isValidPair_def, hlt, decide_true, Bool.true_and]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  · simp [isValidPair_def, hlt]

/-- `fstPair` is computable in polynomial time. -/
theorem computableInPolyTime_fstPair :
    ComputableInPolyTime (id : List Bool → List Bool) id fstPair := by
  let idB := (id : List Bool → List Bool)
  have hidx : ComputableInPolyTime (encodeProdList idB unaryUnit) unaryUnit
      (fun q : List Bool × ℕ ↦ 2 * q.2 + 1) :=
    padd (pmul (pconst 2) psnd) (pconst 1)
  exact computableInPolyTime_splitPairIdx.build_bool_list (pgetD pfst hidx)

/-- `sndPair` is computable in polynomial time. -/
theorem computableInPolyTime_sndPair :
    ComputableInPolyTime (id : List Bool → List Bool) id sndPair := by
  let idB := (id : List Bool → List Bool)
  have hbase : ComputableInPolyTime idB unaryUnit (fun z ↦ 2 * splitPairIdx z + 1) :=
    padd (pmul (pconst 2) computableInPolyTime_splitPairIdx) (pconst 1)
  have hbound : ComputableInPolyTime idB unaryUnit
      (fun z ↦ z.length - (2 * splitPairIdx z + 1)) :=
    psub (computableInPolyTime_length idB) hbase
  have hidx : ComputableInPolyTime (encodeProdList idB unaryUnit) unaryUnit
      (fun q : List Bool × ℕ ↦ 2 * splitPairIdx q.1 + 1 + q.2) :=
    padd (pfst.comp hbase) psnd
  exact hbound.build_bool_list (pgetD pfst hidx)

private lemma getD_pairBit_even_lt {x w : List Bool} {j : ℕ} (hj : j < x.length) :
    (pairBit x w).getD (2 * j) false = true := by
  induction x generalizing j with
  | nil => cases hj
  | cons b xs ih =>
    cases j with
    | zero => rfl
    | succ k =>
      rw [pairBit_cons_left, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by simpa using hj)

private lemma getD_pairBit_odd_lt {x w : List Bool} {j : ℕ} (hj : j < x.length) :
    (pairBit x w).getD (2 * j + 1) false = x.getD j false := by
  induction x generalizing j with
  | nil => cases hj
  | cons b xs ih =>
    cases j with
    | zero => rfl
    | succ k =>
      rw [pairBit_cons_left, show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by simpa using hj)

private lemma getD_pairBit_delim (x w : List Bool) (d : Bool) :
    (pairBit x w).getD (2 * x.length) d = false := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    rw [pairBit_cons_left, List.length_cons, show 2 * (xs.length + 1) = (2 * xs.length + 1) + 1
      by omega, List.getD_cons_succ, List.getD_cons_succ]
    exact ih

private lemma getD_pairBit_tail (x w : List Bool) (j : ℕ) :
    (pairBit x w).getD (2 * x.length + 1 + j) false = w.getD j false := by
  induction x with
  | nil => simp [pairBit_nil_left, Nat.add_comm]
  | cons b xs ih =>
    rw [pairBit_cons_left, List.length_cons,
      show 2 * (xs.length + 1) + 1 + j = ((2 * xs.length + 1 + j) + 1) + 1 by omega,
      List.getD_cons_succ, List.getD_cons_succ]
    exact ih

private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

/-- Decoding index of `pairBit x w` equals `x.length`. -/
@[simp, grind =]
theorem splitPairIdx_pairBit (x w : List Bool) :
    splitPairIdx (pairBit x w) = x.length := by
  rw [splitPairIdx_def]
  have hpred : (fun i ↦ (List.range (i + 1)).all fun j ↦
      decide (2 * j < (pairBit x w).length) && (pairBit x w).getD (2 * j) false) =
      fun i ↦ decide (i < x.length) := by
    funext i
    by_cases hi : i < x.length
    · simp only [hi, decide_true, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      intro j hj
      have hjx : j < x.length := by omega
      exact ⟨by rw [length_pairBit]; omega, getD_pairBit_even_lt hjx⟩
    · rw [decide_eq_false hi]
      refine Bool.eq_false_iff.mpr fun h ↦ ?_
      rw [List.all_eq_true] at h
      have hx := h x.length (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true] at hx
      have hfalse := getD_pairBit_delim x w false
      rw [hx.2] at hfalse
      cases hfalse
  rw [hpred]
  exact count_range_lt_eq (pairBit x w).length x.length (by rw [length_pairBit]; omega)

/-- Every `pairBit x w` satisfies `isValidPair (pairBit x w) = true`. -/
@[simp, grind =]
theorem isValidPair_pairBit (x w : List Bool) :
    isValidPair (pairBit x w) = true := by
  rw [isValidPair_def, splitPairIdx_pairBit, length_pairBit, getD_pairBit_delim]
  simp [show 2 * x.length < 2 * x.length + 1 + w.length by omega]

/-- First decoded projection `fstPair (pairBit x w)` recovers `x`. -/
@[simp, grind =]
theorem fstPair_pairBit (x w : List Bool) :
    fstPair (pairBit x w) = x := by
  rw [fstPair_def, splitPairIdx_pairBit]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_map, List.length_range] at hi₁
  simp only [List.getElem_map, List.getElem_range, getD_pairBit_odd_lt hi₂]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]

/-- Second decoded projection `sndPair (pairBit x w)` recovers `w`. -/
@[simp, grind =]
theorem sndPair_pairBit (x w : List Bool) :
    sndPair (pairBit x w) = w := by
  rw [sndPair_def, splitPairIdx_pairBit, length_pairBit]
  have hsub : 2 * x.length + 1 + w.length - (2 * x.length + 1) = w.length := by omega
  rw [hsub]
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  simp only [List.length_map, List.length_range] at hj₁
  simp only [List.getElem_map, List.getElem_range, getD_pairBit_tail]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂]

private lemma getD_even_of_lt_splitPairIdx {z : List Bool} {j : ℕ}
    (hj : j < splitPairIdx z) :
    2 * j < z.length ∧ z.getD (2 * j) false = true := by
  let P : ℕ → Bool := fun i ↦
    (List.range (i + 1)).all fun k ↦ decide (2 * k < z.length) && z.getD (2 * k) false
  have hanti : ∀ {a b : ℕ}, a ≤ b → P b = true → P a = true := by
    intro a b hab hb
    simp only [P, List.all_eq_true, List.mem_range] at hb ⊢
    exact fun k hk ↦ hb k (by omega)
  have hPj : P j = true := by
    by_contra hnot
    have hPj_false : P j = false := Bool.eq_false_iff.mpr hnot
    let L := (List.range z.length).filter P
    have hnodup : L.Nodup := (List.nodup_range (n := z.length)).filter P
    have hsub : L.toFinset ⊆ Finset.range j := by
      intro i hi
      simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range] at hi
      refine Finset.mem_range.mpr ?_
      by_contra hge
      have htrue := hanti (Nat.le_of_not_lt hge) hi.2
      rw [hPj_false] at htrue
      cases htrue
    have hcard : L.length ≤ j := by
      rw [← List.toFinset_card_of_nodup hnodup]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range j)
    change splitPairIdx z ≤ j at hcard
    omega
  simp only [P, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hPj
  exact hPj j (Nat.lt_succ_self j)

/-- Every valid `pairBit`-encoded string `z` is reconstructed identically by
`pairBit (fstPair z) (sndPair z)`. -/
theorem pairBit_fstPair_sndPair_of_isValidPair {z : List Bool}
    (hz : isValidPair z = true) : pairBit (fstPair z) (sndPair z) = z := by
  simp only [isValidPair_def, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hz
  rcases hz with ⟨hk_lt, hdelim⟩
  set k := splitPairIdx z
  have hfst_len : (fstPair z).length = k := by simp [fstPair_def, k]
  have hsnd_len : (sndPair z).length = z.length - (2 * k + 1) := by simp [sndPair_def, k]
  have hlen : (pairBit (fstPair z) (sndPair z)).length = z.length := by
    rw [length_pairBit, hfst_len, hsnd_len]
    omega
  refine List.ext_getElem hlen fun m hm₁ hm₂ ↦ ?_
  have hget_eq : (pairBit (fstPair z) (sndPair z))[m] = z[m] ↔
      (pairBit (fstPair z) (sndPair z)).getD m false = z.getD m false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm₁,
      List.getElem?_eq_getElem hm₂]
  rw [hget_eq]
  rcases lt_trichotomy m (2 * k) with hm_lt | rfl | hm_gt
  · have hq_lt : m / 2 < k := by omega
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · have hm_eq : m = 2 * (m / 2) := by omega
      rw [hm_eq, getD_pairBit_even_lt (by rw [hfst_len]; exact hq_lt),
        (getD_even_of_lt_splitPairIdx hq_lt).2]
    · have hm_eq : m = 2 * (m / 2) + 1 := by omega
      rw [hm_eq, getD_pairBit_odd_lt (by rw [hfst_len]; exact hq_lt)]
      simp only [fstPair_def, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simpa [k] using hq_lt)]
      simp only [List.getElem_map, List.getElem_range, Option.getD_some,
        ← List.getD_eq_getElem?_getD]
  · rw [← hfst_len, getD_pairBit_delim, hfst_len]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt] using hdelim.symm
  · have hm_eq : m = 2 * (fstPair z).length + 1 + (m - (2 * k + 1)) := by
      rw [hfst_len]; omega
    have hj_lt : m - (2 * k + 1) < (sndPair z).length := by rw [hsnd_len]; omega
    conv_lhs => rw [hm_eq]
    rw [getD_pairBit_tail]
    simp only [sndPair_def, k, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa [sndPair_def, k] using hj_lt)]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some,
      ← List.getD_eq_getElem?_getD]
    rw [show 2 * k + 1 + (m - (2 * k + 1)) = m by omega]

/-- A `List Bool` satisfies `isValidPair z = true` if and only if it lies in the range of
`pairBit`. -/
lemma isValidPair_iff_exists_pairBit (z : List Bool) :
    isValidPair z = true ↔ ∃ x w : List Bool, z = pairBit x w :=
  ⟨fun hz ↦ ⟨fstPair z, sndPair z, (pairBit_fstPair_sndPair_of_isValidPair hz).symm⟩,
   fun ⟨x, w, h⟩ ↦ h ▸ isValidPair_pairBit x w⟩

/-! ### Section 2: Bounded Prefix-Search Inversion Under `PEqNP` -/

/-- Bounded prefix-search preimage language for `f : List Bool → List Bool`: pairs `(c, u)` such
that `u` is a prefix of some binary string `x` with `x.length ≤ bound c` and `f x = target c`. -/
def prefixPreimageLang {γ : Type} (f : List Bool → List Bool) (bound : γ → ℕ)
    (target : γ → List Bool) : Set (γ × List Bool) :=
  {q | ∃ x : List Bool, x.length ≤ bound q.1 ∧ q.2 <+: x ∧ f x = target q.1}

/-- Definitional unfolding of `PaperLib.Computability.prefixPreimageLang`. -/
lemma prefixPreimageLang_def {γ : Type} (f : List Bool → List Bool) (bound : γ → ℕ)
    (target : γ → List Bool) :
    prefixPreimageLang f bound target =
      {q | ∃ x : List Bool, x.length ≤ bound q.1 ∧ q.2 <+: x ∧ f x = target q.1} := by rfl

/-- Membership characterization for `PaperLib.Computability.prefixPreimageLang`. -/
lemma mem_prefixPreimageLang_iff {γ : Type} {f : List Bool → List Bool} {bound : γ → ℕ}
    {target : γ → List Bool} {q : γ × List Bool} :
    q ∈ prefixPreimageLang f bound target ↔
      ∃ x : List Bool, x.length ≤ bound q.1 ∧ q.2 <+: x ∧ f x = target q.1 := by rfl

/-- For polynomial-time computable `f`, `bound`, and `target`, the bounded prefix-search language
`prefixPreimageLang f bound target` belongs to `InNP (encodeProdList ec id)`. -/
theorem inNP_prefixPreimageLang {γ γΓ : Type} {ec : γ → List γΓ}
    {f : List Bool → List Bool} {bound : γ → ℕ} {target : γ → List Bool}
    (hf : ComputableInPolyTime (id : List Bool → List Bool) id f)
    (hbound : ComputableInPolyTime ec unaryUnit bound)
    (htarget : ComputableInPolyTime ec id target) :
    InNP (encodeProdList ec (id : List Bool → List Bool)) (prefixPreimageLang f bound target) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin
  let _ : Fintype γΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  let idB := (id : List Bool → List Bool)
  let enc := encodeProdList ec idB
  let V : (γ × List Bool) × List Bool → Bool := fun p ↦
    decide (p.2.length ≤ bound p.1.1) && isPrefixBool p.1.2 p.2 &&
      listBoolEq (f p.2) (target p.1.1)
  have hc1 : ComputableInPolyTime (encodeProdList enc idB) encodeBool
      (fun p : (γ × List Bool) × List Bool ↦ decide (p.2.length ≤ bound p.1.1)) :=
    ple (psnd.comp (computableInPolyTime_length idB)) ((pfst.comp pfst).comp hbound)
  have hc2 : ComputableInPolyTime (encodeProdList enc idB) encodeBool
      (fun p : (γ × List Bool) × List Bool ↦ isPrefixBool p.1.2 p.2) :=
    ((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_isPrefixBool
  have hc3 : ComputableInPolyTime (encodeProdList enc idB) encodeBool
      (fun p : (γ × List Bool) × List Bool ↦ listBoolEq (f p.2) (target p.1.1)) :=
    ((psnd.comp hf).prodMk ((pfst.comp pfst).comp htarget)).comp computableInPolyTime_listBoolEq
  refine inNP_iff.mpr ⟨Bb, V, (hc1.and hc2).and hc3, fun q ↦ ?_⟩
  simp only [mem_prefixPreimageLang_iff, V, Bool.and_eq_true, decide_eq_true_eq,
    isPrefixBool_eq_true_iff, listBoolEq_eq_true_iff]
  constructor
  · rintro ⟨x, hlen, hpre, hfx⟩
    have hBb_q : bound q.1 ≤ Bb.eval (enc q).length := by
      have h1 : bound q.1 ≤ Bb.eval (ec q.1).length := by
        simpa [length_unaryUnit] using hBb q.1
      refine h1.trans (Bb.monotone_eval_nat ?_)
      simp [enc, length_encodeProdList]
    exact ⟨x, hlen.trans hBb_q, ⟨⟨hlen, hpre⟩, hfx⟩⟩
  · rintro ⟨x, _, ⟨⟨hlen, hpre⟩, hfx⟩⟩
    exact ⟨x, hlen, hpre, hfx⟩

/-- Assuming `PEqNP`, any polynomial-time function `f`, bound `bound`, and target `target` admit a
polynomial-time algorithm `g` that finds a preimage `f (g c) = target c` whenever a preimage of
length at most `bound c` exists. -/
theorem exists_polyTime_preimage_solver (hP : PEqNP) {γ γΓ : Type} {ec : γ → List γΓ}
    {f : List Bool → List Bool} {bound : γ → ℕ} {target : γ → List Bool}
    (hf : ComputableInPolyTime (id : List Bool → List Bool) id f)
    (hbound : ComputableInPolyTime ec unaryUnit bound)
    (htarget : ComputableInPolyTime ec id target) :
    ∃ g : γ → List Bool, ComputableInPolyTime ec id g ∧
      ∀ c : γ, (∃ x : List Bool, x.length ≤ bound c ∧ f x = target c) → f (g c) = target c := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin
  let _ : Fintype γΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let idB := (id : List Bool → List Bool)
  have hNP : InNP (encodeProdList ec idB) (prefixPreimageLang f bound target) :=
    inNP_prefixPreimageLang hf hbound htarget
  rcases inP_iff.mp (hP _ _ hNP) with ⟨d, hdSpec, hdP⟩
  let step : (γ × ℕ) × List Bool → List Bool := fun p ↦
    if listBoolEq (f p.2) (target p.1.1) then p.2
    else if d (p.1.1, p.2 ++ [false]) then p.2 ++ [false]
    else if d (p.1.1, p.2 ++ [true]) then p.2 ++ [true]
    else p.2
  let g : γ → List Bool := fun c ↦ iterUnary step (fun _ ↦ []) c (bound c)
  have hcEq : ComputableInPolyTime (encodeProdList (encodeProdList ec unaryUnit) idB) encodeBool
      (fun p : (γ × ℕ) × List Bool ↦ listBoolEq (f p.2) (target p.1.1)) :=
    ((psnd.comp hf).prodMk ((pfst.comp pfst).comp htarget)).comp computableInPolyTime_listBoolEq
  have huF : ComputableInPolyTime (encodeProdList (encodeProdList ec unaryUnit) idB) idB
      (fun p : (γ × ℕ) × List Bool ↦ p.2 ++ [false]) :=
    (psnd.prodMk (pconst [false])).comp computableInPolyTime_list_append
  have huT : ComputableInPolyTime (encodeProdList (encodeProdList ec unaryUnit) idB) idB
      (fun p : (γ × ℕ) × List Bool ↦ p.2 ++ [true]) :=
    (psnd.prodMk (pconst [true])).comp computableInPolyTime_list_append
  have hdF : ComputableInPolyTime (encodeProdList (encodeProdList ec unaryUnit) idB) encodeBool
      (fun p : (γ × ℕ) × List Bool ↦ d (p.1.1, p.2 ++ [false])) :=
    (((pfst.comp pfst).prodMk huF).comp hdP)
  have hdT : ComputableInPolyTime (encodeProdList (encodeProdList ec unaryUnit) idB) encodeBool
      (fun p : (γ × ℕ) × List Bool ↦ d (p.1.1, p.2 ++ [true])) :=
    (((pfst.comp pfst).prodMk huT).comp hdP)
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList ec unaryUnit) idB) idB
      step :=
    ComputableInPolyTime.ite hcEq psnd
      (ComputableInPolyTime.ite hdF huF (ComputableInPolyTime.ite hdT huT psnd))
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  have hlen_iter : ∀ c j, (iterUnary step (fun _ ↦ []) c j).length ≤ j := fun c j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterUnary_succ]
      set u := iterUnary step (fun _ ↦ []) c j
      dsimp only [step]
      split_ifs
      · exact ih.trans (Nat.le_succ j)
      · rw [List.length_append, List.length_singleton]; omega
      · rw [List.length_append, List.length_singleton]; omega
      · exact ih.trans (Nat.le_succ j)
  have hgP : ComputableInPolyTime ec idB g :=
    hbound.iterate_unary (pconst []) hstep Bb fun c j hj ↦ by
      have hjB : j ≤ bound c := hj
      have hBb_c : bound c ≤ Bb.eval (ec c).length := by
        simpa [length_unaryUnit] using hBb c
      exact (hlen_iter c j).trans (hjB.trans hBb_c)
  refine ⟨g, hgP, fun c ⟨x₀, hx₀len, hx₀f⟩ ↦ ?_⟩
  have hinv : ∀ k ≤ bound c,
      ((iterUnary step (fun _ ↦ []) c k).length = k ∧
        (c, iterUnary step (fun _ ↦ []) c k) ∈ prefixPreimageLang f bound target) ∨
        f (iterUnary step (fun _ ↦ []) c k) = target c := by
    intro k hk
    induction k with
    | zero =>
      left
      rw [iterUnary_zero]
      exact ⟨rfl, x₀, hx₀len, List.nil_prefix, hx₀f⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨hulen, x, hxlen, hxpre, hxf⟩ | hdone
      · rw [iterUnary_succ]
        dsimp only [step]
        set u := iterUnary step (fun _ ↦ []) c k
        dsimp only at hxlen hxpre
        by_cases heq : f u = target c
        · right
          simpa [(listBoolEq_eq_true_iff _ _).mpr heq] using heq
        · have heq_false : listBoolEq (f u) (target c) = false :=
            Bool.eq_false_iff.mpr fun h ↦ heq ((listBoolEq_eq_true_iff _ _).mp h)
          simp only [heq_false, Bool.false_eq_true, ↓reduceIte]
          rcases hxpre with ⟨t, rfl⟩
          cases t with
          | nil =>
            exfalso
            apply heq
            simpa using hxf
          | cons b t' =>
            have hpre_b : u ++ [b] <+: u ++ b :: t' := ⟨t', by simp⟩
            have hmem_b : (c, u ++ [b]) ∈ prefixPreimageLang f bound target :=
              ⟨u ++ b :: t', hxlen, hpre_b, hxf⟩
            have hd_b : d (c, u ++ [b]) = true := (hdSpec (c, u ++ [b])).mp hmem_b
            by_cases hdF_val : d (c, u ++ [false]) = true
            · left
              simp only [hdF_val, ↓reduceIte]
              refine ⟨by simp [hulen], (hdSpec (c, u ++ [false])).mpr hdF_val⟩
            · have hb_true : b = true := by
                cases b
                · exact (hdF_val hd_b).elim
                · rfl
              subst hb_true
              left
              simp only [hdF_val, ↓reduceIte, hd_b]
              exact ⟨by simp [hulen], hmem_b⟩
      · right
        rw [iterUnary_succ]
        dsimp only [step]
        have hcond :
            listBoolEq (f (iterUnary step (fun _ ↦ []) c k)) (target c) = true :=
          (listBoolEq_eq_true_iff _ _).mpr hdone
        rw [hcond]
        simp only [↓reduceIte]
        exact hdone
  rcases hinv (bound c) le_rfl with ⟨hglen, x, hxlen, hxpre, hxf⟩ | hdone
  · dsimp only at hxlen hxpre
    have hglen' : (g c).length = bound c := hglen
    have heq_len : (g c).length = x.length := by
      have hle : (g c).length ≤ x.length := hxpre.length_le
      omega
    have hgx : g c = x := hxpre.eq_of_length heq_len
    rw [hgx, hxf]
  · exact hdone

/-! ### Section 3: Selman's Equivalence and Average-Case to Worst-Case Transfer -/

/-- The existence of a length-aware worst-case one-way function implies `¬ PEqNP`. -/
theorem IsLengthWorstCaseOneWay.not_pEqNP {f : List Bool → List Bool}
    (hf : IsLengthWorstCaseOneWay f) : ¬ PEqNP := by
  intro hPEqNP
  rcases isLengthWorstCaseOneWay_iff.mp hf with ⟨hfP, hfHard⟩
  let idB := (id : List Bool → List Bool)
  have hbound : ComputableInPolyTime (encodeProdList idB idB) unaryUnit
      (fun p : List Bool × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length idB)
  have htarget : ComputableInPolyTime (encodeProdList idB idB) idB Prod.fst := pfst
  rcases exists_polyTime_preimage_solver hPEqNP hfP hbound htarget with ⟨g, hgP, hgSpec⟩
  rcases hfHard g hgP with ⟨x, hx⟩
  apply hx
  exact hgSpec (f x, unaryOneString x.length) ⟨x, by simp, rfl⟩

/-- The existence of a worst-case one-way function implies `¬ PEqNP`. -/
theorem IsWorstCaseOneWay.not_pEqNP {f : List Bool → List Bool}
    (hf : IsWorstCaseOneWay f) : ¬ PEqNP := by
  intro hPEqNP
  rcases isWorstCaseOneWay_iff.mp hf with ⟨hfP, hHonest, hfHard⟩
  rcases isHonest_iff.mp hHonest with ⟨p, hp⟩
  let idB := (id : List Bool → List Bool)
  have hbound : ComputableInPolyTime idB unaryUnit (fun y : List Bool ↦ p.eval y.length) :=
    computableInPolyTime_evalPoly_unary idB p
  have htarget : ComputableInPolyTime idB idB id := computableInPolyTime_id idB
  rcases exists_polyTime_preimage_solver hPEqNP hfP hbound htarget with ⟨g, hgP, hgSpec⟩
  rcases hfHard g hgP with ⟨x, hx⟩
  apply hx
  exact hgSpec (f x) ⟨x, hp x, rfl⟩

/-- The existence of an average-case one-way function implies `¬ PEqNP`. -/
theorem IsAverageCaseOneWay.not_pEqNP {f : List Bool → List Bool}
    (hf : IsAverageCaseOneWay f) : ¬ PEqNP :=
  hf.isLengthWorstCaseOneWay.not_pEqNP

/-- Converse direction of Selman's characterization: if `¬ PEqNP`, then there exists a
worst-case one-way function `f : List Bool → List Bool`. -/
theorem selman_worstCaseOneWay_of_not_pEqNP (h : ¬ PEqNP) :
    ∃ f : List Bool → List Bool, IsWorstCaseOneWay f := by
  have hex : ∃ L : Set (List Bool),
      InNP (id : List Bool → List Bool) L ∧ ¬ InP (id : List Bool → List Bool) L := by
    by_contra hnone
    push Not at hnone
    apply h
    refine pEqNP_iff_setOf_inP_eq_setOf_inNP.mpr (Set.ext fun L ↦ ⟨fun hP ↦ hP.inNP, hnone L⟩)
  rcases hex with ⟨L, hNP, hnotP⟩
  rcases inNP_iff.mp hNP with ⟨q, V, hVP, hVL⟩
  let f : List Bool → List Bool := fun z ↦
    if isValidPair z && decide ((sndPair z).length ≤ q.eval (fstPair z).length) &&
        V (fstPair z, sndPair z) then
      true :: fstPair z
    else false :: z
  let idB := (id : List Bool → List Bool)
  have hfCond : ComputableInPolyTime idB encodeBool (fun z : List Bool ↦
      isValidPair z && decide ((sndPair z).length ≤ q.eval (fstPair z).length) &&
        V (fstPair z, sndPair z)) :=
    (computableInPolyTime_isValidPair.and
      (ple (computableInPolyTime_sndPair.comp (computableInPolyTime_length idB))
        (computableInPolyTime_fstPair.comp (computableInPolyTime_evalPoly_unary idB q)))).and
      ((computableInPolyTime_fstPair.prodMk computableInPolyTime_sndPair).comp hVP)
  have hfP : ComputableInPolyTime idB idB f :=
    ComputableInPolyTime.ite hfCond
      (((pconst true).prodMk computableInPolyTime_fstPair).comp computableInPolyTime_list_cons)
      (((pconst false).prodMk (computableInPolyTime_id idB)).comp computableInPolyTime_list_cons)
  have hfHonest : IsHonest f := by
    refine isHonest_iff.mpr ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + q, fun z ↦ ?_⟩
    dsimp only [f]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hvalid, hlen⟩, _⟩
      have hz_eq := pairBit_fstPair_sndPair_of_isValidPair hvalid
      have hz_len : z.length = 2 * (fstPair z).length + 1 + (sndPair z).length := by
        conv_lhs => rw [← hz_eq]
        exact length_pairBit (fstPair z) (sndPair z)
      have hq_mono : q.eval (fstPair z).length ≤ q.eval ((fstPair z).length + 1) :=
        q.monotone_eval_nat (Nat.le_succ _)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        List.length_cons]
      omega
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        List.length_cons]
      omega
  refine ⟨f, isWorstCaseOneWay_iff.mpr ⟨hfP, hfHonest, fun g hgP ↦ ?_⟩⟩
  by_contra hinv
  push Not at hinv
  apply hnotP
  let d : List Bool → Bool := fun x ↦ listBoolEq (f (g (true :: x))) (true :: x)
  have hconsT : ComputableInPolyTime idB idB (fun x : List Bool ↦ true :: x) :=
    ((pconst true).prodMk (computableInPolyTime_id idB)).comp computableInPolyTime_list_cons
  have hdP : ComputableInPolyTime idB encodeBool d :=
    (((hconsT.comp hgP).comp hfP).prodMk hconsT).comp computableInPolyTime_listBoolEq
  refine inP_iff.mpr ⟨d, fun x ↦ ?_, hdP⟩
  simp only [d, listBoolEq_eq_true_iff]
  constructor
  · intro hxL
    rcases (hVL x).mp hxL with ⟨w, hwlen, hVw⟩
    dsimp only [id_eq] at hwlen
    have hfz : f (pairBit x w) = true :: x := by
      simp [f, hwlen, hVw]
    calc
      f (g (true :: x)) = f (g (f (pairBit x w))) := by rw [hfz]
      _ = f (pairBit x w) := hinv (pairBit x w)
      _ = true :: x := hfz
  · intro hfg
    dsimp only [f] at hfg
    split_ifs at hfg with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨_, hwlen⟩, hVw⟩
      have hfst : fstPair (g (true :: x)) = x := by
        simpa [List.cons.injEq] using hfg
      exact (hVL x).mpr ⟨sndPair (g (true :: x)), by simpa [hfst] using hwlen,
        by simpa [hfst] using hVw⟩
    · simp at hfg

/-- Selman's characterization: there exists a worst-case one-way function if and only if
`¬ PEqNP`. -/
theorem selman_exists_worstCaseOneWay_iff_not_pEqNP :
    (∃ f : List Bool → List Bool, IsWorstCaseOneWay f) ↔ ¬ PEqNP :=
  ⟨fun ⟨_, hf⟩ ↦ hf.not_pEqNP, selman_worstCaseOneWay_of_not_pEqNP⟩

/-- Pairing any average-case one-way function `f` with the unary input length `unaryOneString
x.length` yields a polynomially honest average-case one-way function
`fun x ↦ pairBit (f x) (unaryOneString x.length)`. -/
theorem IsAverageCaseOneWay.pairBit_unaryOneString {f : List Bool → List Bool}
    (hf : IsAverageCaseOneWay f) :
    IsHonest (fun x ↦ pairBit (f x) (unaryOneString x.length)) ∧
      IsAverageCaseOneWay (fun x ↦ pairBit (f x) (unaryOneString x.length)) := by
  rcases isAverageCaseOneWay_iff.mp hf with ⟨hfP, hfHard⟩
  let idB := (id : List Bool → List Bool)
  let f' : List Bool → List Bool := fun x ↦ pairBit (f x) (unaryOneString x.length)
  have hf'Honest : IsHonest f' :=
    isHonest_iff.mpr ⟨Polynomial.X, fun x ↦ by
      simp only [f', length_pairBit, length_unaryOneString, Polynomial.eval_X]
      omega⟩
  have hf'P : ComputableInPolyTime idB idB f' :=
    (hfP.prodMk computableInPolyTime_length_unaryOneString).comp computableInPolyTime_pairBit
  refine ⟨hf'Honest, isAverageCaseOneWay_iff.mpr ⟨hf'P, fun r' F' hF'P c hc ↦ ?_⟩⟩
  let r₁ : Polynomial ℕ := r'.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
  let F : (List Bool × List Bool) × List Bool → List Bool := fun p ↦
    F' ((pairBit p.1.1 p.1.2, p.1.2), p.2)
  have hFP : ComputableInPolyTime
      (encodeProdList (encodeProdList idB idB) idB) idB F :=
    (((pfst.comp computableInPolyTime_pairBit).prodMk (pfst.comp psnd)).prodMk psnd).comp hF'P
  rcases hfHard r₁ F hFP c hc with ⟨N, hN1, hbound⟩
  refine ⟨N, hN1, fun n hn ↦ ?_⟩
  refine lt_of_le_of_lt (avgInversionSuccessProb_le_of_pointwise fun x₀ ↦ ?_) (hbound n hn)
  set x := List.ofFn x₀
  have hlen_eq : (f' x).length + x.length =
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 1).eval ((f x).length + x.length) := by
    simp only [f', length_pairBit, length_unaryOneString, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hm_eq : r'.eval ((f' x).length + x.length) = r₁.eval ((f x).length + x.length) := by
    rw [hlen_eq, ← Polynomial.eval_comp]
  rw [inversionSuccessProbOnInput_def, inversionSuccessProbOnInput_def, hm_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine Finset.card_le_card fun coins hcoins ↦ ?_
  simp only [mem_inversionSuccessCoinFinset] at hcoins ⊢
  have hpair : pairBit (f (F ((f x, unaryOneString x.length), List.ofFn coins)))
      (unaryOneString (F ((f x, unaryOneString x.length), List.ofFn coins)).length) =
      pairBit (f x) (unaryOneString x.length) := by
    simpa [F, f'] using hcoins
  exact (pairBit_injective hpair).1

/-- Average-to-worst-case transfer: if an average-case one-way function exists, then a worst-case
one-way function exists. -/
theorem IsAverageCaseOneWay.exists_worstCaseOneWay :
    (∃ f : List Bool → List Bool, IsAverageCaseOneWay f) →
      ∃ f : List Bool → List Bool, IsWorstCaseOneWay f := by
  rintro ⟨f, hf⟩
  rcases hf.pairBit_unaryOneString with ⟨hf'Honest, hf'Avg⟩
  exact ⟨fun x ↦ pairBit (f x) (unaryOneString x.length), hf'Avg.isWorstCaseOneWay hf'Honest⟩

example :
    isValidPair (pairBit [true, false] [false, true]) = true ∧
      fstPair (pairBit [true, false] [false, true]) = [true, false] ∧
      sndPair (pairBit [true, false] [false, true]) = [false, true] ∧
      isValidPair [true] = false := by
  refine ⟨isValidPair_pairBit _ _, fstPair_pairBit _ _, sndPair_pairBit _ _, by decide⟩

end PaperLib.Computability
