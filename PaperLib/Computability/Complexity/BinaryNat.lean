module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomial-Time Binary Natural Number and List Arithmetic

Reusable binary `ℕ` and `List ℕ` primitives and deterministic polynomial-time computability
(`Computability.ComputableInPolyTime`) over the canonical LSB-first binary encodings
`Computability.encodeBinaryNat` and `Computability.encodeBinaryNatList` from
`PaperLib.Computability.Complexity.Partition`, constructed via
`Computability.ComputableInPolyTime.iterate_unary` and the finite-alphabet combinators in
`PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine`.

## Main declarations

- **Bit evaluation and canonical normalization**: `Computability.natOfBits`,
  `Computability.natOfBits_def`, `Computability.natOfBits_nil`, `Computability.natOfBits_cons`,
  `Computability.natOfBits_append`, `Computability.natOfBits_replicate_false`,
  `Computability.natOfBits_lt_two_pow`, `Computability.natOfBits_encodeBinaryNat`,
  `Computability.stripTrailingFalse`, `Computability.stripTrailingFalse_def`,
  `Computability.stripTrailingFalse_nil`, `Computability.stripTrailingFalse_append_false`,
  `Computability.stripTrailingFalse_append_true`,
  `Computability.stripTrailingFalse_eq_encodeBinaryNat`,
  `Computability.stripTrailingFalse_encodeBinaryNat`,
  `Computability.computableInPolyTime_stripTrailingFalse`.
- **Binary `ℕ` arithmetic and comparisons**: `Computability.computableInPolyTime_add_binary`,
  `Computability.computableInPolyTime_le_binary`, `Computability.computableInPolyTime_lt_binary`,
  `Computability.computableInPolyTime_eq_binary`, `Computability.computableInPolyTime_sub_binary`,
  `Computability.computableInPolyTime_divTwo_binary`,
  `Computability.computableInPolyTime_modTwo_binary`,
  `Computability.computableInPolyTime_shiftLeft_binary`,
  `Computability.computableInPolyTime_mul_binary`,
  `Computability.computableInPolyTime_natBitLength_binary`,
  `Computability.computableInPolyTime_unaryToBinary`.
- **Binary `List ℕ` operations**: `Computability.computableInPolyTime_length_binaryNatList`,
  `Computability.computableInPolyTime_getD_binaryNatList`,
  `Computability.computableInPolyTime_sum_binaryNatList`,
  `Computability.computableInPolyTime_maskedSum_binary`,
  `Computability.ComputableInPolyTime.build_binaryNatList`.

## References

* Max Kapur, Sung-Pil Hong, *The College Application Problem*, arXiv:2205.01869 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Bit Evaluation and Canonical Normalization -/

/-- Value in `ℕ` of an LSB-first Boolean bit list `L` (`[] ↦ 0`, `b :: bs ↦ bit + 2 * val bs`). -/
def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- Definitional unfolding of `Computability.natOfBits`. -/
lemma natOfBits_def (L : List Bool) :
    natOfBits L =
      match L with | [] => 0 | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs := by
  cases L <;> rfl

@[simp, grind =] lemma natOfBits_nil : natOfBits [] = 0 := by rfl

@[simp, grind =] lemma natOfBits_cons (b : Bool) (bs : List Bool) :
    natOfBits (b :: bs) = (if b then 1 else 0) + 2 * natOfBits bs := by rfl

@[simp, grind =] lemma natOfBits_append (L₁ L₂ : List Bool) :
    natOfBits (L₁ ++ L₂) = natOfBits L₁ + 2 ^ L₁.length * natOfBits L₂ := by
  induction L₁ with
  | nil => simp
  | cons b bs ih =>
    simp only [List.cons_append, natOfBits_cons, List.length_cons, pow_succ', ih]; ring

@[simp, grind =] lemma natOfBits_replicate_false (k : ℕ) :
    natOfBits (List.replicate k false) = 0 := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]

/-- Every LSB-first bit list `L` evaluates strictly below `2 ^ L.length`. -/
theorem natOfBits_lt_two_pow (L : List Bool) : natOfBits L < 2 ^ L.length := by
  induction L with
  | nil => simp
  | cons b bs ih => rw [natOfBits_cons, List.length_cons, pow_succ']; cases b <;> simp <;> omega

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private lemma encodeBinaryNat_one : encodeBinaryNat 1 = [true] := by
  rw [encodeBinaryNat_def, Nat.one_bits]

private lemma encodeBinaryNat_length_le_of_lt :
    ∀ {k n : ℕ}, n < 2 ^ k → (encodeBinaryNat n).length ≤ k
  | 0, n, h => by
    simp only [pow_zero] at h
    obtain rfl : n = 0 := by omega
    simp
  | k + 1, 0, _ => by simp
  | k + 1, n + 1, h => by
    rw [encodeBinaryNat_eq_cons (n + 1) (Nat.succ_ne_zero n), List.length_cons]
    exact Nat.succ_le_succ (encodeBinaryNat_length_le_of_lt (by rw [pow_succ'] at h; omega))

/-- Evaluating the canonical binary encoding `encodeBinaryNat n` recovers `n`. -/
@[simp, grind =]
theorem natOfBits_encodeBinaryNat (n : ℕ) : natOfBits (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn, natOfBits_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases h : n % 2 = 1 <;> simp [h] <;> omega

private lemma lt_two_pow_encodeBinaryNat (n : ℕ) : n < 2 ^ (encodeBinaryNat n).length := by
  simpa using natOfBits_lt_two_pow (encodeBinaryNat n)

private lemma encodeBinaryNat_natOfBits_add_pow (L : List Bool) :
    encodeBinaryNat (natOfBits L + 2 ^ L.length) = L ++ [true] := by
  induction L with
  | nil => simpa using encodeBinaryNat_one
  | cons b bs ih =>
    let m := natOfBits bs + 2 ^ bs.length
    have hm : 0 < m := by simp only [m]; positivity
    rw [natOfBits_cons, List.length_cons, pow_succ',
      show (if b then 1 else 0) + 2 * natOfBits bs + 2 * 2 ^ bs.length =
        (if b then 1 else 0) + 2 * m by dsimp only [m]; omega,
      encodeBinaryNat_eq_cons _ (by omega)]
    cases b
    · simp only [↓reduceIte, Bool.false_eq_true, zero_add, Nat.mul_mod_right,
        zero_ne_one, decide_false, Nat.mul_div_right _ (by decide : 0 < 2)]; rw [ih]; rfl
    · simp only [↓reduceIte, show (1 + 2 * m) % 2 = 1 by omega, decide_true,
        show (1 + 2 * m) / 2 = m by omega]; rw [ih]; rfl

/-- Canonical normalization of an LSB-first Boolean bit list by dropping trailing `false`s. -/
def stripTrailingFalse (L : List Bool) : List Bool := (L.reverse.dropWhile (!·)).reverse

/-- Definitional unfolding of `Computability.stripTrailingFalse`. -/
lemma stripTrailingFalse_def (L : List Bool) :
    stripTrailingFalse L = (L.reverse.dropWhile (!·)).reverse := by rfl

@[simp, grind =] lemma stripTrailingFalse_nil : stripTrailingFalse [] = [] := by rfl

@[simp, grind =] lemma stripTrailingFalse_append_false (L : List Bool) :
    stripTrailingFalse (L ++ [false]) = stripTrailingFalse L := by simp [stripTrailingFalse]

@[simp, grind =] lemma stripTrailingFalse_append_true (L : List Bool) :
    stripTrailingFalse (L ++ [true]) = L ++ [true] := by simp [stripTrailingFalse]

/-- Stripping trailing `false`s produces the canonical binary encoding of `natOfBits L`. -/
theorem stripTrailingFalse_eq_encodeBinaryNat (L : List Bool) :
    stripTrailingFalse L = encodeBinaryNat (natOfBits L) := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton xs b ih =>
    cases b
    · simp [ih]
    · simp [encodeBinaryNat_natOfBits_add_pow]

@[simp, grind =] lemma stripTrailingFalse_encodeBinaryNat (n : ℕ) :
    stripTrailingFalse (encodeBinaryNat n) = encodeBinaryNat n := by
  rw [stripTrailingFalse_eq_encodeBinaryNat, natOfBits_encodeBinaryNat]

/-! ### Section 2: Poly-Time Combinator Helpers and Bit-List Normalization -/

section Helpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pheadD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).headD false) :=
  hf.comp computableInPolyTime_list_headD

private lemma ptail {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ (f x).tail) := hf.comp computableInPolyTime_list_tail

private lemma prev {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ (f x).reverse) := hf.comp computableInPolyTime_list_reverse

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {hb : α → Bool} {hl : α → List Bool}
    (h1 : ComputableInPolyTime ea encodeBool hb) (h2 : ComputableInPolyTime ea id hl) :
    ComputableInPolyTime ea id (fun x ↦ hb x :: hl x) :=
  (h1.prodMk h2).comp computableInPolyTime_list_cons

private lemma pxor {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xor (f x) (g x)) :=
  (hf.beq_bool hg).not.of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

private lemma reencode_target {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma encBinPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma encBinListPoly :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool) encodeBinaryNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private def drop1Bool (s : List Bool) : List Bool := if s.headD true then s else s.tail

private lemma drop1Bool_length_le (s : List Bool) : (drop1Bool s).length ≤ s.length := by
  cases s with | nil => simp [drop1Bool] | cons b bs => cases b <;> simp [drop1Bool]

private lemma drop1Bool_iterate_length_le (R : List Bool) (k : ℕ) :
    (drop1Bool^[k] R).length ≤ R.length := by
  induction k generalizing R with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (drop1Bool R)).trans (drop1Bool_length_le R)

private lemma drop1Bool_iterate_eq_dropWhile (R : List Bool) :
    ∀ k, R.length ≤ k → drop1Bool^[k] R = R.dropWhile (!·) := by
  induction R with
  | nil =>
    intro k _
    have hnil : ∀ m, drop1Bool^[m] [] = [] := fun m ↦ by
      induction m with | zero => rfl | succ m ihm =>
        rw [Function.iterate_succ_apply, show drop1Bool [] = [] from rfl]; exact ihm
    exact hnil k
  | cons b bs ih =>
    intro k hk; cases b
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
      rw [Function.iterate_succ_apply, show drop1Bool (false :: bs) = bs from rfl,
        ih k' (by simp only [List.length_cons] at hk; omega)]; simp
    · have htrue : ∀ m, drop1Bool^[m] (true :: bs) = true :: bs := fun m ↦ by
        induction m with | zero => rfl | succ m ihm =>
          rw [Function.iterate_succ_apply, show drop1Bool (true :: bs) = true :: bs from rfl]
          exact ihm
      exact (htrue k).trans (by simp)

end Helpers

/-- Stripping trailing `false`s from `L : List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_stripTrailingFalse :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      stripTrailingFalse := by
  have hheadT : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L ↦ L.headD true) :=
    ((computableInPolyTime_map Bool.not).comp computableInPolyTime_list_headD).not.of_eq
      fun L ↦ by cases L <;> simp
  have hdrop1 : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      drop1Bool :=
    ComputableInPolyTime.ite hheadT (computableInPolyTime_id id) computableInPolyTime_list_tail
  let step : (List Bool × ℕ) × List Bool → List Bool := drop1Bool ∘ Prod.snd
  have hinv : ∀ R k, iterUnary step id R k = drop1Bool^[k] R := fun R k ↦ by
    induction k with
    | zero => rw [iterUnary_zero]; rfl
    | succ k ih => rw [iterUnary_succ, ih, Function.iterate_succ_apply']; rfl
  have hdropWhile : ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) (List.dropWhile (!·)) :=
    ((computableInPolyTime_length id).iterate_unary (computableInPolyTime_id id)
      (psnd.comp hdrop1) Polynomial.X fun R j _ ↦ by
        rw [hinv R j]; simpa using drop1Bool_iterate_length_le R j).of_eq fun R ↦ by
      dsimp only [id_eq]; rw [hinv R R.length, drop1Bool_iterate_eq_dropWhile R R.length le_rfl]
  exact ((computableInPolyTime_list_reverse.comp hdropWhile).comp
    computableInPolyTime_list_reverse).of_eq fun _ ↦ rfl

private lemma natOfBitsPoly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

/-! ### Section 3: Polynomial-Time Binary `ℕ` Arithmetic and Comparisons -/

section BinaryNatArith

private def bitPrefix (L : List Bool) (k : ℕ) : List Bool :=
  (List.range k).map fun j ↦ L.getD j false

private lemma bitPrefix_succ (L : List Bool) (k : ℕ) :
    bitPrefix L (k + 1) = bitPrefix L k ++ [L.getD k false] := by
  simp [bitPrefix, List.range_succ]

private lemma length_bitPrefix (L : List Bool) (k : ℕ) : (bitPrefix L k).length = k := by
  simp [bitPrefix]

private lemma natOfBits_bitPrefix_succ (L : List Bool) (k : ℕ) :
    natOfBits (bitPrefix L (k + 1)) =
      natOfBits (bitPrefix L k) + if L.getD k false then 2 ^ k else 0 := by
  rw [bitPrefix_succ, natOfBits_append, length_bitPrefix]; cases L.getD k false <;> simp

private lemma natOfBits_bitPrefix_lt (L : List Bool) (k : ℕ) :
    natOfBits (bitPrefix L k) < 2 ^ k := by
  simpa [length_bitPrefix] using natOfBits_lt_two_pow (bitPrefix L k)

private lemma natOfBits_bitPrefix_of_length_le (L : List Bool) (k : ℕ) (hk : L.length ≤ k) :
    natOfBits (bitPrefix L k) = natOfBits L := by
  have h : bitPrefix L k = L ++ List.replicate (k - L.length) false := by
    refine List.ext_getElem (by simp [bitPrefix, hk]) fun j hj _ ↦ ?_
    simp only [bitPrefix, List.length_map, List.length_range] at hj
    simp only [bitPrefix, List.getElem_map, List.getElem_range]
    by_cases hjl : j < L.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl,
        List.getElem_append_left hjl]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        List.getElem_append_right (by omega)]; simp
  rw [h, natOfBits_append, natOfBits_replicate_false, mul_zero, add_zero]

private lemma natOfBits_bitPrefix_encode {n k : ℕ} (hk : (encodeBinaryNat n).length ≤ k) :
    natOfBits (bitPrefix (encodeBinaryNat n) k) = n := by
  rw [natOfBits_bitPrefix_of_length_le _ _ hk, natOfBits_encodeBinaryNat]

private lemma hba_bin :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat) unaryUnit)
      encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ (encodeBinaryNat q.1.1).getD q.2 false) :=
  pgetD (pfst.comp (pfst.comp encBinPoly)) psnd

private lemma hbb_bin :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat) unaryUnit)
      encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ (encodeBinaryNat q.1.2).getD q.2 false) :=
  pgetD (pfst.comp (psnd.comp encBinPoly)) psnd

private lemma hba_s :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat) unaryUnit)
        (id : List Bool → List Bool))
      encodeBool (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.1).getD q.1.2 false) :=
  pfst.comp hba_bin

private lemma hbb_s :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat) unaryUnit)
        (id : List Bool → List Bool))
      encodeBool (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.2).getD q.1.2 false) :=
  pfst.comp hbb_bin

private lemma hhead_s :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat) unaryUnit)
        (id : List Bool → List Bool))
      encodeBool (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.2.headD false) :=
  pheadD psnd

private lemma bool_if_mul_pow (x : Bool) (k : ℕ) :
    (if x then 1 else 0) * 2 ^ k = if x then 2 ^ k else 0 := by cases x <;> simp

private lemma pow_mul_bool_if (x : Bool) (k : ℕ) :
    2 ^ k * (if x then 1 else 0) = if x then 2 ^ k else 0 := by cases x <;> simp

private lemma bool_if_two_mul_pow (x : Bool) (k : ℕ) :
    (if x then 2 * 2 ^ k else 0) = 2 * (if x then 2 ^ k else 0) := by cases x <;> simp

end BinaryNatArith

/-- Binary addition `(a, b) ↦ a + b` under `encodeBinaryNat` is computable in polynomial time. -/
theorem computableInPolyTime_add_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 + p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let ba := (encodeBinaryNat q.1.1.1).getD q.1.2 false
    let bb := (encodeBinaryNat q.1.1.2).getD q.1.2 false
    let c := q.2.headD false
    ((ba && bb) || ((ba || bb) && c)) :: xor (xor ba bb) c :: q.2.tail
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id) id step :=
    pcons ((hba_s.and hbb_s).or ((hba_s.or hbb_s).and hhead_s))
      (pcons (pxor (pxor hba_s hbb_s) hhead_s) (ptail psnd))
  let bound : ℕ × ℕ → ℕ := fun p ↦ (encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length + 1
  have hbound : ComputableInPolyTime enc unaryUnit bound :=
    ((computableInPolyTime_length enc).comp computableInPolyTime_succ_unary).of_eq fun p ↦ by
      dsimp only [Function.comp_apply, bound]; rw [length_encodeProdList]
  have hinv : ∀ a b k, (iterUnary step (fun _ ↦ [false]) (a, b) k).length = k + 1 ∧
      natOfBits (iterUnary step (fun _ ↦ [false]) (a, b) k).tail.reverse +
        (if (iterUnary step (fun _ ↦ [false]) (a, b) k).headD false then 2 ^ k else 0) =
      natOfBits (bitPrefix (encodeBinaryNat a) k) +
        natOfBits (bitPrefix (encodeBinaryNat b) k) := by
    intro a b k; induction k with
    | zero => simp [bitPrefix]
    | succ k ih =>
      obtain ⟨hlen, hsum⟩ := ih; rw [iterUnary_succ]; dsimp only [step]
      set s := iterUnary step (fun _ ↦ [false]) (a, b) k
      set ba := (encodeBinaryNat a).getD k false; set bb := (encodeBinaryNat b).getD k false
      set c := s.headD false; have htl : s.tail.length = k := by simp [hlen]
      have hbit : (if xor (xor ba bb) c then 1 else 0) +
          2 * (if (ba && bb) || ((ba || bb) && c) then 1 else 0) =
          (if ba then 1 else 0) + (if bb then 1 else 0) + (if c then 1 else 0) := by
        cases ba <;> cases bb <;> cases c <;> rfl
      refine ⟨by simp [htl], ?_⟩
      simp only [List.tail_cons, List.headD_cons, List.reverse_cons, natOfBits_append,
        List.length_reverse, htl, natOfBits_cons, natOfBits_nil, mul_zero, add_zero, pow_succ']
      rw [natOfBits_bitPrefix_succ, natOfBits_bitPrefix_succ]
      have hmul := congrArg (· * 2 ^ k) hbit
      simp only [add_mul, mul_assoc, bool_if_mul_pow] at hmul
      simp only [pow_mul_bool_if, bool_if_two_mul_pow]; linarith
  have hiter := hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 2)
    fun ⟨a, b⟩ j hj ↦ by
      rw [(hinv a b j).1]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        enc, length_encodeProdList]; dsimp only [bound] at hj; omega
  refine ((prev (ptail hiter)).comp natOfBitsPoly).of_eq fun ⟨a, b⟩ ↦ ?_
  dsimp only [Function.comp_apply]; set N := bound (a, b)
  have hsum := (hinv a b N).2
  rw [natOfBits_bitPrefix_encode (by dsimp only [N, bound]; omega),
    natOfBits_bitPrefix_encode (by dsimp only [N, bound]; omega)] at hsum
  have ha_lt := (lt_two_pow_encodeBinaryNat a).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ (encodeBinaryNat b).length))
  have hb_lt := (lt_two_pow_encodeBinaryNat b).trans_le
    (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left (encodeBinaryNat b).length (encodeBinaryNat a).length))
  have hc0 : (iterUnary step (fun _ ↦ [false]) (a, b) N).headD false = false := by
    by_contra hc1
    have hcT : (iterUnary step (fun _ ↦ [false]) (a, b) N).headD false = true := by
      cases h : (iterUnary step (fun _ ↦ [false]) (a, b) N).headD false <;> simp_all
    rw [hcT, ite_eq_left rfl] at hsum
    have hpow : 2 ^ N = 2 * 2 ^ ((encodeBinaryNat a).length + (encodeBinaryNat b).length) := by
      dsimp only [N, bound]; rw [pow_succ']
    omega
  rw [hc0] at hsum; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsum; exact hsum

/-- Binary less-or-equal comparison `(a, b) ↦ decide (a ≤ b)` under `encodeBinaryNat` is
computable in polynomial time. -/
theorem computableInPolyTime_le_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let ba := (encodeBinaryNat q.1.1.1).getD q.1.2 false
    let bb := (encodeBinaryNat q.1.1.2).getD q.1.2 false
    [if ba == bb then q.2.headD false else bb]
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id) id step :=
    (ComputableInPolyTime.ite (hba_s.beq_bool hbb_s) hhead_s hbb_s).comp
      computableInPolyTime_list_encodeBool_to_list
  let bound : ℕ × ℕ → ℕ := fun p ↦ (encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length
  have hbound : ComputableInPolyTime enc unaryUnit bound :=
    (computableInPolyTime_length enc).of_eq fun p ↦ by simp [enc, bound]
  have hinv : ∀ a b k, iterUnary step (fun _ ↦ [true]) (a, b) k =
      [decide (natOfBits (bitPrefix (encodeBinaryNat a) k) ≤
        natOfBits (bitPrefix (encodeBinaryNat b) k))] := by
    intro a b k; induction k with
    | zero => simp [bitPrefix]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      have ha_lt := natOfBits_bitPrefix_lt (encodeBinaryNat a) k
      have hb_lt := natOfBits_bitPrefix_lt (encodeBinaryNat b) k
      rw [natOfBits_bitPrefix_succ, natOfBits_bitPrefix_succ]
      cases (encodeBinaryNat a).getD k false <;> cases (encodeBinaryNat b).getD k false <;>
        simp <;> omega
  have hiter := hbound.iterate_unary (pconst [true]) hstep (Polynomial.C 1) fun ⟨a, b⟩ j _ ↦ by
    rw [hinv a b j]; simp
  refine (pheadD hiter).of_eq fun ⟨a, b⟩ ↦ ?_; dsimp only [Function.comp_apply]
  rw [hinv a b (bound (a, b)), natOfBits_bitPrefix_encode (by dsimp only [bound]; omega),
    natOfBits_bitPrefix_encode (by dsimp only [bound]; omega)]; rfl

/-- Binary strict less-than comparison `(a, b) ↦ decide (a < b)` under `encodeBinaryNat` is
computable in polynomial time. -/
theorem computableInPolyTime_lt_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 < p.2)) := by
  refine ((psnd.prodMk pfst).comp computableInPolyTime_le_binary).not.of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a < b
  · simp [h, show ¬ b ≤ a by omega]
  · simp [h, show b ≤ a by omega]

/-- Binary equality test `(a, b) ↦ decide (a = b)` under `encodeBinaryNat` is computable in
polynomial time. -/
theorem computableInPolyTime_eq_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 = p.2)) := by
  refine (computableInPolyTime_le_binary.and
    ((psnd.prodMk pfst).comp computableInPolyTime_le_binary)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · simp [h]
  · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]; omega

/-- Binary truncated subtraction `(a, b) ↦ a - b` under `encodeBinaryNat` is computable in
polynomial time. -/
theorem computableInPolyTime_sub_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 - p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let ba := (encodeBinaryNat q.1.1.1).getD q.1.2 false
    let bb := (encodeBinaryNat q.1.1.2).getD q.1.2 false
    let bw := q.2.headD false
    ((!ba && (bb || bw)) || (bb && bw)) :: xor (xor ba bb) bw :: q.2.tail
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id) id step :=
    pcons ((hba_s.not.and (hbb_s.or hhead_s)).or (hbb_s.and hhead_s))
      (pcons (pxor (pxor hba_s hbb_s) hhead_s) (ptail psnd))
  let bound : ℕ × ℕ → ℕ := fun p ↦ (encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length
  have hbound : ComputableInPolyTime enc unaryUnit bound :=
    (computableInPolyTime_length enc).of_eq fun p ↦ by simp [enc, bound]
  have hinv : ∀ a b k, (iterUnary step (fun _ ↦ [false]) (a, b) k).length = k + 1 ∧
      natOfBits (iterUnary step (fun _ ↦ [false]) (a, b) k).tail.reverse +
        natOfBits (bitPrefix (encodeBinaryNat b) k) =
      natOfBits (bitPrefix (encodeBinaryNat a) k) +
        (if (iterUnary step (fun _ ↦ [false]) (a, b) k).headD false then 2 ^ k else 0) := by
    intro a b k; induction k with
    | zero => simp [bitPrefix]
    | succ k ih =>
      obtain ⟨hlen, hsum⟩ := ih; rw [iterUnary_succ]; dsimp only [step]
      set s := iterUnary step (fun _ ↦ [false]) (a, b) k
      set ba := (encodeBinaryNat a).getD k false; set bb := (encodeBinaryNat b).getD k false
      set bw := s.headD false; have htl : s.tail.length = k := by simp [hlen]
      have hbit : (if xor (xor ba bb) bw then 1 else 0) + (if bb then 1 else 0) +
          (if bw then 1 else 0) =
          (if ba then 1 else 0) + 2 * (if (!ba && (bb || bw)) || (bb && bw) then 1 else 0) := by
        cases ba <;> cases bb <;> cases bw <;> rfl
      refine ⟨by simp [htl], ?_⟩
      simp only [List.tail_cons, List.headD_cons, List.reverse_cons, natOfBits_append,
        List.length_reverse, htl, natOfBits_cons, natOfBits_nil, mul_zero, add_zero, pow_succ']
      rw [natOfBits_bitPrefix_succ, natOfBits_bitPrefix_succ]
      have hmul := congrArg (· * 2 ^ k) hbit
      simp only [add_mul, mul_assoc, bool_if_mul_pow] at hmul
      simp only [pow_mul_bool_if, bool_if_two_mul_pow]; linarith
  have hiter := hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1)
    fun ⟨a, b⟩ j hj ↦ by
      rw [(hinv a b j).1]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        enc, length_encodeProdList]; dsimp only [bound] at hj; omega
  refine (ComputableInPolyTime.ite computableInPolyTime_le_binary (pconst 0)
    ((prev (ptail hiter)).comp natOfBitsPoly)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hle : a ≤ b
  · simp [hle, Nat.sub_eq_zero_of_le hle]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
    set N := bound (a, b); have hsum := (hinv a b N).2
    rw [natOfBits_bitPrefix_encode (by dsimp only [N, bound]; omega),
      natOfBits_bitPrefix_encode (by dsimp only [N, bound]; omega)] at hsum
    have hlt := natOfBits_lt_two_pow (iterUnary step (fun _ ↦ [false]) (a, b) N).tail.reverse
    rw [show (iterUnary step (fun _ ↦ [false]) (a, b) N).tail.reverse.length = N by
      simp [(hinv a b N).1]] at hlt
    have hbw0 : (iterUnary step (fun _ ↦ [false]) (a, b) N).headD false = false := by
      by_contra hbw1
      have hbwT : (iterUnary step (fun _ ↦ [false]) (a, b) N).headD false = true := by
        cases h : (iterUnary step (fun _ ↦ [false]) (a, b) N).headD false <;> simp_all
      rw [hbwT, ite_eq_left rfl] at hsum; omega
    rw [hbw0] at hsum; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsum; omega

/-- Binary halving `n ↦ n / 2` under `encodeBinaryNat` is computable in polynomial time. -/
theorem computableInPolyTime_divTwo_binary :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat (fun n ↦ n / 2) :=
  reencode_target (ptail encBinPoly) fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn]; rfl

/-- Binary parity test `n ↦ decide (n % 2 = 1)` under `encodeBinaryNat` is computable in
polynomial time. -/
theorem computableInPolyTime_modTwo_binary :
    ComputableInPolyTime encodeBinaryNat encodeBool (fun n ↦ decide (n % 2 = 1)) :=
  (pheadD encBinPoly).of_eq fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn]; rfl

/-- Binary left-shift `(n, k) ↦ n * 2 ^ k` (`encodeBinaryNat × unaryUnit → encodeBinaryNat`) is
computable in polynomial time. -/
theorem computableInPolyTime_shiftLeft_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun p ↦ p.1 * 2 ^ p.2) := by
  have hrep : ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) id
      (fun p : ℕ × ℕ ↦ List.replicate p.2 false) :=
    (psnd.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  have happ : ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) id
      (fun p : ℕ × ℕ ↦ List.replicate p.2 false ++ encodeBinaryNat p.1) :=
    (hrep.prodMk (pfst.comp encBinPoly)).comp computableInPolyTime_list_append
  refine (happ.comp natOfBitsPoly).of_eq fun ⟨n, k⟩ ↦ ?_; dsimp only [Function.comp_apply]
  rw [natOfBits_append, natOfBits_replicate_false, List.length_replicate,
    natOfBits_encodeBinaryNat, zero_add, mul_comm]

/-- Binary multiplication `(a, b) ↦ a * b` under `encodeBinaryNat` is computable in polynomial
time. -/
theorem computableInPolyTime_mul_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 * p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    if (encodeBinaryNat q.1.1.2).getD q.1.2 false then
      encodeBinaryNat (natOfBits q.2 + q.1.1.1 * 2 ^ q.1.2)
    else q.2
  have hbit : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id) encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.2).getD q.1.2 false) :=
    pfst.comp hbb_bin
  have hshift : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id)
      encodeBinaryNat (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.1.1.1 * 2 ^ q.1.2) :=
    ((pfst.comp (pfst.comp pfst)).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_shiftLeft_binary
  have hadd : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id) id
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        encodeBinaryNat (natOfBits q.2 + q.1.1.1 * 2 ^ q.1.2)) :=
    (((psnd.comp natOfBitsPoly).prodMk hshift).comp computableInPolyTime_add_binary).comp encBinPoly
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.2).length) :=
    psnd.comp (computableInPolyTime_length encodeBinaryNat)
  have hinv : ∀ a b k, iterUnary step (fun _ ↦ []) (a, b) k =
      encodeBinaryNat (a * natOfBits (bitPrefix (encodeBinaryNat b) k)) := by
    intro a b k; induction k with
    | zero => simp [bitPrefix]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      rw [natOfBits_bitPrefix_succ, natOfBits_encodeBinaryNat]
      cases (encodeBinaryNat b).getD k false
      · simp
      · simp [mul_add]
  have hiter := hbound.iterate_unary (pconst []) (ComputableInPolyTime.ite hbit hadd psnd)
    Polynomial.X fun ⟨a, b⟩ j hj ↦ by
      rw [hinv a b j, Polynomial.eval_X]; dsimp only [enc]; rw [length_encodeProdList]
      have hb_lt : natOfBits (bitPrefix (encodeBinaryNat b) j) < 2 ^ (encodeBinaryNat b).length :=
        (natOfBits_bitPrefix_lt (encodeBinaryNat b) j).trans_le
          (Nat.pow_le_pow_right (by decide) hj)
      exact encodeBinaryNat_length_le_of_lt (by
        rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_encodeBinaryNat a) hb_lt)
  refine (hiter.comp natOfBitsPoly).of_eq fun ⟨a, b⟩ ↦ ?_; dsimp only [Function.comp_apply]
  rw [hinv a b (encodeBinaryNat b).length, natOfBits_bitPrefix_encode le_rfl,
    natOfBits_encodeBinaryNat]

/-- Computing binary bit-length `n ↦ (encodeBinaryNat n).length` in unary is computable in
polynomial time. -/
theorem computableInPolyTime_natBitLength_binary :
    ComputableInPolyTime encodeBinaryNat unaryUnit (fun n ↦ (encodeBinaryNat n).length) :=
  computableInPolyTime_length encodeBinaryNat

/-- Unary-to-binary natural number conversion `n ↦ n` from `unaryUnit` to `encodeBinaryNat` is
computable in polynomial time. -/
theorem computableInPolyTime_unaryToBinary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦
    encodeBinaryNat (natOfBits q.2 + 1)
  have henc :
      ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (((psnd.comp natOfBitsPoly).prodMk (pconst 1)).comp computableInPolyTime_add_binary).comp henc
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := by
    intro n k; induction k with
    | zero => simp
    | succ k ih => rw [iterUnary_succ, ih]; dsimp only [step]; rw [natOfBits_encodeBinaryNat]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary (pconst []) hstep
    Polynomial.X fun n j hj ↦ by
      rw [hinv n j, Polynomial.eval_X, length_unaryUnit]
      exact encodeBinaryNat_length_le_of_lt (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_right (by decide) hj))
  exact (hiter.comp natOfBitsPoly).of_eq fun n ↦ by
    dsimp only [Function.comp_apply, id_eq]; rw [hinv n n, natOfBits_encodeBinaryNat]

/-! ### Section 4: Polynomial-Time Binary `List ℕ` Operations -/

section BinaryListHelpers

private lemma enc_len_props (ds : List ℕ) : (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with | nil => simp | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds; rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega⟩

private lemma getD_enc_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length + 1) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with | zero => simp | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 1).2
  have hr1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hr2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0, by simpa using h1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr2⟩

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with | zero => simp | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private def elemIdx (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

private lemma elemIdx_cons_lt (d : ℕ) (ds : List ℕ) (p : ℕ)
    (hp : p ≤ (encodeBinaryNat d).length) : elemIdx (encodeBinaryNatList (d :: ds)) p = 0 := by
  rw [elemIdx, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq; rw [((getD_enc_cons d ds q).1 (by have := List.mem_range.mp hq; omega)).1]; simp

private lemma elemIdx_cons_shift (d : ℕ) (ds : List ℕ) (q : ℕ) :
    elemIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      1 + elemIdx (encodeBinaryNatList ds) q := by
  let m := (encodeBinaryNat d).length
  let f (r : ℕ) := !((encodeBinaryNatList (d :: ds)).getD (2 * r) false)
  have h1 : ((List.range m).filter f).length = 0 := elemIdx_cons_lt d ds m le_rfl
  have h2 : ([m].filter f).length = 1 := by
    simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons d ds 0).2.1,
      Bool.not_false]; rfl
  have h3 : (((List.range q).map (m + 1 + ·)).filter f).length =
      elemIdx (encodeBinaryNatList ds) q := by
    rw [elemIdx, List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun r _ ↦ by
      dsimp only [Function.comp_def, f, m]; rw [(getD_enc_cons d ds r).2.2.2.1]
  change ((List.range (m + 1 + q)).filter f).length = _
  rw [list_range_add (m + 1), List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append, h1, h2, h3]

private lemma half_len_bin :
    ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun ds ↦ (encodeBinaryNatList ds).length / 2) :=
  ((encBinListPoly.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
    (pconst 2)).comp computableInPolyTime_div_unary

private lemma sum_lt_two_pow_half_length (ds : List ℕ) :
    ds.sum < 2 ^ ((encodeBinaryNatList ds).length / 2) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [(enc_len_props ds).2 d, List.sum_cons]
    have hd := lt_two_pow_encodeBinaryNat d
    set m := (encodeBinaryNat d).length; set B := (encodeBinaryNatList ds).length / 2
    have h1 : 2 ^ m ≤ 2 ^ (max m B) := Nat.pow_le_pow_right (by decide) (le_max_left m B)
    have h2 : 2 ^ B ≤ 2 ^ (max m B) := Nat.pow_le_pow_right (by decide) (le_max_right m B)
    have h3 : 2 ^ (max m B + 1) ≤ 2 ^ (m + 1 + B) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ'] at h3; omega

private lemma maskedSum_eq_sum_range (ds : List ℕ) (mask : List Bool) :
    maskedSum ds mask true =
      ∑ i ∈ Finset.range ds.length, if mask.getD i false then ds.getD i 0 else 0 := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => rw [maskedSum_nil_right]; symm; exact Finset.sum_eq_zero fun i _ ↦ by simp
    | cons b bs =>
      rw [maskedSum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
        List.getD_cons_zero, ih bs]
      simp only [List.getD_cons_succ]; cases b <;> simp [add_comm]

private lemma sum_range_getD (ds : List ℕ) :
    ∑ i ∈ Finset.range ds.length, ds.getD i 0 = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, List.getD_cons_zero]
    simp only [List.getD_cons_succ, ih]; omega

private lemma list_range_succ_eq (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc List.range (n + 2) = List.range (n + 1) ++ [n + 1] := List.range_succ
      _ = 0 :: (List.range n).map (· + 1) ++ [n + 1] := by rw [ih]
      _ = 0 :: (List.range n ++ [n]).map (· + 1) := by simp
      _ = 0 :: (List.range (n + 1)).map (· + 1) := by rw [← List.range_succ]

end BinaryListHelpers

/-- Computing list length `List.length : List ℕ → ℕ` under `encodeBinaryNatList` is computable in
polynomial time. -/
theorem computableInPolyTime_length_binaryNatList :
    ComputableInPolyTime encodeBinaryNatList unaryUnit List.length := by
  refine (half_len_bin.count_lt
    (pgetD (pfst.comp encBinListPoly) (pmul (pconst 2) psnd)).not).of_eq fun ds ↦ ?_
  change elemIdx (encodeBinaryNatList ds) ((encodeBinaryNatList ds).length / 2) = ds.length
  induction ds with
  | nil => simp [elemIdx]
  | cons d ds ih => rw [(enc_len_props ds).2 d, elemIdx_cons_shift, ih, List.length_cons]; omega

/-- Indexed read `(ds, i) ↦ ds.getD i 0` under `encodeBinaryNatList` is computable in polynomial
time. -/
theorem computableInPolyTime_getD_binaryNatList :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun p ↦ p.1.getD p.2 0) := by
  let enc := encodeProdList encodeBinaryNatList unaryUnit; let encP := encodeProdList enc unaryUnit
  have hB : ComputableInPolyTime enc unaryUnit
      (fun p : List ℕ × ℕ ↦ (encodeBinaryNatList p.1).length / 2) := pfst.comp half_len_bin
  have hL : ComputableInPolyTime encP id (fun q : (List ℕ × ℕ) × ℕ ↦ encodeBinaryNatList q.1.1) :=
    (pfst.comp pfst).comp encBinListPoly
  have helemIdx : ComputableInPolyTime encP unaryUnit
      (fun q : (List ℕ × ℕ) × ℕ ↦ elemIdx (encodeBinaryNatList q.1.1) q.2) :=
    psnd.count_lt (pgetD (pfst.comp hL) (pmul (pconst 2) psnd)).not
  have hcond := (pgetD hL (pmul (pconst 2) psnd)).and (peq helemIdx (pfst.comp psnd))
  have hbit := pgetD hL (padd (pmul (pconst 2) psnd) (pconst 1))
  let pickPair (L : List Bool) (idx p : ℕ) : List Bool :=
    if L.getD (2 * p) false && decide (elemIdx L p = idx) then [L.getD (2 * p + 1) false] else []
  have hpoly := hB.build_flatMap_bool
    (ComputableInPolyTime.ite hcond (hbit.comp computableInPolyTime_list_encodeBool_to_list)
      (pconst []))
  refine reencode_target hpoly fun ⟨ds, idx⟩ ↦ ?_; dsimp only
  change encodeBinaryNat (ds.getD idx 0) =
    (List.range ((encodeBinaryNatList ds).length / 2)).flatMap
      (pickPair (encodeBinaryNatList ds) idx)
  induction ds generalizing idx with
  | nil => simp
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length; let B := (encodeBinaryNatList ds).length / 2
    let L := encodeBinaryNatList (d :: ds)
    rw [(enc_len_props ds).2 d, list_range_add (m + 1), List.range_succ,
      List.flatMap_append, List.flatMap_append]
    have hmid : [m].flatMap (pickPair L idx) = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pickPair, L, m,
        (getD_enc_cons d ds 0).2.1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases idx with
    | zero =>
      have hpre : (List.range m).flatMap (pickPair L 0) = encodeBinaryNat d := by
        have hrb : encodeBinaryNat d =
            (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false :=
          List.ext_getElem (by simp [m]) fun p hp _ ↦ by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
        have h1 : (List.range m).flatMap (pickPair L 0) =
            (List.range m).flatMap fun p ↦ [(encodeBinaryNat d).getD p false] :=
          List.flatMap_congr fun p hp ↦ by
            have hpm : p < m := List.mem_range.mp hp
            simp only [pickPair, L, ((getD_enc_cons d ds p).1 hpm).1,
              elemIdx_cons_lt d ds p (by omega), decide_true, Bool.and_self, ↓reduceIte,
              ((getD_enc_cons d ds p).1 hpm).2]
        have h2 : ∀ l : List ℕ, l.flatMap (fun p ↦ [(encodeBinaryNat d).getD p false]) =
            l.map fun p ↦ (encodeBinaryNat d).getD p false := fun l ↦ by
          induction l with | nil => rfl | cons _ _ ihx =>
            simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ihx]
        exact h1.trans ((h2 (List.range m)).trans hrb.symm)
      have hpost : ((List.range B).map (m + 1 + ·)).flatMap (pickPair L 0) = [] := by
        rw [List.flatMap_map, List.flatMap_eq_nil_iff]; intro q _
        dsimp only [Function.comp_def, pickPair, L, m]; rw [elemIdx_cons_shift]; simp
      rw [hpre, hmid, hpost, List.append_nil, List.append_nil]; rfl
    | succ idx' =>
      have hpre : (List.range m).flatMap (pickPair L (idx' + 1)) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro p hp
        have hpm : p < m := List.mem_range.mp hp
        dsimp only [pickPair, L]; rw [elemIdx_cons_lt d ds p (by omega)]; simp
      have hpost : ((List.range B).map (m + 1 + ·)).flatMap (pickPair L (idx' + 1)) =
          (List.range B).flatMap (pickPair (encodeBinaryNatList ds) idx') := by
        rw [List.flatMap_map]; refine List.flatMap_congr fun q _ ↦ ?_
        dsimp only [Function.comp_def, pickPair, L, m]
        rw [(getD_enc_cons d ds q).2.2.2.1, (getD_enc_cons d ds q).2.2.2.2, elemIdx_cons_shift]
        simp [show (1 + elemIdx (encodeBinaryNatList ds) q = idx' + 1) ↔
          (elemIdx (encodeBinaryNatList ds) q = idx') by omega]
      rw [hpre, hmid, hpost, List.nil_append, List.nil_append, ← ih idx']; rfl

/-- Computing `maskedSum ds mask true` under `encodeBinaryNatList × id` is computable in
polynomial time. -/
theorem computableInPolyTime_maskedSum_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList (id : List Bool → List Bool))
      encodeBinaryNat (fun p ↦ maskedSum p.1 p.2 true) := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  let step : ((List ℕ × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    if q.1.1.2.getD q.1.2 false then encodeBinaryNat (natOfBits q.2 + q.1.1.1.getD q.1.2 0)
    else q.2
  have hmask : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id) encodeBool
      (fun q : ((List ℕ × List Bool) × ℕ) × List Bool ↦ q.1.1.2.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp psnd)) (pfst.comp psnd)
  have helem : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id)
      encodeBinaryNat (fun q : ((List ℕ × List Bool) × ℕ) × List Bool ↦ q.1.1.1.getD q.1.2 0) :=
    ((pfst.comp (pfst.comp pfst)).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_getD_binaryNatList
  have hadd : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id) id
      (fun q : ((List ℕ × List Bool) × ℕ) × List Bool ↦
        encodeBinaryNat (natOfBits q.2 + q.1.1.1.getD q.1.2 0)) :=
    (((psnd.comp natOfBitsPoly).prodMk helem).comp computableInPolyTime_add_binary).comp encBinPoly
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List ℕ × List Bool ↦ p.1.length) :=
    pfst.comp computableInPolyTime_length_binaryNatList
  have hinv : ∀ ds mask k, iterUnary step (fun _ ↦ []) (ds, mask) k = encodeBinaryNat
      (∑ i ∈ Finset.range k, if mask.getD i false then ds.getD i 0 else 0) := by
    intro ds mask k; induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      rw [Finset.sum_range_succ, natOfBits_encodeBinaryNat]
      cases mask.getD k false <;> simp
  have hiter := hbound.iterate_unary (pconst []) (ComputableInPolyTime.ite hmask hadd psnd)
    Polynomial.X fun ⟨ds, mask⟩ j hj ↦ by
      rw [hinv ds mask j, Polynomial.eval_X]; dsimp only [enc]; rw [length_encodeProdList]
      have hsum_le : (∑ i ∈ Finset.range j, if mask.getD i false then ds.getD i 0 else 0) ≤
          ds.sum := by
        have h1 : (∑ i ∈ Finset.range j, if mask.getD i false then ds.getD i 0 else 0) ≤
            ∑ i ∈ Finset.range j, ds.getD i 0 :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        have h2 : (∑ i ∈ Finset.range j, ds.getD i 0) ≤
            ∑ i ∈ Finset.range ds.length, ds.getD i 0 :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hj)
        rw [sum_range_getD] at h2; exact h1.trans h2
      have hlt := hsum_le.trans_lt (sum_lt_two_pow_half_length ds)
      dsimp only; have hdiv := Nat.div_le_self (encodeBinaryNatList ds).length 2
      exact (encodeBinaryNat_length_le_of_lt hlt).trans (by omega)
  refine (hiter.comp natOfBitsPoly).of_eq fun ⟨ds, mask⟩ ↦ ?_; dsimp only [Function.comp_apply]
  rw [hinv ds mask ds.length, natOfBits_encodeBinaryNat, maskedSum_eq_sum_range]

/-- Binary list summation `List.sum : List ℕ → ℕ` under `encodeBinaryNatList` is computable in
polynomial time. -/
theorem computableInPolyTime_sum_binaryNatList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNat List.sum := by
  have hmask : ComputableInPolyTime encodeBinaryNatList id
      (fun ds : List ℕ ↦ List.replicate ds.length true) :=
    (computableInPolyTime_length_binaryNatList.prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  refine (((computableInPolyTime_id encodeBinaryNatList).prodMk hmask).comp
    computableInPolyTime_maskedSum_binary).of_eq fun ds ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  induction ds with | nil => simp | cons d ds ih =>
    simp [List.length_cons, List.replicate_succ, maskedSum_cons, ih]

/-- Building `(List.range (bound x)).map (fun i ↦ elem (x, i))` under `encodeBinaryNatList` from a
polynomial-time unary bound and polynomial-time binary element map. -/
theorem ComputableInPolyTime.build_binaryNatList {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {elem : α × ℕ → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (helem : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat elem) :
    ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ (List.range (bound x)).map (fun i ↦ elem (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  have hpair : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) id
      (fun q : List Bool × ℕ ↦ [true, q.1.getD q.2 false]) :=
    ((pconst true).prodMk
      (computableInPolyTime_list_getD.comp computableInPolyTime_list_encodeBool_to_list)).comp
      computableInPolyTime_list_cons
  have hdouble : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs : List Bool ↦ bs.flatMap fun b ↦ [true, b]) := by
    refine ((computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool
      hpair).of_eq fun bs ↦ ?_; dsimp only [id_eq]
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.length_cons, list_range_succ_eq, List.flatMap_cons, List.flatMap_map]
      simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [ih]; rfl
  have hpack : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs : List Bool ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]) :=
    (hdouble.prodMk (pconst [false, false])).comp computableInPolyTime_list_append
  have hchunk : ComputableInPolyTime (encodeProdList ea unaryUnit) id
      (fun q : α × ℕ ↦
        (encodeBinaryNat (elem q)).flatMap (fun b ↦ [true, b]) ++ [false, false]) :=
    (helem.comp encBinPoly).comp hpack
  refine reencode_target (hbound.build_flatMap_bool hchunk) fun x ↦ ?_
  rw [encodeBinaryNatList_def, List.flatMap_map]

/-! ### Section 5: Non-Vacuity Witness -/

private theorem binaryNat_witness :
    natOfBits [true, false, true, true] = 13 ∧
    natOfBits [false, true, false, true, false, false] = 10 ∧
    stripTrailingFalse [false, true, false, true, false, false] = [false, true, false, true] ∧
    stripTrailingFalse [false, false, false] = [] ∧
    encodeBinaryNat 13 = [true, false, true, true] ∧
    (encodeBinaryNat 13).length = 4 ∧
    (encodeBinaryNatList [13, 10]).length = 20 ∧
    maskedSum [13, 10, 7, 5] [true, false, true, false] true = 20 ∧
    ([13, 10, 7] : List ℕ).getD 1 0 = 10 ∧
    ([13, 10, 7] : List ℕ).sum = 30 := by
  have h13 : encodeBinaryNat 13 = [true, false, true, true] := by
    have h := (stripTrailingFalse_eq_encodeBinaryNat [true, false, true, true]).symm
    rw [show natOfBits [true, false, true, true] = 13 by rfl] at h
    exact h.trans (by decide)
  have h10 : encodeBinaryNat 10 = [false, true, false, true] := by
    have h := (stripTrailingFalse_eq_encodeBinaryNat [false, true, false, true]).symm
    rw [show natOfBits [false, true, false, true] = 10 by rfl] at h
    exact h.trans (by decide)
  refine ⟨rfl, rfl, by decide, by decide, h13, by rw [h13]; rfl, ?_, by simp, rfl, rfl⟩
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_cons, encodeBinaryNatList_nil, h13, h10]
  decide

end Computability
