module

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.CookLevin.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong $\mathrm{NP}$-Completeness, Unary List Encodings, and $3$-Partition

Develops strong $\mathrm{NP}$-hardness and strong $\mathrm{NP}$-completeness
(`Computability.IsStronglyNPHard`, `Computability.IsStronglyNPComplete`), prefix-free unary
natural-number list encodings (`Computability.encodeUnaryNatList`), polynomial-time unary-to-binary
conversion (`Computability.computableInPolyTime_unaryToBinaryNat`,
`Computability.computableInPolyTime_unaryToBinaryNatList`) built atop
`PaperLib.Computability.Complexity.BinaryNat`, and the canonical $3$-Partition decision problem
(`Computability.ThreePartitionInstance`, `Computability.threePartitionLanguage`) with unconditional
membership in `InNP` under both binary and unary encodings.

## Main declarations

- **Strong $\mathrm{NP}$-completeness**: `IsStronglyNPHard`, `IsStronglyNPComplete`,
  `IsStronglyNPComplete.inNP_binary`, `IsStronglyNPComplete.isNPHard_unary`,
  `IsStronglyNPComplete.inNP_unary`, `IsStronglyNPComplete.isNPComplete_unary`,
  `IsStronglyNPHard.of_threeSAT_reducible`, `IsStronglyNPComplete.of_threeSAT_reducible`,
  `IsStronglyNPComplete.of_threeSAT_reducible_with_binary`,
  `IsStronglyNPComplete.isNPComplete_binary`, `IsStronglyNPHard.of_manyOneReducible`,
  `IsStronglyNPComplete.of_manyOneReducible`, `IsStronglyNPComplete.of_manyOneReducible_unary`.
- **Unary `List ℕ` encodings & unary-to-binary conversion**: `encodeUnaryNatList`,
  `length_encodeUnaryNatList`, `encodeUnaryNatList_injective`, `unaryNatList_encode_id`,
  `computableInPolyTime_length_unaryNatList`, `computableInPolyTime_getD_unaryNatList`,
  `computableInPolyTime_unaryToBinaryNat`, `computableInPolyTime_unaryToBinaryNatList`.
- **$3$-Partition carrier, witnesses, & $\mathrm{NP}$ membership**: `ThreePartitionInstance`,
  `encodeUnaryThreePartition`, `encodeBinaryThreePartition`, `ThreePartitionInstance.IsWellFormed`,
  `ThreePartitionInstance.IsWellFormed.card_eq_three_of_sum_eq_bound`,
  `ThreePartitionInstance.IsSolution`, `ThreePartitionInstance.HasThreePartition`,
  `ThreePartitionInstance.hasThreePartition_iff_exists_finset_partition`,
  `threePartitionLanguage`, `yesWitnessThreePartition`, `noWitnessThreePartition`,
  `threePartitionLanguage_inNP_binary`, `threePartitionLanguage_inNP_unary`.

## References

* Keramat Hasani, Frank Werner, *Parallel Machine Scheduling with a Singler Server and
  Loading-Unloading Operations*, arXiv:2608.12087 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Strong $\mathrm{NP}$-Hardness and Strong $\mathrm{NP}$-Completeness -/

/-- Strong $\mathrm{NP}$-hardness of `L : Set α` relative to a unary encoding `eu`. -/
def IsStronglyNPHard {α υΓ : Type} (eu : α → List υΓ) (L : Set α) : Prop := IsNPHard eu L

lemma isStronglyNPHard_def {α υΓ : Type} (eu : α → List υΓ) (L : Set α) :
    IsStronglyNPHard eu L = IsNPHard eu L := rfl

@[simp, grind =] lemma isStronglyNPHard_iff {α υΓ : Type} {eu : α → List υΓ} {L : Set α} :
    IsStronglyNPHard eu L ↔ IsNPHard eu L := Iff.rfl

/-- Strong $\mathrm{NP}$-completeness of `L : Set α` relative to binary encoding `eb` and unary
encoding `eu`: `InNP eb L ∧ IsNPHard eu L`. -/
def IsStronglyNPComplete {α βΓ υΓ : Type} (eb : α → List βΓ) (eu : α → List υΓ) (L : Set α) :
    Prop := InNP eb L ∧ IsNPHard eu L

lemma isStronglyNPComplete_def {α βΓ υΓ : Type} (eb : α → List βΓ) (eu : α → List υΓ) (L : Set α) :
    IsStronglyNPComplete eb eu L = (InNP eb L ∧ IsNPHard eu L) := rfl

@[simp, grind =] lemma isStronglyNPComplete_iff {α βΓ υΓ : Type} {eb : α → List βΓ}
    {eu : α → List υΓ} {L : Set α} :
    IsStronglyNPComplete eb eu L ↔ InNP eb L ∧ IsNPHard eu L := Iff.rfl

theorem IsStronglyNPComplete.inNP_binary {α βΓ υΓ : Type} {eb : α → List βΓ} {eu : α → List υΓ}
    {L : Set α} (h : IsStronglyNPComplete eb eu L) : InNP eb L := h.1

theorem IsStronglyNPComplete.isNPHard_unary {α βΓ υΓ : Type} {eb : α → List βΓ}
    {eu : α → List υΓ} {L : Set α} (h : IsStronglyNPComplete eb eu L) : IsNPHard eu L := h.2

theorem IsStronglyNPComplete.isStronglyNPHard {α βΓ υΓ : Type} {eb : α → List βΓ}
    {eu : α → List υΓ} {L : Set α} (h : IsStronglyNPComplete eb eu L) :
    IsStronglyNPHard eu L := h.2

/-- Polynomial-time unary-to-binary conversion lifts `IsStronglyNPComplete` to `InNP eu`. -/
theorem IsStronglyNPComplete.inNP_unary {α βΓ υΓ : Type} {eb : α → List βΓ} {eu : α → List υΓ}
    {L : Set α} (h : IsStronglyNPComplete eb eu L) (hconv : ComputableInPolyTime eu eb id) :
    InNP eu L :=
  InNP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨id, hconv, fun _ ↦ Iff.rfl⟩) h.1

/-- Polynomial-time unary-to-binary conversion yields `IsNPComplete eu L`. -/
theorem IsStronglyNPComplete.isNPComplete_unary {α βΓ υΓ : Type} {eb : α → List βΓ}
    {eu : α → List υΓ} {L : Set α} (h : IsStronglyNPComplete eb eu L)
    (hconv : ComputableInPolyTime eu eb id) : IsNPComplete eu L :=
  isNPComplete_iff.mpr ⟨h.inNP_unary hconv, h.2⟩

/-- Transfer of `IsStronglyNPHard` from a unary reduction out of `threeSATLanguage`. -/
theorem IsStronglyNPHard.of_threeSAT_reducible {α υΓ : Type} [Finite υΓ] {eu : α → List υΓ}
    {L : Set α} (hred : PolyTimeManyOneReducible encodeThreeSAT eu threeSATLanguage L) :
    IsStronglyNPHard eu L := IsNPHard.of_threeSAT_reducible hred

/-- Transfer of `IsStronglyNPComplete` from `InNP eb L` and a unary reduction from 3-SAT. -/
theorem IsStronglyNPComplete.of_threeSAT_reducible {α βΓ υΓ : Type} [Finite υΓ]
    {eb : α → List βΓ} {eu : α → List υΓ} {L : Set α} (hNP : InNP eb L)
    (hred : PolyTimeManyOneReducible encodeThreeSAT eu threeSATLanguage L) :
    IsStronglyNPComplete eb eu L := ⟨hNP, IsNPHard.of_threeSAT_reducible hred⟩

/-- Simultaneous strong, unary, and binary $\mathrm{NP}$-completeness from a unary 3-SAT reduction
and polynomial-time unary-to-binary conversion. -/
theorem IsStronglyNPComplete.of_threeSAT_reducible_with_binary {α βΓ υΓ : Type}
    [Finite βΓ] [Finite υΓ] {eb : α → List βΓ} {eu : α → List υΓ} {L : Set α}
    (hNP : InNP eb L) (hconv : ComputableInPolyTime eu eb id)
    (hred : PolyTimeManyOneReducible encodeThreeSAT eu threeSATLanguage L) :
    IsStronglyNPComplete eb eu L ∧ IsNPComplete eu L ∧ IsNPComplete eb L := by
  have hstrong : IsStronglyNPComplete eb eu L := IsStronglyNPComplete.of_threeSAT_reducible hNP hred
  have hred_bin : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage L :=
    hred.trans (polyTimeManyOneReducible_iff.mpr ⟨id, hconv, fun _ ↦ Iff.rfl⟩)
  exact ⟨hstrong, hstrong.isNPComplete_unary hconv, IsNPComplete.of_threeSAT_reducible hNP hred_bin⟩

/-- Binary `IsNPComplete` consequence of unary 3-SAT reducibility and unary-to-binary conversion. -/
theorem IsStronglyNPComplete.isNPComplete_binary {α βΓ υΓ : Type} [Finite βΓ]
    {eb : α → List βΓ} {eu : α → List υΓ} {L : Set α} (h : IsStronglyNPComplete eb eu L)
    (hconv : ComputableInPolyTime eu eb id)
    (hred : PolyTimeManyOneReducible encodeThreeSAT eu threeSATLanguage L) :
    IsNPComplete eb L :=
  IsNPComplete.of_threeSAT_reducible h.1
    (hred.trans (polyTimeManyOneReducible_iff.mpr ⟨id, hconv, fun _ ↦ Iff.rfl⟩))

/-- Same-carrier upward transfer of `IsStronglyNPHard` along a unary Karp reduction. -/
theorem IsStronglyNPHard.of_manyOneReducible {α υΓ : Type} {eu : α → List υΓ} {L₁ L₂ : Set α}
    (hHard : IsStronglyNPHard eu L₁) (hRed : PolyTimeManyOneReducible eu eu L₁ L₂) :
    IsStronglyNPHard eu L₂ := IsNPHard.of_manyOneReducible hHard hRed

/-- Same-carrier upward transfer of `IsStronglyNPComplete` along a unary Karp reduction. -/
theorem IsStronglyNPComplete.of_manyOneReducible {α βΓ υΓ : Type} {eb : α → List βΓ}
    {eu : α → List υΓ} {L₁ L₂ : Set α} (hHard : IsStronglyNPHard eu L₁) (hNP₂ : InNP eb L₂)
    (hRed : PolyTimeManyOneReducible eu eu L₁ L₂) : IsStronglyNPComplete eb eu L₂ :=
  ⟨hNP₂, hHard.of_manyOneReducible hRed⟩

/-- Cross-carrier upward transfer of `IsStronglyNPComplete` along a unary Karp reduction. -/
theorem IsStronglyNPComplete.of_manyOneReducible_unary {α₁ α₂ υΓ₁ βΓ₂ υΓ₂ : Type} [Finite υΓ₂]
    {eu₁ : α₁ → List υΓ₁} {eb₂ : α₂ → List βΓ₂} {eu₂ : α₂ → List υΓ₂}
    {L₁ : Set α₁} {L₂ : Set α₂}
    (hSAT : PolyTimeManyOneReducible encodeThreeSAT eu₁ threeSATLanguage L₁)
    (hRed : PolyTimeManyOneReducible eu₁ eu₂ L₁ L₂) (hNP₂ : InNP eb₂ L₂) :
    IsStronglyNPComplete eb₂ eu₂ L₂ :=
  IsStronglyNPComplete.of_threeSAT_reducible hNP₂ (hSAT.trans hRed)

/-! ### Section 2: Unary `List ℕ` Encoding and Unary-to-Binary Conversion -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pnat [Finite αΓ] (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

/-- Prefix-free unary bit-string encoding of `List ℕ` concatenating `encodeUnaryNat` tokens. -/
def encodeUnaryNatList (ds : List ℕ) : List Bool := ds.flatMap encodeUnaryNat

lemma encodeUnaryNatList_def (ds : List ℕ) :
    encodeUnaryNatList ds = ds.flatMap encodeUnaryNat := rfl

@[simp, grind =] lemma encodeUnaryNatList_nil : encodeUnaryNatList [] = [] := rfl

@[simp, grind =] lemma encodeUnaryNatList_cons (d : ℕ) (ds : List ℕ) :
    encodeUnaryNatList (d :: ds) = encodeUnaryNat d ++ encodeUnaryNatList ds := rfl

@[simp, grind =] lemma encodeUnaryNatList_append (ds₁ ds₂ : List ℕ) :
    encodeUnaryNatList (ds₁ ++ ds₂) = encodeUnaryNatList ds₁ ++ encodeUnaryNatList ds₂ := by
  simp [encodeUnaryNatList]

/-- Exact bit-length of `encodeUnaryNatList ds`: `ds.length + ds.sum`. -/
@[simp, grind =] theorem length_encodeUnaryNatList (ds : List ℕ) :
    (encodeUnaryNatList ds).length = ds.length + ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [encodeUnaryNatList_cons, List.length_append, length_encodeUnaryNat, ih,
      List.length_cons, List.sum_cons]; omega

private lemma filterMap_false_encodeUnaryNatList (ds : List ℕ) :
    (encodeUnaryNatList ds).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ds.length := by
  induction ds with
  | nil => simp [unaryUnit_zero]
  | cons k ds ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [encodeUnaryNatList_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append,
      hrep, ih, List.length_cons, unaryUnit_succ]; rfl

/-- `encodeUnaryNatList` is injective on `List ℕ`. -/
theorem encodeUnaryNatList_injective : Function.Injective encodeUnaryNatList := by
  intro ds₁ ds₂ heq
  have hlen : ds₁.length = ds₂.length := by
    have h := congrArg (fun s ↦ (s.filterMap fun b ↦ if b then none else some ()).length) heq
    simpa [filterMap_false_encodeUnaryNatList] using h
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  simpa [encodeUnaryNatList_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂] using congrArg (fun s ↦ nthUnaryToken s i) heq

/-- Viewing `encodeUnaryNatList ds` directly as `List Bool` is computable in polynomial time. -/
theorem unaryNatList_encode_id :
    ComputableInPolyTime encodeUnaryNatList (id : List Bool → List Bool) encodeUnaryNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `ds.length` (in unary) from `encodeUnaryNatList ds` is computable in poly time. -/
theorem computableInPolyTime_length_unaryNatList :
    ComputableInPolyTime encodeUnaryNatList unaryUnit List.length :=
  (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
    fun ds ↦ (filterMap_false_encodeUnaryNatList ds).symm

/-- Indexed lookup `(ds, i) ↦ ds.getD i 0` (in unary) from `encodeUnaryNatList` is in FP. -/
theorem computableInPolyTime_getD_unaryNatList :
    ComputableInPolyTime (encodeProdList encodeUnaryNatList unaryUnit) unaryUnit
      (fun p ↦ p.1.getD p.2 0) :=
  (((pfst.comp unaryNatList_encode_id).prodMk psnd).comp computableInPolyTime_nthUnaryToken).of_eq
    fun ⟨ds, i⟩ ↦ nthUnaryToken_flatMap_encodeUnaryNat ds i

private lemma length_encodeBinaryNat_le_self (k : ℕ) : (encodeBinaryNat k).length ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [encodeBinaryNat_def]
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm0 : m ≠ 0 := by omega
        have hlen : (encodeBinaryNat m).length ≤ m := ih m (by omega)
        rw [Nat.bit0_bits m hm0, List.length_cons, ← encodeBinaryNat_def]
        omega
      · have hlen : (encodeBinaryNat m).length ≤ m := ih m (by omega)
        rw [Nat.bit1_bits m, List.length_cons, ← encodeBinaryNat_def]
        omega

/-- Unary-to-binary conversion for `ℕ` is computable in polynomial time. -/
theorem computableInPolyTime_unaryToBinaryNat :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let eid := (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList unaryUnit unaryUnit) eid
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (natOfBits p.2 + 1)
  have hcur : ComputableInPolyTime encS encodeBinaryNat
      (fun p : (ℕ × ℕ) × List Bool ↦ natOfBits p.2) :=
    (psnd.comp computableInPolyTime_stripTrailingFalse).of_encode_eq fun p ↦
      (stripTrailingFalse_eq_encodeBinaryNat p.2).symm
  have hstepP : ComputableInPolyTime encS eid step :=
    ((hcur.prodMk (pconst (eb := encodeBinaryNat) 1)).comp computableInPolyTime_add_binary).comp
      ((computableInPolyTime_id eid).reencode fun _ ↦ rfl)
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with
    | zero => simp [iterUnary_zero, encodeBinaryNat_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]; rw [natOfBits_encodeBinaryNat]
  refine ((computableInPolyTime_id unaryUnit).iterate_unary
    (pconst (eb := eid) []) hstepP Polynomial.X fun n j hj ↦ ?_).of_encode_eq
    fun n ↦ (hinv n n).symm
  rw [hinv n j, Polynomial.eval_X, length_unaryUnit]
  dsimp only [id_eq] at hj
  exact (length_encodeBinaryNat_le_self j).trans (by omega)

/-- Unary-to-binary conversion for `List ℕ` is computable in polynomial time. -/
theorem computableInPolyTime_unaryToBinaryNatList :
    ComputableInPolyTime encodeUnaryNatList encodeBinaryNatList id := by
  have helem : ComputableInPolyTime (encodeProdList encodeUnaryNatList unaryUnit) encodeBinaryNat
      (fun p ↦ p.1.getD p.2 0) :=
    computableInPolyTime_getD_unaryNatList.comp computableInPolyTime_unaryToBinaryNat
  refine (computableInPolyTime_length_unaryNatList.build_binaryNatList helem).of_eq fun ds ↦ ?_
  dsimp only [id_eq]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using hi), Option.getD_some]

/-! ### Section 3: Canonical $3$-Partition Carrier, Validity, and Unconditional `InNP` Membership -/

/-- A canonical instance of the $3$-Partition problem: a target triple count `numTriples` ($m$),
a target triple sum `bound` ($B$), and an item-weight list `items` ($a_0, \dots, a_{n-1}$). -/
@[ext] structure ThreePartitionInstance where
  /-- Target number of triples $m$. -/
  numTriples : ℕ
  /-- Target sum $B$ of each triple. -/
  bound : ℕ
  /-- List of item weights. -/
  items : List ℕ
  deriving DecidableEq, Repr

namespace ThreePartitionInstance
/-- Flattened natural-number list representation `m :: B :: items` of `I`. -/
def toNatList (I : ThreePartitionInstance) : List ℕ := I.numTriples :: I.bound :: I.items

lemma toNatList_def (I : ThreePartitionInstance) :
    I.toNatList = I.numTriples :: I.bound :: I.items := rfl

theorem toNatList_injective : Function.Injective toNatList := by
  intro ⟨m₁, B₁, a₁⟩ ⟨m₂, B₂, a₂⟩ h
  simp only [toNatList, List.cons.injEq] at h
  exact ThreePartitionInstance.ext h.1 h.2.1 h.2.2

/-- Well-formedness of a `ThreePartitionInstance`: `items.length = 3 * numTriples`, every item `a`
satisfies `0 < a`, `bound < 4 * a`, and `2 * a < bound`, and `items.sum = numTriples * bound`. -/
def IsWellFormed (I : ThreePartitionInstance) : Prop :=
  I.items.length = 3 * I.numTriples ∧
    (∀ a ∈ I.items, 0 < a ∧ I.bound < 4 * a ∧ 2 * a < I.bound) ∧
    I.items.sum = I.numTriples * I.bound

lemma isWellFormed_def (I : ThreePartitionInstance) :
    I.IsWellFormed = (I.items.length = 3 * I.numTriples ∧
      (∀ a ∈ I.items, 0 < a ∧ I.bound < 4 * a ∧ 2 * a < I.bound) ∧
      I.items.sum = I.numTriples * I.bound) := rfl

@[simp, grind =] lemma isWellFormed_iff {I : ThreePartitionInstance} :
    I.IsWellFormed ↔ I.items.length = 3 * I.numTriples ∧
      (∀ a ∈ I.items, 0 < a ∧ I.bound < 4 * a ∧ 2 * a < I.bound) ∧
      I.items.sum = I.numTriples * I.bound := Iff.rfl

instance instDecidableIsWellFormed (I : ThreePartitionInstance) : Decidable I.IsWellFormed :=
  inferInstanceAs (Decidable (I.items.length = 3 * I.numTriples ∧
    (∀ a ∈ I.items, 0 < a ∧ I.bound < 4 * a ∧ 2 * a < I.bound) ∧
    I.items.sum = I.numTriples * I.bound))

/-- Automatic cardinality-`3` property: in any well-formed `ThreePartitionInstance` with
`1 ≤ I.numTriples`, every index subset `S` summing to `I.bound` has cardinality `3`. -/
theorem IsWellFormed.card_eq_three_of_sum_eq_bound {I : ThreePartitionInstance}
    (hI : I.IsWellFormed) (hm : 1 ≤ I.numTriples) {S : Finset (Fin I.items.length)}
    (hsum : ∑ i ∈ S, I.items[i.val] = I.bound) : S.card = 3 := by
  have hlen : 0 < I.items.length := by rw [hI.1]; omega
  have ha0 := hI.2.1 (I.items[0]'hlen) (List.getElem_mem hlen)
  by_contra hne
  rcases (by omega : S.card ≤ 2 ∨ 4 ≤ S.card) with hle2 | hge4
  · have hub : ∑ i ∈ S, 2 * I.items[i.val] ≤ ∑ _ ∈ S, (I.bound - 1) :=
      Finset.sum_le_sum fun i _ ↦ by have := hI.2.1 I.items[i.val] (List.getElem_mem i.isLt); omega
    rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hub
    have := Nat.mul_le_mul_right (I.bound - 1) hle2; omega
  · have hlb : ∑ _ ∈ S, (I.bound + 1) ≤ ∑ i ∈ S, 4 * I.items[i.val] :=
      Finset.sum_le_sum fun i _ ↦ by have := hI.2.1 I.items[i.val] (List.getElem_mem i.isLt); omega
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hsum] at hlb
    have := Nat.mul_le_mul_right (I.bound + 1) hge4; omega

/-- Predicate asserting that `g : Fin I.items.length → Fin I.numTriples` partitions `I.items` into
`I.numTriples` fibers of cardinality `3` and sum `I.bound`. -/
def IsSolution (I : ThreePartitionInstance) (g : Fin I.items.length → Fin I.numTriples) : Prop :=
  ∀ j : Fin I.numTriples,
    (Finset.univ.filter (fun i ↦ g i = j)).card = 3 ∧
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), I.items[i.val] = I.bound

lemma isSolution_def (I : ThreePartitionInstance) (g : Fin I.items.length → Fin I.numTriples) :
    I.IsSolution g = ∀ j : Fin I.numTriples,
      (Finset.univ.filter (fun i ↦ g i = j)).card = 3 ∧
        ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), I.items[i.val] = I.bound := rfl

@[simp, grind =] lemma isSolution_iff {I : ThreePartitionInstance}
    {g : Fin I.items.length → Fin I.numTriples} :
    I.IsSolution g ↔ ∀ j : Fin I.numTriples,
      (Finset.univ.filter (fun i ↦ g i = j)).card = 3 ∧
        ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), I.items[i.val] = I.bound := Iff.rfl

instance instDecidableIsSolution (I : ThreePartitionInstance)
    (g : Fin I.items.length → Fin I.numTriples) : Decidable (I.IsSolution g) :=
  inferInstanceAs (Decidable (∀ j : Fin I.numTriples,
    (Finset.univ.filter (fun i ↦ g i = j)).card = 3 ∧
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), I.items[i.val] = I.bound))

/-- Existence of a $3$-partition solution for `I`. -/
def HasThreePartition (I : ThreePartitionInstance) : Prop :=
  ∃ g : Fin I.items.length → Fin I.numTriples, I.IsSolution g

lemma hasThreePartition_def (I : ThreePartitionInstance) :
    I.HasThreePartition = ∃ g : Fin I.items.length → Fin I.numTriples, I.IsSolution g := rfl

@[simp, grind =] lemma hasThreePartition_iff {I : ThreePartitionInstance} :
    I.HasThreePartition ↔ ∃ g : Fin I.items.length → Fin I.numTriples, I.IsSolution g := Iff.rfl

instance instDecidableHasThreePartition (I : ThreePartitionInstance) :
    Decidable I.HasThreePartition :=
  inferInstanceAs (Decidable (∃ g : Fin I.items.length → Fin I.numTriples, I.IsSolution g))

/-- Equivalence between `HasThreePartition` and existence of `m` pairwise disjoint `3`-element
index subsets covering `Finset.univ` with each subset summing to `I.bound`. -/
theorem hasThreePartition_iff_exists_finset_partition (I : ThreePartitionInstance) :
    I.HasThreePartition ↔
      ∃ A : Fin I.numTriples → Finset (Fin I.items.length),
        Pairwise (fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂)) ∧
        Finset.univ.biUnion A = Finset.univ ∧
        ∀ j : Fin I.numTriples, (A j).card = 3 ∧ ∑ i ∈ A j, I.items[i.val] = I.bound := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun j ↦ Finset.univ.filter (fun i ↦ g i = j), fun j₁ j₂ hne ↦ ?_, by ext i; simp, hg⟩
    exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hi₁.symm.trans hi₂)
  · rintro ⟨A, hdisj, huniv, hcard_sum⟩
    have hex : ∀ i : Fin I.items.length, ∃ j : Fin I.numTriples, i ∈ A j := fun i ↦ by
      have hi : i ∈ Finset.univ.biUnion A := huniv.symm ▸ Finset.mem_univ i
      simpa using hi
    let g : Fin I.items.length → Fin I.numTriples := fun i ↦ Classical.choose (hex i)
    have hg_mem : ∀ i, i ∈ A (g i) := fun i ↦ Classical.choose_spec (hex i)
    refine ⟨g, fun j ↦ ?_⟩
    have hfib : Finset.univ.filter (fun i ↦ g i = j) = A j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h ▸ hg_mem i, fun hij ↦ by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hg_mem i) hij⟩
    rw [hfib]; exact hcard_sum j
end ThreePartitionInstance

/-- Prefix-free unary encoding of a `ThreePartitionInstance`. -/
def encodeUnaryThreePartition (I : ThreePartitionInstance) : List Bool :=
  encodeUnaryNatList I.toNatList

lemma encodeUnaryThreePartition_def (I : ThreePartitionInstance) :
    encodeUnaryThreePartition I = encodeUnaryNatList I.toNatList := rfl

/-- Compact binary encoding of a `ThreePartitionInstance`. -/
def encodeBinaryThreePartition (I : ThreePartitionInstance) : List Bool :=
  encodeBinaryNatList I.toNatList

lemma encodeBinaryThreePartition_def (I : ThreePartitionInstance) :
    encodeBinaryThreePartition I = encodeBinaryNatList I.toNatList := rfl

theorem encodeUnaryThreePartition_injective : Function.Injective encodeUnaryThreePartition :=
  encodeUnaryNatList_injective.comp ThreePartitionInstance.toNatList_injective

theorem encodeBinaryThreePartition_injective : Function.Injective encodeBinaryThreePartition :=
  encodeBinaryNatList_injective.comp ThreePartitionInstance.toNatList_injective

/-- Polynomial-time unary-to-binary conversion for `ThreePartitionInstance`. -/
theorem computableInPolyTime_unaryToBinary_threePartition :
    ComputableInPolyTime encodeUnaryThreePartition encodeBinaryThreePartition id := by
  rcases computableInPolyTime_iff.mp computableInPolyTime_unaryToBinaryNatList with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ M.outputsFun I.toNatList }⟩

/-- The canonical $3$-Partition decision language: well-formed instances admitting a
$3$-partition. -/
def threePartitionLanguage : Set ThreePartitionInstance :=
  {I | I.IsWellFormed ∧ I.HasThreePartition}

lemma threePartitionLanguage_def :
    threePartitionLanguage =
      {I : ThreePartitionInstance | I.IsWellFormed ∧ I.HasThreePartition} := rfl

@[simp, grind =] lemma mem_threePartitionLanguage_iff {I : ThreePartitionInstance} :
    I ∈ threePartitionLanguage ↔ I.IsWellFormed ∧ I.HasThreePartition := Iff.rfl

/-- Concrete positive $3$-Partition witness: `m = 2`, `B = 12`, `items = [4, 4, 4, 4, 4, 4]`. -/
def yesWitnessThreePartition : ThreePartitionInstance := ⟨2, 12, [4, 4, 4, 4, 4, 4]⟩

/-- Concrete negative well-formed $3$-Partition witness: `m = 2`, `B = 15`,
`items = [4, 4, 6, 6, 4, 6]`. -/
def noWitnessThreePartition : ThreePartitionInstance := ⟨2, 15, [4, 4, 6, 6, 4, 6]⟩

theorem yesWitnessThreePartition_isWellFormed : yesWitnessThreePartition.IsWellFormed := by decide

theorem noWitnessThreePartition_isWellFormed : noWitnessThreePartition.IsWellFormed := by decide

theorem yesWitnessThreePartition_mem : yesWitnessThreePartition ∈ threePartitionLanguage := by
  refine ⟨yesWitnessThreePartition_isWellFormed,
    fun i ↦ ⟨i.val / 3, by change i.val / 3 < 2; have hi : i.val < 6 := i.isLt; omega⟩, ?_⟩
  decide

theorem noWitnessThreePartition_not_mem : noWitnessThreePartition ∉ threePartitionLanguage := by
  rintro ⟨_, g, hg⟩
  have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ g i = ⟨0, by decide⟩),
      noWitnessThreePartition.items[i.val] = 15 := (hg ⟨0, by decide⟩).2
  have heven : ∀ i : Fin noWitnessThreePartition.items.length,
      noWitnessThreePartition.items[i.val] % 2 = 0 := by decide +revert
  have hsum_even : (∑ i ∈ Finset.univ.filter (fun i ↦ g i = ⟨0, by decide⟩),
      noWitnessThreePartition.items[i.val]) % 2 = 0 := by
    rw [Finset.sum_nat_mod]; simp [heven]
  rw [h0] at hsum_even; exact absurd hsum_even (by decide)

theorem exists_mem_and_not_mem_threePartitionLanguage :
    ∃ I₁ I₂ : ThreePartitionInstance,
      I₁.IsWellFormed ∧ I₂.IsWellFormed ∧
        I₁ ∈ threePartitionLanguage ∧ I₂ ∉ threePartitionLanguage :=
  ⟨yesWitnessThreePartition, noWitnessThreePartition, yesWitnessThreePartition_isWellFormed,
    noWitnessThreePartition_isWellFormed, yesWitnessThreePartition_mem,
    noWitnessThreePartition_not_mem⟩

private lemma filter_range_length_eq_card {n m : ℕ} (f : ℕ → ℕ) (g : Fin n → Fin m)
    (hfg : ∀ i : Fin n, f i.val = (g i).val) (j : Fin m) :
    ((List.range n).filter (fun k ↦ decide (f k = j.val))).length =
      (Finset.univ.filter (fun i : Fin n ↦ g i = j)).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun k hk ↦ ⟨k, List.mem_range.mp (List.mem_filter.mp
      (List.mem_toFinset.mp hk)).1⟩) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by simpa using h)
    (fun i hi ↦ ⟨i.val, ?_, rfl⟩)
  · rcases List.mem_filter.mp (List.mem_toFinset.mp hk) with ⟨hk_lt, hk'⟩
    rw [decide_eq_true_eq, hfg ⟨k, List.mem_range.mp hk_lt⟩] at hk'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hk'⟩
  · rw [List.mem_toFinset, List.mem_filter]
    have hi' : (g i).val = j.val := congrArg Fin.val (Finset.mem_filter.mp hi).2
    exact ⟨List.mem_range.mpr i.isLt, decide_eq_true (by rw [hfg i, hi'])⟩

/-- `threePartitionLanguage` belongs unconditionally to `InNP encodeBinaryThreePartition`. -/
theorem threePartitionLanguage_inNP_binary :
    InNP encodeBinaryThreePartition threePartitionLanguage := by
  let eid := (id : List Bool → List Bool)
  let enc := encodeProdList encodeBinaryThreePartition eid
  let encI := encodeProdList enc unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  have hList : ComputableInPolyTime encodeBinaryThreePartition encodeBinaryNatList
      ThreePartitionInstance.toNatList := (computableInPolyTime_id eid).reencode fun _ ↦ rfl
  have hItemsLen : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.items.length) :=
    (psub ((pfst.comp hList).comp computableInPolyTime_length_binaryNatList) (pnat 2)).of_eq
      fun ⟨_, _⟩ ↦ by simp [ThreePartitionInstance.toNatList]
  have hm0 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.items.length / 3) :=
    pdiv hItemsLen (pnat 3)
  have hItemAt {α αΓ : Type} {ea : α → List αΓ}
      {fI : α → ThreePartitionInstance} {idx : α → ℕ}
      (hfI : ComputableInPolyTime ea encodeBinaryThreePartition fI)
      (hidx : ComputableInPolyTime ea unaryUnit idx) :
      ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fI x).toNatList.getD (idx x) 0) :=
    ((hfI.comp hList).prodMk hidx).comp computableInPolyTime_getD_binaryNatList
  have hmVal := hItemAt (ea := enc) pfst (pnat 0)
  have hBVal := hItemAt (ea := enc) pfst (pnat 1)
  have hLenMod3 := peq (pmod hItemsLen (pnat 3)) (pnat 0)
  have hmMatch := (hmVal.prodMk (hm0.comp computableInPolyTime_unaryToBinaryNat)).comp
    computableInPolyTime_eq_binary
  have haValI := hItemAt (ea := encI) (pfst.comp pfst) (padd psnd (pnat 2))
  have hBValI : ComputableInPolyTime encI encodeBinaryNat
      (fun q : (ThreePartitionInstance × List Bool) × ℕ ↦
        q.1.1.toNatList.getD 1 0) := pfst.comp hBVal
  have hPosI := ((pconst (ea := encI) (eb := encodeBinaryNat) 0).prodMk haValI).comp
    computableInPolyTime_lt_binary
  have h4aI := ((pconst (ea := encI) (eb := encodeBinaryNat) 4).prodMk haValI).comp
    computableInPolyTime_mul_binary
  have hLowerI := (hBValI.prodMk h4aI).comp computableInPolyTime_lt_binary
  have h2aI := ((pconst (ea := encI) (eb := encodeBinaryNat) 2).prodMk haValI).comp
    computableInPolyTime_mul_binary
  have hUpperI := (h2aI.prodMk hBValI).comp computableInPolyTime_lt_binary
  have hAllBounds := hItemsLen.forall_lt ((hPosI.and hLowerI).and hUpperI)
  have hItemsSum := (hItemsLen.build_binaryNatList haValI).comp
    computableInPolyTime_sum_binaryNatList
  have hTargetProd := (((hm0.comp computableInPolyTime_unaryToBinaryNat).prodMk hBVal).comp
    computableInPolyTime_mul_binary)
  have hSumEq := (hItemsSum.prodMk hTargetProd).comp computableInPolyTime_eq_binary
  have hwTokI : ComputableInPolyTime encI unaryUnit
      (fun q : (ThreePartitionInstance × List Bool) × ℕ ↦ nthUnaryToken q.1.2 q.2) :=
    ((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_nthUnaryToken
  have hTokBound := hItemsLen.forall_lt (plt hwTokI (pfst.comp hm0))
  have hwTokIJ : ComputableInPolyTime encIJ unaryUnit
      (fun r : ((ThreePartitionInstance × List Bool) × ℕ) × ℕ ↦ nthUnaryToken r.1.1.2 r.2) :=
    (((pfst.comp pfst).comp psnd).prodMk psnd).comp computableInPolyTime_nthUnaryToken
  have hHitIJ := peq hwTokIJ (pfst.comp psnd)
  have hBinCard := (pfst.comp hItemsLen).count_lt hHitIJ
  have haValIJ := hItemAt (ea := encIJ) ((pfst.comp pfst).comp pfst) (padd psnd (pnat 2))
  have hBinTermIJ := ComputableInPolyTime.ite hHitIJ haValIJ (pconst (eb := encodeBinaryNat) 0)
  have hBinSum := ((pfst.comp hItemsLen).build_binaryNatList hBinTermIJ).comp
    computableInPolyTime_sum_binaryNatList
  have hBinsOk := hm0.forall_lt ((peq hBinCard (pnat 3)).and
    ((hBinSum.prodMk hBValI).comp computableInPolyTime_eq_binary))
  have hV := (((((hLenMod3.and hmMatch).and hAllBounds).and hSumEq).and hTokBound).and hBinsOk)
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2, _, hV, fun I ↦ ?_⟩
  have hget_item : ∀ (k : ℕ) (hk : k < I.items.length),
      I.toNatList.getD (k + 2) 0 = I.items[k]'hk := fun k hk ↦ by
    simp [ThreePartitionInstance.toNatList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk]
  have hmap_items :
      (List.range I.items.length).map (fun i ↦ I.toNatList.getD (i + 2) 0) = I.items := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    exact hget_item i (by simpa using hi)
  have hsum_map : ∀ (n : ℕ) (f : ℕ → ℕ),
      ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := fun n f ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_singleton, ih, Finset.sum_range_succ]
  constructor
  · rintro ⟨hvalid, g, hg⟩
    have hm_eq : I.items.length / 3 = I.numTriples := by rw [hvalid.1]; omega
    let wList : List ℕ := (List.finRange I.items.length).map fun i ↦ (g i).val
    let w : List Bool := encodeUnaryNatList wList
    have hw_len : w.length ≤ (Polynomial.X ^ 2 : Polynomial ℕ).eval
        (encodeBinaryThreePartition I).length := by
      have hsum_le : wList.sum ≤ I.items.length * I.numTriples :=
        (List.sum_le_length_nsmul wList I.numTriples fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact (g i).isLt.le).trans
          (by simp [wList])
      have henc_ge : 3 * I.numTriples + 2 ≤ (encodeBinaryThreePartition I).length := by
        have h := length_le_length_encodeBinaryNatList I.toNatList
        rw [ThreePartitionInstance.toNatList_def, List.length_cons, List.length_cons, hvalid.1] at h
        exact h
      rw [length_encodeUnaryNatList, show wList.length = I.items.length by simp [wList]]
      simp only [Polynomial.eval_pow, Polynomial.eval_X]; nlinarith [hvalid.1]
    have hw_tok : ∀ i : Fin I.items.length, nthUnaryToken w i.val = (g i).val := fun i ↦ by
      rw [show w = wList.flatMap encodeUnaryNat from rfl, nthUnaryToken_flatMap_encodeUnaryNat,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [wList])]
      simp [wList]
    refine ⟨w, hw_len, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Function.comp_apply, id_eq, hmap_items, hm_eq]
    refine ⟨⟨⟨⟨⟨by rw [hvalid.1]; omega, rfl⟩, fun i hi ↦ ?_⟩, ?_⟩, fun i hi ↦ ?_⟩, fun j hj ↦ ?_⟩
    · have hbounds := hvalid.2.1 (I.items[i]'hi) (List.getElem_mem hi)
      rw [hget_item i hi, show I.toNatList.getD 1 0 = I.bound from rfl]; omega
    · rw [show I.toNatList.getD 1 0 = I.bound from rfl, hvalid.2.2]
    · rw [hw_tok ⟨i, hi⟩]; exact (g ⟨i, hi⟩).isLt
    · obtain ⟨hcard, hsum⟩ := hg ⟨j, hj⟩
      refine ⟨(filter_range_length_eq_card _ g hw_tok ⟨j, hj⟩).trans hcard, ?_⟩
      rw [show I.toNatList.getD 1 0 = I.bound from rfl, ← hsum, hsum_map, Finset.sum_filter,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hw_tok i]
      by_cases hij : (g i).val = j
      · rw [ite_eq_left hij, ite_eq_left (Fin.ext hij), hget_item i.val i.isLt]
      · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (congrArg Fin.val h))]
  · rintro ⟨w, _, hVw⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Function.comp_apply, id_eq, hmap_items] at hVw
    obtain ⟨⟨⟨⟨⟨hmod3, hm_eq⟩, hbounds⟩, hsum_tot⟩, htok_lt⟩, hbins⟩ := hVw
    have hm_val : I.numTriples = I.items.length / 3 := hm_eq
    have hvalid : I.IsWellFormed := by
      refine ⟨by omega, fun a ha ↦ ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have hb := hbounds i hi
        rw [hget_item i hi, show I.toNatList.getD 1 0 = I.bound from rfl] at hb; omega
      · rw [← hm_val, show I.toNatList.getD 1 0 = I.bound from rfl] at hsum_tot
        exact hsum_tot
    let g : Fin I.items.length → Fin I.numTriples := fun i ↦
      ⟨nthUnaryToken w i.val, hm_val ▸ htok_lt i.val i.isLt⟩
    refine ⟨hvalid, g, fun j ↦ ?_⟩
    obtain ⟨hcard, hsum⟩ := hbins j.val (hm_val ▸ j.isLt)
    refine ⟨(filter_range_length_eq_card _ g (fun _ ↦ rfl) j).symm.trans hcard, ?_⟩
    rw [show I.toNatList.getD 1 0 = I.bound from rfl] at hsum
    rw [← hsum, hsum_map, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : nthUnaryToken w i.val = j.val
    · rw [ite_eq_left hij, ite_eq_left (Fin.ext hij), hget_item i.val i.isLt]
    · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (congrArg Fin.val h))]

/-- `threePartitionLanguage` belongs unconditionally to `InNP encodeUnaryThreePartition`. -/
theorem threePartitionLanguage_inNP_unary :
    InNP encodeUnaryThreePartition threePartitionLanguage :=
  InNP.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨id, computableInPolyTime_unaryToBinary_threePartition, fun _ ↦ Iff.rfl⟩)
    threePartitionLanguage_inNP_binary

end Computability
