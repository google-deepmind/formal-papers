module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Pair Subset Sum, $\mathrm{NP}$ Membership, and Unconditional $\mathrm{NP}$-Completeness

Formalizes the pair-encoded binary Subset Sum decision problem
(`Computability.SubsetSumPairInstance`, `Computability.subsetSumPairLanguage`) and its strictly
positive restriction (`Computability.posSubsetSumPairLanguage`) under
`Computability.encodeSubsetSumPair`, establishes unconditional `InNP` membership via unary-encoded
column-carry verification, constructs Karp's base-8 zero-carry polynomial-time reduction
`Computability.threeSATToSubsetSumPair`, and proves unconditional $\mathrm{NP}$-completeness.

## Main declarations

- **Carriers, encoding, & witnesses**: `SubsetSumPairInstance`, `encodeSubsetSumPair`,
  `encodeSubsetSumPair_injective`, `subsetSumPairLanguage`,
  `mem_subsetSumPairLanguage_iff_exists_mask`, `posSubsetSumPairLanguage`,
  `yesWitnessSubsetSumPair`, `noWitnessSubsetSumPair`,
  `exists_mem_and_not_mem_subsetSumPairLanguage`,
  `exists_mem_and_not_mem_posSubsetSumPairLanguage`.
- **Unconditional $\mathrm{NP}$ membership**: `subsetSumPairLanguage_inNP`,
  `posSubsetSumPairLanguage_inNP`.
- **Karp reduction & $\mathrm{NP}$-completeness**: `threeSATToSubsetSumPair`,
  `threeSATToSubsetSumPair_mem_subsetSumPairLanguage_iff`,
  `threeSATToSubsetSumPair_mem_posSubsetSumPairLanguage_iff`,
  `computableInPolyTime_threeSATToSubsetSumPair`,
  `polyTimeManyOneReducible_threeSAT_posSubsetSumPair`,
  `polyTimeManyOneReducible_posSubsetSumPair_subsetSumPair`,
  `polyTimeManyOneReducible_threeSAT_subsetSumPair`, `posSubsetSumPairLanguage_isNPHard`,
  `posSubsetSumPairLanguage_isNPComplete`, `subsetSumPairLanguage_isNPHard`,
  `subsetSumPairLanguage_isNPComplete`, `inP_posSubsetSumPairLanguage_iff_eq`,
  `inP_subsetSumPairLanguage_iff_eq`, `threeSATToSubsetSumPair_satWitness_mem`,
  `threeSATToSubsetSumPair_unsatWitness_not_mem`.

## Formalization notes
None.

## References

* René Brandenberg, Paul Stursberg, *Extremal solutions for Network Flow with Differential
  Constraints -- A Generalization of Spanning Trees*, arXiv:2308.07396 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Carrier, Binary Encoding, Languages, and Non-Vacuity Witnesses -/

/-- Canonical carrier for Subset Sum: weight list `xs : List ℕ` paired with target `T : ℕ`. -/
abbrev SubsetSumPairInstance : Type := List ℕ × ℕ
/-- Canonical binary encoding of `(xs, T) : SubsetSumPairInstance`, pairing the 2-bit-delimited
binary list encoding `encodeBinaryNatList xs` with `encodeBinaryNat T` via `encodeProdList`. -/
def encodeSubsetSumPair : SubsetSumPairInstance → List (Bool ⊕ Bool) :=
  encodeProdList encodeBinaryNatList encodeBinaryNat
lemma encodeSubsetSumPair_def (I : SubsetSumPairInstance) :
    encodeSubsetSumPair I = encodeProdList encodeBinaryNatList encodeBinaryNat I := rfl
@[simp, grind =] lemma encodeSubsetSumPair_apply (xs : List ℕ) (T : ℕ) :
    encodeSubsetSumPair (xs, T) =
      (encodeBinaryNatList xs).map Sum.inl ++ (encodeBinaryNat T).map Sum.inr :=
  encodeProdList_apply encodeBinaryNatList encodeBinaryNat xs T
@[simp, grind =] lemma length_encodeSubsetSumPair (I : SubsetSumPairInstance) :
    (encodeSubsetSumPair I).length =
      (encodeBinaryNatList I.1).length + (encodeBinaryNat I.2).length :=
  length_encodeProdList encodeBinaryNatList encodeBinaryNat I
/-- `encodeSubsetSumPair` is injective on `SubsetSumPairInstance`. -/
theorem encodeSubsetSumPair_injective : Function.Injective encodeSubsetSumPair := by
  rintro ⟨xs₁, T₁⟩ ⟨xs₂, T₂⟩ h
  have hxs : encodeBinaryNatList xs₁ = encodeBinaryNatList xs₂ := by
    simpa [encodeSubsetSumPair_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h
  have hT : encodeBinaryNat T₁ = encodeBinaryNat T₂ := by
    simpa [encodeSubsetSumPair_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (encodeBinaryNatList_injective hxs) (encodeBinaryNat_injective hT)
/-- Canonical Subset Sum decision language: `(xs, T)` admitting `s` with `∑ i ∈ s, xs[i] = T`. -/
def subsetSumPairLanguage : Set SubsetSumPairInstance :=
  {I | ∃ s : Finset (Fin I.1.length), ∑ i ∈ s, I.1[i] = I.2}
lemma subsetSumPairLanguage_def : subsetSumPairLanguage =
    {I : SubsetSumPairInstance | ∃ s : Finset (Fin I.1.length), ∑ i ∈ s, I.1[i] = I.2} := rfl
@[simp, grind =] lemma mem_subsetSumPairLanguage_iff {I : SubsetSumPairInstance} :
    I ∈ subsetSumPairLanguage ↔ ∃ s : Finset (Fin I.1.length), ∑ i ∈ s, I.1[i] = I.2 := Iff.rfl

private lemma maskedSum_eq_sum_fin (ds : List ℕ) (mask : List Bool) (side : Bool)
    (h : mask.length = ds.length) : maskedSum ds mask side =
      ∑ i : Fin ds.length, if mask.getD i.val false = side then ds[i] else 0 := by
  induction ds generalizing mask with | nil => simp | cons d ds ih =>
    cases mask with | nil => simp at h | cons b bs =>
      have hs : (∑ i : Fin (d :: ds).length,
          if (b :: bs).getD i.val false = side then (d :: ds)[i] else 0) =
          (if b = side then d else 0) +
            ∑ i : Fin ds.length, if bs.getD i.val false = side then ds[i] else 0 :=
        Fin.sum_univ_succ (n := ds.length) (fun i : Fin (ds.length + 1) ↦
          if (b :: bs).getD i.val false = side then (d :: ds)[i] else 0)
      rw [maskedSum_cons, hs, ih bs (by simpa using h)]

/-- Mask-based characterization of `subsetSumPairLanguage` membership. -/
theorem mem_subsetSumPairLanguage_iff_exists_mask (I : SubsetSumPairInstance) :
    I ∈ subsetSumPairLanguage ↔
      ∃ mask : List Bool, mask.length = I.1.length ∧ maskedSum I.1 mask true = I.2 := by
  rw [mem_subsetSumPairLanguage_iff]; constructor
  · rintro ⟨s, hs⟩
    let mask : List Bool := (List.finRange I.1.length).map fun i ↦ decide (i ∈ s)
    have hml : mask.length = I.1.length := by simp [mask]
    have hget : ∀ i : Fin I.1.length, mask.getD i.val false = decide (i ∈ s) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]; simp [mask]
    refine ⟨mask, hml, ?_⟩
    rw [maskedSum_eq_sum_fin I.1 mask true hml, ← Finset.sum_filter,
      show Finset.univ.filter (fun i : Fin I.1.length ↦ mask.getD i.val false = true) = s by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget, decide_eq_true_eq],
      hs]
  · rintro ⟨mask, hml, hmeq⟩
    classical
    refine ⟨Finset.univ.filter fun i : Fin I.1.length ↦ mask.getD i.val false = true, ?_⟩
    rw [maskedSum_eq_sum_fin I.1 mask true hml, ← Finset.sum_filter] at hmeq; exact hmeq

/-- Positive Subset Sum language: `1 ≤ I.1.length`, `∀ a ∈ I.1, 1 ≤ a`, `1 ≤ I.2`, and
`I ∈ subsetSumPairLanguage`. -/
def posSubsetSumPairLanguage : Set SubsetSumPairInstance :=
  {I | 1 ≤ I.1.length ∧ (∀ a ∈ I.1, 1 ≤ a) ∧ 1 ≤ I.2 ∧ I ∈ subsetSumPairLanguage}
lemma posSubsetSumPairLanguage_def :
    posSubsetSumPairLanguage =
      {I : SubsetSumPairInstance |
        1 ≤ I.1.length ∧ (∀ a ∈ I.1, 1 ≤ a) ∧ 1 ≤ I.2 ∧ I ∈ subsetSumPairLanguage} := rfl
@[simp, grind =] lemma mem_posSubsetSumPairLanguage_iff {I : SubsetSumPairInstance} :
    I ∈ posSubsetSumPairLanguage ↔
      1 ≤ I.1.length ∧ (∀ a ∈ I.1, 1 ≤ a) ∧ 1 ≤ I.2 ∧ I ∈ subsetSumPairLanguage := Iff.rfl

/-- Concrete positive yes-instance witness `([2, 3, 5], 5)` for Subset Sum. -/
def yesWitnessSubsetSumPair : SubsetSumPairInstance := ([2, 3, 5], 5)
/-- Concrete positive no-instance witness `([2, 4], 3)` for Subset Sum. -/
def noWitnessSubsetSumPair : SubsetSumPairInstance := ([2, 4], 3)

theorem yesWitnessSubsetSumPair_mem_posSubsetSumPairLanguage :
    yesWitnessSubsetSumPair ∈ posSubsetSumPairLanguage := by
  refine ⟨by decide, fun a ha ↦ ?_, by decide,
    (mem_subsetSumPairLanguage_iff_exists_mask yesWitnessSubsetSumPair).mpr
      ⟨[true, true, false], rfl, by simp [yesWitnessSubsetSumPair]⟩⟩
  simp [yesWitnessSubsetSumPair] at ha; omega
theorem yesWitnessSubsetSumPair_mem_subsetSumPairLanguage :
    yesWitnessSubsetSumPair ∈ subsetSumPairLanguage :=
  yesWitnessSubsetSumPair_mem_posSubsetSumPairLanguage.2.2.2
theorem noWitnessSubsetSumPair_not_mem_subsetSumPairLanguage :
    noWitnessSubsetSumPair ∉ subsetSumPairLanguage := by
  rw [mem_subsetSumPairLanguage_iff_exists_mask]
  rintro ⟨mask, hml, hmeq⟩
  rcases mask with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨_, _⟩⟩⟩ <;> simp [noWitnessSubsetSumPair] at hml hmeq
  cases b₁ <;> cases b₂ <;> simp at hmeq
theorem noWitnessSubsetSumPair_not_mem_posSubsetSumPairLanguage :
    noWitnessSubsetSumPair ∉ posSubsetSumPairLanguage := fun h ↦
  noWitnessSubsetSumPair_not_mem_subsetSumPairLanguage h.2.2.2
theorem exists_mem_and_not_mem_subsetSumPairLanguage :
    ∃ I₁ I₂ : SubsetSumPairInstance, I₁ ∈ subsetSumPairLanguage ∧ I₂ ∉ subsetSumPairLanguage :=
  ⟨yesWitnessSubsetSumPair, noWitnessSubsetSumPair,
    yesWitnessSubsetSumPair_mem_subsetSumPairLanguage,
    noWitnessSubsetSumPair_not_mem_subsetSumPairLanguage⟩
theorem exists_mem_and_not_mem_posSubsetSumPairLanguage : ∃ I₁ I₂ : SubsetSumPairInstance,
    I₁ ∈ posSubsetSumPairLanguage ∧ I₂ ∉ posSubsetSumPairLanguage :=
  ⟨yesWitnessSubsetSumPair, noWitnessSubsetSumPair,
    yesWitnessSubsetSumPair_mem_posSubsetSumPairLanguage,
    noWitnessSubsetSumPair_not_mem_posSubsetSumPairLanguage⟩

/-! ### Section 2: Unconditional $\mathrm{NP}$ Membership via Column-Carry Verification -/

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]; rfl

private lemma sum_bits_pow_eq (n : ℕ) : ∑ j ∈ Finset.range (encodeBinaryNat n).length,
    (if (encodeBinaryNat n).getD j false then 2 ^ j else 0) = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [encodeBinaryNat_eq_cons n hn0, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
      rw [show ∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
            (if (encodeBinaryNat (n / 2)).getD j false then 2 * 2 ^ j else 0) =
            2 * ∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
              (if (encodeBinaryNat (n / 2)).getD j false then 2 ^ j else 0) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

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

private def encBitIdx (L : List Bool) : ℕ → ℕ
  | 0 => 0 | p + 1 => if L.getD (2 * p) false then encBitIdx L p + 1 else 0
private lemma encBitIdx_le (L : List Bool) (p : ℕ) : encBitIdx L p ≤ p := by
  induction p with | zero => exact le_rfl | succ p ih => rw [encBitIdx]; split_ifs <;> omega
private lemma encBitIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, encBitIdx (encodeBinaryNatList (d :: ds)) p = p) ∧
    (∀ q, encBitIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      encBitIdx (encodeBinaryNatList ds) q) := by
  let m := (encodeBinaryNat d).length
  have h1 : ∀ p ≤ m, encBitIdx (encodeBinaryNatList (d :: ds)) p = p := fun p hp ↦ by
    induction p with | zero => rfl | succ p ih =>
      rw [encBitIdx, ((getD_enc_cons d ds p).1 (by omega)).1, ih (by omega)]; rfl
  refine ⟨h1, fun q ↦ ?_⟩; induction q with
  | zero => simp only [encBitIdx, (getD_enc_cons d ds 0).2.1]; rfl
  | succ q ih => rw [show m + 1 + (q + 1) = (m + 1 + q) + 1 by omega, encBitIdx, encBitIdx,
      (getD_enc_cons d ds q).2.2.2.1, ih]

private def colCount (L : List Bool) (side : ℕ → Bool) (Bxs j : ℕ) : ℕ :=
  ((List.range Bxs).filter fun p ↦ L.getD (2 * p) false && decide (encBitIdx L p = j) &&
    L.getD (2 * p + 1) false && side p).length
private lemma colCount_eq_zero_of_le (L : List Bool) (side : ℕ → Bool) (Bxs j : ℕ) (hj : Bxs ≤ j) :
    colCount L side Bxs j = 0 := by
  rw [colCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro p hp
  have := List.mem_range.mp hp; have := encBitIdx_le L p; simp [show encBitIdx L p ≠ j by omega]
private def maskToSide : List ℕ → List Bool → ℕ → Bool
  | [], _, _ => false | _, [], _ => false
  | d :: ds, b :: bs, p => if p < (encodeBinaryNat d).length + 1 then b
      else maskToSide ds bs (p - ((encodeBinaryNat d).length + 1))
private lemma maskToSide_lt (d : ℕ) (ds : List ℕ) (b : Bool) (bs : List Bool) {p : ℕ}
    (hp : p < (encodeBinaryNat d).length + 1) : maskToSide (d :: ds) (b :: bs) p = b := by
  rw [maskToSide, ite_eq_left hp]
private lemma maskToSide_add (d : ℕ) (ds : List ℕ) (b : Bool) (bs : List Bool) (q : ℕ) :
    maskToSide (d :: ds) (b :: bs) ((encodeBinaryNat d).length + 1 + q) =
      maskToSide ds bs q := by
  rw [maskToSide, ite_eq_right (by omega), Nat.add_sub_cancel_left]

private lemma colCount_maskToSide (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) :
    (∑ j ∈ Finset.range ((encodeBinaryNatList ds).length / 2),
      colCount (encodeBinaryNatList ds) (maskToSide ds mask)
        ((encodeBinaryNatList ds).length / 2) j * 2 ^ j) = maskedSum ds mask true := by
  have hfreq : ∀ m j, ((List.range m).filter (fun p ↦ decide (p = j))).length =
      if j < m then 1 else 0 := fun m j ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]; by_cases h : m = j
      · subst h; simp
      · by_cases hlt : j < m <;> simp [h, hlt, show (j < m + 1) ↔ (j < m) by omega]
  induction ds generalizing mask with | nil => simp | cons d ds ih =>
    cases mask with | nil => simp at hlen | cons b bs =>
      let m := (encodeBinaryNat d).length; let B := (encodeBinaryNatList ds).length / 2
      let L := encodeBinaryNatList (d :: ds); let L' := encodeBinaryNatList ds
      let s := maskToSide (d :: ds) (b :: bs); let s' := maskToSide ds bs
      let ind (j : ℕ) := if j < m ∧ (encodeBinaryNat d).getD j false = true ∧ b = true then 1 else 0
      have hcol : ∀ j, colCount L s (m + 1 + B) j = ind j + colCount L' s' B j := fun j ↦ by
        let f (p : ℕ) := L.getD (2 * p) false && decide (encBitIdx L p = j) &&
          L.getD (2 * p + 1) false && s p
        have hmid : ([m].filter f).length = 0 := by
          simp only [List.filter_cons, List.filter_nil, f, L, m, (getD_enc_cons d ds 0).2.1,
            Bool.false_and]; rfl
        have hpre : ((List.range m).filter f).length = ind j := by
          rw [List.filter_congr (q := fun p ↦ decide (p = j) && (encodeBinaryNat d).getD j false &&
              b) (by intro p hp
                     have hpm := List.mem_range.mp hp; dsimp only [f, L, s]
                     rw [((getD_enc_cons d ds p).1 hpm).1, (encBitIdx_cons d ds).1 p (by omega),
                       ((getD_enc_cons d ds p).1 hpm).2, maskToSide_lt d ds b bs (by omega)]
                     by_cases hjp : p = j
                     · subst hjp; simp
                     · simp [hjp])]
          by_cases hc : (encodeBinaryNat d).getD j false = true ∧ b = true
          · rw [List.filter_congr (q := fun p ↦ decide (p = j)) fun _ _ ↦ by
              simp only [hc.1, hc.2, Bool.and_true], hfreq m j]
            by_cases hj : j < m
            · rw [ite_eq_left hj]; dsimp only [ind]; rw [ite_eq_left ⟨hj, hc⟩]
            · rw [ite_eq_right hj]; dsimp only [ind]; rw [ite_eq_right fun h ↦ hj h.1]
          · simp only [ind, show ¬ (j < m ∧ (encodeBinaryNat d).getD j false = true ∧ b = true) from
              fun h ↦ hc h.2, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro p _; by_cases hb1 : (encodeBinaryNat d).getD j false = true <;>
              by_cases hb2 : b = true <;> simp_all
        have hpost : (((List.range B).map (m + 1 + ·)).filter f).length = colCount L' s' B j := by
          rw [colCount, List.filter_map, List.length_map]; congr 1
          exact List.filter_congr fun q _ ↦ by
            dsimp only [Function.comp_def, f, L, L', s, s']
            rw [(getD_enc_cons d ds q).2.2.2.1, (encBitIdx_cons d ds).2 q,
              (getD_enc_cons d ds q).2.2.2.2, maskToSide_add d ds b bs q]
        change ((List.range (m + 1 + B)).filter f).length = _
        rw [list_range_add (m + 1), List.range_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append, hpre, hmid, hpost, add_zero]
      rw [(enc_len_props ds).2 d, maskedSum_cons, ← ih bs (by simpa using hlen),
        show (∑ j ∈ Finset.range (m + 1 + B), colCount L s (m + 1 + B) j * 2 ^ j) =
          (∑ j ∈ Finset.range (m + 1 + B), ind j * 2 ^ j) +
          ∑ j ∈ Finset.range (m + 1 + B), colCount L' s' B j * 2 ^ j by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hcol j, Nat.add_mul]]
      have h1 : (∑ j ∈ Finset.range (m + 1 + B), ind j * 2 ^ j) = if b = true then d else 0 := by
        rw [Finset.sum_range_add, Finset.sum_range_succ,
          show (∑ x ∈ Finset.range B, ind (m + 1 + x) * 2 ^ (m + 1 + x)) = 0 from
            Finset.sum_eq_zero fun x _ ↦ by simp [ind, show ¬ m + 1 + x < m by omega],
          show ind m * 2 ^ m = 0 by simp [ind], add_zero, add_zero]
        by_cases hb : b = true
        · rw [ite_eq_left hb, show (∑ j ∈ Finset.range m, ind j * 2 ^ j) =
              ∑ j ∈ Finset.range (encodeBinaryNat d).length,
                if (encodeBinaryNat d).getD j false = true then 2 ^ j else 0 from
            Finset.sum_congr rfl fun j hj ↦ by
              have hjm : j < m := Finset.mem_range.mp hj
              dsimp only [ind]; cases (encodeBinaryNat d).getD j false <;> simp [hjm, hb],
            sum_bits_pow_eq d]
        · rw [ite_eq_right hb]; exact Finset.sum_eq_zero fun j _ ↦ by simp [ind, hb]
      have h2 : (∑ j ∈ Finset.range (m + 1 + B), colCount L' s' B j * 2 ^ j) =
          ∑ j ∈ Finset.range B, colCount L' s' B j * 2 ^ j := by
        rw [show m + 1 + B = B + (m + 1) by omega, Finset.sum_range_add,
          show (∑ x ∈ Finset.range (m + 1), colCount L' s' B (B + x) * 2 ^ (B + x)) = 0 from
            Finset.sum_eq_zero fun x _ ↦ by
              rw [colCount_eq_zero_of_le _ _ B (B + x) (by omega), zero_mul], add_zero]
      rw [h1, h2]

private lemma side_align (ds : List ℕ) :
    (∀ side : ℕ → Bool, (∀ p < (encodeBinaryNatList ds).length / 2,
      (encodeBinaryNatList ds).getD (2 * p) false = true →
      (encodeBinaryNatList ds).getD (2 * (p + 1)) false = true → side p = side (p + 1)) →
      ∃ mask : List Bool, mask.length = ds.length ∧ ∀ p < (encodeBinaryNatList ds).length / 2,
        (encodeBinaryNatList ds).getD (2 * p) false = true → side p = maskToSide ds mask p) ∧
    (∀ mask : List Bool, mask.length = ds.length → ∀ p < (encodeBinaryNatList ds).length / 2,
      (encodeBinaryNatList ds).getD (2 * p) false = true →
      (encodeBinaryNatList ds).getD (2 * (p + 1)) false = true →
      maskToSide ds mask p = maskToSide ds mask (p + 1)) := by
  induction ds with
  | nil => exact ⟨fun _ _ ↦ ⟨[], rfl, fun _ h ↦ by simp at h⟩, fun _ _ _ h ↦ by simp at h⟩
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length; have hlen := (enc_len_props ds).2 d
    refine ⟨fun side hconst ↦ ?_, fun mask hml p hp h1 h2 ↦ ?_⟩
    · obtain ⟨mask, hml, htl⟩ := ih.1 (fun q ↦ side (m + 1 + q)) fun q hq h1 h2 ↦ by
        have h := hconst (m + 1 + q) (by omega)
        rw [(getD_enc_cons d ds q).2.2.2.1, show m + 1 + q + 1 = m + 1 + (q + 1) by omega,
          (getD_enc_cons d ds (q + 1)).2.2.2.1] at h; exact h h1 h2
      have h0 : ∀ p < m, side p = side 0 := fun p hp ↦ by
        induction p with | zero => rfl | succ p ihp =>
          exact (hconst p (by omega) ((getD_enc_cons d ds p).1 (by omega)).1
            ((getD_enc_cons d ds (p + 1)).1 hp).1).symm.trans (ihp (by omega))
      refine ⟨side 0 :: mask, by simp [hml], fun p hp h1 ↦ ?_⟩
      rcases lt_trichotomy p m with hpm | rfl | hmp
      · rw [h0 p hpm, maskToSide_lt d ds (side 0) mask (by omega)]
      · rw [(getD_enc_cons d ds 0).2.1] at h1; cases h1
      · obtain ⟨q, rfl⟩ : ∃ q, p = m + 1 + q := ⟨p - (m + 1), by omega⟩
        rw [(getD_enc_cons d ds q).2.2.2.1] at h1
        rw [maskToSide_add d ds (side 0) mask q]; exact htl q (by omega) h1
    · cases mask with | nil => simp at hml | cons b bs =>
        rcases lt_trichotomy p m with hpm | rfl | hmp
        · rw [maskToSide_lt d ds b bs (by omega), maskToSide_lt d ds b bs (by omega)]
        · rw [(getD_enc_cons d ds 0).2.1] at h1; cases h1
        · obtain ⟨q, rfl⟩ : ∃ q, p = m + 1 + q := ⟨p - (m + 1), by omega⟩
          rw [(getD_enc_cons d ds q).2.2.2.1] at h1
          rw [show m + 1 + q + 1 = m + 1 + (q + 1) by omega,
            (getD_enc_cons d ds (q + 1)).2.2.2.1] at h2
          rw [maskToSide_add d ds b bs q,
            show m + 1 + q + 1 = m + 1 + (q + 1) by omega, maskToSide_add d ds b bs (q + 1)]
          exact ih.2 bs (by simpa using hml) q (by omega) h1 h2

private def carryRec (c : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | j + 1 => (carryRec c j + c j) / 2
private lemma sum_col_eq_bits_add_carry (c k : ℕ → ℕ) (B : ℕ) (hk0 : k 0 = 0)
    (hstep : ∀ j < B, k (j + 1) = (k j + c j) / 2) : ∀ m ≤ B, (∑ j ∈ Finset.range m, c j * 2 ^ j) =
      (∑ j ∈ Finset.range m, ((k j + c j) % 2) * 2 ^ j) + k m * 2 ^ m := by
  intro m; induction m with | zero => intro _; simp [hk0] | succ m ih =>
    intro hm; rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), hstep m (by omega),
      pow_succ']
    have hdm : 2 * ((k m + c m) / 2) + (k m + c m) % 2 = k m + c m := Nat.div_add_mod _ 2
    have hpow : (k m + c m) * 2 ^ m =
        ((k m + c m) % 2) * 2 ^ m + ((k m + c m) / 2) * (2 * 2 ^ m) := by
      calc (k m + c m) * 2 ^ m = (2 * ((k m + c m) / 2) + (k m + c m) % 2) * 2 ^ m := by rw [hdm]
        _ = ((k m + c m) % 2) * 2 ^ m + ((k m + c m) / 2) * (2 * 2 ^ m) := by ring
    linarith
private lemma bits_carry_eq_of_sum_eq (b₁ b₂ : ℕ → ℕ) :
    ∀ m k₁ k₂, (∀ j < m, b₁ j < 2 ∧ b₂ j < 2) →
      (∑ j ∈ Finset.range m, b₁ j * 2 ^ j) + k₁ * 2 ^ m =
      (∑ j ∈ Finset.range m, b₂ j * 2 ^ j) + k₂ * 2 ^ m → (∀ j < m, b₁ j = b₂ j) ∧ k₁ = k₂ := by
  intro m; induction m with | zero => intro k₁ k₂ _ h; simpa using h | succ m ih =>
    intro k₁ k₂ hlt h; simp only [Finset.sum_range_succ, pow_succ'] at h
    obtain ⟨hp, ht⟩ := ih (b₁ m + 2 * k₁) (b₂ m + 2 * k₂) (fun j hj ↦ hlt j (by omega))
      (by linarith)
    have hm := hlt m (Nat.lt_succ_self m)
    exact ⟨fun j hj ↦ if hjm : j < m then hp j hjm else by rw [show j = m by omega]; omega,
      by omega⟩

section PolyTimeHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pmod2 [Finite αΓ] {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % 2) :=
  (psub hf (pmul (pconst 2) (pdiv hf (pconst 2)))).of_eq fun x ↦ by omega
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ f x ++ g x) := (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ f x :: g x) := (hf.prodMk hg).comp computableInPolyTime_list_cons
private lemma hLxs0 : ComputableInPolyTime encodeSubsetSumPair (id : List Bool → List Bool)
    (fun I ↦ encodeBinaryNatList I.1) :=
  pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
private lemma hLT0 : ComputableInPolyTime encodeSubsetSumPair (id : List Bool → List Bool)
    (fun I ↦ encodeBinaryNat I.2) :=
  psnd.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
end PolyTimeHelpers

/-- `subsetSumPairLanguage` belongs to `InNP encodeSubsetSumPair` (unconditionally). -/
theorem subsetSumPairLanguage_inNP : InNP encodeSubsetSumPair subsetSumPairLanguage := by
  let enc := encodeProdList encodeSubsetSumPair (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hLxs : ComputableInPolyTime enc id (fun p : SubsetSumPairInstance × List Bool ↦
      encodeBinaryNatList p.1.1) := pfst.comp hLxs0
  have hLT : ComputableInPolyTime enc id (fun p : SubsetSumPairInstance × List Bool ↦
      encodeBinaryNat p.1.2) := pfst.comp hLT0
  have hBxs : ComputableInPolyTime enc unaryUnit (fun p : SubsetSumPairInstance × List Bool ↦
      (encodeBinaryNatList p.1.1).length / 2) :=
    pdiv (hLxs.comp (computableInPolyTime_length id)) (pconst 2)
  have hBT : ComputableInPolyTime enc unaryUnit (fun p : SubsetSumPairInstance × List Bool ↦
      (encodeBinaryNat p.1.2).length) := hLT.comp (computableInPolyTime_length id)
  have hB : ComputableInPolyTime enc unaryUnit (fun p : SubsetSumPairInstance × List Bool ↦
      (encodeBinaryNatList p.1.1).length / 2 + (encodeBinaryNat p.1.2).length) := padd hBxs hBT
  have hLxs1 : ComputableInPolyTime enc1 id (fun q : (SubsetSumPairInstance × List Bool) × ℕ ↦
      encodeBinaryNatList q.1.1.1) := pfst.comp hLxs
  have hLT1 : ComputableInPolyTime enc1 id (fun q : (SubsetSumPairInstance × List Bool) × ℕ ↦
      encodeBinaryNat q.1.1.2) := pfst.comp hLT
  have hW1 : ComputableInPolyTime enc1 id (fun q : (SubsetSumPairInstance × List Bool) × ℕ ↦
      q.1.2) := pfst.comp psnd
  have hLxs2 : ComputableInPolyTime enc2 id
      (fun r : ((SubsetSumPairInstance × List Bool) × ℕ) × ℕ ↦ encodeBinaryNatList r.1.1.1.1) :=
    pfst.comp hLxs1
  have hW2 : ComputableInPolyTime enc2 id
      (fun r : ((SubsetSumPairInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.2) := pfst.comp hW1
  have hBxs1 : ComputableInPolyTime enc1 unaryUnit (fun q : (SubsetSumPairInstance × List Bool)
      × ℕ ↦ (encodeBinaryNatList q.1.1.1).length / 2) := pfst.comp hBxs
  have hB1 : ComputableInPolyTime enc1 unaryUnit (fun q : (SubsetSumPairInstance × List Bool)
      × ℕ ↦ (encodeBinaryNatList q.1.1.1).length / 2 + (encodeBinaryNat q.1.1.2).length) :=
    pfst.comp hB
  have hBxs2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((SubsetSumPairInstance × List Bool) × ℕ) × ℕ ↦
        (encodeBinaryNatList r.1.1.1.1).length / 2) := pfst.comp hBxs1
  have hB2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((SubsetSumPairInstance × List Bool) × ℕ) × ℕ ↦
        (encodeBinaryNatList r.1.1.1.1).length / 2 + (encodeBinaryNat r.1.1.1.2).length) :=
    pfst.comp hB1
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((SubsetSumPairInstance × List Bool) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hp2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((SubsetSumPairInstance × List Bool) × ℕ) × ℕ ↦ r.2) := psnd
  let uVal (w : List Bool) (Bxs B slot j : ℕ) : ℕ :=
    ((List.range Bxs).filter fun r ↦ w.getD (Bxs + (slot * (B + 1) + j) * Bxs + r) false).length
  let uP (slot : ℕ) : ComputableInPolyTime enc1 unaryUnit
      (fun q : (SubsetSumPairInstance × List Bool) × ℕ ↦
        uVal q.1.2 ((encodeBinaryNatList q.1.1.1).length / 2)
          ((encodeBinaryNatList q.1.1.1).length / 2 + (encodeBinaryNat q.1.1.2).length)
          slot q.2) :=
    hBxs1.count_lt (pgetD hW2 (padd (padd hBxs2 (pmul (padd (pmul (pconst slot)
      (padd hB2 (pconst 1))) hj2) hBxs2)) psnd))
  let uAt0 (slot : ℕ) := ((computableInPolyTime_id enc).prodMk (pconst 0)).comp (uP slot)
  let uSucc (slot : ℕ) := (pfst.prodMk (padd psnd (pconst 1))).comp (uP slot)
  have hSide := hBxs.forall_lt ((((pgetD hLxs1 (pmul (pconst 2) psnd)).and
    (pgetD hLxs1 (pmul (pconst 2) (padd psnd (pconst 1))))).not).or
    ((pgetD hW1 psnd).beq_bool (pgetD hW1 (padd psnd (pconst 1)))))
  have hIdxChk := (peq (uAt0 1) (pconst 0)).and (hBxs.forall_lt (peq (uSucc 1)
    (ComputableInPolyTime.ite (pgetD hLxs1 (pmul (pconst 2) psnd))
      (padd (uP 1) (pconst 1)) (pconst 0))))
  have hBase := ((pgetD hLxs2 (pmul (pconst 2) hp2)).and
    (peq (((pfst.comp pfst).prodMk hp2).comp (uP 1)) hj2)).and
    (pgetD hLxs2 (padd (pmul (pconst 2) hp2) (pconst 1)))
  have hCT := hBxs1.count_lt (hBase.and (pgetD hW2 hp2))
  have hBdry := (peq (uAt0 0) (pconst 0)).and
    (peq (((computableInPolyTime_id enc).prodMk hB).comp (uP 0)) (pconst 0))
  have hStep := hB.forall_lt ((peq (uSucc 0) (pdiv (padd (uP 0) hCT) (pconst 2))).and
    (peq (pmod2 (padd (uP 0) hCT))
      (ComputableInPolyTime.ite (pgetD hLT1 psnd) (pconst 1) (pconst 0))))
  refine inNP_iff.mpr ⟨Polynomial.C 3 * (Polynomial.X + Polynomial.C 1) ^ 2, _,
    ((hSide.and hIdxChk).and hBdry).and hStep, fun I ↦ ?_⟩
  set Lxs := encodeBinaryNatList I.1; set LT := encodeBinaryNat I.2
  set Bxs := Lxs.length / 2; set BT := LT.length; set B := Bxs + BT
  have hcol_u : ∀ (w : List Bool) (j : ℕ),
      (∀ p < Bxs, uVal w Bxs B 1 p = encBitIdx Lxs p) →
      ((List.range Bxs).filter fun p ↦ Lxs.getD (2 * p) false &&
        decide (uVal w Bxs B 1 p = j) && Lxs.getD (2 * p + 1) false && w.getD p false).length =
      colCount Lxs (fun p ↦ w.getD p false) Bxs j := fun w j hu ↦ by
    simp only [colCount]; congr 1; refine List.filter_congr fun p hp ↦ ?_
    rw [hu p (List.mem_range.mp hp)]
  have hLT_sum : (∑ j ∈ Finset.range B, (if LT.getD j false then 1 else 0) * 2 ^ j) = I.2 := by
    rw [show B = BT + Bxs by omega, Finset.sum_range_add,
      show (∑ x ∈ Finset.range Bxs,
          (if LT.getD (BT + x) false then 1 else 0) * 2 ^ (BT + x)) = 0 from
        Finset.sum_eq_zero fun x _ ↦ by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : LT.length ≤ BT + x)]
          simp, add_zero]
    calc ∑ j ∈ Finset.range BT, (if LT.getD j false then 1 else 0) * 2 ^ j
        = ∑ j ∈ Finset.range BT, if LT.getD j false then 2 ^ j else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by cases LT.getD j false <;> simp
      _ = I.2 := sum_bits_pow_eq I.2
  refine ⟨fun hmem ↦ ?_, fun ⟨w, _, hVw⟩ ↦ ?_⟩
  · obtain ⟨mask, hml, hmeq⟩ := (mem_subsetSumPairLanguage_iff_exists_mask I).mp hmem
    let side := maskToSide I.1 mask; let cT := colCount Lxs side Bxs
    let kT := carryRec cT; let bIdx := encBitIdx Lxs
    let tab (t : ℕ) := if t < B + 1 then kT t else
      if t - (B + 1) ≤ Bxs then bIdx (t - (B + 1)) else 0
    have hcle : ∀ j, kT j ≤ Bxs := fun j ↦ by
      induction j with | zero => exact Nat.zero_le Bxs | succ j ih =>
        have hc : cT j ≤ Bxs := by
          simpa [cT, colCount] using List.length_filter_le _ (List.range Bxs)
        change (kT j + cT j) / 2 ≤ Bxs; omega
    have htab_le : ∀ t < 2 * (B + 1), tab t ≤ Bxs := fun t ht ↦ by
      dsimp only [tab]; split_ifs with ht1 ht2
      · exact hcle t
      · exact (encBitIdx_le _ _).trans ht2
      · exact Nat.zero_le Bxs
    let w : List Bool := (List.range Bxs).map side ++
      (List.range (2 * (B + 1) * Bxs)).map fun idx ↦ decide (idx % Bxs < tab (idx / Bxs))
    have hw_side : ∀ p < Bxs, w.getD p false = side p := fun p hp ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hp]),
        List.getElem?_map, List.getElem?_eq_getElem (by simpa using hp)]; simp
    have hcnt : ∀ n v, v ≤ n → ((List.range n).filter fun r ↦ decide (r < v)).length = v := by
      intro n; induction n with | zero => intro v hv; simp [show v = 0 by omega] | succ n ihn =>
        intro v hv; rw [List.range_succ, List.filter_append, List.length_append]
        by_cases hvn : v = n + 1
        · subst hvn; rw [List.filter_eq_self.mpr fun r hr ↦
            decide_eq_true (by have := List.mem_range.mp hr; omega)]; simp
        · simp [ihn v (by omega), show ¬ n < v by omega]
    have hw_u : ∀ slot < 2, ∀ j ≤ B, uVal w Bxs B slot j = tab (slot * (B + 1) + j) := by
      intro slot hsl j hj; simp only [uVal]
      have ht : slot * (B + 1) + j < 2 * (B + 1) := by
        rcases (by omega : slot = 0 ∨ slot = 1) with rfl | rfl <;> omega
      rw [List.filter_congr (q := fun r ↦ decide (r < tab (slot * (B + 1) + j))) fun r hr ↦ by
        have hrB := List.mem_range.mp hr
        have hlt : (slot * (B + 1) + j) * Bxs + r < 2 * (B + 1) * Bxs := by nlinarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range,
          show Bxs + (slot * (B + 1) + j) * Bxs + r - Bxs =
            (slot * (B + 1) + j) * Bxs + r by omega,
          List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt),
          List.getElem_range, Option.map_some, Option.getD_some,
          show ((slot * (B + 1) + j) * Bxs + r) / Bxs = slot * (B + 1) + j by
            rw [mul_comm _ Bxs, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrB, add_zero],
          show ((slot * (B + 1) + j) * Bxs + r) % Bxs = r by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrB]],
        hcnt Bxs _ (htab_le _ ht)]
    have hu0 : ∀ j ≤ B, uVal w Bxs B 0 j = kT j := fun j hj ↦ by
      rw [hw_u 0 (by decide) j hj]; dsimp only [tab]
      rw [ite_eq_left (by omega), zero_mul, zero_add]
    have hu1 : ∀ p ≤ Bxs, uVal w Bxs B 1 p = bIdx p := fun p hp ↦ by
      rw [hw_u 1 (by decide) p (by omega)]
      simp only [tab, one_mul, show ¬ B + 1 + p < B + 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left, ite_eq_left hp]
    have hcol_eq : ∀ j, colCount Lxs (fun p ↦ w.getD p false) Bxs j = cT j := fun j ↦ by
      simp only [cT, colCount]; congr 1
      exact List.filter_congr fun p hp ↦ by rw [hw_side p (List.mem_range.mp hp)]
    have hcT_sum : (∑ j ∈ Finset.range B, cT j * 2 ^ j) = I.2 := by
      rw [show B = Bxs + BT by rfl, Finset.sum_range_add,
        show (∑ x ∈ Finset.range BT, cT (Bxs + x) * 2 ^ (Bxs + x)) = 0 from
          Finset.sum_eq_zero fun x _ ↦ by
            change colCount Lxs side Bxs (Bxs + x) * 2 ^ (Bxs + x) = 0
            rw [colCount_eq_zero_of_le Lxs side Bxs (Bxs + x) (by omega), zero_mul],
        add_zero, colCount_maskToSide I.1 mask hml, hmeq]
    obtain ⟨hbits_eq, hkB_eq⟩ := bits_carry_eq_of_sum_eq (fun j ↦ (kT j + cT j) % 2)
      (fun j ↦ if LT.getD j false then 1 else 0) B (kT B) 0
      (fun j _ ↦ ⟨Nat.mod_lt _ (by decide), by cases LT.getD j false <;> decide⟩)
      (by rw [← sum_col_eq_bits_add_carry cT kT B rfl (fun _ _ ↦ rfl) B le_rfl,
        hcT_sum, hLT_sum, zero_mul, add_zero])
    refine ⟨w, ?_, ?_⟩
    · have hBxs_le : 2 * Bxs ≤ Lxs.length := Nat.mul_div_le _ 2
      have hlen_enc : (encodeSubsetSumPair I).length = Lxs.length + BT :=
        length_encodeSubsetSumPair I
      have hB_eq : B = Bxs + BT := rfl
      simp only [w, List.length_append, List.length_map, List.length_range, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      nlinarith
    · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
        Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Function.comp_apply, id_eq]
      refine ⟨⟨⟨fun p hp ↦ ?_, ⟨hu1 0 (Nat.zero_le Bxs), fun p hp ↦ by
        change p < Bxs at hp; rw [hu1 (p + 1) (by omega), hu1 p (by omega)]; rfl⟩⟩,
        ⟨hu0 0 (Nat.zero_le B), by rw [hu0 B le_rfl, hkB_eq]⟩⟩, fun j hj ↦ ?_⟩
      · change p < Bxs at hp
        by_cases h12 : Lxs.getD (2 * p) false = true ∧ Lxs.getD (2 * (p + 1)) false = true
        · by_cases hp1 : p + 1 < Bxs
          · right; rw [hw_side p hp, hw_side (p + 1) hp1]
            exact (side_align I.1).2 mask hml p hp h12.1 h12.2
          · have hev : Lxs.length % 2 = 0 := (enc_len_props I.1).1
            have hBxs_eq : 2 * Bxs = Lxs.length := by
              change 2 * (Lxs.length / 2) = Lxs.length; omega
            have hfalse : Lxs.getD (2 * (p + 1)) false = false := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by omega : Lxs.length ≤ 2 * (p + 1))]; rfl
            rw [hfalse] at h12; exact absurd h12.2 (by decide)
        · left; cases h1 : Lxs.getD (2 * p) false <;>
            cases h2 : Lxs.getD (2 * (p + 1)) false <;> simp_all
      · change j < B at hj
        have hT := (hcol_u w j fun p hp ↦ hu1 p (by omega)).trans (hcol_eq j)
        change ((List.range Bxs).filter fun p ↦ Lxs.getD (2 * p) false &&
          decide (uVal w Bxs B 1 p = j) && Lxs.getD (2 * p + 1) false && w.getD p false).length =
          cT j at hT
        rw [hT, hu0 (j + 1) (by omega), hu0 j (by omega)]
        exact ⟨rfl, hbits_eq j hj⟩
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Function.comp_apply, id_eq] at hVw
    obtain ⟨⟨⟨hS, ⟨hu0, hustep⟩⟩, ⟨hkT0, hkB⟩⟩, hSt⟩ := hVw
    let side : ℕ → Bool := fun p ↦ w.getD p false
    have hu1 : ∀ p < Bxs, uVal w Bxs B 1 p = encBitIdx Lxs p := fun p hp ↦ by
      induction p with | zero => exact hu0 | succ p ih =>
        have hp' : p < Bxs := by change p + 1 < Bxs at hp; omega
        have hsp := hustep p hp'; change uVal w Bxs B 1 (p + 1) = _ at hsp
        rw [hsp, ih hp', encBitIdx]
    obtain ⟨mask, hml, halign⟩ := (side_align I.1).1 side fun p hp h1 h2 ↦ by
      rcases hS p hp with h | h
      · rw [h1, h2] at h; cases h
      · exact h
    have hcol_eq : ∀ j, colCount Lxs side Bxs j =
        colCount Lxs (maskToSide I.1 mask) Bxs j := fun j ↦ by
      simp only [colCount]; congr 1; refine List.filter_congr fun p hp ↦ ?_
      by_cases hd : Lxs.getD (2 * p) false = true
      · rw [halign p (List.mem_range.mp hp) hd]
      · simp only [Bool.eq_false_iff.mpr hd, Bool.false_and]
    have hSt' : ∀ j < B, uVal w Bxs B 0 (j + 1) =
          (uVal w Bxs B 0 j + colCount Lxs side Bxs j) / 2 ∧
        (uVal w Bxs B 0 j + colCount Lxs side Bxs j) % 2 =
          (if LT.getD j false then 1 else 0) := fun j hj ↦ by
      have hT := hcol_u w j hu1; have h := hSt j hj; change _ ∧ _ at h; rw [hT] at h; exact h
    have heq : maskedSum I.1 mask true = I.2 := by
      rw [← colCount_maskToSide I.1 mask hml]
      calc (∑ j ∈ Finset.range Bxs, colCount Lxs (maskToSide I.1 mask) Bxs j * 2 ^ j)
          = (∑ j ∈ Finset.range Bxs, colCount Lxs side Bxs j * 2 ^ j) +
            ∑ x ∈ Finset.range BT, colCount Lxs side Bxs (Bxs + x) * 2 ^ (Bxs + x) := by
            simp_rw [hcol_eq]
            rw [show (∑ x ∈ Finset.range BT,
                colCount Lxs (maskToSide I.1 mask) Bxs (Bxs + x) * 2 ^ (Bxs + x)) = 0 from
              Finset.sum_eq_zero fun x _ ↦ by
                rw [colCount_eq_zero_of_le _ _ Bxs (Bxs + x) (by omega), zero_mul], add_zero]
        _ = ∑ j ∈ Finset.range B, colCount Lxs side Bxs j * 2 ^ j :=
            (Finset.sum_range_add _ Bxs BT).symm
        _ = (∑ j ∈ Finset.range B, ((uVal w Bxs B 0 j + colCount Lxs side Bxs j) % 2) * 2 ^ j) +
            uVal w Bxs B 0 B * 2 ^ B :=
            sum_col_eq_bits_add_carry _ (uVal w Bxs B 0) B hkT0 (fun j hj ↦ (hSt' j hj).1) B le_rfl
        _ = ∑ j ∈ Finset.range B, (if LT.getD j false then 1 else 0) * 2 ^ j := by
            rw [hkB, zero_mul, add_zero]
            exact Finset.sum_congr rfl fun j hj ↦ by rw [(hSt' j (Finset.mem_range.mp hj)).2]
        _ = I.2 := hLT_sum
    exact (mem_subsetSumPairLanguage_iff_exists_mask I).mpr ⟨mask, hml, heq⟩

private def isPosSubsetSumPairShape (I : SubsetSumPairInstance) : Bool :=
  let Lxs := encodeBinaryNatList I.1; let LT := encodeBinaryNat I.2
  decide (0 < Lxs.length) && decide (0 < LT.length) &&
    (List.range (Lxs.length / 2)).all fun p ↦
      Lxs.getD (2 * p) false || (decide (0 < p) && Lxs.getD (2 * (p - 1)) false)

private lemma isPosSubsetSumPairShape_eq_true_iff (I : SubsetSumPairInstance) :
    isPosSubsetSumPairShape I = true ↔ 1 ≤ I.1.length ∧ (∀ a ∈ I.1, 1 ≤ a) ∧ 1 ≤ I.2 := by
  have hlen_xs : ∀ ds : List ℕ, 0 < (encodeBinaryNatList ds).length ↔ 1 ≤ ds.length := fun ds ↦ by
    cases ds with | nil => simp | cons d ds => rw [encodeBinaryNatList_cons]; simp
  have hlen_T : ∀ T : ℕ, 0 < (encodeBinaryNat T).length ↔ 1 ≤ T := fun T ↦ by
    by_cases hT0 : T = 0
    · subst hT0; simp
    · refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
      by_contra h0
      exact hT0 (encodeBinaryNat_injective
        ((List.length_eq_zero_iff.mp (by omega)).trans encodeBinaryNat_zero.symm))
  have hpos_list : ∀ ds : List ℕ,
      (∀ p < (encodeBinaryNatList ds).length / 2,
        (encodeBinaryNatList ds).getD (2 * p) false = true ∨
          (0 < p ∧ (encodeBinaryNatList ds).getD (2 * (p - 1)) false = true)) ↔
      ∀ a ∈ ds, 1 ≤ a := by
    intro ds; induction ds with | nil => simp | cons d ds ih =>
      let m := (encodeBinaryNat d).length; let B' := (encodeBinaryNatList ds).length / 2
      have hlen := (enc_len_props ds).2 d
      by_cases hd0 : d = 0
      · subst hd0; constructor
        · intro h; have h0 := h 0 (by rw [hlen]; omega)
          have hz := (getD_enc_cons 0 ds 0).2.1
          simp only [encodeBinaryNat_zero, List.length_nil, Nat.mul_zero] at hz
          rw [Nat.mul_zero, hz] at h0; simp at h0
        · intro h; have := h 0 (List.mem_cons_self ..); omega
      · have hmpos : 0 < m := by
          by_contra hm0; exact hd0 (encodeBinaryNat_injective
            ((List.length_eq_zero_iff.mp (by omega : m = 0)).trans encodeBinaryNat_zero.symm))
        have hstep : (∀ p < (encodeBinaryNatList (d :: ds)).length / 2,
            (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∨
              (0 < p ∧ (encodeBinaryNatList (d :: ds)).getD (2 * (p - 1)) false = true)) ↔
            ∀ q < B', (encodeBinaryNatList ds).getD (2 * q) false = true ∨
              (0 < q ∧ (encodeBinaryNatList ds).getD (2 * (q - 1)) false = true) := by
          constructor
          · intro h q hq; have hp := h (m + 1 + q) (by omega)
            rw [(getD_enc_cons d ds q).2.2.2.1] at hp
            rcases hp with hp | ⟨_, hp2⟩
            · exact Or.inl hp
            · cases q with
              | zero => rw [Nat.add_zero, Nat.add_sub_cancel, (getD_enc_cons d ds 0).2.1] at hp2
                        cases hp2
              | succ q' => rw [show m + 1 + (q' + 1) - 1 = m + 1 + q' by omega,
                  (getD_enc_cons d ds q').2.2.2.1] at hp2; exact Or.inr ⟨Nat.succ_pos q', hp2⟩
          · intro h p hp; rw [hlen] at hp; rcases lt_trichotomy p m with hpm | rfl | hmp
            · exact Or.inl ((getD_enc_cons d ds p).1 hpm).1
            · exact Or.inr ⟨hmpos, ((getD_enc_cons d ds (m - 1)).1 (by omega)).1⟩
            · obtain ⟨q, rfl⟩ : ∃ q, p = m + 1 + q := ⟨p - (m + 1), by omega⟩
              rw [(getD_enc_cons d ds q).2.2.2.1]
              rcases h q (by omega) with hq1 | ⟨_, hq2⟩
              · exact Or.inl hq1
              · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
                rw [show m + 1 + (q' + 1) - 1 = m + 1 + q' by omega,
                  (getD_enc_cons d ds q').2.2.2.1]; exact Or.inr ⟨by omega, hq2⟩
        rw [hstep, ih]; simp [show 1 ≤ d by omega]
  simp only [isPosSubsetSumPairShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true]
  rw [hlen_xs, hlen_T, hpos_list]; tauto

private lemma computableInPolyTime_isPosSubsetSumPairShape :
    ComputableInPolyTime encodeSubsetSumPair encodeBool isPosSubsetSumPairShape := by
  let enc1 := encodeProdList encodeSubsetSumPair unaryUnit
  have hLxs1 : ComputableInPolyTime enc1 id (fun q : SubsetSumPairInstance × ℕ ↦
      encodeBinaryNatList q.1.1) := pfst.comp hLxs0
  have hBxs := pdiv (hLxs0.comp (computableInPolyTime_length id)) (pconst 2)
  have h1 := plt (pconst 0) (hLxs0.comp (computableInPolyTime_length id))
  have h2 := plt (pconst 0) (hLT0.comp (computableInPolyTime_length id))
  have h3 := hBxs.forall_lt ((pgetD hLxs1 (pmul (pconst 2) psnd)).or
    ((plt (pconst 0) psnd).and (pgetD hLxs1 (pmul (pconst 2) (psub psnd (pconst 1))))))
  exact (h1.and h2).and h3

/-- `posSubsetSumPairLanguage` belongs to `InNP encodeSubsetSumPair` (unconditionally). -/
theorem posSubsetSumPairLanguage_inNP : InNP encodeSubsetSumPair posSubsetSumPairLanguage := by
  have hshape := InP.of_bool_computableInPolyTime isPosSubsetSumPairShape
    computableInPolyTime_isPosSubsetSumPairShape
  have heq : posSubsetSumPairLanguage =
      subsetSumPairLanguage ∩ {I : SubsetSumPairInstance | isPosSubsetSumPairShape I = true} := by
    ext I
    simp only [Set.mem_inter_iff, mem_posSubsetSumPairLanguage_iff, Set.mem_ofPred_eq,
      isPosSubsetSumPairShape_eq_true_iff]
    tauto
  rw [heq]; exact subsetSumPairLanguage_inNP.inter_inP hshape

/-! ### Section 3: Base-8 Zero-Carry Karp Reduction from 3-SAT to Subset Sum -/

private lemma base8_digits_unique (k : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ d < k, a d < 8) (hb : ∀ d < k, b d < 8)
    (hsum : ∑ d ∈ Finset.range k, a d * 8 ^ d = ∑ d ∈ Finset.range k, b d * 8 ^ d) :
    ∀ d < k, a d = b d := by
  induction k generalizing a b with
  | zero => intro d hd; exact (Nat.not_lt_zero d hd).elim
  | succ k ih =>
    have hmul (f : ℕ → ℕ) : ∑ d ∈ Finset.range (k + 1), f d * 8 ^ d =
        8 * (∑ d ∈ Finset.range k, f (d + 1) * 8 ^ d) + f 0 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun d _ ↦ by rw [pow_succ']; ring
    rw [hmul a, hmul b] at hsum; have ha0 := ha 0 (Nat.zero_lt_succ k)
    have hb0 := hb 0 (Nat.zero_lt_succ k); have h0 : a 0 = b 0 := by omega
    have htail := ih (fun d ↦ a (d + 1)) (fun d ↦ b (d + 1))
      (fun d hd ↦ ha (d + 1) (by omega)) (fun d hd ↦ hb (d + 1) (by omega)) (by omega)
    intro d hd; cases d with | zero => exact h0 | succ d' => exact htail d' (by omega)

private lemma base8_sum_lt (k : ℕ) (a : ℕ → ℕ) (ha : ∀ d < k, a d < 8) :
    ∑ d ∈ Finset.range k, a d * 8 ^ d < 8 ^ k := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := ih (fun d hd ↦ ha d (by omega)); have h2 := ha k (Nat.lt_succ_self k)
    have hk : a k * 8 ^ k ≤ 7 * 8 ^ k := Nat.mul_le_mul_right _ (by omega); omega

private def octalBits (r : ℕ) : List Bool :=
  [decide (r % 2 = 1), decide ((r / 2) % 2 = 1), decide ((r / 4) % 2 = 1)]
private def encodeOctalDigit (r : ℕ) : List Bool :=
  [true, decide (r % 2 = 1), true, decide ((r / 2) % 2 = 1), true, decide ((r / 4) % 2 = 1)]
private def base8Top (k : ℕ) (f : ℕ → ℕ) : ℕ := 8 ^ k + ∑ d ∈ Finset.range k, f d * 8 ^ d

private lemma encodeBinaryNat_mul_eight_add (q r : ℕ) (hq : q ≠ 0) (hr : r < 8) :
    encodeBinaryNat (8 * q + r) = octalBits r ++ encodeBinaryNat q := by
  rw [encodeBinaryNat_eq_cons (8 * q + r) (by omega), show (8 * q + r) % 2 = r % 2 by omega,
    show (8 * q + r) / 2 = 4 * q + r / 2 by omega,
    encodeBinaryNat_eq_cons (4 * q + r / 2) (by omega), show (4 * q + r / 2) % 2 = (r / 2) % 2 by
      omega,
    show (4 * q + r / 2) / 2 = 2 * q + r / 4 by omega,
    encodeBinaryNat_eq_cons (2 * q + r / 4) (by omega), show (2 * q + r / 4) % 2 = (r / 4) % 2 by
      omega,
    show (2 * q + r / 4) / 2 = q by omega]; rfl

private lemma encodeBinaryNat_base8Top (k : ℕ) (f : ℕ → ℕ) (hf : ∀ d < k, f d < 8) :
    encodeBinaryNat (base8Top k f) =
      (List.range k).flatMap (fun d ↦ octalBits (f d)) ++ [true] := by
  induction k generalizing f with
  | zero => simp [base8Top, encodeBinaryNat_def, Nat.one_bits]
  | succ k ih =>
    have hsplit : base8Top (k + 1) f = 8 * base8Top k (fun d ↦ f (d + 1)) + f 0 := by
      simp only [base8Top, pow_succ', Finset.sum_range_succ', pow_zero, mul_one, mul_add,
        Finset.mul_sum]
      have hcongr : ∑ x ∈ Finset.range k, f (x + 1) * (8 * 8 ^ x) =
          ∑ x ∈ Finset.range k, 8 * (f (x + 1) * 8 ^ x) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      omega
    have hpos : base8Top k (fun d ↦ f (d + 1)) ≠ 0 := by
      have : 0 < 8 ^ k := by positivity
      dsimp only [base8Top]; omega
    rw [hsplit, encodeBinaryNat_mul_eight_add _ _ hpos (hf 0 (Nat.zero_lt_succ k)),
      ih (fun d ↦ f (d + 1)) (fun d hd ↦ hf (d + 1) (by omega))]
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      clear ih hsplit hpos hf; induction k with | zero => rfl | succ k ihk =>
        conv_lhs => rw [List.range_succ, ihk]
        conv_rhs => rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        rfl
    rw [hrange, List.flatMap_cons, List.flatMap_map, List.append_assoc]

private lemma encodeBinaryNatList_append (l₁ l₂ : List ℕ) :
    encodeBinaryNatList (l₁ ++ l₂) = encodeBinaryNatList l₁ ++ encodeBinaryNatList l₂ := by
  rw [encodeBinaryNatList_def, encodeBinaryNatList_def, encodeBinaryNatList_def,
    List.flatMap_append]
private lemma encodeBinaryNatList_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    encodeBinaryNatList (l.flatMap g) = l.flatMap (fun x ↦ encodeBinaryNatList (g x)) := by
  rw [encodeBinaryNatList_def, List.flatMap_assoc]
  exact List.flatMap_congr fun _ _ ↦ (encodeBinaryNatList_def _).symm
private lemma encodeBinaryNatList_singleton_base8Top (k : ℕ) (f : ℕ → ℕ)
    (hf : ∀ d < k, f d < 8) : encodeBinaryNatList [base8Top k f] =
      (List.range k).flatMap (fun d ↦ encodeOctalDigit (f d)) ++ [true, true, false, false] := by
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil,
    encodeBinaryNat_base8Top k f hf, List.flatMap_append, List.flatMap_assoc, List.append_assoc]
  rfl

/-- Karp's base-8 zero-carry polynomial-time reduction mapping `Φ : ThreeSATInstance` to a
positive Subset Sum instance `(xs, β)` whose subset-sum satisfiability coincides with
`Φ.IsSatisfiable`. -/
def threeSATToSubsetSumPair (Φ : ThreeSATInstance) : SubsetSumPairInstance :=
  let n := Φ.numVars; let m := Φ.clauses.length
  let occurs (i : ℕ) (pol : Bool) (j : ℕ) : Bool :=
    (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
    (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
    (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
  let varWt (i : ℕ) (pol : Bool) : ℕ :=
    8 ^ (m + i) + ∑ j ∈ Finset.range m, if occurs i pol j then 8 ^ j else 0
  let xs := ((List.range n).flatMap fun i ↦ [varWt i true, varWt i false]) ++
    ((List.range m).flatMap fun j ↦ [8 ^ j, 8 ^ j]) ++ [8 ^ (m + n)]
  (xs, 8 ^ (m + n) + ∑ d ∈ Finset.range (m + n), (if d < m then 3 else 1) * 8 ^ d)

/-- Definitional unfolding of `Computability.threeSATToSubsetSumPair`. -/
lemma threeSATToSubsetSumPair_def (Φ : ThreeSATInstance) : threeSATToSubsetSumPair Φ =
    let n := Φ.numVars; let m := Φ.clauses.length
    let occurs (i : ℕ) (pol : Bool) (j : ℕ) : Bool :=
      (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
      (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
      (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
    let varWt (i : ℕ) (pol : Bool) : ℕ :=
      8 ^ (m + i) + ∑ j ∈ Finset.range m, if occurs i pol j then 8 ^ j else 0
    let xs := ((List.range n).flatMap fun i ↦ [varWt i true, varWt i false]) ++
      ((List.range m).flatMap fun j ↦ [8 ^ j, 8 ^ j]) ++ [8 ^ (m + n)]
    (xs, 8 ^ (m + n) + ∑ d ∈ Finset.range (m + n), (if d < m then 3 else 1) * 8 ^ d) := rfl
private def litOccurs (Φ : ThreeSATInstance) (i : ℕ) (pol : Bool) (j : ℕ) : Bool :=
  (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
  (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
  (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
private def varItem (Φ : ThreeSATInstance) (i : ℕ) (pol : Bool) : ℕ := 8 ^ (Φ.clauses.length + i) +
  ∑ j ∈ Finset.range Φ.clauses.length, if litOccurs Φ i pol j then 8 ^ j else 0
private def varItems (Φ : ThreeSATInstance) : List ℕ :=
  (List.range Φ.numVars).flatMap fun i ↦ [varItem Φ i true, varItem Φ i false]
private def slackItems (Φ : ThreeSATInstance) : List ℕ :=
  (List.range Φ.clauses.length).flatMap fun j ↦ [8 ^ j, 8 ^ j]
private def targetVal (Φ : ThreeSATInstance) : ℕ :=
  base8Top (Φ.clauses.length + Φ.numVars) (fun d ↦ if d < Φ.clauses.length then 3 else 1)
private lemma threeSATToSubsetSumPair_eq (Φ : ThreeSATInstance) : threeSATToSubsetSumPair Φ =
    (varItems Φ ++ slackItems Φ ++ [8 ^ (Φ.clauses.length + Φ.numVars)], targetVal Φ) := rfl

private lemma varItem_eq_base8Top (Φ : ThreeSATInstance) (i : ℕ) (pol : Bool) :
    varItem Φ i pol = base8Top (Φ.clauses.length + i)
      (fun d ↦ if decide (d < Φ.clauses.length) && litOccurs Φ i pol d then 1 else 0) := by
  simp only [varItem, base8Top, Finset.sum_range_add]; congr 1
  have hzero : ∑ x ∈ Finset.range i,
      (if decide (Φ.clauses.length + x < Φ.clauses.length) &&
          litOccurs Φ i pol (Φ.clauses.length + x) then 1 else 0) *
        8 ^ (Φ.clauses.length + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      simp [show ¬ Φ.clauses.length + x < Φ.clauses.length by omega]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have hjm := Finset.mem_range.mp hj; cases litOccurs Φ i pol j <;> simp [hjm]

private lemma litOccurs_true_iff {Φ : ThreeSATInstance} {i j : ℕ} {pol : Bool}
    (hj : j < Φ.clauses.length) :
    litOccurs Φ i pol j = true ↔
      ((Φ.clauses[j]'hj).1.1.val = i ∧ (Φ.clauses[j]'hj).1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.1.1.val = i ∧ (Φ.clauses[j]'hj).2.1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.2.1.val = i ∧ (Φ.clauses[j]'hj).2.2.2 = pol) := by
  simp [litOccurs, hj, Bool.or_eq_true, Bool.and_eq_true, or_assoc]

private lemma litOccurs_sum_le_three (Φ : ThreeSATInstance) {j : ℕ} (hj : j < Φ.clauses.length) :
    ∑ i ∈ Finset.range Φ.numVars,
      ((if litOccurs Φ i true j = true then 1 else 0) +
       (if litOccurs Φ i false j = true then 1 else 0)) ≤ 3 := by
  let c := Φ.clauses[j]'hj
  have hterm (i : ℕ) (pol : Bool) : (if litOccurs Φ i pol j = true then 1 else 0) ≤
      (if c.1.1.val = i ∧ c.1.2 = pol then 1 else 0) +
      (if c.2.1.1.val = i ∧ c.2.1.2 = pol then 1 else 0) +
      (if c.2.2.1.val = i ∧ c.2.2.2 = pol then 1 else 0) := by
    by_cases h : litOccurs Φ i pol j = true
    · rw [ite_eq_left h]
      rcases (litOccurs_true_iff hj).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : (if c.1.1.val = i ∧ c.1.2 = pol then 1 else 0) = 1 := ite_eq_left ⟨h1, h2⟩
        omega
      · have : (if c.2.1.1.val = i ∧ c.2.1.2 = pol then 1 else 0) = 1 := ite_eq_left ⟨h1, h2⟩
        omega
      · have : (if c.2.2.1.val = i ∧ c.2.2.2 = pol then 1 else 0) = 1 := ite_eq_left ⟨h1, h2⟩
        omega
    · simp [h]
  have hpair (v : ℕ) (b : Bool) : (∑ i ∈ Finset.range Φ.numVars,
      ((if v = i ∧ b = true then 1 else 0) + (if v = i ∧ b = false then 1 else 0))) ≤ 1 := by
    rw [show (∑ i ∈ Finset.range Φ.numVars,
        ((if v = i ∧ b = true then 1 else 0) + (if v = i ∧ b = false then 1 else 0))) =
        ∑ i ∈ Finset.range Φ.numVars, if i = v then 1 else 0 from Finset.sum_congr rfl fun i _ ↦ by
      cases b <;> by_cases hv : v = i <;> simp [hv, eq_comm]]
    simp only [Finset.sum_ite_eq', Finset.mem_range]; split_ifs <;> omega
  refine (Finset.sum_le_sum fun i _ ↦ Nat.add_le_add (hterm i true) (hterm i false)).trans ?_
  have hsum : ∑ i ∈ Finset.range Φ.numVars,
      (((if c.1.1.val = i ∧ c.1.2 = true then 1 else 0) +
        (if c.2.1.1.val = i ∧ c.2.1.2 = true then 1 else 0) +
        (if c.2.2.1.val = i ∧ c.2.2.2 = true then 1 else 0)) +
       ((if c.1.1.val = i ∧ c.1.2 = false then 1 else 0) +
        (if c.2.1.1.val = i ∧ c.2.1.2 = false then 1 else 0) +
        (if c.2.2.1.val = i ∧ c.2.2.2 = false then 1 else 0))) =
      (∑ i ∈ Finset.range Φ.numVars, ((if c.1.1.val = i ∧ c.1.2 = true then 1 else 0) +
         (if c.1.1.val = i ∧ c.1.2 = false then 1 else 0))) +
      (∑ i ∈ Finset.range Φ.numVars, ((if c.2.1.1.val = i ∧ c.2.1.2 = true then 1 else 0) +
         (if c.2.1.1.val = i ∧ c.2.1.2 = false then 1 else 0))) +
      (∑ i ∈ Finset.range Φ.numVars, ((if c.2.2.1.val = i ∧ c.2.2.2 = true then 1 else 0) +
         (if c.2.2.1.val = i ∧ c.2.2.2 = false then 1 else 0))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by omega
  rw [hsum]
  have := hpair c.1.1.val c.1.2; have := hpair c.2.1.1.val c.2.1.2
  have := hpair c.2.2.1.val c.2.2.2; omega

private lemma maskedSum_append (l₁ l₂ : List ℕ) (m₁ m₂ : List Bool) (side : Bool)
    (h₁ : m₁.length = l₁.length) :
    maskedSum (l₁ ++ l₂) (m₁ ++ m₂) side = maskedSum l₁ m₁ side + maskedSum l₂ m₂ side := by
  induction l₁ generalizing m₁ with | nil => cases m₁ <;> simp_all | cons x xs ih =>
    cases m₁ with | nil => simp at h₁ | cons b bs =>
      simp only [List.cons_append, maskedSum_cons, ih bs (by simpa using h₁), Nat.add_assoc]

private lemma length_flatMap_pair {α : Type*} (k : ℕ) (g h : ℕ → α) :
    ((List.range k).flatMap fun r ↦ [g r, h r]).length = 2 * k := by
  induction k with | zero => simp | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega

private lemma maskedSum_flatMap_pair (k : ℕ) (g h : ℕ → ℕ) (mask : List Bool)
    (hlen : mask.length = 2 * k) :
    maskedSum ((List.range k).flatMap fun r ↦ [g r, h r]) mask true =
      ∑ r ∈ Finset.range k,
        ((if mask.getD (2 * r) false = true then g r else 0) +
         (if mask.getD (2 * r + 1) false = true then h r else 0)) := by
  induction k generalizing mask with | zero => simp | succ k ih =>
    let m₁ := mask.take (2 * k); let m₂ := mask.drop (2 * k)
    have hm : mask = m₁ ++ m₂ := (List.take_append_drop (2 * k) mask).symm
    have hm₁ : m₁.length = 2 * k := by simp [m₁, hlen]
    have hm₂ : m₂.length = 2 := by simp [m₂, hlen]; omega
    rcases m₂ with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨_, _⟩⟩⟩
    · simp at hm₂
    · simp at hm₂
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hm, maskedSum_append _ _ m₁ [b₁, b₂] true
          (by rw [hm₁, length_flatMap_pair]), ih m₁ hm₁, Finset.sum_range_succ,
        maskedSum_cons, maskedSum_cons, maskedSum_nil, add_zero]
      have hlt (idx : ℕ) (hidx : idx < 2 * k) : (m₁ ++ [b₁, b₂]).getD idx false =
          m₁.getD idx false := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      have h0 : (m₁ ++ [b₁, b₂]).getD (2 * k) false = b₁ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          show 2 * k - m₁.length = 0 by omega]; rfl
      have h1 : (m₁ ++ [b₁, b₂]).getD (2 * k + 1) false = b₂ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          show 2 * k + 1 - m₁.length = 1 by omega]; rfl
      rw [h0, h1]; congr 1; exact Finset.sum_congr rfl fun r hr ↦ by
        have := Finset.mem_range.mp hr; rw [hlt (2 * r) (by omega), hlt (2 * r + 1) (by omega)]
    · simp only [List.length_cons] at hm₂; omega

private def xsDigit (Φ : ThreeSATInstance) (mVar mSlack : List Bool) (d : ℕ) : ℕ :=
  if d < Φ.clauses.length then
    (∑ i ∈ Finset.range Φ.numVars,
      ((if mVar.getD (2 * i) false = true ∧ litOccurs Φ i true d = true then 1 else 0) +
       (if mVar.getD (2 * i + 1) false = true ∧ litOccurs Φ i false d = true then 1 else 0))) +
    (if mSlack.getD (2 * d) false = true then 1 else 0) +
    (if mSlack.getD (2 * d + 1) false = true then 1 else 0)
  else
    (if mVar.getD (2 * (d - Φ.clauses.length)) false = true then 1 else 0) +
    (if mVar.getD (2 * (d - Φ.clauses.length) + 1) false = true then 1 else 0)

private lemma xs_maskedSum_eq_base8 (Φ : ThreeSATInstance) (mVar mSlack : List Bool)
    (hVar : mVar.length = 2 * Φ.numVars) (hSlack : mSlack.length = 2 * Φ.clauses.length) :
    maskedSum (varItems Φ ++ slackItems Φ) (mVar ++ mSlack) true =
      ∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars), xsDigit Φ mVar mSlack d * 8 ^ d := by
  let n := Φ.numVars; let m := Φ.clauses.length
  have hV : maskedSum (varItems Φ) mVar true =
      (∑ i ∈ Finset.range n, ((if mVar.getD (2 * i) false = true then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = true then 1 else 0)) * 8 ^ (m + i)) +
      ∑ j ∈ Finset.range m, (∑ i ∈ Finset.range n,
        ((if mVar.getD (2 * i) false = true ∧ litOccurs Φ i true j = true then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = true ∧ litOccurs Φ i false j = true then 1 else 0))) *
        8 ^ j := by
    rw [varItems, maskedSum_flatMap_pair n _ _ mVar hVar]
    have hterm (i : ℕ) : (if mVar.getD (2 * i) false = true then varItem Φ i true else 0) +
        (if mVar.getD (2 * i + 1) false = true then varItem Φ i false else 0) =
        ((if mVar.getD (2 * i) false = true then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = true then 1 else 0)) * 8 ^ (m + i) +
        ∑ j ∈ Finset.range m,
          ((if mVar.getD (2 * i) false = true ∧ litOccurs Φ i true j = true then 1 else 0) +
           (if mVar.getD (2 * i + 1) false = true ∧ litOccurs Φ i false j = true then 1 else 0)) *
          8 ^ j := by
      have hite (b pol : Bool) : (if b = true then varItem Φ i pol else 0) =
          (if b = true then 1 else 0) * 8 ^ (m + i) + ∑ j ∈ Finset.range m,
            (if b = true ∧ litOccurs Φ i pol j = true then 1 else 0) * 8 ^ j := by
        cases b
        · simp
        · simp only [↓reduceIte, one_mul, true_and, varItem]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by cases litOccurs Φ i pol j <;> simp
      rw [hite _ true, hite _ false, add_mul]
      have hsum_add :
          (∑ j ∈ Finset.range m,
            (if mVar.getD (2 * i) false = true ∧ litOccurs Φ i true j = true then 1 else 0) *
              8 ^ j) +
          (∑ j ∈ Finset.range m,
            (if mVar.getD (2 * i + 1) false = true ∧ litOccurs Φ i false j = true then 1 else 0) *
              8 ^ j) =
          ∑ j ∈ Finset.range m,
            ((if mVar.getD (2 * i) false = true ∧ litOccurs Φ i true j = true then 1 else 0) +
             (if mVar.getD (2 * i + 1) false = true ∧ litOccurs Φ i false j = true then 1 else 0)) *
              8 ^ j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (add_mul _ _ _).symm
      omega
    simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
  have hS : maskedSum (slackItems Φ) mSlack true = ∑ j ∈ Finset.range m,
      ((if mSlack.getD (2 * j) false = true then 1 else 0) +
       (if mSlack.getD (2 * j + 1) false = true then 1 else 0)) * 8 ^ j := by
    rw [slackItems, maskedSum_flatMap_pair m _ _ mSlack hSlack]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [maskedSum_append _ _ _ _ true (by rw [hVar, varItems, length_flatMap_pair]),
    hV, hS, Finset.sum_range_add]
  have hlo : ∑ d ∈ Finset.range m, xsDigit Φ mVar mSlack d * 8 ^ d =
      (∑ j ∈ Finset.range m, (∑ i ∈ Finset.range n,
          ((if mVar.getD (2 * i) false = true ∧ litOccurs Φ i true j = true then 1 else 0) +
           (if mVar.getD (2 * i + 1) false = true ∧ litOccurs Φ i false j = true then 1 else 0))) *
        8 ^ j) + ∑ j ∈ Finset.range m, ((if mSlack.getD (2 * j) false = true then 1 else 0) +
         (if mSlack.getD (2 * j + 1) false = true then 1 else 0)) * 8 ^ j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [xsDigit, ite_eq_left (Finset.mem_range.mp hj), add_mul, add_mul, Nat.add_assoc, ← add_mul]
  have hhi : ∑ i ∈ Finset.range n, xsDigit Φ mVar mSlack (m + i) * 8 ^ (m + i) =
      ∑ i ∈ Finset.range n, ((if mVar.getD (2 * i) false = true then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = true then 1 else 0)) * 8 ^ (m + i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [xsDigit, ite_eq_right (by omega : ¬ m + i < Φ.clauses.length), Nat.add_sub_cancel_left]
  rw [hlo, hhi]; omega

private lemma xsDigit_lt_eight (Φ : ThreeSATInstance) (mVar mSlack : List Bool) (d : ℕ) :
    xsDigit Φ mVar mSlack d < 8 := by
  dsimp only [xsDigit]; by_cases hdm : d < Φ.clauses.length
  · rw [ite_eq_left hdm]
    have hsum_le : (∑ i ∈ Finset.range Φ.numVars,
          ((if mVar.getD (2 * i) false = true ∧ litOccurs Φ i true d = true then 1 else 0) +
           (if mVar.getD (2 * i + 1) false = true ∧ litOccurs Φ i false d = true then 1 else 0))) ≤
        ∑ i ∈ Finset.range Φ.numVars, ((if litOccurs Φ i true d = true then 1 else 0) +
          (if litOccurs Φ i false d = true then 1 else 0)) :=
      Finset.sum_le_sum fun i _ ↦ Nat.add_le_add
        (by cases mVar.getD (2 * i) false <;> cases litOccurs Φ i true d <;> simp)
        (by cases mVar.getD (2 * i + 1) false <;> cases litOccurs Φ i false d <;> simp)
    have hbd := litOccurs_sum_le_three Φ hdm
    have hs1 : (if mSlack.getD (2 * d) false = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hs2 : (if mSlack.getD (2 * d + 1) false = true then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    omega
  · rw [ite_eq_right hdm]
    have h1 : (if mVar.getD (2 * (d - Φ.clauses.length)) false = true then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have h2 : (if mVar.getD (2 * (d - Φ.clauses.length) + 1) false = true then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    omega

private lemma getD_flatMap_pair (k : ℕ) (f g : ℕ → Bool) {r : ℕ} (hr : r < k) :
    ((List.range k).flatMap fun q ↦ [f q, g q]).getD (2 * r) false = f r ∧
    ((List.range k).flatMap fun q ↦ [f q, g q]).getD (2 * r + 1) false = g r := by
  induction k with | zero => exact (Nat.not_lt_zero r hr).elim | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen := length_flatMap_pair k f g
    by_cases hrk : r < k
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact ih hrk
    · have hr_eq : r = k := by omega
      rw [hr_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        show 2 * k - ((List.range k).flatMap fun q ↦ [f q, g q]).length = 0 by omega,
        show 2 * k + 1 - ((List.range k).flatMap fun q ↦ [f q, g q]).length = 1 by omega]
      exact ⟨rfl, rfl⟩

private lemma threeSATToSubsetSumPair_sound (Φ : ThreeSATInstance)
    (hmem : threeSATToSubsetSumPair Φ ∈ subsetSumPairLanguage) : Φ.IsSatisfiable := by
  rcases (mem_subsetSumPairLanguage_iff_exists_mask _).mp hmem with ⟨mask, hml, hmeq⟩
  rw [threeSATToSubsetSumPair_eq] at hml hmeq; dsimp only at hml hmeq
  let n := Φ.numVars; let m := Φ.clauses.length
  let T : ℕ := ∑ d ∈ Finset.range (m + n), (if d < m then 3 else 1) * 8 ^ d
  have htgt : targetVal Φ = 8 ^ (m + n) + T := rfl
  have hxs_len : (varItems Φ ++ slackItems Φ).length = 2 * n + 2 * m := by
    simp [varItems, slackItems]; ring
  have hmask_len : mask.length = 2 * n + 2 * m + 1 := by rw [hml, List.length_append, hxs_len]; rfl
  let mVar := mask.take (2 * n); let mRest := mask.drop (2 * n)
  let mSlack := mRest.take (2 * m); let mTop := mRest.drop (2 * m)
  have hmVar : mVar.length = 2 * n := by
    simp [mVar, hmask_len, show 2 * n ≤ 2 * n + 2 * m + 1 by omega]
  have hmRest : mRest.length = 2 * m + 1 := by simp [mRest, hmask_len]; omega
  have hmSlack : mSlack.length = 2 * m := by simp [mSlack, hmRest]
  have hmTop : mTop.length = 1 := by simp [mTop, hmRest]
  rcases hmTop_eq : mTop with _ | ⟨b, _ | ⟨_, _⟩⟩
  · simp [hmTop_eq] at hmTop
  · have hmRest_eq : mSlack ++ [b] = mRest := by
      simpa [mTop, hmTop_eq] using List.take_append_drop (2 * m) mRest
    have hmask_eq : mask = (mVar ++ mSlack) ++ [b] := by
      rw [List.append_assoc, hmRest_eq]; exact (List.take_append_drop (2 * n) mask).symm
    have hsplit : maskedSum (varItems Φ ++ slackItems Φ ++ [8 ^ (m + n)]) mask true =
        maskedSum (varItems Φ ++ slackItems Φ) (mVar ++ mSlack) true +
        (if b = true then 8 ^ (m + n) else 0) := by
      rw [hmask_eq, maskedSum_append (varItems Φ ++ slackItems Φ) [8 ^ (m + n)]
        (mVar ++ mSlack) [b] true (by simp [hxs_len, hmVar, hmSlack]),
        maskedSum_cons, maskedSum_nil, add_zero]
    have hlt : maskedSum (varItems Φ ++ slackItems Φ) (mVar ++ mSlack) true < 8 ^ (m + n) := by
      rw [xs_maskedSum_eq_base8 Φ mVar mSlack hmVar hmSlack]
      exact base8_sum_lt (m + n) (xsDigit Φ mVar mSlack) fun d _ ↦ xsDigit_lt_eight Φ mVar mSlack d
    have hb : b = true := by by_contra hbf; rw [hsplit, htgt, ite_eq_right hbf] at hmeq; omega
    have hxs_T : maskedSum (varItems Φ ++ slackItems Φ) (mVar ++ mSlack) true = T := by
      rw [hsplit, htgt, ite_eq_left hb] at hmeq; omega
    rw [xs_maskedSum_eq_base8 Φ mVar mSlack hmVar hmSlack] at hxs_T
    have hdig := base8_digits_unique (m + n) (xsDigit Φ mVar mSlack)
      (fun d ↦ if d < m then 3 else 1) (fun d _ ↦ xsDigit_lt_eight Φ mVar mSlack d)
      (fun d _ ↦ by split_ifs <;> omega) hxs_T
    let τ : Fin n → Bool := fun v ↦ decide (mVar.getD (2 * v.val) false = true)
    refine ⟨τ, fun c hc ↦ ?_⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hdj := hdig j (by omega); have hjm : j < Φ.clauses.length := hj
    rw [xsDigit, ite_eq_left hjm, ite_eq_left hj] at hdj
    have hs1 : (if mSlack.getD (2 * j) false = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hs2 : (if mSlack.getD (2 * j + 1) false = true then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have hpos_sum : ∑ i ∈ Finset.range n,
        ((if mVar.getD (2 * i) false = true ∧ litOccurs Φ i true j = true then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = true ∧
            litOccurs Φ i false j = true then 1 else 0)) ≠ 0 := by
      change ∑ i ∈ Finset.range Φ.numVars, _ ≠ 0; omega
    obtain ⟨i, hi_mem, hi_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum
    have hin : i < n := Finset.mem_range.mp hi_mem
    have hdi := hdig (m + i) (by omega)
    rw [xsDigit, ite_eq_right (by omega : ¬ Φ.clauses.length + i < Φ.clauses.length),
      ite_eq_right (by omega : ¬ m + i < m)] at hdi
    change (if mVar.getD (2 * (m + i - Φ.clauses.length)) false = true then 1 else 0) +
      (if mVar.getD (2 * (m + i - Φ.clauses.length) + 1) false = true then 1 else 0) = 1 at hdi
    rw [show m + i - Φ.clauses.length = i by omega] at hdi
    have hocc : litOccurs Φ i (τ ⟨i, hin⟩) j = true := by
      by_cases hT : mVar.getD (2 * i) false = true
      · have hF : mVar.getD (2 * i + 1) false ≠ true := fun hF ↦ by
          rw [ite_eq_left hT, ite_eq_left hF] at hdi; omega
        simp only [hT, hF, true_and] at hi_pos
        have hlt' : litOccurs Φ i true j = true := by by_contra h; simp [h] at hi_pos
        rwa [show τ ⟨i, hin⟩ = true from decide_eq_true hT]
      · have hF : mVar.getD (2 * i + 1) false = true := by
          by_contra hF; rw [ite_eq_right hT, ite_eq_right hF] at hdi; omega
        simp only [hT, hF, true_and] at hi_pos
        have hlt' : litOccurs Φ i false j = true := by by_contra h; simp [h] at hi_pos
        rwa [show τ ⟨i, hin⟩ = false from decide_eq_false hT]
    rw [ThreeSATClause.satisfies_iff]
    rcases (litOccurs_true_iff hj).mp hocc with ⟨hv, hp⟩ | ⟨hv, hp⟩ | ⟨hv, hp⟩
    · left; have hfeq : (Φ.clauses[j]'hj).1.1 = ⟨i, hin⟩ := Fin.ext hv; rw [hfeq, hp]
    · right; left; have hfeq : (Φ.clauses[j]'hj).2.1.1 = ⟨i, hin⟩ := Fin.ext hv; rw [hfeq, hp]
    · right; right; have hfeq : (Φ.clauses[j]'hj).2.2.1 = ⟨i, hin⟩ := Fin.ext hv; rw [hfeq, hp]
  · simp only [hmTop_eq, List.length_cons] at hmTop; omega

private lemma threeSATToSubsetSumPair_complete (Φ : ThreeSATInstance) (hsat : Φ.IsSatisfiable) :
    threeSATToSubsetSumPair Φ ∈ subsetSumPairLanguage := by
  rcases hsat with ⟨τ, hτ⟩
  rw [mem_subsetSumPairLanguage_iff_exists_mask, threeSATToSubsetSumPair_eq]; dsimp only
  let n := Φ.numVars; let m := Φ.clauses.length
  let T : ℕ := ∑ d ∈ Finset.range (m + n), (if d < m then 3 else 1) * 8 ^ d
  have htgt : targetVal Φ = 8 ^ (m + n) + T := rfl
  let τNat (i : ℕ) : Bool := if h : i < n then τ ⟨i, h⟩ else false
  let clauseSatCnt (j : ℕ) : ℕ :=
    ∑ i ∈ Finset.range n, if litOccurs Φ i (τNat i) j = true then 1 else 0
  let mVar : List Bool := (List.range n).flatMap fun i ↦ [τNat i, !(τNat i)]
  let mSlack : List Bool := (List.range m).flatMap fun j ↦
    [decide (clauseSatCnt j ≤ 2), decide (clauseSatCnt j ≤ 1)]
  have hmVar : mVar.length = 2 * n := length_flatMap_pair n _ _
  have hmSlack : mSlack.length = 2 * m := length_flatMap_pair m _ _
  have hxs_T : maskedSum (varItems Φ ++ slackItems Φ) (mVar ++ mSlack) true = T := by
    rw [xs_maskedSum_eq_base8 Φ mVar mSlack hmVar hmSlack]
    refine Finset.sum_congr rfl fun d hd ↦ ?_; congr 1; dsimp only [xsDigit]
    have hdm_lt : d < m + n := Finset.mem_range.mp hd
    by_cases hdm : d < m
    · rw [ite_eq_left hdm, ite_eq_left hdm]
      have hvar_eq : (∑ i ∈ Finset.range n,
          ((if mVar.getD (2 * i) false = true ∧ litOccurs Φ i true d = true then 1 else 0) +
           (if mVar.getD (2 * i + 1) false = true ∧ litOccurs Φ i false d = true
              then 1 else 0))) = clauseSatCnt d := Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨h0, h1⟩ := getD_flatMap_pair n τNat (fun q ↦ !(τNat q)) (Finset.mem_range.mp hi)
        change mVar.getD (2 * i) false = τNat i at h0
        change mVar.getD (2 * i + 1) false = !(τNat i) at h1
        rw [h0, h1]; cases τNat i <;> simp
      have hlo : 1 ≤ clauseSatCnt d := by
        have hcsat := ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[d]'hdm) (List.getElem_mem hdm))
        have hex : ∃ v : Fin n, litOccurs Φ v.val (τ v) d = true := by
          rcases hcsat with h | h | h
          · exact ⟨(Φ.clauses[d]'hdm).1.1, (litOccurs_true_iff hdm).mpr (Or.inl ⟨rfl, h.symm⟩)⟩
          · exact ⟨(Φ.clauses[d]'hdm).2.1.1,
              (litOccurs_true_iff hdm).mpr (Or.inr (Or.inl ⟨rfl, h.symm⟩))⟩
          · exact ⟨(Φ.clauses[d]'hdm).2.2.1,
              (litOccurs_true_iff hdm).mpr (Or.inr (Or.inr ⟨rfl, h.symm⟩))⟩
        obtain ⟨v, hv⟩ := hex
        have hv' : (if litOccurs Φ v.val (τNat v.val) d = true then 1 else 0) = 1 := by
          simp [τNat, v.isLt, hv]
        exact hv'.ge.trans (Finset.single_le_sum
          (f := fun i ↦ if litOccurs Φ i (τNat i) d = true then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr v.isLt))
      have hhi : clauseSatCnt d ≤ 3 :=
        (Finset.sum_le_sum fun i _ ↦ by cases τNat i <;> simp).trans (litOccurs_sum_le_three Φ hdm)
      obtain ⟨hs0, hs1⟩ := getD_flatMap_pair m (fun j ↦ decide (clauseSatCnt j ≤ 2))
        (fun j ↦ decide (clauseSatCnt j ≤ 1)) hdm
      change mSlack.getD (2 * d) false = decide (clauseSatCnt d ≤ 2) at hs0
      change mSlack.getD (2 * d + 1) false = decide (clauseSatCnt d ≤ 1) at hs1
      rw [hvar_eq, hs0, hs1]
      rcases (by omega : clauseSatCnt d = 1 ∨ clauseSatCnt d = 2 ∨ clauseSatCnt d = 3) with
        h | h | h <;> simp [h]
    · rw [ite_eq_right hdm, ite_eq_right hdm]
      obtain ⟨h0, h1⟩ := getD_flatMap_pair n τNat (fun q ↦ !(τNat q)) (r := d - m) (by omega)
      change mVar.getD (2 * (d - m)) false = τNat (d - m) at h0
      change mVar.getD (2 * (d - m) + 1) false = !(τNat (d - m)) at h1
      rw [h0, h1]; cases τNat (d - m) <;> simp
  refine ⟨(mVar ++ mSlack) ++ [true], ?_, ?_⟩
  · simp [varItems, slackItems, hmVar, hmSlack, n, m]; ring
  · have hxs_len : (mVar ++ mSlack).length = (varItems Φ ++ slackItems Φ).length := by
      simp [varItems, slackItems, hmVar, hmSlack, n, m]; ring
    rw [maskedSum_append _ [8 ^ (m + n)] _ [true] true hxs_len,
      maskedSum_cons, maskedSum_nil, ite_eq_left rfl, add_zero, hxs_T, htgt, add_comm]

/-- Exact soundness and completeness of Karp's 3-SAT-to-Subset-Sum reduction. -/
theorem threeSATToSubsetSumPair_mem_subsetSumPairLanguage_iff (Φ : ThreeSATInstance) :
    threeSATToSubsetSumPair Φ ∈ subsetSumPairLanguage ↔ Φ ∈ threeSATLanguage :=
  ⟨threeSATToSubsetSumPair_sound Φ, threeSATToSubsetSumPair_complete Φ⟩

/-- Every instance produced by `threeSATToSubsetSumPair Φ` has positive weights and target. -/
theorem threeSATToSubsetSumPair_mem_posSubsetSumPairLanguage_iff (Φ : ThreeSATInstance) :
    threeSATToSubsetSumPair Φ ∈ posSubsetSumPairLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_posSubsetSumPairLanguage_iff, threeSATToSubsetSumPair_mem_subsetSumPairLanguage_iff]
  refine ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨?_, ?_, ?_, h⟩⟩
  · rw [threeSATToSubsetSumPair_eq, List.length_append]; simp
  · intro d hd; rw [threeSATToSubsetSumPair_eq] at hd; dsimp only at hd
    rw [List.mem_append, List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · simp only [varItems, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with ⟨i, _, rfl | rfl⟩ <;>
        exact Nat.le_add_right_of_le (Nat.one_le_pow _ 8 (by decide))
    · simp only [slackItems, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with ⟨j, _, rfl | rfl⟩ <;> exact Nat.one_le_pow j 8 (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; exact Nat.one_le_pow _ 8 (by decide)
  · rw [threeSATToSubsetSumPair_eq]; exact Nat.le_add_right_of_le (Nat.one_le_pow _ 8 (by decide))
section ReductionPolyHelpers
variable {α αΓ : Type} {ea : α → List αΓ}
private lemma poly_octalBits [Finite αΓ] {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ octalBits (f x)) :=
  pcons (peq (pmod hf (pconst 2)) (pconst 1)) (pcons (peq (pmod (pdiv hf (pconst 2)) (pconst 2))
    (pconst 1)) (pcons (peq (pmod (pdiv hf (pconst 4)) (pconst 2)) (pconst 1))
      (pconst (eb := (id : List Bool → List Bool)) [])))
private lemma poly_encodeOctalDigit [Finite αΓ] {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeOctalDigit (f x)) :=
  pcons (pconst true) (pcons (peq (pmod hf (pconst 2)) (pconst 1)) (pcons (pconst true)
    (pcons (peq (pmod (pdiv hf (pconst 2)) (pconst 2)) (pconst 1)) (pcons (pconst true)
      (pcons (peq (pmod (pdiv hf (pconst 4)) (pconst 2)) (pconst 1))
        (pconst (eb := (id : List Bool → List Bool)) []))))))
private lemma poly_litOccurs [Finite αΓ] {fΦ : α → ThreeSATInstance} {fi fj : α → ℕ} (pol : Bool)
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ) (hi : ComputableInPolyTime ea unaryUnit fi)
    (hj : ComputableInPolyTime ea unaryUnit fj) : ComputableInPolyTime ea encodeBool
      (fun x ↦ litOccurs (fΦ x) (fi x) pol (fj x)) := by
  let hΦj := hΦ.prodMk hj
  exact (((peq (hΦj.comp computableInPolyTime_clauseLit1Var) hi).and
      ((hΦj.comp computableInPolyTime_clauseLit1Pol).beq_bool (pconst pol))).or
    ((peq (hΦj.comp computableInPolyTime_clauseLit2Var) hi).and
      ((hΦj.comp computableInPolyTime_clauseLit2Pol).beq_bool (pconst pol)))).or
    ((peq (hΦj.comp computableInPolyTime_clauseLit3Var) hi).and
      ((hΦj.comp computableInPolyTime_clauseLit3Pol).beq_bool (pconst pol)))
end ReductionPolyHelpers

/-- `threeSATToSubsetSumPair` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATToSubsetSumPair :
    ComputableInPolyTime encodeThreeSAT encodeSubsetSumPair threeSATToSubsetSumPair := by
  let eid := (id : List Bool → List Bool); let encΦi := encodeProdList encodeThreeSAT unaryUnit
  let hVarEnc (pol : Bool) : ComputableInPolyTime encΦi eid (fun p : ThreeSATInstance × ℕ ↦
      (List.range (p.1.clauses.length + p.2)).flatMap (fun d ↦ encodeOctalDigit
        (if decide (d < p.1.clauses.length) && litOccurs p.1 p.2 pol d then 1 else 0)) ++
      [true, true, false, false]) := by
    have hcond := (plt psnd ((pfst.comp pfst).comp computableInPolyTime_numClauses_threeSAT)).and
      (poly_litOccurs pol (pfst.comp pfst) (pfst.comp psnd) psnd)
    have hbd := padd (pfst.comp computableInPolyTime_numClauses_threeSAT) psnd
    exact papp (hbd.build_flatMap_bool (poly_encodeOctalDigit
      (ComputableInPolyTime.ite hcond (pconst (eb := unaryUnit) 1) (pconst 0))))
      (pconst [true, true, false, false])
  have hPart1 := computableInPolyTime_numVars_threeSAT.build_flatMap_bool
    (papp (hVarEnc true) (hVarEnc false))
  have hSlackOne : ComputableInPolyTime encΦi eid (fun p : ThreeSATInstance × ℕ ↦
      (List.range p.2).flatMap (fun _ ↦ encodeOctalDigit 0) ++ [true, true, false, false]) :=
    papp (psnd.build_flatMap_bool (pconst (eb := eid) (encodeOctalDigit 0)))
      (pconst [true, true, false, false])
  have hPart2 := computableInPolyTime_numClauses_threeSAT.build_flatMap_bool
    (papp hSlackOne hSlackOne)
  have hD := padd computableInPolyTime_numClauses_threeSAT computableInPolyTime_numVars_threeSAT
  have hTopItem := papp (hD.build_flatMap_bool (pconst (eb := eid) (encodeOctalDigit 0)))
    (pconst [true, true, false, false])
  have hItems : ComputableInPolyTime encodeThreeSAT encodeBinaryNatList
      (fun Φ ↦ (threeSATToSubsetSumPair Φ).1) := by
    refine (papp (papp hPart1 hPart2) hTopItem).of_encode_eq fun Φ ↦ ?_
    rw [threeSATToSubsetSumPair_eq]; dsimp only
    rw [encodeBinaryNatList_append, encodeBinaryNatList_append]; congr 1
    · congr 1
      · rw [varItems, encodeBinaryNatList_flatMap]
        refine List.flatMap_congr fun i _ ↦ ?_
        rw [show [varItem Φ i true, varItem Φ i false] =
            [varItem Φ i true] ++ [varItem Φ i false] from rfl,
          encodeBinaryNatList_append, varItem_eq_base8Top Φ i true, varItem_eq_base8Top Φ i false,
          encodeBinaryNatList_singleton_base8Top _ _ (fun _ _ ↦ by split_ifs <;> omega),
          encodeBinaryNatList_singleton_base8Top _ _ (fun _ _ ↦ by split_ifs <;> omega)]
      · rw [slackItems, encodeBinaryNatList_flatMap]
        refine List.flatMap_congr fun j _ ↦ ?_
        have h8 : 8 ^ j = base8Top j (fun _ ↦ 0) := by simp [base8Top]
        rw [show [8 ^ j, 8 ^ j] = [8 ^ j] ++ [8 ^ j] from rfl, encodeBinaryNatList_append, h8,
          encodeBinaryNatList_singleton_base8Top j (fun _ ↦ 0) (fun _ _ ↦ by decide)]
    · have h8top : 8 ^ (Φ.clauses.length + Φ.numVars) =
          base8Top (Φ.clauses.length + Φ.numVars) (fun _ ↦ 0) := by simp [base8Top]
      rw [h8top, encodeBinaryNatList_singleton_base8Top _ _ (fun _ _ ↦ by decide)]
  have hTarget : ComputableInPolyTime encodeThreeSAT encodeBinaryNat
      (fun Φ ↦ (threeSATToSubsetSumPair Φ).2) := by
    refine (papp (hD.build_flatMap_bool (poly_octalBits (ComputableInPolyTime.ite
        (plt psnd (pfst.comp computableInPolyTime_numClauses_threeSAT))
        (pconst 3) (pconst 1)))) (pconst [true])).of_encode_eq fun Φ ↦ ?_
    rw [threeSATToSubsetSumPair_eq]; dsimp only [targetVal]
    rw [encodeBinaryNat_base8Top _ _ (fun _ _ ↦ by split_ifs <;> omega)]; congr 1
    exact List.flatMap_congr fun d _ ↦ by by_cases hdm : d < Φ.clauses.length <;> simp [hdm]
  exact (hItems.prodMk hTarget).of_eq fun Φ ↦ Prod.ext rfl rfl

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `posSubsetSumPairLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_posSubsetSumPair : PolyTimeManyOneReducible
    encodeThreeSAT encodeSubsetSumPair threeSATLanguage posSubsetSumPairLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threeSATToSubsetSumPair,
    computableInPolyTime_threeSATToSubsetSumPair,
    fun Φ ↦ (threeSATToSubsetSumPair_mem_posSubsetSumPairLanguage_iff Φ).symm⟩

/-- Polynomial-time reduction from `posSubsetSumPairLanguage` to `subsetSumPairLanguage`. -/
theorem polyTimeManyOneReducible_posSubsetSumPair_subsetSumPair : PolyTimeManyOneReducible
    encodeSubsetSumPair encodeSubsetSumPair posSubsetSumPairLanguage subsetSumPairLanguage := by
  let f : SubsetSumPairInstance → SubsetSumPairInstance := fun I ↦
    if isPosSubsetSumPairShape I then I else ([], 1)
  refine polyTimeManyOneReducible_iff.mpr ⟨f,
    ComputableInPolyTime.ite computableInPolyTime_isPosSubsetSumPairShape
      (computableInPolyTime_id encodeSubsetSumPair) (pconst ([], 1)), fun I ↦ ?_⟩
  dsimp only [f]; by_cases h : isPosSubsetSumPairShape I = true
  · rw [ite_eq_left h, mem_posSubsetSumPairLanguage_iff]
    obtain ⟨h1, h2, h3⟩ := (isPosSubsetSumPairShape_eq_true_iff I).mp h
    exact ⟨fun hs ↦ hs.2.2.2, fun hs ↦ ⟨h1, h2, h3, hs⟩⟩
  · have hbf : isPosSubsetSumPairShape I = false := Bool.eq_false_iff.mpr h
    rw [ite_eq_right (by rw [hbf]; decide), mem_posSubsetSumPairLanguage_iff]
    refine ⟨fun hs ↦ (h ((isPosSubsetSumPairShape_eq_true_iff I).mpr
      ⟨hs.1, hs.2.1, hs.2.2.1⟩)).elim, fun ⟨s, hs⟩ ↦ ?_⟩
    exact absurd (hs.symm.trans (Finset.sum_eq_zero fun x _ ↦ Fin.elim0 x)) (by decide)

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `subsetSumPairLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_subsetSumPair : PolyTimeManyOneReducible
    encodeThreeSAT encodeSubsetSumPair threeSATLanguage subsetSumPairLanguage :=
  polyTimeManyOneReducible_threeSAT_posSubsetSumPair.trans
    polyTimeManyOneReducible_posSubsetSumPair_subsetSumPair

/-! ### Section 4: Unconditional $\mathrm{NP}$-Completeness, Collapse Criteria, and Witnesses -/

/-- `posSubsetSumPairLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem posSubsetSumPairLanguage_isNPHard : IsNPHard encodeSubsetSumPair posSubsetSumPairLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_posSubsetSumPair
/-- `posSubsetSumPairLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem posSubsetSumPairLanguage_isNPComplete :
    IsNPComplete encodeSubsetSumPair posSubsetSumPairLanguage :=
  IsNPComplete.of_threeSAT_reducible posSubsetSumPairLanguage_inNP
    polyTimeManyOneReducible_threeSAT_posSubsetSumPair
/-- `subsetSumPairLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeSubsetSumPair`. -/
theorem subsetSumPairLanguage_isNPHard : IsNPHard encodeSubsetSumPair subsetSumPairLanguage :=
  posSubsetSumPairLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_posSubsetSumPair_subsetSumPair
/-- `subsetSumPairLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem subsetSumPairLanguage_isNPComplete :
    IsNPComplete encodeSubsetSumPair subsetSumPairLanguage :=
  posSubsetSumPairLanguage_isNPComplete.of_manyOneReducible subsetSumPairLanguage_inNP
    polyTimeManyOneReducible_posSubsetSumPair_subsetSumPair
/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `posSubsetSumPairLanguage`. -/
theorem inP_posSubsetSumPairLanguage_iff_eq : InP encodeSubsetSumPair posSubsetSumPairLanguage ↔
    {S : Set SubsetSumPairInstance | InP encodeSubsetSumPair S} =
      {S : Set SubsetSumPairInstance | InNP encodeSubsetSumPair S} :=
  posSubsetSumPairLanguage_isNPComplete.inP_iff_eq
/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `subsetSumPairLanguage`. -/
theorem inP_subsetSumPairLanguage_iff_eq : InP encodeSubsetSumPair subsetSumPairLanguage ↔
    {S : Set SubsetSumPairInstance | InP encodeSubsetSumPair S} =
      {S : Set SubsetSumPairInstance | InNP encodeSubsetSumPair S} :=
  subsetSumPairLanguage_isNPComplete.inP_iff_eq
/-- Concrete yes-instance witness through the 3-SAT reduction. -/
theorem threeSATToSubsetSumPair_satWitness_mem :
    threeSATToSubsetSumPair satWitnessThreeSAT ∈ posSubsetSumPairLanguage :=
  (threeSATToSubsetSumPair_mem_posSubsetSumPairLanguage_iff satWitnessThreeSAT).mpr
    satWitnessThreeSAT_mem
/-- Concrete no-instance witness through the 3-SAT reduction. -/
theorem threeSATToSubsetSumPair_unsatWitness_not_mem :
    threeSATToSubsetSumPair unsatWitnessThreeSAT ∉ subsetSumPairLanguage := fun h ↦
  unsatWitnessThreeSAT_not_mem
    ((threeSATToSubsetSumPair_mem_subsetSumPairLanguage_iff unsatWitnessThreeSAT).mp h)

end Computability
