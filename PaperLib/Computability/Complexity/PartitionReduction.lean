module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# Karp's Polynomial-Time Reduction from 3-SAT to Binary `Partition`

Formalizes the classical base-8 (3-bit chunk, zero-carry) polynomial-time Karp reduction
`Computability.threeSATToPartition` from canonical `Fin`-indexed 3-SAT
(`Computability.threeSATLanguage` under `Computability.encodeThreeSAT`) to binary `Partition`
(`Computability.partitionLanguage` and `Computability.posPartitionLanguage` under
`Computability.encodeBinaryNatList`), strictly under standard Lean axioms.

## Main declarations

- `Computability.threeSATToPartition`, `Computability.threeSATToPartition_def`: base-8 zero-carry
  reduction mapping `Φ : ThreeSATInstance` to `List ℕ`.
- `Computability.threeSATToPartition_mem_partitionLanguage_iff`,
  `Computability.threeSATToPartition_mem_posPartitionLanguage_iff`: exact soundness and completeness
  `threeSATToPartition Φ ∈ partitionLanguage ↔ Φ ∈ threeSATLanguage` (and similarly for
  `posPartitionLanguage`).
- `Computability.computableInPolyTime_threeSATToPartition`: polynomial-time computability from
  `encodeThreeSAT` to `encodeBinaryNatList` via direct 3-bit octal chunk emission.
- `Computability.polyTimeManyOneReducible_threeSAT_partition`,
  `Computability.polyTimeManyOneReducible_threeSAT_posPartition`: polynomial-time many-one
  reductions `threeSATLanguage ≤_m^p partitionLanguage` and
  `threeSATLanguage ≤_m^p posPartitionLanguage`.
- `Computability.threeSATToPartition_satWitnessThreeSAT_mem`,
  `Computability.threeSATToPartition_unsatWitnessThreeSAT_not_mem`: concrete non-vacuity witnesses.

## References

* Junior Michel, Anier Soria Lorente, Jean Marie-Vilaire, *Sharp Gromov Hyperbolicity Constants
  for Cartesian Products of Finitely Many Trees*, arXiv:2610.24253 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Base-8 Uniqueness and Binary Octal-Chunk Encoding -/

private lemma base8_digits_unique (k : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ d < k, a d < 8) (hb : ∀ d < k, b d < 8)
    (hsum : ∑ d ∈ Finset.range k, a d * 8 ^ d = ∑ d ∈ Finset.range k, b d * 8 ^ d) :
    ∀ d < k, a d = b d := by
  induction k generalizing a b with
  | zero => intro d hd; exact (Nat.not_lt_zero d hd).elim
  | succ k ih =>
    have hmul (f : ℕ → ℕ) :
        ∑ d ∈ Finset.range (k + 1), f d * 8 ^ d =
          8 * (∑ d ∈ Finset.range k, f (d + 1) * 8 ^ d) + f 0 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun d _ ↦ by rw [pow_succ']; ring
    rw [hmul a, hmul b] at hsum
    have ha0 := ha 0 (Nat.zero_lt_succ k)
    have hb0 := hb 0 (Nat.zero_lt_succ k)
    have h0 : a 0 = b 0 := by omega
    have hrest : ∑ d ∈ Finset.range k, a (d + 1) * 8 ^ d =
        ∑ d ∈ Finset.range k, b (d + 1) * 8 ^ d := by omega
    have htail := ih (fun d ↦ a (d + 1)) (fun d ↦ b (d + 1))
      (fun d hd ↦ ha (d + 1) (by omega)) (fun d hd ↦ hb (d + 1) (by omega)) hrest
    intro d hd
    cases d with
    | zero => exact h0
    | succ d' => exact htail d' (by omega)

private def octalBits (r : ℕ) : List Bool :=
  [decide (r % 2 = 1), decide ((r / 2) % 2 = 1), decide ((r / 4) % 2 = 1)]

private def encodeOctalDigit (r : ℕ) : List Bool :=
  [true, decide (r % 2 = 1), true, decide ((r / 2) % 2 = 1), true, decide ((r / 4) % 2 = 1)]

private def base8Top (k : ℕ) (f : ℕ → ℕ) : ℕ :=
  8 ^ k + ∑ d ∈ Finset.range k, f d * 8 ^ d

private lemma encodeBinaryNat_eq_cons_of_ne_zero (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
      Nat.bit1_bits k]; rfl

private lemma encodeBinaryNat_mul_eight_add (q r : ℕ) (hq : q ≠ 0) (hr : r < 8) :
    encodeBinaryNat (8 * q + r) = octalBits r ++ encodeBinaryNat q := by
  rw [encodeBinaryNat_eq_cons_of_ne_zero (8 * q + r) (by omega),
    show (8 * q + r) % 2 = r % 2 by omega,
    show (8 * q + r) / 2 = 4 * q + r / 2 by omega,
    encodeBinaryNat_eq_cons_of_ne_zero (4 * q + r / 2) (by omega),
    show (4 * q + r / 2) % 2 = (r / 2) % 2 by omega,
    show (4 * q + r / 2) / 2 = 2 * q + r / 4 by omega,
    encodeBinaryNat_eq_cons_of_ne_zero (2 * q + r / 4) (by omega),
    show (2 * q + r / 4) % 2 = (r / 4) % 2 by omega,
    show (2 * q + r / 4) / 2 = q by omega]
  rfl

private lemma encodeBinaryNat_base8Top (k : ℕ) (f : ℕ → ℕ) (hf : ∀ d < k, f d < 8) :
    encodeBinaryNat (base8Top k f) =
      (List.range k).flatMap (fun d ↦ octalBits (f d)) ++ [true] := by
  induction k generalizing f with
  | zero =>
    simp only [base8Top, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero, List.range_zero,
      List.flatMap_nil, List.nil_append, encodeBinaryNat_def, Nat.one_bits]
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
      clear ih hsplit hpos hf
      induction k with
      | zero => rfl
      | succ k ihk =>
        calc List.range (k + 2)
            = List.range (k + 1) ++ [k + 1] := List.range_succ
          _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ihk]
          _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
          _ = 0 :: (List.range (k + 1)).map (· + 1) := by
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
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
    (hf : ∀ d < k, f d < 8) :
    encodeBinaryNatList [base8Top k f] =
      (List.range k).flatMap (fun d ↦ encodeOctalDigit (f d)) ++ [true, true, false, false] := by
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil,
    encodeBinaryNat_base8Top k f hf, List.flatMap_append, List.flatMap_assoc, List.append_assoc]
  rfl

/-! ### Section 2: Reduction Definition and Algebraic Soundness/Completeness -/

/-- Karp's base-8 polynomial-time reduction mapping a 3-SAT instance `Φ` to a list of natural
numbers whose two-way equal-sum partitionability coincides with the satisfiability of `Φ`. -/
def threeSATToPartition (Φ : ThreeSATInstance) : List ℕ :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let occurs (i : ℕ) (pol : Bool) (j : ℕ) : Bool :=
    (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
    (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
    (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
  let litCnt (j : ℕ) : ℕ :=
    ((List.range n).filter fun i ↦ occurs i true j).length +
    ((List.range n).filter fun i ↦ occurs i false j).length
  let varWt (i : ℕ) (pol : Bool) : ℕ :=
    8 ^ (m + i) + ∑ j ∈ Finset.range m, if occurs i pol j then 8 ^ j else 0
  let xs : List ℕ :=
    ((List.range n).flatMap fun i ↦ [varWt i true, varWt i false]) ++
    ((List.range m).flatMap fun j ↦ [8 ^ j, 8 ^ j])
  let b1 : ℕ := 8 ^ (m + n) + ∑ d ∈ Finset.range (m + n),
    (if d < m then litCnt d - 1 else 1) * 8 ^ d
  let b2 : ℕ := 8 ^ (m + n) + ∑ d ∈ Finset.range (m + n),
    (if d < m then 3 else 1) * 8 ^ d
  xs ++ [b1, b2]

/-- Definitional unfolding of `Computability.threeSATToPartition`. -/
lemma threeSATToPartition_def (Φ : ThreeSATInstance) :
    threeSATToPartition Φ =
      let n := Φ.numVars
      let m := Φ.clauses.length
      let occurs (i : ℕ) (pol : Bool) (j : ℕ) : Bool :=
        (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
        (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
        (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
      let litCnt (j : ℕ) : ℕ :=
        ((List.range n).filter fun i ↦ occurs i true j).length +
        ((List.range n).filter fun i ↦ occurs i false j).length
      let varWt (i : ℕ) (pol : Bool) : ℕ :=
        8 ^ (m + i) + ∑ j ∈ Finset.range m, if occurs i pol j then 8 ^ j else 0
      let xs : List ℕ :=
        ((List.range n).flatMap fun i ↦ [varWt i true, varWt i false]) ++
        ((List.range m).flatMap fun j ↦ [8 ^ j, 8 ^ j])
      let b1 : ℕ := 8 ^ (m + n) + ∑ d ∈ Finset.range (m + n),
        (if d < m then litCnt d - 1 else 1) * 8 ^ d
      let b2 : ℕ := 8 ^ (m + n) + ∑ d ∈ Finset.range (m + n),
        (if d < m then 3 else 1) * 8 ^ d
      xs ++ [b1, b2] := rfl

private def litOccurs (Φ : ThreeSATInstance) (i : ℕ) (pol : Bool) (j : ℕ) : Bool :=
  (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
  (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
  (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))

private def litCount (Φ : ThreeSATInstance) (j : ℕ) : ℕ :=
  ((List.range Φ.numVars).filter fun i ↦ litOccurs Φ i true j).length +
  ((List.range Φ.numVars).filter fun i ↦ litOccurs Φ i false j).length

private def varItem (Φ : ThreeSATInstance) (i : ℕ) (pol : Bool) : ℕ :=
  8 ^ (Φ.clauses.length + i) +
    ∑ j ∈ Finset.range Φ.clauses.length, if litOccurs Φ i pol j then 8 ^ j else 0

private def varItems (Φ : ThreeSATInstance) : List ℕ :=
  (List.range Φ.numVars).flatMap fun i ↦ [varItem Φ i true, varItem Φ i false]

private def slackItems (Φ : ThreeSATInstance) : List ℕ :=
  (List.range Φ.clauses.length).flatMap fun j ↦ [8 ^ j, 8 ^ j]

private def balItem1 (Φ : ThreeSATInstance) : ℕ :=
  base8Top (Φ.clauses.length + Φ.numVars)
    (fun d ↦ if d < Φ.clauses.length then litCount Φ d - 1 else 1)

private def balItem2 (Φ : ThreeSATInstance) : ℕ :=
  base8Top (Φ.clauses.length + Φ.numVars)
    (fun d ↦ if d < Φ.clauses.length then 3 else 1)

private lemma threeSATToPartition_eq (Φ : ThreeSATInstance) :
    threeSATToPartition Φ = varItems Φ ++ slackItems Φ ++ [balItem1 Φ, balItem2 Φ] := rfl

private lemma varItem_eq_base8Top (Φ : ThreeSATInstance) (i : ℕ) (pol : Bool) :
    varItem Φ i pol = base8Top (Φ.clauses.length + i)
      (fun d ↦ if decide (d < Φ.clauses.length) && litOccurs Φ i pol d then 1 else 0) := by
  simp only [varItem, base8Top, Finset.sum_range_add]
  congr 1
  have hzero : ∑ x ∈ Finset.range i,
      (if decide (Φ.clauses.length + x < Φ.clauses.length) &&
          litOccurs Φ i pol (Φ.clauses.length + x) then 1 else 0) *
        8 ^ (Φ.clauses.length + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      simp [show ¬ Φ.clauses.length + x < Φ.clauses.length by omega]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have hjm := Finset.mem_range.mp hj
    cases litOccurs Φ i pol j <;> simp [hjm]

private lemma litOccurs_true_iff {Φ : ThreeSATInstance} {i j : ℕ} {pol : Bool}
    (hj : j < Φ.clauses.length) :
    litOccurs Φ i pol j = true ↔
      ((Φ.clauses[j]'hj).1.1.val = i ∧ (Φ.clauses[j]'hj).1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.1.1.val = i ∧ (Φ.clauses[j]'hj).2.1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.2.1.val = i ∧ (Φ.clauses[j]'hj).2.2.2 = pol) := by
  simp [litOccurs, hj, Bool.or_eq_true, Bool.and_eq_true, or_assoc]

private lemma length_filter_range_eq_sum (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ∑ i ∈ Finset.range n, if p i = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    cases hp : p n <;> simp [hp]

private lemma litCount_eq_sum (Φ : ThreeSATInstance) (j : ℕ) :
    litCount Φ j = ∑ i ∈ Finset.range Φ.numVars,
      ((if litOccurs Φ i true j = true then 1 else 0) +
       (if litOccurs Φ i false j = true then 1 else 0)) := by
  rw [litCount, length_filter_range_eq_sum, length_filter_range_eq_sum, Finset.sum_add_distrib]

private lemma litCount_bounds (Φ : ThreeSATInstance) {j : ℕ} (hj : j < Φ.clauses.length) :
    1 ≤ litCount Φ j ∧ litCount Φ j ≤ 3 := by
  let c := Φ.clauses[j]'hj
  have hlo : 1 ≤ litCount Φ j := by
    have hmem : c.1.1.val ∈ Finset.range Φ.numVars := Finset.mem_range.mpr c.1.1.isLt
    have hocc : litOccurs Φ c.1.1.val c.1.2 j = true :=
      (litOccurs_true_iff hj).mpr (Or.inl ⟨rfl, rfl⟩)
    rw [litCount_eq_sum]
    have hterm : 1 ≤ (if litOccurs Φ c.1.1.val true j = true then 1 else 0) +
        (if litOccurs Φ c.1.1.val false j = true then 1 else 0) := by
      cases hc : c.1.2 <;> rw [hc] at hocc <;> simp [hocc]
    exact hterm.trans (Finset.single_le_sum (f := fun i ↦
        (if litOccurs Φ i true j = true then 1 else 0) +
        (if litOccurs Φ i false j = true then 1 else 0))
      (fun _ _ ↦ Nat.zero_le _) hmem)
  have hhi : litCount Φ j ≤ 3 := by
    let S : Finset (ℕ × Bool) :=
      {(c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2), (c.2.2.1.val, c.2.2.2)}
    let P (pol : Bool) : Finset (ℕ × Bool) :=
      ((Finset.range Φ.numVars).filter fun i ↦ litOccurs Φ i pol j = true).image (·, pol)
    have hcard_eq (pol : Bool) :
        ((List.range Φ.numVars).filter fun i ↦ litOccurs Φ i pol j).length = (P pol).card := by
      rw [length_filter_range_eq_sum,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_filter]
    have hsub (pol : Bool) : P pol ⊆ S := by
      intro ⟨i, b⟩ h
      rcases Finset.mem_image.mp h with ⟨i', hi', hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hocc := (litOccurs_true_iff hj).mp (Finset.mem_filter.mp hi').2
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hocc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)
    have hdisj : Disjoint (P true) (P false) := Finset.disjoint_left.mpr fun x hxT hxF ↦ by
      rcases Finset.mem_image.mp hxT with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hxF with ⟨_, _, h⟩
      exact Bool.noConfusion (Prod.mk.inj h).2
    have hScard : S.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
    rw [litCount, hcard_eq true, hcard_eq false, ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset (hsub true) (hsub false))).trans hScard
  exact ⟨hlo, hhi⟩

private lemma maskedSum_append (l₁ l₂ : List ℕ) (m₁ m₂ : List Bool) (side : Bool)
    (h₁ : m₁.length = l₁.length) :
    maskedSum (l₁ ++ l₂) (m₁ ++ m₂) side = maskedSum l₁ m₁ side + maskedSum l₂ m₂ side := by
  induction l₁ generalizing m₁ with
  | nil =>
    cases m₁ with
    | nil => simp
    | cons _ _ => simp at h₁
  | cons x xs ih =>
    cases m₁ with
    | nil => simp at h₁
    | cons b bs =>
      simp only [List.cons_append, maskedSum_cons, ih bs (by simpa using h₁), Nat.add_assoc]

private lemma maskedSum_replicate_true (l : List ℕ) :
    maskedSum l (List.replicate l.length true) true = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.replicate_succ, ih]

private lemma length_flatMap_pair {α : Type*} (k : ℕ) (g h : ℕ → α) :
    ((List.range k).flatMap fun r ↦ [g r, h r]).length = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp; omega

private lemma maskedSum_flatMap_pair (k : ℕ) (g h : ℕ → ℕ) (mask : List Bool)
    (hlen : mask.length = 2 * k) (side : Bool) :
    maskedSum ((List.range k).flatMap fun r ↦ [g r, h r]) mask side =
      ∑ r ∈ Finset.range k,
        ((if mask.getD (2 * r) false = side then g r else 0) +
         (if mask.getD (2 * r + 1) false = side then h r else 0)) := by
  induction k generalizing mask with
  | zero => simp
  | succ k ih =>
    let m₁ := mask.take (2 * k)
    let m₂ := mask.drop (2 * k)
    have hm : mask = m₁ ++ m₂ := (List.take_append_drop (2 * k) mask).symm
    have hm₁_len : m₁.length = 2 * k := by simp [m₁, hlen]
    have hm₂_len : m₂.length = 2 := by simp [m₂, hlen]; omega
    rcases m₂ with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨_, _⟩⟩⟩
    · simp at hm₂_len
    · simp at hm₂_len
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hm, maskedSum_append _ _ m₁ [b₁, b₂] side
          (by rw [hm₁_len, length_flatMap_pair]),
        ih m₁ hm₁_len, Finset.sum_range_succ, maskedSum_cons, maskedSum_cons, maskedSum_nil,
        add_zero]
      have hget_lt (idx : ℕ) (hidx : idx < 2 * k) :
          (m₁ ++ [b₁, b₂]).getD idx false = m₁.getD idx false := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      have hget_last0 : (m₁ ++ [b₁, b₂]).getD (2 * k) false = b₁ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          show 2 * k - m₁.length = 0 by omega]; rfl
      have hget_last1 : (m₁ ++ [b₁, b₂]).getD (2 * k + 1) false = b₂ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          show 2 * k + 1 - m₁.length = 1 by omega]; rfl
      rw [hget_last0, hget_last1]
      congr 1
      exact Finset.sum_congr rfl fun r hr ↦ by
        have hrk := Finset.mem_range.mp hr
        rw [hget_lt (2 * r) (by omega), hget_lt (2 * r + 1) (by omega)]
    · simp only [List.length_cons] at hm₂_len; omega

private def xsDigit (Φ : ThreeSATInstance) (mVar mSlack : List Bool) (side : Bool) (d : ℕ) : ℕ :=
  if d < Φ.clauses.length then
    (∑ i ∈ Finset.range Φ.numVars,
      ((if mVar.getD (2 * i) false = side ∧ litOccurs Φ i true d = true then 1 else 0) +
       (if mVar.getD (2 * i + 1) false = side ∧ litOccurs Φ i false d = true then 1 else 0))) +
    (if mSlack.getD (2 * d) false = side then 1 else 0) +
    (if mSlack.getD (2 * d + 1) false = side then 1 else 0)
  else
    (if mVar.getD (2 * (d - Φ.clauses.length)) false = side then 1 else 0) +
    (if mVar.getD (2 * (d - Φ.clauses.length) + 1) false = side then 1 else 0)

private lemma xs_maskedSum_eq_base8 (Φ : ThreeSATInstance) (mVar mSlack : List Bool)
    (hVar : mVar.length = 2 * Φ.numVars) (hSlack : mSlack.length = 2 * Φ.clauses.length)
    (side : Bool) :
    maskedSum (varItems Φ ++ slackItems Φ) (mVar ++ mSlack) side =
      ∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars), xsDigit Φ mVar mSlack side d * 8 ^ d := by
  let n := Φ.numVars; let m := Φ.clauses.length
  have hV : maskedSum (varItems Φ) mVar side =
      (∑ i ∈ Finset.range n,
        ((if mVar.getD (2 * i) false = side then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = side then 1 else 0)) * 8 ^ (m + i)) +
      ∑ j ∈ Finset.range m,
        (∑ i ∈ Finset.range n,
          ((if mVar.getD (2 * i) false = side ∧ litOccurs Φ i true j = true then 1 else 0) +
           (if mVar.getD (2 * i + 1) false = side ∧ litOccurs Φ i false j = true then 1 else 0))) *
        8 ^ j := by
    rw [varItems, maskedSum_flatMap_pair n _ _ mVar hVar side]
    have hterm (i : ℕ) :
        (if mVar.getD (2 * i) false = side then varItem Φ i true else 0) +
        (if mVar.getD (2 * i + 1) false = side then varItem Φ i false else 0) =
        ((if mVar.getD (2 * i) false = side then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = side then 1 else 0)) * 8 ^ (m + i) +
        ∑ j ∈ Finset.range m,
          ((if mVar.getD (2 * i) false = side ∧ litOccurs Φ i true j = true then 1 else 0) +
           (if mVar.getD (2 * i + 1) false = side ∧ litOccurs Φ i false j = true then 1 else 0)) *
          8 ^ j := by
      have hite (b : Bool) (pol : Bool) :
          (if b = side then varItem Φ i pol else 0) =
            (if b = side then 1 else 0) * 8 ^ (m + i) +
            ∑ j ∈ Finset.range m,
              (if b = side ∧ litOccurs Φ i pol j = true then 1 else 0) * 8 ^ j := by
        by_cases hb : b = side
        · simp only [hb, ↓reduceIte, one_mul, true_and, varItem]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            cases litOccurs Φ i pol j <;> simp
        · simp [hb]
      rw [hite _ true, hite _ false]
      have hsum_add :
          (∑ j ∈ Finset.range m,
            (if mVar.getD (2 * i) false = side ∧ litOccurs Φ i true j = true then 1 else 0) *
              8 ^ j) +
          (∑ j ∈ Finset.range m,
            (if mVar.getD (2 * i + 1) false = side ∧ litOccurs Φ i false j = true then 1 else 0) *
              8 ^ j) =
          ∑ j ∈ Finset.range m,
            ((if mVar.getD (2 * i) false = side ∧ litOccurs Φ i true j = true then 1 else 0) +
             (if mVar.getD (2 * i + 1) false = side ∧ litOccurs Φ i false j = true then 1 else 0)) *
              8 ^ j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (add_mul _ _ _).symm
      rw [add_mul]; omega
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
  have hS : maskedSum (slackItems Φ) mSlack side =
      ∑ j ∈ Finset.range m,
        ((if mSlack.getD (2 * j) false = side then 1 else 0) +
         (if mSlack.getD (2 * j + 1) false = side then 1 else 0)) * 8 ^ j := by
    rw [slackItems, maskedSum_flatMap_pair m _ _ mSlack hSlack side]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases h1 : mSlack.getD (2 * j) false = side <;>
        by_cases h2 : mSlack.getD (2 * j + 1) false = side
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2, add_mul, one_mul]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2,
          add_mul, one_mul, zero_mul]
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
          add_mul, one_mul, zero_mul]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; simp
  rw [maskedSum_append (varItems Φ) (slackItems Φ) mVar mSlack side
      (by rw [hVar, varItems, length_flatMap_pair]),
    hV, hS, Finset.sum_range_add]
  have hlo : ∑ d ∈ Finset.range m, xsDigit Φ mVar mSlack side d * 8 ^ d =
      (∑ j ∈ Finset.range m,
        (∑ i ∈ Finset.range n,
          ((if mVar.getD (2 * i) false = side ∧ litOccurs Φ i true j = true then 1 else 0) +
           (if mVar.getD (2 * i + 1) false = side ∧ litOccurs Φ i false j = true then 1 else 0))) *
        8 ^ j) +
      ∑ j ∈ Finset.range m,
        ((if mSlack.getD (2 * j) false = side then 1 else 0) +
         (if mSlack.getD (2 * j + 1) false = side then 1 else 0)) * 8 ^ j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hjm : j < Φ.clauses.length := Finset.mem_range.mp hj
      rw [xsDigit, ite_eq_left hjm, add_mul, add_mul, Nat.add_assoc, ← add_mul]
  have hhi : ∑ i ∈ Finset.range n, xsDigit Φ mVar mSlack side (m + i) * 8 ^ (m + i) =
      ∑ i ∈ Finset.range n,
        ((if mVar.getD (2 * i) false = side then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = side then 1 else 0)) * 8 ^ (m + i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hnot : ¬ m + i < Φ.clauses.length := by omega
      rw [xsDigit, ite_eq_right hnot, Nat.add_sub_cancel_left]
  rw [hlo, hhi]; omega

private lemma xsDigit_lt_eight (Φ : ThreeSATInstance) (mVar mSlack : List Bool) (side : Bool)
    (d : ℕ) : xsDigit Φ mVar mSlack side d < 8 := by
  dsimp only [xsDigit]
  by_cases hdm : d < Φ.clauses.length
  · rw [ite_eq_left hdm]
    have hsum_le :
        (∑ i ∈ Finset.range Φ.numVars,
          ((if mVar.getD (2 * i) false = side ∧ litOccurs Φ i true d = true then 1 else 0) +
           (if mVar.getD (2 * i + 1) false = side ∧ litOccurs Φ i false d = true then 1 else 0))) ≤
          litCount Φ d := by
      rw [litCount_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : (if mVar.getD (2 * i) false = side ∧ litOccurs Φ i true d = true then 1 else 0) ≤
          if litOccurs Φ i true d = true then 1 else 0 := by
        by_cases ha : litOccurs Φ i true d = true
        · rw [ite_eq_left ha]
          by_cases hb : mVar.getD (2 * i) false = side
          · rw [ite_eq_left ⟨hb, ha⟩]
          · rw [ite_eq_right (by intro h; exact hb h.1)]; omega
        · rw [ite_eq_right ha, ite_eq_right (by intro h; exact ha h.2)]
      have h2 : (if mVar.getD (2 * i + 1) false = side ∧ litOccurs Φ i false d = true
            then 1 else 0) ≤
          if litOccurs Φ i false d = true then 1 else 0 := by
        by_cases ha : litOccurs Φ i false d = true
        · rw [ite_eq_left ha]
          by_cases hb : mVar.getD (2 * i + 1) false = side
          · rw [ite_eq_left ⟨hb, ha⟩]
          · rw [ite_eq_right (by intro h; exact hb h.1)]; omega
        · rw [ite_eq_right ha, ite_eq_right (by intro h; exact ha h.2)]
      exact Nat.add_le_add h1 h2
    have hbd := (litCount_bounds Φ hdm).2
    have hs1 : (if mSlack.getD (2 * d) false = side then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hs2 : (if mSlack.getD (2 * d + 1) false = side then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    omega
  · rw [ite_eq_right hdm]
    have h1 : (if mVar.getD (2 * (d - Φ.clauses.length)) false = side then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have h2 : (if mVar.getD (2 * (d - Φ.clauses.length) + 1) false = side then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    omega

private lemma xs_sum_eq (Φ : ThreeSATInstance) :
    (varItems Φ ++ slackItems Φ).sum =
      ∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars),
        (if d < Φ.clauses.length then litCount Φ d + 2 else 2) * 8 ^ d := by
  let mV := List.replicate (2 * Φ.numVars) true
  let mS := List.replicate (2 * Φ.clauses.length) true
  have hlen : (varItems Φ ++ slackItems Φ).length = 2 * Φ.numVars + 2 * Φ.clauses.length := by
    simp [varItems, slackItems]; ring
  have hrep : List.replicate (varItems Φ ++ slackItems Φ).length true = mV ++ mS := by
    rw [hlen, List.replicate_add]
  rw [← maskedSum_replicate_true, hrep,
    xs_maskedSum_eq_base8 Φ mV mS (by simp [mV]) (by simp [mS]) true]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdlt := Finset.mem_range.mp hd
  have hgetV (idx : ℕ) (hidx : idx < 2 * Φ.numVars) : mV.getD idx false = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hidx]
  have hgetS (idx : ℕ) (hidx : idx < 2 * Φ.clauses.length) : mS.getD idx false = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hidx]
  dsimp only [xsDigit]
  by_cases hdm : d < Φ.clauses.length
  · rw [ite_eq_left hdm, ite_eq_left hdm, hgetS (2 * d) (by omega),
      hgetS (2 * d + 1) (by omega), litCount_eq_sum]
    simp only [↓reduceIte]
    have hcongr : ∑ i ∈ Finset.range Φ.numVars,
        ((if mV.getD (2 * i) false = true ∧ litOccurs Φ i true d = true then 1 else 0) +
         (if mV.getD (2 * i + 1) false = true ∧ litOccurs Φ i false d = true then 1 else 0)) =
        ∑ i ∈ Finset.range Φ.numVars,
          ((if litOccurs Φ i true d = true then 1 else 0) +
           (if litOccurs Φ i false d = true then 1 else 0)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hin := Finset.mem_range.mp hi
        rw [hgetV (2 * i) (by omega), hgetV (2 * i + 1) (by omega)]
        simp
    rw [hcongr]
  · rw [ite_eq_right hdm, ite_eq_right hdm, hgetV (2 * (d - Φ.clauses.length)) (by omega),
      hgetV (2 * (d - Φ.clauses.length) + 1) (by omega)]
    simp

private lemma balItems_sum_eq (Φ : ThreeSATInstance) :
    balItem1 Φ + balItem2 Φ =
      2 * 8 ^ (Φ.clauses.length + Φ.numVars) + (varItems Φ ++ slackItems Φ).sum := by
  simp only [balItem1, balItem2, base8Top, xs_sum_eq]
  have hcomb :
      (∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars),
        (if d < Φ.clauses.length then litCount Φ d - 1 else 1) * 8 ^ d) +
      (∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars),
        (if d < Φ.clauses.length then 3 else 1) * 8 ^ d) =
      ∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars),
        (if d < Φ.clauses.length then litCount Φ d + 2 else 2) * 8 ^ d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with hdm
    · have hlo := (litCount_bounds Φ hdm).1
      rw [← add_mul]; congr 1; omega
    · ring
  omega

private lemma getD_flatMap_pair (k : ℕ) (f g : ℕ → Bool) {r : ℕ} (hr : r < k) :
    ((List.range k).flatMap fun q ↦ [f q, g q]).getD (2 * r) false = f r ∧
    ((List.range k).flatMap fun q ↦ [f q, g q]).getD (2 * r + 1) false = g r := by
  induction k with
  | zero => exact (Nat.not_lt_zero r hr).elim
  | succ k ih =>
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

private lemma threeSATToPartition_sound (Φ : ThreeSATInstance)
    (hmem : threeSATToPartition Φ ∈ partitionLanguage) : Φ.IsSatisfiable := by
  rcases (mem_partitionLanguage_iff _).mp hmem with ⟨mask, hml, hmeq⟩
  rw [threeSATToPartition_eq] at hml hmeq
  let n := Φ.numVars; let m := Φ.clauses.length
  let T : ℕ := ∑ d ∈ Finset.range (m + n), (if d < m then 3 else 1) * 8 ^ d
  have hbal2 : balItem2 Φ = 8 ^ (m + n) + T := rfl
  have hbal_sum : balItem1 Φ + balItem2 Φ = 2 * 8 ^ (m + n) + (varItems Φ ++ slackItems Φ).sum :=
    balItems_sum_eq Φ
  have hbal1 : balItem1 Φ + T = 8 ^ (m + n) + (varItems Φ ++ slackItems Φ).sum := by
    rw [hbal2] at hbal_sum; omega
  have hxs_len : (varItems Φ ++ slackItems Φ).length = 2 * n + 2 * m := by
    simp [varItems, slackItems]; ring
  have htot : maskedSum (varItems Φ ++ slackItems Φ ++ [balItem1 Φ, balItem2 Φ]) mask true +
      maskedSum (varItems Φ ++ slackItems Φ ++ [balItem1 Φ, balItem2 Φ]) mask false =
      2 * 8 ^ (m + n) + 2 * (varItems Φ ++ slackItems Φ).sum := by
    rw [maskedSum_true_add_false _ mask hml, List.sum_append, List.sum_cons, List.sum_cons,
      List.sum_nil, add_zero, hbal_sum]; omega
  have hhalf (sd : Bool) :
      maskedSum (varItems Φ ++ slackItems Φ ++ [balItem1 Φ, balItem2 Φ]) mask sd =
        8 ^ (m + n) + (varItems Φ ++ slackItems Φ).sum := by
    cases sd <;> omega
  let mVar := mask.take (2 * n)
  let mRest := mask.drop (2 * n)
  let mSlack := mRest.take (2 * m)
  let mBal := mRest.drop (2 * m)
  have hmask_len : mask.length = 2 * n + 2 * m + 2 := by
    rw [hml, List.length_append, hxs_len]; rfl
  have hmVar_len : mVar.length = 2 * n := by
    simp [mVar, hmask_len, show 2 * n ≤ 2 * n + 2 * m + 2 by omega]
  have hmRest_len : mRest.length = 2 * m + 2 := by simp [mRest, hmask_len]; omega
  have hmSlack_len : mSlack.length = 2 * m := by simp [mSlack, hmRest_len]
  have hmBal_len : mBal.length = 2 := by simp [mBal, hmRest_len]
  rcases hmBal_eq : mBal with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨_, _⟩⟩⟩
  · simp [hmBal_eq] at hmBal_len
  · simp [hmBal_eq] at hmBal_len
  · have hmRest_eq : mSlack ++ [b₁, b₂] = mRest := by
      simpa [mBal, hmBal_eq] using List.take_append_drop (2 * m) mRest
    have hmask_eq : mask = (mVar ++ mSlack) ++ [b₁, b₂] := by
      rw [List.append_assoc, hmRest_eq]; exact (List.take_append_drop (2 * n) mask).symm
    have hsplit (sd : Bool) :
        maskedSum (varItems Φ ++ slackItems Φ ++ [balItem1 Φ, balItem2 Φ]) mask sd =
          maskedSum (varItems Φ ++ slackItems Φ) (mVar ++ mSlack) sd +
          (if b₁ = sd then balItem1 Φ else 0) + (if b₂ = sd then balItem2 Φ else 0) := by
      rw [hmask_eq, maskedSum_append (varItems Φ ++ slackItems Φ) [balItem1 Φ, balItem2 Φ]
        (mVar ++ mSlack) [b₁, b₂] sd (by simp [hxs_len, hmVar_len, hmSlack_len]),
        maskedSum_cons, maskedSum_cons, maskedSum_nil, add_zero, Nat.add_assoc]
    have hb_ne : b₁ ≠ b₂ := by
      intro heq; subst heq
      have h1 := hsplit b₁; rw [hhalf b₁] at h1; simp only [↓reduceIte] at h1
      have hpos : 0 < 8 ^ (m + n) := by positivity
      omega
    have hxs_T : maskedSum (varItems Φ ++ slackItems Φ) (mVar ++ mSlack) b₁ = T := by
      have h1 := hsplit b₁; rw [hhalf b₁] at h1
      simp only [↓reduceIte, show ¬ b₂ = b₁ from hb_ne.symm] at h1; omega
    rw [xs_maskedSum_eq_base8 Φ mVar mSlack hmVar_len hmSlack_len b₁] at hxs_T
    have hdig := base8_digits_unique (m + n) (xsDigit Φ mVar mSlack b₁)
      (fun d ↦ if d < m then 3 else 1)
      (fun d _ ↦ xsDigit_lt_eight Φ mVar mSlack b₁ d)
      (fun d _ ↦ by split_ifs <;> omega) hxs_T
    let τ : Fin n → Bool := fun v ↦ decide (mVar.getD (2 * v.val) false = b₁)
    refine ⟨τ, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hdj := hdig j (by omega)
    have hjm : j < Φ.clauses.length := hj
    rw [xsDigit, ite_eq_left hjm, ite_eq_left hj] at hdj
    have hs1 : (if mSlack.getD (2 * j) false = b₁ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hs2 : (if mSlack.getD (2 * j + 1) false = b₁ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hsum_ge : 1 ≤ ∑ i ∈ Finset.range n,
        ((if mVar.getD (2 * i) false = b₁ ∧ litOccurs Φ i true j = true then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = b₁ ∧ litOccurs Φ i false j = true then 1 else 0)) := by
      change 1 ≤ ∑ i ∈ Finset.range Φ.numVars,
        ((if mVar.getD (2 * i) false = b₁ ∧ litOccurs Φ i true j = true then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = b₁ ∧ litOccurs Φ i false j = true then 1 else 0))
      omega
    have hpos_sum : ∑ i ∈ Finset.range n,
        ((if mVar.getD (2 * i) false = b₁ ∧ litOccurs Φ i true j = true then 1 else 0) +
         (if mVar.getD (2 * i + 1) false = b₁ ∧ litOccurs Φ i false j = true
            then 1 else 0)) ≠ 0 := by omega
    obtain ⟨i, hi_mem, hi_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum
    have hin : i < n := Finset.mem_range.mp hi_mem
    have hdi := hdig (m + i) (by omega)
    have hnot : ¬ m + i < m := by omega
    have hnot' : ¬ Φ.clauses.length + i < Φ.clauses.length := by omega
    rw [xsDigit, ite_eq_right hnot', ite_eq_right hnot] at hdi
    change
      (if mVar.getD (2 * (m + i - Φ.clauses.length)) false = b₁ then 1 else 0) +
      (if mVar.getD (2 * (m + i - Φ.clauses.length) + 1) false = b₁ then 1 else 0) = 1 at hdi
    rw [show m + i - Φ.clauses.length = i by omega] at hdi
    have hocc : litOccurs Φ i (τ ⟨i, hin⟩) j = true := by
      by_cases hT : mVar.getD (2 * i) false = b₁
      · have hF : mVar.getD (2 * i + 1) false ≠ b₁ := by
          intro hF; rw [ite_eq_left hT, ite_eq_left hF] at hdi; omega
        simp only [hT, hF, true_and, false_and, ↓reduceIte, add_zero] at hi_pos
        have hlt : litOccurs Φ i true j = true := by by_contra h; simp [h] at hi_pos
        have htau : τ ⟨i, hin⟩ = true := decide_eq_true hT
        rwa [htau]
      · have hF : mVar.getD (2 * i + 1) false = b₁ := by
          by_contra hF; rw [ite_eq_right hT, ite_eq_right hF] at hdi; omega
        simp only [hT, hF, true_and, false_and, ↓reduceIte, zero_add] at hi_pos
        have hlt : litOccurs Φ i false j = true := by by_contra h; simp [h] at hi_pos
        have htau : τ ⟨i, hin⟩ = false := decide_eq_false hT
        rwa [htau]
    rw [ThreeSATClause.satisfies_iff]
    rcases (litOccurs_true_iff hj).mp hocc with ⟨hv, hp⟩ | ⟨hv, hp⟩ | ⟨hv, hp⟩
    · left; have hfin : (Φ.clauses[j]'hj).1.1 = ⟨i, hin⟩ := Fin.ext hv; rw [hfin, hp]
    · right; left; have hfin : (Φ.clauses[j]'hj).2.1.1 = ⟨i, hin⟩ := Fin.ext hv; rw [hfin, hp]
    · right; right; have hfin : (Φ.clauses[j]'hj).2.2.1 = ⟨i, hin⟩ := Fin.ext hv; rw [hfin, hp]
  · simp only [hmBal_eq, List.length_cons] at hmBal_len; omega

private lemma threeSATToPartition_complete (Φ : ThreeSATInstance) (hsat : Φ.IsSatisfiable) :
    threeSATToPartition Φ ∈ partitionLanguage := by
  rcases hsat with ⟨τ, hτ⟩
  rw [mem_partitionLanguage_iff, threeSATToPartition_eq]
  let n := Φ.numVars; let m := Φ.clauses.length
  let T : ℕ := ∑ d ∈ Finset.range (m + n), (if d < m then 3 else 1) * 8 ^ d
  have hbal2 : balItem2 Φ = 8 ^ (m + n) + T := rfl
  have hbal_sum : balItem1 Φ + balItem2 Φ = 2 * 8 ^ (m + n) + (varItems Φ ++ slackItems Φ).sum :=
    balItems_sum_eq Φ
  have hbal1 : balItem1 Φ + T = 8 ^ (m + n) + (varItems Φ ++ slackItems Φ).sum := by
    rw [hbal2] at hbal_sum; omega
  let τNat (i : ℕ) : Bool := if h : i < n then τ ⟨i, h⟩ else false
  let clauseSatCnt (j : ℕ) : ℕ :=
    ∑ i ∈ Finset.range n, if litOccurs Φ i (τNat i) j = true then 1 else 0
  let mVar : List Bool := (List.range n).flatMap fun i ↦ [τNat i, !(τNat i)]
  let mSlack : List Bool := (List.range m).flatMap fun j ↦
    [decide (clauseSatCnt j ≤ 2), decide (clauseSatCnt j ≤ 1)]
  have hmVar_len : mVar.length = 2 * n := length_flatMap_pair n _ _
  have hmSlack_len : mSlack.length = 2 * m := length_flatMap_pair m _ _
  have hxs_T : maskedSum (varItems Φ ++ slackItems Φ) (mVar ++ mSlack) true = T := by
    rw [xs_maskedSum_eq_base8 Φ mVar mSlack hmVar_len hmSlack_len true]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdlt := Finset.mem_range.mp hd
    congr 1; dsimp only [xsDigit]
    by_cases hdm : d < m
    · rw [ite_eq_left hdm, ite_eq_left hdm]
      have hvar_eq : (∑ i ∈ Finset.range n,
          ((if mVar.getD (2 * i) false = true ∧ litOccurs Φ i true d = true then 1 else 0) +
           (if mVar.getD (2 * i + 1) false = true ∧ litOccurs Φ i false d = true
              then 1 else 0))) = clauseSatCnt d := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨h0, h1⟩ :=
          getD_flatMap_pair n (fun q ↦ τNat q) (fun q ↦ !(τNat q)) (Finset.mem_range.mp hi)
        change mVar.getD (2 * i) false = τNat i at h0
        change mVar.getD (2 * i + 1) false = !(τNat i) at h1
        rw [h0, h1]; cases τNat i <;> simp
      have hlo : 1 ≤ clauseSatCnt d := by
        have hcsat :=
          ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[d]'hdm) (List.getElem_mem hdm))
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
      have hhi : clauseSatCnt d ≤ 3 := by
        have hle : clauseSatCnt d ≤ litCount Φ d := by
          rw [litCount_eq_sum]
          exact Finset.sum_le_sum fun i _ ↦ by cases τNat i <;> simp
        exact hle.trans (litCount_bounds Φ hdm).2
      obtain ⟨hs0, hs1⟩ := getD_flatMap_pair m (fun j ↦ decide (clauseSatCnt j ≤ 2))
        (fun j ↦ decide (clauseSatCnt j ≤ 1)) hdm
      change mSlack.getD (2 * d) false = decide (clauseSatCnt d ≤ 2) at hs0
      change mSlack.getD (2 * d + 1) false = decide (clauseSatCnt d ≤ 1) at hs1
      rw [hvar_eq, hs0, hs1]
      have : clauseSatCnt d = 1 ∨ clauseSatCnt d = 2 ∨ clauseSatCnt d = 3 := by omega
      rcases this with h | h | h <;> simp [h]
    · rw [ite_eq_right hdm, ite_eq_right hdm]
      obtain ⟨h0, h1⟩ :=
        getD_flatMap_pair n (fun q ↦ τNat q) (fun q ↦ !(τNat q)) (r := d - m) (by omega)
      change mVar.getD (2 * (d - m)) false = τNat (d - m) at h0
      change mVar.getD (2 * (d - m) + 1) false = !(τNat (d - m)) at h1
      rw [h0, h1]; cases τNat (d - m) <;> simp
  refine ⟨(mVar ++ mSlack) ++ [true, false], ?_, ?_⟩
  · simp [varItems, slackItems, hmVar_len, hmSlack_len, n, m]; ring
  · have hxs_len : (mVar ++ mSlack).length = (varItems Φ ++ slackItems Φ).length := by
      simp [varItems, slackItems, hmVar_len, hmSlack_len, n, m]; ring
    have hcomp := maskedSum_true_add_false (varItems Φ ++ slackItems Φ) (mVar ++ mSlack) hxs_len
    rw [maskedSum_append _ [balItem1 Φ, balItem2 Φ] _ [true, false] true hxs_len,
      maskedSum_append _ [balItem1 Φ, balItem2 Φ] _ [true, false] false hxs_len,
      maskedSum_cons, maskedSum_cons, maskedSum_nil,
      maskedSum_cons, maskedSum_cons, maskedSum_nil]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add]
    rw [hxs_T] at hcomp ⊢
    omega

/-- Exact soundness and completeness of Karp's 3-SAT-to-Partition reduction:
`threeSATToPartition Φ ∈ partitionLanguage` if and only if `Φ ∈ threeSATLanguage`. -/
theorem threeSATToPartition_mem_partitionLanguage_iff (Φ : ThreeSATInstance) :
    threeSATToPartition Φ ∈ partitionLanguage ↔ Φ ∈ threeSATLanguage :=
  ⟨threeSATToPartition_sound Φ, threeSATToPartition_complete Φ⟩

/-- Every list produced by `threeSATToPartition Φ` has length `≥ 2` and strictly positive entries
(`≥ 1`), so `threeSATToPartition Φ ∈ posPartitionLanguage` if and only if `Φ ∈ threeSATLanguage`. -/
theorem threeSATToPartition_mem_posPartitionLanguage_iff (Φ : ThreeSATInstance) :
    threeSATToPartition Φ ∈ posPartitionLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_posPartitionLanguage_iff, threeSATToPartition_mem_partitionLanguage_iff]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, ?_, h⟩⟩
  · rw [threeSATToPartition_eq, List.length_append]
    simp only [List.length_cons, List.length_nil]; omega
  · intro d hd
    rw [threeSATToPartition_eq, List.mem_append, List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · simp only [varItems, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with ⟨i, _, rfl | rfl⟩
      · have : 0 < 8 ^ (Φ.clauses.length + i) := by positivity
        dsimp only [varItem]; omega
      · have : 0 < 8 ^ (Φ.clauses.length + i) := by positivity
        dsimp only [varItem]; omega
    · simp only [slackItems, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with ⟨j, _, rfl | rfl⟩ <;> exact Nat.one_le_pow j 8 (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      have : 0 < 8 ^ (Φ.clauses.length + Φ.numVars) := Nat.one_le_pow _ 8 (by decide)
      rcases hd with rfl | rfl <;> (dsimp only [balItem1, balItem2, base8Top]; omega)

/-! ### Section 3: Polynomial-Time Computability via Direct 3-Bit Octal Chunks -/

section PolyCombinators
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

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons

private lemma poly_encodeOctalDigit [Finite αΓ] {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeOctalDigit (f x)) := by
  let b0 := peq (pmod hf (pconst 2)) (pconst 1)
  let b1 := peq (pmod (pdiv hf (pconst 2)) (pconst 2)) (pconst 1)
  let b2 := peq (pmod (pdiv hf (pconst 4)) (pconst 2)) (pconst 1)
  exact pcons (pconst true) (pcons b0 (pcons (pconst true) (pcons b1
    (pcons (pconst true) (pcons b2 (pconst (eb := (id : List Bool → List Bool)) []))))))

private lemma poly_litOccurs [Finite αΓ] {fΦ : α → ThreeSATInstance} {fi fj : α → ℕ} (pol : Bool)
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hi : ComputableInPolyTime ea unaryUnit fi)
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBool (fun x ↦ litOccurs (fΦ x) (fi x) pol (fj x)) := by
  let hΦj := hΦ.prodMk hj
  let h1 := (peq (hΦj.comp computableInPolyTime_clauseLit1Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit1Pol).beq_bool (pconst pol))
  let h2 := (peq (hΦj.comp computableInPolyTime_clauseLit2Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit2Pol).beq_bool (pconst pol))
  let h3 := (peq (hΦj.comp computableInPolyTime_clauseLit3Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit3Pol).beq_bool (pconst pol))
  exact (h1.or h2).or h3

end PolyCombinators

/-- `threeSATToPartition` is computable in polynomial time from `encodeThreeSAT` to
`encodeBinaryNatList`. -/
theorem computableInPolyTime_threeSATToPartition :
    ComputableInPolyTime encodeThreeSAT encodeBinaryNatList threeSATToPartition := by
  let eid := (id : List Bool → List Bool)
  let encΦi := encodeProdList encodeThreeSAT unaryUnit
  let hVarEnc (pol : Bool) : ComputableInPolyTime encΦi eid (fun p : ThreeSATInstance × ℕ ↦
      (List.range (p.1.clauses.length + p.2)).flatMap
        (fun d ↦ encodeOctalDigit
          (if decide (d < p.1.clauses.length) && litOccurs p.1 p.2 pol d then 1 else 0)) ++
      [true, true, false, false]) := by
    have hcond := (plt psnd ((pfst.comp pfst).comp computableInPolyTime_numClauses_threeSAT)).and
      (poly_litOccurs pol (pfst.comp pfst) (pfst.comp psnd) psnd)
    have hdig := ComputableInPolyTime.ite hcond (pconst (eb := unaryUnit) 1) (pconst 0)
    have hbd := padd (pfst.comp computableInPolyTime_numClauses_threeSAT) psnd
    exact papp (hbd.build_flatMap_bool (poly_encodeOctalDigit hdig))
      (pconst [true, true, false, false])
  have hPart1 := computableInPolyTime_numVars_threeSAT.build_flatMap_bool
    (papp (hVarEnc true) (hVarEnc false))
  have hSlackOne : ComputableInPolyTime encΦi eid (fun p : ThreeSATInstance × ℕ ↦
      (List.range p.2).flatMap (fun _ ↦ encodeOctalDigit 0) ++ [true, true, false, false]) :=
    papp (psnd.build_flatMap_bool (pconst (eb := eid) (encodeOctalDigit 0)))
      (pconst [true, true, false, false])
  have hPart2 := computableInPolyTime_numClauses_threeSAT.build_flatMap_bool
    (papp hSlackOne hSlackOne)
  have hLitCnt : ComputableInPolyTime encΦi unaryUnit (fun p : ThreeSATInstance × ℕ ↦
      litCount p.1 p.2) :=
    padd ((pfst.comp computableInPolyTime_numVars_threeSAT).count_lt
        (poly_litOccurs true (pfst.comp pfst) psnd (pfst.comp psnd)))
      ((pfst.comp computableInPolyTime_numVars_threeSAT).count_lt
        (poly_litOccurs false (pfst.comp pfst) psnd (pfst.comp psnd)))
  have hD := padd computableInPolyTime_numClauses_threeSAT computableInPolyTime_numVars_threeSAT
  have hBal1 := papp (hD.build_flatMap_bool (poly_encodeOctalDigit (ComputableInPolyTime.ite
      (plt psnd (pfst.comp computableInPolyTime_numClauses_threeSAT))
      (psub hLitCnt (pconst 1)) (pconst 1))))
    (pconst [true, true, false, false])
  have hBal2 := papp (hD.build_flatMap_bool (poly_encodeOctalDigit (ComputableInPolyTime.ite
      (plt psnd (pfst.comp computableInPolyTime_numClauses_threeSAT))
      (pconst 3) (pconst 1))))
    (pconst [true, true, false, false])
  refine (papp (papp hPart1 hPart2) (papp hBal1 hBal2)).of_encode_eq fun Φ ↦ ?_
  rw [threeSATToPartition_eq, encodeBinaryNatList_append, encodeBinaryNatList_append]
  congr 1
  · congr 1
    · rw [varItems, encodeBinaryNatList_flatMap]
      refine List.flatMap_congr fun i _ ↦ ?_
      rw [show [varItem Φ i true, varItem Φ i false] = [varItem Φ i true] ++ [varItem Φ i false]
          from rfl, encodeBinaryNatList_append,
        varItem_eq_base8Top Φ i true, varItem_eq_base8Top Φ i false,
        encodeBinaryNatList_singleton_base8Top _ _ (fun _ _ ↦ by split_ifs <;> omega),
        encodeBinaryNatList_singleton_base8Top _ _ (fun _ _ ↦ by split_ifs <;> omega)]
    · rw [slackItems, encodeBinaryNatList_flatMap]
      refine List.flatMap_congr fun j _ ↦ ?_
      have h8 : 8 ^ j = base8Top j (fun _ ↦ 0) := by simp [base8Top]
      rw [show [8 ^ j, 8 ^ j] = [8 ^ j] ++ [8 ^ j] from rfl, encodeBinaryNatList_append, h8,
        encodeBinaryNatList_singleton_base8Top j (fun _ ↦ 0) (fun _ _ ↦ by decide)]
  · rw [show [balItem1 Φ, balItem2 Φ] = [balItem1 Φ] ++ [balItem2 Φ] from rfl,
      encodeBinaryNatList_append, balItem1, balItem2,
      encodeBinaryNatList_singleton_base8Top _ _ (fun d _ ↦ by
        split_ifs with hdm
        · have := (litCount_bounds Φ hdm).2; omega
        · omega),
      encodeBinaryNatList_singleton_base8Top _ _ (fun _ _ ↦ by split_ifs <;> omega)]
    congr 1 <;> [congr 1; congr 1] <;>
      exact List.flatMap_congr fun d _ ↦ by by_cases hdm : d < Φ.clauses.length <;> simp [hdm]

/-! ### Section 4: Karp Reductions and Non-Vacuity Witnesses -/

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `partitionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_partition :
    PolyTimeManyOneReducible encodeThreeSAT encodeBinaryNatList
      threeSATLanguage partitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToPartition, computableInPolyTime_threeSATToPartition,
     fun Φ ↦ (threeSATToPartition_mem_partitionLanguage_iff Φ).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `posPartitionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_posPartition :
    PolyTimeManyOneReducible encodeThreeSAT encodeBinaryNatList
      threeSATLanguage posPartitionLanguage :=
  polyTimeManyOneReducible_threeSAT_partition.trans
    polyTimeManyOneReducible_partition_posPartition

/-- Concrete yes-instance witness: `threeSATToPartition satWitnessThreeSAT ∈ partitionLanguage`. -/
theorem threeSATToPartition_satWitnessThreeSAT_mem :
    threeSATToPartition satWitnessThreeSAT ∈ partitionLanguage :=
  (threeSATToPartition_mem_partitionLanguage_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete no-instance witness: `threeSATToPartition unsatWitnessThreeSAT ∉ partitionLanguage`. -/
theorem threeSATToPartition_unsatWitnessThreeSAT_not_mem :
    threeSATToPartition unsatWitnessThreeSAT ∉ partitionLanguage :=
  fun h ↦ unsatWitnessThreeSAT_not_mem
    ((threeSATToPartition_mem_partitionLanguage_iff unsatWitnessThreeSAT).mp h)

end Computability
