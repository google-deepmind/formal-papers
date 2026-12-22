module

public import PaperLib.Combinatorics.Words.Necklace
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Necklace Frequency, Cutting–Stitching Equivalence, and Moreau–Meštrović Enumeration

This module extends the cyclic-rotation necklace theory of
`PaperLib.Combinatorics.Words.Necklace` with periodicity indices (frequencies), minimal
rotational periods, cutting and stitching equivalences, letter multiplicities and binary weights,
and the Moreau–Meštrović fixed-weight aperiodic necklace formula:

1. **Word and necklace frequency and minimal period (`[NeZero n]`)**:
   `Necklace.wordFreq n v` is the cardinality of the stabilizer of `v : Fin n → α` under the cyclic
   group action of `Multiplicative (ZMod n)`. It descends to `Necklace.freq x`, pairs with minimal
   period `Necklace.wordPeriod n v = n / Necklace.wordFreq n v` and
   `Necklace.period x = n / x.freq`, governs all rotation-invariance conditions
   (`Necklace.wordRotate_eq_self_iff_wordPeriod_dvd`, `Necklace.dvd_wordFreq_iff`), characterizes
   `x.freq` as the largest divisor splitting a representative into equal contiguous segments
   (`Necklace.freq_eq_max`), and defines aperiodicity `Necklace.IsAperiodic`.
2. **Cutting and stitching equivalence**:
   for `d ∣ n` (`[NeZero n]`), `Necklace.cutEquiv` establishes an explicit bijection between
   `{x : Necklace α n // d ∣ x.freq}` and `Necklace α (n / d)` dividing frequencies by `d`
   (`Necklace.freq_cutEquiv`), specializing to `Necklace.cutAperiodicEquiv` between necklaces of
   frequency `d` and aperiodic necklaces of length `n / d`.
3. **Letter multiplicity, binary weight, and Moreau–Meštrović enumeration**:
   `Necklace.letterCount` and `Necklace.weight` are well-defined invariants multiplied by `d` under
   cutting (`Necklace.letterCount_cutEquiv`, `Necklace.weight_cutEquiv_mul`). Combining the
   orbit-stabilizer fiber cardinality (`Necklace.card_fiber_mk`) with Möbius inversion yields the
   Moreau–Meštrović formula for fixed-weight aperiodic binary necklaces
   (`Necklace.card_weight_isAperiodic_mul`, `Necklace.card_weight_isAperiodic_rat`) and the
   divisor-restricted necklace count (`Necklace.card_weight_freq_dvd`), together with concrete
   witnesses.

## Main declarations

* `Necklace.wordFreq`, `Necklace.wordFreq_def`, `Necklace.wordFreq_eq_card_filter`,
  `Necklace.wordFreq_pos`, `Necklace.wordFreq_dvd`, `Necklace.wordFreq_le`,
  `Necklace.wordFreq_wordRotate`, `Necklace.wordFreq_const`:
  stabilizer cardinality of `v : Fin n → α` under `Multiplicative (ZMod n)`.
* `Necklace.ind`, `Necklace.neZero_div_of_dvd`, `Necklace.freq`, `Necklace.freq_def`,
  `Necklace.freq_mk`, `Necklace.freq_pos`, `Necklace.freq_dvd`, `Necklace.freq_le`,
  `Necklace.freq_const`:
  rotational frequency of an `n`-bead necklace (`[NeZero n]`) and quotient induction helper.
* `Necklace.wordPeriod`, `Necklace.wordPeriod_def`, `Necklace.wordPeriod_mul_wordFreq`,
  `Necklace.wordFreq_mul_wordPeriod`, `Necklace.wordPeriod_pos`, `Necklace.wordPeriod_dvd`,
  `Necklace.wordPeriod_le`, `Necklace.wordPeriod_wordRotate`, `Necklace.period`,
  `Necklace.period_def`, `Necklace.period_mk`, `Necklace.period_mul_freq`,
  `Necklace.freq_mul_period`, `Necklace.period_pos`, `Necklace.period_dvd`, `Necklace.period_le`:
  minimal rotational period of words and necklaces (`[NeZero n]`).
* `Necklace.wordRotate_eq_self_iff_wordPeriod_dvd`, `Necklace.dvd_wordFreq_iff`,
  `Necklace.dvd_wordFreq_iff_forall_mod`, `Necklace.dvd_freq_iff_exists_wordRotate`,
  `Necklace.dvd_freq_iff_forall_wordRotate`, `Necklace.dvd_freq_iff_exists_segment`,
  `Necklace.freq_eq_max`:
  divisibility characterization of cyclic invariance and maximal-segment characterization of
  `Necklace.freq`.
* `Necklace.IsAperiodic`, `Necklace.isAperiodic_def`, `Necklace.isAperiodic_iff`,
  `Necklace.instDecidablePredIsAperiodic`:
  aperiodic (primitive) necklaces (`x.freq = 1`) and decidability under `[DecidableEq α]`.
* `Necklace.cutEquiv`, `Necklace.cutEquiv_mk`, `Necklace.cutEquiv_symm_mk`,
  `Necklace.freq_cutEquiv`, `Necklace.freq_cutEquiv_eq_div`, `Necklace.cutAperiodicEquiv`,
  `Necklace.cutAperiodicEquiv_apply`, `Necklace.cutAperiodicEquiv_symm_apply`:
  cutting and stitching equivalences for `d ∣ n` and their aperiodic specialization.
* `Necklace.letterCount`, `Necklace.letterCount_def`, `Necklace.letterCount_mk`,
  `Necklace.letterCount_le`, `Necklace.weight`, `Necklace.weight_def`, `Necklace.weight_mk`,
  `Necklace.weight_le`, `Necklace.letterCount_cutEquiv`, `Necklace.dvd_letterCount_of_dvd_freq`,
  `Necklace.weight_cutEquiv_mul`, `Necklace.weight_cutEquiv`, `Necklace.dvd_weight_of_dvd_freq`:
  letter multiplicity, binary weight, and scaling under cutting.
* `Necklace.card_fiber_mk`, `Necklace.card_weight_freq_eq`,
  `Necklace.card_weight_isAperiodic_mul`, `Necklace.card_weight_isAperiodic_rat`,
  `Necklace.card_weight_freq_dvd`:
  orbit-fiber cardinality, fixed-weight fixed-frequency bijection count, Moreau–Meštrović formula
  over `ℤ` and `ℚ`, and divisor-filtered binary necklace count.
* `Necklace.card_bool_four_two_isAperiodic`, `Necklace.card_bool_four_two_freq_two`,
  `Necklace.card_bool_four_zero_isAperiodic`, `Necklace.isAperiodic_mk_0011`,
  `Necklace.not_isAperiodic_mk_0101`, `Necklace.not_isAperiodic_mk_false`:
  concrete positive, negative, and boundary witnesses.

## References

* Steven S Poon, *Partition function of the cyclic group*, arXiv:1906.00366 (2019) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Necklace ArithmeticFunction.Moebius

namespace Necklace

/-! ### Word and necklace frequency, minimal period, and aperiodicity -/

section FrequencyAndPeriod

/-- Induction principle on `Necklace α n` phrased directly in terms of `Necklace.mk`. -/
@[elab_as_elim]
protected theorem ind {α : Type*} {n : ℕ} {motive : Necklace α n → Prop}
    (h : ∀ v : Fin n → α, motive (Necklace.mk v)) (x : Necklace α n) : motive x :=
  Quotient.ind h x

/-- A divisor `d` of a nonzero natural number `n` yields a nonzero quotient `n / d`. -/
theorem neZero_div_of_dvd {n d : ℕ} [NeZero n] (hd : d ∣ n) : NeZero (n / d) :=
  ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd)
    (Nat.pos_of_dvd_of_pos hd (NeZero.pos n))).ne'⟩

/-- The rotational frequency (periodicity index) of a length-`n` word `v : Fin n → α` (`n ≠ 0`),
defined as the order of its stabilizer under the cyclic group action of
`Multiplicative (ZMod n)`. -/
noncomputable def wordFreq (n : ℕ) [NeZero n] {α : Type*} (v : Fin n → α) : ℕ :=
  Nat.card (MulAction.stabilizer (Multiplicative (ZMod n)) v)

/-- Defining equation for `wordFreq`. -/
theorem wordFreq_def (n : ℕ) [NeZero n] {α : Type*} (v : Fin n → α) :
    wordFreq n v = Nat.card (MulAction.stabilizer (Multiplicative (ZMod n)) v) :=
  rfl

/-- Under `[DecidableEq α]`, `wordFreq n v` equals the number of residues `k : ZMod n` whose shift
fixes `v`. -/
theorem wordFreq_eq_card_filter {n : ℕ} [NeZero n] {α : Type*} [DecidableEq α]
    (v : Fin n → α) :
    wordFreq n v = (Finset.univ.filter fun k : ZMod n ↦ wordRotate n k.val v = v).card := by
  let e : MulAction.stabilizer (Multiplicative (ZMod n)) v ≃
      {k : ZMod n // wordRotate n k.val v = v} :=
    { toFun := fun g ↦ ⟨g.val.toAdd, by
        have hg := MulAction.mem_stabilizer_iff.mp g.property
        rwa [cyclicRotateMulAction_smul] at hg⟩
      invFun := fun k ↦ ⟨Multiplicative.ofAdd k.val, by
        rw [MulAction.mem_stabilizer_iff, cyclicRotateMulAction_smul]
        exact k.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [wordFreq_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The rotational frequency of any positive-length word is strictly positive. -/
theorem wordFreq_pos {n : ℕ} [NeZero n] {α : Type*} (v : Fin n → α) : 0 < wordFreq n v := by
  rw [wordFreq_def]
  exact Nat.card_pos

/-- The rotational frequency of a word of length `n ≠ 0` divides `n`. -/
theorem wordFreq_dvd {n : ℕ} [NeZero n] {α : Type*} (v : Fin n → α) : wordFreq n v ∣ n := by
  rw [wordFreq_def]
  have hdvd := Subgroup.card_subgroup_dvd_card (MulAction.stabilizer (Multiplicative (ZMod n)) v)
  rwa [Nat.card_eq_fintype_card (α := Multiplicative (ZMod n)),
    Fintype.card_multiplicative, ZMod.card] at hdvd

/-- The rotational frequency of a word of length `n ≠ 0` is at most `n`. -/
theorem wordFreq_le {n : ℕ} [NeZero n] {α : Type*} (v : Fin n → α) : wordFreq n v ≤ n :=
  Nat.le_of_dvd (NeZero.pos n) (wordFreq_dvd v)

/-- Cyclically rotating a word preserves its rotational frequency. -/
@[simp]
theorem wordFreq_wordRotate {n : ℕ} [NeZero n] {α : Type*} (k : ℕ) (v : Fin n → α) :
    wordFreq n (wordRotate n k v) = wordFreq n v := by
  let g : Multiplicative (ZMod n) := Multiplicative.ofAdd (k : ZMod n)
  have hrot : wordRotate n k v = g • v := by
    simp only [g, cyclicRotateMulAction_smul, toAdd_ofAdd, ZMod.val_natCast, wordRotate_mod]
  have e : MulAction.stabilizer (Multiplicative (ZMod n)) v ≃*
      MulAction.stabilizer (Multiplicative (ZMod n)) (wordRotate n k v) :=
    MulAction.stabilizerEquivStabilizer hrot
  rw [wordFreq_def, wordFreq_def]
  exact (Nat.card_congr e.toEquiv).symm

/-- Every constant word of length `n ≠ 0` has rotational frequency `n`. -/
@[simp]
theorem wordFreq_const {n : ℕ} [NeZero n] {α : Type*} (a : α) :
    wordFreq n (fun _ : Fin n ↦ a) = n := by
  let e : MulAction.stabilizer (Multiplicative (ZMod n)) (fun _ : Fin n ↦ a) ≃
      Multiplicative (ZMod n) :=
    { toFun := fun g ↦ g.val
      invFun := fun g ↦ ⟨g, by
        rw [MulAction.mem_stabilizer_iff]
        ext i
        rw [cyclicRotateMulAction_smul, wordRotate_apply]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [wordFreq_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card]

private lemma wordFreq_eq_of_necklaceSetoid {α : Type*} {n : ℕ} [NeZero n]
    {u v : Fin n → α} (h : (necklaceSetoid α n).r u v) : wordFreq n u = wordFreq n v := by
  obtain ⟨k, rfl⟩ := necklaceSetoid_rel_iff.mp h
  exact (wordFreq_wordRotate k u).symm

/-- The rotational frequency (periodicity index) of an `n`-bead necklace (`n ≠ 0`). -/
noncomputable def freq {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) : ℕ :=
  Quotient.lift (wordFreq n) (fun u v h ↦ by
    obtain ⟨k, rfl⟩ := necklaceSetoid_rel_iff.mp h
    exact (wordFreq_wordRotate k u).symm) x

/-- Defining equation for `Necklace.freq`. -/
theorem freq_def {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) :
    x.freq = Quotient.lift (wordFreq n) (fun u v h ↦ by
      obtain ⟨k, rfl⟩ := necklaceSetoid_rel_iff.mp h
      exact (wordFreq_wordRotate k u).symm) x :=
  rfl

/-- Evaluation of `Necklace.freq` on a word representative `Necklace.mk v`. -/
@[simp, grind =]
theorem freq_mk {α : Type*} {n : ℕ} [NeZero n] (v : Fin n → α) :
    (Necklace.mk v).freq = wordFreq n v :=
  rfl

/-- Every positive-length necklace has strictly positive frequency. -/
theorem freq_pos {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) : 0 < x.freq :=
  x.ind wordFreq_pos

/-- The frequency of any `n`-bead necklace (`n ≠ 0`) divides `n`. -/
theorem freq_dvd {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) : x.freq ∣ n :=
  x.ind wordFreq_dvd

/-- The frequency of any `n`-bead necklace (`n ≠ 0`) is at most `n`. -/
theorem freq_le {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) : x.freq ≤ n :=
  x.ind wordFreq_le

/-- Every monochromatic `n`-bead necklace (`n ≠ 0`) has frequency `n`. -/
theorem freq_const {α : Type*} {n : ℕ} [NeZero n] (a : α) :
    (Necklace.mk (fun _ : Fin n ↦ a)).freq = n :=
  wordFreq_const a

/-- The minimal rotational period of a length-`n` word `v : Fin n → α` (`n ≠ 0`), defined as
`n / wordFreq n v`. -/
noncomputable def wordPeriod (n : ℕ) [NeZero n] {α : Type*} (v : Fin n → α) : ℕ :=
  n / wordFreq n v

/-- Defining equation for `wordPeriod`. -/
theorem wordPeriod_def (n : ℕ) [NeZero n] {α : Type*} (v : Fin n → α) :
    wordPeriod n v = n / wordFreq n v :=
  rfl

/-- The minimal rotational period of an `n`-bead necklace (`n ≠ 0`), defined as `n / x.freq`. -/
noncomputable def period {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) : ℕ :=
  n / x.freq

/-- Defining equation for `Necklace.period`. -/
theorem period_def {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) :
    x.period = n / x.freq :=
  rfl

/-- Evaluation of `Necklace.period` on a word representative `Necklace.mk v`. -/
@[simp, grind =]
theorem period_mk {α : Type*} {n : ℕ} [NeZero n] (v : Fin n → α) :
    (Necklace.mk v).period = wordPeriod n v :=
  rfl

/-- Product of `wordPeriod n v` and `wordFreq n v` equals `n`. -/
theorem wordPeriod_mul_wordFreq {n : ℕ} [NeZero n] {α : Type*} (v : Fin n → α) :
    wordPeriod n v * wordFreq n v = n :=
  Nat.div_mul_cancel (wordFreq_dvd v)

/-- Product of `wordFreq n v` and `wordPeriod n v` equals `n`. -/
theorem wordFreq_mul_wordPeriod {n : ℕ} [NeZero n] {α : Type*} (v : Fin n → α) :
    wordFreq n v * wordPeriod n v = n :=
  Nat.mul_div_cancel' (wordFreq_dvd v)

/-- The minimal rotational period of a positive-length word is strictly positive. -/
theorem wordPeriod_pos {n : ℕ} [NeZero n] {α : Type*} (v : Fin n → α) : 0 < wordPeriod n v :=
  Nat.div_pos (wordFreq_le v) (wordFreq_pos v)

/-- The minimal rotational period of a word of length `n ≠ 0` divides `n`. -/
theorem wordPeriod_dvd {n : ℕ} [NeZero n] {α : Type*} (v : Fin n → α) : wordPeriod n v ∣ n :=
  Nat.div_dvd_of_dvd (wordFreq_dvd v)

/-- The minimal rotational period of a word of length `n ≠ 0` is at most `n`. -/
theorem wordPeriod_le {n : ℕ} [NeZero n] {α : Type*} (v : Fin n → α) : wordPeriod n v ≤ n :=
  Nat.div_le_self n (wordFreq n v)

/-- Cyclically rotating a word preserves its minimal rotational period. -/
@[simp]
theorem wordPeriod_wordRotate {n : ℕ} [NeZero n] {α : Type*} (k : ℕ) (v : Fin n → α) :
    wordPeriod n (wordRotate n k v) = wordPeriod n v := by
  rw [wordPeriod_def, wordFreq_wordRotate, ← wordPeriod_def]

/-- Product of `x.period` and `x.freq` equals `n`. -/
theorem period_mul_freq {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) :
    x.period * x.freq = n :=
  x.ind wordPeriod_mul_wordFreq

/-- Product of `x.freq` and `x.period` equals `n`. -/
theorem freq_mul_period {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) :
    x.freq * x.period = n :=
  x.ind wordFreq_mul_wordPeriod

/-- Every positive-length necklace has strictly positive minimal period. -/
theorem period_pos {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) : 0 < x.period :=
  x.ind wordPeriod_pos

/-- The minimal period of an `n`-bead necklace (`n ≠ 0`) divides `n`. -/
theorem period_dvd {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) : x.period ∣ n :=
  x.ind wordPeriod_dvd

/-- The minimal period of an `n`-bead necklace (`n ≠ 0`) is at most `n`. -/
theorem period_le {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) : x.period ≤ n :=
  x.ind wordPeriod_le

private lemma wordRotate_mul_of_fixed {n p : ℕ} {α : Type*} {v : Fin n → α}
    (hp : wordRotate n p v = v) (q : ℕ) : wordRotate n (p * q) v = v := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, wordRotate_add, hp, ih]

/-- For `n ≠ 0` and any shift step `i : ℕ`, `wordRotate n i v = v` holds if and only if
`wordPeriod n v ∣ i`. -/
theorem wordRotate_eq_self_iff_wordPeriod_dvd {α : Type*} {n : ℕ} [NeZero n] (i : ℕ)
    (v : Fin n → α) : wordRotate n i v = v ↔ wordPeriod n v ∣ i := by
  classical
  have hex : ∃ p : ℕ, 0 < p ∧ wordRotate n p v = v := ⟨n, NeZero.pos n, wordRotate_self n v⟩
  let p₀ : ℕ := Nat.find hex
  have hp₀_pos : 0 < p₀ := (Nat.find_spec hex).1
  have hp₀_fix : wordRotate n p₀ v = v := (Nat.find_spec hex).2
  have hchar : ∀ j : ℕ, wordRotate n j v = v ↔ p₀ ∣ j := by
    intro j
    constructor
    · intro hj
      have hmod_fix : wordRotate n (j % p₀) v = v := by
        have hdecomp : j = j % p₀ + p₀ * (j / p₀) := (Nat.mod_add_div j p₀).symm
        rw [hdecomp, wordRotate_add, wordRotate_mul_of_fixed hp₀_fix] at hj
        exact hj
      have hnot : ¬ (0 < j % p₀) := fun hpos ↦
        Nat.find_min hex (Nat.mod_lt j hp₀_pos) ⟨hpos, hmod_fix⟩
      exact Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos hnot)
    · rintro ⟨q, rfl⟩
      exact wordRotate_mul_of_fixed hp₀_fix q
  have hp₀_dvd_n : p₀ ∣ n := (hchar n).mp (wordRotate_self n v)
  have hfreq_eq : wordFreq n v = n / p₀ := by
    rw [wordFreq_eq_card_filter]
    have hfilt : (Finset.univ.filter fun k : ZMod n ↦ wordRotate n k.val v = v) =
        Finset.univ.filter fun k : ZMod n ↦ p₀ ∣ k.val := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hchar]
    rw [hfilt, ← Finset.card_range (n / p₀)]
    refine Finset.card_bij (fun (k : ZMod n) _ ↦ k.val / p₀) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hp₀_pos).mpr
        (by rw [mul_comm, Nat.mul_div_cancel' hp₀_dvd_n]; exact ZMod.val_lt k)
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      apply ZMod.val_injective n
      rw [← Nat.mul_div_cancel' hk₁, ← Nat.mul_div_cancel' hk₂, heq]
    · intro j hj
      rw [Finset.mem_range] at hj
      have hj_lt : j * p₀ < n := by
        calc
          j * p₀ < (n / p₀) * p₀ := Nat.mul_lt_mul_of_pos_right hj hp₀_pos
          _ = n := Nat.div_mul_cancel hp₀_dvd_n
      refine ⟨((j * p₀ : ℕ) : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [ZMod.val_natCast_of_lt hj_lt]
        exact dvd_mul_left p₀ j
      · rw [ZMod.val_natCast_of_lt hj_lt, Nat.mul_div_cancel j hp₀_pos]
  have hp₀_eq : wordPeriod n v = p₀ := by
    rw [wordPeriod_def, hfreq_eq]
    exact Nat.div_div_self hp₀_dvd_n (NeZero.ne n)
  rw [hp₀_eq]
  exact hchar i

/-- For `n ≠ 0` and `d ∣ n`, a word `v : Fin n → α` satisfies `d ∣ wordFreq n v` if and only if
`wordRotate n (n / d) v = v`. -/
theorem dvd_wordFreq_iff {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n) (v : Fin n → α) :
    d ∣ wordFreq n v ↔ wordRotate n (n / d) v = v := by
  rw [wordRotate_eq_self_iff_wordPeriod_dvd]
  have hdn : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hpf : wordPeriod n v * wordFreq n v = n := wordPeriod_mul_wordFreq v
  have hp_pos : 0 < wordPeriod n v := wordPeriod_pos v
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    calc
      d * (n / d) = n := hdn
      _ = wordPeriod n v * wordFreq n v := hpf.symm
      _ = wordPeriod n v * (d * q) := by rw [hq]
      _ = d * (wordPeriod n v * q) := by ring
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp_pos
    calc
      wordPeriod n v * wordFreq n v = n := hpf
      _ = d * (n / d) := hdn.symm
      _ = d * (wordPeriod n v * q) := by rw [hq]
      _ = wordPeriod n v * (d * q) := by ring

/-- For `n ≠ 0` and `d ∣ n`, `d ∣ wordFreq n v` holds if and only if `v` is periodic modulo
`n / d`. -/
theorem dvd_wordFreq_iff_forall_mod {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (v : Fin n → α) :
    d ∣ wordFreq n v ↔
      ∀ k : Fin n,
        v k = v ⟨k.val % (n / d),
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (Necklace.neZero_div_of_dvd hd).pos)
            (Nat.div_le_self n d)⟩ := by
  rw [dvd_wordFreq_iff hd, wordRotate_eq_self_iff_mod_gcd]
  have hgcd : Nat.gcd n (n / d) = n / d := Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)
  simp only [hgcd]

/-- For `n ≠ 0` and `d ∣ n`, `d ∣ x.freq` holds if and only if some representative `v` of `x`
satisfies `wordRotate n (n / d) v = v`. -/
theorem dvd_freq_iff_exists_wordRotate {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (x : Necklace α n) :
    d ∣ x.freq ↔ ∃ v : Fin n → α, Necklace.mk v = x ∧ wordRotate n (n / d) v = v := by
  refine x.ind fun u ↦ ?_
  constructor
  · intro h
    exact ⟨u, rfl, (dvd_wordFreq_iff hd u).mp h⟩
  · rintro ⟨v, hv, hrot⟩
    rw [← hv, freq_mk, dvd_wordFreq_iff hd]
    exact hrot

/-- For `n ≠ 0` and `d ∣ n`, `d ∣ x.freq` holds if and only if every representative `v` of `x`
satisfies `wordRotate n (n / d) v = v`. -/
theorem dvd_freq_iff_forall_wordRotate {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (x : Necklace α n) :
    d ∣ x.freq ↔ ∀ v : Fin n → α, Necklace.mk v = x → wordRotate n (n / d) v = v := by
  refine x.ind fun u ↦ ?_
  constructor
  · intro h v hv
    rw [← dvd_wordFreq_iff hd, ← freq_mk, hv]
    exact h
  · intro h
    exact (dvd_wordFreq_iff hd u).mpr (h u rfl)

/-- For `n ≠ 0` and `d ∣ n`, `d ∣ x.freq` holds if and only if `x` is represented by repeating a
length-`(n / d)` segment `d` times around the circle. -/
theorem dvd_freq_iff_exists_segment {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (x : Necklace α n) :
    d ∣ x.freq ↔
      ∃ w : Fin (n / d) → α,
        x = Necklace.mk (fun k : Fin n ↦
          w ⟨k.val % (n / d), Nat.mod_lt _ (neZero_div_of_dvd hd).pos⟩) := by
  refine x.ind fun u ↦ ?_
  constructor
  · intro h
    have hmod := (dvd_wordFreq_iff_forall_mod hd u).mp h
    refine ⟨fun j : Fin (n / d) ↦ u ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n d)⟩, ?_⟩
    congr 1
    ext k
    exact hmod k
  · rintro ⟨w, hw⟩
    rw [hw, freq_mk, dvd_wordFreq_iff_forall_mod hd]
    intro k
    congr 1
    refine Fin.ext ?_
    exact (Nat.mod_mod _ _).symm

/-- `x.freq` is the largest divisor `d` of `n` splitting a representative of `x` into `d` equal
contiguous segments of length `n / d`. -/
theorem freq_eq_max {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) :
    IsGreatest
      {d : ℕ | ∃ hd : d ∣ n, ∃ w : Fin (n / d) → α,
        x = Necklace.mk (fun k : Fin n ↦
          w ⟨k.val % (n / d), Nat.mod_lt _ (neZero_div_of_dvd hd).pos⟩)}
      x.freq := by
  refine ⟨⟨x.freq_dvd, (dvd_freq_iff_exists_segment x.freq_dvd x).mp dvd_rfl⟩, ?_⟩
  rintro d ⟨hd, hw⟩
  have hdvd : d ∣ x.freq := (dvd_freq_iff_exists_segment hd x).mpr hw
  exact Nat.le_of_dvd x.freq_pos hdvd

/-- A positive-length necklace `x : Necklace α n` is **aperiodic** (or primitive) if its
rotational frequency equals `1`. -/
def IsAperiodic {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) : Prop :=
  x.freq = 1

/-- Defining equation for `Necklace.IsAperiodic`. -/
theorem isAperiodic_def {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n) :
    x.IsAperiodic = (x.freq = 1) :=
  rfl

/-- Unfolding `x.IsAperiodic` to `x.freq = 1`. -/
@[simp, grind =]
theorem isAperiodic_iff {α : Type*} {n : ℕ} [NeZero n] {x : Necklace α n} :
    x.IsAperiodic ↔ x.freq = 1 :=
  Iff.rfl

/-- Decidability of `Necklace.IsAperiodic` when `α` has decidable equality. -/
instance instDecidablePredIsAperiodic {α : Type*} [DecidableEq α] {n : ℕ} [NeZero n] :
    DecidablePred (IsAperiodic (α := α) (n := n)) := fun x ↦
  decidable_of_iff
    (Quotient.lift
      (fun v : Fin n → α ↦ (Finset.univ.filter fun k : ZMod n ↦ wordRotate n k.val v = v).card)
      (fun u v huv ↦ by
        rw [← wordFreq_eq_card_filter, ← wordFreq_eq_card_filter]
        exact wordFreq_eq_of_necklaceSetoid huv)
      x = 1)
    (by
      refine x.ind fun v ↦ ?_
      rw [isAperiodic_iff, freq_mk, wordFreq_eq_card_filter]
      rfl)

end FrequencyAndPeriod

/-! ### Cutting and stitching equivalence -/

section CuttingAndStitching

private lemma cyclicShiftPerm_symm_pow_mod {n m : ℕ} [NeZero n] [NeZero m] (hm : m ∣ n)
    (k : ℕ) (i : Fin n) :
    ((((TauCeti.cyclicShiftPerm n) ^ k).symm i : ℕ) % m) =
      (((TauCeti.cyclicShiftPerm m) ^ k).symm ⟨i.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : ℕ) := by
  let y : Fin n := ((TauCeti.cyclicShiftPerm n) ^ k).symm i
  let z : Fin m := ((TauCeti.cyclicShiftPerm m) ^ k).symm ⟨i.val % m, Nat.mod_lt _ (NeZero.pos m)⟩
  have hy : (((TauCeti.cyclicShiftPerm n) ^ k) y : ℕ) = i.val := by
    change (((TauCeti.cyclicShiftPerm n) ^ k) (((TauCeti.cyclicShiftPerm n) ^ k).symm i) : ℕ) = _
    rw [Equiv.apply_symm_apply]
  have hz : (((TauCeti.cyclicShiftPerm m) ^ k) z : ℕ) = i.val % m := by
    change (((TauCeti.cyclicShiftPerm m) ^ k)
      (((TauCeti.cyclicShiftPerm m) ^ k).symm ⟨i.val % m, Nat.mod_lt _ (NeZero.pos m)⟩) : ℕ) = _
    rw [Equiv.apply_symm_apply]
  have hpow : ∀ (N : ℕ) [NeZero N] (r : ℕ) (j : Fin N),
      (((TauCeti.cyclicShiftPerm N) ^ r) j : ℕ) = ((j : ℕ) + r) % N := by
    intro N _ r
    induction r with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.isLt]
    | succ r ih =>
      intro j
      rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
        Nat.add_assoc]
  have hy_val : ((y : ℕ) + k) % n = i.val := by rw [← hpow n k y, hy]
  have hz_val : ((z : ℕ) + k) % m = i.val % m := by rw [← hpow m k z, hz]
  have hy_mod : ((y : ℕ) + k) % m = i.val % m := by rw [← hy_val, Nat.mod_mod_of_dvd _ hm]
  have hzmod : ((y : ℕ) : ZMod m) + (k : ZMod m) = ((z : ℕ) : ZMod m) + (k : ZMod m) := by
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq, hy_mod, hz_val]
  have heq_zmod : ((y : ℕ) : ZMod m) = ((z : ℕ) : ZMod m) := add_right_cancel hzmod
  have heq_mod : (y : ℕ) % m = (z : ℕ) % m := (ZMod.natCast_eq_natCast_iff _ _ m).mp heq_zmod
  simpa only [y, z, Nat.mod_eq_of_lt z.isLt] using heq_mod

private lemma cutWord_wordRotate {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    {u : Fin n → α} (hu : d ∣ wordFreq n u) (k : ℕ) :
    (fun j : Fin (n / d) ↦
      wordRotate n k u ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n d)⟩) =
      wordRotate (n / d) k
        (fun j : Fin (n / d) ↦ u ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n d)⟩) := by
  have hne : NeZero (n / d) := Necklace.neZero_div_of_dvd hd
  have hmod_u := (dvd_wordFreq_iff_forall_mod hd u).mp hu
  ext j
  rw [wordRotate_apply, wordRotate_apply]
  have hidx := cyclicShiftPerm_symm_pow_mod (Nat.div_dvd_of_dvd hd) k
    ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n d)⟩
  have hj_mod : j.val % (n / d) = j.val := Nat.mod_eq_of_lt j.isLt
  rw [hmod_u (((TauCeti.cyclicShiftPerm n) ^ k).symm
    ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n d)⟩)]
  congr 1
  refine Fin.ext ?_
  dsimp only
  rw [hidx]
  congr 2
  exact Fin.ext hj_mod

private lemma stitchWord_wordRotate {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (w : Fin (n / d) → α) (k : ℕ) :
    (fun i : Fin n ↦
      wordRotate (n / d) k w
        ⟨i.val % (n / d), Nat.mod_lt _ (Necklace.neZero_div_of_dvd hd).pos⟩) =
      wordRotate n k (fun i : Fin n ↦
        w ⟨i.val % (n / d), Nat.mod_lt _ (Necklace.neZero_div_of_dvd hd).pos⟩) := by
  have hne : NeZero (n / d) := Necklace.neZero_div_of_dvd hd
  ext i
  rw [wordRotate_apply, wordRotate_apply]
  congr 1
  refine Fin.ext ?_
  exact (cyclicShiftPerm_symm_pow_mod (Nat.div_dvd_of_dvd hd) k i).symm

private lemma eq_ndrec_imp {α β : Type*} {P : α → Prop} {x y : α} (h : x = y)
    (f : P x → β) (py : P y) :
    (@Eq.ndrec α x (fun z ↦ P z → β) f y h) py = f (h ▸ py) := by
  cases h
  rfl

/-- **Cutting / stitching equivalence**: for `n ≠ 0` and `d ∣ n`, cutting a necklace whose
frequency is divisible by `d` into one of its `d` repeating blocks of length `n / d` gives a
bijection `{x : Necklace α n // d ∣ x.freq} ≃ Necklace α (n / d)`. -/
def cutEquiv (α : Type*) {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    {x : Necklace α n // d ∣ x.freq} ≃ Necklace α (n / d) where
  toFun x :=
    Quotient.rec
      (motive := fun q : Quotient (necklaceSetoid α n) ↦
        d ∣ Necklace.freq (q : Necklace α n) → Necklace α (n / d))
      (fun u _ ↦ Necklace.mk (fun j : Fin (n / d) ↦
        u ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n d)⟩))
      (fun u v huv ↦ by
        funext hv
        rw [eq_ndrec_imp (P := fun q : Quotient (necklaceSetoid α n) ↦
          d ∣ @Necklace.freq α n _ q)]
        obtain ⟨k, rfl⟩ := necklaceSetoid_rel_iff.mp huv
        have hu : d ∣ wordFreq n u := by
          change d ∣ wordFreq n (wordRotate n k u) at hv
          rwa [wordFreq_wordRotate] at hv
        rw [cutWord_wordRotate hd hu k, mk_wordRotate])
      x.val x.property
  invFun := Quotient.lift
    (fun w ↦
      ⟨Necklace.mk (fun i : Fin n ↦
        w ⟨i.val % (n / d), Nat.mod_lt _ (neZero_div_of_dvd hd).pos⟩), by
        rw [freq_mk, dvd_wordFreq_iff_forall_mod hd]
        intro k
        congr 1
        refine Fin.ext ?_
        exact (Nat.mod_mod _ _).symm⟩)
    (fun w₁ w₂ hw ↦ by
      obtain ⟨k, rfl⟩ := necklaceSetoid_rel_iff.mp hw
      apply Subtype.ext
      dsimp only
      rw [stitchWord_wordRotate hd w₁ k, mk_wordRotate])
  left_inv x := by
    rcases x with ⟨x, hx⟩
    refine x.ind (fun v hv ↦ ?_) hx
    apply Subtype.ext
    change Necklace.mk (fun i : Fin n ↦
      v ⟨i.val % (n / d), Nat.lt_of_lt_of_le (Nat.mod_lt _ (neZero_div_of_dvd hd).pos)
        (Nat.div_le_self n d)⟩) = Necklace.mk v
    have hv' : d ∣ wordFreq n v := by simpa only [freq_mk] using hv
    congr 1
    ext k
    exact ((dvd_wordFreq_iff_forall_mod hd v).mp hv' k).symm
  right_inv y := by
    refine y.ind fun w ↦ ?_
    change Necklace.mk (fun j : Fin (n / d) ↦
      w ⟨j.val % (n / d), Nat.mod_lt _ (neZero_div_of_dvd hd).pos⟩) = Necklace.mk w
    congr 1
    ext j
    congr 1
    refine Fin.ext ?_
    exact Nat.mod_eq_of_lt j.isLt

/-- Evaluating `Necklace.cutEquiv` on a representative `Necklace.mk v`. -/
@[simp, grind =]
theorem cutEquiv_mk {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (v : Fin n → α) (hv : d ∣ (Necklace.mk v).freq) :
    cutEquiv α hd ⟨Necklace.mk v, hv⟩ =
      Necklace.mk (fun j : Fin (n / d) ↦
        v ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n d)⟩) :=
  rfl

/-- Evaluating `(Necklace.cutEquiv α hd).symm` on a representative `Necklace.mk w`. -/
@[simp, grind =]
theorem cutEquiv_symm_mk {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (w : Fin (n / d) → α) :
    ((cutEquiv α hd).symm (Necklace.mk w)).val =
      Necklace.mk (fun k : Fin n ↦
        w ⟨k.val % (n / d), Nat.mod_lt _ (neZero_div_of_dvd hd).pos⟩) :=
  rfl

/-- Cutting by `d` divides rotational frequency by `d`: `(cutEquiv α hd x).freq * d = x.1.freq`. -/
theorem freq_cutEquiv {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (x : {x : Necklace α n // d ∣ x.freq}) :
    @Necklace.freq α (n / d) (neZero_div_of_dvd hd) (cutEquiv α hd x) * d = x.val.freq := by
  have hne : NeZero (n / d) := neZero_div_of_dvd hd
  rcases x with ⟨x, hx⟩
  refine x.ind (fun v hv ↦ ?_) hx
  rw [cutEquiv_mk hd v hv, freq_mk, freq_mk]
  have hv' : d ∣ wordFreq n v := by simpa only [freq_mk] using hv
  let w : Fin (n / d) → α := fun j ↦ v ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n d)⟩
  have hper_iff : ∀ i : ℕ, wordRotate (n / d) i w = w ↔ wordRotate n i v = v := by
    intro i
    constructor
    · intro hi
      have hvw : v = fun k : Fin n ↦
          w ⟨k.val % (n / d), Nat.mod_lt _ hne.pos⟩ := by
        ext k
        exact (dvd_wordFreq_iff_forall_mod hd v).mp hv' k
      conv_lhs => rw [hvw]
      rw [← stitchWord_wordRotate hd w i, hi, ← hvw]
    · intro hi
      have hcut : w = fun j : Fin (n / d) ↦
          (wordRotate n i v) ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n d)⟩ := by
        rw [hi]
      rw [cutWord_wordRotate hd hv' i] at hcut
      exact hcut.symm
  have hper_eq : wordPeriod (n / d) w = wordPeriod n v := by
    have hdvd₁ : wordPeriod n v ∣ wordPeriod (n / d) w :=
      (wordRotate_eq_self_iff_wordPeriod_dvd _ v).mp
        ((hper_iff (wordPeriod (n / d) w)).mp
          ((wordRotate_eq_self_iff_wordPeriod_dvd _ w).mpr dvd_rfl))
    have hdvd₂ : wordPeriod (n / d) w ∣ wordPeriod n v :=
      (wordRotate_eq_self_iff_wordPeriod_dvd _ w).mp
        ((hper_iff (wordPeriod n v)).mpr
          ((wordRotate_eq_self_iff_wordPeriod_dvd _ v).mpr dvd_rfl))
    exact Nat.dvd_antisymm hdvd₂ hdvd₁
  have hp_pos : 0 < wordPeriod n v := wordPeriod_pos v
  apply Nat.eq_of_mul_eq_mul_left hp_pos
  calc
    wordPeriod n v * (wordFreq (n / d) w * d)
        = (wordPeriod (n / d) w * wordFreq (n / d) w) * d := by rw [hper_eq]; ring
    _ = (n / d) * d := by rw [wordPeriod_mul_wordFreq]
    _ = n := Nat.div_mul_cancel hd
    _ = wordPeriod n v * wordFreq n v := (wordPeriod_mul_wordFreq v).symm

/-- Explicit division formula for frequency under `Necklace.cutEquiv`. -/
theorem freq_cutEquiv_eq_div {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (x : {x : Necklace α n // d ∣ x.freq}) :
    @Necklace.freq α (n / d) (neZero_div_of_dvd hd) (cutEquiv α hd x) = x.val.freq / d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  exact Nat.eq_div_of_mul_eq_left hd_pos.ne' (freq_cutEquiv hd x)

/-- **Aperiodic cutting / stitching equivalence**: for `n ≠ 0` and `d ∣ n`, necklaces of length
`n` and frequency `d` are in bijection with aperiodic necklaces of length `n / d`. -/
noncomputable def cutAperiodicEquiv (α : Type*) {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    {x : Necklace α n // x.freq = d} ≃
      {y : Necklace α (n / d) // @Necklace.IsAperiodic α (n / d) (neZero_div_of_dvd hd) y} where
  toFun x :=
    ⟨cutEquiv α hd ⟨x.val, by rw [x.property]⟩, by
      let _ : NeZero (n / d) := neZero_div_of_dvd hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
      rw [isAperiodic_iff]
      have hmul := freq_cutEquiv hd ⟨x.val, by rw [x.property]⟩
      have hmul' : (cutEquiv α hd ⟨x.val, by rw [x.property]⟩).freq * d = 1 * d := by
        simpa only [one_mul, x.property] using hmul
      exact (Nat.mul_left_inj hd_pos.ne').mp hmul'⟩
  invFun y :=
    ⟨((cutEquiv α hd).symm y.val).val, by
      let _ : NeZero (n / d) := neZero_div_of_dvd hd
      have hmul := freq_cutEquiv hd ((cutEquiv α hd).symm y.val)
      rw [Equiv.apply_symm_apply, isAperiodic_iff.mp y.property, one_mul] at hmul
      exact hmul.symm⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((cutEquiv α hd).left_inv ⟨x.val, by rw [x.property]⟩)
  right_inv y := by
    apply Subtype.ext
    dsimp only
    exact (cutEquiv α hd).right_inv y.val

/-- Forward evaluation of `Necklace.cutAperiodicEquiv`. -/
@[simp, grind =]
theorem cutAperiodicEquiv_apply {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (x : {x : Necklace α n // x.freq = d}) :
    (cutAperiodicEquiv α hd x).val = cutEquiv α hd ⟨x.val, by rw [x.property]⟩ :=
  rfl

/-- Inverse evaluation of `Necklace.cutAperiodicEquiv`. -/
@[simp, grind =]
theorem cutAperiodicEquiv_symm_apply {α : Type*} {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (y : {y : Necklace α (n / d) // @Necklace.IsAperiodic α (n / d) (neZero_div_of_dvd hd) y}) :
    ((cutAperiodicEquiv α hd).symm y).val = ((cutEquiv α hd).symm y.val).val :=
  rfl

end CuttingAndStitching

/-! ### Letter multiplicity, binary weight, and Moreau–Meštrović enumeration -/

section LetterCountAndMoreauMestrovic

private lemma card_filter_wordRotate_eq {α : Type*} [DecidableEq α] {n : ℕ} (k : ℕ)
    (u : Fin n → α) (a : α) :
    (Finset.univ.filter fun i : Fin n ↦ wordRotate n k u i = a).card =
      (Finset.univ.filter fun i : Fin n ↦ u i = a).card := by
  let p := ((TauCeti.cyclicShiftPerm n) ^ k).symm
  refine Finset.card_bij (fun i _ ↦ p i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa only [wordRotate_apply, p] using hi
  · intro i₁ _ i₂ _ heq
    exact p.injective heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨p.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, p.apply_symm_apply j⟩
    simpa only [wordRotate_apply, p, Equiv.apply_symm_apply] using hj

/-- Multiplicity (number of occurrences) of letter `a : α` in an `n`-bead necklace
`x : Necklace α n`. -/
def letterCount {α : Type*} [DecidableEq α] {n : ℕ} (a : α) (x : Necklace α n) : ℕ :=
  Quotient.lift (fun v : Fin n → α ↦ (Finset.univ.filter fun i : Fin n ↦ v i = a).card)
    (fun u v huv ↦ by
      obtain ⟨k, rfl⟩ := necklaceSetoid_rel_iff.mp huv
      exact (card_filter_wordRotate_eq k u a).symm)
    x

/-- Defining equation for `Necklace.letterCount`. -/
theorem letterCount_def {α : Type*} [DecidableEq α] {n : ℕ} (a : α) (x : Necklace α n) :
    x.letterCount a =
      Quotient.lift (fun v : Fin n → α ↦ (Finset.univ.filter fun i : Fin n ↦ v i = a).card)
        (fun u v huv ↦ by
          obtain ⟨k, rfl⟩ := necklaceSetoid_rel_iff.mp huv
          exact (card_filter_wordRotate_eq k u a).symm)
        x :=
  rfl

/-- Evaluation of `Necklace.letterCount` on a word representative `Necklace.mk v`. -/
@[simp, grind =]
theorem letterCount_mk {α : Type*} [DecidableEq α] {n : ℕ} (a : α) (v : Fin n → α) :
    (Necklace.mk v).letterCount a = (Finset.univ.filter fun i : Fin n ↦ v i = a).card :=
  rfl

/-- The multiplicity of any letter in an `n`-bead necklace is at most `n`. -/
theorem letterCount_le {α : Type*} [DecidableEq α] {n : ℕ} (a : α) (x : Necklace α n) :
    x.letterCount a ≤ n := by
  refine x.ind fun v ↦ ?_
  rw [letterCount_mk]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Hamming weight (number of `true` beads) of a binary necklace `x : Necklace Bool n`. -/
def weight {n : ℕ} (x : Necklace Bool n) : ℕ :=
  x.letterCount true

/-- Defining equation for `Necklace.weight`. -/
theorem weight_def {n : ℕ} (x : Necklace Bool n) : x.weight = x.letterCount true :=
  rfl

/-- Evaluation of `Necklace.weight` on a binary word representative `Necklace.mk v`. -/
@[simp, grind =]
theorem weight_mk {n : ℕ} (v : Fin n → Bool) :
    (Necklace.mk v).weight = (Finset.univ.filter fun i : Fin n ↦ v i = true).card :=
  rfl

/-- The Hamming weight of a binary `n`-bead necklace is at most `n`. -/
theorem weight_le {n : ℕ} (x : Necklace Bool n) : x.weight ≤ n :=
  x.letterCount_le true

/-- Cutting a necklace of length `n` into `d` identical blocks multiplies every letter multiplicity
by `1 / d`: `(cutEquiv α hd x).letterCount a * d = x.1.letterCount a`. -/
theorem letterCount_cutEquiv {α : Type*} [DecidableEq α] {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (a : α) (x : {x : Necklace α n // d ∣ x.freq}) :
    (cutEquiv α hd x).letterCount a * d = x.val.letterCount a := by
  rcases x with ⟨x, hx⟩
  refine x.ind (fun v hv ↦ ?_) hx
  rw [cutEquiv_mk hd v hv, letterCount_mk, letterCount_mk]
  have hv' : d ∣ wordFreq n v := by simpa only [freq_mk] using hv
  have hmod := (dvd_wordFreq_iff_forall_mod hd v).mp hv'
  have hne : NeZero (n / d) := neZero_div_of_dvd hd
  set m := n / d
  have hm_pos : 0 < m := hne.pos
  have hmd : m * d = n := Nat.div_mul_cancel hd
  let w : Fin m → α := fun j ↦ v ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self n d)⟩
  let e : {j : Fin m // w j = a} × Fin d ≃ {k : Fin n // v k = a} :=
    { toFun := fun ⟨j, q⟩ ↦
        have hlt_n : m * q.val + j.val.val < n := by
          calc
            m * q.val + j.val.val < m * q.val + m := Nat.add_lt_add_left j.val.isLt _
            _ = m * (q.val + 1) := by rw [Nat.mul_succ]
            _ ≤ m * d := Nat.mul_le_mul_left m q.isLt
            _ = n := hmd
        ⟨⟨m * q.val + j.val.val, hlt_n⟩, by
          have hmod_eq : (m * q.val + j.val.val) % m = j.val.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.val.isLt]
          have hvw := hmod ⟨m * q.val + j.val.val, hlt_n⟩
          dsimp only at hvw
          rw [hvw]
          convert j.property using 2
          exact Fin.ext hmod_eq⟩
      invFun := fun k ↦
        (⟨⟨k.val.val % m, Nat.mod_lt _ hm_pos⟩, by
          change v ⟨k.val.val % m, _⟩ = a
          rw [← hmod k.val]
          exact k.property⟩,
         ⟨k.val.val / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr
           (by rw [mul_comm, hmd]; exact k.val.isLt)⟩)
      left_inv := fun ⟨⟨j, hj⟩, ⟨q, hq⟩⟩ ↦ by
        ext
        · change (m * q + j.val) % m = j.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        · change (m * q + j.val) / m = q
          rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j.isLt, add_zero]
      right_inv := fun ⟨k, hk⟩ ↦ by
        apply Subtype.ext
        refine Fin.ext ?_
        change m * (k.val / m) + k.val % m = k.val
        rw [Nat.div_add_mod] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, Fintype.card_subtype] at hcard
  exact hcard

/-- If `d ∣ x.freq` (`d ∣ n`, `n ≠ 0`), then `d` divides every letter multiplicity `x.letterCount`.
-/
theorem dvd_letterCount_of_dvd_freq {α : Type*} [DecidableEq α] {n d : ℕ} [NeZero n]
    (hd : d ∣ n) {x : Necklace α n} (hx : d ∣ x.freq) (a : α) :
    d ∣ x.letterCount a :=
  ⟨(cutEquiv α hd ⟨x, hx⟩).letterCount a, by
    rw [← letterCount_cutEquiv hd a ⟨x, hx⟩, mul_comm]⟩

/-- Cutting a binary necklace of length `n` into `d` identical blocks scales Hamming weight by
`1 / d`: `(cutEquiv Bool hd x).weight * d = x.1.weight`. -/
theorem weight_cutEquiv_mul {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (x : {x : Necklace Bool n // d ∣ x.freq}) :
    (cutEquiv Bool hd x).weight * d = x.val.weight :=
  letterCount_cutEquiv hd true x

/-- Explicit division formula for binary Hamming weight under `Necklace.cutEquiv`. -/
theorem weight_cutEquiv {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (x : {x : Necklace Bool n // d ∣ x.freq}) :
    (cutEquiv Bool hd x).weight = x.val.weight / d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  exact Nat.eq_div_of_mul_eq_left hd_pos.ne' (weight_cutEquiv_mul hd x)

/-- If `d ∣ x.freq` (`d ∣ n`, `n ≠ 0`), then `d` divides `x.weight`. -/
theorem dvd_weight_of_dvd_freq {n d : ℕ} [NeZero n] (hd : d ∣ n)
    {x : Necklace Bool n} (hx : d ∣ x.freq) :
    d ∣ x.weight :=
  dvd_letterCount_of_dvd_freq hd hx true

/-- **Orbit-stabilizer fiber cardinality**: with `n ≠ 0`, the number of length-`n` words
representing a necklace `x : Necklace α n` equals `x.period` (`n / x.freq`). -/
theorem card_fiber_mk {α : Type*} {n : ℕ} [NeZero n] (x : Necklace α n)
    [Fintype {v : Fin n → α // Necklace.mk v = x}] :
    Fintype.card {v : Fin n → α // Necklace.mk v = x} = x.period := by
  rw [← Nat.card_eq_fintype_card]
  refine x.ind fun u ↦ ?_
  let e : {v : Fin n → α // Necklace.mk v = Necklace.mk u} ≃
      MulAction.orbit (Multiplicative (ZMod n)) u :=
    { toFun := fun v ↦
        ⟨v.val, by
          change MulAction.orbitRel (Multiplicative (ZMod n)) (Fin n → α) v.val u
          rw [orbitRel_cyclicRotate_eq_necklaceSetoid]
          exact Quotient.exact v.property⟩
      invFun := fun v ↦
        ⟨v.val, by
          apply Quotient.sound
          rw [← orbitRel_cyclicRotate_eq_necklaceSetoid]
          exact v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he_quot : MulAction.orbit (Multiplicative (ZMod n)) u ≃
      (Multiplicative (ZMod n)) ⧸ MulAction.stabilizer (Multiplicative (ZMod n)) u :=
    MulAction.orbitEquivQuotientStabilizer (Multiplicative (ZMod n)) u
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (MulAction.stabilizer (Multiplicative (ZMod n)) u)
  have hgrp : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hstab : Nat.card (MulAction.stabilizer (Multiplicative (ZMod n)) u) = (Necklace.mk u).freq :=
    (freq_mk u).symm
  have hper : (Necklace.mk u).period * (Necklace.mk u).freq = n := (Necklace.mk u).period_mul_freq
  rw [Nat.card_congr (e.trans he_quot)]
  rw [hgrp, hstab] at hlag
  exact Nat.eq_of_mul_eq_mul_right (Necklace.mk u).freq_pos (hlag.symm.trans hper.symm)

/-- Fixed-weight, fixed-frequency binary necklace count via cutting/stitching:
for `m ≠ 0`, `d ∣ m`, and `t : ℕ`, the count of `m`-bead binary necklaces of weight `t` and
frequency `d` equals the count of aperiodic `(m / d)`-bead binary necklaces of weight `t / d` if
`d ∣ t`, and `0` otherwise. -/
theorem card_weight_freq_eq {m d : ℕ} [NeZero m] (hd : d ∣ m) (t : ℕ) :
    Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.freq = d} =
      if d ∣ t then
        Fintype.card {y : Necklace Bool (m / d) //
          y.weight = t / d ∧ @Necklace.IsAperiodic Bool (m / d) (Necklace.neZero_div_of_dvd hd) y}
      else 0 := by
  have hne : NeZero (m / d) := Necklace.neZero_div_of_dvd hd
  split_ifs with hdt
  · let e : {x : Necklace Bool m // x.weight = t ∧ x.freq = d} ≃
        {y : Necklace Bool (m / d) // y.weight = t / d ∧ y.IsAperiodic} :=
      { toFun := fun x ↦
          ⟨(Necklace.cutAperiodicEquiv Bool hd ⟨x.val, x.property.2⟩).val,
            ⟨by
              rw [Necklace.cutAperiodicEquiv_apply, Necklace.weight_cutEquiv, x.property.1],
              (Necklace.cutAperiodicEquiv Bool hd ⟨x.val, x.property.2⟩).property⟩⟩
        invFun := fun y ↦
          ⟨((Necklace.cutAperiodicEquiv Bool hd).symm ⟨y.val, y.property.2⟩).val,
            ⟨by
              have hw := Necklace.weight_cutEquiv_mul hd ((Necklace.cutEquiv Bool hd).symm y.val)
              rw [Equiv.apply_symm_apply, y.property.1, Nat.div_mul_cancel hdt] at hw
              simpa only [Necklace.cutAperiodicEquiv_symm_apply] using hw.symm,
              ((Necklace.cutAperiodicEquiv Bool hd).symm ⟨y.val, y.property.2⟩).property⟩⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          simp only [Necklace.cutAperiodicEquiv_apply, Necklace.cutAperiodicEquiv_symm_apply]
          have := (Necklace.cutEquiv Bool hd).left_inv ⟨x.val, by rw [x.property.2]⟩
          exact congrArg Subtype.val this
        right_inv := fun y ↦ by
          apply Subtype.ext
          simp only [Necklace.cutAperiodicEquiv_apply, Necklace.cutAperiodicEquiv_symm_apply]
          exact (Necklace.cutEquiv Bool hd).right_inv y.val }
    exact Fintype.card_congr e
  · refine @Fintype.card_eq_zero _ _ ⟨fun x ↦ hdt ?_⟩
    have hxwt : x.val.weight = t := x.property.1
    exact hxwt ▸ Necklace.dvd_weight_of_dvd_freq hd (by rw [x.property.2])

/-- Decomposition of fixed-weight, divisor-frequency binary necklaces into fixed-weight aperiodic
necklaces over common divisors of `m`, `t`, and `n`. -/
theorem card_weight_freq_dvd {m : ℕ} [NeZero m] (t : ℕ) {n : ℕ} (hn : 0 < n) :
    Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.freq ∣ n} =
      ∑ d ∈ (Nat.gcd m (Nat.gcd t n)).divisors,
        if h : 0 < m / d then
          have : NeZero (m / d) := ⟨h.ne'⟩
          Fintype.card {y : Necklace Bool (m / d) // y.weight = t / d ∧ y.IsAperiodic}
        else 0 := by
  classical
  set g := Nat.gcd m (Nat.gcd t n)
  have htn_pos : 0 < Nat.gcd t n := Nat.gcd_pos_of_pos_right t hn
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m htn_pos
  let e : {x : Necklace Bool m // x.weight = t ∧ x.freq ∣ n} ≃
      Σ d : g.divisors, {x : Necklace Bool m // x.weight = t ∧ x.freq = d.val} :=
    { toFun := fun x ↦
        ⟨⟨x.val.freq, Nat.mem_divisors.mpr
          ⟨Nat.dvd_gcd x.val.freq_dvd
            (Nat.dvd_gcd
              (by simpa [x.property.1] using Necklace.dvd_weight_of_dvd_freq x.val.freq_dvd dvd_rfl)
              x.property.2),
            hg_pos.ne'⟩⟩,
          ⟨x.val, x.property.1, rfl⟩⟩
      invFun := fun ⟨d, x⟩ ↦
        ⟨x.val, ⟨x.property.1, by rw [x.property.2]; exact ((Nat.dvd_gcd_iff.mp
            (Nat.dvd_of_mem_divisors d.property)).2 |>
          Nat.dvd_gcd_iff.mp).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨d, hd⟩, ⟨x, hwt, hfreq⟩⟩ ↦ by
        dsimp only at hfreq
        subst d
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach]
  rw [Finset.sum_attach (s := g.divisors) (f := fun d ↦
    Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.freq = d})]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∈ g.divisors := hd
  have hdm : d ∣ m := (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd_dvd)).1
  have hdt : d ∣ t := (Nat.dvd_gcd_iff.mp
    (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd_dvd)).2).1
  have hdiv_pos : 0 < m / d :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hdm) (Nat.pos_of_dvd_of_pos hdm (NeZero.pos m))
  simp only [hdiv_pos, ↓reduceDIte]
  rw [card_weight_freq_eq hdm t]
  simp only [hdt, ↓reduceIte]

private lemma card_words_weight_eq (m t : ℕ) :
    Fintype.card {v : Fin m → Bool // (Finset.univ.filter fun i : Fin m ↦ v i = true).card = t} =
      m.choose t := by
  let e : {v : Fin m → Bool // (Finset.univ.filter fun i : Fin m ↦ v i = true).card = t} ≃
      {s : Finset (Fin m) // s.card = t} :=
    { toFun := fun v ↦ ⟨Finset.univ.filter fun i ↦ v.val i = true, v.property⟩
      invFun := fun s ↦
        ⟨fun i ↦ decide (i ∈ s.val), by
          convert s.property
          ext i
          simp⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        ext i
        cases h : v.val i <;> simp [h]
      right_inv := fun s ↦ by
        apply Subtype.ext
        ext i
        simp }
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

private lemma card_weight_isAperiodic_congr {m₁ m₂ t₁ t₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hm : m₁ = m₂) (ht : t₁ = t₂) :
    Fintype.card {y : Necklace Bool m₁ // y.weight = t₁ ∧ y.IsAperiodic} =
      Fintype.card {y : Necklace Bool m₂ // y.weight = t₂ ∧ y.IsAperiodic} := by
  subst hm
  subst ht
  rfl

private lemma choose_eq_sum_divisors_aperiodic (m₀ t₀ k : ℕ) (hm₀ : 0 < m₀)
    (hcop : Nat.Coprime m₀ t₀) (hk : 0 < k) :
    (k * m₀).choose (k * t₀) =
      ∑ e ∈ k.divisors,
        if h : 0 < e * m₀ then
          (e * m₀) * Fintype.card {y : Necklace Bool (e * m₀) //
            y.weight = e * t₀ ∧ @Necklace.IsAperiodic Bool (e * m₀) ⟨h.ne'⟩ y}
        else 0 := by
  classical
  have hkm_pos : 0 < k * m₀ := Nat.mul_pos hk hm₀
  have hkm_ne : NeZero (k * m₀) := ⟨hkm_pos.ne'⟩
  have hgcd_eq : Nat.gcd (k * m₀) (k * t₀) = k := by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  let e₁ : {v : Fin (k * m₀) → Bool //
      (Finset.univ.filter fun i : Fin (k * m₀) ↦ v i = true).card = k * t₀} ≃
      Σ x : {x : Necklace Bool (k * m₀) // x.weight = k * t₀},
        {v : Fin (k * m₀) → Bool // Necklace.mk v = x.val} :=
    { toFun := fun v ↦
        ⟨⟨Necklace.mk v.val, by simpa only [Necklace.weight_mk] using v.property⟩, ⟨v.val, rfl⟩⟩
      invFun := fun ⟨x, v⟩ ↦
        ⟨v.val, by
          have hw := x.property
          rw [← v.property, Necklace.weight_mk] at hw
          exact hw⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x, hx⟩, ⟨v, hv⟩⟩ ↦ by
        dsimp only at hv
        subst x
        rfl }
  have hstep1 : (k * m₀).choose (k * t₀) =
      ∑ x : {x : Necklace Bool (k * m₀) // x.weight = k * t₀}, x.val.period := by
    rw [← card_words_weight_eq (k * m₀) (k * t₀), Fintype.card_congr e₁, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ Necklace.card_fiber_mk x.val
  let e₂ : {x : Necklace Bool (k * m₀) // x.weight = k * t₀} ≃
      Σ d : k.divisors, {x : Necklace Bool (k * m₀) // x.weight = k * t₀ ∧ x.freq = d.val} :=
    { toFun := fun x ↦
        ⟨⟨x.val.freq, Nat.mem_divisors.mpr ⟨by
          calc
            x.val.freq ∣ Nat.gcd (k * m₀) (k * t₀) :=
              Nat.dvd_gcd x.val.freq_dvd
                (by
                  have hdv := Necklace.dvd_weight_of_dvd_freq x.val.freq_dvd dvd_rfl
                  rwa [x.property] at hdv)
            _ = k := hgcd_eq,
          hk.ne'⟩⟩,
          ⟨x.val, x.property, rfl⟩⟩
      invFun := fun ⟨_, x⟩ ↦ ⟨x.val, x.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨d, hd⟩, ⟨x, hwt, hfreq⟩⟩ ↦ by
        dsimp only at hfreq
        subst d
        rfl }
  have hstep2 : (k * m₀).choose (k * t₀) =
      ∑ d ∈ k.divisors,
        ((k * m₀) / d) *
          Fintype.card {x : Necklace Bool (k * m₀) // x.weight = k * t₀ ∧ x.freq = d} := by
    rw [hstep1]
    rw [Fintype.sum_equiv e₂ (fun x ↦ x.val.period)
      (fun p : Σ d : k.divisors,
          {x : Necklace Bool (k * m₀) // x.weight = k * t₀ ∧ x.freq = d.val} ↦
        p.2.val.period)
      (fun _ ↦ rfl),
      Fintype.sum_sigma, Finset.univ_eq_attach]
    rw [Finset.sum_attach (s := k.divisors) (f := fun d ↦
      ∑ x : {x : Necklace Bool (k * m₀) // x.weight = k * t₀ ∧ x.freq = d}, x.val.period)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hconst : ∀ x : {x : Necklace Bool (k * m₀) // x.weight = k * t₀ ∧ x.freq = d},
        x.val.period = (k * m₀) / d := fun x ↦ by
      rw [Necklace.period_def, x.property.2]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hstep2]
  refine Finset.sum_bij (fun d _ ↦ k / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hk.ne'⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h₁ : d₁ ∣ k := Nat.dvd_of_mem_divisors hd₁
    have h₂ : d₂ ∣ k := Nat.dvd_of_mem_divisors hd₂
    have hdiv₁ : 0 < k / d₁ :=
      Nat.div_pos (Nat.le_of_dvd hk h₁) (Nat.pos_of_dvd_of_pos h₁ hk)
    apply Nat.eq_of_mul_eq_mul_right hdiv₁
    rw [Nat.mul_div_cancel' h₁, heq, Nat.mul_div_cancel' h₂]
  · intro e he
    refine ⟨k / e,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hk.ne'⟩, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors he) hk.ne'
  · intro d hd
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk hk
    have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hdk) hd_pos
    have hdiv_m : (k * m₀) / d = (k / d) * m₀ := (Nat.div_mul_right_comm hdk m₀).symm
    have hdiv_t : (k * t₀) / d = (k / d) * t₀ := (Nat.div_mul_right_comm hdk t₀).symm
    have hdm : d ∣ k * m₀ := dvd_mul_of_dvd_left hdk m₀
    have hdt : d ∣ k * t₀ := dvd_mul_of_dvd_left hdk t₀
    have he_pos : 0 < (k / d) * m₀ := Nat.mul_pos hkd_pos hm₀
    have hne_div : NeZero ((k * m₀) / d) := Necklace.neZero_div_of_dvd hdm
    have hne_e : NeZero ((k / d) * m₀) := ⟨he_pos.ne'⟩
    simp only [he_pos, ↓reduceDIte]
    rw [card_weight_freq_eq hdm (k * t₀)]
    simp only [hdt, ↓reduceIte]
    exact congrArg₂ (· * ·) hdiv_m
      (card_weight_isAperiodic_congr hdiv_m hdiv_t)

/-- **Moreau–Meštrović fixed-weight aperiodic necklace formula (`ℤ`)**: for any `m t : ℕ` with
`m ≠ 0`, `(m : ℤ) * Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.IsAperiodic}` equals
`∑ d ∈ (m.gcd t).divisors, μ d * ((m / d).choose (t / d) : ℤ)`. -/
theorem card_weight_isAperiodic_mul (m t : ℕ) [NeZero m] :
    ((m : ℤ) * Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.IsAperiodic}) =
      ∑ d ∈ (m.gcd t).divisors, μ d * ((m / d).choose (t / d) : ℤ) := by
  set G := m.gcd t
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left t (NeZero.pos m)
  set m₀ := m / G
  set t₀ := t / G
  have hGm : G * m₀ = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m t)
  have hGt : G * t₀ = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right m t)
  have hm₀_pos : 0 < m₀ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_left m t)) hG_pos
  have hcop : Nat.Coprime m₀ t₀ := Nat.coprime_div_gcd_div_gcd hG_pos
  let f : ℕ → ℤ := fun n ↦
    if h : 0 < n then
      ((n * m₀ : ℕ) : ℤ) *
        (Fintype.card {y : Necklace Bool (n * m₀) //
          y.weight = n * t₀ ∧
            @Necklace.IsAperiodic Bool (n * m₀) ⟨(Nat.mul_pos h hm₀_pos).ne'⟩ y} : ℤ)
    else 0
  let g : ℕ → ℤ := fun n ↦ ((n * m₀).choose (n * t₀) : ℤ)
  have hsum_fg : ∀ n > 0, ∑ e ∈ n.divisors, f e = g n := by
    intro n hn
    have hnat := choose_eq_sum_divisors_aperiodic m₀ t₀ n hm₀_pos hcop hn
    have hcast := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast at hcast
    dsimp only [g]
    rw [hcast]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hem_pos : 0 < e * m₀ := Nat.mul_pos he_pos hm₀_pos
    simp only [f, he_pos, hem_pos, ↓reduceDIte]
    push_cast
    rfl
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := g)).mp
    hsum_fg G hG_pos
  have hrhs : f G =
      ((m : ℤ) * Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.IsAperiodic}) := by
    simp only [f, hG_pos, ↓reduceDIte]
    have hGm_ne : NeZero (G * m₀) := ⟨(Nat.mul_pos hG_pos hm₀_pos).ne'⟩
    rw [card_weight_isAperiodic_congr hGm hGt, hGm]
  rw [hrhs] at hinv
  simp only [Int.cast_id] at hinv
  rw [← hinv, Nat.sum_divisorsAntidiagonal (fun x y ↦ μ x * g y)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdG : d ∣ G := Nat.dvd_of_mem_divisors hd
  dsimp only [g]
  have hdm : (G / d) * m₀ = m / d := by rw [← hGm, Nat.div_mul_right_comm hdG m₀]
  have hdt : (G / d) * t₀ = t / d := by rw [← hGt, Nat.div_mul_right_comm hdG t₀]
  rw [hdm, hdt]

/-- **Moreau–Meštrović fixed-weight aperiodic necklace formula (`ℚ`)**: for any `m t : ℕ` with
`m ≠ 0`, `(Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.IsAperiodic} : ℚ)` equals
`(1 / (m : ℚ)) * ∑ d ∈ (m.gcd t).divisors, (μ d : ℚ) * ((m / d).choose (t / d) : ℚ)`. -/
theorem card_weight_isAperiodic_rat (m t : ℕ) [NeZero m] :
    (Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.IsAperiodic} : ℚ) =
      (1 / (m : ℚ)) *
        ∑ d ∈ (m.gcd t).divisors, (μ d : ℚ) * ((m / d).choose (t / d) : ℚ) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h := congrArg (Int.cast (R := ℚ)) (card_weight_isAperiodic_mul m t)
  push_cast at h
  rw [one_div, ← h, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]

/-! ### Concrete positive, negative, and boundary witnesses -/

/-- Positive count witness: there is exactly `1` aperiodic binary necklace of length `4` and weight
`2` (the class of `0011`). -/
theorem card_bool_four_two_isAperiodic :
    Fintype.card {x : Necklace Bool 4 // x.weight = 2 ∧ x.IsAperiodic} = 1 := by
  have h := card_weight_isAperiodic_mul 4 2
  have hgcd : Nat.gcd 4 2 = 2 := by decide
  have hc42 : ((4 / 1).choose (2 / 1) : ℤ) = 6 := by decide
  have hc21 : ((4 / 2).choose (2 / 2) : ℤ) = 2 := by decide
  rw [hgcd, Nat.prime_two.divisors, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two, hc42, hc21] at h
  norm_num at h
  simpa only [Necklace.isAperiodic_iff] using h

/-- Frequency-`2` count witness: there is exactly `1` binary necklace of length `4`, weight `2`, and
rotational frequency `2` (the class of `0101`). -/
theorem card_bool_four_two_freq_two :
    Fintype.card {x : Necklace Bool 4 // x.weight = 2 ∧ x.freq = 2} = 1 := by
  rw [card_weight_freq_eq (m := 4) (d := 2) (by decide) 2]
  simp only [show (2 : ℕ) ∣ 2 by decide, ↓reduceIte]
  have h := card_weight_isAperiodic_mul 2 1
  have hgcd : Nat.gcd 2 1 = 1 := by decide
  have hc21 : ((2 / 1).choose (1 / 1) : ℤ) = 2 := by decide
  rw [hgcd, Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
    hc21] at h
  norm_num at h
  simpa only [Nat.reduceDiv, Necklace.isAperiodic_iff] using h

/-- Boundary vanishing witness: there are `0` aperiodic binary necklaces of length `4` and weight
`0`. -/
theorem card_bool_four_zero_isAperiodic :
    Fintype.card {x : Necklace Bool 4 // x.weight = 0 ∧ x.IsAperiodic} = 0 := by
  have h := card_weight_isAperiodic_mul 4 0
  have hgcd : Nat.gcd 4 0 = 4 := by decide
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have hmu4 : μ 4 = 0 := by
    have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [← h22, ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide)]
    simp
  rw [hgcd, hdiv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two, hmu4] at h
  simp only [Nat.zero_div, Nat.choose_zero_right, Nat.cast_one] at h
  norm_num at h
  simpa only [Necklace.isAperiodic_iff] using h

/-- Positive aperiodicity witness: the binary necklace `0011` of length `4` is aperiodic. -/
theorem isAperiodic_mk_0011 :
    Necklace.IsAperiodic (Necklace.mk (fun i : Fin 4 ↦ decide (2 ≤ i.val))) := by
  decide

/-- Negative aperiodicity witness: the alternating binary necklace `0101` of length `4` is not
aperiodic. -/
theorem not_isAperiodic_mk_0101 :
    ¬ Necklace.IsAperiodic (Necklace.mk (fun i : Fin 4 ↦ decide (i.val % 2 = 1))) := by
  decide

/-- Boundary non-aperiodicity witness: the monochromatic necklace `0000` of length `4` is not
aperiodic. -/
theorem not_isAperiodic_mk_false :
    ¬ Necklace.IsAperiodic (Necklace.mk (fun _ : Fin 4 ↦ false)) := by
  decide

end LetterCountAndMoreauMestrovic

end Necklace
