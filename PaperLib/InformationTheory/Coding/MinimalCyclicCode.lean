module

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.InformationTheory.Coding.MattsonSolomon
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Order.SupIndep

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Minimal Cyclic Codes, Cyclotomic Coset Representatives, and Direct-Sum Decompositions

Theory of cyclotomic coset representatives, trace-polynomial representations of minimal cyclic
codes, and direct-sum decompositions of cyclic codes and their parity extensions over a finite
field `F`:

1. **Coset representatives and closures (`cosetRep`, `cosetClosure`, `cosetReps`)**: smallest
   canonical representative in `ZMod n` of each `l`-cyclotomic coset, coset closure `⋃_{s ∈ S} C_s`,
   pairwise disjointness, idempotence, and cardinality sum formula.
2. **Coset period**: the `l`-cyclotomic coset of `s : ZMod n` has cardinality `m_s`, which is the
   least positive integer with `s * l ^ m_s = s`, and `{s * l ^ j | j < m_s}` enumerates `C_s`
   bijectively.
3. **Minimal cyclic trace polynomials (`minimalCyclicPoly`, `tracePoly`)**: polynomial
   `∑ j < m_s, c ^ (q ^ j) * z ^ ((s * q ^ j).val)` of degree `< n` satisfying the conjugacy
   constraint when `c ^ (q ^ m_s) = c`, agreeing with `∑ j < m_s, (c * z ^ s.val) ^ (q ^ j)` at
   `0` and at all `n`-th roots of unity.
4. **Minimal cyclic codes (`minimalCyclicCode`) and direct-sum decompositions**: characterization
   via `minimalCyclicPoly` and Frobenius fixed subfields `IntermediateField.frobeniusPow F K m_s`,
   `minimalCyclicCode` at `0` as `TauCeti.repetitionCode`, internal direct-sum decomposition
   `C = ⨁_{s ∈ cosetReps} minimalCyclicCode F α s`, induced internal direct-sum decomposition of
   `TauCeti.parityExtension C`, and trace-sum expansion of Mattson–Solomon polynomials.
5. **Non-vacuity witness** decomposing `(Fin 3 → ZMod 2)` over `GaloisField 2 2` into
   `M_0` (`finrank = 1`) and `M_1` (`finrank = 2`).

## Main declarations

* `InformationTheory.Coding.cosetRep`, `InformationTheory.Coding.cosetClosure`,
  `InformationTheory.Coding.cosetReps`, `InformationTheory.Coding.pairwiseDisjoint_cosetReps`,
  `InformationTheory.Coding.card_cosetClosure_eq_sum`.
* `InformationTheory.Coding.natCast_pow_card_cyclotomicCoset_mul`,
  `InformationTheory.Coding.cyclotomicCoset_eq_image_range_card`.
* `InformationTheory.Coding.minimalCyclicPoly`, `InformationTheory.Coding.tracePoly`,
  `InformationTheory.Coding.coeff_minimalCyclicPoly_conjugacy`,
  `InformationTheory.Coding.eval_tracePoly_of_pow_eq_one`,
  `InformationTheory.Coding.eval_tracePoly_zero`.
* `InformationTheory.Coding.minimalCyclicCode`,
  `InformationTheory.Coding.finrank_minimalCyclicCode`,
  `InformationTheory.Coding.mem_minimalCyclicCode_iff_trace`,
  `InformationTheory.Coding.mem_minimalCyclicCode_iff_frobeniusPow`,
  `InformationTheory.Coding.minimalCyclicCode_zero`,
  `InformationTheory.Coding.cyclicCodeOfExponentSet_eq_iSup_minimalCyclicCode`,
  `InformationTheory.Coding.iSupIndep_minimalCyclicCode`,
  `InformationTheory.Coding.isInternal_minimalCyclicCode`,
  `InformationTheory.Coding.iSupIndep_parityExtension_minimalCyclicCode`,
  `InformationTheory.Coding.isInternal_parityExtension_minimalCyclicCode`,
  `InformationTheory.Coding.mattsonSolomonPoly_eq_sum_minimalCyclicPoly`.
* `InformationTheory.Coding.minimalCyclicCode_witness_zmod_two_three`.

## References

* Bin Zhang, Qin Huang, *Derivative Descendants and Ascendants of Binary Cyclic Codes, and
  Derivative Decoding*, arXiv:2209.09051 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace InformationTheory.Coding

/-! ### 1. Cyclotomic coset representatives and closures -/

section CosetReps

/-- Canonical minimal representative in `[0, n)` of the `l`-cyclotomic coset of `s` modulo `n`. -/
def cosetRep (n : ℕ) [NeZero n] (l : ℕ) (s : ZMod n) : ZMod n :=
  (((ZMod.cyclotomicCoset n l s).image ZMod.val).min'
    (Finset.image_nonempty.mpr (ZMod.cyclotomicCoset_nonempty n l s)) : ZMod n)

/-- Definitional formula for `InformationTheory.Coding.cosetRep`. -/
theorem cosetRep_def (n : ℕ) [NeZero n] (l : ℕ) (s : ZMod n) :
    cosetRep n l s =
      (((ZMod.cyclotomicCoset n l s).image ZMod.val).min'
        (Finset.image_nonempty.mpr (ZMod.cyclotomicCoset_nonempty n l s)) : ZMod n) := (rfl)

/-- `cosetRep n l s` belongs to `ZMod.cyclotomicCoset n l s`. -/
theorem cosetRep_mem (n : ℕ) [NeZero n] (l : ℕ) (s : ZMod n) :
    cosetRep n l s ∈ ZMod.cyclotomicCoset n l s := by
  have hmem := Finset.min'_mem ((ZMod.cyclotomicCoset n l s).image ZMod.val)
    (Finset.image_nonempty.mpr (ZMod.cyclotomicCoset_nonempty n l s))
  rcases Finset.mem_image.mp hmem with ⟨x, hx, hxval⟩
  rw [cosetRep_def, ← hxval, ZMod.natCast_zmod_val]
  exact hx

/-- `(cosetRep n l s).val` is the minimum `ZMod.val` in `ZMod.cyclotomicCoset n l s`. -/
theorem val_cosetRep_le {n : ℕ} [NeZero n] (l : ℕ) {s x : ZMod n}
    (hx : x ∈ ZMod.cyclotomicCoset n l s) :
    (cosetRep n l s).val ≤ x.val := by
  set m := ((ZMod.cyclotomicCoset n l s).image ZMod.val).min'
    (Finset.image_nonempty.mpr (ZMod.cyclotomicCoset_nonempty n l s))
  have hm_le : m ≤ s.val :=
    Finset.min'_le _ s.val (Finset.mem_image_of_mem ZMod.val (ZMod.self_mem_cyclotomicCoset n l s))
  have hm_lt : m < n := lt_of_le_of_lt hm_le s.val_lt
  have hval : (cosetRep n l s).val = m := by
    rw [cosetRep_def, ZMod.val_natCast_of_lt hm_lt]
  rw [hval]
  exact Finset.min'_le _ x.val (Finset.mem_image_of_mem ZMod.val hx)

/-- The canonical coset representative of `0` is `0`. -/
@[simp, grind =]
theorem cosetRep_zero (n : ℕ) [NeZero n] (l : ℕ) : cosetRep n l 0 = 0 := by
  have h := cosetRep_mem n l 0
  rw [ZMod.cyclotomicCoset_zero, Finset.mem_singleton] at h
  exact h

/-- When `l.Coprime n`, replacing `s` by `cosetRep n l s` yields the same cyclotomic coset. -/
theorem cyclotomicCoset_cosetRep {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (s : ZMod n) :
    ZMod.cyclotomicCoset n l (cosetRep n l s) = ZMod.cyclotomicCoset n l s :=
  ZMod.cyclotomicCoset_eq_of_mem hcop (cosetRep_mem n l s)

/-- Elements in the same `l`-cyclotomic coset have the same `cosetRep` when `l.Coprime n`. -/
theorem cosetRep_eq_of_mem {n l : ℕ} [NeZero n] (hcop : l.Coprime n) {s x : ZMod n}
    (hx : x ∈ ZMod.cyclotomicCoset n l s) :
    cosetRep n l x = cosetRep n l s := by
  have hcos : ZMod.cyclotomicCoset n l x = ZMod.cyclotomicCoset n l s :=
    ZMod.cyclotomicCoset_eq_of_mem hcop hx
  simp only [cosetRep_def, hcos]

/-- `cosetRep n l` is idempotent when `l.Coprime n`. -/
theorem cosetRep_idem {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (s : ZMod n) :
    cosetRep n l (cosetRep n l s) = cosetRep n l s :=
  cosetRep_eq_of_mem hcop (cosetRep_mem n l s)

/-- `cosetRep n l (l * s) = cosetRep n l s` when `l.Coprime n`. -/
theorem cosetRep_natCast_mul {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (s : ZMod n) :
    cosetRep n l ((l : ZMod n) * s) = cosetRep n l s :=
  cosetRep_eq_of_mem hcop
    (ZMod.natCast_mul_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset n l s))

/-- Two elements have the same `cosetRep` iff they generate the same cyclotomic coset. -/
theorem cosetRep_eq_iff {n l : ℕ} [NeZero n] (hcop : l.Coprime n) {s₁ s₂ : ZMod n} :
    cosetRep n l s₁ = cosetRep n l s₂ ↔
      ZMod.cyclotomicCoset n l s₁ = ZMod.cyclotomicCoset n l s₂ := by
  constructor
  · intro h
    rw [← cyclotomicCoset_cosetRep hcop s₁, h, cyclotomicCoset_cosetRep hcop s₂]
  · intro h
    simp only [cosetRep_def, h]

/-- The `l`-cyclotomic coset closure `⋃_{s ∈ S} C_s` of `S : Finset (ZMod n)`. -/
def cosetClosure (n l : ℕ) (S : Finset (ZMod n)) : Finset (ZMod n) :=
  S.biUnion (ZMod.cyclotomicCoset n l)

/-- Definitional formula for `InformationTheory.Coding.cosetClosure`. -/
theorem cosetClosure_def (n l : ℕ) (S : Finset (ZMod n)) :
    cosetClosure n l S = S.biUnion (ZMod.cyclotomicCoset n l) := (rfl)

/-- Membership in `cosetClosure n l S`. -/
@[simp, grind =]
theorem mem_cosetClosure_iff {n l : ℕ} {S : Finset (ZMod n)} {x : ZMod n} :
    x ∈ cosetClosure n l S ↔ ∃ s ∈ S, x ∈ ZMod.cyclotomicCoset n l s :=
  Finset.mem_biUnion

/-- `S ⊆ cosetClosure n l S` when `n ≠ 0`. -/
theorem subset_cosetClosure (n : ℕ) [NeZero n] (l : ℕ) (S : Finset (ZMod n)) :
    S ⊆ cosetClosure n l S := fun s hs ↦
  mem_cosetClosure_iff.mpr ⟨s, hs, ZMod.self_mem_cyclotomicCoset n l s⟩

/-- `cosetClosure n l` is monotone. -/
theorem cosetClosure_mono (n l : ℕ) : Monotone (cosetClosure n l) := fun _ _ hsub _ hx ↦ by
  rcases mem_cosetClosure_iff.mp hx with ⟨s, hs, hxs⟩
  exact mem_cosetClosure_iff.mpr ⟨s, hsub hs, hxs⟩

/-- `cosetClosure n l` distributes over unions. -/
theorem cosetClosure_union (n l : ℕ) (S T : Finset (ZMod n)) :
    cosetClosure n l (S ∪ T) = cosetClosure n l S ∪ cosetClosure n l T := by
  rw [cosetClosure_def, cosetClosure_def, cosetClosure_def, Finset.union_biUnion]

/-- `cosetClosure n l S` is closed under multiplication by `l`. -/
theorem natCast_mul_mem_cosetClosure {n : ℕ} [NeZero n] (l : ℕ) {S : Finset (ZMod n)}
    {x : ZMod n} (hx : x ∈ cosetClosure n l S) :
    (l : ZMod n) * x ∈ cosetClosure n l S := by
  rcases mem_cosetClosure_iff.mp hx with ⟨s, hs, hxs⟩
  exact mem_cosetClosure_iff.mpr ⟨s, hs, ZMod.natCast_mul_mem_cyclotomicCoset hxs⟩

/-- A subset `S` closed under multiplication by `l` equals `cosetClosure n l S`. -/
theorem cosetClosure_eq_self {n : ℕ} [NeZero n] {l : ℕ} {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (l : ZMod n) * s ∈ S) :
    cosetClosure n l S = S := by
  refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_le_card (subset_cosetClosure n l S))
  intro x hx
  rcases mem_cosetClosure_iff.mp hx with ⟨s, hs, hxs⟩
  rcases ZMod.mem_cyclotomicCoset.mp hxs with ⟨k, rfl⟩
  clear hx hxs
  revert hs
  induction k generalizing s with
  | zero => intro hs; simpa using hs
  | succ k ih =>
    intro hs
    have hmul : s * (l : ZMod n) ^ (k + 1) = ((l : ZMod n) * s) * (l : ZMod n) ^ k := by ring
    rw [hmul]
    exact ih _ (hS s hs)

/-- `cosetClosure n l` is idempotent. -/
@[simp]
theorem cosetClosure_idem (n : ℕ) [NeZero n] (l : ℕ) (S : Finset (ZMod n)) :
    cosetClosure n l (cosetClosure n l S) = cosetClosure n l S :=
  cosetClosure_eq_self fun _ hx ↦ natCast_mul_mem_cosetClosure l hx

/-- The set of canonical `l`-cyclotomic coset representatives of `S : Finset (ZMod n)`. -/
def cosetReps (n : ℕ) [NeZero n] (l : ℕ) (S : Finset (ZMod n)) : Finset (ZMod n) :=
  S.image (cosetRep n l)

/-- Definitional formula for `InformationTheory.Coding.cosetReps`. -/
theorem cosetReps_def (n : ℕ) [NeZero n] (l : ℕ) (S : Finset (ZMod n)) :
    cosetReps n l S = S.image (cosetRep n l) := (rfl)

/-- Membership characterization for `InformationTheory.Coding.cosetReps`. -/
@[simp, grind =]
theorem mem_cosetReps_iff {n : ℕ} [NeZero n] {l : ℕ} {S : Finset (ZMod n)} {r : ZMod n} :
    r ∈ cosetReps n l S ↔ ∃ s ∈ S, cosetRep n l s = r :=
  Finset.mem_image

/-- `cosetReps n l` distributes over unions. -/
theorem cosetReps_union (n : ℕ) [NeZero n] (l : ℕ) (S T : Finset (ZMod n)) :
    cosetReps n l (S ∪ T) = cosetReps n l S ∪ cosetReps n l T := by
  rw [cosetReps_def, cosetReps_def, cosetReps_def, Finset.image_union]

/-- `cosetReps n l S ⊆ cosetClosure n l S`. -/
theorem cosetReps_subset_cosetClosure (n : ℕ) [NeZero n] (l : ℕ) (S : Finset (ZMod n)) :
    cosetReps n l S ⊆ cosetClosure n l S := fun _ hr ↦ by
  rcases mem_cosetReps_iff.mp hr with ⟨s, hs, rfl⟩
  exact mem_cosetClosure_iff.mpr ⟨s, hs, cosetRep_mem n l s⟩

/-- When `S` is `l`-closed, `cosetReps n l S ⊆ S`. -/
theorem cosetReps_subset_of_closed {n : ℕ} [NeZero n] {l : ℕ} {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (l : ZMod n) * s ∈ S) :
    cosetReps n l S ⊆ S := by
  simpa [cosetClosure_eq_self hS] using cosetReps_subset_cosetClosure n l S

/-- `cosetClosure n l (cosetReps n l S) = cosetClosure n l S` when `l.Coprime n`. -/
theorem cosetClosure_cosetReps {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (S : Finset (ZMod n)) :
    cosetClosure n l (cosetReps n l S) = cosetClosure n l S := by
  ext x
  simp only [mem_cosetClosure_iff, mem_cosetReps_iff]
  constructor
  · rintro ⟨r, ⟨s, hs, rfl⟩, hxr⟩
    rw [cyclotomicCoset_cosetRep hcop s] at hxr
    exact ⟨s, hs, hxr⟩
  · rintro ⟨s, hs, hxs⟩
    refine ⟨cosetRep n l s, ⟨s, hs, rfl⟩, ?_⟩
    rw [cyclotomicCoset_cosetRep hcop s]
    exact hxs

/-- Distinct coset representatives in `cosetReps n l S` generate pairwise disjoint cosets. -/
theorem pairwiseDisjoint_cosetReps {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (S : Finset (ZMod n)) :
    (cosetReps n l S : Set (ZMod n)).PairwiseDisjoint (ZMod.cyclotomicCoset n l) := by
  intro r₁ hr₁ r₂ hr₂ hne
  rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop r₁ r₂ with heq | hdisj
  · rcases mem_cosetReps_iff.mp (Finset.mem_coe.mp hr₁) with ⟨s₁, _, rfl⟩
    rcases mem_cosetReps_iff.mp (Finset.mem_coe.mp hr₂) with ⟨s₂, _, rfl⟩
    rw [cyclotomicCoset_cosetRep hcop s₁, cyclotomicCoset_cosetRep hcop s₂] at heq
    exact absurd ((cosetRep_eq_iff hcop).mpr heq) hne
  · exact hdisj

/-- Cardinality of `cosetClosure n l S` equals the sum of coset sizes over `cosetReps n l S`. -/
theorem card_cosetClosure_eq_sum {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (S : Finset (ZMod n)) :
    #(cosetClosure n l S) = ∑ r ∈ cosetReps n l S, #(ZMod.cyclotomicCoset n l r) := by
  rw [← cosetClosure_cosetReps hcop S, cosetClosure_def]
  exact Finset.card_biUnion fun r₁ hr₁ r₂ hr₂ hne ↦ pairwiseDisjoint_cosetReps hcop S hr₁ hr₂ hne

/-- `cosetReps n l (cosetClosure n l S) = cosetReps n l S` when `l.Coprime n`. -/
theorem cosetReps_cosetClosure {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (S : Finset (ZMod n)) :
    cosetReps n l (cosetClosure n l S) = cosetReps n l S := by
  ext r
  simp only [mem_cosetReps_iff, mem_cosetClosure_iff]
  constructor
  · rintro ⟨x, ⟨s, hs, hxs⟩, rfl⟩
    exact ⟨s, hs, (cosetRep_eq_of_mem hcop hxs).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ⟨s, hs, ZMod.self_mem_cyclotomicCoset n l s⟩, rfl⟩

end CosetReps

/-! ### 2. Cardinality as minimal multiplicative period on cyclotomic cosets -/

section CosetPeriod

private lemma period_nat_exists {n l : ℕ} (hcop : l.Coprime n) (s : ZMod n) :
    ∃ k : ℕ, 0 < k ∧ s * (l : ZMod n) ^ k = s := by
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime l hcop
  have hord_pos : 0 < orderOf u := (isOfFinOrder_of_finite u).orderOf_pos
  refine ⟨orderOf u, hord_pos, ?_⟩
  have hpow : (l : ZMod n) ^ orderOf u = 1 := by
    rw [← ZMod.coe_unitOfCoprime l hcop, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
      Units.val_one]
  rw [hpow, mul_one]

private noncomputable def minPeriod {n l : ℕ} (hcop : l.Coprime n) (s : ZMod n) : ℕ :=
  @Nat.find (fun k ↦ 0 < k ∧ s * (l : ZMod n) ^ k = s) (Classical.decPred _)
    (period_nat_exists hcop s)

private lemma minPeriod_pos {n l : ℕ} (hcop : l.Coprime n) (s : ZMod n) :
    0 < minPeriod hcop s :=
  (@Nat.find_spec (fun k ↦ 0 < k ∧ s * (l : ZMod n) ^ k = s) (Classical.decPred _)
    (period_nat_exists hcop s)).1

private lemma minPeriod_spec {n l : ℕ} (hcop : l.Coprime n) (s : ZMod n) :
    s * (l : ZMod n) ^ minPeriod hcop s = s :=
  (@Nat.find_spec (fun k ↦ 0 < k ∧ s * (l : ZMod n) ^ k = s) (Classical.decPred _)
    (period_nat_exists hcop s)).2

private lemma minPeriod_le {n l : ℕ} (hcop : l.Coprime n) (s : ZMod n) {k : ℕ}
    (hk : 0 < k) (heq : s * (l : ZMod n) ^ k = s) :
    minPeriod hcop s ≤ k :=
  @Nat.find_min' (fun k ↦ 0 < k ∧ s * (l : ZMod n) ^ k = s) (Classical.decPred _)
    (period_nat_exists hcop s) k ⟨hk, heq⟩

private lemma mul_pow_injOn_range_minPeriod {n l : ℕ} (hcop : l.Coprime n)
    (s : ZMod n) :
    Set.InjOn (fun j : ℕ ↦ s * (l : ZMod n) ^ j) (Finset.range (minPeriod hcop s)) := by
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime l hcop
  have hu : (u : ZMod n) = (l : ZMod n) := ZMod.coe_unitOfCoprime l hcop
  intro a ha b hb hab
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha hab.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hdiff_pos : 0 < b - a := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
  have hdiff_lt : b - a < minPeriod hcop s :=
    lt_of_le_of_lt (Nat.sub_le b a) (Finset.mem_range.mp hb)
  have hmul := congrArg (fun x : ZMod n ↦ x * (((u ^ a)⁻¹ : (ZMod n)ˣ) : ZMod n)) hab
  have hpow_u : (u ^ b * (u ^ a)⁻¹ : (ZMod n)ˣ) = u ^ (b - a) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, mul_inv_cancel, mul_one]
  have hcancel_rhs : s * (l : ZMod n) ^ b * (((u ^ a)⁻¹ : (ZMod n)ˣ) : ZMod n) =
      s * (l : ZMod n) ^ (b - a) := by
    rw [mul_assoc, ← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      hpow_u, Units.val_pow_eq_pow_val]
  have hcancel_lhs : s * (l : ZMod n) ^ a * (((u ^ a)⁻¹ : (ZMod n)ˣ) : ZMod n) = s := by
    rw [mul_assoc, ← hu, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
  rw [hcancel_lhs, hcancel_rhs] at hmul
  have hle_min := minPeriod_le hcop s hdiff_pos hmul.symm
  omega

private lemma minPeriod_eq_card_cyclotomicCoset {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (s : ZMod n) :
    minPeriod hcop s = #(ZMod.cyclotomicCoset n l s) := by
  have hm₀_pos := minPeriod_pos hcop s
  have hm₀_eq := minPeriod_spec hcop s
  have hpow_mod : ∀ k : ℕ, s * (l : ZMod n) ^ k = s * (l : ZMod n) ^ (k % minPeriod hcop s) := by
    intro k
    have hmul_q : ∀ q : ℕ, s * (l : ZMod n) ^ (minPeriod hcop s * q) = s := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hm₀_eq]
    conv_lhs => rw [← Nat.div_add_mod k (minPeriod hcop s), pow_add, ← mul_assoc, hmul_q]
  have himg : ZMod.cyclotomicCoset n l s =
      (Finset.range (minPeriod hcop s)).image (fun j ↦ s * (l : ZMod n) ^ j) := by
    ext x
    rw [ZMod.mem_cyclotomicCoset, Finset.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k % minPeriod hcop s, Finset.mem_range.mpr (Nat.mod_lt k hm₀_pos),
        (hpow_mod k).symm⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
  rw [himg, Finset.card_image_of_injOn (mul_pow_injOn_range_minPeriod hcop s), Finset.card_range]

/-- Multiplying `s` by `(l : ZMod n) ^ #(ZMod.cyclotomicCoset n l s)` returns `s`. -/
theorem natCast_pow_card_cyclotomicCoset_mul {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (s : ZMod n) :
    s * (l : ZMod n) ^ #(ZMod.cyclotomicCoset n l s) = s := by
  rw [← minPeriod_eq_card_cyclotomicCoset hcop s]
  exact minPeriod_spec hcop s

/-- `j ↦ s * (l : ZMod n) ^ j` is injective on `Finset.range #(ZMod.cyclotomicCoset n l s)`. -/
theorem pow_mul_injOn_range_card_cyclotomicCoset {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (s : ZMod n) :
    Set.InjOn (fun j : ℕ ↦ s * (l : ZMod n) ^ j) (Finset.range #(ZMod.cyclotomicCoset n l s)) := by
  rw [← minPeriod_eq_card_cyclotomicCoset hcop s]
  exact mul_pow_injOn_range_minPeriod hcop s

/-- The `l`-cyclotomic coset of `s` equals `{s * l ^ j | j < #C_s}` when `l.Coprime n`. -/
theorem cyclotomicCoset_eq_image_range_card {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (s : ZMod n) :
    ZMod.cyclotomicCoset n l s =
      (Finset.range #(ZMod.cyclotomicCoset n l s)).image (fun j ↦ s * (l : ZMod n) ^ j) := by
  have hsub : (Finset.range #(ZMod.cyclotomicCoset n l s)).image (fun j ↦ s * (l : ZMod n) ^ j) ⊆
      ZMod.cyclotomicCoset n l s := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact ZMod.mem_cyclotomicCoset.mpr ⟨j, rfl⟩
  have hcard :
      ((Finset.range #(ZMod.cyclotomicCoset n l s)).image (fun j ↦ s * (l : ZMod n) ^ j)).card =
        #(ZMod.cyclotomicCoset n l s) := by
    rw [Finset.card_image_of_injOn (pow_mul_injOn_range_card_cyclotomicCoset hcop s),
      Finset.card_range]
  exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

end CosetPeriod

/-! ### 3. Minimal cyclic trace polynomials -/

noncomputable section MinimalCyclicPoly

/-- Reduced trace polynomial `∑ j < #C_s, c ^ (q ^ j) * X ^ ((s * q ^ j).val)` of degree `< n`. -/
def minimalCyclicPoly {K : Type*} [Semiring K] (q n : ℕ) (s : ZMod n) (c : K) :
    K[X] :=
  ∑ j ∈ Finset.range #(ZMod.cyclotomicCoset n q s),
    Polynomial.monomial ((s * (q : ZMod n) ^ j).val) (c ^ (q ^ j))

/-- Definitional formula for `InformationTheory.Coding.minimalCyclicPoly`. -/
theorem minimalCyclicPoly_def {K : Type*} [Semiring K] (q n : ℕ) (s : ZMod n) (c : K) :
    minimalCyclicPoly q n s c = ∑ j ∈ Finset.range #(ZMod.cyclotomicCoset n q s),
      Polynomial.monomial ((s * (q : ZMod n) ^ j).val) (c ^ (q ^ j)) := (rfl)

/-- Unreduced trace polynomial `∑ j < m, (C c * X ^ s) ^ (q ^ j)`. -/
def tracePoly {K : Type*} [Semiring K] (q m s : ℕ) (c : K) : K[X] :=
  ∑ j ∈ Finset.range m, (Polynomial.C c * Polynomial.X ^ s) ^ (q ^ j)

/-- Definitional formula for `InformationTheory.Coding.tracePoly`. -/
theorem tracePoly_def {K : Type*} [Semiring K] (q m s : ℕ) (c : K) :
    tracePoly q m s c = ∑ j ∈ Finset.range m, (Polynomial.C c * Polynomial.X ^ s) ^ (q ^ j) :=
  (rfl)

/-- `minimalCyclicPoly q n s c` has degree strictly less than `n`. -/
theorem degree_minimalCyclicPoly_lt {K : Type*} [Semiring K] (q n : ℕ) [NeZero n]
    (s : ZMod n) (c : K) :
    (minimalCyclicPoly q n s c).degree < (n : WithBot ℕ) := by
  classical
  rw [minimalCyclicPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦
    (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (ZMod.val_lt _))

/-- `minimalCyclicPoly q n s c` has `natDegree < n`. -/
theorem natDegree_minimalCyclicPoly_lt {K : Type*} [Semiring K] (q n : ℕ) [NeZero n]
    (s : ZMod n) (c : K) :
    (minimalCyclicPoly q n s c).natDegree < n := by
  by_cases h0 : minimalCyclicPoly q n s c = 0
  · rw [h0, Polynomial.natDegree_zero]; exact NeZero.pos n
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (degree_minimalCyclicPoly_lt q n s c)

/-- Coefficients of `minimalCyclicPoly q n s c` outside `ZMod.cyclotomicCoset n q s` vanish. -/
theorem coeff_minimalCyclicPoly_of_notMem {K : Type*} [Semiring K] {q n : ℕ} [NeZero n]
    {s k : ZMod n} (hk : k ∉ ZMod.cyclotomicCoset n q s) (c : K) :
    (minimalCyclicPoly q n s c).coeff k.val = 0 := by
  classical
  change (Polynomial.lcoeff K k.val) (minimalCyclicPoly q n s c) = 0
  rw [minimalCyclicPoly_def, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with heq
  · exfalso
    apply hk
    have hz : s * (q : ZMod n) ^ j = k := by
      have h := congrArg (fun t : ℕ ↦ (t : ZMod n)) heq
      simpa [ZMod.natCast_zmod_val] using h.symm
    rw [← hz]
    exact ZMod.mem_cyclotomicCoset.mpr ⟨j, rfl⟩
  · rfl

/-- Coefficients of `minimalCyclicPoly q n s c` at `k ≥ n` vanish. -/
theorem coeff_minimalCyclicPoly_of_ge {K : Type*} [Semiring K] {q n : ℕ} [NeZero n]
    (s : ZMod n) (c : K) {k : ℕ} (hk : n ≤ k) :
    (minimalCyclicPoly q n s c).coeff k = 0 := by
  by_cases h0 : minimalCyclicPoly q n s c = 0
  · simp [h0]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (natDegree_minimalCyclicPoly_lt q n s c) hk)

/-- Coefficient of `minimalCyclicPoly q n s c` at `(s * q ^ j).val` for `j < #C_s`. -/
theorem coeff_minimalCyclicPoly_mul_pow {K : Type*} [Semiring K] {q n : ℕ} [NeZero n]
    (hcop : q.Coprime n) (s : ZMod n) (c : K) {j : ℕ} (hj : j < #(ZMod.cyclotomicCoset n q s)) :
    (minimalCyclicPoly q n s c).coeff (s * (q : ZMod n) ^ j).val = c ^ (q ^ j) := by
  classical
  change (Polynomial.lcoeff K (s * (q : ZMod n) ^ j).val) (minimalCyclicPoly q n s c) = c ^ (q ^ j)
  rw [minimalCyclicPoly_def, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hne
    have hinj := pow_mul_injOn_range_card_cyclotomicCoset hcop s hi (Finset.mem_range.mpr hj)
    have hneq : s * (q : ZMod n) ^ i ≠ s * (q : ZMod n) ^ j := fun heq ↦ hne (hinj heq)
    have hval_ne : (s * (q : ZMod n) ^ i).val ≠ (s * (q : ZMod n) ^ j).val := fun hval ↦
      hneq (ZMod.val_injective n hval)
    simp [hval_ne]
  · intro hm; exact absurd (Finset.mem_range.mpr hj) hm

/-- The `s`-th coefficient of `minimalCyclicPoly q n s c` equals `c`. -/
theorem coeff_minimalCyclicPoly_self {K : Type*} [Semiring K] {q n : ℕ} [NeZero n]
    (hcop : q.Coprime n) (s : ZMod n) (c : K) :
    (minimalCyclicPoly q n s c).coeff s.val = c := by
  have hm_pos : 0 < #(ZMod.cyclotomicCoset n q s) := (ZMod.cyclotomicCoset_nonempty n q s).card_pos
  simpa using coeff_minimalCyclicPoly_mul_pow hcop s c hm_pos

/-- Conjugacy invariance: if `c ^ (q ^ #C_s) = c` and `q.Coprime n`, then
`minimalCyclicPoly q n s c` satisfies `A_{(q·k) mod n} = (A_k)^q` for all `k : ZMod n`. -/
theorem coeff_minimalCyclicPoly_conjugacy {K : Type*} [CommSemiring K] {q n : ℕ} [NeZero n]
    (hcop : q.Coprime n) {s : ZMod n} {c : K}
    (hc : c ^ (q ^ #(ZMod.cyclotomicCoset n q s)) = c) (k : ZMod n) :
    (minimalCyclicPoly q n s c).coeff ((q : ZMod n) * k).val =
      ((minimalCyclicPoly q n s c).coeff k.val) ^ q := by
  by_cases hq_zero : q = 0
  · subst hq_zero
    have hn1 : n = 1 := Nat.coprime_zero_left n |>.mp hcop
    subst hn1
    have hs0 : s = 0 := Subsingleton.elim s 0
    subst hs0
    have h1 : #(ZMod.cyclotomicCoset 1 0 0) = 1 := by
      rw [ZMod.cyclotomicCoset_zero, Finset.card_singleton]
    rw [h1, pow_one, pow_zero] at hc
    rw [Nat.cast_zero, zero_mul, ZMod.val_zero, pow_zero]
    rw [minimalCyclicPoly_def, h1, Finset.range_one, Finset.sum_singleton]
    simp [hc]
  · by_cases hk : k ∈ ZMod.cyclotomicCoset n q s
    · have hmem_img : k ∈ (Finset.range #(ZMod.cyclotomicCoset n q s)).image
          (fun j ↦ s * (q : ZMod n) ^ j) := by
        rwa [← cyclotomicCoset_eq_image_range_card hcop s]
      rcases Finset.mem_image.mp hmem_img with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rw [coeff_minimalCyclicPoly_mul_pow hcop s c hj]
      have hmul : (q : ZMod n) * (s * (q : ZMod n) ^ j) = s * (q : ZMod n) ^ (j + 1) := by ring
      rw [hmul, ← pow_mul, ← pow_succ]
      by_cases hj1 : j + 1 < #(ZMod.cyclotomicCoset n q s)
      · exact coeff_minimalCyclicPoly_mul_pow hcop s c hj1
      · have hjeq : j + 1 = #(ZMod.cyclotomicCoset n q s) := by omega
        rw [hjeq, hc]
        have hstep : s * (q : ZMod n) ^ #(ZMod.cyclotomicCoset n q s) = s :=
          natCast_pow_card_cyclotomicCoset_mul hcop s
        rw [hstep]
        exact coeff_minimalCyclicPoly_self hcop s c
    · have hqk : (q : ZMod n) * k ∉ ZMod.cyclotomicCoset n q s := fun hmem ↦ by
        have hinv := ZMod.inv_mul_mem_cyclotomicCoset hcop hmem
        have hu : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hcop
        have hcancel : (q : ZMod n)⁻¹ * ((q : ZMod n) * k) = k := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
        rw [hcancel] at hinv
        exact hk hinv
      rw [coeff_minimalCyclicPoly_of_notMem hqk, coeff_minimalCyclicPoly_of_notMem hk,
        zero_pow hq_zero]

/-- On any element `z : K` satisfying `z ^ n = 1`, `tracePoly` agrees with `minimalCyclicPoly` when
`m = #(ZMod.cyclotomicCoset n q s)`. -/
theorem eval_tracePoly_of_pow_eq_one {K : Type*} [CommSemiring K] {q n : ℕ}
    (s : ZMod n) (c : K) {z : K} (hz : z ^ n = 1) :
    (tracePoly q #(ZMod.cyclotomicCoset n q s) s.val c).eval z =
      (minimalCyclicPoly q n s c).eval z := by
  classical
  rw [tracePoly_def, minimalCyclicPoly_def, ← Polynomial.coe_evalRingHom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, mul_pow, Polynomial.eval_monomial, ← pow_mul]
  congr 1
  have hmod : (s * (q : ZMod n) ^ j).val = (s.val * q ^ j) % n := by
    rw [ZMod.val_mul, ← Nat.cast_pow, ZMod.val_natCast, Nat.mul_mod_mod]
  rw [hmod]
  conv_lhs => rw [← Nat.div_add_mod (s.val * q ^ j) n, pow_add, pow_mul, hz, one_pow, one_mul]

/-- At `0`, `tracePoly` agrees with `minimalCyclicPoly` when `q.Coprime n`. -/
theorem eval_tracePoly_zero {K : Type*} [CommSemiring K] {q n : ℕ} [NeZero n]
    (hcop : q.Coprime n) (s : ZMod n) (c : K) :
    (tracePoly q #(ZMod.cyclotomicCoset n q s) s.val c).eval 0 =
      (minimalCyclicPoly q n s c).eval 0 := by
  classical
  by_cases hs0 : s = 0
  · subst hs0
    have hcard : #(ZMod.cyclotomicCoset n q 0) = 1 := by
      rw [ZMod.cyclotomicCoset_zero, Finset.card_singleton]
    rw [tracePoly_def, minimalCyclicPoly_def, hcard]
    simp
  · have hq0 : ∀ j : ℕ, q ^ j ≠ 0 := by
      intro j hj
      have hq_eq : q = 0 := by
        cases j with
        | zero => simp at hj
        | succ j => exact eq_zero_of_pow_eq_zero hj
      have h1 : n = 1 := by simpa [hq_eq] using hcop
      have : Subsingleton (ZMod n) := by subst h1; infer_instance
      exact hs0 (Subsingleton.elim s 0)
    have hmul_ne : ∀ j : ℕ, (s * (q : ZMod n) ^ j).val ≠ 0 := fun j hj ↦ by
      have hz0 : s * (q : ZMod n) ^ j = 0 := by
        have h := congrArg (fun t : ℕ ↦ (t : ZMod n)) hj
        simpa [ZMod.natCast_zmod_val] using h
      have hu : IsUnit ((q : ZMod n) ^ j) := ((ZMod.isUnit_iff_coprime q n).mpr hcop).pow j
      exact hs0 (hu.mul_left_eq_zero.mp hz0)
    have hs_val_ne : s.val ≠ 0 := fun h ↦ hs0 (by
      rw [← ZMod.natCast_zmod_val s, h, Nat.cast_zero])
    rw [tracePoly_def, minimalCyclicPoly_def, ← Polynomial.coe_evalRingHom, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow hs_val_ne, mul_zero,
      zero_pow (hq0 j), Polynomial.eval_monomial, zero_pow (hmul_ne j), mul_zero]

end MinimalCyclicPoly

/-! ### 4. Minimal cyclic codes and direct-sum decompositions -/

noncomputable section MinimalCyclicCodes

/-- The **minimal cyclic code** associated to the `Fintype.card F`-cyclotomic coset of `s`
relative to `α : K`. -/
def minimalCyclicCode (F : Type*) {K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {n : ℕ} (α : K) (s : ZMod n) : TauCeti.LinearCode F (Fin n) :=
  cyclicCodeOfExponentSet F α (ZMod.cyclotomicCoset n (Fintype.card F) s)

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Definitional formula for `InformationTheory.Coding.minimalCyclicCode`. -/
theorem minimalCyclicCode_def {n : ℕ} (α : K) (s : ZMod n) :
    minimalCyclicCode F α s =
      cyclicCodeOfExponentSet F α (ZMod.cyclotomicCoset n (Fintype.card F) s) := (rfl)

/-- Every `minimalCyclicCode F α s` is a cyclic code when `α` is a primitive `n`-th root of unity.
-/
theorem isCyclicCode_minimalCyclicCode {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    (s : ZMod n) :
    TauCeti.IsCyclicCode (minimalCyclicCode F α s) :=
  isCyclicCode_cyclicCodeOfExponentSet hα _

/-- The `F`-dimension of `minimalCyclicCode F α s` equals `#(ZMod.cyclotomicCoset n q s)`. -/
theorem finrank_minimalCyclicCode {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    (s : ZMod n) :
    Module.finrank F (minimalCyclicCode F α s) =
      #(ZMod.cyclotomicCoset n (Fintype.card F) s) :=
  finrank_cyclicCodeOfExponentSet hα fun _ h ↦ ZMod.natCast_mul_mem_cyclotomicCoset h

/-- Minimal cyclic codes depend only on the cyclotomic coset when `α` is primitive. -/
theorem minimalCyclicCode_eq_of_mem {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {s t : ZMod n} (h : t ∈ ZMod.cyclotomicCoset n (Fintype.card F) s) :
    minimalCyclicCode F α t = minimalCyclicCode F α s := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  rw [minimalCyclicCode_def, minimalCyclicCode_def, ZMod.cyclotomicCoset_eq_of_mem hcop h]

/-- For a `q`-closed set `S`, `minimalCyclicCode F α s ≤ cyclicCodeOfExponentSet F α S` iff `s ∈ S`.
-/
theorem minimalCyclicCode_le_cyclicCodeOfExponentSet_iff {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ x ∈ S, (Fintype.card F : ZMod n) * x ∈ S) (s : ZMod n) :
    minimalCyclicCode F α s ≤ cyclicCodeOfExponentSet F α S ↔ s ∈ S := by
  rw [minimalCyclicCode_def,
    cyclicCodeOfExponentSet_le_iff hα (fun _ h ↦ ZMod.natCast_mul_mem_cyclotomicCoset h) hS]
  refine ⟨fun hsub ↦ hsub (ZMod.self_mem_cyclotomicCoset n (Fintype.card F) s),
    fun hs x hx ↦ ?_⟩
  rcases ZMod.mem_cyclotomicCoset.mp hx with ⟨k, rfl⟩
  clear hx
  revert hs
  induction k generalizing s with
  | zero => intro hs; simpa using hs
  | succ k ih =>
    intro hs
    have hmul : s * (Fintype.card F : ZMod n) ^ (k + 1) =
        ((Fintype.card F : ZMod n) * s) * (Fintype.card F : ZMod n) ^ k := by ring
    rw [hmul]
    exact ih _ (hS s hs)

private lemma coeff_mattsonSolomonPoly_mul_card_pow {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) (a : Fin n → F) (s : ZMod n) (j : ℕ) :
    (mattsonSolomonPoly (F := F) α a).coeff (s * (Fintype.card F : ZMod n) ^ j).val =
      ((mattsonSolomonPoly (F := F) α a).coeff s.val) ^ ((Fintype.card F) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : s * (Fintype.card F : ZMod n) ^ (j + 1) =
        (Fintype.card F : ZMod n) * (s * (Fintype.card F : ZMod n) ^ j) := by ring
    rw [hmul, coeff_mattsonSolomonPoly_mul_card hα, ih, ← pow_mul, ← pow_succ]

/-- **Trace characterization of minimal cyclic codes**: a word `a : Fin n → F` lies in
`minimalCyclicCode F α s` iff its Mattson–Solomon polynomial equals `minimalCyclicPoly q n s c` for
some `c : K` satisfying `c ^ (q ^ #C_s) = c`. -/
theorem mem_minimalCyclicCode_iff_trace {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    (s : ZMod n) (a : Fin n → F) :
    a ∈ minimalCyclicCode F α s ↔
      ∃ c : K, c ^ (Fintype.card F ^ #(ZMod.cyclotomicCoset n (Fintype.card F) s)) = c ∧
        mattsonSolomonPoly (F := F) α a = minimalCyclicPoly (Fintype.card F) n s c := by
  set q : ℕ := Fintype.card F
  have hcop : q.Coprime n := coprime_card_of_isPrimitiveRoot (F := F) hα
  set m : ℕ := #(ZMod.cyclotomicCoset n q s)
  constructor
  · intro ha
    rw [minimalCyclicCode_def, mem_cyclicCodeOfExponentSet_iff] at ha
    set c : K := (mattsonSolomonPoly (F := F) α a).coeff s.val
    have hc : c ^ (q ^ m) = c := by
      rw [← coeff_mattsonSolomonPoly_mul_card_pow hα a s m,
        natCast_pow_card_cyclotomicCoset_mul hcop s]
    refine ⟨c, hc, ?_⟩
    ext k
    by_cases hk : k < n
    · let z : ZMod n := (k : ZMod n)
      have hzk : z.val = k := ZMod.val_natCast_of_lt hk
      rw [← hzk]
      by_cases hmem : z ∈ ZMod.cyclotomicCoset n q s
      · have hmem_img : z ∈ (Finset.range m).image (fun j ↦ s * (q : ZMod n) ^ j) := by
          rwa [← cyclotomicCoset_eq_image_range_card hcop s]
        rcases Finset.mem_image.mp hmem_img with ⟨j, hj, hzeq⟩
        rw [Finset.mem_range] at hj
        rw [← hzeq, coeff_mattsonSolomonPoly_mul_card_pow hα a s j,
          coeff_minimalCyclicPoly_mul_pow hcop s c hj]
      · rw [ha z hmem, coeff_minimalCyclicPoly_of_notMem hmem]
    · have hge : n ≤ k := Nat.not_lt.mp hk
      rw [coeff_mattsonSolomonPoly_of_ge α a hge, coeff_minimalCyclicPoly_of_ge s c hge]
  · rintro ⟨c, _, hA⟩
    rw [minimalCyclicCode_def, mem_cyclicCodeOfExponentSet_iff]
    intro j hj
    rw [hA, coeff_minimalCyclicPoly_of_notMem hj]

/-- Membership in `minimalCyclicCode F α s` corresponds to choosing
`c ∈ IntermediateField.frobeniusPow F K #C_s`. -/
theorem mem_minimalCyclicCode_iff_frobeniusPow {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) (s : ZMod n) (a : Fin n → F) :
    a ∈ minimalCyclicCode F α s ↔
      ∃ c ∈ IntermediateField.frobeniusPow F K #(ZMod.cyclotomicCoset n (Fintype.card F) s),
        mattsonSolomonPoly (F := F) α a = minimalCyclicPoly (Fintype.card F) n s (c : K) := by
  rw [mem_minimalCyclicCode_iff_trace hα s a]
  simp only [IntermediateField.mem_frobeniusPow, ← Fintype.card_eq_nat_card]

/-- For any `c : K` satisfying `c ^ (q ^ #C_s) = c`, there is a unique codeword in
`minimalCyclicCode F α s` whose Mattson–Solomon polynomial is `minimalCyclicPoly q n s c`. -/
theorem existsUnique_mem_minimalCyclicCode_of_pow_eq {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) (s : ZMod n) {c : K}
    (hc : c ^ (Fintype.card F ^ #(ZMod.cyclotomicCoset n (Fintype.card F) s)) = c) :
    ∃! a : Fin n → F, a ∈ minimalCyclicCode F α s ∧
      mattsonSolomonPoly (F := F) α a = minimalCyclicPoly (Fintype.card F) n s c := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  have hdeg := degree_minimalCyclicPoly_lt (Fintype.card F) n s c
  have hconj := coeff_minimalCyclicPoly_conjugacy hcop hc
  obtain ⟨a, ha_ms, ha_uniq⟩ := existsUnique_codeword_of_conjugacy hα hdeg hconj
  refine ⟨a, ⟨(mem_minimalCyclicCode_iff_trace hα s a).mpr ⟨c, hc, ha_ms⟩, ha_ms⟩, ?_⟩
  rintro b ⟨_, hb_ms⟩
  exact ha_uniq b hb_ms

/-- The minimal cyclic code for `s = 0` is `TauCeti.repetitionCode F (Fin n)`. -/
theorem minimalCyclicCode_zero {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) :
    minimalCyclicCode F α (0 : ZMod n) = TauCeti.repetitionCode F (Fin n) := by
  ext a
  rw [TauCeti.mem_repetitionCode]
  constructor
  · intro ha
    rcases (mem_minimalCyclicCode_iff_trace hα 0 a).mp ha with ⟨c, _, hA⟩
    have hnK : (n : K) ≠ 0 := natCast_ne_zero_of_isPrimitiveRoot_right hα
    have hcard : #(ZMod.cyclotomicCoset n (Fintype.card F) 0) = 1 := by
      rw [ZMod.cyclotomicCoset_zero, Finset.card_singleton]
    have hC : minimalCyclicPoly (Fintype.card F) n 0 c = Polynomial.C c := by
      rw [minimalCyclicPoly_def, hcard]
      simp
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    refine ⟨a i₀, funext fun i ↦ ?_⟩
    have hi : (n : K) * algebraMap F K (a i) = c := by
      rw [← eval_pow_mattsonSolomonPoly hα a i, hA, hC, Polynomial.eval_C]
    have hi₀ : (n : K) * algebraMap F K (a i₀) = c := by
      rw [← eval_pow_mattsonSolomonPoly hα a i₀, hA, hC, Polynomial.eval_C]
    exact ((algebraMap F K).injective (mul_left_cancel₀ hnK (hi.trans hi₀.symm))).symm
  · rintro ⟨x, rfl⟩
    rw [minimalCyclicCode_def, mem_cyclicCodeOfExponentSet_iff]
    intro j hj
    rw [ZMod.cyclotomicCoset_zero, Finset.mem_singleton] at hj
    rw [coeff_mattsonSolomonPoly_zmod, TauCeti.aeval_codewordToPoly]
    have hsum : ∑ i : Fin n, (algebraMap F K) (Function.const (Fin n) x i) *
          ((α ^ j.val)⁻¹) ^ (i : ℕ) =
        (algebraMap F K) x * ∑ i : Fin n, ((α ^ j.val)⁻¹) ^ (i : ℕ) := by
      simp only [Function.const_apply]
      rw [Finset.mul_sum]
    rw [hsum]
    set w : K := (α ^ j.val)⁻¹
    have hw1 : w ≠ 1 := fun hw ↦ by
      have hw' : (α ^ j.val)⁻¹ = (α ^ (0 : ZMod n).val)⁻¹ := by
        simpa [w] using hw
      exact hj (ZMod.pow_val_injective hα (inv_injective hw'))
    have hwn : w ^ n = 1 := by
      dsimp [w]
      rw [inv_pow, ← pow_mul, mul_comm j.val n, pow_mul, hα.pow_eq_one, one_pow, inv_one]
    have hgeom := geom_sum_mul w n
    rw [hwn, sub_self] at hgeom
    have hfin : ∑ i : Fin n, w ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw1)
    rw [hfin, mul_zero]

omit [Fintype F] in
private lemma cyclicCodeOfExponentSet_inf (α : K) {n : ℕ} (S₁ S₂ : Finset (ZMod n)) :
    cyclicCodeOfExponentSet F α S₁ ⊓ cyclicCodeOfExponentSet F α S₂ =
      cyclicCodeOfExponentSet F α (S₁ ∩ S₂) := by
  ext a
  simp only [Submodule.mem_inf, mem_cyclicCodeOfExponentSet_iff, Finset.mem_inter, not_and_or]
  exact ⟨fun ⟨h1, h2⟩ j hj ↦ hj.elim (h1 j) (h2 j),
    fun h ↦ ⟨fun j hj ↦ h j (Or.inl hj), fun j hj ↦ h j (Or.inr hj)⟩⟩

omit [Fintype F] in
private lemma cyclicCodeOfExponentSet_empty {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) :
    cyclicCodeOfExponentSet F α (∅ : Finset (ZMod n)) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  apply mattsonSolomonPoly_injective hα
  rw [map_zero]
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k < n
  · have h0 := (mem_cyclicCodeOfExponentSet_iff.mp ha) (k : ZMod n) (Finset.notMem_empty _)
    rwa [ZMod.val_natCast_of_lt hk] at h0
  · exact coeff_mattsonSolomonPoly_of_ge α a (Nat.not_lt.mp hk)

/-- Every codeword in `cyclicCodeOfExponentSet F α S` (for `q`-closed `S`) decomposes as a sum of
its minimal cyclic trace components over `cosetReps n q S`. -/
theorem mattsonSolomonPoly_eq_sum_minimalCyclicPoly {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (Fintype.card F : ZMod n) * s ∈ S)
    {a : Fin n → F} (ha : a ∈ cyclicCodeOfExponentSet F α S) :
    mattsonSolomonPoly (F := F) α a =
      ∑ s ∈ cosetReps n (Fintype.card F) S,
        minimalCyclicPoly (Fintype.card F) n s ((mattsonSolomonPoly (F := F) α a).coeff s.val) := by
  set q : ℕ := Fintype.card F
  have hcop : q.Coprime n := coprime_card_of_isPrimitiveRoot (F := F) hα
  have hdisj := pairwiseDisjoint_cosetReps hcop S
  have hS_eq : cosetClosure n q S = S := cosetClosure_eq_self hS
  have hcover : (cosetReps n q S).biUnion (ZMod.cyclotomicCoset n q) = S := by
    rw [← cosetClosure_def, cosetClosure_cosetReps hcop S, hS_eq]
  ext k
  by_cases hk : k < n
  · let z : ZMod n := (k : ZMod n)
    have hzk : z.val = k := ZMod.val_natCast_of_lt hk
    rw [← hzk]
    change (mattsonSolomonPoly (F := F) α a).coeff z.val =
      (Polynomial.lcoeff K z.val) (∑ s ∈ cosetReps n q S,
        minimalCyclicPoly q n s ((mattsonSolomonPoly (F := F) α a).coeff s.val))
    rw [map_sum]
    by_cases hzS : z ∈ S
    · have hz_bi : z ∈ (cosetReps n q S).biUnion (ZMod.cyclotomicCoset n q) := by rwa [hcover]
      rcases Finset.mem_biUnion.mp hz_bi with ⟨r, hr_mem, hzr⟩
      rw [Finset.sum_eq_single r]
      · have hz_img : z ∈ (Finset.range #(ZMod.cyclotomicCoset n q r)).image
            (fun j ↦ r * (q : ZMod n) ^ j) := by
          rwa [← cyclotomicCoset_eq_image_range_card hcop r]
        rcases Finset.mem_image.mp hz_img with ⟨j, hj, hzeq⟩
        rw [Finset.mem_range] at hj
        simp only [Polynomial.lcoeff_apply]
        rw [← hzeq, coeff_minimalCyclicPoly_mul_pow hcop r _ hj,
          coeff_mattsonSolomonPoly_mul_card_pow hα a r j]
      · intro s hs hne
        simp only [Polynomial.lcoeff_apply]
        have hdisj_sr := hdisj hs hr_mem hne
        have hnot : z ∉ ZMod.cyclotomicCoset n q s := Finset.disjoint_right.mp hdisj_sr hzr
        exact coeff_minimalCyclicPoly_of_notMem hnot _
      · intro hnot; exact absurd hr_mem hnot
    · rw [mem_cyclicCodeOfExponentSet_iff.mp ha z hzS]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      simp only [Polynomial.lcoeff_apply]
      have hnot : z ∉ ZMod.cyclotomicCoset n q r := fun hmem ↦
        hzS (hcover ▸ Finset.mem_biUnion.mpr ⟨r, hr, hmem⟩)
      exact coeff_minimalCyclicPoly_of_notMem hnot _
  · have hge : n ≤ k := Nat.not_lt.mp hk
    rw [coeff_mattsonSolomonPoly_of_ge α a hge]
    symm
    change (Polynomial.lcoeff K k) (∑ s ∈ cosetReps n q S,
      minimalCyclicPoly q n s ((mattsonSolomonPoly (F := F) α a).coeff s.val)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun r _ ↦ coeff_minimalCyclicPoly_of_ge r _ hge

/-- For any `S : Finset (ZMod n)`, `cyclicCodeOfExponentSet F α (cosetClosure n q S)` is the
supremum of the minimal cyclic codes indexed by `cosetReps n q S`. -/
theorem cyclicCodeOfExponentSet_cosetClosure_eq_iSup {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) :
    cyclicCodeOfExponentSet F α (cosetClosure n (Fintype.card F) S) =
      ⨆ s ∈ cosetReps n (Fintype.card F) S, minimalCyclicCode F α s := by
  classical
  set q : ℕ := Fintype.card F
  have hcop : q.Coprime n := coprime_card_of_isPrimitiveRoot (F := F) hα
  have hcl : ∀ x ∈ cosetClosure n q S, (q : ZMod n) * x ∈ cosetClosure n q S :=
    fun _ hx ↦ natCast_mul_mem_cosetClosure q hx
  refine le_antisymm ?_ ?_
  · intro a ha
    have hsum := mattsonSolomonPoly_eq_sum_minimalCyclicPoly hα hcl ha
    let hpow : ∀ r : ZMod n,
        ((mattsonSolomonPoly (F := F) α a).coeff r.val) ^
          (q ^ #(ZMod.cyclotomicCoset n q r)) =
          (mattsonSolomonPoly (F := F) α a).coeff r.val := fun r ↦ by
      rw [← coeff_mattsonSolomonPoly_mul_card_pow hα a r #(ZMod.cyclotomicCoset n q r),
        natCast_pow_card_cyclotomicCoset_mul hcop r]
    let f : ZMod n → (Fin n → F) := fun r ↦
      (existsUnique_mem_minimalCyclicCode_of_pow_eq hα r (hpow r)).choose
    have hf_mem : ∀ r : ZMod n, f r ∈ minimalCyclicCode F α r := fun r ↦
      (existsUnique_mem_minimalCyclicCode_of_pow_eq hα r (hpow r)).choose_spec.1.1
    have hf_ms : ∀ r : ZMod n, mattsonSolomonPoly (F := F) α (f r) =
        minimalCyclicPoly q n r ((mattsonSolomonPoly (F := F) α a).coeff r.val) := fun r ↦
      (existsUnique_mem_minimalCyclicCode_of_pow_eq hα r (hpow r)).choose_spec.1.2
    have ha_sum : a = ∑ r ∈ cosetReps n q S, f r := by
      apply mattsonSolomonPoly_injective hα
      rw [hsum, cosetReps_cosetClosure hcop S, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ (hf_ms r).symm
    rw [ha_sum]
    refine Submodule.sum_mem _ fun r hr ↦ ?_
    exact Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr (hf_mem r))
  · refine iSup₂_le fun r hr ↦ ?_
    rw [minimalCyclicCode_le_cyclicCodeOfExponentSet_iff hα hcl r]
    exact cosetReps_subset_cosetClosure n q S hr

/-- A cyclic code with `q`-closed exponent set `S` is the supremum of the minimal cyclic codes
indexed by `cosetReps n q S`. -/
theorem cyclicCodeOfExponentSet_eq_iSup_minimalCyclicCode {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (Fintype.card F : ZMod n) * s ∈ S) :
    cyclicCodeOfExponentSet F α S =
      ⨆ s ∈ cosetReps n (Fintype.card F) S, minimalCyclicCode F α s := by
  conv_lhs => rw [← cosetClosure_eq_self hS]
  exact cyclicCodeOfExponentSet_cosetClosure_eq_iSup hα S

/-- The minimal cyclic codes indexed by `cosetReps n (Fintype.card F) S` are independent. -/
theorem iSupIndep_minimalCyclicCode {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    (S : Finset (ZMod n)) :
    iSupIndep (fun s : cosetReps n (Fintype.card F) S ↦ minimalCyclicCode F α s.val) := by
  set q : ℕ := Fintype.card F
  have hcop : q.Coprime n := coprime_card_of_isPrimitiveRoot (F := F) hα
  have hdisj := pairwiseDisjoint_cosetReps hcop S
  rw [iSupIndep_iff_supIndep]
  intro t
  rw [Finset.supIndep_iff_disjoint_erase]
  intro s _
  rw [disjoint_iff]
  have hsup_le : Finset.sup (t.erase s) (fun r : cosetReps n q S ↦ minimalCyclicCode F α r.val) ≤
      cyclicCodeOfExponentSet F α (cosetClosure n q ((cosetReps n q S).erase s.val)) := by
    refine Finset.sup_le fun r hr ↦ ?_
    have hr_ne : r ≠ s := Finset.ne_of_mem_erase hr
    have hr_mem : r.val ∈ (cosetReps n q S).erase s.val :=
      Finset.mem_erase.mpr ⟨fun heq ↦ hr_ne (Subtype.ext heq), r.property⟩
    have hcl : ∀ x ∈ cosetClosure n q ((cosetReps n q S).erase s.val),
        (q : ZMod n) * x ∈ cosetClosure n q ((cosetReps n q S).erase s.val) :=
      fun _ hx ↦ natCast_mul_mem_cosetClosure q hx
    rw [minimalCyclicCode_le_cyclicCodeOfExponentSet_iff hα hcl r.val]
    exact subset_cosetClosure n q _ hr_mem
  have hinter_empty : ZMod.cyclotomicCoset n q s.val ∩
      cosetClosure n q ((cosetReps n q S).erase s.val) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter, mem_cosetClosure_iff] at hx
    rcases hx with ⟨hxs, r, hr_er, hxr⟩
    rw [Finset.mem_erase] at hr_er
    rcases hr_er with ⟨hne, hr_reps⟩
    have hdisj_sr := hdisj s.property hr_reps hne.symm
    exact Finset.disjoint_left.mp hdisj_sr hxs hxr
  have hinf_le : minimalCyclicCode F α s.val ⊓
      Finset.sup (t.erase s) (fun r : cosetReps n q S ↦ minimalCyclicCode F α r.val) ≤ ⊥ := by
    refine le_trans (inf_le_inf_left _ hsup_le) ?_
    rw [minimalCyclicCode_def, cyclicCodeOfExponentSet_inf, hinter_empty,
      cyclicCodeOfExponentSet_empty hα]
  exact eq_bot_iff.mpr hinf_le

omit [Fintype F] in
private lemma isInternal_comap_of_iSupIndep {M ι : Type*} [AddCommGroup M] [Module F M]
    [DecidableEq ι] (P : Submodule F M) (A : ι → Submodule F M)
    (hi : iSupIndep A) (hle : ∀ i, A i ≤ P) (hsup : P = ⨆ i, A i) :
    DirectSum.IsInternal (fun i ↦ (A i).comap P.subtype) := by
  have hi' : iSupIndep (fun i ↦ (A i).comap P.subtype) := by
    rw [iSupIndep_def] at hi ⊢
    intro i
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hle_sup : (⨆ j, ⨆ (_ : j ≠ i), (A j).comap P.subtype) ≤
        (⨆ j, ⨆ (_ : j ≠ i), A j).comap P.subtype :=
      iSup₂_le fun j hj ↦ Submodule.comap_mono (le_iSup_of_le j (le_iSup (fun _ : j ≠ i ↦ A j) hj))
    have hx1' : (x : M) ∈ A i := Submodule.mem_comap.mp hx1
    have hx2' : (x : M) ∈ ⨆ j, ⨆ (_ : j ≠ i), A j := Submodule.mem_comap.mp (hle_sup hx2)
    exact Submodule.coe_eq_zero.mp (Submodule.disjoint_def.mp (hi i) (x : M) hx1' hx2')
  have hsup' : (⨆ i, (A i).comap P.subtype) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxM : (x : M) ∈ ⨆ i, A i := hsup ▸ x.property
    have hmem_map : (x : M) ∈ (⨆ i, (A i).comap P.subtype).map P.subtype := by
      rw [Submodule.map_iSup]
      have hmap : ∀ i, ((A i).comap P.subtype).map P.subtype = A i := fun i ↦ by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle i)]
      simpa [hmap] using hxM
    rcases Submodule.mem_map.mp hmem_map with ⟨y, hy, hyx⟩
    have hxy : x = y := P.injective_subtype hyx.symm
    exact hxy ▸ hy
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi' hsup'

/-- Internal direct-sum decomposition `C = ⨁_{s ∈ cr(S)} M_s` for any `q`-closed `S`. -/
theorem isInternal_minimalCyclicCode {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {S : Finset (ZMod n)} (hS : ∀ s ∈ S, (Fintype.card F : ZMod n) * s ∈ S) :
    DirectSum.IsInternal (fun s : cosetReps n (Fintype.card F) S ↦
      (minimalCyclicCode F α s.val).comap (cyclicCodeOfExponentSet F α S).subtype) := by
  refine isInternal_comap_of_iSupIndep (cyclicCodeOfExponentSet F α S)
    (fun s : cosetReps n (Fintype.card F) S ↦ minimalCyclicCode F α s.val)
    (iSupIndep_minimalCyclicCode hα S) (fun s ↦ ?_) ?_
  · exact (minimalCyclicCode_le_cyclicCodeOfExponentSet_iff hα hS s.val).mpr
      (cosetReps_subset_of_closed hS s.property)
  · rw [cyclicCodeOfExponentSet_eq_iSup_minimalCyclicCode hα hS, iSup_subtype']

/-- The parity extension of a cyclic code equals the supremum of the parity extensions of its
minimal cyclic components. -/
theorem parityExtension_cyclicCodeOfExponentSet_eq_iSup {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (Fintype.card F : ZMod n) * s ∈ S) :
    TauCeti.parityExtension (cyclicCodeOfExponentSet F α S) =
      ⨆ s ∈ cosetReps n (Fintype.card F) S,
        TauCeti.parityExtension (minimalCyclicCode F α s) := by
  rw [TauCeti.parityExtension_def, cyclicCodeOfExponentSet_eq_iSup_minimalCyclicCode hα hS]
  simp_rw [Submodule.map_iSup, ← TauCeti.parityExtension_def]

/-- The parity extensions of minimal cyclic codes indexed by `cosetReps n q S` are independent. -/
theorem iSupIndep_parityExtension_minimalCyclicCode {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) :
    iSupIndep (fun s : cosetReps n (Fintype.card F) S ↦
      TauCeti.parityExtension (minimalCyclicCode F α s.val)) := by
  simpa only [TauCeti.parityExtension_def] using
    LinearMap.iSupIndep_map (TauCeti.parityExtend (F := F) (ι := Fin n))
      TauCeti.parityExtend_injective (iSupIndep_minimalCyclicCode hα S)

/-- Internal direct-sum decomposition of the parity extension
`parityExtension C = ⨁_{s ∈ cr(S)} parityExtension M_s`. -/
theorem isInternal_parityExtension_minimalCyclicCode {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (Fintype.card F : ZMod n) * s ∈ S) :
    DirectSum.IsInternal (fun s : cosetReps n (Fintype.card F) S ↦
      (TauCeti.parityExtension (minimalCyclicCode F α s.val)).comap
        (TauCeti.parityExtension (cyclicCodeOfExponentSet F α S)).subtype) := by
  refine isInternal_comap_of_iSupIndep (TauCeti.parityExtension (cyclicCodeOfExponentSet F α S))
    (fun s : cosetReps n (Fintype.card F) S ↦
      TauCeti.parityExtension (minimalCyclicCode F α s.val))
    (iSupIndep_parityExtension_minimalCyclicCode hα S) (fun s ↦ ?_) ?_
  · rw [TauCeti.parityExtension_le_parityExtension_iff,
      minimalCyclicCode_le_cyclicCodeOfExponentSet_iff hα hS s.val]
    exact cosetReps_subset_of_closed hS s.property
  · rw [parityExtension_cyclicCodeOfExponentSet_eq_iSup hα hS, iSup_subtype']

end MinimalCyclicCodes

/-! ### 5. Concrete non-vacuity witness on `ZMod 2` in `GaloisField 2 2` -/

section ConcreteWitness

/-- Over `ZMod 2` at length `3` inside `GaloisField 2 2`, `cosetReps 3 2 Finset.univ = {0, 1}`,
`M_0 = TauCeti.repetitionCode (ZMod 2) (Fin 3)` (dimension `1`), `M_1` has dimension `2`, and
their parity extensions give an internal direct-sum decomposition of `singleParityCheckCode`. -/
theorem minimalCyclicCode_witness_zmod_two_three :
    cosetReps 3 (Fintype.card (ZMod 2)) (Finset.univ : Finset (ZMod 3)) = {0, 1} ∧
      ∃ α : GaloisField 2 2, IsPrimitiveRoot α 3 ∧
        minimalCyclicCode (ZMod 2) α (0 : ZMod 3) = TauCeti.repetitionCode (ZMod 2) (Fin 3) ∧
        Module.finrank (ZMod 2) (minimalCyclicCode (ZMod 2) α (0 : ZMod 3)) = 1 ∧
        Module.finrank (ZMod 2) (minimalCyclicCode (ZMod 2) α (1 : ZMod 3)) = 2 ∧
        DirectSum.IsInternal (fun s : cosetReps 3 (Fintype.card (ZMod 2))
            (Finset.univ : Finset (ZMod 3)) ↦
          (TauCeti.parityExtension (minimalCyclicCode (ZMod 2) α s.val)).comap
            (TauCeti.parityExtension
              (cyclicCodeOfExponentSet (ZMod 2) α Finset.univ)).subtype) := by
  have hreps : cosetReps 3 (Fintype.card (ZMod 2)) (Finset.univ : Finset (ZMod 3)) = {0, 1} := by
    have hC1 : ZMod.cyclotomicCoset 3 2 1 = {1, 2} := by
      rw [ZMod.cyclotomicCoset_def]; decide
    have hc1 : cosetRep 3 2 1 = 1 := by
      have hm := cosetRep_mem 3 2 1
      rw [hC1, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact h
      · exfalso
        have hle := val_cosetRep_le 2 (ZMod.self_mem_cyclotomicCoset 3 2 1)
        rw [h] at hle
        revert hle
        decide
    have hc2 : cosetRep 3 2 2 = 1 :=
      (cosetRep_eq_of_mem (by decide) (ZMod.mem_cyclotomicCoset.mpr ⟨1, by decide⟩)).trans hc1
    rw [ZMod.card, cosetReps_def]
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨s, rfl⟩
      have hs : s = 0 ∨ s = 1 ∨ s = 2 := by revert s; decide
      rcases hs with rfl | rfl | rfl
      · exact Or.inl (cosetRep_zero 3 2)
      · exact Or.inr hc1
      · exact Or.inr hc2
    · rintro (rfl | rfl)
      · exact ⟨0, cosetRep_zero 3 2⟩
      · exact ⟨1, hc1⟩
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2)ˣ = 3 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
    norm_num
  have hnt : Nontrivial (GaloisField 2 2)ˣ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ := exists_ne (1 : (GaloisField 2 2)ˣ)
  have hord : orderOf u = 3 := by
    have hdvd : orderOf u ∣ 3 := hcard ▸ orderOf_dvd_card
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hu
    · exact h3
  have hord_coe : orderOf (u : GaloisField 2 2) = 3 := (orderOf_units (y := u)).trans hord
  have hα : IsPrimitiveRoot (u : GaloisField 2 2) 3 := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨by rw [← hord_coe, pow_orderOf_eq_one],
      fun l hl ↦ hord_coe ▸ orderOf_dvd_of_pow_eq_one hl⟩
  refine ⟨hreps, (u : GaloisField 2 2), hα, minimalCyclicCode_zero hα, ?_, ?_, ?_⟩
  · rw [finrank_minimalCyclicCode hα 0, ZMod.card, ZMod.cyclotomicCoset_zero, Finset.card_singleton]
  · rw [finrank_minimalCyclicCode hα 1, ZMod.card, ZMod.cyclotomicCoset_def]
    decide
  · have hS : ∀ s ∈ (Finset.univ : Finset (ZMod 3)),
        (Fintype.card (ZMod 2) : ZMod 3) * s ∈ (Finset.univ : Finset (ZMod 3)) :=
      fun _ _ ↦ Finset.mem_univ _
    exact isInternal_parityExtension_minimalCyclicCode hα hS

end ConcreteWitness

end InformationTheory.Coding
