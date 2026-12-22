module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Overpartition.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Generating Series and Infinite Products for Overpartitions

Formal power series generating functions, Cauchy-convolution factorizations, infinite product
expansions in `PowerSeries.WithPiTopology`, Euler pentagonal relations, equinumerosity of
`\mathrm{pod}(n)` and `P_2(n)`, and `2`-dissection bridges for overpartitions and parity-restricted
partitions over arbitrary commutative semirings and rings.

## Main declarations

- `Nat.Partition.distinctsSeries`, `Nat.Partition.oddsSeries`, `Nat.Partition.oddDistinctsSeries`,
  `Nat.Partition.overpartitionSeries`, `Nat.Partition.oddOverpartitionSeries`,
  `Nat.Partition.podSeries`, `Nat.Partition.pedSeries`, `Nat.Partition.notTwoModFourSeries`,
  `Nat.Partition.distinctBipartitionSeries`: canonical ordinary generating series in `R⟦X⟧`.
- `Nat.Partition.oddsSeries_eq_distinctsSeries`,
  `Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries`,
  `Nat.Partition.oddOverpartitionSeries_eq_oddDistinctsSeries_mul_oddsSeries`,
  `Nat.Partition.oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries`,
  `Nat.Partition.podSeries_eq_oddDistinctsSeries_mul_expand_partitionSeries`,
  `Nat.Partition.pedSeries_eq_oddsSeries_mul_expand_distinctsSeries`,
  `Nat.Partition.distinctBipartitionSeries_eq_distinctsSeries_sq`: Cauchy-convolution identities.
- `Nat.Partition.hasProd_distinctsSeries`, `Nat.Partition.hasProd_oddDistinctsSeries`,
  `Nat.Partition.hasProd_oddsSeries`, `Nat.Partition.hasProd_overpartitionSeries`,
  `Nat.Partition.hasProd_oddOverpartitionSeries`, `Nat.Partition.hasProd_podSeries`,
  `Nat.Partition.hasProd_pedSeries`, `Nat.Partition.hasProd_notTwoModFourSeries`,
  `Nat.Partition.distinctBipartitionSeries_eq_tprod`: infinite product representations.
- `Nat.Partition.distinctsSeries_mul_pentagonalSeries`,
  `Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq`,
  `Nat.Partition.oddOverpartitionSeries_mul_pentagonalSeries`,
  `Nat.Partition.podSeries_mul_expand_two_pentagonalSeries`,
  `Nat.Partition.pedSeries_mul_pentagonalSeries`,
  `Nat.Partition.notTwoModFourCount_eq_podCount`, `Nat.Partition.notTwoModFourSeries_eq_podSeries`,
  `Nat.Partition.oddOverpartitionSeries_mul_expand_two_distinctsSeries`,
  `Nat.Partition.oddOverpartitionSeries_eq_expand_two_overpartitionSeries_mul`:
  pentagonal relations, equinumerosity `P_2(n) = \mathrm{pod}(n)`, and generating-series bridges.

## References

* Hartosh Singh Bal, Gaurav Bhatnagar, *Stanley--Elder--Fine theorems for colored partitions*,
  arXiv:2102.03486 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PowerSeries (X expand rescale pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Nat.Partition

/-! ### Private Helpers -/

private theorem card_eq_one_zero (s : Finset (Nat.Partition 0)) (h : default ∈ s) : s.card = 1 := by
  rw [show s = {default} by ext p; simp [Subsingleton.elim p default, h], Finset.card_singleton]

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d; rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem hasProd_comp_of_injective {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℕ → M} {a : M} (h : HasProd f a) {e : ℕ → ℕ} (he : Function.Injective e)
    (hf : ∀ i, i ∉ Set.range e → f i = 1) : HasProd (fun n ↦ f (e n)) a :=
  (he.hasProd_iff hf).mpr h

private theorem even_succ_of_notMem_range_two_mul {i : ℕ}
    (hi : i ∉ Set.range (fun n : ℕ ↦ 2 * n)) : Even (i + 1) := by
  have hnot : ¬ Even i := fun ⟨k, hk⟩ ↦ hi ⟨k, by dsimp; omega⟩
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot; exact ⟨k + 1, by ring⟩

private theorem hasProd_odd_reindex {M : Type*} [CommMonoid M] [TopologicalSpace M]
    (t : ℕ → M) {a : M}
    (h : HasProd (fun i : ℕ ↦ if ¬ Even (i + 1) then t (i + 1) else 1) a) :
    HasProd (fun n : ℕ ↦ t (2 * n + 1)) a := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun x y hxy ↦ by dsimp at hxy; omega
  refine (hasProd_comp_of_injective h hinj fun i hi ↦ ?_).congr_fun fun n ↦ ?_
  · have hev := even_succ_of_notMem_range_two_mul hi; simp [hev]
  · have hodd : ¬ Even (2 * n + 1) := by simp
    simp [hodd]

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private theorem ringInverse_eq_inv_of_mul_eq_one {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = b⁻¹ := by
  have h0 : b.constantCoeff ≠ 0 := fun hc ↦ by
    have h1 := congrArg PowerSeries.constantCoeff h; simp [hc] at h1
  rw [eq_ringInverse_of_mul_eq_one (R := K) h]
  calc a = a * (b * b⁻¹) := by rw [PowerSeries.mul_inv_cancel b h0, mul_one]
    _ = (a * b) * b⁻¹ := (mul_assoc a b _).symm
    _ = b⁻¹ := by rw [h, one_mul]

/-! ### Canonical Generating Series -/

section GeneratingSeries

/-- Ordinary generating series `∑_{n ≥ 0} #(distincts n) X^n ∈ R⟦X⟧` of distinct partitions. -/
noncomputable def distinctsSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((distincts n).card : R)

lemma distinctsSeries_def (R : Type*) [Semiring R] :
    distinctsSeries R = PowerSeries.mk fun n ↦ ((distincts n).card : R) := rfl

@[simp, grind =] lemma coeff_distinctsSeries (R : Type*) [Semiring R] (n : ℕ) :
    (distinctsSeries R).coeff n = ((distincts n).card : R) := PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_distinctsSeries (R : Type*) [Semiring R] :
    (distinctsSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_distinctsSeries,
    card_eq_one_zero _ (by simp [distincts]), Nat.cast_one]

@[simp] lemma map_distinctsSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (distinctsSeries R) = distinctsSeries S := PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} #(odds n) X^n ∈ R⟦X⟧` of odd-part partitions. -/
noncomputable def oddsSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((odds n).card : R)

lemma oddsSeries_def (R : Type*) [Semiring R] :
    oddsSeries R = PowerSeries.mk fun n ↦ ((odds n).card : R) := rfl

@[simp, grind =] lemma coeff_oddsSeries (R : Type*) [Semiring R] (n : ℕ) :
    (oddsSeries R).coeff n = ((odds n).card : R) := PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_oddsSeries (R : Type*) [Semiring R] :
    (oddsSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oddsSeries,
    card_eq_one_zero _ (by simp [odds, restricted]), Nat.cast_one]

@[simp] lemma map_oddsSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (oddsSeries R) = oddsSeries S := PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} #(oddDistincts n) X^n ∈ R⟦X⟧` of odd-distinct
partitions. -/
noncomputable def oddDistinctsSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((oddDistincts n).card : R)

lemma oddDistinctsSeries_def (R : Type*) [Semiring R] :
    oddDistinctsSeries R = PowerSeries.mk fun n ↦ ((oddDistincts n).card : R) := rfl

@[simp, grind =] lemma coeff_oddDistinctsSeries (R : Type*) [Semiring R] (n : ℕ) :
    (oddDistinctsSeries R).coeff n = ((oddDistincts n).card : R) := PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_oddDistinctsSeries (R : Type*) [Semiring R] :
    (oddDistinctsSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oddDistinctsSeries,
    card_eq_one_zero _ (by simp [oddDistincts, odds, restricted, distincts]), Nat.cast_one]

@[simp] lemma map_oddDistinctsSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (oddDistinctsSeries R) = oddDistinctsSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} overpartitionCount n X^n ∈ R⟦X⟧` of overpartitions. -/
noncomputable def overpartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (overpartitionCount n : R)

lemma overpartitionSeries_def (R : Type*) [Semiring R] :
    overpartitionSeries R = PowerSeries.mk fun n ↦ (overpartitionCount n : R) := rfl

@[simp, grind =] lemma coeff_overpartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (overpartitionSeries R).coeff n = (overpartitionCount n : R) := PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_overpartitionSeries (R : Type*) [Semiring R] :
    (overpartitionSeries R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] lemma map_overpartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (overpartitionSeries R) = overpartitionSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} oddOverpartitionCount n X^n ∈ R⟦X⟧` of odd
overpartitions. -/
noncomputable def oddOverpartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddOverpartitionCount n : R)

lemma oddOverpartitionSeries_def (R : Type*) [Semiring R] :
    oddOverpartitionSeries R = PowerSeries.mk fun n ↦ (oddOverpartitionCount n : R) := rfl

@[simp, grind =] lemma coeff_oddOverpartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (oddOverpartitionSeries R).coeff n = (oddOverpartitionCount n : R) := PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_oddOverpartitionSeries (R : Type*) [Semiring R] :
    (oddOverpartitionSeries R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] lemma map_oddOverpartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (oddOverpartitionSeries R) = oddOverpartitionSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} podCount n X^n ∈ R⟦X⟧` of partitions with odd parts
distinct. -/
noncomputable def podSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (podCount n : R)

lemma podSeries_def (R : Type*) [Semiring R] :
    podSeries R = PowerSeries.mk fun n ↦ (podCount n : R) := rfl

@[simp, grind =] lemma coeff_podSeries (R : Type*) [Semiring R] (n : ℕ) :
    (podSeries R).coeff n = (podCount n : R) := PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_podSeries (R : Type*) [Semiring R] :
    (podSeries R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] lemma map_podSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (podSeries R) = podSeries S := PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} pedCount n X^n ∈ R⟦X⟧` of partitions with even parts
distinct. -/
noncomputable def pedSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (pedCount n : R)

lemma pedSeries_def (R : Type*) [Semiring R] :
    pedSeries R = PowerSeries.mk fun n ↦ (pedCount n : R) := rfl

@[simp, grind =] lemma coeff_pedSeries (R : Type*) [Semiring R] (n : ℕ) :
    (pedSeries R).coeff n = (pedCount n : R) := PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_pedSeries (R : Type*) [Semiring R] :
    (pedSeries R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] lemma map_pedSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (pedSeries R) = pedSeries S := PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} notTwoModFourCount n X^n ∈ R⟦X⟧` of partitions with
parts `≢ 2 (mod 4)`. -/
noncomputable def notTwoModFourSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (notTwoModFourCount n : R)

lemma notTwoModFourSeries_def (R : Type*) [Semiring R] :
    notTwoModFourSeries R = PowerSeries.mk fun n ↦ (notTwoModFourCount n : R) := rfl

@[simp, grind =] lemma coeff_notTwoModFourSeries (R : Type*) [Semiring R] (n : ℕ) :
    (notTwoModFourSeries R).coeff n = (notTwoModFourCount n : R) := PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_notTwoModFourSeries (R : Type*) [Semiring R] :
    (notTwoModFourSeries R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] lemma map_notTwoModFourSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (notTwoModFourSeries R) = notTwoModFourSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} distinctBipartitionCount n X^n ∈ R⟦X⟧` of distinct
bipartitions. -/
noncomputable def distinctBipartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (distinctBipartitionCount n : R)

lemma distinctBipartitionSeries_def (R : Type*) [Semiring R] :
    distinctBipartitionSeries R = PowerSeries.mk fun n ↦ (distinctBipartitionCount n : R) := rfl

@[simp, grind =] lemma coeff_distinctBipartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (distinctBipartitionSeries R).coeff n = (distinctBipartitionCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_distinctBipartitionSeries (R : Type*) [Semiring R] :
    (distinctBipartitionSeries R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] lemma map_distinctBipartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (distinctBipartitionSeries R) = distinctBipartitionSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-! ### Euler Identity and Cauchy-Convolution Factorizations -/

/-- **Euler's partition theorem in generating-series form**: `oddsSeries R = distinctsSeries R`. -/
theorem oddsSeries_eq_distinctsSeries (R : Type*) [Semiring R] :
    oddsSeries R = distinctsSeries R := by ext n; simp [card_odds_eq_card_distincts]

/-- Cauchy-convolution factorization `overpartitionSeries R = distinctsSeries R * partitionSeries R`
over any semiring `R`. -/
theorem overpartitionSeries_eq_distinctsSeries_mul_partitionSeries (R : Type*) [Semiring R] :
    overpartitionSeries R = distinctsSeries R * partitionSeries R := by
  ext n; rw [coeff_overpartitionSeries, PowerSeries.coeff_mul,
    overpartitionCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Nat.cast_mul, coeff_distinctsSeries, coeff_partitionSeries]

/-- Cauchy-convolution identity `oddOverpartitionSeries R = oddDistinctsSeries R * oddsSeries R`. -/
theorem oddOverpartitionSeries_eq_oddDistinctsSeries_mul_oddsSeries (R : Type*) [Semiring R] :
    oddOverpartitionSeries R = oddDistinctsSeries R * oddsSeries R := by
  ext n; rw [coeff_oddOverpartitionSeries, PowerSeries.coeff_mul,
    oddOverpartitionCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Nat.cast_mul, coeff_oddDistinctsSeries, coeff_oddsSeries]

/-- Euler-twisted identity `oddOverpartitionSeries R = oddDistinctsSeries R * distinctsSeries R`. -/
theorem oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries (R : Type*) [Semiring R] :
    oddOverpartitionSeries R = oddDistinctsSeries R * distinctsSeries R := by
  rw [oddOverpartitionSeries_eq_oddDistinctsSeries_mul_oddsSeries, oddsSeries_eq_distinctsSeries]

/-- Cauchy-convolution identity `distinctBipartitionSeries R = distinctsSeries R ^ 2`. -/
theorem distinctBipartitionSeries_eq_distinctsSeries_sq (R : Type*) [Semiring R] :
    distinctBipartitionSeries R = distinctsSeries R ^ 2 := by
  ext n; rw [coeff_distinctBipartitionSeries, sq, PowerSeries.coeff_mul,
    distinctBipartitionCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Nat.cast_mul, coeff_distinctsSeries, coeff_distinctsSeries]

end GeneratingSeries

section ExpandConvolutions
variable (R : Type*) [CommRing R]

private theorem coeff_expand_two_eq_ite {n : ℕ} (f : R⟦X⟧) (c : ℕ → ℕ)
    (hf : ∀ m, f.coeff m = (c m : R)) :
    ((if Even n then c (n / 2) else 0 : ℕ) : R) = (expand 2 (NeZero.ne 2) f).coeff n := by
  rw [PowerSeries.coeff_expand 2 (NeZero.ne 2) f]; split_ifs with h1 h2 h2
  · exact (hf (n / 2)).symm
  · exact absurd (even_iff_two_dvd.mp h1) h2
  · exact absurd (even_iff_two_dvd.mpr h2) h1
  · exact Nat.cast_zero

/-- Parity-splitting factorization
`podSeries R = oddDistinctsSeries R * expand 2 (NeZero.ne 2) (partitionSeries R)`. -/
theorem podSeries_eq_oddDistinctsSeries_mul_expand_partitionSeries :
    podSeries R = oddDistinctsSeries R * expand 2 (NeZero.ne 2) (partitionSeries R) := by
  ext n; rw [coeff_podSeries, PowerSeries.coeff_mul, podCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Nat.cast_mul, coeff_oddDistinctsSeries,
      coeff_expand_two_eq_ite R (partitionSeries R) _ (coeff_partitionSeries R)]

/-- Parity-splitting factorization
`pedSeries R = oddsSeries R * expand 2 (NeZero.ne 2) (distinctsSeries R)`. -/
theorem pedSeries_eq_oddsSeries_mul_expand_distinctsSeries :
    pedSeries R = oddsSeries R * expand 2 (NeZero.ne 2) (distinctsSeries R) := by
  ext n; rw [coeff_pedSeries, PowerSeries.coeff_mul, pedCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Nat.cast_mul, coeff_oddsSeries,
      coeff_expand_two_eq_ite R (distinctsSeries R) _ (coeff_distinctsSeries R)]

end ExpandConvolutions

/-! ### Infinite Products Over Commutative Semirings -/

section InfiniteProductsSemiring

private theorem mem_oddDistincts_iff_forall_toFinset {n : ℕ} {p : Nat.Partition n} :
    p ∈ oddDistincts n ↔ ∀ i ∈ p.parts.toFinset, Odd i ∧ p.parts.count i = 1 := by
  simp only [oddDistincts, Finset.mem_inter, odds, restricted, distincts, Finset.mem_filter,
    Finset.mem_univ, true_and, Multiset.mem_toFinset, Multiset.nodup_iff_count_le_one,
    Nat.not_even_iff_odd]
  refine ⟨fun ⟨ho, hd⟩ i hi ↦ ⟨ho i hi, ?_⟩, fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i ↦ ?_⟩⟩
  · have hge := Multiset.one_le_count_iff_mem.mpr hi; have hle := hd i; omega
  · by_cases hi : i ∈ p.parts
    · exact (h i hi).2.le
    · exact (Multiset.count_eq_zero_of_notMem hi).le.trans (Nat.zero_le 1)

/-- Infinite product `∏_{n ≥ 0} (1 + X^{n + 1}) = distinctsSeries R` in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_distinctsSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ (1 + X ^ (n + 1) : R⟦X⟧)) (distinctsSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hp : HasProd (fun n : ℕ ↦ (1 + X ^ (n + 1) : R⟦X⟧)) (distinctsSeries R) := by
    convert hasProd_powerSeriesMk_card_countRestricted R Nat.two_pos using 1
    · ext1 i; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
    · ext n; simp [countRestricted_two]
  exact eventually_coeff_of_hasProd_discrete hp d

/-- Equality form `distinctsSeries R = ∏' n, (1 + X^{n + 1})` over a Hausdorff semiring `R`. -/
theorem distinctsSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    distinctsSeries R = ∏' n : ℕ, (1 + X ^ (n + 1)) :=
  (hasProd_distinctsSeries R).tprod_eq.symm

/-- Infinite product `∏_{n ≥ 0} (1 + X^{2n + 1}) = oddDistinctsSeries R` in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_oddDistinctsSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ (1 + X ^ (2 * n + 1) : R⟦X⟧)) (oddDistinctsSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun i c ↦ if Odd i ∧ c = 1 then 1 else 0
  have hgf : HasProd (fun i : ℕ ↦ if ¬ Even (i + 1) then (1 + X ^ (i + 1) : R⟦X⟧) else 1)
      (oddDistinctsSeries R) := by
    convert hasProd_genFun w using 1
    · ext1 i; by_cases hi : Odd (i + 1)
      · rw [ite_eq_left (Nat.not_even_iff_odd.mpr hi),
          tsum_eq_single 0 fun j hj ↦ by simp [w, hj]]
        simp [w, hi]
      · rw [ite_eq_right (mt Nat.not_even_iff_odd.mp hi)]
        simp [w, hi]
    · ext n; rw [coeff_oddDistinctsSeries, coeff_genFun]
      simp_rw [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, w,
        Finset.prod_boole, ← mem_oddDistincts_iff_forall_toFinset]; simp
  exact eventually_coeff_of_hasProd_discrete
    (hasProd_odd_reindex (fun m ↦ (1 + X ^ m : R⟦X⟧)) hgf) d

/-- Equality form `oddDistinctsSeries R = ∏' n, (1 + X^{2n + 1})` over a Hausdorff semiring `R`. -/
theorem oddDistinctsSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    oddDistinctsSeries R = ∏' n : ℕ, (1 + X ^ (2 * n + 1)) :=
  (hasProd_oddDistinctsSeries R).tprod_eq.symm

/-- Infinite product `∏_{n ≥ 0} (1 + X^{n + 1})^2 = distinctBipartitionSeries R`. -/
theorem hasProd_distinctBipartitionSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ (1 + X ^ (n + 1) : R⟦X⟧) ^ 2) (distinctBipartitionSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_distinctsSeries R).mul (hasProd_distinctsSeries R)
  rw [← sq, ← distinctBipartitionSeries_eq_distinctsSeries_sq] at hmul
  simpa only [sq] using eventually_coeff_of_hasProd_discrete hmul d

/-- Equality form `distinctBipartitionSeries R = (∏' n, (1 + X^{n + 1}))^2`. -/
theorem distinctBipartitionSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] :
    distinctBipartitionSeries R = (∏' n : ℕ, (1 + X ^ (n + 1))) ^ 2 := by
  rw [distinctBipartitionSeries_eq_distinctsSeries_sq, distinctsSeries_eq_tprod]

end InfiniteProductsSemiring

/-! ### Pentagonal Relations, Equinumerosity, and Bridges Over Commutative Rings -/

section CommRingRelations

private theorem rescale_neg_one_one_add_X_pow_odd {R : Type*} [CommRing R] (n : ℕ) :
    rescale (-1 : R) (1 + X ^ (2 * n + 1) : R⟦X⟧) = 1 - X ^ (2 * n + 1) := by
  ext m; rw [PowerSeries.coeff_rescale, map_add, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow]
  rcases eq_or_ne m (2 * n + 1) with rfl | hm
  · simp [Odd.neg_one_pow ⟨n, rfl⟩]
  · by_cases hm0 : m = 0 <;> simp [hm, hm0]

/-- Infinite product `∏_{n ≥ 0} (1 - X^{2n + 1}) = rescale (-1) (oddDistinctsSeries R)`. -/
theorem hasProd_one_sub_X_pow_odd (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ (1 - X ^ (2 * n + 1) : R⟦X⟧)) (rescale (-1) (oddDistinctsSeries R)) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hr := PowerSeries.hasProd_rescale (hasProd_oddDistinctsSeries R) (-1 : R)
  simp_rw [rescale_neg_one_one_add_X_pow_odd] at hr
  exact eventually_coeff_of_hasProd_discrete hr d

private theorem hasProd_one_sub_X_pow_mul_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    (m : ℕ) (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 - X ^ (m * (n + 1)) : R⟦X⟧)) (expand m hm (pentagonalSeries R)) :=
  (PowerSeries.hasProd_expand_comp
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) m hm).congr_fun fun _ ↦ by
      simp [← pow_mul]

private theorem tsum_X_pow_eq_ringInverse {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {m : ℕ} (hm : m ≠ 0) :
    (∑' j : ℕ, (X : R⟦X⟧) ^ (m * j)) = Ring.inverse (1 - X ^ m : R⟦X⟧) := by
  symm; refine eq_ringInverse_of_mul_eq_one (R := R) ?_; simp_rw [pow_mul]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp [hm])

private theorem hasProd_oddsSeries_discrete (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧)) (oddsSeries R) := by
  have hr : HasProd (fun i : ℕ ↦ if ¬ Even (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (oddsSeries R) := by
    simpa only [odds, oddsSeries_def] using hasProd_powerSeriesMk_card_restricted R (¬ Even ·)
  exact (hasProd_odd_reindex (fun m ↦ ∑' j : ℕ, (X : R⟦X⟧) ^ (m * j)) hr).congr_fun fun n ↦
    (tsum_X_pow_eq_ringInverse (by omega)).symm

private theorem hasProd_partitionSeries_discrete (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 - X ^ (n + 1) : R⟦X⟧)) (partitionSeries R) :=
  (hasProd_partitionSeries R).congr_fun fun n ↦
    (tsum_X_pow_eq_ringInverse (Nat.succ_ne_zero n)).symm

/-- Infinite product `∏_{n ≥ 0} (1 - X^{4n + 2}) = notTwoModFourSeries R * pentagonalSeries R`. -/
theorem hasProd_notTwoModFourSeries_mul_pentagonalSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ (1 - X ^ (4 * n + 2) : R⟦X⟧))
      (notTwoModFourSeries R * pentagonalSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hr : HasProd (fun i : ℕ ↦
      if (i + 1) % 4 ≠ 2 then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (notTwoModFourSeries R) := by
    convert hasProd_powerSeriesMk_card_restricted R (fun a ↦ a % 4 ≠ 2) using 1
    ext n; rw [coeff_notTwoModFourSeries, PowerSeries.coeff_mk, notTwoModFourCount_def,
      notTwoModFour_def]
  have hmul := hr.mul (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have hterm : (fun i : ℕ ↦
      (if (i + 1) % 4 ≠ 2 then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) * (1 - X ^ (i + 1))) =
      fun i : ℕ ↦ if (i + 1) % 4 = 2 then (1 - X ^ (i + 1) : R⟦X⟧) else 1 := by
    ext1 i; by_cases hmod : (i + 1) % 4 = 2
    · simp [hmod]
    · simp only [ne_eq, hmod, not_false_eq_true, ↓reduceIte]; simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [hterm] at hmul
  have hinj : Function.Injective (fun n : ℕ ↦ 4 * n + 1) := fun a b h ↦ by dsimp at h; omega
  have hcomp : HasProd (fun n : ℕ ↦ (1 - X ^ (4 * n + 2) : R⟦X⟧))
      (notTwoModFourSeries R * pentagonalSeries R) :=
    (hasProd_comp_of_injective hmul hinj fun i hi ↦ by
      have hne : (i + 1) % 4 ≠ 2 := fun h2 ↦ hi ⟨(i + 1) / 4, by dsimp; omega⟩
      simp [hne]).congr_fun fun n ↦ by
      have hmod : (4 * n + 1 + 1) % 4 = 2 := by omega
      rw [ite_eq_left hmod]
  exact eventually_coeff_of_hasProd_discrete hcomp d

/-- Parity factorization
`distinctsSeries R = oddDistinctsSeries R * expand 2 (NeZero.ne 2) (distinctsSeries R)`. -/
theorem distinctsSeries_eq_oddDistinctsSeries_mul_expand (R : Type*) [CommRing R] :
    distinctsSeries R = oddDistinctsSeries R * expand 2 (NeZero.ne 2) (distinctsSeries R) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have ho : HasProd (fun k : ℕ ↦ (1 + X ^ (2 * k + 1 + 1) : R⟦X⟧))
      (expand 2 (NeZero.ne 2) (distinctsSeries R)) :=
    (PowerSeries.hasProd_expand_comp (hasProd_distinctsSeries R) 2 (NeZero.ne 2)).congr_fun
      fun k ↦ by simp [← pow_mul, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
  exact (hasProd_distinctsSeries R).unique ((hasProd_oddDistinctsSeries R).even_mul_odd ho)

/-- Denominator-free Euler relation
`distinctsSeries R * pentagonalSeries R = expand 2 (NeZero.ne 2) (pentagonalSeries R)`. -/
theorem distinctsSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    distinctsSeries R * pentagonalSeries R = expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_distinctsSeries R).mul (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  refine hmul.unique ((hasProd_one_sub_X_pow_mul_succ (R := R) 2 (NeZero.ne 2)).congr_fun fun n ↦
    by rw [show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add]; ring)

/-- Denominator-free relation `overpartitionSeries R * pentagonalSeries R = distinctsSeries R`. -/
theorem overpartitionSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    overpartitionSeries R * pentagonalSeries R = distinctsSeries R := by
  rw [overpartitionSeries_eq_distinctsSeries_mul_partitionSeries, mul_assoc,
    partitionSeries_mul_pentagonalSeries, mul_one]

/-- Denominator-free relation
`overpartitionSeries R * pentagonalSeries R ^ 2 = expand 2 (NeZero.ne 2) (pentagonalSeries R)`. -/
theorem overpartitionSeries_mul_pentagonalSeries_sq (R : Type*) [CommRing R] :
    overpartitionSeries R * pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  rw [sq, ← mul_assoc, overpartitionSeries_mul_pentagonalSeries,
    distinctsSeries_mul_pentagonalSeries]

private theorem oddsSeries_mul_rescale_neg_one_oddDistinctsSeries (R : Type*) [CommRing R] :
    oddsSeries R * rescale (-1) (oddDistinctsSeries R) = 1 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_oddsSeries_discrete R).mul (hasProd_one_sub_X_pow_odd R)
  refine hmul.unique (hasProd_one.congr_fun fun n ↦ ?_)
  exact Ring.inverse_mul_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))

/-- Signed pentagonal factorization
`oddDistinctsSeries R * expand 2 (pentagonalSeries R) = rescale (-1) (pentagonalSeries R)`. -/
theorem oddDistinctsSeries_mul_expand_two_pentagonalSeries (R : Type*) [CommRing R] :
    oddDistinctsSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      rescale (-1) (pentagonalSeries R) := by
  have hpent : pentagonalSeries R =
      rescale (-1) (oddDistinctsSeries R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
    let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
    have ho : HasProd (fun k : ℕ ↦ (1 - X ^ (2 * k + 1 + 1) : R⟦X⟧))
        (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
      (hasProd_one_sub_X_pow_mul_succ 2 (NeZero.ne 2)).congr_fun fun k ↦ by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    exact (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).unique
      ((hasProd_one_sub_X_pow_odd R).even_mul_odd ho)
  have hres := congrArg (rescale (-1 : R)) hpent
  rw [map_mul, PowerSeries.rescale_rescale, neg_one_mul, neg_neg, PowerSeries.rescale_one,
    RingHom.id_apply, PowerSeries.rescale_expand, neg_one_sq, PowerSeries.rescale_one,
    RingHom.id_apply] at hres
  exact hres.symm

/-- Denominator-free pentagonal relation expressing `oddOverpartitionSeries R * pentagonalSeries R`
as `oddDistinctsSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)`. -/
theorem oddOverpartitionSeries_mul_pentagonalSeries_eq_oddDistinctsSeries_mul_expand
    (R : Type*) [CommRing R] :
    oddOverpartitionSeries R * pentagonalSeries R =
      oddDistinctsSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  rw [oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries, mul_assoc,
    distinctsSeries_mul_pentagonalSeries]

/-- Denominator-free pentagonal relation
`oddOverpartitionSeries R * pentagonalSeries R = rescale (-1) (pentagonalSeries R)`. -/
theorem oddOverpartitionSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    oddOverpartitionSeries R * pentagonalSeries R = rescale (-1) (pentagonalSeries R) := by
  rw [oddOverpartitionSeries_mul_pentagonalSeries_eq_oddDistinctsSeries_mul_expand,
    oddDistinctsSeries_mul_expand_two_pentagonalSeries]

/-- Denominator-free relation
`podSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) = oddDistinctsSeries R`. -/
theorem podSeries_mul_expand_two_pentagonalSeries (R : Type*) [CommRing R] :
    podSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) = oddDistinctsSeries R := by
  rw [podSeries_eq_oddDistinctsSeries_mul_expand_partitionSeries, mul_assoc, ← map_mul,
    partitionSeries_mul_pentagonalSeries, map_one, mul_one]

/-- Denominator-free relation
`pedSeries R * pentagonalSeries R = expand 4 (NeZero.ne 4) (pentagonalSeries R)`. -/
theorem pedSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    pedSeries R * pentagonalSeries R = expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  rw [pedSeries_eq_oddsSeries_mul_expand_distinctsSeries, oddsSeries_eq_distinctsSeries,
    mul_right_comm, distinctsSeries_mul_pentagonalSeries, mul_comm, ← map_mul,
    distinctsSeries_mul_pentagonalSeries, ← PowerSeries.expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2)]

/-- **Equinumerosity of `P_2(n)` and `\mathrm{pod}(n)`**: `notTwoModFourCount n = podCount n`. -/
theorem notTwoModFourCount_eq_podCount (n : ℕ) : notTwoModFourCount n = podCount n := by
  suffices hseries : notTwoModFourSeries ℤ = podSeries ℤ by
    simpa only [coeff_notTwoModFourSeries, coeff_podSeries, Nat.cast_inj] using
      congrArg (PowerSeries.coeff n) hseries
  let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h42 : notTwoModFourSeries ℤ * pentagonalSeries ℤ =
      oddDistinctsSeries ℤ * rescale (-1) (oddDistinctsSeries ℤ) :=
    (hasProd_notTwoModFourSeries_mul_pentagonalSeries ℤ).unique
      (((hasProd_oddDistinctsSeries ℤ).mul (hasProd_one_sub_X_pow_odd ℤ)).congr_fun fun k ↦ by
        rw [show 4 * k + 2 = (2 * k + 1) + (2 * k + 1) by omega, pow_add]; ring)
  have heq : notTwoModFourSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) =
      podSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) := by
    calc notTwoModFourSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)
        = (notTwoModFourSeries ℤ * pentagonalSeries ℤ) * distinctsSeries ℤ := by
            rw [← distinctsSeries_mul_pentagonalSeries]; ring
      _ = oddDistinctsSeries ℤ * (oddsSeries ℤ * rescale (-1) (oddDistinctsSeries ℤ)) := by
            rw [h42, ← oddsSeries_eq_distinctsSeries]; ring
      _ = podSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) := by
            rw [oddsSeries_mul_rescale_neg_one_oddDistinctsSeries, mul_one,
              podSeries_mul_expand_two_pentagonalSeries]
  have hexp : expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
      expand 2 (NeZero.ne 2) (partitionSeries ℤ) = 1 := by
    rw [← map_mul, pentagonalSeries_mul_partitionSeries, map_one]
  calc notTwoModFourSeries ℤ
      = (notTwoModFourSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) *
          expand 2 (NeZero.ne 2) (partitionSeries ℤ) := by rw [mul_assoc, hexp, mul_one]
    _ = podSeries ℤ := by rw [heq, mul_assoc, hexp, mul_one]

/-- Generating-series equality `notTwoModFourSeries R = podSeries R` over any semiring `R`. -/
theorem notTwoModFourSeries_eq_podSeries (R : Type*) [Semiring R] :
    notTwoModFourSeries R = podSeries R := by ext n; simp [notTwoModFourCount_eq_podCount]

/-! ### Generating-Function Bridges for `oddOverpartitionSeries` -/

/-- Generating-series bridge relating `oddOverpartitionSeries R * expand 2 (distinctsSeries R)` to
`distinctBipartitionSeries R`. -/
theorem oddOverpartitionSeries_mul_expand_two_distinctsSeries (R : Type*) [CommRing R] :
    oddOverpartitionSeries R * expand 2 (NeZero.ne 2) (distinctsSeries R) =
      distinctBipartitionSeries R := by
  calc oddOverpartitionSeries R * expand 2 (NeZero.ne 2) (distinctsSeries R)
      = distinctsSeries R * (oddDistinctsSeries R * expand 2 (NeZero.ne 2) (distinctsSeries R)) :=
          by rw [oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries]; ring
    _ = distinctBipartitionSeries R := by
          rw [← distinctsSeries_eq_oddDistinctsSeries_mul_expand, ← sq,
            distinctBipartitionSeries_eq_distinctsSeries_sq]

/-- Generating-series bridge expressing `oddOverpartitionSeries R` as
`overpartitionSeries R * (oddDistinctsSeries R * pentagonalSeries R)`. -/
theorem oddOverpartitionSeries_eq_overpartition_mul_oddDistincts_mul_pentagonal
    (R : Type*) [CommRing R] :
    oddOverpartitionSeries R =
      overpartitionSeries R * (oddDistinctsSeries R * pentagonalSeries R) := by
  calc oddOverpartitionSeries R
      = oddDistinctsSeries R * distinctsSeries R * (partitionSeries R * pentagonalSeries R) := by
          rw [oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries,
            partitionSeries_mul_pentagonalSeries, mul_one]
    _ = (distinctsSeries R * partitionSeries R) * (oddDistinctsSeries R * pentagonalSeries R) := by
          ring
    _ = overpartitionSeries R * (oddDistinctsSeries R * pentagonalSeries R) := by
          rw [overpartitionSeries_eq_distinctsSeries_mul_partitionSeries]

/-- Generating-series bridge expressing `oddOverpartitionSeries R` as
`podSeries R * (expand 2 (NeZero.ne 2) (pentagonalSeries R) * distinctsSeries R)`. -/
theorem oddOverpartitionSeries_eq_pod_mul_expand_two_pentagonal_mul_distincts
    (R : Type*) [CommRing R] :
    oddOverpartitionSeries R =
      podSeries R * (expand 2 (NeZero.ne 2) (pentagonalSeries R) * distinctsSeries R) := by
  rw [← mul_assoc, podSeries_mul_expand_two_pentagonalSeries,
    oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries]

/-- **Hemanthkumar–Chandankumar `2`-dissection bridge**: `oddOverpartitionSeries R` factors as
`expand 2 (overpartitionSeries R) * (oddDistinctsSeries R ^ 2 * expand 2 (pentagonalSeries R))`. -/
theorem oddOverpartitionSeries_eq_expand_two_overpartitionSeries_mul (R : Type*) [CommRing R] :
    oddOverpartitionSeries R =
      expand 2 (NeZero.ne 2) (overpartitionSeries R) *
        (oddDistinctsSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
  have hexp : expand 2 (NeZero.ne 2) (partitionSeries R) *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) = 1 := by
    rw [← map_mul, partitionSeries_mul_pentagonalSeries, map_one]
  calc oddOverpartitionSeries R
      = oddDistinctsSeries R *
          (oddDistinctsSeries R * expand 2 (NeZero.ne 2) (distinctsSeries R)) * 1 := by
          rw [← distinctsSeries_eq_oddDistinctsSeries_mul_expand,
            oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries, mul_one]
    _ = (expand 2 (NeZero.ne 2) (distinctsSeries R) * expand 2 (NeZero.ne 2) (partitionSeries R)) *
          (oddDistinctsSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
          rw [← hexp]; ring
    _ = expand 2 (NeZero.ne 2) (overpartitionSeries R) *
          (oddDistinctsSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
          rw [overpartitionSeries_eq_distinctsSeries_mul_partitionSeries, map_mul]

/-- Generating-series bridge relating `oddOverpartitionSeries R * (oddDistinctsSeries R * E(X))`
to `oddDistinctsSeries R ^ 2 * expand 2 (pentagonalSeries R)`. -/
theorem oddOverpartitionSeries_mul_oddDistincts_mul_pentagonal (R : Type*)
    [CommRing R] :
    oddOverpartitionSeries R * (oddDistinctsSeries R * pentagonalSeries R) =
      oddDistinctsSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  calc oddOverpartitionSeries R * (oddDistinctsSeries R * pentagonalSeries R)
      = (oddOverpartitionSeries R * pentagonalSeries R) * oddDistinctsSeries R := by ring
    _ = oddDistinctsSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
          rw [oddOverpartitionSeries_mul_pentagonalSeries_eq_oddDistinctsSeries_mul_expand]; ring

/-- Generating-series bridge expressing `oddOverpartitionSeries R` as
`partitionSeries R * rescale (-1) (pentagonalSeries R)`. -/
theorem oddOverpartitionSeries_eq_partition_mul_rescale_pentagonal (R : Type*) [CommRing R] :
    oddOverpartitionSeries R = partitionSeries R * rescale (-1) (pentagonalSeries R) := by
  rw [← oddOverpartitionSeries_mul_pentagonalSeries, mul_comm (partitionSeries R), mul_assoc,
    pentagonalSeries_mul_partitionSeries, mul_one]

/-- Generating-series bridge expressing `distinctBipartitionSeries R` as
`partitionSeries R * (expand 2 (pentagonalSeries R) * distinctsSeries R)`. -/
theorem distinctBipartitionSeries_eq_partition_mul_expand_pentagonal_mul (R : Type*) [CommRing R] :
    distinctBipartitionSeries R =
      partitionSeries R * (expand 2 (NeZero.ne 2) (pentagonalSeries R) * distinctsSeries R) := by
  rw [← distinctsSeries_mul_pentagonalSeries, distinctBipartitionSeries_eq_distinctsSeries_sq, sq]
  calc distinctsSeries R * distinctsSeries R
      = (partitionSeries R * pentagonalSeries R) * (distinctsSeries R * distinctsSeries R) := by
          rw [partitionSeries_mul_pentagonalSeries, one_mul]
    _ = partitionSeries R * (distinctsSeries R * pentagonalSeries R * distinctsSeries R) := by ring

/-- Generating-series bridge relating `oddOverpartitionSeries R * expand 2 (pentagonalSeries R)`
to `oddDistinctsSeries R ^ 2 * expand 4 (pentagonalSeries R)`. -/
theorem oddOverpartitionSeries_mul_expand_two_pentagonalSeries (R : Type*) [CommRing R] :
    oddOverpartitionSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      oddDistinctsSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  have h4 : expand 2 (NeZero.ne 2) (distinctsSeries R) *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
    rw [← map_mul, distinctsSeries_mul_pentagonalSeries,
      ← PowerSeries.expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2)]
  calc oddOverpartitionSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = oddDistinctsSeries R ^ 2 * (expand 2 (NeZero.ne 2) (distinctsSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
          rw [oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries]
          nth_rw 1 [distinctsSeries_eq_oddDistinctsSeries_mul_expand]; ring
    _ = oddDistinctsSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) := by rw [h4]

/-- Factorization relating `oddDistinctsSeries R * expand 4 (pentagonalSeries R)` to
`distinctsSeries R * expand 2 (pentagonalSeries R)`. -/
theorem oddDistinctsSeries_mul_expand_four_pentagonalSeries (R : Type*) [CommRing R] :
    oddDistinctsSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      distinctsSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  have h4 : expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (distinctsSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
    rw [← map_mul, distinctsSeries_mul_pentagonalSeries,
      ← PowerSeries.expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2)]
  rw [h4, ← mul_assoc, ← distinctsSeries_eq_oddDistinctsSeries_mul_expand]

/-- Non-vacuity witness in `ℤ⟦X⟧`: `overpartitionSeries ℤ ≠ oddOverpartitionSeries ℤ`. -/
theorem overpartitionSeries_ne_oddOverpartitionSeries_int :
    overpartitionSeries ℤ ≠ oddOverpartitionSeries ℤ := fun h ↦ by
  have hc := congrArg (PowerSeries.coeff 2) h
  rw [coeff_overpartitionSeries, coeff_oddOverpartitionSeries, overpartitionCount_two,
    oddOverpartitionCount_two] at hc
  omega

end CommRingRelations

/-! ### Infinite Product Representations Over Commutative Rings and Fields -/

section InfiniteProductsCommRing
variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- Infinite product `∏_{n ≥ 0} (1 - X^{2n + 1})^{-1} = oddsSeries R` in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_oddsSeries :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧)) (oddsSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete (hasProd_oddsSeries_discrete R) d

/-- Infinite product `∏_{n ≥ 0} (1 + X^{n + 1}) (1 - X^{n + 1})^{-1} = overpartitionSeries R`. -/
theorem hasProd_overpartitionSeries :
    HasProd (fun n : ℕ ↦ (1 + X ^ (n + 1)) * Ring.inverse (1 - X ^ (n + 1) : R⟦X⟧))
      (overpartitionSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_distinctsSeries R).mul (hasProd_partitionSeries_discrete R)
  rw [← overpartitionSeries_eq_distinctsSeries_mul_partitionSeries] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

/-- Infinite product `∏_{n ≥ 0} (1 + X^{2n + 1}) (1 - X^{2n + 1})^{-1} = oddOverpartitionSeries R`
in `PowerSeries.WithPiTopology`. -/
theorem hasProd_oddOverpartitionSeries :
    HasProd (fun n : ℕ ↦ (1 + X ^ (2 * n + 1)) * Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧))
      (oddOverpartitionSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_oddDistinctsSeries R).mul (hasProd_oddsSeries_discrete R)
  rw [← oddOverpartitionSeries_eq_oddDistinctsSeries_mul_oddsSeries] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

/-- Infinite product `∏_{n ≥ 0} (1 + X^{2n + 1}) (1 - X^{2(n + 1)})^{-1} = podSeries R`. -/
theorem hasProd_podSeries :
    HasProd (fun n : ℕ ↦ (1 + X ^ (2 * n + 1)) * Ring.inverse (1 - X ^ (2 * (n + 1)) : R⟦X⟧))
      (podSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hexp : HasProd (fun n : ℕ ↦ Ring.inverse (1 - X ^ (2 * (n + 1)) : R⟦X⟧))
      (expand 2 (NeZero.ne 2) (partitionSeries R)) := by
    refine (PowerSeries.hasProd_expand_comp (hasProd_partitionSeries_discrete R)
      2 (NeZero.ne 2)).congr_fun fun n ↦ eq_ringInverse_of_mul_eq_one (R := R) ?_
    have hu : IsUnit (1 - X ^ (n + 1) : R⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have h1 : expand 2 (NeZero.ne 2)
        (Ring.inverse (1 - X ^ (n + 1) : R⟦X⟧) * (1 - X ^ (n + 1))) = 1 := by
      rw [Ring.inverse_mul_cancel _ hu, map_one]
    simpa only [map_mul, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul] using h1
  have hmul := (hasProd_oddDistinctsSeries R).mul hexp
  rw [← podSeries_eq_oddDistinctsSeries_mul_expand_partitionSeries] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

/-- Infinite product `∏_{n ≥ 0} (1 - X^{4(n + 1)}) (1 - X^{n + 1})^{-1} = pedSeries R`. -/
theorem hasProd_pedSeries :
    HasProd (fun n : ℕ ↦ (1 - X ^ (4 * (n + 1))) * Ring.inverse (1 - X ^ (n + 1) : R⟦X⟧))
      (pedSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_one_sub_X_pow_mul_succ (R := R) 4 (NeZero.ne 4)).mul
    (hasProd_partitionSeries_discrete R)
  rw [← pedSeries_mul_pentagonalSeries, mul_assoc, pentagonalSeries_mul_partitionSeries,
    mul_one] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

/-- Infinite product `∏_{n ≥ 0} (1 - X^{4n + 2}) (1 - X^{n + 1})^{-1} = notTwoModFourSeries R`. -/
theorem hasProd_notTwoModFourSeries :
    HasProd (fun n : ℕ ↦ (1 - X ^ (4 * n + 2)) * Ring.inverse (1 - X ^ (n + 1) : R⟦X⟧))
      (notTwoModFourSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_notTwoModFourSeries_mul_pentagonalSeries R).mul
    (hasProd_partitionSeries_discrete R)
  rw [mul_assoc, pentagonalSeries_mul_partitionSeries, mul_one] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

end InfiniteProductsCommRing

section TProdCommRing
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Reciprocity `oddsSeries R * (∏' n, (1 - X^{2n + 1})) = 1` over a Hausdorff ring `R`. -/
theorem oddsSeries_mul_tprod_one_sub_odd :
    oddsSeries R * (∏' n : ℕ, (1 - X ^ (2 * n + 1))) = 1 := by
  rw [(hasProd_one_sub_X_pow_odd R).tprod_eq]
  exact oddsSeries_mul_rescale_neg_one_oddDistinctsSeries R

/-- Equality form `oddsSeries R = ∏' n, Ring.inverse (1 - X^{2n + 1})`. -/
theorem oddsSeries_eq_tprod :
    oddsSeries R = ∏' n : ℕ, Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) :=
  (hasProd_oddsSeries R).tprod_eq.symm

/-- Denominator-free odd product relation
`oddOverpartitionSeries R * (∏' n, (1 - X^{2n + 1})) = oddDistinctsSeries R`. -/
theorem oddOverpartitionSeries_mul_tprod_one_sub_odd :
    oddOverpartitionSeries R * (∏' n : ℕ, (1 - X ^ (2 * n + 1))) = oddDistinctsSeries R := by
  rw [oddOverpartitionSeries_eq_oddDistinctsSeries_mul_oddsSeries, mul_assoc,
    oddsSeries_mul_tprod_one_sub_odd, mul_one]

/-- Denominator-free odd-plus-`4`-expanded product relation for `oddOverpartitionSeries R`. -/
theorem oddOverpartitionSeries_mul_tprod_one_sub_odd_mul_expand_four :
    oddOverpartitionSeries R *
        ((∏' n : ℕ, (1 - X ^ (2 * n + 1))) * expand 4 (NeZero.ne 4) (pentagonalSeries R)) =
      oddDistinctsSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  rw [← mul_assoc, oddOverpartitionSeries_mul_tprod_one_sub_odd]

/-- Denominator-free product relation
`notTwoModFourSeries R * pentagonalSeries R = ∏' n, (1 - X^{4n + 2})`. -/
theorem notTwoModFourSeries_mul_pentagonalSeries :
    notTwoModFourSeries R * pentagonalSeries R = ∏' n : ℕ, (1 - X ^ (4 * n + 2)) :=
  (hasProd_notTwoModFourSeries_mul_pentagonalSeries R).tprod_eq.symm

/-- Quotient infinite product representation of `overpartitionSeries R`. -/
theorem overpartitionSeries_eq_tprod :
    overpartitionSeries R =
      (∏' n : ℕ, (1 + X ^ (n + 1))) * Ring.inverse (∏' n : ℕ, (1 - X ^ (n + 1))) := by
  rw [overpartitionSeries_eq_distinctsSeries_mul_partitionSeries, distinctsSeries_eq_tprod,
    PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    eq_ringInverse_of_mul_eq_one (partitionSeries_mul_pentagonalSeries R)]

/-- Lebesgue quotient infinite product representation of `oddOverpartitionSeries R`. -/
theorem oddOverpartitionSeries_eq_tprod :
    oddOverpartitionSeries R =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1))) * Ring.inverse (∏' n : ℕ, (1 - X ^ (2 * n + 1))) := by
  rw [oddOverpartitionSeries_eq_oddDistinctsSeries_mul_oddsSeries, oddDistinctsSeries_eq_tprod,
    eq_ringInverse_of_mul_eq_one (oddsSeries_mul_tprod_one_sub_odd R)]

/-- Quotient infinite product representation of `podSeries R`. -/
theorem podSeries_eq_tprod :
    podSeries R =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1))) * Ring.inverse (∏' n : ℕ, (1 - X ^ (2 * (n + 1)))) := by
  have hexp : expand 2 (NeZero.ne 2) (partitionSeries R) *
      (∏' n : ℕ, (1 - X ^ (2 * (n + 1)) : R⟦X⟧)) = 1 := by
    rw [(hasProd_one_sub_X_pow_mul_succ (R := R) 2 (NeZero.ne 2)).tprod_eq, ← map_mul,
      partitionSeries_mul_pentagonalSeries, map_one]
  rw [podSeries_eq_oddDistinctsSeries_mul_expand_partitionSeries, oddDistinctsSeries_eq_tprod,
    eq_ringInverse_of_mul_eq_one hexp]

/-- Quotient infinite product representation of `pedSeries R`. -/
theorem pedSeries_eq_tprod :
    pedSeries R =
      (∏' n : ℕ, (1 - X ^ (4 * (n + 1)))) * Ring.inverse (∏' n : ℕ, (1 - X ^ (n + 1))) := by
  rw [(hasProd_one_sub_X_pow_mul_succ (R := R) 4 (NeZero.ne 4)).tprod_eq,
    PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    eq_ringInverse_of_mul_eq_one (partitionSeries_mul_pentagonalSeries R),
    ← pedSeries_mul_pentagonalSeries, mul_assoc, pentagonalSeries_mul_partitionSeries, mul_one]

/-- Quotient infinite product representation of `notTwoModFourSeries R`. -/
theorem notTwoModFourSeries_eq_tprod :
    notTwoModFourSeries R =
      (∏' n : ℕ, (1 - X ^ (4 * n + 2))) * Ring.inverse (∏' n : ℕ, (1 - X ^ (n + 1))) := by
  rw [← notTwoModFourSeries_mul_pentagonalSeries, PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    eq_ringInverse_of_mul_eq_one (partitionSeries_mul_pentagonalSeries R), mul_assoc,
    pentagonalSeries_mul_partitionSeries, mul_one]

end TProdCommRing

section FieldSpecializations
variable (K : Type*) [Field K] [TopologicalSpace K]

/-- Over a topological field `K`, `∏_{n ≥ 0} (1 - X^{2n + 1})⁻¹ = oddsSeries K`. -/
theorem hasProd_oddsSeries_inv :
    HasProd (fun n : ℕ ↦ (1 - X ^ (2 * n + 1) : K⟦X⟧)⁻¹) (oddsSeries K) :=
  (hasProd_oddsSeries K).congr_fun fun n ↦ (ringInverse_eq_inv_of_mul_eq_one
    (PowerSeries.inv_mul_cancel (1 - X ^ (2 * n + 1) : K⟦X⟧) (by simp))).symm

variable [T2Space K]

private theorem inv_tprod_one_sub_X_pow_eq :
    Ring.inverse (∏' n : ℕ, (1 - X ^ (n + 1) : K⟦X⟧)) = (∏' n : ℕ, (1 - X ^ (n + 1) : K⟦X⟧))⁻¹ :=
  ringInverse_eq_inv_of_mul_eq_one (a := partitionSeries K) <| by
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
    exact partitionSeries_mul_pentagonalSeries K

/-- Over a Hausdorff field `K`, `overpartitionSeries K` as a quotient of `tprod`s. -/
theorem overpartitionSeries_eq_tprod_inv :
    overpartitionSeries K =
      (∏' n : ℕ, (1 + X ^ (n + 1))) * (∏' n : ℕ, (1 - X ^ (n + 1)))⁻¹ := by
  rw [overpartitionSeries_eq_tprod, inv_tprod_one_sub_X_pow_eq]

/-- Over a Hausdorff field `K`, `oddOverpartitionSeries K` as a quotient of `tprod`s. -/
theorem oddOverpartitionSeries_eq_tprod_inv :
    oddOverpartitionSeries K =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1))) * (∏' n : ℕ, (1 - X ^ (2 * n + 1)))⁻¹ := by
  rw [oddOverpartitionSeries_eq_tprod,
    ringInverse_eq_inv_of_mul_eq_one (oddsSeries_mul_tprod_one_sub_odd K)]

/-- Over a Hausdorff field `K`, `podSeries K` as a quotient of `tprod`s. -/
theorem podSeries_eq_tprod_inv :
    podSeries K =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1))) * (∏' n : ℕ, (1 - X ^ (2 * (n + 1))))⁻¹ := by
  rw [podSeries_eq_tprod]; congr 1
  refine ringInverse_eq_inv_of_mul_eq_one (a := expand 2 (NeZero.ne 2) (partitionSeries K)) ?_
  rw [(hasProd_one_sub_X_pow_mul_succ (R := K) 2 (NeZero.ne 2)).tprod_eq, ← map_mul,
    partitionSeries_mul_pentagonalSeries, map_one]

/-- Over a Hausdorff field `K`, `pedSeries K` as a quotient of `tprod`s. -/
theorem pedSeries_eq_tprod_inv :
    pedSeries K = (∏' n : ℕ, (1 - X ^ (4 * (n + 1)))) * (∏' n : ℕ, (1 - X ^ (n + 1)))⁻¹ := by
  rw [pedSeries_eq_tprod, inv_tprod_one_sub_X_pow_eq]

/-- Over a Hausdorff field `K`, `notTwoModFourSeries K` as a quotient of `tprod`s. -/
theorem notTwoModFourSeries_eq_tprod_inv :
    notTwoModFourSeries K =
      (∏' n : ℕ, (1 - X ^ (4 * n + 2))) * (∏' n : ℕ, (1 - X ^ (n + 1)))⁻¹ := by
  rw [notTwoModFourSeries_eq_tprod, inv_tprod_one_sub_X_pow_eq]

end FieldSpecializations

end Nat.Partition
