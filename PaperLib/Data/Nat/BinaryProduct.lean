module

public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.Data.Nat.Bit.Indices

/-!
# Binary Support Bijections and Dyadic Power-Product Regrouping

Restricting Mathlib's binary set-code equivalence `Finset.equivBitIndices : ℕ ≃ Finset ℕ` to the
dyadic interval `{0, …, 2 ^ n - 1}` yields an explicit finite bijection
`Nat.finTwoPowEquivFinset n : Fin (2 ^ n) ≃ Finset (Fin n)` identifying each integer `k < 2 ^ n`
with its subset of `1`-bit positions in `Fin n` and each subset `J : Finset (Fin n)` with its
dyadic code `∑ i ∈ J, 2 ^ (i : ℕ)`.

Expanding natural-number exponents below `2 ^ r` in base `2` and commuting finite products over a
commutative monoid yields dyadic power-product regrouping identities: any weighted product
`∏ x ∈ s, f x ^ e x` with `e x < 2 ^ r` factors as a product of `(2 ^ i)`-th powers over the
`r` bit slices `{x ∈ s | (e x).testBit i}`. Specializing along `Nat.finTwoPowEquivFinset`
identifies the dyadic bit-slice product over `Fin n` with the weighted product indexed by
`Fin (2 ^ n)`.

## Main declarations

* `Nat.sum_fin_two_pow_lt`, `Nat.testBit_sum_fin_two_pow`: strict upper bound `< 2 ^ n` and
  exact bit extraction for `Fin n`-indexed sums of powers of `2`.
* `Nat.finTwoPowEquivFinset`: explicit bijection `Fin (2 ^ n) ≃ Finset (Fin n)` mapping `k` to
  its set of set-bit positions and `J` to `∑ i ∈ J, 2 ^ (i : ℕ)`, together with its complete API
  (`finTwoPowEquivFinset_apply`, `mem_finTwoPowEquivFinset_iff`, `finTwoPowEquivFinset_zero`,
  `finTwoPowEquivFinset_eq_empty_iff`, `finTwoPowEquivFinset_nonempty_iff`,
  `val_finTwoPowEquivFinset_symm`, `testBit_finTwoPowEquivFinset_symm`,
  `finTwoPowEquivFinset_symm_empty`, `finTwoPowEquivFinset_symm_singleton`,
  `finTwoPowEquivFinset_symm_univ`, `finTwoPowEquivFinset_two_pow`,
  `finTwoPowEquivFinset_two_pow_sub_one`, `map_valEmbedding_finTwoPowEquivFinset`).
* `Nat.equivBitIndices_eq_filter_range`, `Nat.sum_range_ite_testBit_two_pow`,
  `Nat.sum_univ_ite_testBit_two_pow`: bounded binary support and base-`2` bit-indicator sum
  identities for integers `k < 2 ^ r`.
* `Nat.prod_pow_eq_prod_range_pow_two_pow_of_lt`, `Nat.prod_pow_eq_prod_range_pow_two_pow`:
  dyadic power-product regrouping in an arbitrary `CommMonoid`.
* `Nat.prod_fin_pow_two_pow_eq_prod_finTwoPowEquivFinset`,
  `Nat.prod_fin_pow_two_pow_eq_prod_finset_pow_sum`: equivalence between bit-slice `(2 ^ i)`-th
  power products over `Fin n` and weighted products over `Fin (2 ^ n)` and `Finset (Fin n)`.
-/

public section

namespace Nat

/-! ### Bounded binary support and `Fin (2 ^ n) ≃ Finset (Fin n)` -/

private theorem sum_range_two_pow_eq (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Any sum of distinct powers `2 ^ (i : ℕ)` over a subset `J : Finset (Fin n)` is strictly less
than `2 ^ n`. -/
theorem sum_fin_two_pow_lt {n : ℕ} (J : Finset (Fin n)) : ∑ i ∈ J, 2 ^ (i : ℕ) < 2 ^ n := by
  have hle : ∑ i ∈ J, 2 ^ (i : ℕ) ≤ ∑ i : Fin n, 2 ^ (i : ℕ) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i) n, sum_range_two_pow_eq] at hle
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

/-- The `(i : ℕ)`-th bit of the `Fin n`-indexed binary code `∑ j ∈ J, 2 ^ (j : ℕ)` records
membership `i ∈ J`. -/
@[simp, grind =]
theorem testBit_sum_fin_two_pow {n : ℕ} (J : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ J, 2 ^ (j : ℕ)).testBit (i : ℕ) = decide (i ∈ J) := by
  have hsum : ∑ j ∈ J, 2 ^ (j : ℕ) = ∑ m ∈ J.map Fin.valEmbedding, 2 ^ m := by
    rw [Finset.sum_map]
    rfl
  rw [hsum, Nat.testBit_sum_two_pow]
  simp [Fin.val_inj]

/-- If `k < 2 ^ r`, then the binary support `Finset.equivBitIndices k` coincides with the set of
indices `i < r` at which `k.testBit i = true`. -/
theorem equivBitIndices_eq_filter_range {r k : ℕ} (hk : k < 2 ^ r) :
    Finset.equivBitIndices k = (Finset.range r).filter fun i ↦ k.testBit i = true := by
  ext i
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices,
    Finset.mem_filter, Finset.mem_range, iff_and_self]
  intro hi
  have hle : 2 ^ i ≤ k := Nat.ge_two_pow_of_testBit hi
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hle hk)

private theorem map_valEmbedding_filter_testBit {n : ℕ} (k : Fin (2 ^ n)) :
    (Finset.univ.filter fun i : Fin n ↦ (k : ℕ).testBit (i : ℕ) = true).map Fin.valEmbedding =
      Finset.equivBitIndices (k : ℕ) := by
  rw [equivBitIndices_eq_filter_range k.isLt]
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_range]
  exact ⟨fun ⟨i, hi, hm⟩ ↦ hm ▸ ⟨i.isLt, hi⟩, fun ⟨hm, hbit⟩ ↦ ⟨⟨m, hm⟩, hbit, rfl⟩⟩

/-- The canonical bijection `Fin (2 ^ n) ≃ Finset (Fin n)` sending an integer `k < 2 ^ n` to its
subset of `1`-bit positions in `Fin n`, with explicit inverse `J ↦ ∑ i ∈ J, 2 ^ (i : ℕ)`. -/
def finTwoPowEquivFinset (n : ℕ) : Fin (2 ^ n) ≃ Finset (Fin n) where
  toFun k := Finset.univ.filter fun i : Fin n ↦ (k : ℕ).testBit (i : ℕ) = true
  invFun J := ⟨∑ i ∈ J, 2 ^ (i : ℕ), sum_fin_two_pow_lt J⟩
  left_inv k := by
    apply Fin.ext
    change ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (k : ℕ).testBit (i : ℕ) = true),
      2 ^ (i : ℕ) = (k : ℕ)
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (k : ℕ).testBit (i : ℕ) = true), 2 ^ (i : ℕ)
        = ∑ m ∈ (Finset.univ.filter (fun i : Fin n ↦ (k : ℕ).testBit (i : ℕ) = true)).map
            Fin.valEmbedding, 2 ^ m := by
          rw [Finset.sum_map]
          rfl
      _ = ∑ m ∈ Finset.equivBitIndices (k : ℕ), 2 ^ m := by rw [map_valEmbedding_filter_testBit]
      _ = Finset.equivBitIndices.symm (Finset.equivBitIndices (k : ℕ)) := rfl
      _ = (k : ℕ) := Finset.equivBitIndices.symm_apply_apply (k : ℕ)
  right_inv J := by
    ext i
    simp

/-- Definitional expansion of `Nat.finTwoPowEquivFinset n k`. -/
theorem finTwoPowEquivFinset_apply (n : ℕ) (k : Fin (2 ^ n)) :
    finTwoPowEquivFinset n k =
      Finset.univ.filter fun i : Fin n ↦ (k : ℕ).testBit (i : ℕ) = true := by rfl

/-- An index `i : Fin n` lies in `finTwoPowEquivFinset n k` if and only if bit `i` of `k` is set. -/
@[simp, grind =]
theorem mem_finTwoPowEquivFinset_iff {n : ℕ} {k : Fin (2 ^ n)} {i : Fin n} :
    i ∈ finTwoPowEquivFinset n k ↔ (k : ℕ).testBit (i : ℕ) = true := by
  simp [finTwoPowEquivFinset_apply]

/-- The zero code `0 : Fin (2 ^ n)` maps to the empty subset `∅`. -/
@[simp]
theorem finTwoPowEquivFinset_zero (n : ℕ) :
    finTwoPowEquivFinset n 0 = ∅ := by
  ext i
  simp

/-- The natural-number value of `(finTwoPowEquivFinset n).symm J` is `∑ i ∈ J, 2 ^ (i : ℕ)`. -/
@[simp]
theorem val_finTwoPowEquivFinset_symm {n : ℕ} (J : Finset (Fin n)) :
    ((finTwoPowEquivFinset n).symm J : ℕ) = ∑ i ∈ J, 2 ^ (i : ℕ) := by rfl

/-- The `(i : ℕ)`-th bit of `(finTwoPowEquivFinset n).symm J` is `decide (i ∈ J)`. -/
theorem testBit_finTwoPowEquivFinset_symm {n : ℕ} (J : Finset (Fin n)) (i : Fin n) :
    (((finTwoPowEquivFinset n).symm J : ℕ)).testBit (i : ℕ) = decide (i ∈ J) := by
  rw [val_finTwoPowEquivFinset_symm, testBit_sum_fin_two_pow]

/-- The inverse of `finTwoPowEquivFinset n` maps `∅` to `⟨0, _⟩`. -/
@[simp]
theorem finTwoPowEquivFinset_symm_empty (n : ℕ) :
    (finTwoPowEquivFinset n).symm ∅ = ⟨0, Nat.two_pow_pos n⟩ := by
  apply Fin.ext
  simp

/-- A binary code `k : Fin (2 ^ n)` maps to `∅` if and only if `(k : ℕ) = 0`. -/
theorem finTwoPowEquivFinset_eq_empty_iff {n : ℕ} {k : Fin (2 ^ n)} :
    finTwoPowEquivFinset n k = ∅ ↔ (k : ℕ) = 0 := by
  rw [← (finTwoPowEquivFinset n).eq_symm_apply, finTwoPowEquivFinset_symm_empty, Fin.ext_iff]

/-- The binary support `finTwoPowEquivFinset n k` is nonempty if and only if `0 < (k : ℕ)`. -/
theorem finTwoPowEquivFinset_nonempty_iff {n : ℕ} {k : Fin (2 ^ n)} :
    (finTwoPowEquivFinset n k).Nonempty ↔ 0 < (k : ℕ) := by
  rw [← Finset.ne_empty_iff_nonempty, ne_eq, finTwoPowEquivFinset_eq_empty_iff, Nat.pos_iff_ne_zero]

/-- The inverse of `finTwoPowEquivFinset n` maps a singleton `{i}` to `2 ^ (i : ℕ)`. -/
theorem finTwoPowEquivFinset_symm_singleton {n : ℕ} (i : Fin n) :
    ((finTwoPowEquivFinset n).symm {i} : ℕ) = 2 ^ (i : ℕ) := by
  simp

/-- The inverse of `finTwoPowEquivFinset n` maps `Finset.univ` to `2 ^ n - 1`. -/
theorem finTwoPowEquivFinset_symm_univ (n : ℕ) :
    ((finTwoPowEquivFinset n).symm Finset.univ : ℕ) = 2 ^ n - 1 := by
  rw [val_finTwoPowEquivFinset_symm, Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i) n,
    sum_range_two_pow_eq]

/-- A power of two `2 ^ (i : ℕ)` in `Fin (2 ^ n)` maps under `finTwoPowEquivFinset n` to `{i}`. -/
theorem finTwoPowEquivFinset_two_pow {n : ℕ} (i : Fin n) :
    finTwoPowEquivFinset n ⟨2 ^ (i : ℕ), Nat.pow_lt_pow_right (by omega) i.isLt⟩ = {i} := by
  rw [← (finTwoPowEquivFinset n).eq_symm_apply]
  apply Fin.ext
  simp

/-- The top element `2 ^ n - 1` of `Fin (2 ^ n)` maps under `finTwoPowEquivFinset n` to
`Finset.univ`. -/
theorem finTwoPowEquivFinset_two_pow_sub_one (n : ℕ) :
    finTwoPowEquivFinset n ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ =
      Finset.univ := by
  rw [← (finTwoPowEquivFinset n).eq_symm_apply]
  apply Fin.ext
  exact (finTwoPowEquivFinset_symm_univ n).symm

/-- Mapping `finTwoPowEquivFinset n k` along `Fin.valEmbedding` recovers
`Finset.equivBitIndices (k : ℕ)`. -/
theorem map_valEmbedding_finTwoPowEquivFinset {n : ℕ} (k : Fin (2 ^ n)) :
    (finTwoPowEquivFinset n k).map Fin.valEmbedding = Finset.equivBitIndices (k : ℕ) :=
  map_valEmbedding_filter_testBit k

/-! ### Bounded binary expansion and dyadic power-product regrouping -/

/-- Every natural number `k < 2 ^ r` equals the sum of `2 ^ i` over the indices `i < r` at which
`k.testBit i` is `true`. -/
theorem sum_range_ite_testBit_two_pow {r k : ℕ} (hk : k < 2 ^ r) :
    ∑ i ∈ Finset.range r, (if k.testBit i then 2 ^ i else 0) = k := by
  calc
    ∑ i ∈ Finset.range r, (if k.testBit i then 2 ^ i else 0)
      = ∑ i ∈ (Finset.range r).filter (fun i ↦ k.testBit i = true), 2 ^ i := by
        rw [Finset.sum_filter]
    _ = ∑ i ∈ Finset.equivBitIndices k, 2 ^ i := by rw [equivBitIndices_eq_filter_range hk]
    _ = Finset.equivBitIndices.symm (Finset.equivBitIndices k) := rfl
    _ = k := Finset.equivBitIndices.symm_apply_apply k

/-- `Fin r`-indexed form of `Nat.sum_range_ite_testBit_two_pow`: if `k < 2 ^ r`, then
`∑ i : Fin r, (if k.testBit (i : ℕ) then 2 ^ (i : ℕ) else 0) = k`. -/
theorem sum_univ_ite_testBit_two_pow {r k : ℕ} (hk : k < 2 ^ r) :
    ∑ i : Fin r, (if k.testBit (i : ℕ) then 2 ^ (i : ℕ) else 0) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if k.testBit i then 2 ^ i else 0) r]
  exact sum_range_ite_testBit_two_pow hk

/-- General dyadic power-product regrouping in a `CommMonoid`: for any finite index set `s` and
exponent function `e : ι → ℕ` bounded by `2 ^ r` on `s`, the weighted product `∏ x ∈ s, f x ^ e x`
regroups by bit position `i < r` as
`∏ i ∈ Finset.range r, (∏ x ∈ s.filter (fun x ↦ (e x).testBit i), f x) ^ (2 ^ i)`. -/
theorem prod_pow_eq_prod_range_pow_two_pow_of_lt {ι M : Type*} [CommMonoid M] {r : ℕ}
    {s : Finset ι} {e : ι → ℕ} (hs : ∀ x ∈ s, e x < 2 ^ r) (f : ι → M) :
    ∏ x ∈ s, f x ^ e x =
      ∏ i ∈ Finset.range r, (∏ x ∈ s.filter (fun x ↦ (e x).testBit i), f x) ^ (2 ^ i) := by
  calc
    ∏ x ∈ s, f x ^ e x
      = ∏ x ∈ s, f x ^ (∑ i ∈ Finset.range r, if (e x).testBit i then 2 ^ i else 0) := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        rw [sum_range_ite_testBit_two_pow (hs x hx)]
    _ = ∏ x ∈ s, ∏ i ∈ Finset.range r, f x ^ (if (e x).testBit i then 2 ^ i else 0) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [Finset.prod_pow_eq_pow_sum]
    _ = ∏ i ∈ Finset.range r, ∏ x ∈ s, f x ^ (if (e x).testBit i then 2 ^ i else 0) :=
        Finset.prod_comm
    _ = ∏ i ∈ Finset.range r, ∏ x ∈ s, if (e x).testBit i then f x ^ (2 ^ i) else 1 := by
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
    _ = ∏ i ∈ Finset.range r, ∏ x ∈ s.filter (fun x ↦ (e x).testBit i), f x ^ (2 ^ i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_filter]
    _ = ∏ i ∈ Finset.range r, (∏ x ∈ s.filter (fun x ↦ (e x).testBit i), f x) ^ (2 ^ i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_pow]

/-- Dyadic power-product regrouping over a finite set `s : Finset ℕ` of exponents below `2 ^ r`:
`∏ k ∈ s, f k ^ k = ∏ i ∈ Finset.range r, (∏ k ∈ s.filter (fun k ↦ k.testBit i), f k) ^ (2 ^ i)`.
-/
theorem prod_pow_eq_prod_range_pow_two_pow {M : Type*} [CommMonoid M] {r : ℕ} {s : Finset ℕ}
    (hs : ∀ k ∈ s, k < 2 ^ r) (f : ℕ → M) :
    ∏ k ∈ s, f k ^ k =
      ∏ i ∈ Finset.range r, (∏ k ∈ s.filter (fun k ↦ k.testBit i), f k) ^ (2 ^ i) :=
  prod_pow_eq_prod_range_pow_two_pow_of_lt (e := id) hs f

/-- Bit-slice dyadic power product over `Fin n` equals the weighted product over `Fin (2 ^ n)`
pulled back along `Nat.finTwoPowEquivFinset n`. -/
theorem prod_fin_pow_two_pow_eq_prod_finTwoPowEquivFinset {M : Type*} [CommMonoid M] (n : ℕ)
    (t : Finset (Fin n) → M) :
    ∏ i : Fin n, (∏ J ∈ Finset.univ.filter (i ∈ ·), t J) ^ (2 ^ (i : ℕ)) =
      ∏ k : Fin (2 ^ n), t (finTwoPowEquivFinset n k) ^ (k : ℕ) := by
  symm
  calc
    ∏ k : Fin (2 ^ n), t (finTwoPowEquivFinset n k) ^ (k : ℕ)
      = ∏ i ∈ Finset.range n,
          (∏ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) ↦ (k : ℕ).testBit i),
            t (finTwoPowEquivFinset n k)) ^ (2 ^ i) :=
        prod_pow_eq_prod_range_pow_two_pow_of_lt (s := Finset.univ)
          (e := fun k : Fin (2 ^ n) ↦ (k : ℕ)) (fun k _ ↦ k.isLt)
          (fun k ↦ t (finTwoPowEquivFinset n k))
    _ = ∏ i : Fin n,
          (∏ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) ↦ (k : ℕ).testBit (i : ℕ)),
            t (finTwoPowEquivFinset n k)) ^ (2 ^ (i : ℕ)) := by
        rw [Fin.prod_univ_eq_prod_range
          (fun i ↦ (∏ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) ↦ (k : ℕ).testBit i),
            t (finTwoPowEquivFinset n k)) ^ (2 ^ i)) n]
    _ = ∏ i : Fin n, (∏ J ∈ Finset.univ.filter (i ∈ ·), t J) ^ (2 ^ (i : ℕ)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.prod_bij (fun k _ ↦ finTwoPowEquivFinset n k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact mem_finTwoPowEquivFinset_iff.mpr hk
        · intro k₁ _ k₂ _ h
          exact (finTwoPowEquivFinset n).injective h
        · intro J hJ
          refine ⟨(finTwoPowEquivFinset n).symm J, ?_, (finTwoPowEquivFinset n).apply_symm_apply J⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
          rw [testBit_finTwoPowEquivFinset_symm, decide_eq_true_iff]
          exact hJ

/-- Bit-slice dyadic power product over `Fin n` equals the product over all subsets
`J : Finset (Fin n)` weighted by their binary codes `∑ i ∈ J, 2 ^ (i : ℕ)`. -/
theorem prod_fin_pow_two_pow_eq_prod_finset_pow_sum {M : Type*} [CommMonoid M] (n : ℕ)
    (t : Finset (Fin n) → M) :
    ∏ i : Fin n, (∏ J ∈ Finset.univ.filter (i ∈ ·), t J) ^ (2 ^ (i : ℕ)) =
      ∏ J : Finset (Fin n), t J ^ (∑ i ∈ J, 2 ^ (i : ℕ)) := by
  rw [prod_fin_pow_two_pow_eq_prod_finTwoPowEquivFinset]
  refine Fintype.prod_equiv (finTwoPowEquivFinset n) _ _ fun k ↦ ?_
  congr 1
  calc
    (k : ℕ) = ((finTwoPowEquivFinset n).symm (finTwoPowEquivFinset n k) : ℕ) := by
      rw [Equiv.symm_apply_apply]
    _ = ∑ i ∈ finTwoPowEquivFinset n k, 2 ^ (i : ℕ) :=
      val_finTwoPowEquivFinset_symm (finTwoPowEquivFinset n k)

/-! ### Non-vacuity and sharpness witnesses -/

/-- Concrete evaluation witness: `finTwoPowEquivFinset 3` maps `5 = 2 ^ 0 + 2 ^ 2` to `{0, 2}`. -/
theorem finTwoPowEquivFinset_three_five :
    finTwoPowEquivFinset 3 ⟨5, by decide⟩ = {⟨0, by decide⟩, ⟨2, by decide⟩} := by
  rw [← (finTwoPowEquivFinset 3).eq_symm_apply]
  apply Fin.ext
  rw [val_finTwoPowEquivFinset_symm]
  decide

/-- Concrete zero evaluation witness: `finTwoPowEquivFinset 3` maps `0` to `∅`. -/
theorem finTwoPowEquivFinset_three_zero :
    finTwoPowEquivFinset 3 ⟨0, by decide⟩ = ∅ :=
  finTwoPowEquivFinset_zero 3

/-- Non-vacuity and non-tautology witness for `finTwoPowEquivFinset_nonempty_iff`: in `Fin (2 ^ 3)`,
`5` has nonempty binary support while `0` has empty binary support. -/
theorem exists_finTwoPowEquivFinset_nonempty_and_empty :
    (∃ k : Fin (2 ^ 3), (finTwoPowEquivFinset 3 k).Nonempty) ∧
      (∃ k : Fin (2 ^ 3), ¬ (finTwoPowEquivFinset 3 k).Nonempty) :=
  ⟨⟨⟨5, by decide⟩, finTwoPowEquivFinset_nonempty_iff.mpr (by decide)⟩,
   ⟨⟨0, by decide⟩, by rw [finTwoPowEquivFinset_nonempty_iff]; decide⟩⟩

/-- Sharpness witness for `hk : k < 2 ^ r` in `sum_range_ite_testBit_two_pow`: at `r = 2` and
`k = 4 = 2 ^ 2`, the truncated bit sum vanishes instead of recovering `4`. -/
theorem sum_range_ite_testBit_two_pow_sharpness_witness :
    ∑ i ∈ Finset.range 2, (if (4 : ℕ).testBit i then 2 ^ i else 0) ≠ 4 := by
  decide

/-- Concrete `ℤ` dyadic power-product regrouping check for `s = {1, 2, 3}` and `r = 2` on a
nontrivial sign-changing integer weight `f k = (-1) ^ k * (k + 2)`. -/
theorem prod_pow_eq_prod_range_pow_two_pow_int_witness :
    let f : ℕ → ℤ := fun k ↦ (-1 : ℤ) ^ k * (k + 2)
    ∏ k ∈ ({1, 2, 3} : Finset ℕ), f k ^ k =
      ∏ i ∈ Finset.range 2, (∏ k ∈ ({1, 2, 3} : Finset ℕ).filter (fun k ↦ k.testBit i), f k) ^
        (2 ^ i) ∧
    ∏ k ∈ ({1, 2, 3} : Finset ℕ), f k ^ k = 6000 := by
  refine ⟨prod_pow_eq_prod_range_pow_two_pow (r := 2) (by decide) _, ?_⟩
  decide

/-- Concrete `ℤ` check for `prod_fin_pow_two_pow_eq_prod_finTwoPowEquivFinset` at `n = 2` with a
non-unit weight at `∅`, evaluating both sides to `216`. -/
theorem prod_fin_pow_two_pow_int_witness :
    let t : Finset (Fin 2) → ℤ := fun J ↦ if J = ∅ then -7 else (J.card : ℤ) + 1
    ∏ i : Fin 2, (∏ J ∈ Finset.univ.filter (i ∈ ·), t J) ^ (2 ^ (i : ℕ)) =
      ∏ k : Fin (2 ^ 2), t (finTwoPowEquivFinset 2 k) ^ (k : ℕ) ∧
    ∏ i : Fin 2, (∏ J ∈ Finset.univ.filter (i ∈ ·), t J) ^ (2 ^ (i : ℕ)) = 216 := by
  refine ⟨prod_fin_pow_two_pow_eq_prod_finTwoPowEquivFinset 2 _, ?_⟩
  decide

end Nat
