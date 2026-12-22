module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.ZMod.QuotientGroup

/-!
# Cyclic Wreaths, Tight Hypergraph Cycles, and the Baranyai–Katona Wreath Conjecture

This module develops contiguous cyclic shift blocks and permutation wreaths on `ZMod n`, exact
wreath enumeration via right-boundary uniqueness and cyclic subgroup orders, covering-to-partition
rigidity, complementation duality, and the canonical open Baranyai–Katona Wreath Conjecture:

1. **Contiguous cyclic shift blocks and permutation wreaths**: `Finset.cyclicShiftBlock` and
   `Finset.wreath`, together with shift-block reindexing (`wreath_eq_image_cyclicShiftBlock`),
   `k`-uniformity (`wreath_subset_powersetCard`, `card_mem_wreath`), right-boundary uniqueness
   (`mem_cyclicShiftBlock_and_add_one_notMem_iff`), shift-block injectivity for `1 ≤ k < n`
   (`cyclicShiftBlock_injective`), exact cardinality `#(wreath n k π) = n / Nat.gcd n k` for
   `1 ≤ k ≤ n` (`card_wreath`), and the `(n, k) = (3, 4)` sharpness counterexample
   (`card_wreath_three_four_ne`).
2. **Coprime tight hypergraph cycles and the central Catalan specialization**: unit-step shift
   simplification (`wreath_eq_image_shift_of_coprime`) and size `n` (`card_wreath_of_coprime`) when
   `Nat.Coprime n k`, together with the central odd specialization `n = 2 * k + 1`
   (`coprime_two_mul_add_one_right`, `wreath_two_mul_add_one`, `card_wreath_two_mul_add_one`) and
   the Catalan binomial identity `Nat.two_mul_add_one_mul_catalan`.
3. **Wreath decompositions and covering-to-partition rigidity**: `Finset.IsWreath` and
   `Finset.IsWreathDecomposition`, exact decomposition enumeration
   (`IsWreathDecomposition.card_mul_eq_choose`, `IsWreathDecomposition.card_eq_catalan`), and
   rigidity upgrading any exact-count covering of `powersetCard k univ` by wreaths to an injective,
   pairwise disjoint wreath decomposition (`pairwiseDisjoint_wreath_of_biUnion_eq`,
   `injective_wreath_of_biUnion_eq`, `isWreathDecomposition_image_of_biUnion_eq`,
   `wreathConjectureAt_of_biUnion_eq`).
4. **Canonical Baranyai–Katona Wreath Conjecture, duality, and unconditional cases**:
   `Finset.WreathConjectureAt` and `Finset.WreathConjecture` as standard Lean `Prop` predicates,
   `m + 1` reformulation (`wreathConjecture_iff_succ`), conditional enumeration corollaries,
   permutation-preserving complementation (`compl_cyclicShiftBlock`, `image_compl_wreath`,
   `wreathConjectureAt_sub_iff`), unconditional proofs for `k = 1`, `k = n`, and `k = n - 1`, and
   explicit decompositions for `(n, k) ∈ {(4, 2), (5, 2), (5, 3)}`.

## Main declarations

* `Finset.cyclicShiftBlock`, `Finset.cyclicShiftBlock_def`, `Finset.mem_cyclicShiftBlock`,
  `Finset.cyclicShiftBlock_zero`, `Finset.cyclicShiftBlock_one`, `Finset.cyclicShiftBlock_self`,
  `Finset.card_cyclicShiftBlock`, `Finset.mem_cyclicShiftBlock_and_add_one_notMem_iff`,
  `Finset.cyclicShiftBlock_injective`.
* `Finset.wreath`, `Finset.wreath_def`, `Finset.mem_wreath`,
  `Finset.wreath_eq_image_cyclicShiftBlock`, `Finset.mem_wreath_iff_exists_cyclicShiftBlock`,
  `Finset.wreath_subset_powersetCard`, `Finset.card_mem_wreath`, `Finset.card_wreath_le`,
  `Finset.card_wreath`, `Finset.card_wreath_three_four_ne`.
* `Finset.wreath_eq_image_shift_of_coprime`, `Finset.card_wreath_of_coprime`,
  `Finset.coprime_two_mul_add_one_right`, `Finset.wreath_two_mul_add_one`,
  `Finset.card_wreath_two_mul_add_one`, `Nat.two_mul_add_one_mul_catalan`.
* `Finset.IsWreath`, `Finset.isWreath_def`, `Finset.isWreath_iff`, `Finset.isWreath_wreath`,
  `Finset.IsWreath.subset_powersetCard`, `Finset.IsWreath.card_eq`,
  `Finset.IsWreathDecomposition`, `Finset.isWreathDecomposition_def`,
  `Finset.isWreathDecomposition_iff`, `Finset.IsWreathDecomposition.card_mul_eq_choose`,
  `Finset.IsWreathDecomposition.card_eq_catalan`.
* `Finset.WreathConjectureAt`, `Finset.wreathConjectureAt_def`, `Finset.wreathConjectureAt_iff`,
  `Finset.WreathConjecture`, `Finset.wreathConjecture_def`, `Finset.wreathConjecture_iff_succ`,
  `Finset.exists_isWreathDecomposition_card_mul_eq_choose_of_wreathConjecture`,
  `Finset.exists_catalan_wreaths_of_wreathConjecture`.
* `Finset.pairwiseDisjoint_wreath_of_biUnion_eq`, `Finset.injective_wreath_of_biUnion_eq`,
  `Finset.isWreathDecomposition_image_of_biUnion_eq`, `Finset.card_image_wreath_of_biUnion_eq`,
  `Finset.wreathConjectureAt_of_biUnion_eq`.
* `Finset.compl_cyclicShiftBlock`, `Finset.image_compl_wreath`, `Finset.wreathConjectureAt_sub_iff`,
  `Finset.wreathConjectureAt_one`, `Finset.wreathConjectureAt_self`,
  `Finset.wreathConjectureAt_pred`, `Finset.wreathConjectureAt_four_two`,
  `Finset.wreathConjectureAt_five_two`, `Finset.wreathConjectureAt_five_three`.

## References

* Jan Petr, Pavel Turek, *Intervals in Dyck paths and the wreath conjecture*, arXiv:2501.07277
  (2025) (source licensed under CC BY 4.0).
-/

open scoped Finset

namespace Finset

/-! ### 1. Contiguous Cyclic Shift Blocks and Permutation Wreaths -/

/-- The contiguous cyclic shift block `{a + 1, a + 2, …, a + k}` of length `k` starting after
`a : ZMod n`. -/
@[expose] public def cyclicShiftBlock (n k : ℕ) (a : ZMod n) : Finset (ZMod n) :=
  (Finset.Icc 1 k).image (fun t : ℕ ↦ a + (t : ZMod n))

/-- Definitional unfolding of `Finset.cyclicShiftBlock`. -/
public theorem cyclicShiftBlock_def (n k : ℕ) (a : ZMod n) :
    cyclicShiftBlock n k a = (Finset.Icc 1 k).image (fun t : ℕ ↦ a + (t : ZMod n)) := rfl

/-- Membership characterization for `Finset.cyclicShiftBlock`. -/
@[grind =]
public theorem mem_cyclicShiftBlock {n k : ℕ} {a x : ZMod n} :
    x ∈ cyclicShiftBlock n k a ↔ ∃ t : ℕ, (1 ≤ t ∧ t ≤ k) ∧ a + (t : ZMod n) = x := by
  simp [cyclicShiftBlock_def]

/-- A cyclic shift block of length `0` is empty. -/
@[simp]
public theorem cyclicShiftBlock_zero (n : ℕ) (a : ZMod n) :
    cyclicShiftBlock n 0 a = ∅ := by
  simp [cyclicShiftBlock_def]

/-- A cyclic shift block of length `1` is the singleton `{a + 1}`. -/
@[simp]
public theorem cyclicShiftBlock_one (n : ℕ) (a : ZMod n) :
    cyclicShiftBlock n 1 a = {a + 1} := by
  simp [cyclicShiftBlock_def]

private lemma natCast_eq_iff_of_one_le_le {n s t : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hEq : (s : ZMod n) = (t : ZMod n)) : s = t := by
  have hs' : ((s - 1 : ℕ) : ZMod n) + 1 = (s : ZMod n) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hs1]
  have ht' : ((t - 1 : ℕ) : ZMod n) + 1 = (t : ZMod n) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel ht1]
  have hsub : ((s - 1 : ℕ) : ZMod n) = ((t - 1 : ℕ) : ZMod n) :=
    add_right_cancel (by rw [hs', ht', hEq])
  have hval := congrArg ZMod.val hsub
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  omega

/-- Whenever `k ≤ n`, every contiguous cyclic shift block of length `k` in `ZMod n` has exact
cardinality `k`. -/
@[simp]
public theorem card_cyclicShiftBlock {n k : ℕ} (hk : k ≤ n) (a : ZMod n) :
    #(cyclicShiftBlock n k a) = k := by
  rw [cyclicShiftBlock_def, Finset.card_image_of_injOn]
  · simp
  · intro s hs t ht hEq
    rw [Finset.mem_coe, Finset.mem_Icc] at hs ht
    exact natCast_eq_iff_of_one_le_le hs.1 (hs.2.trans hk) ht.1 (ht.2.trans hk)
      (add_left_cancel hEq)

/-- A cyclic shift block of full length `n` in `ZMod n` (`n ≠ 0`) is the entire ground set
`Finset.univ`. -/
@[simp]
public theorem cyclicShiftBlock_self (n : ℕ) [NeZero n] (a : ZMod n) :
    cyclicShiftBlock n n a = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [card_cyclicShiftBlock le_rfl, ZMod.card]

/-- **Right-boundary uniqueness**: for `1 ≤ k < n`, `a + k` is the unique element `x` of
`cyclicShiftBlock n k a` satisfying `x + 1 ∉ cyclicShiftBlock n k a`. -/
public theorem mem_cyclicShiftBlock_and_add_one_notMem_iff {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) (a x : ZMod n) :
    (x ∈ cyclicShiftBlock n k a ∧ x + 1 ∉ cyclicShiftBlock n k a) ↔ x = a + (k : ZMod n) := by
  constructor
  · rintro ⟨hx, hx1⟩
    obtain ⟨t, ⟨ht1, htk⟩, rfl⟩ := mem_cyclicShiftBlock.mp hx
    by_cases htk_eq : t = k
    · rw [htk_eq]
    · exfalso
      apply hx1
      rw [mem_cyclicShiftBlock]
      refine ⟨t + 1, ⟨by omega, by omega⟩, ?_⟩
      push_cast
      ring
  · rintro rfl
    refine ⟨mem_cyclicShiftBlock.mpr ⟨k, ⟨hk1, le_rfl⟩, rfl⟩, ?_⟩
    rw [mem_cyclicShiftBlock]
    rintro ⟨t, ⟨ht1, htk⟩, hEq⟩
    have ht' : ((t - 1 : ℕ) : ZMod n) + 1 = (t : ZMod n) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel ht1]
    have hsub : ((t - 1 : ℕ) : ZMod n) = (k : ZMod n) := by
      apply add_right_cancel (b := (1 : ZMod n))
      apply add_left_cancel (a := a)
      calc
        a + (((t - 1 : ℕ) : ZMod n) + 1) = a + (t : ZMod n) := by rw [ht']
        _ = a + ((k : ZMod n) + 1) := by rw [← add_assoc, hEq]
    have hval := congrArg ZMod.val hsub
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hkn] at hval
    omega

/-- For `1 ≤ k < n`, the cyclic shift block map `a ↦ cyclicShiftBlock n k a` is injective on
`ZMod n`. -/
public theorem cyclicShiftBlock_injective {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    Function.Injective (cyclicShiftBlock n k) := by
  intro a b hab
  have ha : a + (k : ZMod n) ∈ cyclicShiftBlock n k a ∧
      a + (k : ZMod n) + 1 ∉ cyclicShiftBlock n k a :=
    (mem_cyclicShiftBlock_and_add_one_notMem_iff hk1 hkn a (a + (k : ZMod n))).mpr rfl
  rw [hab] at ha
  have hEq : a + (k : ZMod n) = b + (k : ZMod n) :=
    (mem_cyclicShiftBlock_and_add_one_notMem_iff hk1 hkn b (a + (k : ZMod n))).mp ha
  exact add_right_cancel hEq

/-- The permutation wreath `ℱ_π` of block length `k` on `ZMod n` (`n ≠ 0`) generated by
`π : Equiv.Perm (ZMod n)`, defined as
`{{π((i - 1)k + 1), …, π(ik)} | i ∈ ZMod n}`. -/
@[expose] public def wreath (n k : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) :
    Finset (Finset (ZMod n)) :=
  Finset.univ.image (fun i : ZMod n ↦
    (Finset.Icc 1 k).image (fun t : ℕ ↦ π ((i - 1) * (k : ZMod n) + (t : ZMod n))))

/-- Definitional unfolding of `Finset.wreath`. -/
public theorem wreath_def (n k : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) :
    wreath n k π = Finset.univ.image (fun i : ZMod n ↦
      (Finset.Icc 1 k).image (fun t : ℕ ↦ π ((i - 1) * (k : ZMod n) + (t : ZMod n)))) := rfl

/-- Membership characterization for `Finset.wreath`. -/
@[grind =]
public theorem mem_wreath {n k : ℕ} [NeZero n] {π : Equiv.Perm (ZMod n)} {S : Finset (ZMod n)} :
    S ∈ wreath n k π ↔
      ∃ i : ZMod n,
        (Finset.Icc 1 k).image (fun t : ℕ ↦ π ((i - 1) * (k : ZMod n) + (t : ZMod n))) = S := by
  simp [wreath_def]

private lemma map_perm_cyclicShiftBlock {n k : ℕ} (π : Equiv.Perm (ZMod n)) (a : ZMod n) :
    (cyclicShiftBlock n k a).map π.toEmbedding =
      (Finset.Icc 1 k).image (fun t : ℕ ↦ π (a + (t : ZMod n))) := by
  rw [Finset.map_eq_image, cyclicShiftBlock_def, Finset.image_image]
  rfl

/-- Shift-block representation of `Finset.wreath` obtained by reindexing `i ↦ i + 1` in `ZMod n`. -/
theorem wreath_eq_image_cyclicShiftBlock {n k : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n)) :
    wreath n k π = Finset.univ.image (fun i : ZMod n ↦
      (cyclicShiftBlock n k (i * (k : ZMod n))).map π.toEmbedding) := by
  rw [wreath_def]
  ext S
  simp only [Finset.mem_image, Finset.mem_univ, true_and, map_perm_cyclicShiftBlock]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i - 1, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j + 1, ?_⟩
    simp

/-- Membership in `wreath n k π` via `π`-images of `cyclicShiftBlock`. -/
@[grind =]
theorem mem_wreath_iff_exists_cyclicShiftBlock {n k : ℕ} [NeZero n] {π : Equiv.Perm (ZMod n)}
    {S : Finset (ZMod n)} :
    S ∈ wreath n k π ↔
      ∃ i : ZMod n, (cyclicShiftBlock n k (i * (k : ZMod n))).map π.toEmbedding = S := by
  rw [wreath_eq_image_cyclicShiftBlock]
  simp

/-- Every member of `wreath n k π` has cardinality `k` when `k ≤ n`, so `wreath n k π` is a
subfamily of `(Finset.univ : Finset (ZMod n)).powersetCard k`. -/
theorem wreath_subset_powersetCard {n k : ℕ} [NeZero n] (hk : k ≤ n) (π : Equiv.Perm (ZMod n)) :
    wreath n k π ⊆ (Finset.univ : Finset (ZMod n)).powersetCard k := by
  intro S hS
  obtain ⟨i, rfl⟩ := mem_wreath_iff_exists_cyclicShiftBlock.mp hS
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, by rw [Finset.card_map, card_cyclicShiftBlock hk]⟩

/-- When `k ≤ n`, every member `S ∈ wreath n k π` has cardinality `k`. -/
theorem card_mem_wreath {n k : ℕ} [NeZero n] (hk : k ≤ n) {π : Equiv.Perm (ZMod n)}
    {S : Finset (ZMod n)} (hS : S ∈ wreath n k π) :
    #S = k :=
  (Finset.mem_powersetCard.mp (wreath_subset_powersetCard hk π hS)).2

/-! ### 2. Exact Wreath Cardinality and Hypothesis Sharpness -/

/-- Every permutation wreath on `ZMod n` (`n ≠ 0`) has cardinality at most `n`. -/
theorem card_wreath_le (n k : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) :
    #(wreath n k π) ≤ n := by
  rw [wreath_def]
  exact Finset.card_image_le.trans (by simp [ZMod.card])

private lemma card_image_mul_natCast {n k : ℕ} [NeZero n] :
    #(Finset.univ.image (fun i : ZMod n ↦ i * (k : ZMod n))) = n / Nat.gcd n k := by
  let H : AddSubgroup (ZMod n) := AddSubgroup.zmultiples (k : ZMod n)
  let S : Finset (ZMod n) := Finset.univ.filter (· ∈ H)
  have hS_eq : Finset.univ.image (fun i : ZMod n ↦ i * (k : ZMod n)) = S := by
    ext x
    simp only [S, H, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      AddSubgroup.mem_zmultiples_iff]
    rw [ZMod.exists]
    refine exists_congr fun m ↦ ?_
    rw [zsmul_eq_mul]
  rw [hS_eq]
  have hcard_sub : #S = Fintype.card ↥H := (Fintype.card_of_subtype S fun _ ↦ by simp [S]).symm
  rw [hcard_sub, ← Nat.card_eq_fintype_card, Nat.card_zmultiples,
    ZMod.addOrderOf_coe k (NeZero.ne n)]

/-- **Exact cardinality of a permutation wreath**: for all `1 ≤ k ≤ n` (`n ≠ 0`) and every
permutation `π : Equiv.Perm (ZMod n)`, `#(wreath n k π) = n / Nat.gcd n k`. -/
theorem card_wreath {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (π : Equiv.Perm (ZMod n)) :
    #(wreath n k π) = n / Nat.gcd n k := by
  rcases eq_or_lt_of_le hkn with hkn_eq | hkn'
  · subst k
    have hw : wreath n n π = {Finset.univ} := by
      rw [wreath_eq_image_cyclicShiftBlock]
      ext S
      simp only [Finset.mem_image, Finset.mem_univ, true_and, cyclicShiftBlock_self,
        Finset.map_univ_equiv, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [hw, Finset.card_singleton, Nat.gcd_self, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne n))]
  · have hinj : Function.Injective
        (fun a : ZMod n ↦ (cyclicShiftBlock n k a).map π.toEmbedding) :=
      (Finset.map_injective π.toEmbedding).comp (cyclicShiftBlock_injective hk1 hkn')
    have himg : wreath n k π =
        (Finset.univ.image (fun i : ZMod n ↦ i * (k : ZMod n))).image
          (fun a : ZMod n ↦ (cyclicShiftBlock n k a).map π.toEmbedding) := by
      rw [wreath_eq_image_cyclicShiftBlock, Finset.image_image]
      rfl
    rw [himg, Finset.card_image_of_injective _ hinj, card_image_mul_natCast]

/-- **Sharpness of `k ≤ n` in `Finset.card_wreath`**: at `(n, k) = (3, 4)` (`k > n`),
`#(wreath 3 4 (Equiv.refl (ZMod 3))) = 1 ≠ 3 = 3 / Nat.gcd 3 4`. -/
theorem card_wreath_three_four_ne :
    #(wreath 3 4 (Equiv.refl (ZMod 3))) ≠ 3 / Nat.gcd 3 4 := by
  decide

/-! ### 3. Coprime Shift Representation and the Central Catalan Specialization -/

/-- **Coprime shift representation**: when `Nat.Coprime n k`, `wreath n k π` equals the family of
all `n` unit-step cyclic intervals `{π(i + 1), …, π(i + k)}` (`i : ZMod n`). -/
theorem wreath_eq_image_shift_of_coprime {n k : ℕ} [NeZero n] (hcop : Nat.Coprime n k)
    (π : Equiv.Perm (ZMod n)) :
    wreath n k π = Finset.univ.image (fun i : ZMod n ↦
      (Finset.Icc 1 k).image (fun t : ℕ ↦ π (i + (t : ZMod n)))) := by
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime k hcop.symm
  rw [wreath_eq_image_cyclicShiftBlock]
  ext S
  simp only [Finset.mem_image, Finset.mem_univ, true_and, map_perm_cyclicShiftBlock]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i * (k : ZMod n), rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j * ((u⁻¹ : (ZMod n)ˣ) : ZMod n), ?_⟩
    have hmul : j * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (k : ZMod n) = j := by
      calc
        j * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (k : ZMod n)
            = j * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (u : ZMod n)) := by
              rw [mul_assoc, ZMod.coe_unitOfCoprime]
        _ = j * 1 := by rw [Units.inv_mul]
        _ = j := mul_one j
    rw [hmul]

/-- When `1 ≤ k ≤ n` and `Nat.Coprime n k`, every permutation wreath `wreath n k π` has exact
cardinality `n`. -/
theorem card_wreath_of_coprime {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hcop : Nat.Coprime n k) (π : Equiv.Perm (ZMod n)) :
    #(wreath n k π) = n := by
  rw [card_wreath hk1 hkn π, hcop.gcd_eq_one, Nat.div_one]

/-- For every `k : ℕ`, `2 * k + 1` and `k` are coprime. -/
theorem coprime_two_mul_add_one_right (k : ℕ) : Nat.Coprime (2 * k + 1) k := by
  rw [show 2 * k + 1 = k + (k + 1) by ring]
  exact (Nat.coprime_self_add_right.mpr
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k))).symm

/-- Unit-step cyclic shift representation of `wreath (2 * k + 1) k π` at the central odd
parameters `n = 2 * k + 1`. -/
theorem wreath_two_mul_add_one (k : ℕ) (π : Equiv.Perm (ZMod (2 * k + 1))) :
    wreath (2 * k + 1) k π = Finset.univ.image (fun i : ZMod (2 * k + 1) ↦
      (Finset.Icc 1 k).image (fun t : ℕ ↦ π (i + (t : ZMod (2 * k + 1))))) :=
  wreath_eq_image_shift_of_coprime (coprime_two_mul_add_one_right k) π

/-- For `1 ≤ k`, every permutation wreath `wreath (2 * k + 1) k π` has cardinality `2 * k + 1`. -/
theorem card_wreath_two_mul_add_one {k : ℕ} (hk : 1 ≤ k)
    (π : Equiv.Perm (ZMod (2 * k + 1))) :
    #(wreath (2 * k + 1) k π) = 2 * k + 1 :=
  card_wreath_of_coprime hk (by omega) (coprime_two_mul_add_one_right k) π

/-- **Catalan central odd binomial identity**: `(2 * k + 1) * catalan k = (2 * k + 1).choose k`
for every `k : ℕ`. -/
theorem _root_.Nat.two_mul_add_one_mul_catalan (k : ℕ) :
    (2 * k + 1) * catalan k = (2 * k + 1).choose k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
  calc
    (k + 1) * ((2 * k + 1) * catalan k)
        = (2 * k + 1) * ((k + 1) * catalan k) := by ring
    _ = (2 * k + 1) * k.centralBinom := by rw [succ_mul_catalan_eq_centralBinom]
    _ = (k + 1) * (2 * k + 1).choose k := by
      rw [Nat.centralBinom, Nat.add_one_mul_choose_eq, Nat.choose_symm_half, mul_comm]

/-! ### 4. Wreath Families, Wreath Decompositions, and Open Conjecture Statement -/

/-- A set family `ℱ` on `ZMod n` (`n ≠ 0`) is an `(n, k)`-*wreath* if `ℱ = wreath n k π` for some
permutation `π : Equiv.Perm (ZMod n)`. -/
def IsWreath (n k : ℕ) [NeZero n] (ℱ : Finset (Finset (ZMod n))) : Prop :=
  ∃ π : Equiv.Perm (ZMod n), ℱ = wreath n k π

/-- Definitional unfolding of `Finset.IsWreath`. -/
theorem isWreath_def (n k : ℕ) [NeZero n] (ℱ : Finset (Finset (ZMod n))) :
    IsWreath n k ℱ = (∃ π : Equiv.Perm (ZMod n), ℱ = wreath n k π) := rfl

/-- Characterization of `Finset.IsWreath`. -/
@[grind =]
theorem isWreath_iff {n k : ℕ} [NeZero n] {ℱ : Finset (Finset (ZMod n))} :
    IsWreath n k ℱ ↔ ∃ π : Equiv.Perm (ZMod n), ℱ = wreath n k π := Iff.rfl

/-- Every family `wreath n k π` is an `(n, k)`-wreath. -/
@[simp]
theorem isWreath_wreath (n k : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) :
    IsWreath n k (wreath n k π) :=
  ⟨π, rfl⟩

/-- When `k ≤ n`, every `(n, k)`-wreath is contained in `powersetCard k univ`. -/
theorem IsWreath.subset_powersetCard {n k : ℕ} [NeZero n] {ℱ : Finset (Finset (ZMod n))}
    (hℱ : IsWreath n k ℱ) (hk : k ≤ n) :
    ℱ ⊆ (Finset.univ : Finset (ZMod n)).powersetCard k := by
  obtain ⟨π, rfl⟩ := hℱ
  exact wreath_subset_powersetCard hk π

/-- Every `(n, k)`-wreath has cardinality `n / Nat.gcd n k` whenever `1 ≤ k ≤ n`. -/
theorem IsWreath.card_eq {n k : ℕ} [NeZero n] {ℱ : Finset (Finset (ZMod n))}
    (hℱ : IsWreath n k ℱ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    #ℱ = n / Nat.gcd n k := by
  obtain ⟨π, rfl⟩ := hℱ
  exact card_wreath hk1 hkn π

/-- A collection `𝒟` of set families on `ZMod n` (`n ≠ 0`) is a *wreath decomposition* of
`(Finset.univ : Finset (ZMod n)).powersetCard k` if every member of `𝒟` is an `(n, k)`-wreath,
distinct members of `𝒟` are disjoint, and `𝒟.biUnion id` equals `powersetCard k univ`. -/
def IsWreathDecomposition (n k : ℕ) [NeZero n]
    (𝒟 : Finset (Finset (Finset (ZMod n)))) : Prop :=
  (∀ ℱ ∈ 𝒟, IsWreath n k ℱ) ∧
    (𝒟 : Set (Finset (Finset (ZMod n)))).PairwiseDisjoint id ∧
    𝒟.biUnion id = (Finset.univ : Finset (ZMod n)).powersetCard k

/-- Definitional unfolding of `Finset.IsWreathDecomposition`. -/
theorem isWreathDecomposition_def (n k : ℕ) [NeZero n]
    (𝒟 : Finset (Finset (Finset (ZMod n)))) :
    IsWreathDecomposition n k 𝒟 =
      ((∀ ℱ ∈ 𝒟, IsWreath n k ℱ) ∧
        (𝒟 : Set (Finset (Finset (ZMod n)))).PairwiseDisjoint id ∧
        𝒟.biUnion id = (Finset.univ : Finset (ZMod n)).powersetCard k) := rfl

/-- Characterization of `Finset.IsWreathDecomposition`. -/
@[grind =]
theorem isWreathDecomposition_iff {n k : ℕ} [NeZero n]
    {𝒟 : Finset (Finset (Finset (ZMod n)))} :
    IsWreathDecomposition n k 𝒟 ↔
      (∀ ℱ ∈ 𝒟, IsWreath n k ℱ) ∧
        (𝒟 : Set (Finset (Finset (ZMod n)))).PairwiseDisjoint id ∧
        𝒟.biUnion id = (Finset.univ : Finset (ZMod n)).powersetCard k := Iff.rfl

/-- Exact counting identity for a wreath decomposition: for `1 ≤ k ≤ n`,
`#𝒟 * (n / Nat.gcd n k) = n.choose k`. -/
theorem IsWreathDecomposition.card_mul_eq_choose {n k : ℕ} [NeZero n]
    {𝒟 : Finset (Finset (Finset (ZMod n)))} (h𝒟 : IsWreathDecomposition n k 𝒟)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    #𝒟 * (n / Nat.gcd n k) = n.choose k := by
  have hbi : #(𝒟.biUnion id) = n.choose k := by
    rw [h𝒟.2.2, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  rw [Finset.card_biUnion h𝒟.2.1] at hbi
  have hsum : ∑ ℱ ∈ 𝒟, #ℱ = #𝒟 * (n / Nat.gcd n k) := by
    calc
      ∑ ℱ ∈ 𝒟, #ℱ = ∑ _ℱ ∈ 𝒟, (n / Nat.gcd n k) :=
        Finset.sum_congr rfl fun ℱ hℱ ↦ (h𝒟.1 ℱ hℱ).card_eq hk1 hkn
      _ = #𝒟 * (n / Nat.gcd n k) := by simp
  exact hsum.symm.trans hbi

/-- At the central odd parameters `n = 2 * k + 1` (`1 ≤ k`), every wreath decomposition of
`powersetCard k univ` consists of exactly `catalan k` wreaths. -/
theorem IsWreathDecomposition.card_eq_catalan {k : ℕ} (hk : 1 ≤ k)
    {𝒟 : Finset (Finset (Finset (ZMod (2 * k + 1))))}
    (h𝒟 : IsWreathDecomposition (2 * k + 1) k 𝒟) :
    #𝒟 = catalan k := by
  have hmul := h𝒟.card_mul_eq_choose hk (by omega)
  rw [(coprime_two_mul_add_one_right k).gcd_eq_one, Nat.div_one,
    ← Nat.two_mul_add_one_mul_catalan, mul_comm #𝒟] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2 * k)) hmul

/-- The pointwise **Baranyai–Katona Wreath Conjecture** at `(n, k)` (`n ≠ 0`):
`(Finset.univ : Finset (ZMod n)).powersetCard k` admits a wreath decomposition. -/
def WreathConjectureAt (n k : ℕ) [NeZero n] : Prop :=
  ∃ 𝒟 : Finset (Finset (Finset (ZMod n))), IsWreathDecomposition n k 𝒟

/-- Definitional unfolding of `Finset.WreathConjectureAt`. -/
theorem wreathConjectureAt_def (n k : ℕ) [NeZero n] :
    WreathConjectureAt n k =
      (∃ 𝒟 : Finset (Finset (Finset (ZMod n))), IsWreathDecomposition n k 𝒟) := rfl

/-- Characterization of `Finset.WreathConjectureAt`. -/
@[grind =]
theorem wreathConjectureAt_iff (n k : ℕ) [NeZero n] :
    WreathConjectureAt n k ↔
      ∃ 𝒟 : Finset (Finset (Finset (ZMod n))), IsWreathDecomposition n k 𝒟 := Iff.rfl

/-- The **Baranyai–Katona Wreath Conjecture** (Baranyai 1974; Katona 1991): for all `n, k : ℕ`
with `n ≠ 0` and `1 ≤ k ≤ n`, `(Finset.univ : Finset (ZMod n)).powersetCard k` admits a
decomposition into pairwise disjoint `(n, k)`-wreaths. -/
def WreathConjecture : Prop :=
  ∀ (n k : ℕ) [NeZero n], 1 ≤ k → k ≤ n → WreathConjectureAt n k

/-- Definitional unfolding of `Finset.WreathConjecture`. -/
theorem wreathConjecture_def :
    WreathConjecture =
      (∀ (n k : ℕ) [NeZero n], 1 ≤ k → k ≤ n → WreathConjectureAt n k) := rfl

/-- Equivalent `m + 1`-indexed formulation of `Finset.WreathConjecture` avoiding explicit
`[NeZero n]` quantification. -/
theorem wreathConjecture_iff_succ :
    WreathConjecture ↔ ∀ m k : ℕ, 1 ≤ k → k ≤ m + 1 → WreathConjectureAt (m + 1) k := by
  constructor
  · intro h m k hk1 hkm
    exact h (m + 1) k hk1 hkm
  · intro h n k hnz hk1 hkn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnz.out
    exact h m k hk1 hkn

/-- Conditional enumeration under `Finset.WreathConjecture`: for all `1 ≤ k ≤ n` (`n ≠ 0`), there
exists a wreath decomposition `𝒟` of `powersetCard k univ` with
`#𝒟 * (n / Nat.gcd n k) = n.choose k`. -/
theorem exists_isWreathDecomposition_card_mul_eq_choose_of_wreathConjecture
    (hconj : WreathConjecture) {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ 𝒟 : Finset (Finset (Finset (ZMod n))),
      IsWreathDecomposition n k 𝒟 ∧ #𝒟 * (n / Nat.gcd n k) = n.choose k := by
  obtain ⟨𝒟, h𝒟⟩ := hconj n k hk1 hkn
  exact ⟨𝒟, h𝒟, h𝒟.card_mul_eq_choose hk1 hkn⟩

/-- Conditional central odd specialization under `Finset.WreathConjecture`: for every `1 ≤ k`,
`powersetCard k univ` on `ZMod (2 * k + 1)` admits a wreath decomposition into `catalan k`
wreaths. -/
theorem exists_catalan_wreaths_of_wreathConjecture (hconj : WreathConjecture) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ 𝒟 : Finset (Finset (Finset (ZMod (2 * k + 1)))),
      IsWreathDecomposition (2 * k + 1) k 𝒟 ∧ #𝒟 = catalan k := by
  obtain ⟨𝒟, h𝒟⟩ := hconj (2 * k + 1) k hk (by omega)
  exact ⟨𝒟, h𝒟, h𝒟.card_eq_catalan hk⟩

/-! ### 5. Covering-to-Decomposition Rigidity -/

private lemma pairwiseDisjoint_of_card_biUnion_eq_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (heq : #(s.biUnion f) = ∑ i ∈ s, #(f i)) :
    (s : Set ι).PairwiseDisjoint f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has] at heq
    have hle : #(s.biUnion f) ≤ ∑ i ∈ s, #(f i) := Finset.card_biUnion_le
    have hinter := Finset.card_union_add_card_inter (f a) (s.biUnion f)
    have hdisj : Disjoint (f a) (s.biUnion f) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have heq' : #(s.biUnion f) = ∑ i ∈ s, #(f i) := by omega
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem has]
    exact ⟨ih heq', fun b hb ↦ hdisj.mono_right (Finset.subset_biUnion_of_mem f hb)⟩

/-- **Covering-to-disjointness rigidity**: if `Fintype.card ι * (n / Nat.gcd n k) = n.choose k`
(`1 ≤ k ≤ n`) and the wreaths `wreath n k (π i)` cover `powersetCard k univ`, then the indexed
family `i ↦ wreath n k (π i)` is pairwise disjoint on `Set.univ`. -/
theorem pairwiseDisjoint_wreath_of_biUnion_eq {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ι : Type*} [Fintype ι] (π : ι → Equiv.Perm (ZMod n))
    (hcard : Fintype.card ι * (n / Nat.gcd n k) = n.choose k)
    (hcov : (Finset.univ : Finset ι).biUnion (fun i ↦ wreath n k (π i)) =
      (Finset.univ : Finset (ZMod n)).powersetCard k) :
    (Set.univ : Set ι).PairwiseDisjoint (fun i ↦ wreath n k (π i)) := by
  have hbi : #((Finset.univ : Finset ι).biUnion (fun i ↦ wreath n k (π i))) =
      ∑ i : ι, #(wreath n k (π i)) := by
    rw [hcov, Finset.card_powersetCard, Finset.card_univ, ZMod.card, ← hcard]
    symm
    calc
      ∑ i : ι, #(wreath n k (π i)) = ∑ _i : ι, (n / Nat.gcd n k) :=
        Finset.sum_congr rfl fun i _ ↦ card_wreath hk1 hkn (π i)
      _ = Fintype.card ι * (n / Nat.gcd n k) := by simp
  simpa using pairwiseDisjoint_of_card_biUnion_eq_sum Finset.univ (fun i ↦ wreath n k (π i)) hbi

/-- **Covering-to-injectivity rigidity**: under the exact-count covering hypotheses, distinct
indices `i ≠ j` yield distinct wreaths `wreath n k (π i) ≠ wreath n k (π j)`. -/
theorem injective_wreath_of_biUnion_eq {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ι : Type*} [Fintype ι] (π : ι → Equiv.Perm (ZMod n))
    (hcard : Fintype.card ι * (n / Nat.gcd n k) = n.choose k)
    (hcov : (Finset.univ : Finset ι).biUnion (fun i ↦ wreath n k (π i)) =
      (Finset.univ : Finset (ZMod n)).powersetCard k) :
    Function.Injective (fun i ↦ wreath n k (π i)) := by
  have hpd := pairwiseDisjoint_wreath_of_biUnion_eq hk1 hkn π hcard hcov
  intro i j hij
  by_contra hne
  have hdisj_ij : Disjoint (wreath n k (π i)) (wreath n k (π j)) :=
    hpd (Set.mem_univ i) (Set.mem_univ j) hne
  dsimp only at hij
  rw [hij] at hdisj_ij
  have hemp : wreath n k (π j) = ∅ := disjoint_self.mp hdisj_ij
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hgcd_le : Nat.gcd n k ≤ n := Nat.le_of_dvd hn_pos (Nat.gcd_dvd_left n k)
  have hgcd_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k hn_pos
  have hdiv_pos : 0 < n / Nat.gcd n k := Nat.div_pos hgcd_le hgcd_pos
  have hcard_j := card_wreath hk1 hkn (π j)
  rw [hemp, Finset.card_empty] at hcard_j
  omega

/-- **Covering-to-decomposition rigidity**: if `Fintype.card ι * (n / Nat.gcd n k) = n.choose k`
(`1 ≤ k ≤ n`) and `⋃ i, wreath n k (π i) = powersetCard k univ`, then the image collection
`Finset.univ.image (fun i ↦ wreath n k (π i))` is a wreath decomposition. -/
theorem isWreathDecomposition_image_of_biUnion_eq {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (hkn : k ≤ n) {ι : Type*} [Fintype ι] (π : ι → Equiv.Perm (ZMod n))
    (hcard : Fintype.card ι * (n / Nat.gcd n k) = n.choose k)
    (hcov : (Finset.univ : Finset ι).biUnion (fun i ↦ wreath n k (π i)) =
      (Finset.univ : Finset (ZMod n)).powersetCard k) :
    IsWreathDecomposition n k (Finset.univ.image (fun i ↦ wreath n k (π i))) := by
  have hpd := pairwiseDisjoint_wreath_of_biUnion_eq hk1 hkn π hcard hcov
  refine ⟨?_, ?_, ?_⟩
  · intro ℱ hℱ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hℱ
    exact isWreath_wreath n k (π i)
  · intro ℱ₁ hℱ₁ ℱ₂ hℱ₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hℱ₁ hℱ₂
    obtain ⟨i, _, rfl⟩ := hℱ₁
    obtain ⟨j, _, rfl⟩ := hℱ₂
    exact hpd (Set.mem_univ i) (Set.mem_univ j)
      (fun hij ↦ hne (congrArg (fun x ↦ wreath n k (π x)) hij))
  · rw [← hcov]
    ext S
    simp

/-- Under the exact-count covering hypotheses, the image wreath decomposition has cardinality
`Fintype.card ι`. -/
theorem card_image_wreath_of_biUnion_eq {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ι : Type*} [Fintype ι] (π : ι → Equiv.Perm (ZMod n))
    (hcard : Fintype.card ι * (n / Nat.gcd n k) = n.choose k)
    (hcov : (Finset.univ : Finset ι).biUnion (fun i ↦ wreath n k (π i)) =
      (Finset.univ : Finset (ZMod n)).powersetCard k) :
    #(Finset.univ.image (fun i ↦ wreath n k (π i))) = Fintype.card ι := by
  rw [Finset.card_image_of_injective _ (injective_wreath_of_biUnion_eq hk1 hkn π hcard hcov),
    Finset.card_univ]

/-- **Covering criterion for `WreathConjectureAt`**: exhibiting an `ι`-indexed family of
permutations `π` with `Fintype.card ι * (n / Nat.gcd n k) = n.choose k` (`1 ≤ k ≤ n`) whose wreaths
cover `powersetCard k univ` proves `WreathConjectureAt n k`. -/
theorem wreathConjectureAt_of_biUnion_eq {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ι : Type*} [Fintype ι] (π : ι → Equiv.Perm (ZMod n))
    (hcard : Fintype.card ι * (n / Nat.gcd n k) = n.choose k)
    (hcov : (Finset.univ : Finset ι).biUnion (fun i ↦ wreath n k (π i)) =
      (Finset.univ : Finset (ZMod n)).powersetCard k) :
    WreathConjectureAt n k :=
  ⟨Finset.univ.image (fun i ↦ wreath n k (π i)),
    isWreathDecomposition_image_of_biUnion_eq hk1 hkn π hcard hcov⟩

/-! ### 6. Complementation Duality, Unconditional Base Cases, and Small Witnesses -/

/-- For `k ≤ n` (`n ≠ 0`), the complement of `cyclicShiftBlock n k a` in `ZMod n` is the
contiguous block `cyclicShiftBlock n (n - k) (a + k)`. -/
theorem compl_cyclicShiftBlock {n k : ℕ} [NeZero n] (hk : k ≤ n) (a : ZMod n) :
    (cyclicShiftBlock n k a)ᶜ = cyclicShiftBlock n (n - k) (a + (k : ZMod n)) := by
  have hdisj : Disjoint (cyclicShiftBlock n k a)
      (cyclicShiftBlock n (n - k) (a + (k : ZMod n))) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨t, ⟨ht1, htk⟩, rfl⟩ := mem_cyclicShiftBlock.mp hx₁
    obtain ⟨s, ⟨hs1, hsnk⟩, hsEq⟩ := mem_cyclicShiftBlock.mp hx₂
    have hks : (k : ZMod n) + (s : ZMod n) = ((k + s : ℕ) : ZMod n) := by push_cast; rfl
    have hEq : ((k + s : ℕ) : ZMod n) = (t : ZMod n) :=
      add_left_cancel (by rw [← hks, ← add_assoc, hsEq])
    have hks_eq := natCast_eq_iff_of_one_le_le (by omega) (by omega) ht1 (htk.trans hk) hEq
    omega
  have hunion : cyclicShiftBlock n k a ∪ cyclicShiftBlock n (n - k) (a + (k : ZMod n)) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, card_cyclicShiftBlock hk,
      card_cyclicShiftBlock (Nat.sub_le n k), Nat.add_sub_of_le hk, ZMod.card]
  ext x
  rw [Finset.mem_compl]
  constructor
  · intro hxnot
    have hxuniv : x ∈ cyclicShiftBlock n k a ∪ cyclicShiftBlock n (n - k) (a + (k : ZMod n)) := by
      rw [hunion]
      exact Finset.mem_univ x
    exact (Finset.mem_union.mp hxuniv).resolve_left hxnot
  · intro hx₂ hx₁
    exact Finset.disjoint_left.mp hdisj hx₁ hx₂

private lemma compl_map_perm {n : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n))
    (A : Finset (ZMod n)) :
    (A.map π.toEmbedding)ᶜ = Aᶜ.map π.toEmbedding := by
  ext y
  obtain ⟨x, rfl⟩ := π.surjective y
  simp

/-- **Permutation-preserving complementation of wreaths**: for `k ≤ n` (`n ≠ 0`) and every
`π : Equiv.Perm (ZMod n)`, complementing every set in `wreath n k π` produces `wreath n (n - k) π`
for the exact same permutation `π`. -/
theorem image_compl_wreath {n k : ℕ} [NeZero n] (hk : k ≤ n) (π : Equiv.Perm (ZMod n)) :
    (wreath n k π).image compl = wreath n (n - k) π := by
  have hcast_sub : ((n - k : ℕ) : ZMod n) = -(k : ZMod n) := by
    rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]
  rw [wreath_eq_image_cyclicShiftBlock, wreath_eq_image_cyclicShiftBlock, Finset.image_image]
  ext S
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, compl_map_perm,
    compl_cyclicShiftBlock hk]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨-(i + 1), ?_⟩
    congr 2
    rw [hcast_sub]
    ring
  · rintro ⟨j, rfl⟩
    refine ⟨-(j + 1), ?_⟩
    congr 2
    rw [hcast_sub]
    ring

private lemma image_compl_powersetCard_univ {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    ((Finset.univ : Finset (ZMod n)).powersetCard k).image compl =
      (Finset.univ : Finset (ZMod n)).powersetCard (n - k) := by
  ext S
  simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨T, rfl, rfl⟩
    rw [Finset.card_compl, Fintype.card_eq_nat_card, Nat.card_zmod]
  · intro hS
    refine ⟨Sᶜ, ?_, compl_compl S⟩
    rw [Finset.card_compl, Fintype.card_eq_nat_card, Nat.card_zmod, hS]
    omega

private lemma wreathConjectureAt_sub_of_lt {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k < n)
    (h : WreathConjectureAt n k) :
    WreathConjectureAt n (n - k) := by
  classical
  obtain ⟨𝒟, h𝒟⟩ := h
  let π : ↥𝒟 → Equiv.Perm (ZMod n) := fun ℱ ↦ (h𝒟.1 ℱ.val ℱ.property).choose
  have hπ : ∀ ℱ : ↥𝒟, ℱ.val = wreath n k (π ℱ) := fun ℱ ↦ (h𝒟.1 ℱ.val ℱ.property).choose_spec
  refine wreathConjectureAt_of_biUnion_eq (by omega) (Nat.sub_le n k) π ?_ ?_
  · have hgcd : Nat.gcd n (n - k) = Nat.gcd n k := Nat.gcd_self_sub_right hkn.le
    rw [Fintype.card_coe, hgcd, h𝒟.card_mul_eq_choose hk1 hkn.le, Nat.choose_symm hkn.le]
  · calc
      (Finset.univ : Finset ↥𝒟).biUnion (fun ℱ ↦ wreath n (n - k) (π ℱ))
          = (Finset.univ : Finset ↥𝒟).biUnion (fun ℱ ↦ ℱ.val.image compl) := by
            refine Finset.biUnion_congr rfl fun ℱ _ ↦ ?_
            rw [hπ ℱ, image_compl_wreath hkn.le]
      _ = (𝒟.biUnion id).image compl := by
        ext S
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Subtype.exists,
          id_eq]
        constructor
        · rintro ⟨ℱ, hℱ, T, hT, rfl⟩
          exact ⟨T, ⟨ℱ, hℱ, hT⟩, rfl⟩
        · rintro ⟨T, ⟨ℱ, hℱ, hT⟩, rfl⟩
          exact ⟨ℱ, hℱ, T, hT, rfl⟩
      _ = ((Finset.univ : Finset (ZMod n)).powersetCard k).image compl := by rw [h𝒟.2.2]
      _ = (Finset.univ : Finset (ZMod n)).powersetCard (n - k) :=
        image_compl_powersetCard_univ hkn.le

/-- **Complementation duality**: for `1 ≤ k < n` (`n ≠ 0`), `WreathConjectureAt n (n - k)` holds
if and only if `WreathConjectureAt n k` holds. -/
theorem wreathConjectureAt_sub_iff {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k < n) :
    WreathConjectureAt n (n - k) ↔ WreathConjectureAt n k := by
  constructor
  · intro h
    simpa [Nat.sub_sub_self hkn.le] using
      wreathConjectureAt_sub_of_lt (by omega) (by omega) h
  · exact wreathConjectureAt_sub_of_lt hk1 hkn

/-- **Unconditional `k = 1` base case**: `WreathConjectureAt n 1` holds for every `n ≠ 0`. -/
theorem wreathConjectureAt_one (n : ℕ) [NeZero n] :
    WreathConjectureAt n 1 := by
  refine ⟨{wreath n 1 (Equiv.refl (ZMod n))}, ?_, ?_, ?_⟩
  · intro ℱ hℱ
    rw [Finset.mem_singleton] at hℱ
    exact hℱ ▸ isWreath_wreath n 1 (Equiv.refl (ZMod n))
  · simp
  · rw [Finset.singleton_biUnion, id_eq, wreath_eq_image_cyclicShiftBlock]
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_one, mul_one,
      cyclicShiftBlock_one, Equiv.refl_toEmbedding, Finset.map_singleton,
      Function.Embedding.refl_apply, Finset.mem_powersetCard, Finset.subset_univ,
      Finset.card_eq_one]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x - 1, by simp⟩

/-- **Unconditional `k = n` base case**: `WreathConjectureAt n n` holds for every `n ≠ 0`. -/
theorem wreathConjectureAt_self (n : ℕ) [NeZero n] :
    WreathConjectureAt n n := by
  refine ⟨{wreath n n (Equiv.refl (ZMod n))}, ?_, ?_, ?_⟩
  · intro ℱ hℱ
    rw [Finset.mem_singleton] at hℱ
    exact hℱ ▸ isWreath_wreath n n (Equiv.refl (ZMod n))
  · simp
  · rw [Finset.singleton_biUnion, id_eq, wreath_eq_image_cyclicShiftBlock]
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, cyclicShiftBlock_self,
      Finset.map_univ_equiv, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨_, rfl⟩
      simp [ZMod.card]
    · intro hcard
      exact ⟨0, (Finset.eq_univ_of_card S (hcard.trans (ZMod.card n).symm)).symm⟩

/-- **Unconditional `k = n - 1` case**: `WreathConjectureAt n (n - 1)` holds for every `n ≥ 2`. -/
theorem wreathConjectureAt_pred (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    WreathConjectureAt n (n - 1) :=
  (wreathConjectureAt_sub_iff (n := n) (k := 1) le_rfl (by omega)).mpr (wreathConjectureAt_one n)

private def wreathPermFourTwo : Fin 3 → Equiv.Perm (ZMod 4)
  | 0 => Equiv.refl (ZMod 4)
  | 1 => Equiv.swap 2 3
  | 2 => Equiv.swap 1 3

/-- **Explicit non-coprime decomposition at `(n, k) = (4, 2)`** (`gcd 4 2 = 2`):
`powersetCard 2 univ` on `ZMod 4` decomposes into `3` disjoint `2`-element wreaths. -/
theorem wreathConjectureAt_four_two : WreathConjectureAt 4 2 :=
  wreathConjectureAt_of_biUnion_eq (by decide) (by decide) wreathPermFourTwo
    (by decide) (by decide)

private def wreathPermFiveTwo : Fin 2 → Equiv.Perm (ZMod 5)
  | 0 => Equiv.refl (ZMod 5)
  | 1 => Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3

/-- **Explicit Catalan tight-cycle decomposition at `(n, k) = (5, 2)`** (`n = 2 * 2 + 1`,
`catalan 2 = 2`): `powersetCard 2 univ` on `ZMod 5` decomposes into `2` disjoint `5`-element
wreaths. -/
theorem wreathConjectureAt_five_two : WreathConjectureAt 5 2 :=
  wreathConjectureAt_of_biUnion_eq (by decide) (by decide) wreathPermFiveTwo
    (by decide) (by decide)

/-- **Explicit dual tight-cycle decomposition at `(n, k) = (5, 3)`**: `powersetCard 3 univ` on
`ZMod 5` decomposes into `2` disjoint `5`-element wreaths. -/
theorem wreathConjectureAt_five_three : WreathConjectureAt 5 3 :=
  (wreathConjectureAt_sub_iff (n := 5) (k := 2) (by decide) (by decide)).mpr
    wreathConjectureAt_five_two

end Finset
