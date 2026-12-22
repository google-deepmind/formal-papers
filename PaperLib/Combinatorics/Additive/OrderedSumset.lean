module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier

/-!
# Ordered Sumsets, Finite Arithmetic Progressions, and Nathanson's Inverse Theorem

This module develops sumset extrema, Cauchy–Davenport-type lower bounds in linearly ordered
cancellative commutative monoids, positive-step characterizations of `Finset.IsArithProgression`,
Nathanson's inverse theorem for ordered sumsets, exact doubling formulas for singly punctured
discrete intervals, and a cyclic torsion sharpness counterexample in `ZMod 4`:

1. **Sumset extrema and ordered sumset lower bounds**: for nonempty finite subsets `A, B` of a
   linearly ordered commutative additive monoid, `(A + B).min'` and `(A + B).max'` split additively
   (`Finset.min'_add`, `Finset.max'_add`). Under order cancellation,
   `A.card + B.card ≤ (A + B).card + 1` (`Finset.card_add_card_le_card_add_succ`,
   `Finset.card_add_card_sub_one_le_card_add`), `2 * A.card - 1 ≤ (A + A).card`
   (`Finset.two_mul_card_sub_one_le_card_add_self`), and by induction
   `n * A.card - (n - 1) ≤ (n • A).card` for `1 ≤ n` (`Finset.mul_card_sub_pred_le_card_nsmul`).
2. **Ordered characterizations of `Finset.IsArithProgression`**: every nonempty arithmetic
   progression in a linearly ordered cancellative commutative additive monoid satisfies
   `(A + A).card = 2 * A.card - 1` (`Finset.IsArithProgression.card_add_self`); positive-step
   normal forms in linearly ordered abelian groups (`Finset.isArithProgression_of_card_le_two`,
   `Finset.isArithProgression_iff_card_le_one_or_pos`) and on `ℕ`
   (`Finset.isArithProgression_nat_of_card_le_two`, `Finset.isArithProgression_nat_iff`), together
   with integer-cast invariance (`Finset.isArithProgression_image_natCast_int_iff`).
3. **Nathanson's inverse theorem for ordered sumsets**: in a linearly ordered abelian group, if
   `2 ≤ A.card`, `2 ≤ B.card`, and `(A + B).card = A.card + B.card - 1`, uniqueness of
   `Finset.orderEmbOfFin` across synchronized monotone lattice paths yields a common positive step
   `0 < d` representing both `A` and `B` (`Finset.exists_pos_common_diff_of_card_add_eq`). This
   gives `(A + A).card = 2 * A.card - 1 ↔ A.IsArithProgression`
   (`Finset.card_add_self_eq_iff_isArithProgression`) and the non-progression stability jump
   `2 * A.card ≤ (A + A).card` (`Finset.two_mul_card_le_card_add_self_of_not_isArithProgression`),
   together with their `ℕ` counterparts (`Finset.card_add_self_eq_iff_isArithProgression_nat`,
   `Finset.two_mul_card_le_card_add_self_of_not_isArithProgression_nat`).
4. **Punctured discrete intervals and torsion sharpness**: for `(Finset.range (k + 1)).erase m`,
   non-progression proofs (`Finset.not_isArithProgression_range_succ_erase`,
   `Finset.two_mul_le_card_add_self_range_succ_erase`), exact sumset trichotomy across interior,
   top-adjacent, and bottom-adjacent punctures (`Finset.add_self_range_succ_erase_of_interior`,
   `Finset.add_self_range_succ_erase_pred`, `Finset.add_self_range_succ_erase_one`), and failure of
   `2 * A.card - 1 ≤ (A + A).card` for `{0, 1, 2} ⊆ ZMod 4`
   (`ZMod.card_add_self_lt_two_mul_card_sub_one_four`).

## Main declarations

- `Finset.min'_add`, `Finset.max'_add`: sumset minimum and maximum in linearly ordered commutative
  additive monoids.
- `Finset.card_add_card_le_card_add_succ`, `Finset.card_add_card_sub_one_le_card_add`,
  `Finset.two_mul_card_sub_one_le_card_add_self`, `Finset.mul_card_sub_pred_le_card_nsmul`:
  two-summand, doubling, and iterated sumset lower bounds in linearly ordered cancellative
  commutative additive monoids.
- `Finset.IsArithProgression.card_add_self`, `Finset.isArithProgression_of_card_le_two`,
  `Finset.isArithProgression_iff_card_le_one_or_pos`,
  `Finset.isArithProgression_nat_of_card_le_two`, `Finset.isArithProgression_nat_iff`,
  `Finset.isArithProgression_image_natCast_int_iff`: forward doubling equality and positive-step
  characterizations of finite arithmetic progressions.
- `Finset.exists_pos_common_diff_of_card_add_eq`, `Finset.card_add_self_eq_iff_isArithProgression`,
  `Finset.two_mul_card_le_card_add_self_of_not_isArithProgression`,
  `Finset.card_add_self_eq_iff_isArithProgression_nat`,
  `Finset.two_mul_card_le_card_add_self_of_not_isArithProgression_nat`: Nathanson's inverse theorem
  and non-progression doubling bounds over linearly ordered abelian groups and `ℕ`.
- `Finset.card_range_succ_erase`, `Finset.min'_range_succ_erase`, `Finset.max'_range_succ_erase`,
  `Finset.not_isArithProgression_range_succ_erase`,
  `Finset.two_mul_le_card_add_self_range_succ_erase`,
  `Finset.add_self_range_succ_erase_of_interior`,
  `Finset.card_add_self_range_succ_erase_of_interior`,
  `Finset.add_self_range_succ_erase_pred`, `Finset.card_add_self_range_succ_erase_pred`,
  `Finset.add_self_range_succ_erase_one`, `Finset.card_add_self_range_succ_erase_one`,
  `ZMod.card_add_self_lt_two_mul_card_sub_one_four`: punctured discrete intervals and `ZMod 4`
  torsion counterexample.

## References

* Lingfei Jin, Liming Ma, Chaoping Xing, Haiyan Zhou, *New families of non-Reed-Solomon MDS
  codes*, arXiv:2411.14779 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finset

/-! ### Extremal elements and ordered sumset lower bounds -/

section OrderedMonoidExtrema

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M] [DecidableEq M]

/-- In a linearly ordered commutative additive monoid, the minimum of the pointwise sumset of two
nonempty finite subsets equals the sum of their minima. -/
theorem min'_add {A B : Finset M} (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + B).min' (hA.add hB) = A.min' hA + B.min' hB := by
  refine le_antisymm (min'_le _ _ (add_mem_add (min'_mem A hA) (min'_mem B hB))) ?_
  rw [le_min'_iff]
  intro x hx
  rcases mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact add_le_add (min'_le A a ha) (min'_le B b hb)

/-- In a linearly ordered commutative additive monoid, the maximum of the pointwise sumset of two
nonempty finite subsets equals the sum of their maxima. -/
theorem max'_add {A B : Finset M} (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + B).max' (hA.add hB) = A.max' hA + B.max' hB := by
  refine le_antisymm ?_ (le_max' _ _ (add_mem_add (max'_mem A hA) (max'_mem B hB)))
  rw [max'_le_iff]
  intro x hx
  rcases mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact add_le_add (le_max' A a ha) (le_max' B b hb)

end OrderedMonoidExtrema

section OrderedCancelMonoidBounds

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
  [DecidableEq M]

/-- In a linearly ordered cancellative commutative additive monoid, any two nonempty finite subsets
`A` and `B` satisfy `A.card + B.card ≤ (A + B).card + 1`. -/
theorem card_add_card_le_card_add_succ {A B : Finset M} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + 1 := by
  set S₁ : Finset M := A + {B.min' hB}
  set S₂ : Finset M := {A.max' hA} + B
  have hsub : S₁ ∪ S₂ ⊆ A + B := by
    intro x hx
    simp only [S₁, S₂, mem_union, mem_add, mem_singleton] at hx ⊢
    rcases hx with ⟨a, ha, _, rfl, rfl⟩ | ⟨_, rfl, b, hb, rfl⟩
    · exact ⟨a, ha, B.min' hB, min'_mem B hB, rfl⟩
    · exact ⟨A.max' hA, max'_mem A hA, b, hb, rfl⟩
  have hinter : S₁ ∩ S₂ = {A.max' hA + B.min' hB} := by
    ext x
    simp only [S₁, S₂, mem_inter, mem_add, mem_singleton, exists_eq_left]
    refine ⟨fun ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩ ↦ ?_,
      fun hx ↦ ⟨⟨A.max' hA, max'_mem A hA, hx.symm⟩, ⟨B.min' hB, min'_mem B hB, hx.symm⟩⟩⟩
    exact le_antisymm (hax ▸ add_le_add (le_max' A a ha) le_rfl)
      (hbx ▸ add_le_add le_rfl (min'_le B b hb))
  calc A.card + B.card
      = S₁.card + S₂.card := by
        rw [card_add_singleton A (B.min' hB), card_singleton_add (A.max' hA) B]
    _ = (S₁ ∪ S₂).card + (S₁ ∩ S₂).card := (card_union_add_card_inter S₁ S₂).symm
    _ = (S₁ ∪ S₂).card + 1 := by rw [hinter, card_singleton]
    _ ≤ (A + B).card + 1 := Nat.add_le_add_right (card_le_card hsub) 1

/-- In a linearly ordered cancellative commutative additive monoid, any two nonempty finite subsets
`A` and `B` satisfy `A.card + B.card - 1 ≤ (A + B).card`. -/
theorem card_add_card_sub_one_le_card_add {A B : Finset M} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (A + B).card := by
  have h := card_add_card_le_card_add_succ hA hB
  omega

/-- In a linearly ordered cancellative commutative additive monoid, every finite subset `A`
satisfies `2 * A.card - 1 ≤ (A + A).card`. -/
theorem two_mul_card_sub_one_le_card_add_self (A : Finset M) :
    2 * A.card - 1 ≤ (A + A).card := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have h := card_add_card_le_card_add_succ hA hA
    omega

/-- In a linearly ordered cancellative commutative additive monoid, for every `1 ≤ n` and every
nonempty finite subset `A`, the `n`-fold sumset satisfies `n * A.card - (n - 1) ≤ (n • A).card`. -/
theorem mul_card_sub_pred_le_card_nsmul {n : ℕ} (hn : 1 ≤ n) {A : Finset M} (hA : A.Nonempty) :
    n * A.card - (n - 1) ≤ (n • A).card := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [one_nsmul]
    omega
  | succ k hk ih =>
    have hcard : 1 ≤ A.card := hA.card_pos
    have hkA : k ≤ k * A.card := Nat.le_mul_of_pos_right k hcard
    have hstep : (k • A).card + A.card ≤ ((k + 1) • A).card + 1 := by
      rw [succ_nsmul]
      exact card_add_card_le_card_add_succ hA.nsmul hA
    have hmul : (k + 1) * A.card = k * A.card + A.card := Nat.succ_mul k A.card
    omega

end OrderedCancelMonoidBounds

/-! ### Ordered characterizations of `Finset.IsArithProgression` -/

section OrderedCancelMonoidMono

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]

private lemma add_lt_add_left_of_lt {x y : M} (h : x < y) (z : M) : z + x < z + y :=
  lt_of_le_of_ne (add_le_add le_rfl h.le) fun heq ↦ h.ne (add_left_cancel heq)

private lemma strictMono_add_nsmul_of_pos (a : M) {d : M} (hd : 0 < d) :
    StrictMono (fun k : ℕ ↦ a + k • d) := by
  have hpos : ∀ m : ℕ, 1 ≤ m → 0 < m • d := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using hd
    | succ m _ ih =>
      rw [succ_nsmul]
      exact ih.trans (by simpa using add_lt_add_left_of_lt hd (m • d))
  intro i j hij
  have hsub : 1 ≤ j - i := by omega
  have hj : j = i + (j - i) := (Nat.add_sub_of_le hij.le).symm
  calc a + i • d
      = (a + i • d) + 0 := (add_zero _).symm
    _ < (a + i • d) + (j - i) • d := add_lt_add_left_of_lt (hpos (j - i) hsub) (a + i • d)
    _ = a + (i + (j - i)) • d := by rw [add_assoc, ← add_nsmul]
    _ = a + j • d := by rw [← hj]

private lemma strictAnti_add_nsmul_of_neg (a : M) {d : M} (hd : d < 0) :
    StrictAnti (fun k : ℕ ↦ a + k • d) := by
  have hneg : ∀ m : ℕ, 1 ≤ m → m • d < 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using hd
    | succ m _ ih =>
      rw [succ_nsmul]
      have hlt : m • d + d < m • d := by simpa using add_lt_add_left_of_lt hd (m • d)
      exact hlt.trans ih
  intro i j hij
  have hsub : 1 ≤ j - i := by omega
  have hj : j = i + (j - i) := (Nat.add_sub_of_le hij.le).symm
  calc a + j • d
      = a + (i + (j - i)) • d := by rw [← hj]
    _ = (a + i • d) + (j - i) • d := by rw [add_nsmul, add_assoc]
    _ < (a + i • d) + 0 := add_lt_add_left_of_lt (hneg (j - i) hsub) (a + i • d)
    _ = a + i • d := add_zero _

end OrderedCancelMonoidMono

private lemma image_range_add_self {α : Type*} [AddCommMonoid α] [DecidableEq α] (a d : α)
    {L : ℕ} (hL : 1 ≤ L) :
    ((range L).image (fun k ↦ a + k • d)) + ((range L).image (fun k ↦ a + k • d)) =
      (range (2 * L - 1)).image (fun m ↦ (a + a) + m • d) := by
  ext x
  simp only [mem_add, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨i + j, by omega, ?_⟩
    rw [add_nsmul]
    ac_rfl
  · rintro ⟨m, hm, rfl⟩
    refine ⟨a + (min m (L - 1)) • d, ⟨min m (L - 1), by omega, rfl⟩,
      a + (m - min m (L - 1)) • d, ⟨m - min m (L - 1), by omega, rfl⟩, ?_⟩
    have hsum : min m (L - 1) + (m - min m (L - 1)) = m := by omega
    conv_rhs => rw [← hsum, add_nsmul]
    ac_rfl

section OrderedCancelMonoidProgression

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
  [DecidableEq M]

/-- In a linearly ordered cancellative commutative additive monoid, every nonempty finite
arithmetic progression `A` satisfies `(A + A).card = 2 * A.card - 1`. -/
theorem IsArithProgression.card_add_self {A : Finset M} (hA : A.Nonempty)
    (hAP : A.IsArithProgression) :
    (A + A).card = 2 * A.card - 1 := by
  rcases isArithProgression_iff_exists_image_range.mp hAP with ⟨a, d, L, rfl⟩
  have hL : 1 ≤ L := by
    by_contra hL0
    have h0 : L = 0 := by omega
    subst h0
    simp at hA
  rw [image_range_add_self a d hL]
  rcases lt_trichotomy 0 d with hd | rfl | hd
  · rw [card_image_of_injective _ (strictMono_add_nsmul_of_pos (a + a) hd).injective,
      card_image_of_injective _ (strictMono_add_nsmul_of_pos a hd).injective,
      card_range, card_range]
  · have hconst : ∀ (c : M) {K : ℕ}, 1 ≤ K →
        ((range K).image (fun k : ℕ ↦ c + k • (0 : M))) = {c} := by
      intro c K hK
      ext x
      simp only [nsmul_zero, add_zero, mem_image, mem_range, mem_singleton]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, by omega, hx.symm⟩⟩
    rw [hconst (a + a) (by omega), hconst a hL, card_singleton, card_singleton]
  · rw [card_image_of_injective _ (strictAnti_add_nsmul_of_neg (a + a) hd).injective,
      card_image_of_injective _ (strictAnti_add_nsmul_of_neg a hd).injective,
      card_range, card_range]

end OrderedCancelMonoidProgression

section AddCommGroupProgression

/-- In any commutative additive group, every finite subset of cardinality at most `2` is a finite
arithmetic progression. -/
theorem isArithProgression_of_card_le_two {G : Type*} [AddCommGroup G] {A : Finset G}
    (hA : A.card ≤ 2) : A.IsArithProgression := by
  classical
  have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [card_eq_zero.mp h0]
    exact isArithProgression_empty
  · rcases card_eq_one.mp h1 with ⟨a, rfl⟩
    exact isArithProgression_singleton a
  · rcases card_eq_two.mp h2 with ⟨a, b, _, rfl⟩
    rw [isArithProgression_iff]
    refine ⟨a, b - a, 2, fun x ↦ ?_⟩
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      rcases k with _ | _ | k
      · left; simp
      · right; simp
      · omega

end AddCommGroupProgression

section OrderedGroupProgression

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq G]

/-- In a linearly ordered abelian group, a finite subset `A` is an arithmetic progression if and
only if either `A.card ≤ 1` or `A = (Finset.range A.card).image (fun k ↦ a + k • d)` for some
`a, d : G` with `0 < d`. -/
theorem isArithProgression_iff_card_le_one_or_pos {A : Finset G} :
    A.IsArithProgression ↔
      A.card ≤ 1 ∨
        ∃ a d : G, 0 < d ∧ A = (Finset.range A.card).image (fun k ↦ a + k • d) := by
  constructor
  · intro hAP
    rcases isArithProgression_iff_exists_image_range.mp hAP with ⟨a, d, L, hA⟩
    rcases le_or_gt L 1 with hL1 | hL2
    · left
      calc A.card ≤ (range L).card := hA ▸ card_image_le
        _ = L := card_range L
        _ ≤ 1 := hL1
    · rcases lt_trichotomy 0 d with hd | rfl | hd
      · right
        have hcard : A.card = L := by
          rw [hA, card_image_of_injective _ (strictMono_add_nsmul_of_pos a hd).injective,
            card_range]
        exact ⟨a, d, hd, hcard ▸ hA⟩
      · left
        have hsub : A ⊆ {a} := by
          intro x hx
          rw [hA, mem_image] at hx
          rcases hx with ⟨k, _, rfl⟩
          simp
        exact (card_le_card hsub).trans (by simp)
      · right
        have hd' : 0 < -d := neg_pos.mpr hd
        let a' : G := a + (L - 1) • d
        have hrev : A = (range L).image (fun k ↦ a' + k • (-d)) := by
          rw [hA]
          ext x
          simp only [mem_image, mem_range]
          constructor
          · rintro ⟨k, hk, rfl⟩
            refine ⟨L - 1 - k, by omega, ?_⟩
            have hsum : (L - 1) • d = k • d + (L - 1 - k) • d := by
              rw [← add_nsmul, Nat.add_sub_of_le (by omega)]
            dsimp [a']
            rw [hsum, smul_neg]
            abel
          · rintro ⟨k, hk, rfl⟩
            refine ⟨L - 1 - k, by omega, ?_⟩
            have hsum : (L - 1) • d = (L - 1 - k) • d + k • d := by
              rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
            dsimp [a']
            rw [hsum, smul_neg]
            abel
        have hcard : A.card = L := by
          rw [hrev, card_image_of_injective _ (strictMono_add_nsmul_of_pos a' hd').injective,
            card_range]
        exact ⟨a', -d, hd', hcard ▸ hrev⟩
  · rintro (h1 | ⟨a, d, _, hA⟩)
    · exact isArithProgression_of_card_le_two (by omega)
    · exact hA ▸ isArithProgression_image_range a d A.card

/-! ### Nathanson's inverse theorem for ordered sumsets -/

/-- **Nathanson's Inverse Theorem for Distinct Summands**: in a linearly ordered abelian group `G`,
if `A, B : Finset G` satisfy `2 ≤ A.card`, `2 ≤ B.card`, and `(A + B).card = A.card + B.card - 1`,
then there exists `d : G` with `0 < d` such that both `A` and `B` are arithmetic progressions with
common difference `d` starting at `A.min'` and `B.min'`. -/
theorem exists_pos_common_diff_of_card_add_eq {A B : Finset G} (hA2 : 2 ≤ A.card)
    (hB2 : 2 ≤ B.card) (hcard : (A + B).card = A.card + B.card - 1) :
    ∃ d : G, 0 < d ∧
      A = (Finset.range A.card).image
        (fun k ↦ A.min' (card_pos.mp (Nat.zero_lt_of_lt hA2)) + k • d) ∧
      B = (Finset.range B.card).image
        (fun k ↦ B.min' (card_pos.mp (Nat.zero_lt_of_lt hB2)) + k • d) := by
  set m := A.card
  set n := B.card
  set N := m + n - 1
  let α : Fin m ↪o G := A.orderEmbOfFin rfl
  let β : Fin n ↪o G := B.orderEmbOfFin rfl
  let pathAt : ∀ k : ℕ, k < m → Fin N → G := fun k hk t ↦
    if ht1 : t.val ≤ k then
      α ⟨t.val, by omega⟩ + β ⟨0, by omega⟩
    else if ht2 : t.val ≤ k + (n - 1) then
      α ⟨k, hk⟩ + β ⟨t.val - k, by omega⟩
    else
      α ⟨t.val - (n - 1), by omega⟩ + β ⟨n - 1, by omega⟩
  have hpath_mem : ∀ (k : ℕ) (hk : k < m) (t : Fin N), pathAt k hk t ∈ A + B := by
    intro k hk t
    dsimp only [pathAt]
    split_ifs with ht1 ht2
    · exact add_mem_add (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem B rfl _)
    · exact add_mem_add (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem B rfl _)
    · exact add_mem_add (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem B rfl _)
  have hpath_step : ∀ (k : ℕ) (hk : k < m) (s : ℕ) (hs : s + 1 < N),
      pathAt k hk ⟨s, by omega⟩ < pathAt k hk ⟨s + 1, hs⟩ := by
    intro k hk s hs
    rcases lt_or_ge s k with hsk | hks
    · have hs1 : s + 1 ≤ k := by omega
      have hs0 : s ≤ k := by omega
      simp only [pathAt, hs0, hs1, ↓reduceDIte]
      have hlt : α ⟨s, by omega⟩ < α ⟨s + 1, by omega⟩ :=
        α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s))
      rw [add_comm (α _), add_comm (α _)]
      exact add_lt_add_left_of_lt hlt (β ⟨0, by omega⟩)
    · rcases lt_or_ge s (k + (n - 1)) with hskn | hksn
      · have lhs_eq : pathAt k hk ⟨s, by omega⟩ =
            α ⟨k, hk⟩ + β ⟨s - k, by omega⟩ := by
          dsimp only [pathAt]
          split_ifs with h1 h2
          · have hsk_eq : s = k := by omega
            subst hsk_eq; simp
          · rfl
          · omega
        have rhs_eq : pathAt k hk ⟨s + 1, hs⟩ =
            α ⟨k, hk⟩ + β ⟨s + 1 - k, by omega⟩ := by
          dsimp only [pathAt]
          split_ifs with h1 h2
          · omega
          · rfl
          · omega
        rw [lhs_eq, rhs_eq]
        exact add_lt_add_left_of_lt
          (β.strictMono (Fin.mk_lt_mk.mpr (by omega))) (α ⟨k, hk⟩)
      · have lhs_eq : pathAt k hk ⟨s, by omega⟩ =
            α ⟨s - (n - 1), by omega⟩ + β ⟨n - 1, by omega⟩ := by
          dsimp only [pathAt]
          split_ifs with h1 h2
          · omega
          · have h_eq : s = k + (n - 1) := by omega
            have hsub_k : s - k = n - 1 := by omega
            have hsub_n : s - (n - 1) = k := by omega
            simp [hsub_k, hsub_n]
          · rfl
        have rhs_eq : pathAt k hk ⟨s + 1, hs⟩ =
            α ⟨s + 1 - (n - 1), by omega⟩ + β ⟨n - 1, by omega⟩ := by
          dsimp only [pathAt]
          split_ifs with h1 h2
          · omega
          · omega
          · rfl
        rw [lhs_eq, rhs_eq]
        have hlt : α ⟨s - (n - 1), by omega⟩ < α ⟨s + 1 - (n - 1), by omega⟩ :=
          α.strictMono (Fin.mk_lt_mk.mpr (by omega))
        rw [add_comm (α _), add_comm (α _)]
        exact add_lt_add_left_of_lt hlt (β ⟨n - 1, by omega⟩)
  have hpath_mono : ∀ (k : ℕ) (hk : k < m), StrictMono (pathAt k hk) := by
    intro k hk a b hab
    have hmono_nat : ∀ (d s : ℕ) (hs : s + d + 1 < N),
        pathAt k hk ⟨s, by omega⟩ < pathAt k hk ⟨s + d + 1, hs⟩ := by
      intro d
      induction d with
      | zero => intro s hs; exact hpath_step k hk s hs
      | succ d ih =>
        intro s hs
        exact (ih s (by omega)).trans (hpath_step k hk (s + d + 1) (by omega))
    have hsub : b.val = a.val + (b.val - a.val - 1) + 1 := by omega
    have ha_eq : a = ⟨a.val, by omega⟩ := Fin.ext rfl
    have hb_eq : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := Fin.ext hsub
    rw [ha_eq, hb_eq]
    exact hmono_nat (b.val - a.val - 1) a.val (by omega)
  have hpath_eq : ∀ (k : ℕ) (hk : k < m),
      pathAt k hk = (A + B).orderEmbOfFin hcard :=
    fun k hk ↦ orderEmbOfFin_unique hcard (hpath_mem k hk) (hpath_mono k hk)
  have hdiff : ∀ (k : ℕ) (hk : k + 1 < m) (j : ℕ) (hj : j + 1 < n),
      α ⟨k, by omega⟩ + β ⟨j + 1, hj⟩ = α ⟨k + 1, hk⟩ + β ⟨j, by omega⟩ := by
    intro k hk j hj
    have ht : k + 1 + j < N := by omega
    have heval := congr_fun ((hpath_eq k (by omega)).trans (hpath_eq (k + 1) hk).symm)
      ⟨k + 1 + j, ht⟩
    have hlhs : pathAt k (by omega) ⟨k + 1 + j, ht⟩ =
        α ⟨k, by omega⟩ + β ⟨j + 1, hj⟩ := by
      dsimp only [pathAt]
      split_ifs with h1 h2
      · omega
      · have hsub : k + 1 + j - k = j + 1 := by omega
        simp [hsub]
      · omega
    have hrhs : pathAt (k + 1) hk ⟨k + 1 + j, ht⟩ =
        α ⟨k + 1, hk⟩ + β ⟨j, by omega⟩ := by
      dsimp only [pathAt]
      split_ifs with h1 h2
      · have hj0 : j = 0 := by omega
        subst hj0; simp
      · have hsub : k + 1 + j - (k + 1) = j := by omega
        simp [hsub]
      · omega
    rwa [hlhs, hrhs] at heval
  let d : G := α ⟨1, by omega⟩ - α ⟨0, by omega⟩
  have hd_pos : 0 < d := sub_pos.mpr (α.strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one))
  have hβ_step : ∀ (j : ℕ) (hj : j + 1 < n),
      β ⟨j + 1, hj⟩ = β ⟨j, by omega⟩ + d := by
    intro j hj
    have h0 := hdiff 0 (by omega) j hj
    dsimp [d]
    apply add_left_cancel (a := α ⟨0, by omega⟩)
    calc α ⟨0, by omega⟩ + β ⟨j + 1, hj⟩
        = α ⟨1, by omega⟩ + β ⟨j, by omega⟩ := h0
      _ = α ⟨0, by omega⟩ + (β ⟨j, by omega⟩ + (α ⟨1, by omega⟩ - α ⟨0, by omega⟩)) := by abel
  have hα_step : ∀ (k : ℕ) (hk : k + 1 < m),
      α ⟨k + 1, hk⟩ = α ⟨k, by omega⟩ + d := by
    intro k hk
    have h0 := hdiff k hk 0 (by omega)
    have hb1 := hβ_step 0 (by omega)
    rw [hb1] at h0
    apply add_right_cancel (b := β ⟨0, by omega⟩)
    calc α ⟨k + 1, hk⟩ + β ⟨0, by omega⟩
        = α ⟨k, by omega⟩ + (β ⟨0, by omega⟩ + d) := h0.symm
      _ = (α ⟨k, by omega⟩ + d) + β ⟨0, by omega⟩ := by abel
  have hα_eq : ∀ (k : ℕ) (hk : k < m), α ⟨k, hk⟩ = α ⟨0, by omega⟩ + k • d := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hα_step k hk, ih (by omega), succ_nsmul, add_assoc]
  have hβ_eq : ∀ (j : ℕ) (hj : j < n), β ⟨j, hj⟩ = β ⟨0, by omega⟩ + j • d := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hβ_step j hj, ih (by omega), succ_nsmul, add_assoc]
  have hα0 : α ⟨0, by omega⟩ = A.min' (card_pos.mp (Nat.zero_lt_of_lt hA2)) :=
    orderEmbOfFin_zero (s := A) rfl (Nat.zero_lt_of_lt hA2)
  have hβ0 : β ⟨0, by omega⟩ = B.min' (card_pos.mp (Nat.zero_lt_of_lt hB2)) :=
    orderEmbOfFin_zero (s := B) rfl (Nat.zero_lt_of_lt hB2)
  refine ⟨d, hd_pos, ?_, ?_⟩
  · ext x
    simp only [mem_image, mem_range, ← hα0]
    constructor
    · intro hx
      have hxr : x ∈ Set.range α := by
        rw [range_orderEmbOfFin A rfl]
        exact hx
      rcases hxr with ⟨⟨k, hk⟩, rfl⟩
      exact ⟨k, hk, (hα_eq k hk).symm⟩
    · rintro ⟨k, hk, rfl⟩
      rw [← hα_eq k hk]
      exact orderEmbOfFin_mem A rfl ⟨k, hk⟩
  · ext x
    simp only [mem_image, mem_range, ← hβ0]
    constructor
    · intro hx
      have hxr : x ∈ Set.range β := by
        rw [range_orderEmbOfFin B rfl]
        exact hx
      rcases hxr with ⟨⟨j, hj⟩, rfl⟩
      exact ⟨j, hj, (hβ_eq j hj).symm⟩
    · rintro ⟨j, hj, rfl⟩
      rw [← hβ_eq j hj]
      exact orderEmbOfFin_mem B rfl ⟨j, hj⟩

/-- **Nathanson's Doubling Inverse Theorem**: in a linearly ordered abelian group `G`, a nonempty
finite subset `A` satisfies `(A + A).card = 2 * A.card - 1` if and only if `A` is a finite
arithmetic progression. -/
theorem card_add_self_eq_iff_isArithProgression {A : Finset G} (hA : A.Nonempty) :
    (A + A).card = 2 * A.card - 1 ↔ A.IsArithProgression := by
  refine ⟨fun hcard ↦ ?_, IsArithProgression.card_add_self hA⟩
  rcases le_or_gt A.card 2 with hle2 | hgt2
  · exact isArithProgression_of_card_le_two hle2
  · have hA2 : 2 ≤ A.card := by omega
    have hcard' : (A + A).card = A.card + A.card - 1 := by omega
    rcases exists_pos_common_diff_of_card_add_eq hA2 hA2 hcard' with ⟨d, _, hA_eq, _⟩
    exact hA_eq ▸ isArithProgression_image_range _ d A.card

/-- In a linearly ordered abelian group `G`, every finite subset `A` that is not an arithmetic
progression satisfies `2 * A.card ≤ (A + A).card`. -/
theorem two_mul_card_le_card_add_self_of_not_isArithProgression {A : Finset G}
    (hAP : ¬ A.IsArithProgression) :
    2 * A.card ≤ (A + A).card := by
  have hA : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact absurd isArithProgression_empty hAP
    · exact hne
  have hle := two_mul_card_sub_one_le_card_add_self A
  have hne : (A + A).card ≠ 2 * A.card - 1 :=
    fun heq ↦ hAP ((card_add_self_eq_iff_isArithProgression hA).mp heq)
  have hpos : 1 ≤ A.card := hA.card_pos
  omega

end OrderedGroupProgression

/-! ### Specializations to `ℕ` via integer cast transfer -/

section NatProgression

/-- Every finite subset `I : Finset ℕ` of cardinality at most `2` is a finite arithmetic
progression. -/
theorem isArithProgression_nat_of_card_le_two {I : Finset ℕ} (hI : I.card ≤ 2) :
    I.IsArithProgression := by
  have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [card_eq_zero.mp h0]
    exact isArithProgression_empty
  · rcases card_eq_one.mp h1 with ⟨a, rfl⟩
    exact isArithProgression_singleton a
  · rcases card_eq_two.mp h2 with ⟨x, y, _, rfl⟩
    have hpair : ({x, y} : Finset ℕ) =
        (range 2).image (fun k ↦ min x y + k • (max x y - min x y)) := by
      ext z
      simp only [mem_insert, mem_singleton, mem_image, mem_range, smul_eq_mul]
      constructor
      · rintro (hz | hz)
        · rcases le_total x y with hxy | hyx
          · exact ⟨0, by omega, by omega⟩
          · exact ⟨1, by omega, by omega⟩
        · rcases le_total x y with hxy | hyx
          · exact ⟨1, by omega, by omega⟩
          · exact ⟨0, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        rcases k with _ | _ | k <;> omega
    rw [hpair]
    exact isArithProgression_image_range _ _ 2

/-- A finite subset `I : Finset ℕ` is a finite arithmetic progression if and only if either
`I.card ≤ 1` or `I = (Finset.range I.card).image (fun k ↦ a + k * d)` for some `a, d : ℕ` with
`0 < d`. -/
theorem isArithProgression_nat_iff {I : Finset ℕ} :
    I.IsArithProgression ↔
      I.card ≤ 1 ∨
        ∃ a d : ℕ, 0 < d ∧ I = (Finset.range I.card).image (fun k ↦ a + k * d) := by
  constructor
  · intro hAP
    rcases isArithProgression_iff_exists_image_range.mp hAP with ⟨a, d, L, hI⟩
    rcases le_or_gt L 1 with hL1 | hL2
    · left
      calc I.card ≤ (range L).card := hI ▸ card_image_le
        _ = L := card_range L
        _ ≤ 1 := hL1
    · rcases eq_zero_or_pos d with rfl | hd
      · left
        have hsub : I ⊆ {a} := by
          intro x hx
          rw [hI, mem_image] at hx
          rcases hx with ⟨k, _, rfl⟩
          simp
        exact (card_le_card hsub).trans (by simp)
      · right
        have hcard : I.card = L := by
          rw [hI, card_image_of_injective _ (strictMono_add_nsmul_of_pos a hd).injective,
            card_range]
        refine ⟨a, d, hd, ?_⟩
        simpa only [smul_eq_mul, hcard] using hI
  · rintro (h1 | ⟨a, d, _, hI⟩)
    · exact isArithProgression_nat_of_card_le_two (by omega)
    · rw [hI]
      simpa only [smul_eq_mul] using isArithProgression_image_range a d I.card

/-- Casting a finite subset `I : Finset ℕ` to `ℤ` preserves and reflects
`Finset.IsArithProgression`. -/
theorem isArithProgression_image_natCast_int_iff {I : Finset ℕ} :
    (I.image (Nat.cast : ℕ → ℤ)).IsArithProgression ↔ I.IsArithProgression := by
  refine ⟨fun hZ ↦ ?_, fun hI ↦ hI.image (Nat.castAddMonoidHom ℤ)⟩
  set J : Finset ℤ := I.image (Nat.cast : ℕ → ℤ)
  have hcard : J.card = I.card := card_image_of_injective I Nat.cast_injective
  rcases isArithProgression_iff_card_le_one_or_pos.mp hZ with hle1 | ⟨a, d, hd, hJ⟩
  · exact isArithProgression_nat_of_card_le_two (by omega)
  · rcases le_or_gt I.card 1 with hI1 | hI2
    · exact isArithProgression_nat_of_card_le_two (by omega)
    · have ha_mem : a ∈ J := by
        rw [hJ, mem_image]
        exact ⟨0, mem_range.mpr (by omega), by simp⟩
      rcases mem_image.mp ha_mem with ⟨a₀, _, ha₀⟩
      subst ha₀
      let d₀ : ℕ := d.toNat
      have hd₀_cast : (d₀ : ℤ) = d := Int.toNat_of_nonneg hd.le
      have hd₀_pos : 0 < d₀ := by
        have : (0 : ℤ) < (d₀ : ℤ) := hd₀_cast.symm ▸ hd
        exact_mod_cast this
      have hI_eq : I = (range I.card).image (fun k ↦ a₀ + k * d₀) := by
        apply Finset.image_injective (Nat.cast_injective (R := ℤ))
        change J = _
        rw [hJ, hcard, image_image]
        refine Finset.image_congr fun k _ ↦ ?_
        simp [Function.comp_apply, hd₀_cast]
      exact isArithProgression_nat_iff.mpr (Or.inr ⟨a₀, d₀, hd₀_pos, hI_eq⟩)

/-- **Nathanson's Doubling Inverse Theorem on `ℕ`**: a nonempty finite subset `I : Finset ℕ`
satisfies `(I + I).card = 2 * I.card - 1` if and only if `I` is a finite arithmetic progression. -/
theorem card_add_self_eq_iff_isArithProgression_nat {I : Finset ℕ} (hI : I.Nonempty) :
    (I + I).card = 2 * I.card - 1 ↔ I.IsArithProgression := by
  let f : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ
  have hadd : (I.image (Nat.cast : ℕ → ℤ)) + (I.image (Nat.cast : ℕ → ℤ)) =
      (I + I).image (Nat.cast : ℕ → ℤ) :=
    (image_add f (s := I) (t := I)).symm
  have hc1 : (I.image (Nat.cast : ℕ → ℤ)).card = I.card :=
    card_image_of_injective I Nat.cast_injective
  have hc2 : ((I.image (Nat.cast : ℕ → ℤ)) + (I.image (Nat.cast : ℕ → ℤ))).card = (I + I).card := by
    rw [hadd, card_image_of_injective (I + I) Nat.cast_injective]
  rw [← hc2, ← hc1, card_add_self_eq_iff_isArithProgression (hI.image _),
    isArithProgression_image_natCast_int_iff]

/-- Every finite subset `I : Finset ℕ` that is not an arithmetic progression satisfies
`2 * I.card ≤ (I + I).card`. -/
theorem two_mul_card_le_card_add_self_of_not_isArithProgression_nat {I : Finset ℕ}
    (hAP : ¬ I.IsArithProgression) :
    2 * I.card ≤ (I + I).card := by
  have hI : I.Nonempty := by
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact absurd isArithProgression_empty hAP
    · exact hne
  have hle := two_mul_card_sub_one_le_card_add_self I
  have hne : (I + I).card ≠ 2 * I.card - 1 :=
    fun heq ↦ hAP ((card_add_self_eq_iff_isArithProgression_nat hI).mp heq)
  have hpos : 1 ≤ I.card := hI.card_pos
  omega

end NatProgression

/-! ### Punctured discrete intervals `(Finset.range (k + 1)).erase m` -/

section PuncturedInterval

/-- Removing `m ≤ k` from `Finset.range (k + 1)` leaves a finset of cardinality `k`. -/
theorem card_range_succ_erase {k m : ℕ} (hmk : m ≤ k) :
    ((Finset.range (k + 1)).erase m).card = k := by
  rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hmk)), card_range]
  omega

/-- Removing `m` with `1 ≤ m` from `Finset.range (k + 1)` preserves `0` as minimum element. -/
theorem min'_range_succ_erase {k m : ℕ} (hm : 1 ≤ m)
    (hne : ((Finset.range (k + 1)).erase m).Nonempty :=
      ⟨0, mem_erase.mpr ⟨by omega, mem_range.mpr (Nat.zero_lt_succ k)⟩⟩) :
    ((Finset.range (k + 1)).erase m).min' hne = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  exact min'_le _ 0 (mem_erase.mpr ⟨by omega, mem_range.mpr (Nat.zero_lt_succ k)⟩)

/-- Removing `m < k` from `Finset.range (k + 1)` preserves `k` as maximum element. -/
theorem max'_range_succ_erase {k m : ℕ} (hmk : m < k)
    (hne : ((Finset.range (k + 1)).erase m).Nonempty :=
      ⟨k, mem_erase.mpr ⟨by omega, mem_range.mpr (Nat.lt_succ_self k)⟩⟩) :
    ((Finset.range (k + 1)).erase m).max' hne = k := by
  refine le_antisymm ?_
    (le_max' _ k (mem_erase.mpr ⟨by omega, mem_range.mpr (Nat.lt_succ_self k)⟩))
  rw [max'_le_iff]
  intro x hx
  have hxr : x < k + 1 := mem_range.mp (mem_of_mem_erase hx)
  omega

/-- For `3 ≤ k` and `1 ≤ m ≤ k - 1`, the punctured discrete interval
`(Finset.range (k + 1)).erase m` is not an arithmetic progression. -/
theorem not_isArithProgression_range_succ_erase {k m : ℕ} (hk : 3 ≤ k) (hm1 : 1 ≤ m)
    (hmk : m ≤ k - 1) :
    ¬ ((Finset.range (k + 1)).erase m).IsArithProgression := by
  set A := (Finset.range (k + 1)).erase m
  have hcard : A.card = k := card_range_succ_erase (by omega)
  intro hAP
  rcases isArithProgression_nat_iff.mp hAP with hle1 | ⟨a, d, hd, hA_eq⟩
  · omega
  · rw [hcard] at hA_eq
    have htop_mem : a + (k - 1) * d ∈ A := by
      rw [hA_eq, mem_image]
      exact ⟨k - 1, mem_range.mpr (by omega), rfl⟩
    have htop_le : a + (k - 1) * d ≤ k := by
      have := mem_range.mp (mem_of_mem_erase htop_mem)
      omega
    have hd1 : d = 1 := by
      by_contra hd_ne
      have hd2 : 2 ≤ d := by omega
      have hmul : (k - 1) * 2 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd2
      omega
    subst hd1
    have h0_mem : 0 ∈ A := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
    rw [hA_eq, mem_image] at h0_mem
    rcases h0_mem with ⟨j₀, _, hj₀⟩
    have ha0 : a = 0 := by omega
    subst ha0
    have hm_mem : m ∈ A := by
      rw [hA_eq, mem_image]
      exact ⟨m, mem_range.mpr (by omega), by simp⟩
    exact notMem_erase m _ hm_mem

/-- For `3 ≤ k` and `1 ≤ m ≤ k - 1`, the doubling sumset of `(Finset.range (k + 1)).erase m` has
cardinality at least `2 * k`. -/
theorem two_mul_le_card_add_self_range_succ_erase {k m : ℕ} (hk : 3 ≤ k) (hm1 : 1 ≤ m)
    (hmk : m ≤ k - 1) :
    2 * k ≤ (((Finset.range (k + 1)).erase m) + ((Finset.range (k + 1)).erase m)).card := by
  have h := two_mul_card_le_card_add_self_of_not_isArithProgression_nat
    (not_isArithProgression_range_succ_erase hk hm1 hmk)
  rwa [card_range_succ_erase (by omega)] at h

/-- **Interior Puncture Sumset**: for `4 ≤ k` and `2 ≤ m ≤ k - 2`, deleting `m` from
`Finset.range (k + 1)` leaves the doubling sumset equal to all of `Finset.range (2 * k + 1)`. -/
theorem add_self_range_succ_erase_of_interior {k m : ℕ} (hk : 4 ≤ k) (hm2 : 2 ≤ m)
    (hmk : m ≤ k - 2) :
    ((Finset.range (k + 1)).erase m) + ((Finset.range (k + 1)).erase m) =
      Finset.range (2 * k + 1) := by
  ext s
  simp only [mem_add, mem_erase, mem_range]
  constructor
  · rintro ⟨a, ⟨_, ha⟩, b, ⟨_, hb⟩, rfl⟩
    omega
  · intro hs
    rcases le_or_gt s k with hsk | hks
    · rcases eq_or_ne s m with hsm | hsm
      · exact ⟨m - 1, ⟨by omega, by omega⟩, 1, ⟨by omega, by omega⟩, by omega⟩
      · exact ⟨s, ⟨hsm, by omega⟩, 0, ⟨by omega, by omega⟩, by omega⟩
    · rcases eq_or_ne (s - k) m with hskm | hskm
      · exact ⟨k - 1, ⟨by omega, by omega⟩, m + 1, ⟨by omega, by omega⟩, by omega⟩
      · exact ⟨k, ⟨by omega, by omega⟩, s - k, ⟨hskm, by omega⟩, by omega⟩

/-- For `4 ≤ k` and `2 ≤ m ≤ k - 2`, the doubling sumset of `(Finset.range (k + 1)).erase m` has
cardinality `2 * k + 1`. -/
theorem card_add_self_range_succ_erase_of_interior {k m : ℕ} (hk : 4 ≤ k) (hm2 : 2 ≤ m)
    (hmk : m ≤ k - 2) :
    (((Finset.range (k + 1)).erase m) + ((Finset.range (k + 1)).erase m)).card = 2 * k + 1 := by
  rw [add_self_range_succ_erase_of_interior hk hm2 hmk, card_range]

/-- **Top-Adjacent Puncture Sumset**: for `3 ≤ k`, deleting `k - 1` from `Finset.range (k + 1)`
yields doubling sumset `(Finset.range (2 * k + 1)).erase (2 * k - 1)`. -/
theorem add_self_range_succ_erase_pred {k : ℕ} (hk : 3 ≤ k) :
    ((Finset.range (k + 1)).erase (k - 1)) + ((Finset.range (k + 1)).erase (k - 1)) =
      (Finset.range (2 * k + 1)).erase (2 * k - 1) := by
  ext s
  simp only [mem_add, mem_erase, mem_range]
  constructor
  · rintro ⟨a, ⟨ha_ne, ha⟩, b, ⟨hb_ne, hb⟩, rfl⟩
    omega
  · rintro ⟨hs_ne, hs⟩
    rcases lt_trichotomy s (k - 1) with hlt | rfl | hgt
    · exact ⟨s, ⟨by omega, by omega⟩, 0, ⟨by omega, by omega⟩, by omega⟩
    · exact ⟨k - 2, ⟨by omega, by omega⟩, 1, ⟨by omega, by omega⟩, by omega⟩
    · rcases eq_or_ne s (2 * k) with rfl | hs2k
      · exact ⟨k, ⟨by omega, by omega⟩, k, ⟨by omega, by omega⟩, by omega⟩
      · exact ⟨k, ⟨by omega, by omega⟩, s - k, ⟨by omega, by omega⟩, by omega⟩

/-- For `3 ≤ k`, the doubling sumset of `(Finset.range (k + 1)).erase (k - 1)` has cardinality
`2 * k`, attaining the non-progression lower bound `2 * A.card`. -/
theorem card_add_self_range_succ_erase_pred {k : ℕ} (hk : 3 ≤ k) :
    (((Finset.range (k + 1)).erase (k - 1)) + ((Finset.range (k + 1)).erase (k - 1))).card =
      2 * k := by
  rw [add_self_range_succ_erase_pred hk, card_range_succ_erase (by omega)]

/-- **Bottom-Adjacent Puncture Sumset**: for `3 ≤ k`, deleting `1` from `Finset.range (k + 1)`
yields doubling sumset `(Finset.range (2 * k + 1)).erase 1`. -/
theorem add_self_range_succ_erase_one {k : ℕ} (hk : 3 ≤ k) :
    ((Finset.range (k + 1)).erase 1) + ((Finset.range (k + 1)).erase 1) =
      (Finset.range (2 * k + 1)).erase 1 := by
  ext s
  simp only [mem_add, mem_erase, mem_range]
  constructor
  · rintro ⟨a, ⟨ha_ne, ha⟩, b, ⟨hb_ne, hb⟩, rfl⟩
    omega
  · rintro ⟨hs_ne, hs⟩
    rcases le_or_gt s k with hsk | hks
    · exact ⟨s, ⟨hs_ne, by omega⟩, 0, ⟨by omega, by omega⟩, by omega⟩
    · rcases eq_or_ne s (k + 1) with rfl | hsk1
      · exact ⟨k - 1, ⟨by omega, by omega⟩, 2, ⟨by omega, by omega⟩, by omega⟩
      · exact ⟨k, ⟨by omega, by omega⟩, s - k, ⟨by omega, by omega⟩, by omega⟩

/-- For `3 ≤ k`, the doubling sumset of `(Finset.range (k + 1)).erase 1` has cardinality `2 * k`,
attaining the non-progression lower bound `2 * A.card`. -/
theorem card_add_self_range_succ_erase_one {k : ℕ} (hk : 3 ≤ k) :
    (((Finset.range (k + 1)).erase 1) + ((Finset.range (k + 1)).erase 1)).card = 2 * k := by
  rw [add_self_range_succ_erase_one hk, card_range_succ_erase (by omega)]

end PuncturedInterval

end Finset

/-! ### Torsion sharpness counterexample in `ZMod 4` -/

namespace ZMod

/-- Torsion sharpness counterexample in `ZMod 4`: the nonempty arithmetic progression
`A = {0, 1, 2} ⊆ ZMod 4` satisfies `(A + A).card = 4 < 2 * A.card - 1 = 5`, showing that the
ordered sumset lower bound fails in finite cyclic groups with torsion. -/
theorem card_add_self_lt_two_mul_card_sub_one_four :
    (({0, 1, 2} : Finset (ZMod 4)).Nonempty) ∧
      (({0, 1, 2} : Finset (ZMod 4)).IsArithProgression) ∧
      ((({0, 1, 2} : Finset (ZMod 4)) + {0, 1, 2}).card <
        2 * ({0, 1, 2} : Finset (ZMod 4)).card - 1) := by
  refine ⟨by decide, ?_, by decide⟩
  have h_eq : ({0, 1, 2} : Finset (ZMod 4)) =
      (Finset.range 3).image (fun k ↦ (0 : ZMod 4) + k • (1 : ZMod 4)) := by decide
  rw [h_eq]
  exact Finset.isArithProgression_image_range 0 1 3

end ZMod
