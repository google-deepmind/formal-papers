module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Abel

/-!
# Arithmetic Progressions and Vosper's Theorem in Prime-Order Cyclic Groups

This module develops finite arithmetic progressions across additive commutative monoids, abelian
groups, and prime cyclic groups `ZMod p`, culminating in a proof of Vosper's inverse
Cauchy--Davenport theorem:

1. **Finite arithmetic progressions (`Set.IsArithProgWith`, `Finset.addArithProg`,
   `Finset.IsArithProgWith`)**: Over any additive commutative monoid `M`, we define finite
   arithmetic progressions `{a + i • d | i < k}` on both `Set M` and `Finset M`, prove closure
   under empty sets, singletons, pairs, sumsets (`P(a, d, k) + P(b, d, l) = P(a + b, d, k + l - 1)`
   for `k, l ≥ 1`), common-difference reversal (`d ↦ -d`), set negation, translation, additive
   monoid homomorphisms, additive equivalences, and unit dilations.
2. **Structure in `ZMod p` (`ZMod.card_addArithProg`, `ZMod.mulLeftAddEquiv`,
   `ZMod.isArithProgWith_compl_iff`, `ZMod.isArithProgWith_iff_card_add_pair`)**: For prime `p` and
   `d ≠ 0` in `ZMod p`, we establish `#(Finset.addArithProg a d k) = min p k`, canonical length
   `#A`, unit-dilation interval normalization onto `{a₀ + i | i < A.ncard}`, closure under
   complements, absence of nontrivial stabilizers for nonempty proper subsets, the boundary/shift
   characterizations `#((d +ᵥ A) \ A) = 1 ↔ #(A + {0, d}) = #A + 1 ↔ A.IsArithProgWith d`, and
   propagation of progression structure across critical sumsets.
3. **Vosper's theorem (`ZMod.vosper`, `ZMod.vosper_set`,
   `ZMod.card_add_eq_iff_exists_isArithProgWith`)**: Combining Dyson's `e`-transform strong
   induction (`Finset.addDysonETransform`) with complement duality
   `C = -(Finset.univ \ (A + B))`, we prove that if `A, B ⊆ ZMod p` (`p` prime) satisfy
   `#A, #B ≥ 2`, `#(A + B) ≤ p - 2`, and `#(A + B) ≤ #A + #B - 1`, then `#(A + B) = #A + #B - 1`
   and `A, B` are arithmetic progressions sharing a nonzero common difference `d ≠ 0`.
4. **Positive and sharpness witnesses**: We exhibit a nontrivial positive witness on `ZMod 11` and
   counterexamples on `ZMod 7` demonstrating sharpness of both `#A, #B ≥ 2` and
   `#(A + B) ≤ p - 2`.

## Main declarations

- `Set.IsArithProgWith`, `Set.isArithProgWith_def`, `Set.isArithProgWith_iff`,
  `Set.isArithProgWith_empty`, `Set.isArithProgWith_singleton`, `Set.isArithProgWith_pair`,
  `Set.IsArithProgWith.add`, `Set.IsArithProgWith.neg_right`, `Set.isArithProgWith_neg_right`,
  `Set.IsArithProgWith.neg`, `Set.isArithProgWith_neg`, `Set.IsArithProgWith.vadd`,
  `Set.isArithProgWith_vadd_iff`, `Set.IsArithProgWith.image`,
  `AddEquiv.isArithProgWith_image_iff`, `Units.isArithProgWith_smul_iff`: set-level finite
  arithmetic progressions and closure properties.
- `Finset.addArithProg`, `Finset.addArithProg_def`, `Finset.mem_addArithProg`,
  `Finset.coe_addArithProg`, `Finset.addArithProg_add`, `Finset.IsArithProgWith`,
  `Finset.isArithProgWith_def`, `Finset.isArithProgWith_iff`,
  `Finset.isArithProgWith_iff_exists_addArithProg`: finset-level arithmetic progressions and sumset
  identity.
- `ZMod.mulLeftAddEquiv`, `ZMod.card_addArithProg`, `ZMod.card_addArithProg_of_le`,
  `ZMod.isArithProgWith_finset_iff`, `ZMod.exists_image_inv_mul_eq_Iio_ncard`,
  `ZMod.univ_sdiff_addArithProg`, `ZMod.isArithProgWith_univ_sdiff_iff`,
  `ZMod.isArithProgWith_compl_iff`: cardinality, interval normalization, and complements in
  `ZMod p`.
- `ZMod.vadd_ne_self_of_nonempty_of_card_lt`,
  `ZMod.isArithProgWith_iff_card_vadd_sdiff_eq_one`,
  `ZMod.isArithProgWith_iff_card_image_add_sdiff_eq_one`,
  `ZMod.isArithProgWith_iff_card_add_pair`, `ZMod.isArithProgWith_of_card_add_eq`: stabilizer
  triviality, shift/boundary characterizations, and progression propagation in `ZMod p`.
- `ZMod.isArithProgWith_add_of_card_add_eq`, `ZMod.card_univ_sdiff_neg_and_add_eq`,
  `ZMod.vosper`, `ZMod.vosper_set`, `ZMod.card_add_eq_iff_exists_isArithProgWith`: Vosper's
  theorem in `Finset` and `Set`/`ncard` forms together with the converse characterization.
- `ZMod.exists_vosper_witness_eleven`, `ZMod.exists_vosper_counterexample_card_one_seven`,
  `ZMod.exists_vosper_counterexample_card_add_pred_seven`: positive witness and hypothesis
  sharpness counterexamples.

## References

* Christian Reiher, Sofia Zotova, *Large sum-free sets in finite vector spaces I*,
  arXiv:2408.11232 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Pointwise

/-! ### 1. Arithmetic progressions in additive commutative monoids and abelian groups -/

namespace Set

section AddCommMonoid

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- A subset `A` of an additive commutative monoid `M` is a *finite arithmetic progression with
common difference `d`* (`Set.IsArithProgWith A d`) if `A = {a + i • d | 0 ≤ i < k}` for some base
point `a : M` and length `k : ℕ`. -/
@[expose] def IsArithProgWith (A : Set M) (d : M) : Prop :=
  ∃ a : M, ∃ k : ℕ, A = (fun i : ℕ ↦ a + i • d) '' Set.Iio k

/-- Definitional equality for `Set.IsArithProgWith`. -/
theorem isArithProgWith_def (A : Set M) (d : M) :
    A.IsArithProgWith d = ∃ a : M, ∃ k : ℕ, A = (fun i : ℕ ↦ a + i • d) '' Set.Iio k := rfl

/-- Characterization of `Set.IsArithProgWith` as an image of `Set.Iio k`. -/
@[simp, grind =]
theorem isArithProgWith_iff {A : Set M} {d : M} :
    A.IsArithProgWith d ↔ ∃ a : M, ∃ k : ℕ, A = (fun i : ℕ ↦ a + i • d) '' Set.Iio k := Iff.rfl

/-- The empty subset of `M` is an arithmetic progression with every common difference `d`. -/
theorem isArithProgWith_empty (d : M) : (∅ : Set M).IsArithProgWith d :=
  ⟨0, 0, by simp⟩

/-- Every singleton `{x} ⊆ M` is an arithmetic progression with every common difference `d`. -/
theorem isArithProgWith_singleton (x d : M) : ({x} : Set M).IsArithProgWith d :=
  ⟨x, 1, by ext y; simp [eq_comm]⟩

/-- The sumset `A + B` of two arithmetic progressions with the same common difference `d` is an
arithmetic progression with common difference `d`. -/
theorem IsArithProgWith.add {A B : Set M} {d : M} (hA : A.IsArithProgWith d)
    (hB : B.IsArithProgWith d) : (A + B).IsArithProgWith d := by
  rcases hA with ⟨a, k, rfl⟩
  rcases hB with ⟨b, l, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, 0, by simp⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨0, 0, by simp⟩
  refine ⟨a + b, k + l - 1, ?_⟩
  ext z
  simp only [Set.mem_add, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨i + j, by omega, ?_⟩
    rw [add_nsmul]
    abel
  · rintro ⟨m, hm, rfl⟩
    refine ⟨a + (min m (k - 1)) • d, ⟨min m (k - 1), by omega, rfl⟩,
      b + (m - min m (k - 1)) • d, ⟨m - min m (k - 1), by omega, rfl⟩, ?_⟩
    have hsum : min m (k - 1) + (m - min m (k - 1)) = m := by omega
    conv_rhs => rw [← hsum, add_nsmul]
    abel

/-- Translating an arithmetic progression with common difference `d` by `c : M` yields an
arithmetic progression with common difference `d`. -/
theorem IsArithProgWith.vadd (c : M) {A : Set M} {d : M} (hA : A.IsArithProgWith d) :
    (c +ᵥ A).IsArithProgWith d := by
  rcases hA with ⟨a, k, rfl⟩
  refine ⟨c + a, k, ?_⟩
  ext x
  simp [Set.mem_vadd_set, add_assoc]

/-- Every additive monoid homomorphism maps an arithmetic progression with common difference `d` to
an arithmetic progression with common difference `f d`. -/
theorem IsArithProgWith.image {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (f : F)
    {A : Set M} {d : M} (hA : A.IsArithProgWith d) : (f '' A).IsArithProgWith (f d) := by
  rcases hA with ⟨a, k, rfl⟩
  refine ⟨f a, k, ?_⟩
  rw [← Set.image_comp]
  congr 1
  ext i
  simp [map_add, map_nsmul]

end AddCommMonoid

section AddCommGroup

variable {G : Type*} [AddCommGroup G]

/-- Every two-element subset `{x, y}` of an additive abelian group is an arithmetic progression
with common difference `y - x`. -/
theorem isArithProgWith_pair (x y : G) : ({x, y} : Set G).IsArithProgWith (y - x) := by
  refine ⟨x, 2, ?_⟩
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl <;> simp

/-- Reversing the order of terms shows that any finite arithmetic progression with common
difference `d` in an additive abelian group also has common difference `-d`. -/
theorem IsArithProgWith.neg_right {A : Set G} {d : G} (hA : A.IsArithProgWith d) :
    A.IsArithProgWith (-d) := by
  rcases hA with ⟨a, k, rfl⟩
  cases k with
  | zero => exact ⟨0, 0, by simp⟩
  | succ m =>
    refine ⟨a + m • d, m + 1, ?_⟩
    ext x
    simp only [Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨m - i, by omega, ?_⟩
      have hmi : (m - i) + i = m := by omega
      calc
        a + m • d + (m - i) • (-d) = a + ((m - i) + i) • d + (m - i) • (-d) := by rw [hmi]
        _ = a + i • d := by rw [add_nsmul, smul_neg]; abel
    · rintro ⟨j, hj, rfl⟩
      refine ⟨m - j, by omega, ?_⟩
      have hmj : (m - j) + j = m := by omega
      calc
        a + (m - j) • d = a + ((m - j) + j) • d + j • (-d) := by rw [add_nsmul, smul_neg]; abel
        _ = a + m • d + j • (-d) := by rw [hmj]

/-- A subset `A` of an additive abelian group has common difference `-d` if and only if it has
common difference `d`. -/
theorem isArithProgWith_neg_right {A : Set G} {d : G} :
    A.IsArithProgWith (-d) ↔ A.IsArithProgWith d :=
  ⟨fun h ↦ neg_neg d ▸ h.neg_right, IsArithProgWith.neg_right⟩

/-- Negating an arithmetic progression with common difference `d` yields an arithmetic progression
with common difference `d`. -/
theorem IsArithProgWith.neg {A : Set G} {d : G} (hA : A.IsArithProgWith d) :
    (-A).IsArithProgWith d := by
  refine isArithProgWith_neg_right.mp ?_
  have himg : (-A) = (AddEquiv.neg G) '' A := by
    ext x
    simp
  rw [himg]
  exact hA.image (AddEquiv.neg G)

/-- For any subset `A` of an additive abelian group, `-A` is an arithmetic progression with common
difference `d` if and only if `A` is. -/
theorem isArithProgWith_neg {A : Set G} {d : G} :
    (-A).IsArithProgWith d ↔ A.IsArithProgWith d :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, IsArithProgWith.neg⟩

/-- Translation invariance of `Set.IsArithProgWith` in an additive abelian group. -/
theorem isArithProgWith_vadd_iff {c : G} {A : Set G} {d : G} :
    (c +ᵥ A).IsArithProgWith d ↔ A.IsArithProgWith d :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-c), fun h ↦ h.vadd c⟩

end AddCommGroup

end Set

/-- An additive equivalence preserves arithmetic progressions and their common differences in both
directions. -/
theorem AddEquiv.isArithProgWith_image_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) {A : Set M} {d : M} :
    (e '' A).IsArithProgWith (e d) ↔ A.IsArithProgWith d := by
  constructor
  · intro h
    have h' := h.image e.symm
    rwa [← Set.image_comp, e.symm_comp_self, Set.image_id, e.symm_apply_apply] at h'
  · exact fun h ↦ h.image e

/-- Left multiplication by a unit of a semiring preserves finite arithmetic progressions and scales
their common difference by that unit. -/
theorem Units.isArithProgWith_smul_iff {R : Type*} [Semiring R] (u : Rˣ) {A : Set R} {d : R} :
    (u • A).IsArithProgWith (u • d) ↔ A.IsArithProgWith d := by
  let e : R ≃+ R := DistribMulAction.toAddAut Rˣ R u
  have hA : u • A = e '' A := rfl
  have hd : u • d = e d := rfl
  rw [hA, hd]
  exact e.isArithProgWith_image_iff

namespace Finset

section ArithProg

variable {M : Type*} [AddCommMonoid M] [DecidableEq M]

/-- The finite arithmetic progression `{a + i • d | 0 ≤ i < k}` in `M` with base point `a`, step
`d`, and length parameter `k`. -/
@[expose] def addArithProg (a d : M) (k : ℕ) : Finset M :=
  (Finset.range k).image fun i : ℕ ↦ a + i • d

/-- Definitional equality for `Finset.addArithProg`. -/
theorem addArithProg_def (a d : M) (k : ℕ) :
    addArithProg a d k = (Finset.range k).image (fun i : ℕ ↦ a + i • d) := rfl

@[simp, grind =]
theorem mem_addArithProg {a d x : M} {k : ℕ} :
    x ∈ addArithProg a d k ↔ ∃ i < k, a + i • d = x := by
  simp [addArithProg]

@[simp]
theorem coe_addArithProg (a d : M) (k : ℕ) :
    (addArithProg a d k : Set M) = (fun i : ℕ ↦ a + i • d) '' Set.Iio k := by
  rw [addArithProg, Finset.coe_image, Finset.coe_range]

@[simp]
theorem addArithProg_zero (a d : M) : addArithProg a d 0 = ∅ := by
  simp [addArithProg]

@[simp]
theorem addArithProg_one (a d : M) : addArithProg a d 1 = {a} := by
  simp [addArithProg]

/-- An arithmetic progression of length parameter `2` equals `{a, a + d}`. -/
theorem addArithProg_two (a d : M) : addArithProg a d 2 = {a, a + d} := by
  ext x
  simp only [mem_addArithProg, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩

/-- Extending `Finset.addArithProg a d k` by one term inserts `a + k • d`. -/
theorem addArithProg_succ (a d : M) (k : ℕ) :
    addArithProg a d (k + 1) = insert (a + k • d) (addArithProg a d k) := by
  rw [addArithProg, Finset.range_add_one, Finset.image_insert, ← addArithProg]

@[simp]
theorem addArithProg_nonempty {a d : M} {k : ℕ} :
    (addArithProg a d k).Nonempty ↔ 0 < k := by
  simp [addArithProg]

/-- Cardinality upper bound `#(Finset.addArithProg a d k) ≤ k`. -/
theorem card_addArithProg_le (a d : M) (k : ℕ) : #(addArithProg a d k) ≤ k :=
  (Finset.card_image_le).trans_eq (Finset.card_range k)

/-- Translating `Finset.addArithProg a d k` by `c` shifts its base point to `c + a`. -/
theorem vadd_addArithProg (c a d : M) (k : ℕ) :
    c +ᵥ addArithProg a d k = addArithProg (c + a) d k := by
  ext x
  simp [Finset.mem_vadd_finset, add_assoc]

/-- Sumset formula for two nonempty finite arithmetic progressions sharing a common difference `d`:
`P(a, d, k) + P(b, d, l) = P(a + b, d, k + l - 1)`. -/
theorem addArithProg_add {a b d : M} {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    addArithProg a d k + addArithProg b d l = addArithProg (a + b) d (k + l - 1) := by
  ext z
  simp only [Finset.mem_add, mem_addArithProg]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨i + j, by omega, ?_⟩
    rw [add_nsmul]
    abel
  · rintro ⟨m, hm, rfl⟩
    refine ⟨a + (min m (k - 1)) • d, ⟨min m (k - 1), by omega, rfl⟩,
      b + (m - min m (k - 1)) • d, ⟨m - min m (k - 1), by omega, rfl⟩, ?_⟩
    have hsum : min m (k - 1) + (m - min m (k - 1)) = m := by omega
    conv_rhs => rw [← hsum, add_nsmul]
    abel

end ArithProg

section IsArithProgWith

variable {M : Type*} [AddCommMonoid M]

/-- A finset `A : Finset M` is a *finite arithmetic progression with common difference `d`*
(`Finset.IsArithProgWith A d`) if its underlying set `(A : Set M)` is an arithmetic progression with
common difference `d`. -/
@[expose] def IsArithProgWith (A : Finset M) (d : M) : Prop :=
  (A : Set M).IsArithProgWith d

/-- Definitional equality for `Finset.IsArithProgWith`. -/
theorem isArithProgWith_def (A : Finset M) (d : M) :
    A.IsArithProgWith d = (A : Set M).IsArithProgWith d := rfl

/-- Characterization of `Finset.IsArithProgWith` via `Set.IsArithProgWith` on `(A : Set M)`. -/
@[simp, grind =]
theorem isArithProgWith_iff {A : Finset M} {d : M} :
    A.IsArithProgWith d ↔ (A : Set M).IsArithProgWith d := Iff.rfl

/-- Over an additive commutative monoid with decidable equality, `A : Finset M` is an arithmetic
progression with common difference `d` if and only if `A = Finset.addArithProg a d k` for some
`a : M` and `k : ℕ`. -/
theorem isArithProgWith_iff_exists_addArithProg [DecidableEq M] {A : Finset M} {d : M} :
    A.IsArithProgWith d ↔ ∃ a : M, ∃ k : ℕ, A = addArithProg a d k := by
  rw [isArithProgWith_def, Set.isArithProgWith_iff]
  simp_rw [← coe_addArithProg, Finset.coe_inj]

/-- The empty finset is an arithmetic progression with every common difference `d`. -/
theorem isArithProgWith_empty (d : M) : (∅ : Finset M).IsArithProgWith d := by
  rw [isArithProgWith_def, Finset.coe_empty]
  exact Set.isArithProgWith_empty d

/-- Every singleton finset `{x}` is an arithmetic progression with every common difference `d`. -/
theorem isArithProgWith_singleton (x d : M) : ({x} : Finset M).IsArithProgWith d := by
  rw [isArithProgWith_def, Finset.coe_singleton]
  exact Set.isArithProgWith_singleton x d

/-- Closure of `Finset.IsArithProgWith` under pointwise finset addition. -/
theorem IsArithProgWith.add [DecidableEq M] {A B : Finset M} {d : M} (hA : A.IsArithProgWith d)
    (hB : B.IsArithProgWith d) : (A + B).IsArithProgWith d := by
  rw [isArithProgWith_def, Finset.coe_add]
  exact Set.IsArithProgWith.add hA hB

/-- Closure of `Finset.IsArithProgWith` under translation. -/
theorem IsArithProgWith.vadd [DecidableEq M] (c : M) {A : Finset M} {d : M}
    (hA : A.IsArithProgWith d) : (c +ᵥ A).IsArithProgWith d := by
  rw [isArithProgWith_def, Finset.coe_vadd_finset]
  exact Set.IsArithProgWith.vadd c hA

end IsArithProgWith

section IsArithProgWithGroup

variable {G : Type*} [AddCommGroup G]

/-- Every two-element finset `{x, y}` in an additive abelian group is an arithmetic progression
with common difference `y - x`. -/
theorem isArithProgWith_pair [DecidableEq G] (x y : G) :
    ({x, y} : Finset G).IsArithProgWith (y - x) := by
  rw [isArithProgWith_def, Finset.coe_insert, Finset.coe_singleton]
  exact Set.isArithProgWith_pair x y

/-- Reversing the common difference of a finset arithmetic progression in an additive abelian
group. -/
theorem IsArithProgWith.neg_right {A : Finset G} {d : G} (hA : A.IsArithProgWith d) :
    A.IsArithProgWith (-d) :=
  Set.IsArithProgWith.neg_right hA

/-- Equivalence between common differences `-d` and `d` for `Finset.IsArithProgWith`. -/
theorem isArithProgWith_neg_right {A : Finset G} {d : G} :
    A.IsArithProgWith (-d) ↔ A.IsArithProgWith d :=
  Set.isArithProgWith_neg_right

/-- Negating a finset arithmetic progression with common difference `d` preserves common difference
`d`. -/
theorem IsArithProgWith.neg [DecidableEq G] {A : Finset G} {d : G} (hA : A.IsArithProgWith d) :
    (-A).IsArithProgWith d := by
  rw [isArithProgWith_def, Finset.coe_neg]
  exact Set.IsArithProgWith.neg hA

/-- A negated finset `-A` has common difference `d` if and only if `A` has common difference `d`. -/
theorem isArithProgWith_neg [DecidableEq G] {A : Finset G} {d : G} :
    (-A).IsArithProgWith d ↔ A.IsArithProgWith d := by
  rw [isArithProgWith_def, isArithProgWith_def, Finset.coe_neg]
  exact Set.isArithProgWith_neg

/-- Translation invariance of `Finset.IsArithProgWith` in an additive abelian group. -/
theorem isArithProgWith_vadd_iff [DecidableEq G] {c : G} {A : Finset G} {d : G} :
    (c +ᵥ A).IsArithProgWith d ↔ A.IsArithProgWith d := by
  rw [isArithProgWith_def, isArithProgWith_def, Finset.coe_vadd_finset]
  exact Set.isArithProgWith_vadd_iff

end IsArithProgWithGroup

end Finset

/-! ### 2. Arithmetic progressions, complements, and shift characterizations in `ZMod p` -/

namespace ZMod

/-- Left multiplication by a nonzero residue `d : ZMod p` (`p` prime) bundled as an additive
automorphism `ZMod p ≃+ ZMod p` with inverse `x ↦ d⁻¹ * x`. -/
@[expose] def mulLeftAddEquiv {p : ℕ} (hp : p.Prime) {d : ZMod p} (hd : d ≠ 0) :
    ZMod p ≃+ ZMod p where
  toFun x := d * x
  invFun x := d⁻¹ * x
  left_inv x := by
    have : Fact p.Prime := ⟨hp⟩
    dsimp
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  right_inv x := by
    have : Fact p.Prime := ⟨hp⟩
    dsimp
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  map_add' x y := mul_add d x y

@[simp]
theorem mulLeftAddEquiv_apply {p : ℕ} (hp : p.Prime) {d : ZMod p} (hd : d ≠ 0) (x : ZMod p) :
    mulLeftAddEquiv hp hd x = d * x := rfl

@[simp]
theorem mulLeftAddEquiv_symm_apply {p : ℕ} (hp : p.Prime) {d : ZMod p} (hd : d ≠ 0) (x : ZMod p) :
    (mulLeftAddEquiv hp hd).symm x = d⁻¹ * x := rfl

/-- Injectivity of the progression parametrization `i ↦ a + i • d` on `{0, ..., p - 1}` for a
nonzero common difference `d ≠ 0` in `ZMod p` (`p` prime). -/
private lemma injOn_add_nsmul_Iio {p : ℕ} (hp : p.Prime) (a : ZMod p) {d : ZMod p} (hd : d ≠ 0) :
    Set.InjOn (fun i : ℕ ↦ a + i • d) (Set.Iio p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  have hmul : (i : ZMod p) * d = (j : ZMod p) * d := by
    simpa [nsmul_eq_mul] using add_left_cancel hij
  have hcast : (i : ZMod p) = (j : ZMod p) := mul_right_cancel₀ hd hmul
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval

/-- For `p` prime, `d ≠ 0` in `ZMod p`, and `k ≤ p`, `#(Finset.addArithProg a d k) = k`. -/
theorem card_addArithProg_of_le {p : ℕ} (hp : p.Prime) (a : ZMod p) {d : ZMod p} (hd : d ≠ 0)
    {k : ℕ} (hk : k ≤ p) : #(Finset.addArithProg a d k) = k := by
  rw [Finset.addArithProg, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.coe_range] at hi hj
  exact injOn_add_nsmul_Iio hp a hd (Set.Iio_subset_Iio hk hi) (Set.Iio_subset_Iio hk hj) hij

/-- For `p` prime, `d ≠ 0` in `ZMod p`, and `p ≤ k`, `Finset.addArithProg a d k` covers all of
`ZMod p`. -/
theorem addArithProg_eq_univ_of_le {p : ℕ} [Fact p.Prime] (a : ZMod p) {d : ZMod p} (hd : d ≠ 0)
    {k : ℕ} (hk : p ≤ k) : Finset.addArithProg a d k = Finset.univ := by
  have hp : p.Prime := Fact.out
  have hsub : Finset.addArithProg a d p ⊆ Finset.addArithProg a d k :=
    Finset.image_subset_image (Finset.range_mono hk)
  have hp_univ : Finset.addArithProg a d p = Finset.univ :=
    Finset.eq_univ_of_card _ ((card_addArithProg_of_le hp a hd le_rfl).trans (ZMod.card p).symm)
  exact Finset.eq_univ_of_forall fun x ↦ hsub (hp_univ ▸ Finset.mem_univ x)

/-- For `p` prime and `d ≠ 0` in `ZMod p`, `#(Finset.addArithProg a d k) = min p k`. -/
theorem card_addArithProg {p : ℕ} (hp : p.Prime) (a : ZMod p) {d : ZMod p} (hd : d ≠ 0) (k : ℕ) :
    #(Finset.addArithProg a d k) = min p k := by
  have : Fact p.Prime := ⟨hp⟩
  rcases le_total k p with hkp | hpk
  · rw [min_eq_right hkp, card_addArithProg_of_le hp a hd hkp]
  · rw [min_eq_left hpk, addArithProg_eq_univ_of_le a hd hpk, Finset.card_univ, ZMod.card]

/-- Canonical-length characterization in `ZMod p` (`p` prime, `d ≠ 0`): a finset `A` is an
arithmetic progression with common difference `d` if and only if `A = Finset.addArithProg a d #A`
for some base point `a : ZMod p`. -/
theorem isArithProgWith_finset_iff {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)} {d : ZMod p}
    (hd : d ≠ 0) : A.IsArithProgWith d ↔ ∃ a : ZMod p, A = Finset.addArithProg a d #A := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.isArithProgWith_iff_exists_addArithProg]
  constructor
  · rintro ⟨a, k, rfl⟩
    refine ⟨a, ?_⟩
    rw [card_addArithProg hp a hd k]
    rcases le_total k p with hkp | hpk
    · rw [min_eq_right hkp]
    · rw [min_eq_left hpk, addArithProg_eq_univ_of_le a hd hpk,
        addArithProg_eq_univ_of_le a hd le_rfl]
  · rintro ⟨a, ha⟩
    exact ⟨a, #A, ha⟩

/-- Unit-dilation interval normalization via `ZMod.mulLeftAddEquiv`: for `p` prime, `d ≠ 0`, and
any arithmetic progression `A : Set (ZMod p)` with common difference `d`, `(mulLeftAddEquiv hp
hd).symm` maps `A` onto the consecutive modular interval `{a₀ + (i : ZMod p) | i < A.ncard}`. -/
theorem exists_mulLeftAddEquiv_symm_image_eq_Iio_ncard {p : ℕ} (hp : p.Prime) {A : Set (ZMod p)}
    {d : ZMod p} (hd : d ≠ 0) (hA : A.IsArithProgWith d) :
    ∃ a₀ : ZMod p, (mulLeftAddEquiv hp hd).symm '' A =
      (fun i : ℕ ↦ a₀ + (i : ZMod p)) '' Set.Iio A.ncard := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  have hA' : A.toFinset.IsArithProgWith d := by
    rwa [Finset.isArithProgWith_def, Set.coe_toFinset]
  obtain ⟨a, ha⟩ := (isArithProgWith_finset_iff hp hd).mp hA'
  have hncard : A.ncard = #A.toFinset := Set.ncard_eq_toFinset_card' A
  have hAeq : A = (fun i : ℕ ↦ a + i • d) '' Set.Iio A.ncard := by
    conv_lhs => rw [← Set.coe_toFinset A, ha]
    rw [Finset.coe_addArithProg, ← hncard]
  refine ⟨d⁻¹ * a, ?_⟩
  conv_lhs => rw [hAeq]
  rw [← Set.image_comp]
  congr 1
  ext i
  simp [mul_add, nsmul_eq_mul, mul_left_comm d⁻¹ (i : ZMod p) d, inv_mul_cancel₀ hd]

/-- Explicit `d⁻¹ * x` form of unit-dilation interval normalization in `ZMod p` (`p` prime,
`d ≠ 0`): if `A.IsArithProgWith d`, then `(d⁻¹ * ·) '' A` is a consecutive modular interval of
length `A.ncard`. -/
theorem exists_image_inv_mul_eq_Iio_ncard {p : ℕ} (hp : p.Prime) {A : Set (ZMod p)} {d : ZMod p}
    (hd : d ≠ 0) (hA : A.IsArithProgWith d) :
    ∃ a₀ : ZMod p, (fun x : ZMod p ↦ d⁻¹ * x) '' A =
      (fun i : ℕ ↦ a₀ + (i : ZMod p)) '' Set.Iio A.ncard :=
  exists_mulLeftAddEquiv_symm_image_eq_Iio_ncard hp hd hA

/-- Explicit formula for the complement of `Finset.addArithProg a d k` (`k ≤ p`) in `ZMod p` (`p`
prime, `d ≠ 0`). -/
theorem univ_sdiff_addArithProg {p : ℕ} [Fact p.Prime] (a : ZMod p) {d : ZMod p} (hd : d ≠ 0)
    {k : ℕ} (hk : k ≤ p) :
    Finset.univ \ Finset.addArithProg a d k = Finset.addArithProg (a + k • d) d (p - k) := by
  have hp : p.Prime := Fact.out
  have hdisj :
      Disjoint (Finset.addArithProg a d k) (Finset.addArithProg (a + k • d) d (p - k)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_addArithProg] at hx₁ hx₂
    rcases hx₁ with ⟨i, hi, rfl⟩
    rcases hx₂ with ⟨j, hj, hj_eq⟩
    have hij : a + (k + j) • d = a + i • d := by
      calc
        a + (k + j) • d = a + k • d + j • d := by rw [add_nsmul, add_assoc]
        _ = a + i • d := hj_eq
    have heq := injOn_add_nsmul_Iio hp a hd (show k + j < p by omega) (show i < p by omega) hij
    omega
  have hunion :
      Finset.addArithProg a d k ∪ Finset.addArithProg (a + k • d) d (p - k) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hdisj, card_addArithProg_of_le hp a hd hk,
      card_addArithProg_of_le hp (a + k • d) hd (Nat.sub_le p k), ZMod.card]
    omega
  rw [← hunion, Finset.union_sdiff_cancel_left hdisj]

end ZMod

/-- In `ZMod p` (`p` prime), the complement `Finset.univ \ A` of an arithmetic progression with
nonzero common difference `d ≠ 0` is an arithmetic progression with the same common difference
`d`. -/
theorem Finset.IsArithProgWith.univ_sdiff {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {d : ZMod p}
    (hd : d ≠ 0) (hA : A.IsArithProgWith d) : (Finset.univ \ A).IsArithProgWith d := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := (ZMod.isArithProgWith_finset_iff hp hd).mp hA
  have hle : #A ≤ p := by
    simpa [ZMod.card] using Finset.card_le_univ A
  have hsdiff : Finset.univ \ A = Finset.addArithProg (a + #A • d) d (p - #A) := by
    conv_lhs => rw [ha]
    exact ZMod.univ_sdiff_addArithProg a hd hle
  rw [hsdiff, Finset.isArithProgWith_iff_exists_addArithProg]
  exact ⟨a + #A • d, p - #A, rfl⟩

/-- In `ZMod p` (`p` prime, `d ≠ 0`), the set complement `Aᶜ` of an arithmetic progression with
common difference `d` is an arithmetic progression with common difference `d`. -/
theorem Set.IsArithProgWith.compl_zmod {p : ℕ} (hp : p.Prime) {A : Set (ZMod p)} {d : ZMod p}
    (hd : d ≠ 0) (hA : A.IsArithProgWith d) : Aᶜ.IsArithProgWith d := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  have hA' : A.toFinset.IsArithProgWith d := by
    rwa [Finset.isArithProgWith_def, Set.coe_toFinset]
  have hc := hA'.univ_sdiff hd
  rw [Finset.isArithProgWith_def, Finset.coe_sdiff, Finset.coe_univ, Set.coe_toFinset] at hc
  rwa [Set.compl_eq_univ_sdiff]

namespace ZMod

/-- In `ZMod p` (`p` prime, `d ≠ 0`), `Finset.univ \ A` is an arithmetic progression with common
difference `d` if and only if `A` is. -/
theorem isArithProgWith_univ_sdiff_iff {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {d : ZMod p}
    (hd : d ≠ 0) : (Finset.univ \ A).IsArithProgWith d ↔ A.IsArithProgWith d :=
  ⟨fun h ↦ by simpa using h.univ_sdiff hd, fun h ↦ h.univ_sdiff hd⟩

/-- In `ZMod p` (`p` prime, `d ≠ 0`), `Aᶜ` is an arithmetic progression with common difference `d`
if and only if `A` is. -/
theorem isArithProgWith_compl_iff {p : ℕ} (hp : p.Prime) {A : Set (ZMod p)} {d : ZMod p}
    (hd : d ≠ 0) : Aᶜ.IsArithProgWith d ↔ A.IsArithProgWith d :=
  ⟨fun h ↦ compl_compl A ▸ h.compl_zmod hp hd, fun h ↦ h.compl_zmod hp hd⟩

/-- No nonzero residue in `ZMod p` (`p` prime) stabilizes a nonempty proper finset `S`. -/
theorem vadd_ne_self_of_nonempty_of_card_lt {p : ℕ} (hp : p.Prime) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hlt : #S < p) {g : ZMod p} (hg : g ≠ 0) : g +ᵥ S ≠ S := by
  intro hstab
  obtain ⟨s₀, hs₀⟩ := hS
  have hmem : ∀ m : ℕ, s₀ + m • g ∈ S := by
    intro m
    induction m with
    | zero => simpa using hs₀
    | succ m ih =>
      have hv : g + (s₀ + m • g) ∈ g +ᵥ S := Finset.mem_vadd_finset.mpr ⟨s₀ + m • g, ih, rfl⟩
      rw [hstab] at hv
      convert hv using 1
      rw [add_nsmul, one_nsmul]
      abel
  have hsub : Finset.addArithProg s₀ g p ⊆ S := by
    intro x hx
    rcases Finset.mem_addArithProg.mp hx with ⟨m, _, rfl⟩
    exact hmem m
  have hcard := (card_addArithProg_of_le hp s₀ hg le_rfl).symm.trans_le (Finset.card_le_card hsub)
  omega

/-- Pointwise identity `A + {0, d} = A ∪ (d +ᵥ A)` in an additive commutative monoid. -/
private lemma add_pair_zero_eq_union_vadd {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (A : Finset M) (d : M) : A + ({0, d} : Finset M) = A ∪ (d +ᵥ A) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases hb with hb0 | hbd
    · subst b
      exact Or.inl (by simpa using ha)
    · subst b
      exact Or.inr ⟨a, ha, add_comm d a⟩
  · rintro (hx | ⟨a, ha, rfl⟩)
    · exact ⟨x, hx, 0, Or.inl rfl, add_zero x⟩
    · exact ⟨a, ha, d, Or.inr rfl, add_comm a d⟩

/-- Boundary characterization of arithmetic progressions in `ZMod p` (`p` prime, `d ≠ 0`): a
nonempty proper finset `A` (`#A < p`) is an arithmetic progression with common difference `d` if
and only if `#((d +ᵥ A) \ A) = 1`. -/
theorem isArithProgWith_iff_card_vadd_sdiff_eq_one {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)}
    (hA_ne : A.Nonempty) (hA_lt : #A < p) {d : ZMod p} (hd : d ≠ 0) :
    A.IsArithProgWith d ↔ #((d +ᵥ A) \ A) = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hA
    obtain ⟨a, ha⟩ := (isArithProgWith_finset_iff hp hd).mp hA
    set k := #A
    have hk_pos : 1 ≤ k := Finset.one_le_card.mpr hA_ne
    have hsdiff : (d +ᵥ Finset.addArithProg a d k) \ Finset.addArithProg a d k = {a + k • d} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_vadd_finset, vadd_eq_add, Finset.mem_addArithProg,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨y, ⟨i, hi, rfl⟩, rfl⟩, hnot⟩
        have hstep : d + (a + i • d) = a + (i + 1) • d := by
          rw [add_nsmul, one_nsmul]; abel
        rw [hstep] at hnot ⊢
        have hik : i + 1 = k := by
          by_contra hne
          exact hnot ⟨i + 1, by omega, rfl⟩
        rw [hik]
      · rintro rfl
        refine ⟨⟨a + (k - 1) • d, ⟨k - 1, by omega, rfl⟩, ?_⟩, ?_⟩
        · have hk1 : (k - 1) + 1 = k := by omega
          calc
            d + (a + (k - 1) • d) = a + ((k - 1) + 1) • d := by rw [add_nsmul, one_nsmul]; abel
            _ = a + k • d := by rw [hk1]
        · rintro ⟨j, hj, hjk⟩
          have heq := injOn_add_nsmul_Iio hp a hd (show j < p by omega) hA_lt hjk
          omega
    have hgoal : (d +ᵥ A) \ A = {a + k • d} := by
      conv_lhs => rw [ha]
      exact hsdiff
    rw [hgoal, Finset.card_singleton]
  · intro hcard
    have hcard_rev : #(A \ (d +ᵥ A)) = 1 := by
      have h1 := Finset.card_sdiff_add_card_inter A (d +ᵥ A)
      have h2 := Finset.card_sdiff_add_card_inter (d +ᵥ A) A
      have h3 : #(d +ᵥ A) = #A := Finset.card_vadd_finset d A
      rw [Finset.inter_comm] at h2
      omega
    obtain ⟨a, ha_mem⟩ : (A \ (d +ᵥ A)).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at ha_mem
    rcases ha_mem with ⟨haA, ha_not_vadd⟩
    let f : ℕ → ZMod p := fun m ↦ a + m • d
    have hf0 : f 0 ∈ A := by simpa [f] using haA
    have hfp1 : f (p - 1) ∉ A := by
      intro hmem
      apply ha_not_vadd
      rw [Finset.mem_vadd_finset]
      refine ⟨f (p - 1), hmem, ?_⟩
      have hp1 : (p - 1) + 1 = p := by
        have := hp.two_le
        omega
      calc
        d + (a + (p - 1) • d) = a + ((p - 1) + 1) • d := by rw [add_nsmul, one_nsmul]; abel
        _ = a + p • d := by rw [hp1]
        _ = a := by simp [nsmul_eq_mul]
    have hdrop_mem : ∀ m, m + 1 < p → f m ∈ A → f (m + 1) ∉ A → f (m + 1) ∈ (d +ᵥ A) \ A := by
      intro m _ hfm hfm1
      rw [Finset.mem_sdiff, Finset.mem_vadd_finset]
      refine ⟨⟨f m, hfm, ?_⟩, hfm1⟩
      dsimp [f]
      rw [add_nsmul, one_nsmul]
      abel
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard
    have hdrop_unique : ∀ m₁ m₂, m₁ + 1 < p → m₂ + 1 < p →
        f m₁ ∈ A → f (m₁ + 1) ∉ A → f m₂ ∈ A → f (m₂ + 1) ∉ A → m₁ = m₂ := by
      intro m₁ m₂ hm₁ hm₂ h1 h1' h2 h2'
      have hy₁ : f (m₁ + 1) = y :=
        Finset.mem_singleton.mp (hy_eq ▸ hdrop_mem m₁ hm₁ h1 h1')
      have hy₂ : f (m₂ + 1) = y :=
        Finset.mem_singleton.mp (hy_eq ▸ hdrop_mem m₂ hm₂ h2 h2')
      have hinj := injOn_add_nsmul_Iio hp a hd hm₁ hm₂ (hy₁.trans hy₂.symm)
      omega
    have hex_not : ∃ k, f k ∉ A := ⟨p - 1, hfp1⟩
    classical
    let k₀ := Nat.find hex_not
    have hk₀_not : f k₀ ∉ A := Nat.find_spec hex_not
    have hk₀_le : k₀ ≤ p - 1 := Nat.find_min' hex_not hfp1
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      exact hk₀_not (hk0 ▸ hf0)
    have hk₀_lt : ∀ m < k₀, f m ∈ A :=
      fun m hm ↦ Decidable.byContradiction (Nat.find_min hex_not hm)
    have hm₀_in : f (k₀ - 1) ∈ A := hk₀_lt (k₀ - 1) (by omega)
    have hm₀_out : f ((k₀ - 1) + 1) ∉ A := by
      have : (k₀ - 1) + 1 = k₀ := by omega
      rwa [this]
    have hnone_ge : ∀ m, k₀ ≤ m → m < p → f m ∉ A := by
      intro m₁ hm₁_ge hm₁_lt hfm₁
      have hex₁ : ∃ n, m₁ < n ∧ f n ∉ A := by
        refine ⟨p - 1, ?_, hfp1⟩
        by_contra hge
        have heq : m₁ = p - 1 := by omega
        exact hfp1 (heq ▸ hfm₁)
      let k₁ := Nat.find hex₁
      have hk₁_spec := Nat.find_spec hex₁
      have hk₁_le : k₁ ≤ p - 1 := by
        refine Nat.find_min' hex₁ ⟨?_, hfp1⟩
        by_contra hge
        have heq : m₁ = p - 1 := by omega
        exact hfp1 (heq ▸ hfm₁)
      have hm₁_in : f (k₁ - 1) ∈ A := by
        rcases eq_or_lt_of_le (show m₁ ≤ k₁ - 1 by omega) with heq | hlt
        · exact heq ▸ hfm₁
        · exact Decidable.byContradiction fun hnot ↦
            Nat.find_min hex₁ (show k₁ - 1 < k₁ by omega) ⟨hlt, hnot⟩
      have hm₁_out : f ((k₁ - 1) + 1) ∉ A := by
        have hk₁_eq : (k₁ - 1) + 1 = k₁ := by omega
        rw [hk₁_eq]
        exact hk₁_spec.2
      have heq_idx := hdrop_unique (k₀ - 1) (k₁ - 1)
        (by have := hp.two_le; omega) (by have := hp.two_le; omega)
        hm₀_in hm₀_out hm₁_in hm₁_out
      omega
    rw [Finset.isArithProgWith_iff_exists_addArithProg]
    refine ⟨a, k₀, ?_⟩
    ext x
    have : Fact p.Prime := ⟨hp⟩
    have huniv : x ∈ Finset.addArithProg a d p := by
      rw [addArithProg_eq_univ_of_le a hd le_rfl]
      exact Finset.mem_univ x
    obtain ⟨m, hm_lt, rfl⟩ := Finset.mem_addArithProg.mp huniv
    change f m ∈ A ↔ _
    rw [Finset.mem_addArithProg]
    constructor
    · intro hfm
      refine ⟨m, ?_, rfl⟩
      by_contra hge
      exact hnone_ge m (by omega) hm_lt hfm
    · rintro ⟨i, hi, hfi⟩
      have him := injOn_add_nsmul_Iio hp a hd (show i < p by omega) hm_lt hfi
      exact him ▸ hk₀_lt i hi

/-- Right-shift image variant of the boundary characterization in `ZMod p` (`p` prime, `d ≠ 0`):
`A.IsArithProgWith d ↔ #((A.image (· + d)) \ A) = 1` for nonempty proper `A`. -/
theorem isArithProgWith_iff_card_image_add_sdiff_eq_one {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} (hA_ne : A.Nonempty) (hA_lt : #A < p) {d : ZMod p} (hd : d ≠ 0) :
    A.IsArithProgWith d ↔ #((A.image (· + d)) \ A) = 1 := by
  have himg : A.image (· + d) = d +ᵥ A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_vadd_finset, vadd_eq_add]
    exact exists_congr fun y ↦ and_congr_right'
      ⟨fun h ↦ (add_comm d y).trans h, fun h ↦ (add_comm y d).trans h⟩
  rw [himg, isArithProgWith_iff_card_vadd_sdiff_eq_one hp hA_ne hA_lt hd]

/-- Two-point sumset characterization of arithmetic progressions in `ZMod p` (`p` prime, `d ≠ 0`):
for `A.Nonempty` and `#A < p`, `A.IsArithProgWith d ↔ #(A + {0, d}) = #A + 1`. -/
theorem isArithProgWith_iff_card_add_pair {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)}
    (hA_ne : A.Nonempty) (hA_lt : #A < p) {d : ZMod p} (hd : d ≠ 0) :
    A.IsArithProgWith d ↔ #(A + ({0, d} : Finset (ZMod p))) = #A + 1 := by
  rw [isArithProgWith_iff_card_vadd_sdiff_eq_one hp hA_ne hA_lt hd, add_pair_zero_eq_union_vadd]
  have hunion : A ∪ (d +ᵥ A) = A ∪ ((d +ᵥ A) \ A) := (Finset.union_sdiff_self_eq_union).symm
  rw [hunion, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  omega

/-- Propagation of progression structure across a critical sumset in `ZMod p` (`p` prime): if
`A` is nonempty, `2 ≤ #B`, `#(A + B) = #A + #B - 1 ≤ p - 2`, and `B` is an arithmetic progression
with nonzero common difference `d ≠ 0`, then `A` is also an arithmetic progression with common
difference `d`. -/
theorem isArithProgWith_of_card_add_eq {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hA_ne : A.Nonempty) (hB : 2 ≤ #B) (hAB_top : #(A + B) ≤ p - 2)
    (hAB_eq : #(A + B) = #A + #B - 1) {d : ZMod p} (hd : d ≠ 0)
    (hB_ap : B.IsArithProgWith d) : A.IsArithProgWith d := by
  obtain ⟨b, hb⟩ := (isArithProgWith_finset_iff hp hd).mp hB_ap
  set B' := Finset.addArithProg b d (#B - 1)
  set A' := A + ({0, d} : Finset (ZMod p))
  have hA_pos : 1 ≤ #A := Finset.one_le_card.mpr hA_ne
  have hB'_card : #B' = #B - 1 := card_addArithProg_of_le hp b hd (by omega)
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  have hpair_ne : ({0, d} : Finset (ZMod p)).Nonempty := Finset.insert_nonempty 0 {d}
  have hA'_ne : A'.Nonempty := hA_ne.add hpair_ne
  have hB_decomp : B = B' + ({0, d} : Finset (ZMod p)) := by
    have hsum := Finset.addArithProg_add (a := b) (b := 0) (d := d)
      (k := #B - 1) (l := 2) (by omega) (by omega)
    rw [Finset.addArithProg_two, zero_add, add_zero, show #B - 1 + 2 - 1 = #B by omega] at hsum
    exact hb.trans hsum.symm
  have hAB_sum : B' + A' = A + B := by
    dsimp [A']
    rw [hB_decomp, add_comm A (B' + _), add_assoc, add_comm {0, d} A]
  have hb_mem : b ∈ B' := by
    rw [Finset.mem_addArithProg]
    exact ⟨0, by omega, by simp⟩
  have hA'_le_AB : #A' ≤ #(A + B) := by
    have hvsub : b +ᵥ A' ⊆ B' + A' := by
      intro x hx
      rcases Finset.mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
      exact Finset.add_mem_add hb_mem hy
    calc
      #A' = #(b +ᵥ A') := (Finset.card_vadd_finset b A').symm
      _ ≤ #(B' + A') := Finset.card_le_card hvsub
      _ = #(A + B) := by rw [hAB_sum]
  have hcd₁ := ZMod.cauchy_davenport hp hA_ne hpair_ne
  have hpair_card : #({0, d} : Finset (ZMod p)) = 2 := Finset.card_pair hd.symm
  rw [hpair_card] at hcd₁
  have hA'_ge : #A + 1 ≤ #A' := by
    change min p (#A + 2 - 1) ≤ #A' at hcd₁
    omega
  have hcd₂ := ZMod.cauchy_davenport hp hB'_ne hA'_ne
  rw [hAB_sum, hB'_card] at hcd₂
  have hA'_le : #A' ≤ #A + 1 := by omega
  have hA'_eq : #A' = #A + 1 := le_antisymm hA'_le hA'_ge
  exact (isArithProgWith_iff_card_add_pair hp hA_ne (by omega) hd).mpr hA'_eq

/-! ### 3. Dyson's `e`-transform, complement duality, and Vosper's theorem -/

/-- Pointwise translation distributes out of finset addition: `X + (c +ᵥ Y) = c +ᵥ (X + Y)`. -/
private lemma add_vadd_finset_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (c : G) : X + (c +ᵥ Y) = c +ᵥ (X + Y) := by
  ext z
  simp only [Finset.mem_add, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, c + y, ⟨y, hy, rfl⟩, by abel⟩

/-- Dyson `e`-transform selection step: if `0 ∈ Y`, `2 ≤ #X`, `3 ≤ #Y`, and
`#(X + Y) = #X + #Y - 1 ≤ p - 2` in `ZMod p` (`p` prime), there exists `z ∈ X` whose Dyson
`e`-transform `(X', Y') := Finset.addDysonETransform z (X, Y)` satisfies `2 ≤ #Y' < #Y`. -/
private lemma exists_dyson_step_of_card_three_le {p : ℕ} (hp : p.Prime) {X Y : Finset (ZMod p)}
    (h0_Y : (0 : ZMod p) ∈ Y) (hX : 2 ≤ #X) (hY3 : 3 ≤ #Y) (hXY_top : #(X + Y) ≤ p - 2)
    (hXY_eq : #(X + Y) = #X + #Y - 1) :
    ∃ z : ZMod p, 2 ≤ #(Finset.addDysonETransform z (X, Y)).2 ∧
      #(Finset.addDysonETransform z (X, Y)).2 < #Y := by
  let K := X.filter fun z ↦ z +ᵥ Y ⊆ X
  have hKY_sub : K + Y ⊆ X := by
    intro w hw
    rcases Finset.mem_add.mp hw with ⟨z, hz, y, hy, rfl⟩
    exact (Finset.mem_filter.mp hz).2 (Finset.mem_vadd_finset.mpr ⟨y, hy, rfl⟩)
  have hXK_two : 2 ≤ #(X \ K) := by
    by_contra hlt2
    have hK_sub : K ⊆ X := Finset.filter_subset _ X
    have hK_card_sum : #(X \ K) + #K = #X := Finset.card_sdiff_add_card_eq_card hK_sub
    have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
    have hY_ne : Y.Nonempty := ⟨0, h0_Y⟩
    have hcd := ZMod.cauchy_davenport hp hK_ne hY_ne
    have hKY_le : #(K + Y) ≤ #X := Finset.card_le_card hKY_sub
    omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hz₁₂⟩ := Finset.one_lt_card.mp (show 1 < #(X \ K) by omega)
  have hdyson_props : ∀ z ∈ X \ K,
      (0 : ZMod p) ∈ (Finset.addDysonETransform z (X, Y)).2 ∧
      #(Finset.addDysonETransform z (X, Y)).2 < #Y := by
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_filter] at hz
    have hzX : z ∈ X := hz.1
    have hnsub : ¬(z +ᵥ Y ⊆ X) := fun h ↦ hz.2 ⟨hzX, h⟩
    refine ⟨?_, ?_⟩
    · simp only [Finset.addDysonETransform_snd, Finset.mem_inter, Finset.mem_vadd_finset,
        vadd_eq_add]
      exact ⟨h0_Y, z, hzX, neg_add_cancel z⟩
    · obtain ⟨y, hyY, hy_notX⟩ := Finset.not_subset.mp hnsub
      rcases Finset.mem_vadd_finset.mp hyY with ⟨y', hy', rfl⟩
      refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun hsub ↦ hy_notX ?_⟩
      have hy'_mem := hsub hy'
      simp only [Finset.addDysonETransform_snd, Finset.mem_inter, Finset.mem_vadd_finset,
        vadd_eq_add] at hy'_mem
      rcases hy'_mem.2 with ⟨x, hx, hx_eq⟩
      have hzy : z + y' = x := by
        calc
          z + y' = z + (-z + x) := by rw [hx_eq]
          _ = x := add_neg_cancel_left z x
      rw [vadd_eq_add, hzy]
      exact hx
  have hnot_both_one :
      2 ≤ #(Finset.addDysonETransform z₁ (X, Y)).2 ∨
      2 ≤ #(Finset.addDysonETransform z₂ (X, Y)).2 := by
    by_contra hboth
    push Not at hboth
    have hone : ∀ z ∈ X \ K, #(Finset.addDysonETransform z (X, Y)).2 < 2 →
        (X + Y) \ X = z +ᵥ (Y.erase 0) := by
      intro z hz hlt
      have h0_mem := (hdyson_props z hz).1
      have hcard_pos : 1 ≤ #(Finset.addDysonETransform z (X, Y)).2 :=
        Finset.one_le_card.mpr ⟨0, h0_mem⟩
      have hcard_one : #(Finset.addDysonETransform z (X, Y)).2 = 1 := by omega
      have heq_zero : (Finset.addDysonETransform z (X, Y)).2 = {0} := by
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_one
        have h0w : (0 : ZMod p) = w := Finset.mem_singleton.mp (hw ▸ h0_mem)
        exact h0w ▸ hw
      have hzX : z ∈ X := (Finset.mem_sdiff.mp hz).1
      have hfst_card : #(Finset.addDysonETransform z (X, Y)).1 = #(X + Y) := by
        have hsum_card := Finset.addDysonETransform.card z (X, Y)
        dsimp at hsum_card
        rw [hXY_eq]
        omega
      have hfst_sub : (Finset.addDysonETransform z (X, Y)).1 ⊆ X + Y := by
        simp only [Finset.addDysonETransform_fst, Finset.union_subset_iff]
        refine ⟨fun x hx ↦ ?_, fun w hw ↦ ?_⟩
        · simpa using Finset.add_mem_add hx h0_Y
        · rcases Finset.mem_vadd_finset.mp hw with ⟨y, hy, rfl⟩
          exact Finset.add_mem_add hzX hy
      have hfst_eq : X ∪ (z +ᵥ Y) = X + Y := by
        rw [← Finset.addDysonETransform_fst z (X, Y)]
        exact Finset.eq_of_subset_of_card_le hfst_sub hfst_card.ge
      have hunion_erase : X ∪ (z +ᵥ (Y.erase 0)) = X + Y := by
        rw [← hfst_eq]
        ext w
        simp only [Finset.mem_union, Finset.mem_vadd_finset, Finset.mem_erase, vadd_eq_add]
        constructor
        · rintro (hw | ⟨y, ⟨_, hy⟩, rfl⟩)
          · exact Or.inl hw
          · exact Or.inr ⟨y, hy, rfl⟩
        · rintro (hw | ⟨y, hy, rfl⟩)
          · exact Or.inl hw
          · by_cases hy0 : y = 0
            · subst hy0
              exact Or.inl (by simpa using hzX)
            · exact Or.inr ⟨y, ⟨hy0, hy⟩, rfl⟩
      have hdisj_erase : Disjoint X (z +ᵥ (Y.erase 0)) := by
        rw [Finset.disjoint_left]
        intro w hwX hw_vadd
        rcases Finset.mem_vadd_finset.mp hw_vadd with ⟨y, hy_er, rfl⟩
        rw [Finset.mem_erase] at hy_er
        have hy_mem : y ∈ (Finset.addDysonETransform z (X, Y)).2 := by
          simp only [Finset.addDysonETransform_snd, Finset.mem_inter, Finset.mem_vadd_finset,
            vadd_eq_add]
          exact ⟨hy_er.2, z + y, hwX, neg_add_cancel_left z y⟩
        rw [heq_zero, Finset.mem_singleton] at hy_mem
        exact hy_er.1 hy_mem
      rw [← hunion_erase, Finset.union_sdiff_cancel_left hdisj_erase]
    have hvadd_eq : z₁ +ᵥ (Y.erase 0) = z₂ +ᵥ (Y.erase 0) :=
      (hone z₁ hz₁ hboth.1).symm.trans (hone z₂ hz₂ hboth.2)
    have hstab : (z₁ - z₂) +ᵥ (Y.erase 0) = Y.erase 0 := by
      calc
        (z₁ - z₂) +ᵥ (Y.erase 0) = (-z₂) +ᵥ (z₁ +ᵥ (Y.erase 0)) := by
          rw [vadd_vadd, sub_eq_neg_add]
        _ = (-z₂) +ᵥ (z₂ +ᵥ (Y.erase 0)) := by rw [hvadd_eq]
        _ = Y.erase 0 := neg_vadd_vadd z₂ _
    have herase_card : #(Y.erase 0) = #Y - 1 := Finset.card_erase_of_mem h0_Y
    have herase_ne : (Y.erase 0).Nonempty := Finset.card_pos.mp (by omega)
    exact vadd_ne_self_of_nonempty_of_card_lt hp herase_ne (by omega)
      (sub_ne_zero.mpr hz₁₂) hstab
  rcases hnot_both_one with h1 | h2
  · exact ⟨z₁, h1, (hdyson_props z₁ hz₁).2⟩
  · exact ⟨z₂, h2, (hdyson_props z₂ hz₂).2⟩

/-- Strong induction on `#Y` via Dyson's `e`-transform (`Finset.addDysonETransform`): for every
critical pair `(X, Y)` in `ZMod p` (`p` prime) with `2 ≤ #X`, `2 ≤ #Y`, and
`#(X + Y) = #X + #Y - 1 ≤ p - 2`, the sumset `X + Y` is an arithmetic progression with a nonzero
common difference. -/
theorem isArithProgWith_add_of_card_add_eq {p : ℕ} (hp : p.Prime) {X Y : Finset (ZMod p)}
    (hX : 2 ≤ #X) (hY : 2 ≤ #Y) (hXY_top : #(X + Y) ≤ p - 2)
    (hXY_eq : #(X + Y) = #X + #Y - 1) :
    ∃ d : ZMod p, d ≠ 0 ∧ (X + Y).IsArithProgWith d := by
  suffices hind : ∀ n : ℕ, ∀ X Y : Finset (ZMod p), #Y = n → 2 ≤ #X → 2 ≤ n →
      #(X + Y) ≤ p - 2 → #(X + Y) = #X + #Y - 1 →
      ∃ d : ZMod p, d ≠ 0 ∧ (X + Y).IsArithProgWith d from
    hind #Y X Y rfl hX hY hXY_top hXY_eq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X Y hn hX hn2 hXY_top hXY_eq
    rcases eq_or_lt_of_le hn2 with rfl | hn3
    · obtain ⟨y₁, y₂, hy₁₂, rfl⟩ := Finset.card_eq_two.mp hn
      set d := y₂ - y₁
      have hd : d ≠ 0 := sub_ne_zero.mpr hy₁₂.symm
      have hY_vadd : ({y₁, y₂} : Finset (ZMod p)) = y₁ +ᵥ ({0, d} : Finset (ZMod p)) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_vadd_finset, vadd_eq_add]
        constructor
        · rintro (hz | hz)
          · subst z
            exact ⟨0, Or.inl rfl, add_zero y₁⟩
          · subst z
            exact ⟨d, Or.inr rfl, add_sub_cancel y₁ y₂⟩
        · rintro ⟨w, hw | hw, rfl⟩
          · subst w
            exact Or.inl (add_zero y₁)
          · subst w
            exact Or.inr (add_sub_cancel y₁ y₂)
      have hsum_vadd : X + ({y₁, y₂} : Finset (ZMod p)) = y₁ +ᵥ (X + {0, d}) := by
        rw [hY_vadd, add_vadd_finset_eq]
      have hcard_pair_sum : #(X + ({0, d} : Finset (ZMod p))) = #X + 1 := by
        have hc : #(y₁ +ᵥ (X + ({0, d} : Finset (ZMod p)))) = #(X + {0, d}) :=
          Finset.card_vadd_finset y₁ _
        rw [← hc, ← hsum_vadd, hXY_eq, Finset.card_pair hy₁₂]
        omega
      have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
      have hX_ap : X.IsArithProgWith d :=
        (isArithProgWith_iff_card_add_pair hp hX_ne (by omega) hd).mpr hcard_pair_sum
      exact ⟨d, hd, hX_ap.add (Finset.isArithProgWith_pair y₁ y₂)⟩
    · obtain ⟨y₀, hy₀⟩ : Y.Nonempty := Finset.card_pos.mp (by omega)
      set Y₀ := (-y₀) +ᵥ Y
      have h0_Y₀ : (0 : ZMod p) ∈ Y₀ := Finset.mem_vadd_finset.mpr ⟨y₀, hy₀, neg_add_cancel y₀⟩
      have hY₀_card : #Y₀ = n := (Finset.card_vadd_finset (-y₀) Y).trans hn
      have hXY₀_vadd : X + Y₀ = (-y₀) +ᵥ (X + Y) := add_vadd_finset_eq X Y (-y₀)
      have hXY₀_card : #(X + Y₀) = #(X + Y) := by rw [hXY₀_vadd, Finset.card_vadd_finset]
      obtain ⟨z, hY'_two, hY'_lt₀⟩ := exists_dyson_step_of_card_three_le hp h0_Y₀ hX
        (by omega) (by omega) (by omega)
      set X' := (Finset.addDysonETransform z (X, Y₀)).1
      set Y' := (Finset.addDysonETransform z (X, Y₀)).2
      have hY'_lt : #Y' < n := hY'_lt₀.trans_eq hY₀_card
      have hcard_sum : #X' + #Y' = #X + #Y₀ := Finset.addDysonETransform.card z (X, Y₀)
      have hX'_two : 2 ≤ #X' := by omega
      have hsub_sum : X' + Y' ⊆ X + Y₀ := Finset.addDysonETransform.subset z (X, Y₀)
      have hX'_ne : X'.Nonempty := Finset.card_pos.mp (by omega)
      have hY'_ne : Y'.Nonempty := Finset.card_pos.mp (by omega)
      have hcd' := ZMod.cauchy_davenport hp hX'_ne hY'_ne
      have hle_sum : #(X' + Y') ≤ #(X + Y₀) := Finset.card_le_card hsub_sum
      have hXY'_card : #(X' + Y') = #(X + Y₀) := by omega
      have hXY'_eq_set : X' + Y' = X + Y₀ :=
        Finset.eq_of_subset_of_card_le hsub_sum (by rw [hXY'_card])
      obtain ⟨d, hd, hap'⟩ := ih #Y' hY'_lt X' Y' rfl hX'_two hY'_two (by omega) (by omega)
      rw [hXY'_eq_set, hXY₀_vadd, Finset.isArithProgWith_vadd_iff] at hap'
      exact ⟨d, hd, hap'⟩

/-- Complement duality for critical sumsets in `ZMod p` (`p` prime): if `2 ≤ #A`, `2 ≤ #B`, and
`#(A + B) = #A + #B - 1 ≤ p - 2`, then `C := -(Finset.univ \ (A + B))` satisfies `2 ≤ #C`,
`#(A + C) = #A + #C - 1 = p - #B ≤ p - 2`, and `A + C = Finset.univ \ (-B)`. -/
theorem card_univ_sdiff_neg_and_add_eq {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB_top : #(A + B) ≤ p - 2)
    (hAB_eq : #(A + B) = #A + #B - 1) :
    let C := -(Finset.univ \ (A + B))
    2 ≤ #C ∧ #(A + C) ≤ p - 2 ∧ #(A + C) = #A + #C - 1 ∧ A + C = Finset.univ \ (-B) := by
  have hp : p.Prime := Fact.out
  intro C
  have hAB_le_p : #(A + B) ≤ p := by simpa [ZMod.card] using Finset.card_le_univ (A + B)
  have hB_le_p : #B ≤ p := by simpa [ZMod.card] using Finset.card_le_univ B
  have hC_card : #C = p - #(A + B) := by
    simp [C, Finset.card_sdiff_of_subset (Finset.subset_univ _), ZMod.card]
  have hC_two : 2 ≤ #C := by omega
  have hAC_sub : A + C ⊆ Finset.univ \ (-B) := by
    intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    intro hx_negB
    rcases Finset.mem_add.mp hx with ⟨a, ha, c, hc, rfl⟩
    rcases Finset.mem_neg.mp hx_negB with ⟨b, hb, hb_eq⟩
    have hc_mem : -c ∈ Finset.univ \ (A + B) := by simpa [C] using hc
    rw [Finset.mem_sdiff] at hc_mem
    apply hc_mem.2
    have heq : a + b = -c := by
      have hb' : b = -(a + c) := by
        calc
          b = -(-b) := (neg_neg b).symm
          _ = -(a + c) := by rw [hb_eq]
      rw [hb']
      abel
    exact heq ▸ Finset.add_mem_add ha hb
  have huniv_negB_card : #(Finset.univ \ (-B)) = p - #B := by
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), ZMod.card]
  have hAC_le : #(A + C) ≤ p - #B :=
    (Finset.card_le_card hAC_sub).trans_eq huniv_negB_card
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hcd := ZMod.cauchy_davenport hp hA_ne hC_ne
  have hp2 := hp.two_le
  have hAC_card : #(A + C) = p - #B := by omega
  have hAC_eq_set : A + C = Finset.univ \ (-B) :=
    Finset.eq_of_subset_of_card_le hAC_sub (by rw [huniv_negB_card, hAC_card])
  exact ⟨hC_two, by omega, by omega, hAC_eq_set⟩

/-- **Vosper's Theorem** (`Finset` form, Vosper 1956): if `p` is prime and `A, B : Finset (ZMod p)`
satisfy `2 ≤ #A`, `2 ≤ #B`, `#(A + B) ≤ p - 2`, and `#(A + B) ≤ #A + #B - 1`, then there exists a
nonzero common difference `d : ZMod p` (`d ≠ 0`) such that both `A` and `B` are arithmetic
progressions with common difference `d`. -/
theorem vosper {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hAB_top : #(A + B) ≤ p - 2) (hAB : #(A + B) ≤ #A + #B - 1) :
    ∃ d : ZMod p, d ≠ 0 ∧ A.IsArithProgWith d ∧ B.IsArithProgWith d := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hcd := ZMod.cauchy_davenport hp hA_ne hB_ne
  have hAB_eq : #(A + B) = #A + #B - 1 := by omega
  obtain ⟨hC_two, hAC_top, hAC_eq, hAC_set⟩ :=
    card_univ_sdiff_neg_and_add_eq hA hB hAB_top hAB_eq
  obtain ⟨d, hd, hAC_ap⟩ :=
    isArithProgWith_add_of_card_add_eq hp hA hC_two hAC_top hAC_eq
  rw [hAC_set, isArithProgWith_univ_sdiff_iff hd, Finset.isArithProgWith_neg] at hAC_ap
  have hA_ap : A.IsArithProgWith d :=
    isArithProgWith_of_card_add_eq hp hA_ne hB hAB_top hAB_eq hd hAC_ap
  exact ⟨d, hd, hA_ap, hAC_ap⟩

/-- **Vosper's Theorem** (`Set` / `Set.ncard` form): if `p` is prime and `A, B : Set (ZMod p)`
satisfy `2 ≤ A.ncard`, `2 ≤ B.ncard`, `(A + B).ncard ≤ p - 2`, and
`(A + B).ncard ≤ A.ncard + B.ncard - 1`, then there exists `d : ZMod p` (`d ≠ 0`) such that both
`A` and `B` are arithmetic progressions with common difference `d`. -/
theorem vosper_set {p : ℕ} (hp : p.Prime) {A B : Set (ZMod p)} (hA : 2 ≤ A.ncard)
    (hB : 2 ≤ B.ncard) (hAB_top : (A + B).ncard ≤ p - 2)
    (hAB : (A + B).ncard ≤ A.ncard + B.ncard - 1) :
    ∃ d : ZMod p, d ≠ 0 ∧ A.IsArithProgWith d ∧ B.IsArithProgWith d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  have hA_card : #A.toFinset = A.ncard := (Set.ncard_eq_toFinset_card' A).symm
  have hB_card : #B.toFinset = B.ncard := (Set.ncard_eq_toFinset_card' B).symm
  have hAB_card : #(A.toFinset + B.toFinset) = (A + B).ncard := by
    rw [← Set.toFinset_add, Set.ncard_eq_toFinset_card']
  obtain ⟨d, hd, hA', hB'⟩ := vosper hp (A := A.toFinset) (B := B.toFinset)
    (by omega) (by omega) (by omega) (by omega)
  rw [Finset.isArithProgWith_def, Set.coe_toFinset] at hA' hB'
  exact ⟨d, hd, hA', hB'⟩

/-- Complete characterization of Cauchy--Davenport equality below `p - 2` in `ZMod p` (`p` prime):
for `2 ≤ #A`, `2 ≤ #B`, and `#A + #B - 1 ≤ p - 2`, one has `#(A + B) = #A + #B - 1` if and only if
`A` and `B` are arithmetic progressions sharing a nonzero common difference `d ≠ 0`. -/
theorem card_add_eq_iff_exists_isArithProgWith {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hsum : #A + #B - 1 ≤ p - 2) :
    #(A + B) = #A + #B - 1 ↔
      ∃ d : ZMod p, d ≠ 0 ∧ A.IsArithProgWith d ∧ B.IsArithProgWith d := by
  constructor
  · intro hAB_eq
    exact vosper hp hA hB (hAB_eq ▸ hsum) hAB_eq.le
  · rintro ⟨d, hd, hA_ap, hB_ap⟩
    obtain ⟨a, ha⟩ := (isArithProgWith_finset_iff hp hd).mp hA_ap
    obtain ⟨b, hb⟩ := (isArithProgWith_finset_iff hp hd).mp hB_ap
    rw [ha, hb, Finset.addArithProg_add (by omega) (by omega),
      card_addArithProg hp a hd #A, card_addArithProg hp b hd #B]
    have hA_le : #A ≤ p := by omega
    have hB_le : #B ≤ p := by omega
    rw [min_eq_right hA_le, min_eq_right hB_le,
      card_addArithProg_of_le hp (a + b) hd (by omega)]

/-! ### 4. Positive witness and sharpness counterexamples -/

private lemma card_addArithProg_zero_right_le_one {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (a : M) (k : ℕ) : #(Finset.addArithProg a 0 k) ≤ 1 := by
  cases k with
  | zero => simp
  | succ k =>
    have hsub : Finset.addArithProg a 0 (k + 1) ⊆ {a} := by
      intro x hx
      rcases Finset.mem_addArithProg.mp hx with ⟨i, _, rfl⟩
      simp
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a)

/-- Helper showing that `{0, 1, 3} ⊆ ZMod 7` is not an arithmetic progression for any common
difference `d : ZMod 7`. -/
private lemma not_isArithProgWith_zero_one_three_seven (d : ZMod 7) :
    ¬ ({0, 1, 3} : Finset (ZMod 7)).IsArithProgWith d := by
  have hp7 : Nat.Prime 7 := by decide
  have hS_card : #({0, 1, 3} : Finset (ZMod 7)) = 3 := by decide
  by_cases hd : d = 0
  · subst hd
    intro hS
    rcases Finset.isArithProgWith_iff_exists_addArithProg.mp hS with ⟨a, k, hk⟩
    have hle' : #({0, 1, 3} : Finset (ZMod 7)) ≤ 1 := by
      rw [hk]
      exact card_addArithProg_zero_right_le_one a k
    omega
  · rw [isArithProgWith_iff_card_add_pair hp7 (Finset.card_pos.mp (by omega)) (by omega) hd]
    revert d hd
    decide

/-- Nontrivial positive witness for Vosper's theorem in `ZMod 11`: `A = {1, 4, 7}` and
`B = {2, 5, 8}` satisfy `#A = #B = 3 ≥ 2`, `#(A + B) = 5 = #A + #B - 1 ≤ 11 - 2`, and both are
arithmetic progressions with common difference `3 ≠ 0`. -/
theorem exists_vosper_witness_eleven :
    ∃ A B : Finset (ZMod 11), 2 ≤ #A ∧ 2 ≤ #B ∧ #(A + B) ≤ 11 - 2 ∧ #(A + B) = #A + #B - 1 ∧
      (3 : ZMod 11) ≠ 0 ∧ A.IsArithProgWith 3 ∧ B.IsArithProgWith 3 := by
  refine ⟨Finset.addArithProg 1 3 3, Finset.addArithProg 2 3 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [Finset.isArithProgWith_iff_exists_addArithProg]
    exact ⟨1, 3, rfl⟩
  · rw [Finset.isArithProgWith_iff_exists_addArithProg]
    exact ⟨2, 3, rfl⟩

/-- Sharpness of `2 ≤ #A` in Vosper's theorem: in `ZMod 7`, `A = {0}` and `B = {0, 1, 3}` satisfy
`#A = 1`, `2 ≤ #B`, `#(A + B) ≤ 7 - 2`, and `#(A + B) = #A + #B - 1`, yet `B` is not an arithmetic
progression for any common difference `d : ZMod 7`. -/
theorem exists_vosper_counterexample_card_one_seven :
    ∃ A B : Finset (ZMod 7), #A = 1 ∧ 2 ≤ #B ∧ #(A + B) ≤ 7 - 2 ∧ #(A + B) = #A + #B - 1 ∧
      ∀ d : ZMod 7, ¬ B.IsArithProgWith d := by
  refine ⟨{0}, {0, 1, 3}, by decide, by decide, by decide, by decide,
    not_isArithProgWith_zero_one_three_seven⟩

/-- Sharpness of `#(A + B) ≤ p - 2` in Vosper's theorem: in `ZMod 7`, `A = {0, 1, 3}` and
`B = {1, 2, 3, 5}` satisfy `2 ≤ #A`, `2 ≤ #B`, `#(A + B) = 7 - 1`, and `#(A + B) = #A + #B - 1`,
yet neither `A` nor `B` is an arithmetic progression for any common difference `d : ZMod 7`. -/
theorem exists_vosper_counterexample_card_add_pred_seven :
    ∃ A B : Finset (ZMod 7), 2 ≤ #A ∧ 2 ≤ #B ∧ #(A + B) = 7 - 1 ∧ #(A + B) = #A + #B - 1 ∧
      (∀ d : ZMod 7, ¬ A.IsArithProgWith d) ∧ (∀ d : ZMod 7, ¬ B.IsArithProgWith d) := by
  refine ⟨{0, 1, 3}, {1, 2, 3, 5}, by decide, by decide, by decide, by decide,
    not_isArithProgWith_zero_one_three_seven, ?_⟩
  intro d hdB
  by_cases hd : d = 0
  · subst hd
    rcases Finset.isArithProgWith_iff_exists_addArithProg.mp hdB with ⟨a, k, hk⟩
    have h4 : #({1, 2, 3, 5} : Finset (ZMod 7)) = 4 := by decide
    have hle' : #({1, 2, 3, 5} : Finset (ZMod 7)) ≤ 1 := by
      rw [hk]
      exact card_addArithProg_zero_right_le_one a k
    omega
  · have heq : -((Finset.univ : Finset (ZMod 7)) \ {1, 2, 3, 5}) = {0, 1, 3} := by decide
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hA_ap : ({0, 1, 3} : Finset (ZMod 7)).IsArithProgWith d := by
      rw [← heq]
      exact (hdB.univ_sdiff hd).neg
    exact not_isArithProgWith_zero_one_three_seven d hA_ap

end ZMod
