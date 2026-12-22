module

public import PaperLib.Combinatorics.Additive.ShapleyFolkman
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Interval.Set.Basic

import PaperLib.Combinatorics.Additive.NathansonSarkozy
import PaperLib.Combinatorics.Additive.SumsetSize.Extremal
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Sumset Sizes, Restricted Sumsets, and Missing Sumset Sizes

Cardinality ranges of iterated and restricted sumsets in additive commutative semigroups and
$\mathbb{Z}$: semigroup sumsets and monoid bridges, classical bounds and exact $2$-fold ranges
with exponentially bounded witnesses, Schinina's gap theorem and missing sumset sizes via
order-embedding comparison, and canonical Rajagopal range predicates (I. Rajagopal, *Possible
sizes of sumsets*, 2025).

## Main declarations

* Semigroup sumsets & bridges: `Set.pnatSumset`, `Set.pnatSumset_eq_sumsetNsmul`,
  `Finset.pnatSumset`, `Finset.pnatSumset_eq_nsmul`, `Finset.restrictedSumset`,
  `Finset.mem_restrictedSumset_iff`, `Finset.restrictedSumset_eq_image_sum`,
  `Finset.sumsetSizeSet`, `Finset.restrictedSumsetSizeSet`.
* Bounds & 2-fold ranges: `Finset.card_nsmul_ge_int`, `Finset.card_nsmul_le_choose`,
  `Finset.sumsetSizeSet_int_subset_Icc`, `Finset.exists_two_sumset_card_eq_subset_Icc`,
  `Finset.two_sumsetSizeSet_int_eq`, `Finset.exists_two_restrictedSumset_card_eq_subset_Icc`,
  `Finset.two_restrictedSumsetSizeSet_int_eq`.
* Missing sumset sizes & Rajagopal predicates: `Finset.card_nsmul_ge_mul_of_not_arithProg`,
  `Finset.mul_mem_sumsetSizeSet_int`, `Finset.disjoint_Icc_sumsetSizeSet_int`,
  `Finset.RajagopalThreeFoldRange`, `Finset.rajagopalMissingSet`,
  `Finset.RajagopalAsymptoticRange`, `Finset.three_sumsetSizeSet_int_three`.

## References

* Melvyn B. Nathanson, *Diversity, equity, and inclusion for problems in additive number
  theory*, arXiv:2603.15556 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Pointwise

/-! ### 1. Semigroup iterated and restricted sumsets -/

namespace Set
section SemigroupSumset
variable {X : Type*} [AddCommSemigroup X]

/-- The `h`-fold iterated sumset `S + ... + S` (`h : ℕ+`) in an additive commutative semigroup. -/
@[expose] def pnatSumset (h : ℕ+) (S : Set X) : Set X :=
  Nat.rec S (fun _ ih ↦ ih + S) ((h : ℕ) - 1)

theorem pnatSumset_def (h : ℕ+) (S : Set X) :
    pnatSumset h S = Nat.rec S (fun _ ih ↦ ih + S) ((h : ℕ) - 1) := rfl

@[simp, grind =] theorem pnatSumset_one (S : Set X) : pnatSumset 1 S = S := rfl

@[simp, grind =] theorem pnatSumset_succ (h : ℕ+) (S : Set X) :
    pnatSumset (h + 1) S = pnatSumset h S + S := by
  rw [pnatSumset_def, show ((h + 1 : ℕ+) : ℕ) - 1 = ((h : ℕ) - 1) + 1 by
    have := h.pos; simp only [PNat.add_coe, PNat.one_coe]; omega]; rfl

/-- Additivity of iterated semigroup sumsets. -/
theorem pnatSumset_add (h₁ h₂ : ℕ+) (S : Set X) :
    pnatSumset (h₁ + h₂) S = pnatSumset h₁ S + pnatSumset h₂ S := by
  induction h₂ using PNat.recOn with
  | one => exact pnatSumset_succ h₁ S
  | succ k ih => rw [← add_assoc, pnatSumset_succ, ih, pnatSumset_succ, add_assoc]

end SemigroupSumset

/-- In an additive commutative monoid, `Set.pnatSumset h S` agrees with `Set.sumsetNsmul h S`. -/
theorem pnatSumset_eq_sumsetNsmul {X : Type*} [AddCommMonoid X] (h : ℕ+) (S : Set X) :
    pnatSumset h S = sumsetNsmul h S := by
  induction h using PNat.recOn with
  | one => simp
  | succ k ih => rw [pnatSumset_succ, PNat.add_coe, PNat.one_coe, sumsetNsmul_succ, ih]

end Set

namespace Finset
section SemigroupSumset
variable {X : Type*} [AddCommSemigroup X] [DecidableEq X]

/-- The `h`-fold iterated sumset `A + ... + A` (`h : ℕ+`) of a finite subset of an additive
commutative semigroup. -/
@[expose] def pnatSumset (h : ℕ+) (A : Finset X) : Finset X :=
  Nat.rec A (fun _ ih ↦ ih + A) ((h : ℕ) - 1)

theorem pnatSumset_def (h : ℕ+) (A : Finset X) :
    pnatSumset h A = Nat.rec A (fun _ ih ↦ ih + A) ((h : ℕ) - 1) := rfl

@[simp, grind =] theorem pnatSumset_one (A : Finset X) : pnatSumset 1 A = A := rfl

@[simp, grind =] theorem pnatSumset_succ (h : ℕ+) (A : Finset X) :
    pnatSumset (h + 1) A = pnatSumset h A + A := by
  rw [pnatSumset_def, show ((h + 1 : ℕ+) : ℕ) - 1 = ((h : ℕ) - 1) + 1 by
    have := h.pos; simp only [PNat.add_coe, PNat.one_coe]; omega]; rfl

/-- Additivity of iterated finite semigroup sumsets. -/
theorem pnatSumset_add (h₁ h₂ : ℕ+) (A : Finset X) :
    pnatSumset (h₁ + h₂) A = pnatSumset h₁ A + pnatSumset h₂ A := by
  induction h₂ using PNat.recOn with
  | one => exact pnatSumset_succ h₁ A
  | succ k ih => rw [← add_assoc, pnatSumset_succ, ih, pnatSumset_succ, add_assoc]

/-- The `h`-fold restricted sumset of `A`, consisting of sums of `h` distinct elements of `A`. -/
@[expose] def restrictedSumset (h : ℕ+) (A : Finset X) : Finset X :=
  (A.powersetCard h).attach.image fun S ↦
    WithZero.unzero (x := S.val.sum fun a : X ↦ (a : WithZero X)) <| by
      have hne : S.val.Nonempty :=
          card_pos.mp <| by rw [(mem_powersetCard.mp S.property).2]; exact h.pos
      generalize S.val = T at hne ⊢
      induction hne using Finset.Nonempty.cons_induction with
      | singleton a => simp
      | cons a s _ _ ih =>
        rw [sum_cons]; obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.mp ih
        rw [← hy, ← WithZero.coe_add]; exact WithZero.coe_ne_zero

/-- Membership characterization of `Finset.restrictedSumset` via `WithZero X`. -/
theorem mem_restrictedSumset_iff {h : ℕ+} {A : Finset X} {x : X} :
    x ∈ restrictedSumset h A ↔
      ∃ S ∈ A.powersetCard h, (S.sum fun a : X ↦ (a : WithZero X)) = (x : WithZero X) := by
  simp only [restrictedSumset, mem_image, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨S, hS, hx⟩ ↦ ⟨S, hS, by rw [← hx, WithZero.coe_unzero]⟩,
    fun ⟨S, hS, hx⟩ ↦ ⟨S, hS, WithZero.coe_injective (by rw [WithZero.coe_unzero, hx])⟩⟩

end SemigroupSumset

/-- Set of cardinalities of `h`-fold sumsets of `k`-element subsets of `X`. -/
@[expose] def sumsetSizeSet (X : Type*) [AddCommSemigroup X] [DecidableEq X] (h : ℕ+) (k : ℕ) :
    Set ℕ :=
  {t : ℕ | ∃ A : Finset X, #A = k ∧ #(pnatSumset h A) = t}

theorem sumsetSizeSet_def (X : Type*) [AddCommSemigroup X] [DecidableEq X] (h : ℕ+) (k : ℕ) :
    sumsetSizeSet X h k = {t : ℕ | ∃ A : Finset X, #A = k ∧ #(pnatSumset h A) = t} := rfl

@[simp, grind =] theorem mem_sumsetSizeSet_iff {X : Type*} [AddCommSemigroup X] [DecidableEq X]
    {h : ℕ+} {k t : ℕ} :
    t ∈ sumsetSizeSet X h k ↔ ∃ A : Finset X, #A = k ∧ #(pnatSumset h A) = t := Iff.rfl

/-- Set of cardinalities of `h`-fold restricted sumsets of `k`-element subsets of `X`. -/
@[expose] def restrictedSumsetSizeSet (X : Type*) [AddCommSemigroup X] [DecidableEq X]
    (h : ℕ+) (k : ℕ) : Set ℕ :=
  {t : ℕ | ∃ A : Finset X, #A = k ∧ #(restrictedSumset h A) = t}

theorem restrictedSumsetSizeSet_def (X : Type*) [AddCommSemigroup X] [DecidableEq X]
    (h : ℕ+) (k : ℕ) : restrictedSumsetSizeSet X h k =
      {t : ℕ | ∃ A : Finset X, #A = k ∧ #(restrictedSumset h A) = t} := rfl

@[simp, grind =] theorem mem_restrictedSumsetSizeSet_iff {X : Type*} [AddCommSemigroup X]
    [DecidableEq X] {h : ℕ+} {k t : ℕ} :
    t ∈ restrictedSumsetSizeSet X h k ↔ ∃ A : Finset X, #A = k ∧ #(restrictedSumset h A) = t :=
  Iff.rfl

section MonoidBridge

private lemma sum_withZero_coe_eq {X : Type*} [AddCommMonoid X] {S : Finset X} (hS : S.Nonempty) :
    (S.sum fun a : X ↦ (a : WithZero X)) = ((∑ a ∈ S, a : X) : WithZero X) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s _ _ ih => rw [sum_cons, sum_cons, ih, WithZero.coe_add]

variable {X : Type*} [AddCommMonoid X] [DecidableEq X]

/-- In an additive commutative monoid, `Finset.pnatSumset h A` agrees with `(h : ℕ) • A`. -/
theorem pnatSumset_eq_nsmul (h : ℕ+) (A : Finset X) : pnatSumset h A = (h : ℕ) • A := by
  induction h using PNat.recOn with
  | one => simp
  | succ k ih => rw [pnatSumset_succ, PNat.add_coe, PNat.one_coe, succ_nsmul, ih]

/-- In an additive commutative monoid, `Finset.restrictedSumset h A` is the image of
`A.powersetCard h` under `Finset.sum`. -/
theorem restrictedSumset_eq_image_sum (h : ℕ+) (A : Finset X) :
    restrictedSumset h A = (A.powersetCard h).image (fun S ↦ ∑ a ∈ S, a) := by
  ext x; rw [mem_restrictedSumset_iff, mem_image]
  refine exists_congr fun S ↦ and_congr_right fun hS ↦ ?_
  rw [sum_withZero_coe_eq (card_pos.mp (by rw [(mem_powersetCard.mp hS).2]; exact h.pos)),
    WithZero.coe_inj]

/-- Membership in the 2-fold restricted sumset in an additive commutative monoid. -/
theorem mem_restrictedSumset_two_iff {A : Finset X} {x : X} :
    x ∈ restrictedSumset 2 A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = x := by
  rw [restrictedSumset_eq_image_sum, mem_image]; constructor
  · rintro ⟨S, hS, rfl⟩; rw [mem_powersetCard] at hS
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hS.2
    exact ⟨a, hS.1 (by simp), b, hS.1 (by simp), hab, by simp [hab]⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    refine ⟨{a, b}, mem_powersetCard.mpr ⟨fun y hy ↦ ?_, card_pair hab⟩, by simp [hab]⟩
    rcases mem_insert.mp hy with rfl | hy <;> [exact ha; rwa [mem_singleton.mp hy]]

end MonoidBridge

/-! ### 2. Classical bounds and exact 2-fold ranges on `ℤ` -/

section ElementaryBounds

/-- Lower bound for iterated sumsets of nonempty finite subsets of `ℤ`. -/
theorem card_nsmul_ge_int {A : Finset ℤ} (hA : A.Nonempty) (h : ℕ) :
    h * (#A - 1) + 1 ≤ #(h • A) := by
  have hle := le_card_nsmul_of_linearOrder hA h
  have h1 : 1 ≤ #A := card_pos.mpr hA
  rw [Nat.mul_sub_left_distrib, mul_one]
  omega

/-- Upper bound for iterated sumsets in any additive commutative monoid. -/
theorem card_nsmul_le_choose {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (A : Finset X) (h : ℕ) : #(h • A) ≤ Nat.choose (#A + h - 1) h :=
  card_nsmul_le_choose_add_sub_one h A

/-- Enclosure of `sumsetSizeSet ℤ h k` inside `[h * (k - 1) + 1, choose (h + k - 1) h]`. -/
theorem sumsetSizeSet_int_subset_Icc (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    sumsetSizeSet ℤ h k ⊆
      Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) := by
  rintro t ⟨A, hcard, rfl⟩
  rw [pnatSumset_eq_nsmul]
  have hsub := sumsetSizeSet_subset_Icc_of_linearOrder ℤ (h := (h : ℕ)) hk
    (mem_nsmulSumsetSizeSet_iff.mpr ⟨A, hcard, rfl⟩)
  simpa [Nat.mul_sub_left_distrib, mul_one, add_comm (h : ℕ) k] using hsub

/-- Explicit bounded realization for 2-fold integer sumset sizes in `[0, 2 ^ k - 1]`. -/
theorem exists_two_sumset_card_eq_subset_Icc {k t : ℕ} (hk : 1 ≤ k)
    (ht : t ∈ Set.Icc (2 * k - 1) (k * (k + 1) / 2)) :
    ∃ A : Finset ℤ, A ⊆ Icc 0 (2 ^ k - 1 : ℤ) ∧ #A = k ∧ #(2 • A) = t := by
  have ht' : t ∈ Set.Icc (2 * k - 1) ((k + 1).choose 2) := by
    simpa [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm] using ht
  obtain ⟨A, hA_rng, hA_card, hA_sum⟩ := exists_two_nsmul_subset_range_pow hk ht'
  let emb : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ
  have hemb : Function.Injective emb := fun _ _ h ↦ Int.ofNat.inj h
  refine ⟨A.image emb, fun x hx ↦ ?_,
    (card_image_of_injective _ hemb).trans hA_card,
    by rw [← image_nsmul emb _ 2, card_image_of_injective _ hemb, hA_sum]⟩
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
  have hlt : (n : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast mem_range.mp (hA_rng hn)
  rw [mem_Icc]
  exact ⟨Nat.cast_nonneg n, by simp only [emb, Nat.coe_castAddMonoidHom]; omega⟩

/-- Exact range of 2-fold sumset sizes in `ℤ`. -/
theorem two_sumsetSizeSet_int_eq {k : ℕ} (hk : 1 ≤ k) :
    sumsetSizeSet ℤ 2 k = Set.Icc (2 * k - 1) (k * (k + 1) / 2) := by
  have h : sumsetSizeSet ℤ 2 k = nsmulSumsetSizeSet ℤ 2 k := by
    ext t
    simp only [mem_sumsetSizeSet_iff, mem_nsmulSumsetSizeSet_iff, pnatSumset_eq_nsmul,
      PNat.val_ofNat]
  rw [h, sumsetSizeSet_int_two_left hk, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_comm (k + 1) k]

private lemma two_mul_sub_one_le_two_pow_int {j : ℕ} (hj : 1 ≤ j) :
    2 * (j : ℤ) - 1 ≤ (2 : ℤ) ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ m := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hm)
    rw [pow_succ']; push_cast; linarith

private lemma insert_subset_Icc_zero {x M₁ M₂ : ℤ} {S : Finset ℤ}
    (hS : S ⊆ Icc 0 M₁) (hx0 : 0 ≤ x) (hxM : x ≤ M₂) (hM : M₁ ≤ M₂) :
    insert x S ⊆ Icc 0 M₂ := fun _ hy ↦ by
  rcases mem_insert.mp hy with rfl | hyS
  · exact mem_Icc.mpr ⟨hx0, hxM⟩
  · have h := mem_Icc.mp (hS hyS); exact mem_Icc.mpr ⟨h.1, le_trans h.2 hM⟩

private lemma card_restrictedSumset_two_ge_int {A : Finset ℤ} (hk : 2 ≤ #A) :
    2 * #A - 3 ≤ #(restrictedSumset 2 A) := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  set a₀ := A.min' hA; set a₁ := A.max' hA
  have hlt : a₀ < a₁ := by
    obtain ⟨x, hx, y, hy, _⟩ := one_lt_card.mp (by omega : 1 < #A)
    have := min'_le A x hx; have := le_max' A x hx
    have := min'_le A y hy; have := le_max' A y hy; omega
  set S₁ := (A.erase a₀).image (a₀ + ·); set S₂ := ((A.erase a₁).erase a₀).image (· + a₁)
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h1; obtain ⟨y, hy, _⟩ := mem_image.mp h2
    have := le_max' A x (mem_of_mem_erase hx); have := ne_of_mem_erase hy
    have := min'_le A y (mem_of_mem_erase (mem_of_mem_erase hy)); omega
  have hle : #(S₁ ∪ S₂) ≤ #(restrictedSumset 2 A) := card_le_card <| union_subset
    (fun _ hz ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
                   exact mem_restrictedSumset_two_iff.mpr
                     ⟨a₀, min'_mem A hA, x, mem_of_mem_erase hx, (ne_of_mem_erase hx).symm, rfl⟩)
    (fun _ hz ↦ by obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; have hy1 := mem_of_mem_erase hy
                   exact mem_restrictedSumset_two_iff.mpr
                     ⟨y, mem_of_mem_erase hy1, a₁, max'_mem A hA, ne_of_mem_erase hy1, rfl⟩)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_right_injective a₀),
    card_erase_of_mem (min'_mem A hA), card_image_of_injective _ (add_left_injective a₁),
    card_erase_of_mem (mem_erase.mpr ⟨hlt.ne, min'_mem A hA⟩),
    card_erase_of_mem (max'_mem A hA)] at hle; omega

/-- Explicit bounded realization for 2-fold restricted integer sumset sizes in
`[0, 2 ^ (k - 2)]`. -/
theorem exists_two_restrictedSumset_card_eq_subset_Icc {k t : ℕ} (hk : 2 ≤ k)
    (ht : t ∈ Set.Icc (2 * k - 3) (k * (k - 1) / 2)) :
    ∃ A : Finset ℤ, A ⊆ Icc 0 (2 ^ (k - 2) : ℤ) ∧ #A = k ∧ #(restrictedSumset 2 A) = t := by
  induction k, hk using Nat.le_induction generalizing t with
  | base => obtain rfl : t = 1 := by simp only [Set.mem_Icc] at ht; omega
            exact ⟨{0, 1}, by decide, by decide, by rw [restrictedSumset_eq_image_sum]; decide⟩
  | succ n hn ih =>
    simp only [Set.mem_Icc, Nat.add_sub_cancel] at ht
    by_cases hsmall : t < 3 * n - 3
    · set r : ℕ := t - (2 * n - 1); set B : Finset ℤ := Icc 0 ((n : ℤ) - 1)
      set m : ℤ := (n : ℤ) + (r : ℤ)
      have hpow := two_mul_sub_one_le_two_pow_int (j := n - 1) (by omega)
      push_cast [show 1 ≤ n by omega] at hpow
      have hsub : insert m B ⊆ Icc 0 (2 ^ (n + 1 - 2) : ℤ) := by
        rw [show n + 1 - 2 = n - 1 by omega]
        exact insert_subset_Icc_zero Subset.rfl (by omega) (by omega) (by omega)
      refine ⟨insert m B, hsub,
        by rw [card_insert_of_notMem (by simp [B, m]; omega), Int.card_Icc]; omega, ?_⟩
      have hsum : restrictedSumset 2 (insert m B) = Icc 1 (2 * (n : ℤ) - 1 + (r : ℤ)) := by
        ext z; rw [mem_restrictedSumset_two_iff]; simp only [mem_insert, mem_Icc, B]
        refine ⟨fun ⟨_, hx, _, hy, _, _⟩ ↦ by rcases hx with rfl | _ <;>
          rcases hy with rfl | _ <;> omega, fun ⟨hz1, hz2⟩ ↦ ?_⟩
        by_cases h1 : z ≤ (n : ℤ) - 1
        · exact ⟨0, Or.inr ⟨le_rfl, by omega⟩, z, Or.inr ⟨by omega, h1⟩, by omega, zero_add z⟩
        · by_cases h2 : z ≤ 2 * (n : ℤ) - 3
          · exact ⟨z - ((n : ℤ) - 1), Or.inr ⟨by omega, by omega⟩, (n : ℤ) - 1,
              Or.inr ⟨by omega, le_rfl⟩, by omega, by ring⟩
          · exact ⟨z - m, Or.inr ⟨by omega, by omega⟩, m, Or.inl rfl, by omega, by ring⟩
      rw [hsum, Int.card_Icc]; omega
    · have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
        rw [show (n + 1) * n = n * (n - 1) + 2 * n by zify [show 1 ≤ n by omega]; ring,
          Nat.add_mul_div_left _ _ (by norm_num)]
      obtain ⟨A', hA'_sub, hA'_card, hA'_sum⟩ := ih (t := t - n) ⟨by omega, by omega⟩
      set b : ℤ := (2 : ℤ) ^ (n - 1)
      have hb_eq : b = 2 * (2 : ℤ) ^ (n - 2) := by
        dsimp [b]; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      have hpow_pos : (1 : ℤ) ≤ (2 : ℤ) ^ (n - 2) := one_le_pow₀ (by norm_num)
      have hb_not : b ∉ A' := fun hb ↦ by have := (mem_Icc.mp (hA'_sub hb)).2; omega
      have hsub : insert b A' ⊆ Icc 0 (2 ^ (n + 1 - 2) : ℤ) := by
        rw [show n + 1 - 2 = n - 1 by omega]
        exact insert_subset_Icc_zero hA'_sub (by linarith) le_rfl (by linarith)
      refine ⟨insert b A', hsub, by rw [card_insert_of_notMem hb_not, hA'_card], ?_⟩
      have hsplit : restrictedSumset 2 (insert b A') =
          restrictedSumset 2 A' ∪ A'.image (· + b) := by
        ext z; simp only [mem_restrictedSumset_two_iff, mem_insert, mem_union, mem_image]
        refine ⟨by rintro ⟨x, rfl | hx, y, rfl | hy, hxy, h⟩ <;> [(exact (hxy rfl).elim);
          exact Or.inr ⟨y, hy, by linarith⟩; exact Or.inr ⟨x, hx, h⟩;
          exact Or.inl ⟨x, hx, y, hy, hxy, h⟩],
          by rintro (⟨x, hx, y, hy, hxy, rfl⟩ | ⟨x, hx, rfl⟩) <;>
            [exact ⟨x, Or.inr hx, y, Or.inr hy, hxy, rfl⟩;
             exact ⟨x, Or.inr hx, b, Or.inl rfl, fun h ↦ hb_not (h ▸ hx), rfl⟩]⟩
      have hdisj : Disjoint (restrictedSumset 2 A') (A'.image (· + b)) :=
        disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, hx, _, hy, _, rfl⟩ := mem_restrictedSumset_two_iff.mp h1
          obtain ⟨_, hw, _⟩ := mem_image.mp h2
          have := mem_Icc.mp (hA'_sub hx); have := mem_Icc.mp (hA'_sub hy)
          have := mem_Icc.mp (hA'_sub hw); omega
      rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective b),
        hA'_sum, hA'_card]; omega

/-- Exact range of 2-fold restricted sumset sizes in `ℤ`. -/
theorem two_restrictedSumsetSizeSet_int_eq {k : ℕ} (hk : 2 ≤ k) :
    restrictedSumsetSizeSet ℤ 2 k = Set.Icc (2 * k - 3) (k * (k - 1) / 2) := by
  refine Set.Subset.antisymm ?_ fun t ht ↦ ?_
  · rintro t ⟨A, hcard, rfl⟩
    refine ⟨by simpa [hcard] using card_restrictedSumset_two_ge_int (A := A) (by omega), ?_⟩
    rw [restrictedSumset_eq_image_sum]
    calc #((A.powersetCard (2 : ℕ+)).image (fun S ↦ ∑ a ∈ S, a))
        ≤ #(A.powersetCard 2) := card_image_le
      _ = k * (k - 1) / 2 := by rw [card_powersetCard, hcard, Nat.choose_two_right]
  · obtain ⟨A, _, hcard, hsum⟩ := exists_two_restrictedSumset_card_eq_subset_Icc hk ht
    exact ⟨A, hcard, hsum⟩

end ElementaryBounds

/-! ### 3. Missing sumset sizes (Schinina) -/

section MissingSumsetSizes

private lemma nsmul_image_affine (B : Finset ℕ) (a d : ℤ) (h : ℕ) :
    h • (B.image fun b : ℕ ↦ a + (b : ℤ) * d) =
      (h • B).image fun b : ℕ ↦ (h : ℤ) * a + (b : ℤ) * d := by
  induction h with
  | zero => ext x; simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ih]; ext z; simp only [mem_add, mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hEq⟩ ↦
        ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by rw [← hEq]; push_cast; ring⟩,
      fun ⟨_, ⟨u, hu, v, hv, rfl⟩, hEq⟩ ↦
        ⟨(k : ℤ) * a + (u : ℤ) * d, ⟨u, hu, rfl⟩, a + (v : ℤ) * d, ⟨v, hv, rfl⟩,
          by rw [← hEq]; push_cast; ring⟩⟩

private lemma card_nsmul_arithProg_int {a d : ℤ} (hd : d ≠ 0) {k : ℕ} (hk : 1 ≤ k) (h : ℕ) :
    #(h • ((range k).image fun i : ℕ ↦ a + (i : ℤ) * d)) = h * (k - 1) + 1 := by
  rw [nsmul_image_affine, card_image_of_injective]
  · rw [show range k = Icc 0 (k - 1) by ext n; simp only [mem_range, mem_Icc]; omega,
      nsmul_Icc_nat (Nat.zero_le _), mul_zero, Nat.card_Icc, Nat.sub_zero]
  · intro i j hij
    rcases mul_eq_zero.mp (by linarith : ((i : ℤ) - (j : ℤ)) * d = 0) with _ | hd0 <;>
      [omega; exact (hd hd0).elim]

private lemma card_add_ge_of_not_arithProg {A B : Finset ℤ} (hA2 : 2 ≤ #A) (hB2 : 2 ≤ #B)
    (hnap : ¬ ∃ a d : ℤ, d ≠ 0 ∧ A = (range #A).image (fun i : ℕ ↦ a + (i : ℤ) * d)) :
    #B + #A ≤ #(B + A) := by
  have hge := cauchy_davenport_add_of_linearOrder_isCancelAdd
    (card_pos.mp (by omega : 0 < #B)) (card_pos.mp (by omega : 0 < #A))
  by_contra hlt; have hBA : #(B + A) = #B + #A - 1 := by omega
  set k := #A; set m := #B
  let eA : Fin k ↪o ℤ := A.orderEmbOfFin rfl; let eB : Fin m ↪o ℤ := B.orderEmbOfFin rfl
  let f : Fin (m + k - 1) → ℤ := fun r ↦
    if hr : r.val < k then eB ⟨0, by omega⟩ + eA ⟨r.val, hr⟩
    else eB ⟨r.val - k + 1, by omega⟩ + eA ⟨k - 1, by omega⟩
  let g : Fin (m + k - 1) → ℤ := fun r ↦
    if r.val = 0 then eB ⟨0, by omega⟩ + eA ⟨0, by omega⟩
    else if hr : r.val ≤ k then eB ⟨1, by omega⟩ + eA ⟨r.val - 1, by omega⟩
    else eB ⟨r.val - k + 1, by omega⟩ + eA ⟨k - 1, by omega⟩
  have hlt_add : ∀ {i₁ i₂ : Fin m} {j₁ j₂ : Fin k},
      i₁.val ≤ i₂.val → j₁.val ≤ j₂.val → (i₁.val < i₂.val ∨ j₁.val < j₂.val) →
        eB i₁ + eA j₁ < eB i₂ + eA j₂ := by
    rintro i₁ i₂ j₁ j₂ hi hj (h | h)
    · exact add_lt_add_of_lt_of_le (eB.strictMono h) (eA.monotone hj)
    · exact add_lt_add_of_le_of_lt (eB.monotone hi) (eA.strictMono h)
  have hmem : (∀ r, f r ∈ B + A) ∧ (∀ r, g r ∈ B + A) :=
    ⟨fun r ↦ by dsimp only [f]; split_ifs <;>
        exact add_mem_add (orderEmbOfFin_mem B rfl _) (orderEmbOfFin_mem A rfl _),
     fun r ↦ by dsimp only [g]; split_ifs <;>
        exact add_mem_add (orderEmbOfFin_mem B rfl _) (orderEmbOfFin_mem A rfl _)⟩
  have hf_mono : StrictMono f := fun r₁ r₂ hr ↦ by
    have : r₁.val < r₂.val := hr; dsimp only [f]
    split_ifs <;> first
      | (exfalso; omega)
      | exact hlt_add (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hg_mono : StrictMono g := fun r₁ r₂ hr ↦ by
    have : r₁.val < r₂.val := hr; dsimp only [g]
    split_ifs <;> first
      | (exfalso; omega)
      | exact hlt_add (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hfg : f = g := (orderEmbOfFin_unique hBA hmem.1 hf_mono).trans
    (orderEmbOfFin_unique hBA hmem.2 hg_mono).symm
  set d : ℤ := eB ⟨1, by omega⟩ - eB ⟨0, by omega⟩
  have hd : d ≠ 0 := sub_ne_zero.mpr (eB.strictMono (Fin.mk_lt_mk.mpr (by norm_num))).ne'
  have hstep : ∀ i : ℕ, (hi : i < k) → eA ⟨i, hi⟩ = eA ⟨0, by omega⟩ + (i : ℤ) * d := by
    intro i; induction i with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; have hEq := congrFun hfg ⟨j + 1, by omega⟩
      simp only [f, g, hj, ↓reduceDIte, show j + 1 ≠ 0 by omega, ↓reduceIte,
        show j + 1 ≤ k by omega, Nat.add_sub_cancel] at hEq
      have := ih (by omega); push_cast; linarith
  refine hnap ⟨eA ⟨0, by omega⟩, d, hd, ?_⟩
  ext x; simp only [mem_image, mem_range]; constructor
  · intro hx; obtain ⟨j, rfl⟩ : x ∈ Set.range eA := by rw [range_orderEmbOfFin A rfl]; exact hx
    exact ⟨j.val, j.isLt, (hstep j.val j.isLt).symm⟩
  · rintro ⟨i, hi, rfl⟩; rw [← hstep i hi]; exact orderEmbOfFin_mem A rfl _

/-- **Schinina's gap theorem for non-progressions**: if `A : Finset ℤ` is not an arithmetic
progression of length `#A`, then `h * #A ≤ #(h • A)` for every `h : ℕ`. -/
theorem card_nsmul_ge_mul_of_not_arithProg {A : Finset ℤ} (h : ℕ)
    (hnap : ¬ ∃ a d : ℤ, d ≠ 0 ∧ A = (range #A).image (fun i : ℕ ↦ a + (i : ℤ) * d)) :
    h * #A ≤ #(h • A) := by
  have hA2 : 2 ≤ #A := by
    by_contra hlt; rcases (by omega : #A = 0 ∨ #A = 1) with h0 | h1
    · exact hnap ⟨0, 1, one_ne_zero, by simp [card_eq_zero.mp h0]⟩
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h1; exact hnap ⟨a, 1, one_ne_zero, by simp⟩
  induction h with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · rw [succ_nsmul]
      have := card_add_ge_of_not_arithProg hA2 (le_trans (by nlinarith) ih) hnap
      rw [show (m + 1 + 1) * #A = (m + 1) * #A + #A by ring]; omega

/-- For every `h : ℕ+` and `k ≥ 3`, `h * k ∈ sumsetSizeSet ℤ h k`. -/
theorem mul_mem_sumsetSizeSet_int (h : ℕ+) {k : ℕ} (hk : 3 ≤ k) :
    (h : ℕ) * k ∈ sumsetSizeSet ℤ h k := by
  set A : Finset ℤ := (Icc (0 : ℤ) (k : ℤ)).erase ((k : ℤ) - 1)
  have hsum : ∀ n : ℕ, 1 ≤ n →
      n • A = (Icc (0 : ℤ) ((n * k : ℕ) : ℤ)).erase (((n * k : ℕ) : ℤ) - 1) := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => simp [A]
    | succ m hm ih =>
      rw [succ_nsmul, ih]; ext z; simp only [mem_add, mem_erase, mem_Icc, A]
      set N : ℤ := ((m * k : ℕ) : ℤ)
      have hmk : (((m + 1) * k : ℕ) : ℤ) = N + (k : ℤ) := by dsimp [N]; ring
      have hN3 : (3 : ℤ) ≤ N := by dsimp [N]; exact_mod_cast (by nlinarith : 3 ≤ m * k)
      rw [hmk]; constructor
      · rintro ⟨_, ⟨_, _, _⟩, _, ⟨_, _, _⟩, rfl⟩; omega
      · rintro ⟨_, _, _⟩
        by_cases h1 : z = N + (k : ℤ)
        · exact ⟨N, ⟨by omega, by omega, le_rfl⟩, k, ⟨by omega, by omega, le_rfl⟩, by omega⟩
        · by_cases h2 : z ≤ N - 2
          · exact ⟨z, ⟨by omega, by omega, by omega⟩, 0, ⟨by omega, le_rfl, by omega⟩, add_zero z⟩
          · by_cases h3 : z = N - 1
            · exact ⟨N - 2, ⟨by omega, by omega, by omega⟩, 1, ⟨by omega, by omega, by omega⟩,
                by omega⟩
            · exact ⟨N, ⟨by omega, by omega, le_rfl⟩, z - N, ⟨by omega, by omega, by omega⟩,
                by ring⟩
  refine ⟨A, by rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]; omega, ?_⟩
  have hpos : 1 ≤ (h : ℕ) * k := Nat.mul_pos h.pos (by omega)
  rw [pnatSumset_eq_nsmul, hsum (h : ℕ) h.pos,
    card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]; omega

/-- **Missing sumset sizes (Schinina)**: for every `h : ℕ+` and `k : ℕ`, the interval
`[h * k - h + 2, h * k - 1]` is disjoint from `sumsetSizeSet ℤ h k`. -/
theorem disjoint_Icc_sumsetSizeSet_int (h : ℕ+) (k : ℕ) :
    Disjoint (Set.Icc ((h : ℕ) * k - (h : ℕ) + 2) ((h : ℕ) * k - 1)) (sumsetSizeSet ℤ h k) := by
  rw [Set.disjoint_left]; rintro t ⟨ht_lo, ht_hi⟩ ⟨A, hcard, rfl⟩
  rw [pnatSumset_eq_nsmul] at ht_lo ht_hi
  by_cases hk0 : k = 0
  · subst hk0; simp only [Nat.mul_zero, Nat.zero_sub, zero_add] at ht_lo ht_hi; omega
  by_cases hap : ∃ a d : ℤ, d ≠ 0 ∧ A = (range #A).image (fun i : ℕ ↦ a + (i : ℤ) * d)
  · obtain ⟨a, d, hd, hEq⟩ := hap
    rw [hEq, card_nsmul_arithProg_int hd (by omega) (h : ℕ), hcard,
      Nat.mul_sub_left_distrib, mul_one] at ht_lo; omega
  · have hge := card_nsmul_ge_mul_of_not_arithProg (h : ℕ) hap; rw [hcard] at hge; omega

end MissingSumsetSizes

/-! ### 4. Canonical Rajagopal range predicates and base-case witness -/

section RajagopalPredicates

/-- **Rajagopal three-fold sumset-size range** (I. Rajagopal, *Possible sizes of sumsets*, 2025):
for every `k ≥ 3`,
`sumsetSizeSet ℤ 3 k = {3 * k - 2} ∪ Set.Icc (3 * k) (Nat.choose (k + 2) 3)`. -/
@[expose] def RajagopalThreeFoldRange : Prop :=
  ∀ k ≥ 3, sumsetSizeSet ℤ 3 k = {3 * k - 2} ∪ Set.Icc (3 * k) (Nat.choose (k + 2) 3)

theorem rajagopalThreeFoldRange_def : RajagopalThreeFoldRange =
    (∀ k ≥ 3, sumsetSizeSet ℤ 3 k = {3 * k - 2} ∪ Set.Icc (3 * k) (Nat.choose (k + 2) 3)) := rfl

@[simp, grind =] theorem rajagopalThreeFoldRange_iff : RajagopalThreeFoldRange ↔
    ∀ k ≥ 3, sumsetSizeSet ℤ 3 k = {3 * k - 2} ∪ Set.Icc (3 * k) (Nat.choose (k + 2) 3) := Iff.rfl

/-- Predicted missing sumset-size blocks
`⋃_{ℓ = 0}^{min(h, k) - 3} [m + ℓ * h + 1, m + ℓ * h + (h - 2 - ℓ)]` where `m = h * (k - 1) + 1`. -/
@[expose] def rajagopalMissingSet (h k : ℕ) : Finset ℕ :=
  let m := h * (k - 1) + 1
  (range (min h k - 2)).biUnion fun ℓ ↦ Icc (m + ℓ * h + 1) (m + ℓ * h + (h - 2 - ℓ))

theorem rajagopalMissingSet_def (h k : ℕ) : rajagopalMissingSet h k =
    (range (min h k - 2)).biUnion fun ℓ ↦
      Icc (h * (k - 1) + 1 + ℓ * h + 1) (h * (k - 1) + 1 + ℓ * h + (h - 2 - ℓ)) := rfl

@[simp, grind =] theorem mem_rajagopalMissingSet_iff {h k t : ℕ} :
    t ∈ rajagopalMissingSet h k ↔ ∃ ℓ < min h k - 2,
      h * (k - 1) + 1 + ℓ * h + 1 ≤ t ∧ t ≤ h * (k - 1) + 1 + ℓ * h + (h - 2 - ℓ) := by
  simp [rajagopalMissingSet]

/-- **Rajagopal asymptotic sumset-size range** (I. Rajagopal, *Possible sizes of sumsets*, 2025):
`rajagopalMissingSet h k` is disjoint from `sumsetSizeSet ℤ h k` for all `h, k`, and equality with
`[h * (k - 1) + 1, choose (h + k - 1) h]` minus `rajagopalMissingSet h k` holds for all sufficiently
large `k`. -/
@[expose] def RajagopalAsymptoticRange : Prop :=
  (∀ (h : ℕ+) (k : ℕ), Disjoint (rajagopalMissingSet h k : Set ℕ) (sumsetSizeSet ℤ h k)) ∧
  (∀ h : ℕ+, ∃ k₀ : ℕ, ∀ k > k₀, sumsetSizeSet ℤ h k =
    Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
      (rajagopalMissingSet h k : Set ℕ))

theorem rajagopalAsymptoticRange_def : RajagopalAsymptoticRange =
    ((∀ (h : ℕ+) (k : ℕ), Disjoint (rajagopalMissingSet h k : Set ℕ) (sumsetSizeSet ℤ h k)) ∧
    (∀ h : ℕ+, ∃ k₀ : ℕ, ∀ k > k₀, sumsetSizeSet ℤ h k =
      Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
        (rajagopalMissingSet h k : Set ℕ))) := rfl

@[simp, grind =] theorem rajagopalAsymptoticRange_iff : RajagopalAsymptoticRange ↔
    (∀ (h : ℕ+) (k : ℕ), Disjoint (rajagopalMissingSet h k : Set ℕ) (sumsetSizeSet ℤ h k)) ∧
    (∀ h : ℕ+, ∃ k₀ : ℕ, ∀ k > k₀, sumsetSizeSet ℤ h k =
      Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
        (rajagopalMissingSet h k : Set ℕ)) := Iff.rfl

/-- Unconditional base-case verification at `h = k = 3`:
`sumsetSizeSet ℤ 3 3 = {7} ∪ Set.Icc 9 10`. -/
theorem three_sumsetSizeSet_int_three : sumsetSizeSet ℤ 3 3 = {7} ∪ Set.Icc 9 10 := by
  have h : sumsetSizeSet ℤ 3 3 = nsmulSumsetSizeSet ℤ 3 3 := by
    ext t
    simp only [mem_sumsetSizeSet_iff, mem_nsmulSumsetSizeSet_iff, pnatSumset_eq_nsmul,
      PNat.val_ofNat]
  rw [h, sumsetSizeSet_int_three_three]
  ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Icc]
  omega

end RajagopalPredicates
end Finset
