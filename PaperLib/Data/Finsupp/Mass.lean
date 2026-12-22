module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.NNRat.Defs

import Mathlib.Tactic.FieldSimp

/-!
# Total Mass and Proportional Surplus Transfer for Finitely Supported Functions

This module defines the total mass homomorphism `Finsupp.totalMass` on finitely supported
functions `φ : α →₀ R` over an additive commutative monoid `R`, establishes its algebraic,
pushforward, filtering, multiset, and cast identities, and proves single-subset and
pairwise-disjoint multi-subset proportional surplus transfer identities over `ℚ≥0`.

## Main declarations

- `Finsupp.totalMass`: the additive monoid homomorphism `(α →₀ R) →+ R` summing all values of a
  finitely supported function via `Finsupp.liftAddHom`.
- `Finsupp.totalMass_def`, `Finsupp.totalMass_apply`, `Finsupp.totalMass_zero`,
  `Finsupp.totalMass_add`, `Finsupp.totalMass_single`, `Finsupp.totalMass_finsetSum`,
  `Finsupp.totalMass_finsuppSum`, `Finsupp.totalMass_smul`, `Finsupp.totalMass_mapDomain`,
  `Finsupp.totalMass_filter_add_filter_not`, `Finsupp.totalMass_eq_card_toMultiset`,
  `Finsupp.totalMass_mapRange_natCast`: fundamental identities for `Finsupp.totalMass`.
- `Finsupp.totalMass_tsub_of_le`: compatibility of `Finsupp.totalMass` with truncated subtraction
  when `ψ ≤ φ` in an ordered cancellative canonically ordered monoid.
- `Finsupp.sub_smul_filter_le`, `Finsupp.sub_smul_filter_eq_add`,
  `Finsupp.totalMass_sub_smul_filter`: single-subset proportional surplus transfer over `ℚ≥0`.
- `Finsupp.sum_smul_filter_le_of_pairwiseDisjoint`, `Finsupp.totalMass_sub_sum_smul_filter`:
  multi-subset proportional surplus transfer over pairwise-disjoint filtered supports in `ℚ≥0`.

## References

* Bart Jacobs, Michael Johnson, Richard Buckland, *Counting Votes with Multisets*,
  arXiv:2606.05218 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finsupp

/-- The total mass of a finitely supported function `φ : α →₀ R` into an additive commutative
monoid `R`, defined as the sum of all its values via `Finsupp.liftAddHom`. -/
noncomputable def totalMass {α R : Type*} [AddCommMonoid R] : (α →₀ R) →+ R :=
  Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id R

/-- Definitional unfolding of `Finsupp.totalMass`. -/
theorem totalMass_def {α R : Type*} [AddCommMonoid R] :
    (totalMass : (α →₀ R) →+ R) = Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id R :=
  rfl

/-- Pointwise evaluation of `Finsupp.totalMass` as `φ.sum fun _ r ↦ r`. -/
@[simp 900]
theorem totalMass_apply {α R : Type*} [AddCommMonoid R] (φ : α →₀ R) :
    totalMass φ = φ.sum fun _ r ↦ r :=
  rfl

/-- The total mass of the zero finitely supported function is `0`. -/
@[simp]
theorem totalMass_zero {α R : Type*} [AddCommMonoid R] :
    totalMass (0 : α →₀ R) = 0 :=
  totalMass.map_zero

/-- Total mass is additive on finitely supported functions. -/
@[simp]
theorem totalMass_add {α R : Type*} [AddCommMonoid R] (φ ψ : α →₀ R) :
    totalMass (φ + ψ) = totalMass φ + totalMass ψ :=
  totalMass.map_add φ ψ

/-- The total mass of a single-point finitely supported function `single a r` is `r`. -/
@[simp]
theorem totalMass_single {α R : Type*} [AddCommMonoid R] (a : α) (r : R) :
    totalMass (single a r) = r :=
  liftAddHom_apply_single (fun _ ↦ AddMonoidHom.id R) a r

/-- Total mass commutes with finite `Finset` sums of finitely supported functions. -/
theorem totalMass_finsetSum {α ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → α →₀ R) :
    totalMass (∑ i ∈ s, f i) = ∑ i ∈ s, totalMass (f i) :=
  map_sum totalMass f s

/-- Total mass commutes with `Finsupp.sum`. -/
theorem totalMass_finsuppSum {α ι M R : Type*} [Zero M] [AddCommMonoid R]
    (f : ι →₀ M) (g : ι → M → α →₀ R) :
    totalMass (f.sum g) = f.sum fun i m ↦ totalMass (g i m) :=
  map_finsuppSum totalMass f g

/-- Scaling a finitely supported function by `r : R` multiplies its total mass by `r`. -/
theorem totalMass_smul {α R : Type*} [Semiring R] (r : R) (φ : α →₀ R) :
    totalMass (r • φ) = r * totalMass φ := by
  rw [totalMass_apply, totalMass_apply, sum_smul_index (fun _ ↦ rfl), Finsupp.mul_sum]

/-- Pushing a finitely supported function forward along any map `f : α → β` preserves its
total mass. -/
@[simp]
theorem totalMass_mapDomain {α β R : Type*} [AddCommMonoid R] (φ : α →₀ R) (f : α → β) :
    totalMass (φ.mapDomain f) = totalMass φ := by
  rw [totalMass_apply, totalMass_apply,
    sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

/-- Filtering a finitely supported function by a decidable predicate `p` and its negation
partitions its total mass. -/
theorem totalMass_filter_add_filter_not {α R : Type*} [AddCommMonoid R] (φ : α →₀ R)
    (p : α → Prop) [DecidablePred p] :
    totalMass (φ.filter p) + totalMass (φ.filter fun a ↦ ¬ p a) = totalMass φ := by
  rw [← totalMass_add, filter_add_filter_not]

/-- For an `ℕ`-valued finitely supported function `φ`, its total mass equals the cardinality
of `φ.toMultiset`. -/
theorem totalMass_eq_card_toMultiset {α : Type*} (φ : α →₀ ℕ) :
    totalMass φ = Multiset.card φ.toMultiset :=
  (card_toMultiset φ).symm

/-- Mapping the values of an `ℕ`-valued finitely supported function along `Nat.cast` casts
its total mass into `R`. -/
theorem totalMass_mapRange_natCast {α R : Type*} [AddCommMonoidWithOne R] (φ : α →₀ ℕ) :
    totalMass (φ.mapRange Nat.cast Nat.cast_zero : α →₀ R) = ((totalMass φ : ℕ) : R) := by
  rw [totalMass_apply, sum_mapRange_index] <;> simp [Finsupp.sum]

/-- When `ψ ≤ φ` and subtraction on `R` is ordered and left-cancellative, total mass
commutes with truncated subtraction: `totalMass (φ - ψ) = totalMass φ - totalMass ψ`. -/
theorem totalMass_tsub_of_le {α R : Type*} [AddCommMonoid R] [PartialOrder R]
    [CanonicallyOrderedAdd R] [Sub R] [OrderedSub R] [AddLeftReflectLE R]
    {φ ψ : α →₀ R} (h : ψ ≤ φ) :
    totalMass (φ - ψ) = totalMass φ - totalMass ψ := by
  have hsum : totalMass ψ + totalMass (φ - ψ) = totalMass φ := by
    rw [← totalMass_add, add_tsub_cancel_of_le h]
  rw [← hsum, add_tsub_cancel_left]

/-- Scaling the filtered part `φ.filter p` by `q / K` with `q ≤ K` produces a finitely
supported function bounded above by `φ` (including when `K = 0`, since `q / 0 = 0`). -/
theorem sub_smul_filter_le {α : Type*} (φ : α →₀ ℚ≥0) (p : α → Prop) [DecidablePred p]
    {q K : ℚ≥0} (hqK : q ≤ K) :
    (q / K) • (φ.filter p) ≤ φ := by
  have hdiv : q / K ≤ 1 := div_le_one_of_le₀ hqK zero_le
  rw [Finsupp.le_def]
  intro a
  simp only [smul_apply, smul_eq_mul, filter_apply]
  split_ifs
  · exact mul_le_of_le_one_left zero_le hdiv
  · simp

/-- Subtracting a `q / K` fraction of `φ.filter p` (for `q ≤ K` and `0 < K`) decomposes `φ`
into its complement `φ.filter (fun a ↦ ¬ p a)` plus the remaining fraction `(K - q) / K` of
`φ.filter p`. -/
theorem sub_smul_filter_eq_add {α : Type*} (φ : α →₀ ℚ≥0) (p : α → Prop) [DecidablePred p]
    {q K : ℚ≥0} (hqK : q ≤ K) (hK : 0 < K) :
    φ - (q / K) • (φ.filter p) =
      φ.filter (fun a ↦ ¬ p a) + ((K - q) / K) • (φ.filter p) := by
  ext a
  simp only [tsub_apply, add_apply, smul_apply, smul_eq_mul, filter_apply]
  by_cases hp : p a
  · have hle : (q / K) * φ a ≤ φ a :=
      mul_le_of_le_one_left zero_le (div_le_one_of_le₀ hqK zero_le)
    simp only [hp, ↓reduceIte, not_true_eq_false, zero_add]
    push_cast [hle, hqK]
    have hKne : (K : ℚ) ≠ 0 := NNRat.coe_ne_zero.mpr hK.ne'
    field_simp
  · simp [hp]

/-- Proportional surplus transfer on a single decidable subset: removing a `q / K` fraction
of `φ.filter p` where `totalMass (φ.filter p) = K`, `q ≤ K`, and `0 < K` reduces total
mass by `q`. -/
theorem totalMass_sub_smul_filter {α : Type*} (φ : α →₀ ℚ≥0) (p : α → Prop) [DecidablePred p]
    {q K : ℚ≥0} (hmass : totalMass (φ.filter p) = K) (hqK : q ≤ K) (hK : 0 < K) :
    totalMass (φ - (q / K) • (φ.filter p)) = totalMass φ - q := by
  rw [totalMass_tsub_of_le (sub_smul_filter_le φ p hqK), totalMass_smul, hmass,
    div_mul_cancel₀ q hK.ne']

/-- For a family of predicates `p b` (`b ∈ s`) whose intersections with `φ.support` are
pairwise disjoint, summing proportional transfers `(q b / K b) • φ.filter (p b)` with
`q b ≤ K b` stays bounded above by `φ`. -/
theorem sum_smul_filter_le_of_pairwiseDisjoint {α β : Type*} (φ : α →₀ ℚ≥0) (s : Finset β)
    (p : β → α → Prop) [∀ b, DecidablePred (p b)] {q K : β → ℚ≥0}
    (hdisj : (s : Set β).PairwiseDisjoint fun b ↦ {a ∈ φ.support | p b a})
    (hqK : ∀ b ∈ s, q b ≤ K b) :
    ∑ b ∈ s, (q b / K b) • φ.filter (p b) ≤ φ := by
  rw [Finsupp.le_def]
  intro a
  rw [sum_apply]
  by_cases ha : a ∈ φ.support
  · by_cases hex : ∃ b ∈ s, p b a
    · obtain ⟨b₀, hb₀, hpb₀⟩ := hex
      have huniq : ∀ b ∈ s, b ≠ b₀ → ((q b / K b) • φ.filter (p b)) a = 0 := by
        intro b hb hne
        have hnp : ¬ p b a := fun hpb ↦ hne <|
          hdisj.elim_finset hb hb₀ a (Finset.mem_filter.mpr ⟨ha, hpb⟩)
            (Finset.mem_filter.mpr ⟨ha, hpb₀⟩)
        simp [hnp]
      rw [Finset.sum_eq_single b₀ huniq (fun h ↦ absurd hb₀ h)]
      simpa [hpb₀] using sub_smul_filter_le φ (p b₀) (hqK b₀ hb₀) a
    · push Not at hex
      have hzero : ∀ b ∈ s, ((q b / K b) • φ.filter (p b)) a = 0 := fun b hb ↦ by
        simp [hex b hb]
      rw [Finset.sum_eq_zero hzero]
      exact zero_le
  · have hφa : φ a = 0 := notMem_support_iff.mp ha
    have hzero : ∀ b ∈ s, ((q b / K b) • φ.filter (p b)) a = 0 := fun b _ ↦ by
      by_cases hpb : p b a <;> simp [hpb, hφa]
    rw [Finset.sum_eq_zero hzero]
    exact zero_le

/-- Multi-subset proportional surplus transfer: removing `q b / K b` fractions from pairwise
disjoint filtered parts `φ.filter (p b)` (`b ∈ s`) with `totalMass (φ.filter (p b)) = K b`,
`q b ≤ K b`, and `0 < K b` reduces total mass by `∑ b ∈ s, q b`. -/
theorem totalMass_sub_sum_smul_filter {α β : Type*} (φ : α →₀ ℚ≥0) (s : Finset β)
    (p : β → α → Prop) [∀ b, DecidablePred (p b)] {q K : β → ℚ≥0}
    (hdisj : (s : Set β).PairwiseDisjoint fun b ↦ {a ∈ φ.support | p b a})
    (hb : ∀ b ∈ s, totalMass (φ.filter (p b)) = K b ∧ q b ≤ K b ∧ 0 < K b) :
    totalMass (φ - ∑ b ∈ s, (q b / K b) • φ.filter (p b)) =
      totalMass φ - ∑ b ∈ s, q b := by
  have hle : ∑ b ∈ s, (q b / K b) • φ.filter (p b) ≤ φ :=
    sum_smul_filter_le_of_pairwiseDisjoint φ s p hdisj fun b hbs ↦ (hb b hbs).2.1
  rw [totalMass_tsub_of_le hle, totalMass_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun b hbs ↦ ?_
  obtain ⟨hmass, _, hK⟩ := hb b hbs
  rw [totalMass_smul, hmass, div_mul_cancel₀ (q b) hK.ne']

end Finsupp
