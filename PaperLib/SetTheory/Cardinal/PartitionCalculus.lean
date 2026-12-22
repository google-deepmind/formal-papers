module

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Uncountable `Δ`-Systems, Partition Calculus, Infinite Ramsey, and Hajnal's Set Mapping Theorem

This module develops infinite combinatorics and cardinal partition calculus on canonical set,
finite-subset, and cardinal carriers, building on `PaperLib.Sunflower.IsSunflowerWithCore` and
`PaperLib.Sunflower.IsSunflower` from `PaperLib.Combinatorics.SetFamily.Sunflower`:

1. **Shanin–Erdős–Rado uncountable `Δ`-system lemma and petal avoidance**: Zorn extraction of
   uncountable pairwise disjoint subfamilies under pointwise countable fibers, `DecidableEq`-free
   and `Finset` uncountable `Δ`-system lemmas, `ℵ₁`-sunflower extraction, and petal avoidance.
2. **Monochromatic subsets, balanced partition arrow, and free sets**: `Set.IsMonochromatic n c H`,
   `Cardinal.PartitionArrow κ lam n k` (`κ → (lam)^n_k`), and `Set.IsPairwiseFreeFor h H` /
   `Set.IsFreeFor h H` for unary set mappings, with `[Nontrivial]` witnesses on `ℕ`.
3. **Partition calculus laws, Infinite Ramsey's theorem, and Hajnal's theorem**: pigeonhole and
   monotonicity laws, Infinite Ramsey's theorem (`ℵ₀ → (ℵ₀)^n_k`), and the Lázár–Hajnal Unary Set
   Mapping Theorem on regular and infinite successor cardinals.

## Main declarations

- `Set.exists_not_countable_pairwise_disjoint`, `Set.exists_not_countable_pairwise_inter_eq`,
  `Set.exists_aleph_one_pairwise_inter_eq_of_not_countable`,
  `Set.exists_aleph_one_pairwise_inter_eq`,
  `Set.exists_aleph_one_pairwise_coe_inter_eq_of_not_countable`,
  `Set.exists_aleph_one_pairwise_coe_inter_eq`, `Set.exists_isSunflowerWithCore_aleph_one`,
  `Set.exists_isSunflower_aleph_one`, `Set.exists_coe_isSunflowerWithCore_aleph_one`,
  `Set.finite_nonempty_sdiff_inter_of_pairwise_inter_eq`,
  `Set.finite_not_disjoint_sdiff_of_pairwise_inter_eq`: uncountable `Δ`-systems and petal avoidance.
- `Set.IsMonochromatic`, `Set.isMonochromatic_def`, `Set.isMonochromatic_iff`,
  `Set.IsMonochromatic.mono`, `Set.IsMonochromatic.image_embedding`, `Set.isMonochromatic_zero`,
  `Set.isMonochromatic_const_nat`, `Set.exists_nontrivial_nat_isMonochromatic`,
  `Set.not_isMonochromatic_zero_mem_univ_nat`, `Set.exists_nontrivial_nat_not_isMonochromatic`:
  monochromatic subsets and `[Nontrivial]` witnesses.
- `Cardinal.PartitionArrow`, `Cardinal.partitionArrow_def`, `Cardinal.partitionArrow_iff`,
  `Cardinal.partitionArrow_zero`, `Cardinal.partitionArrow_one`,
  `Cardinal.not_partitionArrow_zero_one`, `Cardinal.PartitionArrow.mono_left`,
  `Cardinal.PartitionArrow.mono_right`, `Cardinal.PartitionArrow.mono_colors`,
  `Cardinal.partitionArrow_aleph0`: partition calculus and Infinite Ramsey arrow `ℵ₀ → (ℵ₀)^n_k`.
- `Set.IsPairwiseFreeFor`, `Set.isPairwiseFreeFor_def`, `Set.isPairwiseFreeFor_iff`,
  `Set.IsFreeFor`, `Set.isFreeFor_def`, `Set.isFreeFor_iff`, `Set.IsFreeFor.isPairwiseFreeFor`,
  `Set.IsPairwiseFreeFor.isFreeFor`, `Set.isFreeFor_iff_isPairwiseFreeFor_and`,
  `Set.isFreeFor_iff_isPairwiseFreeFor`, `Set.IsPairwiseFreeFor.mono`, `Set.IsFreeFor.mono`,
  `Set.IsPairwiseFreeFor.mono_map`, `Set.IsFreeFor.mono_map`, `Set.isFreeFor_add_three_pair_nat`,
  `Set.isPairwiseFreeFor_singleton_pair_nat`, `Set.not_isFreeFor_singleton_pair_nat`,
  `Set.not_isPairwiseFreeFor_add_one_pair_nat`, `Set.exists_nontrivial_nat_isFreeFor`,
  `Set.exists_nontrivial_nat_not_isPairwiseFreeFor`: free sets for unary set mappings.
- `Set.exists_strictMono_tuple_color`, `Set.exists_strictMono_isMonochromatic_range`,
  `Set.exists_isPairwiseFreeFor_of_isRegular`, `Set.exists_isFreeFor_of_isRegular`,
  `Set.exists_isPairwiseFreeFor_succ`, `Set.exists_isFreeFor_succ`: Infinite Ramsey on `ℕ` and
  Lázár–Hajnal Unary Set Mapping Theorem.
-/

public section

open Function
open scoped Cardinal

namespace Set

section UncountableDeltaSystem

variable {I α : Type*}

/-- **Pointwise-Countable Disjoint Extraction**: if `S : Set I` is uncountable and
`{i ∈ S | a ∈ F i}` is countable for every `a : α`, then there exists an uncountable `J ⊆ S` on
which `F : I → Finset α` is pairwise disjoint. -/
theorem exists_not_countable_pairwise_disjoint {F : I → Finset α} {S : Set I}
    (hS : ¬ S.Countable) (hcnt : ∀ a : α, {i ∈ S | a ∈ F i}.Countable) :
    ∃ J ⊆ S, ¬ J.Countable ∧ J.Pairwise (Disjoint on F) := by
  let P : Set (Set I) := {J : Set I | J ⊆ S ∧ J.Pairwise (Disjoint on F)}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hc hs).1, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    rintro i ⟨s₁, hs₁, hi⟩ j ⟨s₂, hs₂, hj⟩ hij
    rcases hch.total hs₁ hs₂ with hle | hle
    · exact (hc hs₂).2 (hle hi) hj hij
    · exact (hc hs₁).2 hi (hle hj) hij
  obtain ⟨J, hJmax⟩ := zorn_subset P hchain
  obtain ⟨hJS, hJdisj⟩ := hJmax.prop
  refine ⟨J, hJS, fun hJcnt ↦ hS ?_, hJdisj⟩
  have hcov : S ⊆ J ∪ ⋃ j ∈ J, ⋃ a ∈ (F j : Set α), {i ∈ S | a ∈ F i} := by
    intro i hiS
    by_cases hiJ : i ∈ J
    · exact Or.inl hiJ
    · right
      have hnotP : insert i J ∉ P := fun hins ↦
        hiJ (hJmax.le_of_ge hins (subset_insert i J) (mem_insert i J))
      have hnot_pw : ¬ (insert i J).Pairwise (Disjoint on F) :=
        fun hpw ↦ hnotP ⟨insert_subset hiS hJS, hpw⟩
      rw [pairwise_insert] at hnot_pw
      push Not at hnot_pw
      obtain ⟨j, hjJ, -, hndisj⟩ := hnot_pw hJdisj
      obtain ⟨a, ha_i, ha_j⟩ := Finset.not_disjoint_iff.mp fun hd ↦ hndisj hd hd.symm
      exact mem_biUnion hjJ (mem_biUnion ha_j ⟨hiS, ha_i⟩)
  exact (hJcnt.union (hJcnt.biUnion fun j _ ↦
    (F j).finite_toSet.countable.biUnion fun a _ ↦ hcnt a)).mono hcov

private lemma exists_not_countable_pairwise_inter_eq_of_card_le [DecidableEq α] :
    ∀ (n : ℕ) {F : I → Finset α} {S : Set I}, ¬ S.Countable → (∀ i ∈ S, (F i).card ≤ n) →
      ∃ J ⊆ S, ∃ r : Finset α, ¬ J.Countable ∧ (∀ i ∈ J, r ⊆ F i) ∧
        J.Pairwise fun i j ↦ F i ∩ F j = r
  | 0, F, S, hS, hcard => by
    refine ⟨S, Subset.rfl, ∅, hS, fun i _ ↦ Finset.empty_subset (F i), fun i hi _ _ _ ↦ ?_⟩
    dsimp only; rw [Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard i hi)), Finset.empty_inter]
  | n + 1, F, S, hS, hcard => by
    by_cases hex : ∃ a : α, ¬ {i ∈ S | a ∈ F i}.Countable
    · obtain ⟨a, ha⟩ := hex
      let S' : Set I := {i ∈ S | a ∈ F i}
      let F' : I → Finset α := fun i ↦ (F i).erase a
      have hcard' : ∀ i ∈ S', (F' i).card ≤ n := by
        rintro i ⟨hiS, hai⟩
        have h1 : (F' i).card + 1 = (F i).card := Finset.card_erase_add_one hai
        have h2 : (F i).card ≤ n + 1 := hcard i hiS
        omega
      obtain ⟨J, hJS', r', hJcnt, hr'F', hJpw⟩ :=
        exists_not_countable_pairwise_inter_eq_of_card_le n ha hcard'
      refine ⟨J, hJS'.trans fun _ h ↦ h.1, insert a r', hJcnt, fun i hiJ ↦ ?_,
        fun i hiJ j hjJ hij ↦ ?_⟩
      · rw [← Finset.insert_erase (hJS' hiJ).2]; exact Finset.insert_subset_insert a (hr'F' i hiJ)
      · dsimp only
        have hpw : F' i ∩ F' j = r' := hJpw hiJ hjJ hij
        rw [← Finset.insert_erase (hJS' hiJ).2, ← Finset.insert_erase (hJS' hjJ).2,
          ← Finset.insert_inter_distrib, hpw]
    · push Not at hex
      obtain ⟨J, hJS, hJcnt, hJdisj⟩ := exists_not_countable_pairwise_disjoint hS hex
      exact ⟨J, hJS, ∅, hJcnt, fun i _ ↦ Finset.empty_subset (F i),
        fun i hiJ j hjJ hij ↦ Finset.disjoint_iff_inter_eq_empty.mp (hJdisj hiJ hjJ hij)⟩

/-- **Shanin–Erdős–Rado Uncountable `Δ`-System Lemma** (uncountable `Finset` form): for
`F : I → Finset α` with `[DecidableEq α]` and uncountable `S : Set I`, there exist uncountable
`J ⊆ S` and `r : Finset α` with `∀ i ∈ J, r ⊆ F i` and `F i ∩ F j = r` for distinct `i, j ∈ J`. -/
theorem exists_not_countable_pairwise_inter_eq [DecidableEq α] {F : I → Finset α} {S : Set I}
    (hS : ¬ S.Countable) :
    ∃ J ⊆ S, ∃ r : Finset α, ¬ J.Countable ∧ (∀ i ∈ J, r ⊆ F i) ∧
      J.Pairwise fun i j ↦ F i ∩ F j = r := by
  have hex : ∃ n : ℕ, ¬ {i ∈ S | (F i).card = n}.Countable := by
    by_contra! hcnt
    have hcov : S ⊆ ⋃ n : ℕ, {i ∈ S | (F i).card = n} :=
      fun i hi ↦ mem_iUnion.mpr ⟨(F i).card, hi, rfl⟩
    exact hS ((countable_iUnion hcnt).mono hcov)
  obtain ⟨n, hn⟩ := hex
  obtain ⟨J, hJSn, r, hJcnt, hr, hJpw⟩ :=
    exists_not_countable_pairwise_inter_eq_of_card_le n hn fun _ h ↦ h.2.le
  exact ⟨J, hJSn.trans fun _ h ↦ h.1, r, hJcnt, hr, hJpw⟩

/-- **Shanin–Erdős–Rado Uncountable `Δ`-System Lemma** (`ℵ₁` `Finset` form under `¬ S.Countable`):
for `F : I → Finset α` with `[DecidableEq α]` and uncountable `S : Set I`, there exist `J ⊆ S` with
`#J = ℵ₁` and `r : Finset α` with `∀ i ∈ J, r ⊆ F i` and `F i ∩ F j = r` on distinct pairs. -/
theorem exists_aleph_one_pairwise_inter_eq_of_not_countable [DecidableEq α] {F : I → Finset α}
    {S : Set I} (hS : ¬ S.Countable) :
    ∃ J ⊆ S, ∃ r : Finset α, #J = ℵ₁ ∧ (∀ i ∈ J, r ⊆ F i) ∧
      J.Pairwise fun i j ↦ F i ∩ F j = r := by
  obtain ⟨J₀, hJ₀S, r, hJ₀_not_cnt, hr, hJ₀pw⟩ :=
    exists_not_countable_pairwise_inter_eq (F := F) hS
  have hJ₀_card : ℵ₁ ≤ #J₀ := by
    rwa [Cardinal.aleph_one_le_iff, ← not_le, Cardinal.le_aleph0_iff_set_countable]
  obtain ⟨J, hJJ₀, hJcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hJ₀_card
  exact ⟨J, hJJ₀.trans hJ₀S, r, hJcard, fun i hi ↦ hr i (hJJ₀ hi), hJ₀pw.mono hJJ₀⟩

/-- **Shanin–Erdős–Rado Uncountable `Δ`-System Lemma** (`ℵ₁` `Finset` form under `ℵ₁ ≤ #S`). -/
theorem exists_aleph_one_pairwise_inter_eq [DecidableEq α] {F : I → Finset α} {S : Set I}
    (hS : ℵ₁ ≤ #S) :
    ∃ J ⊆ S, ∃ r : Finset α, #J = ℵ₁ ∧ (∀ i ∈ J, r ⊆ F i) ∧
      J.Pairwise fun i j ↦ F i ∩ F j = r := by
  refine exists_aleph_one_pairwise_inter_eq_of_not_countable (F := F) ?_
  rwa [← Cardinal.le_aleph0_iff_set_countable, not_le, ← Cardinal.aleph_one_le_iff]

/-- **Shanin–Erdős–Rado Uncountable `Δ`-System Lemma** (`DecidableEq`-free form under
`¬ S.Countable`): for `F : I → Finset α` and uncountable `S : Set I`, there exist `J ⊆ S` with
`#J = ℵ₁` and `r : Finset α` with `∀ i ∈ J, r ⊆ F i` and `(F i : Set α) ∩ (F j : Set α) = r` for
distinct `i, j ∈ J`. -/
theorem exists_aleph_one_pairwise_coe_inter_eq_of_not_countable {F : I → Finset α} {S : Set I}
    (hS : ¬ S.Countable) :
    ∃ J ⊆ S, ∃ r : Finset α, #J = ℵ₁ ∧ (∀ i ∈ J, r ⊆ F i) ∧
      J.Pairwise fun i j ↦ (F i : Set α) ∩ (F j : Set α) = (r : Set α) := by
  classical
  obtain ⟨J, hJS, r, hJcard, hr, hJpw⟩ :=
    exists_aleph_one_pairwise_inter_eq_of_not_countable (F := F) hS
  refine ⟨J, hJS, r, hJcard, hr, fun i hi j hj hij ↦ ?_⟩
  dsimp only; rw [← Finset.coe_inter, hJpw hi hj hij]

/-- **Shanin–Erdős–Rado Uncountable `Δ`-System Lemma** (`DecidableEq`-free form under `ℵ₁ ≤ #S`). -/
theorem exists_aleph_one_pairwise_coe_inter_eq {F : I → Finset α} {S : Set I} (hS : ℵ₁ ≤ #S) :
    ∃ J ⊆ S, ∃ r : Finset α, #J = ℵ₁ ∧ (∀ i ∈ J, r ⊆ F i) ∧
      J.Pairwise fun i j ↦ (F i : Set α) ∩ (F j : Set α) = (r : Set α) := by
  refine exists_aleph_one_pairwise_coe_inter_eq_of_not_countable (F := F) ?_
  rwa [← Cardinal.le_aleph0_iff_set_countable, not_le, ← Cardinal.aleph_one_le_iff]

/-- **Uncountable Sunflower Lemma for `Finset` Families**: every `𝒜 : Set (Finset α)` with
`[DecidableEq α]` and `ℵ₁ ≤ #𝒜` contains `ℬ ⊆ 𝒜` with `#ℬ = ℵ₁` and `r : Finset α` satisfying
`∀ s ∈ ℬ, r ⊆ s` and `PaperLib.Sunflower.IsSunflowerWithCore r ℬ`. -/
theorem exists_isSunflowerWithCore_aleph_one [DecidableEq α] {𝒜 : Set (Finset α)}
    (h𝒜 : ℵ₁ ≤ #𝒜) :
    ∃ ℬ ⊆ 𝒜, ∃ r : Finset α, #ℬ = ℵ₁ ∧ (∀ s ∈ ℬ, r ⊆ s) ∧
      PaperLib.Sunflower.IsSunflowerWithCore r ℬ := by
  obtain ⟨ℬ, hℬ𝒜, r, hℬcard, hr, hℬpw⟩ := exists_aleph_one_pairwise_inter_eq (F := id) h𝒜
  exact ⟨ℬ, hℬ𝒜, r, hℬcard, hr, PaperLib.Sunflower.isSunflowerWithCore_iff.mpr hℬpw⟩

/-- Every `𝒜 : Set (Finset α)` with `[DecidableEq α]` and `ℵ₁ ≤ #𝒜` contains a sunflower `ℬ ⊆ 𝒜`
of cardinality `#ℬ = ℵ₁`. -/
theorem exists_isSunflower_aleph_one [DecidableEq α] {𝒜 : Set (Finset α)} (h𝒜 : ℵ₁ ≤ #𝒜) :
    ∃ ℬ ⊆ 𝒜, #ℬ = ℵ₁ ∧ PaperLib.Sunflower.IsSunflower ℬ := by
  obtain ⟨ℬ, hℬ𝒜, r, hℬcard, -, hsun⟩ := exists_isSunflowerWithCore_aleph_one h𝒜
  exact ⟨ℬ, hℬ𝒜, hℬcard,
    PaperLib.Sunflower.isSunflower_iff.mpr
      ⟨r, PaperLib.Sunflower.isSunflowerWithCore_iff.mp hsun⟩⟩

/-- `DecidableEq`-free sunflower extraction for `𝒜 : Set (Finset α)` with `ℵ₁ ≤ #𝒜` via coercion
to `Set α`. -/
theorem exists_coe_isSunflowerWithCore_aleph_one {𝒜 : Set (Finset α)} (h𝒜 : ℵ₁ ≤ #𝒜) :
    ∃ ℬ ⊆ 𝒜, ∃ r : Finset α, #ℬ = ℵ₁ ∧ (∀ s ∈ ℬ, r ⊆ s) ∧
      PaperLib.Sunflower.IsSunflowerWithCore (r : Set α) (((↑) : Finset α → Set α) '' ℬ) := by
  obtain ⟨ℬ, hℬ𝒜, r, hℬcard, hr, hℬpw⟩ := exists_aleph_one_pairwise_coe_inter_eq (F := id) h𝒜
  refine ⟨ℬ, hℬ𝒜, r, hℬcard, hr, PaperLib.Sunflower.isSunflowerWithCore_iff.mpr ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
  exact hℬpw hs ht fun h ↦ hne (congrArg ((↑) : Finset α → Set α) h)

/-- **Petal Avoidance of Finite Test Sets**: if `(F x : Set α) ∩ (F y : Set α) = r` for all
distinct `x, y ∈ D`, then for every `K : Finset α`, `{x ∈ D | ((F x : Set α) \ r ∩ K).Nonempty}` is
finite. -/
theorem finite_nonempty_sdiff_inter_of_pairwise_inter_eq {F : I → Finset α} {D : Set I}
    {r : Set α} (hD : D.Pairwise fun x y ↦ (F x : Set α) ∩ (F y : Set α) = r) (K : Finset α) :
    {x ∈ D | ((F x : Set α) \ r ∩ (K : Set α)).Nonempty}.Finite := by
  have hcov : {x ∈ D | ((F x : Set α) \ r ∩ (K : Set α)).Nonempty} ⊆
      ⋃ a ∈ (K : Set α), {x ∈ D | a ∈ (F x : Set α) \ r} :=
    fun _ ⟨hxD, a, hax, haK⟩ ↦ mem_biUnion haK ⟨hxD, hax⟩
  refine (K.finite_toSet.biUnion fun a _ ↦ ?_).subset hcov
  refine Subsingleton.finite fun x ⟨hxD, hax⟩ y ⟨hyD, hay⟩ ↦ ?_
  by_contra hxy; exact hax.2 (hD hxD hyD hxy ▸ ⟨hax.1, hay.1⟩)

/-- `Finset` form of petal avoidance: if `F x ∩ F y = r` for distinct `x, y ∈ D`, then
`{x ∈ D | ¬ Disjoint (F x \ r) K}` is finite for every `K : Finset α`. -/
theorem finite_not_disjoint_sdiff_of_pairwise_inter_eq [DecidableEq α] {F : I → Finset α}
    {D : Set I} {r : Finset α} (hD : D.Pairwise fun x y ↦ F x ∩ F y = r) (K : Finset α) :
    {x ∈ D | ¬ Disjoint (F x \ r) K}.Finite := by
  have hD_coe : D.Pairwise fun x y ↦ (F x : Set α) ∩ (F y : Set α) = (r : Set α) := by
    intro x hx y hy hxy
    rw [← Finset.coe_inter, hD hx hy hxy]
  refine (finite_nonempty_sdiff_inter_of_pairwise_inter_eq hD_coe K).subset fun x ⟨hxD, hnd⟩ ↦ ?_
  obtain ⟨a, hax, haK⟩ := Finset.not_disjoint_iff.mp hnd
  exact ⟨hxD, a, Finset.mem_sdiff.mp hax, haK⟩

end UncountableDeltaSystem

section MonochromaticAndFreeSets

variable {X α : Type*}

/-- Given `c : {s : Finset X // s.card = n} → α`, `H : Set X` is *`c`-monochromatic* if some `i : α`
satisfies `c s = i` whenever `(s.1 : Set X) ⊆ H`. -/
def IsMonochromatic (n : ℕ) (c : {s : Finset X // s.card = n} → α) (H : Set X) : Prop :=
  ∃ i : α, ∀ s : {s : Finset X // s.card = n}, (s.val : Set X) ⊆ H → c s = i

theorem isMonochromatic_def (n : ℕ) (c : {s : Finset X // s.card = n} → α) (H : Set X) :
    IsMonochromatic n c H =
      ∃ i : α, ∀ s : {s : Finset X // s.card = n}, (s.val : Set X) ⊆ H → c s = i := by rfl

@[simp, grind =]
theorem isMonochromatic_iff {n : ℕ} {c : {s : Finset X // s.card = n} → α} {H : Set X} :
    IsMonochromatic n c H ↔
      ∃ i : α, ∀ s : {s : Finset X // s.card = n}, (s.val : Set X) ⊆ H → c s = i := by rfl

/-- Monochromaticity is downward closed under subset inclusion. -/
@[gcongr] theorem IsMonochromatic.mono {n : ℕ} {c : {s : Finset X // s.card = n} → α} {H H' : Set X}
    (hH' : H' ⊆ H) (hH : IsMonochromatic n c H) : IsMonochromatic n c H' := by
  obtain ⟨i, hi⟩ := hH
  exact ⟨i, fun s hs ↦ hi s (hs.trans hH')⟩

/-- Transporting monochromaticity forward along an injective embedding `e : Y ↪ X`. -/
theorem IsMonochromatic.image_embedding {Y : Type*} {n : ℕ}
    {c : {s : Finset X // s.card = n} → α} (e : Y ↪ X) {H : Set Y}
    (hH : IsMonochromatic n (fun s ↦ c ⟨s.val.map e, by rw [Finset.card_map, s.property]⟩) H) :
    IsMonochromatic n c (e '' H) := by
  obtain ⟨i, hi⟩ := hH
  refine ⟨i, fun s hs ↦ ?_⟩
  choose g hgH hge using fun x : s.val ↦ hs x.property
  have hg_inj : Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hge x₁, ← hge x₂, h])
  let t : Finset Y := s.val.attach.map ⟨g, hg_inj⟩
  have hmap : t.map e = s.val := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_map.mpr
      ⟨g ⟨x, hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, hge ⟨x, hx⟩⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hy
    change e (g a) ∈ s.val; rw [hge a]; exact a.property
  have ht_card : t.card = n := by rw [← Finset.card_map e, hmap, s.property]
  have ht_sub : (t : Set Y) ⊆ H := fun y hy ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact hgH a
  have heq : (⟨t.map e, by rw [Finset.card_map, ht_card]⟩ : {r : Finset X // r.card = n}) = s :=
    Subtype.ext hmap
  exact heq ▸ hi ⟨t, ht_card⟩ ht_sub

/-- At exponent `n = 0`, every `H : Set X` is monochromatic via `c ⟨∅, Finset.card_empty⟩`. -/
theorem isMonochromatic_zero (c : {s : Finset X // s.card = 0} → α) (H : Set X) :
    IsMonochromatic 0 c H := by
  refine ⟨c ⟨∅, Finset.card_empty⟩, fun s _ ↦ ?_⟩
  exact congrArg c (Subtype.ext (Finset.card_eq_zero.mp s.property))

/-- Concrete positive witness for `Set.IsMonochromatic` on `ℕ`. -/
theorem isMonochromatic_const_nat (n : ℕ) (i : Fin 2) (H : Set ℕ) :
    IsMonochromatic n (fun _ : {s : Finset ℕ // s.card = n} ↦ i) H := by exact ⟨i, fun _ _ ↦ rfl⟩

/-- Non-vacuity witness on `[Nontrivial]` carriers `ℕ` and `Fin 2` for `Set.IsMonochromatic`. -/
theorem exists_nontrivial_nat_isMonochromatic :
    ∃ (c : {s : Finset ℕ // s.card = 1} → Fin 2) (H : Set ℕ),
      Nontrivial ℕ ∧ Nontrivial (Fin 2) ∧ H.Nontrivial ∧ IsMonochromatic 1 c H :=
  ⟨fun _ ↦ 0, univ, inferInstance, inferInstance, ⟨0, trivial, 1, trivial, by decide⟩,
    isMonochromatic_const_nat 1 0 univ⟩

/-- Concrete negative witness for `Set.IsMonochromatic` on `ℕ`. -/
theorem not_isMonochromatic_zero_mem_univ_nat :
    ¬ IsMonochromatic 1
      (fun s : {s : Finset ℕ // s.card = 1} ↦ if (0 : ℕ) ∈ s.val then (0 : Fin 2) else 1)
      (univ : Set ℕ) := by
  rintro ⟨i, hi⟩
  have h0 := hi ⟨{0}, Finset.card_singleton 0⟩ (subset_univ _)
  have h1 := hi ⟨{1}, Finset.card_singleton 1⟩ (subset_univ _)
  simp only [Finset.mem_singleton, ↓reduceIte, Nat.reduceEqDiff] at h0 h1
  exact Fin.zero_ne_one (h0.trans h1.symm)

/-- Non-tautology witness on `[Nontrivial]` carriers `ℕ` and `Fin 2` for `Set.IsMonochromatic`. -/
theorem exists_nontrivial_nat_not_isMonochromatic :
    ∃ (c : {s : Finset ℕ // s.card = 1} → Fin 2) (H : Set ℕ),
      Nontrivial ℕ ∧ Nontrivial (Fin 2) ∧ H.Nontrivial ∧ ¬ IsMonochromatic 1 c H :=
  ⟨fun s ↦ if (0 : ℕ) ∈ s.val then 0 else 1, univ, inferInstance, inferInstance,
    ⟨0, trivial, 1, trivial, by decide⟩, not_isMonochromatic_zero_mem_univ_nat⟩

/-- Given a unary set mapping `h : X → Set X`, a subset `H : Set X` is *pairwise `h`-free* if
`y ∉ h x` for all distinct `x, y ∈ H`. -/
def IsPairwiseFreeFor (h : X → Set X) (H : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → x ≠ y → y ∉ h x

theorem isPairwiseFreeFor_def (h : X → Set X) (H : Set X) :
    IsPairwiseFreeFor h H = ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → x ≠ y → y ∉ h x := by rfl

@[simp, grind =] theorem isPairwiseFreeFor_iff {h : X → Set X} {H : Set X} :
    IsPairwiseFreeFor h H ↔ ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → x ≠ y → y ∉ h x := by rfl

/-- Given a unary set mapping `h : X → Set X`, a subset `H : Set X` is *`h`-free* if `y ∉ h x` for
all `x, y ∈ H`. -/
def IsFreeFor (h : X → Set X) (H : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → y ∉ h x

theorem isFreeFor_def (h : X → Set X) (H : Set X) :
    IsFreeFor h H = ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → y ∉ h x := by rfl

@[simp, grind =] theorem isFreeFor_iff {h : X → Set X} {H : Set X} :
    IsFreeFor h H ↔ ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → y ∉ h x := by rfl

/-- Every `h`-free subset is pairwise `h`-free. -/
theorem IsFreeFor.isPairwiseFreeFor {h : X → Set X} {H : Set X} (hH : IsFreeFor h H) :
    IsPairwiseFreeFor h H := by exact fun _ hx _ hy _ ↦ hH hx hy

/-- A pairwise `h`-free subset satisfying `∀ x ∈ H, x ∉ h x` is `h`-free. -/
theorem IsPairwiseFreeFor.isFreeFor {h : X → Set X} {H : Set X} (hH : IsPairwiseFreeFor h H)
    (hirr : ∀ ⦃x : X⦄, x ∈ H → x ∉ h x) : IsFreeFor h H := by
  classical
  exact fun x hx y hy ↦ if hxy : x = y then hxy ▸ hirr hx else hH hx hy hxy

/-- `H` is `h`-free if and only if `H` is pairwise `h`-free and `∀ x ∈ H, x ∉ h x`. -/
theorem isFreeFor_iff_isPairwiseFreeFor_and {h : X → Set X} {H : Set X} :
    IsFreeFor h H ↔ IsPairwiseFreeFor h H ∧ ∀ x ∈ H, x ∉ h x := by
  exact ⟨fun hH ↦ ⟨hH.isPairwiseFreeFor, fun _ hx ↦ hH hx hx⟩, fun ⟨hH, hirr⟩ ↦ hH.isFreeFor hirr⟩

/-- Under `∀ x ∈ H, x ∉ h x`, `Set.IsFreeFor h H` and `Set.IsPairwiseFreeFor h H` coincide. -/
theorem isFreeFor_iff_isPairwiseFreeFor {h : X → Set X} {H : Set X} (hh : ∀ x ∈ H, x ∉ h x) :
    IsFreeFor h H ↔ IsPairwiseFreeFor h H :=
  ⟨IsFreeFor.isPairwiseFreeFor, fun hH ↦ hH.isFreeFor hh⟩

/-- Pairwise `h`-freeness is downward closed under subset inclusion. -/
@[gcongr] theorem IsPairwiseFreeFor.mono {h : X → Set X} {H H' : Set X} (hsub : H' ⊆ H)
    (hH : IsPairwiseFreeFor h H) : IsPairwiseFreeFor h H' := by
  exact fun _ hx _ hy hxy ↦ hH (hsub hx) (hsub hy) hxy

/-- Full `h`-freeness is downward closed under subset inclusion. -/
@[gcongr]
theorem IsFreeFor.mono {h : X → Set X} {H H' : Set X} (hsub : H' ⊆ H) (hH : IsFreeFor h H) :
    IsFreeFor h H' := by exact fun _ hx _ hy ↦ hH (hsub hx) (hsub hy)

/-- Pairwise freeness is antitone in the set mapping `h` on `H`. -/
theorem IsPairwiseFreeFor.mono_map {h₁ h₂ : X → Set X} {H : Set X}
    (hle : ∀ ⦃x : X⦄, x ∈ H → h₁ x ⊆ h₂ x) (hH : IsPairwiseFreeFor h₂ H) :
    IsPairwiseFreeFor h₁ H := by exact fun _ hx _ hy hxy hmem ↦ hH hx hy hxy (hle hx hmem)

/-- Full freeness is antitone in the set mapping `h` on `H`. -/
theorem IsFreeFor.mono_map {h₁ h₂ : X → Set X} {H : Set X}
    (hle : ∀ ⦃x : X⦄, x ∈ H → h₁ x ⊆ h₂ x) (hH : IsFreeFor h₂ H) : IsFreeFor h₁ H := by
  exact fun _ hx _ hy hmem ↦ hH hx hy (hle hx hmem)

/-- Concrete positive witness on `ℕ`: `{0, 1}` is free for `n ↦ {n + 3}`. -/
theorem isFreeFor_add_three_pair_nat : IsFreeFor (fun n : ℕ ↦ {n + 3}) {0, 1} := by
  rintro x (rfl | rfl) y (rfl | rfl) <;> decide

/-- Concrete witness on `ℕ`: `{0, 1}` is pairwise free for `n ↦ {n}`. -/
theorem isPairwiseFreeFor_singleton_pair_nat : IsPairwiseFreeFor (fun n : ℕ ↦ {n}) {0, 1} := by
  rintro x (rfl | rfl) y (rfl | rfl) hne
  all_goals first | exact absurd rfl hne | decide

/-- Concrete witness on `ℕ` separating `Set.IsFreeFor` from `Set.IsPairwiseFreeFor`. -/
theorem not_isFreeFor_singleton_pair_nat : ¬ IsFreeFor (fun n : ℕ ↦ {n}) {0, 1} :=
  fun h ↦ h (mem_insert 0 {1}) (mem_insert 0 {1}) rfl

/-- Concrete negative witness on `ℕ`: `{0, 1}` is not pairwise free for `n ↦ {n + 1}`. -/
theorem not_isPairwiseFreeFor_add_one_pair_nat :
    ¬ IsPairwiseFreeFor (fun n : ℕ ↦ {n + 1}) {0, 1} :=
  fun h ↦ h (mem_insert 0 {1}) (mem_insert_of_mem 0 (mem_singleton 1)) (by decide) rfl

/-- Non-vacuity witness on `[Nontrivial]` carrier `ℕ` for `Set.IsFreeFor` and
`Set.IsPairwiseFreeFor`. -/
theorem exists_nontrivial_nat_isFreeFor :
    ∃ (h : ℕ → Set ℕ) (H : Set ℕ),
      Nontrivial ℕ ∧ H.Nontrivial ∧ IsFreeFor h H ∧ IsPairwiseFreeFor h H :=
  ⟨fun n ↦ {n + 3}, {0, 1}, inferInstance,
    ⟨0, mem_insert 0 {1}, 1, mem_insert_of_mem 0 (mem_singleton 1), by decide⟩,
    isFreeFor_add_three_pair_nat, isFreeFor_add_three_pair_nat.isPairwiseFreeFor⟩

/-- Non-tautology witness on `[Nontrivial]` carrier `ℕ` for `Set.IsPairwiseFreeFor` and
`Set.IsFreeFor`. -/
theorem exists_nontrivial_nat_not_isPairwiseFreeFor :
    ∃ (h : ℕ → Set ℕ) (H : Set ℕ),
      Nontrivial ℕ ∧ H.Nontrivial ∧ ¬ IsPairwiseFreeFor h H ∧ ¬ IsFreeFor h H :=
  ⟨fun n ↦ {n + 1}, {0, 1}, inferInstance,
    ⟨0, mem_insert 0 {1}, 1, mem_insert_of_mem 0 (mem_singleton 1), by decide⟩,
    not_isPairwiseFreeFor_add_one_pair_nat,
    fun h ↦ not_isPairwiseFreeFor_add_one_pair_nat h.isPairwiseFreeFor⟩

end MonochromaticAndFreeSets

end Set

namespace Cardinal

universe u

/-- The balanced Erdős–Rado partition relation `PartitionArrow κ lam n k` (`κ → (lam)^n_k`) holds
if every `X : Type u` with `#X = κ` and `c : {s : Finset X // s.card = n} → Fin k` admits a
`c`-monochromatic subset `H : Set X` with `#H = lam`. -/
def PartitionArrow (κ lam : Cardinal.{u}) (n k : ℕ) : Prop :=
  ∀ (X : Type u), #X = κ → ∀ c : {s : Finset X // s.card = n} → Fin k,
    ∃ H : Set X, #H = lam ∧ Set.IsMonochromatic n c H

theorem partitionArrow_def (κ lam : Cardinal.{u}) (n k : ℕ) :
    PartitionArrow κ lam n k =
      ∀ (X : Type u), #X = κ → ∀ c : {s : Finset X // s.card = n} → Fin k,
        ∃ H : Set X, #H = lam ∧ Set.IsMonochromatic n c H := by rfl

@[simp, grind =] theorem partitionArrow_iff {κ lam : Cardinal.{u}} {n k : ℕ} :
    PartitionArrow κ lam n k ↔
      ∀ (X : Type u), #X = κ → ∀ c : {s : Finset X // s.card = n} → Fin k,
        ∃ H : Set X, #H = lam ∧ Set.IsMonochromatic n c H := by rfl

/-- **Exponent `n = 0` Partition Law**: if `lam ≤ κ`, then `κ → (lam)^0_k` for every `k : ℕ`. -/
theorem partitionArrow_zero {κ lam : Cardinal.{u}} (h : lam ≤ κ) (k : ℕ) :
    PartitionArrow κ lam 0 k := by
  intro X hX c
  obtain ⟨H, hH⟩ := Cardinal.le_mk_iff_exists_set.mp (h.trans_eq hX.symm)
  exact ⟨H, hH, Set.isMonochromatic_zero c H⟩

/-- **Infinite Pigeonhole Partition Law (`n = 1`)**: if `ℵ₀ ≤ κ`, then `κ → (κ)^1_k` for every
`k : ℕ`. -/
theorem partitionArrow_one {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (k : ℕ) :
    PartitionArrow κ κ 1 k := by
  intro X hX c
  let f : X → ULift.{u} (Fin k) := fun x ↦ ULift.up (c ⟨{x}, Finset.card_singleton x⟩)
  have hX_inf : ℵ₀ ≤ #X := hX.symm ▸ hκ
  have h_cof : #(ULift.{u} (Fin k)) < (#X).ord.cof := by
    rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
    exact Cardinal.natCast_lt_aleph0.trans_le
      (Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hX_inf)).aleph0_le
  obtain ⟨a, ha⟩ := Cardinal.infinite_pigeonhole f hX_inf h_cof
  refine ⟨f ⁻¹' {a}, ha.trans hX, a.down, fun s hs ↦ ?_⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp s.property
  have hx_mem : x ∈ f ⁻¹' {a} := hs (hx ▸ Finset.mem_singleton_self x)
  have hs_eq : s = ⟨{x}, Finset.card_singleton x⟩ := Subtype.ext hx
  exact hs_eq ▸ congrArg ULift.down (Set.mem_preimage.mp hx_mem)

/-- Non-tautology obstruction: `0 → (1)^0_1` fails on an empty type. -/
theorem not_partitionArrow_zero_one : ¬ PartitionArrow.{u} 0 1 0 1 := by
  intro h
  have h0 : #(ULift.{u} Empty) = 0 := by simp
  obtain ⟨H, hH, -⟩ := h (ULift.{u} Empty) h0 (fun _ ↦ 0)
  have hle : (#H : Cardinal.{u}) ≤ #(ULift.{u} Empty) := Cardinal.mk_set_le H
  rw [hH, h0] at hle; exact not_lt_of_ge hle zero_lt_one

/-- **Source Monotonicity**: if `κ → (lam)^n_k` and `κ ≤ κ'`, then `κ' → (lam)^n_k`. -/
theorem PartitionArrow.mono_left {κ κ' lam : Cardinal.{u}} {n k : ℕ}
    (h : PartitionArrow κ lam n k) (hκ : κ ≤ κ') : PartitionArrow κ' lam n k := by
  intro X hX c
  obtain ⟨Y, hY⟩ := Cardinal.le_mk_iff_exists_set.mp (hκ.trans_eq hX.symm)
  let e : Y ↪ X := Embedding.subtype (· ∈ Y)
  obtain ⟨HY, hHYcard, hHYmono⟩ :=
    h Y hY (fun s ↦ c ⟨s.val.map e, by rw [Finset.card_map, s.property]⟩)
  refine ⟨e '' HY, ?_, hHYmono.image_embedding e⟩
  rw [Cardinal.mk_image_eq_of_injOn _ _ e.injective.injOn, hHYcard]

/-- **Target Monotonicity**: if `κ → (lam)^n_k` and `lam' ≤ lam`, then `κ → (lam')^n_k`. -/
theorem PartitionArrow.mono_right {κ lam lam' : Cardinal.{u}} {n k : ℕ}
    (h : PartitionArrow κ lam n k) (hlam : lam' ≤ lam) : PartitionArrow κ lam' n k := by
  intro X hX c
  obtain ⟨H, hHcard, hHmono⟩ := h X hX c
  obtain ⟨H', hH'H, hH'card⟩ := Cardinal.le_mk_iff_exists_subset.mp (hlam.trans_eq hHcard.symm)
  exact ⟨H', hH'card, hHmono.mono hH'H⟩

/-- **Color Monotonicity**: if `κ → (lam)^n_k` and `1 ≤ k' ≤ k`, then `κ → (lam)^n_{k'}`. -/
theorem PartitionArrow.mono_colors {κ lam : Cardinal.{u}} {n k k' : ℕ}
    (h : PartitionArrow κ lam n k) (hk' : 1 ≤ k') (hk : k' ≤ k) : PartitionArrow κ lam n k' := by
  intro X hX c
  obtain ⟨H, hHcard, i, hi⟩ := h X hX (fun s ↦ Fin.castLE hk (c s))
  refine ⟨H, hHcard, ?_⟩
  by_cases hne : ∃ s₀ : {s : Finset X // s.card = n}, (s₀.val : Set X) ⊆ H
  · obtain ⟨s₀, hs₀⟩ := hne
    exact ⟨c s₀, fun s hs ↦ Fin.castLE_injective hk ((hi s hs).trans (hi s₀ hs₀).symm)⟩
  · exact ⟨⟨0, hk'⟩, fun s hs ↦ False.elim (hne ⟨s, hs⟩)⟩

end Cardinal

section InfiniteRamsey

open Filter Set

private lemma inter_biInter_Ioi_mem_hyperfilter {S : Finset ℕ → Set ℕ}
    (hS : ∀ B : Finset ℕ, S B ∈ hyperfilter ℕ) (F : Finset ℕ) :
    S F ∩ (⋂ x ∈ F, Ioi x) ∈ hyperfilter ℕ := by
  refine Filter.inter_mem (hS F) ?_; rw [Ultrafilter.mem_coe]
  exact (Filter.biInter_mem F.finite_toSet).mpr fun x _ ↦
    Nat.hyperfilter_le_atTop (Filter.mem_atTop_sets.mpr ⟨x + 1, fun _ hy ↦ hy⟩)

private noncomputable def ramseyChooseNext {S : Finset ℕ → Set ℕ}
    (hS : ∀ B : Finset ℕ, S B ∈ hyperfilter ℕ) (F : Finset ℕ) : ℕ :=
  (Filter.nonempty_of_mem (inter_biInter_Ioi_mem_hyperfilter hS F)).some

private lemma ramseyChooseNext_mem {S : Finset ℕ → Set ℕ}
    (hS : ∀ B : Finset ℕ, S B ∈ hyperfilter ℕ) (F : Finset ℕ) :
    ramseyChooseNext hS F ∈ S F :=
  (Filter.nonempty_of_mem (inter_biInter_Ioi_mem_hyperfilter hS F)).some_mem.1

private lemma lt_ramseyChooseNext {S : Finset ℕ → Set ℕ}
    (hS : ∀ B : Finset ℕ, S B ∈ hyperfilter ℕ) (F : Finset ℕ) {x : ℕ} (hx : x ∈ F) :
    x < ramseyChooseNext hS F := by
  have hmem := (Filter.nonempty_of_mem (inter_biInter_Ioi_mem_hyperfilter hS F)).some_mem.2
  rw [Set.mem_iInter₂] at hmem; exact hmem x hx

private def ramseySeqFinset (step : Finset ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (step (ramseySeqFinset step n)) (ramseySeqFinset step n)

private def ramseyStepSeq (step : Finset ℕ → ℕ) (n : ℕ) : ℕ := step (ramseySeqFinset step n)

private lemma ramseyStepSeq_mem_ramseySeqFinset (step : Finset ℕ → ℕ) {i n : ℕ} (h : i < n) :
    ramseyStepSeq step i ∈ ramseySeqFinset step n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    obtain rfl | hi := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih hi)

private lemma strictMono_ramseyStepSeq {step : Finset ℕ → ℕ}
    (hstep : ∀ F : Finset ℕ, ∀ x ∈ F, x < step F) : StrictMono (ramseyStepSeq step) :=
  fun _ _ h ↦ hstep _ _ (ramseyStepSeq_mem_ramseySeqFinset step h)

private lemma exists_eventually_snoc_eq {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) (v : Fin n → ℕ) :
    ∃ a : α, ∀ᶠ x in hyperfilter ℕ, c (Fin.snoc v x) = a :=
  Ultrafilter.eventually_exists_iff.mp (Filter.Eventually.of_forall fun x ↦ ⟨c (Fin.snoc v x), rfl⟩)

private noncomputable def ramseyStepColoring {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) (v : Fin n → ℕ) : α :=
  (exists_eventually_snoc_eq c v).choose

private lemma ramseyStepColoring_spec {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) (v : Fin n → ℕ) :
    {x : ℕ | c (Fin.snoc v x) = ramseyStepColoring c v} ∈ hyperfilter ℕ :=
  (exists_eventually_snoc_eq c v).choose_spec

private noncomputable def ramseyStepSet {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) (S' : Finset ℕ → Set ℕ) (B : Finset ℕ) : Set ℕ :=
  S' B ∩ ⋂ w : Fin n → B,
    {x : ℕ | c (Fin.snoc (Subtype.val ∘ w) x) = ramseyStepColoring c (Subtype.val ∘ w)}

private lemma mem_ramseyStepSet {α : Type*} [Finite α] {n : ℕ} {c : (Fin (n + 1) → ℕ) → α}
    {S' : Finset ℕ → Set ℕ} {B : Finset ℕ} {x : ℕ} :
    x ∈ ramseyStepSet c S' B ↔
      x ∈ S' B ∧ ∀ w : Fin n → B,
        c (Fin.snoc (Subtype.val ∘ w) x) = ramseyStepColoring c (Subtype.val ∘ w) := by
  simp [ramseyStepSet]

private lemma ramseyStepSet_mem_hyperfilter {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) {S' : Finset ℕ → Set ℕ}
    (hS' : ∀ B : Finset ℕ, S' B ∈ hyperfilter ℕ) (B : Finset ℕ) :
    ramseyStepSet c S' B ∈ hyperfilter ℕ := by
  refine Filter.inter_mem (hS' B) ?_; rw [Ultrafilter.mem_coe]
  exact Filter.iInter_mem.mpr fun w ↦ ramseyStepColoring_spec c (Subtype.val ∘ w)

private lemma apply_comp_eq_ramseyStepColoring {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) {S' : Finset ℕ → Set ℕ} {g : ℕ → ℕ} {F : ℕ → Finset ℕ}
    (hgS : ∀ m : ℕ, g m ∈ ramseyStepSet c S' (F m))
    (hgF : ∀ ⦃i m : ℕ⦄, i < m → g i ∈ F m) {v : Fin (n + 1) → ℕ} (hv : StrictMono v) :
    c (g ∘ v) = ramseyStepColoring c (g ∘ Fin.init v) := by
  let m : ℕ := v (Fin.last n)
  let w : Fin n → F m := fun i ↦ ⟨g (v i.castSucc), hgF (hv (Fin.castSucc_lt_last i))⟩
  have hgm := (mem_ramseyStepSet.mp (hgS m)).2 w
  have hw : Subtype.val ∘ w = g ∘ Fin.init v := rfl
  have hsnoc : Fin.snoc (g ∘ Fin.init v) (g m) = g ∘ v := by
    ext i; induction i using Fin.lastCases with
    | last => simp [m]
    | cast j => simp [Fin.init]
  rwa [hw, hsnoc] at hgm

private lemma exists_hyperfilter_family_tuple {α : Type*} [Finite α] :
    ∀ (n : ℕ) (c : (Fin n → ℕ) → α), ∃ (a : α) (S : Finset ℕ → Set ℕ),
      (∀ B : Finset ℕ, S B ∈ hyperfilter ℕ) ∧
      ∀ (g : ℕ → ℕ) (F : ℕ → Finset ℕ),
        (∀ m : ℕ, g m ∈ S (F m)) → (∀ ⦃i m : ℕ⦄, i < m → g i ∈ F m) →
        ∀ v : Fin n → ℕ, StrictMono v → c (g ∘ v) = a
  | 0, c => ⟨c Fin.elim0, fun _ ↦ univ, fun _ ↦ Filter.univ_mem,
      fun g _ _ _ v _ ↦ by rw [Subsingleton.elim (g ∘ v) Fin.elim0]⟩
  | n + 1, c => by
    obtain ⟨a, S', hS', hmono⟩ := exists_hyperfilter_family_tuple n (ramseyStepColoring c)
    refine ⟨a, ramseyStepSet c S', ramseyStepSet_mem_hyperfilter c hS', fun g F hgS hgF v hv ↦ ?_⟩
    rw [apply_comp_eq_ramseyStepColoring c hgS hgF hv]
    exact hmono g F (fun m ↦ (mem_ramseyStepSet.mp (hgS m)).1) hgF (Fin.init v)
      fun i j hij ↦ hv (Fin.castSucc_lt_castSucc_iff.mpr hij)

/-- **Infinite Ramsey's Theorem (Tuple Form on `ℕ`)**: for any finite color type `α` and any
coloring `c : (Fin n → ℕ) → α`, there exist `a : α` and strictly increasing `g : ℕ → ℕ` such that
`c (g ∘ v) = a` for every strictly increasing `v : Fin n → ℕ`. -/
theorem Set.exists_strictMono_tuple_color {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin n → ℕ) → α) :
    ∃ a : α, ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ v : Fin n → ℕ, StrictMono v → c (g ∘ v) = a := by
  obtain ⟨a, S, hS, hmono⟩ := exists_hyperfilter_family_tuple n c
  let step : Finset ℕ → ℕ := ramseyChooseNext hS
  exact ⟨a, ramseyStepSeq step,
    strictMono_ramseyStepSeq (fun B _ hx ↦ lt_ramseyChooseNext hS B hx),
    hmono (ramseyStepSeq step) (ramseySeqFinset step) (fun _ ↦ ramseyChooseNext_mem hS _)
      (fun _ _ h ↦ ramseyStepSeq_mem_ramseySeqFinset step h)⟩

/-- **Infinite Ramsey's Theorem (`Finset` Form on `ℕ`)**: for any finite color type `α` and any
coloring `c : {s : Finset ℕ // s.card = n} → α`, there exists strictly increasing `g : ℕ → ℕ` whose
range `Set.range g` is `c`-monochromatic. -/
theorem Set.exists_strictMono_isMonochromatic_range {α : Type*} [Finite α] {n : ℕ}
    (c : {s : Finset ℕ // s.card = n} → α) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ Set.IsMonochromatic n c (Set.range g) := by
  let a₀ : α := c ⟨Finset.range n, Finset.card_range n⟩
  let c_tuple : (Fin n → ℕ) → α := fun u ↦
    if hu : StrictMono u then
      c ⟨Finset.univ.map ⟨u, hu.injective⟩,
        by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
    else a₀
  obtain ⟨a, g, hg, hmono⟩ := Set.exists_strictMono_tuple_color c_tuple
  refine ⟨g, hg, a, fun s hs ↦ ?_⟩
  let u : Fin n ↪o ℕ := s.val.orderEmbOfFin s.property
  choose v hv using fun j : Fin n ↦ hs (Finset.orderEmbOfFin_mem s.val s.property j)
  have hgv : g ∘ v = u := funext hv
  have hv_mono : StrictMono v :=
    fun i j hij ↦ hg.lt_iff_lt.mp (by rw [hv i, hv j]; exact u.strictMono hij)
  have h_eq : c_tuple (g ∘ v) = a := hmono v hv_mono
  rw [hgv] at h_eq
  have hu_strict : StrictMono (u : Fin n → ℕ) := u.strictMono
  have hc_tuple : c_tuple u = c s := by
    simp only [c_tuple, hu_strict, ↓reduceDIte]
    exact congrArg c (Subtype.ext (Finset.map_orderEmbOfFin_univ s.val s.property))
  exact hc_tuple ▸ h_eq

/-- **Infinite Ramsey Cardinal Partition Relation (`ℵ₀ → (ℵ₀)^n_k`)**: for all `n, k : ℕ`,
`Cardinal.PartitionArrow ℵ₀ ℵ₀ n k` holds in every universe `u`. -/
theorem Cardinal.partitionArrow_aleph0.{u} (n k : ℕ) :
    Cardinal.PartitionArrow.{u} ℵ₀ ℵ₀ n k := by
  intro X hX c
  have h_eq : #X = #(ULift.{u} ℕ) := by
    rw [hX, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  let e : ℕ ≃ X := Equiv.ulift.symm.trans (Cardinal.eq.mp h_eq).some.symm
  let cℕ : {s : Finset ℕ // s.card = n} → Fin k := fun s ↦
    c ⟨s.val.map e.toEmbedding, by rw [Finset.card_map, s.property]⟩
  obtain ⟨g, hg, hmono⟩ := Set.exists_strictMono_isMonochromatic_range cℕ
  refine ⟨e.toEmbedding '' Set.range g, ?_, hmono.image_embedding e.toEmbedding⟩
  have hrange :
      e.toEmbedding '' Set.range g = Set.range (fun m : ULift.{u} ℕ ↦ e (g m.down)) := by
    ext x
    simp only [mem_image, mem_range, Equiv.coe_toEmbedding, ULift.exists]
    exact ⟨fun ⟨_, ⟨m, rfl⟩, hx⟩ ↦ ⟨m, hx⟩, fun ⟨m, hx⟩ ↦ ⟨g m, ⟨m, rfl⟩, hx⟩⟩
  rw [hrange, Cardinal.mk_range_eq _ fun _ _ h ↦ ULift.ext (hg.injective (e.injective h)),
    ← h_eq, hX]

end InfiniteRamsey

namespace Set

section HajnalSetMapping

open Cardinal Order Ordinal

universe u

private lemma card_Iic_lt_of_isRegularCardinalOrder {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) (a : α) : #(Iic a) < #α := by
  rw [← Iio_union_right]
  refine (mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt hreg.aleph0_le (mk_Iio_lt a ord_cardinalMk) ?_)
  rw [mk_singleton]; exact one_lt_aleph0.trans_le hreg.aleph0_le

private lemma exists_notMem_unaryForbidden {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) {h : α → Set α}
    (hhcard : ∀ x : α, #(h x) < #α) (x : α) (recVal : Iio x → α) :
    ∃ z : α, z ∉ ⋃ y : Iio x, Iic (recVal y) ∪ h (recVal y) := by
  have hlt : #(⋃ y : Iio x, Iic (recVal y) ∪ h (recVal y)) < #α := by
    rw [card_iUnion_lt_iff_forall_of_isRegular hreg (mk_Iio_lt x ord_cardinalMk)]
    exact fun y ↦ (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hreg.aleph0_le
      (card_Iic_lt_of_isRegularCardinalOrder hreg (recVal y)) (hhcard (recVal y)))
  by_contra! hall
  rw [eq_univ_of_forall hall, mk_univ] at hlt; exact lt_irrefl _ hlt

private noncomputable def unaryForwardFreeSeq {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) (h : α → Set α)
    (hhcard : ∀ x : α, #(h x) < #α) : α → α :=
  WellFoundedLT.fix fun x recVal ↦
    (exists_notMem_unaryForbidden hreg hhcard x fun y ↦ recVal y.val y.property).choose

private lemma unaryForwardFreeSeq_notMem {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) (h : α → Set α)
    (hhcard : ∀ x : α, #(h x) < #α) (x : α) :
    unaryForwardFreeSeq hreg h hhcard x ∉
      ⋃ y : Iio x,
        Iic (unaryForwardFreeSeq hreg h hhcard y.val) ∪
          h (unaryForwardFreeSeq hreg h hhcard y.val) := by
  unfold unaryForwardFreeSeq; rw [WellFoundedLT.fix_eq]
  exact (exists_notMem_unaryForbidden hreg hhcard x _).choose_spec

private lemma exists_strictMono_forward_free_unary {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) {h : α → Set α}
    (hhcard : ∀ x : α, #(h x) < #α) :
    ∃ g : α → α, StrictMono g ∧ ∀ ⦃x y : α⦄, x < y → g y ∉ h (g x) := by
  let g := unaryForwardFreeSeq hreg h hhcard
  refine ⟨g, fun x y hxy ↦ ?_, fun x y hxy hmem ↦
    unaryForwardFreeSeq_notMem hreg h hhcard y (mem_iUnion.mpr ⟨⟨x, hxy⟩, Or.inr hmem⟩)⟩
  by_contra! hle
  exact unaryForwardFreeSeq_notMem hreg h hhcard y (mem_iUnion.mpr ⟨⟨x, hxy⟩, Or.inl hle⟩)

private lemma isCofinal_of_card_le {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) {S : Set α} (hS : #α ≤ #S) :
    IsCofinal S := by
  by_contra hncof
  unfold IsCofinal at hncof; push Not at hncof; obtain ⟨b, hb⟩ := hncof
  exact not_lt_of_ge (hS.trans (mk_le_mk_of_subset fun x hx ↦ (hb x hx).le))
    (card_Iic_lt_of_isRegularCardinalOrder hreg b)

private lemma exists_isPairwiseFreeFor_of_subset_Iio_of_le_nat {α : Type u} [LinearOrder α]
    [WellFoundedLT α] [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) :
    ∀ (m : ℕ) {h : α → Set α}, (∀ x : α, h x ⊆ Iio x) →
      (∀ x : α, #(h x) ≤ (m : Cardinal.{u})) → ∃ Y : Set α, #Y = #α ∧ IsPairwiseFreeFor h Y
  | 0, h, _, hcard => by
    refine ⟨univ, mk_univ, fun x _ y _ _ hmem ↦ ?_⟩
    have hzero : #(h x) = 0 := nonpos_iff_eq_zero.mp (by simpa using hcard x)
    exact (mk_eq_zero_iff.mp hzero).elim ⟨y, hmem⟩
  | m + 1, h, hsub, hcard => by
    let h_dual : α → Set α := fun a ↦ {x : α | a ∈ h x}
    by_cases hsmall : ∀ a : α, #(h_dual a) < #α
    · obtain ⟨g, hstrict, hfwd⟩ := exists_strictMono_forward_free_unary hreg hsmall
      refine ⟨range g, mk_range_eq g hstrict.injective, ?_⟩
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne hmem
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact not_lt_of_ge (hstrict hlt).le (hsub (g x) hmem)
      · exact hne rfl
      · exact hfwd hgt hmem
    · push Not at hsmall
      obtain ⟨a, ha⟩ := hsmall
      let e : α ≃o h_dual a := Order.enum (h_dual a) (isCofinal_of_card_le hreg ha)
      let h' : α → Set α := fun x ↦ {y : α | (e y).val ∈ h (e x).val}
      have ha_notMem : a ∉ h_dual a := fun haa ↦ lt_irrefl a (hsub a haa)
      have hcard' : ∀ x : α, #(h' x) ≤ (m : Cardinal.{u}) := fun x ↦ by
        let φ : Option (h' x) → h (e x).val :=
          fun o ↦ o.elim ⟨a, (e x).property⟩ fun y ↦ ⟨(e y.val).val, y.property⟩
        have hφ_inj : Injective φ := by
          rintro (_ | y₁) (_ | y₂) heq
          · rfl
          · have hmem : (e y₂.val).val ∈ h_dual a := (e y₂.val).property
            rw [← Subtype.mk.inj heq] at hmem; exact False.elim (ha_notMem hmem)
          · have hmem : (e y₁.val).val ∈ h_dual a := (e y₁.val).property
            rw [Subtype.mk.inj heq] at hmem; exact False.elim (ha_notMem hmem)
          · exact congrArg some (Subtype.ext (e.injective (Subtype.ext (Subtype.mk.inj heq))))
        have hle : #(h' x) + 1 ≤ ((m + 1 : ℕ) : Cardinal.{u}) :=
          mk_option (α := h' x) ▸ (mk_le_of_injective hφ_inj).trans (hcard (e x).val)
        obtain ⟨k, hkx⟩ := lt_aleph0.mp ((le_self_add.trans hle).trans_lt natCast_lt_aleph0)
        rw [hkx] at hle ⊢
        have hkm : ((k + 1 : ℕ) : Cardinal.{u}) ≤ ((m + 1 : ℕ) : Cardinal.{u}) := by
          simpa [Nat.cast_add] using hle
        exact Nat.cast_le.mpr (Nat.le_of_succ_le_succ (Nat.cast_le.mp hkm))
      obtain ⟨Y₀, hY₀card, hY₀free⟩ := exists_isPairwiseFreeFor_of_subset_Iio_of_le_nat hreg m
        (fun x y hy ↦ e.lt_iff_lt.mp (hsub (e x).val hy)) hcard'
      let emb : α → α := fun x ↦ (e x).val
      refine ⟨emb '' Y₀, (mk_image_eq fun _ _ hxy ↦ e.injective (Subtype.ext hxy)).trans hY₀card,
        ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hmem
      exact hY₀free hx hy (fun hxy ↦ hne (congrArg emb hxy)) hmem

private lemma isStationary_cof_Iio_eq {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] {θ : Cardinal.{u}} (hθ : θ.IsRegular) (hθlt : θ < #α) :
    IsStationary {x : α | Order.cof (Iio x) = θ} := fun C hC ↦ by
  obtain ⟨x₀, hx₀⟩ :=
    typein_surj (α := α) (· < ·) (ord_cardinalMk (α := α) ▸ ord_lt_ord.mpr hθlt)
  let f : α → α := Subtype.val ∘ Order.enum C hC.isCofinal
  have hf : IsNormal f := hC.isNormal_enum
  have hcof₀ : Order.cof (Iio x₀) = θ := by rw [Order.cof_Iio, hx₀, hθ.cof_ord]
  have hne : Nonempty (Iio x₀) := Order.cof_ne_zero_iff.mp (hcof₀.symm ▸ hθ.pos.ne')
  have h1lt : 1 < Order.cof (Iio x₀) := hcof₀.symm ▸ one_lt_aleph0.trans_le hθ.aleph0_le
  have : NoMaxOrder (Iio x₀) :=
    (noTopOrder_iff_noMaxOrder (Iio x₀)).mp ((Order.one_lt_cof_iff (α := Iio x₀)).mp h1lt)
  have hlub : IsLUB (Iio x₀) x₀ :=
    ⟨fun y hy ↦ hy.le, fun u hu ↦ le_of_not_gt fun hux ↦
      let ⟨⟨y, hy⟩, hvy⟩ := exists_gt (⟨u, hux⟩ : Iio x₀)
      not_lt_of_ge (hu hy) hvy⟩
  have hflub : IsLUB (f '' Iio x₀) (f x₀) :=
      hf.leftOrdContinuous ⟨hne.some.val, hne.some.property⟩ hlub
  have hmap : StrictMono (fun y : Iio x₀ ↦ (⟨f y.val, hf.strictMono y.property⟩ : Iio (f x₀))) :=
    fun _ _ hab ↦ hf.strictMono hab
  have hcof :
      IsCofinal (range fun y : Iio x₀ ↦ (⟨f y.val, hf.strictMono y.property⟩ : Iio (f x₀))) :=
    fun ⟨z, hz⟩ ↦
      let ⟨_, ⟨y, hy, rfl⟩, hzy, _⟩ := hflub.exists_between hz
      ⟨⟨f y, hf.strictMono hy⟩, ⟨⟨y, hy⟩, rfl⟩, hzy.le⟩
  exact ⟨f x₀, (Order.cof_congr_of_strictMono hmap hcof).symm.trans hcof₀,
    (Order.enum C hC.isCofinal x₀).property⟩

/-- **Lázár–Hajnal Unary Set Mapping Theorem (Pairwise-Free Form)**: if `κ` is regular, `μ < κ`,
`#E = κ`, and `#(h u) < μ` for every `u ∈ E`, then there exists `H ⊆ E` with `#H = κ` and
`Set.IsPairwiseFreeFor h H`. -/
theorem exists_isPairwiseFreeFor_of_isRegular {X : Type u} {E : Set X} {μ κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hμκ : μ < κ) (hE : #E = κ) {h : X → Set X}
    (hhcard : ∀ ⦃u : X⦄, u ∈ E → #(h u) < μ) :
    ∃ H ⊆ E, #H = κ ∧ IsPairwiseFreeFor h H := by
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt E
  have hregE : (#E).IsRegular := hE.symm ▸ hκ
  have : IsRegularCardinalOrder E := ⟨by rw [← hord, ← hregE.cof_ord, hord, cof_type]⟩
  let hE_map : E → Set E := fun u ↦ {v : E | v.val ∈ h u.val}
  have hhE_card : ∀ u : E, #(hE_map u) < μ := fun u ↦
    (mk_le_of_injective (f := fun v : hE_map u ↦ (⟨v.val.val, v.property⟩ : h u.val))
      fun _ _ hab ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj hab))).trans_lt (hhcard u.property)
  let c : E → μ.ord.ToType := fun u ↦ ToType.mk ⟨(#(hE_map u)).ord, ord_lt_ord.mpr (hhE_card u)⟩
  have hc_lt : #(μ.ord.ToType) < (#E).ord.cof := by
    rw [hregE.cof_ord, hE, mk_toType, card_ord]; exact hμκ
  obtain ⟨o₀, hfiber⟩ := infinite_pigeonhole c (hE.symm ▸ hκ.aleph0_le) hc_lt
  let ν : Cardinal.{u} := (ToType.toOrd o₀).val.card
  have hνμ : ν < μ := lt_ord.mp (ToType.toOrd o₀).property
  let e : E ≃o (c ⁻¹' {o₀}) := Order.enum (c ⁻¹' {o₀}) (isCofinal_of_card_le hregE hfiber.symm.le)
  let hS₀_map : E → Set E := fun x ↦ {y : E | (e y).val ∈ hE_map (e x).val}
  have hhS₀_card : ∀ x : E, #(hS₀_map x) ≤ ν := fun x ↦ by
    have hinj : Injective (fun y : hS₀_map x ↦ (⟨(e y.val).val, y.property⟩ : hE_map (e x).val)) :=
      fun _ _ hab ↦ Subtype.ext (e.injective (Subtype.ext (Subtype.mk.inj hab)))
    have hord_eq : (#(hE_map (e x).val)).ord = (ToType.toOrd o₀).val :=
      congrArg Subtype.val (ToType.mk.symm_apply_eq.mpr ((e x).property : c (e x).val =
          o₀).symm).symm
    have hcard_eq : #(hE_map (e x).val) = ν := by rw [← card_ord #(hE_map (e x).val), hord_eq]
    exact (mk_le_of_injective hinj).trans hcard_eq.le
  have hμltE : μ < #E := hE.symm ▸ hμκ
  obtain ⟨g, hstrict, hfwd⟩ :=
    exists_strictMono_forward_free_unary hregE fun x ↦ (hhS₀_card x).trans_lt (hνμ.trans hμltE)
  let h' : E → Set E := fun x ↦ {y : E | y < x ∧ g y ∈ hS₀_map (g x)}
  have hsub : ∀ x : E, h' x ⊆ Iio x := fun _ _ hy ↦ hy.1
  have hcard' : ∀ x : E, #(h' x) ≤ ν := fun x ↦
    (mk_le_of_injective (f := fun y : h' x ↦ (⟨g y.val, y.property.2⟩ : hS₀_map (g x)))
      fun _ _ hab ↦ Subtype.ext (hstrict.injective (congrArg Subtype.val hab))).trans
      (hhS₀_card (g x))
  have hY_exists : ∃ Y : Set E, #Y = #E ∧ IsPairwiseFreeFor h' Y := by
    rcases lt_or_ge ν ℵ₀ with hfin | hinf
    · obtain ⟨m, hm⟩ := lt_aleph0.mp hfin
      exact exists_isPairwiseFreeFor_of_subset_Iio_of_le_nat hregE m hsub fun x ↦ hm ▸ hcard' x
    · let θ := Order.succ ν
      have hθ : θ.IsRegular := isRegular_succ hinf
      have hθlt : θ < #E := (Order.succ_le_of_lt hνμ).trans_lt hμltE
      let S : Set E := {x : E | Order.cof (Iio x) = θ}
      have hS : IsStationary S := isStationary_cof_Iio_eq hθ hθlt
      choose b_reg hb_reg using (fun x : E ↦ if hx : x ∈ S then by
          have hc : #(h' x) < Order.cof (Iio x) :=
            (show Order.cof (Iio x) = θ from hx) ▸ Order.lt_succ_iff.mpr (hcard' x)
          have hncof : ¬ IsCofinal {y : Iio x | y.val ∈ h' x} := fun hcof ↦
            not_lt_of_ge ((Order.cof_le hcof).trans (mk_le_of_injective
              (f := fun z : {y : Iio x | y.val ∈ h' x} ↦ (⟨z.val.val, z.property⟩ : h' x))
              fun _ _ heq ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj heq)))) hc
          unfold IsCofinal at hncof; push Not at hncof; obtain ⟨⟨b, hbx⟩, hb⟩ := hncof
          exact ⟨b, fun _ ↦ ⟨hbx, fun z hz ↦ le_of_not_gt fun hbz ↦
            not_le_of_gt (hb ⟨z, hsub x hz⟩ hz) hbz.le⟩⟩
        else ⟨x, fun hcontra ↦ False.elim (hx hcontra)⟩ :
          ∀ x : E, ∃ b : E, x ∈ S → b < x ∧ h' x ⊆ Iic b)
      obtain ⟨a, ha⟩ := exists_isStationary_preimage_singleton
        (cof_eq_cardinalMk (α := E) ▸ (hθ.aleph0_le.trans_lt hθlt).ne') hS
        fun x hx ↦ (hb_reg x hx).1
      have : Nonempty E := mk_ne_zero_iff.mp hregE.pos.ne'
      have : NoMaxOrder E :=
        (noTopOrder_iff_noMaxOrder E).mp ((Order.one_lt_cof_iff (α := E)).mp
          (cof_eq_cardinalMk (α := E) ▸ one_lt_aleph0.trans_le hregE.aleph0_le))
      let Y : Set E := (S ∩ b_reg ⁻¹' {a}) ∩ Ioi a
      have hYcof : IsCofinal Y := fun x ↦ by
        obtain ⟨b, hb⟩ := exists_gt (max a x)
        obtain ⟨d, hds, hbd⟩ := ha (⟨fun t ht ⟨u, hu⟩ _ z hz ↦ le_trans (ht hu) (hz.1 hu),
          fun z ↦ ⟨max b z, le_max_left b z, le_max_right b z⟩⟩ : IsClub (Ici b))
        exact ⟨d, ⟨hds, (le_max_left a x).trans_lt (hb.trans_le hbd)⟩,
          (le_max_right a x).trans (hb.le.trans hbd)⟩
      refine ⟨Y, le_antisymm (mk_set_le Y) (cof_eq_cardinalMk (α := E) ▸ Order.cof_le hYcof),
        fun x hx y hy hne hmem ↦ ?_⟩
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact not_lt_of_ge hxy.le (hsub x hmem)
      · exact hne rfl
      · exact not_lt_of_ge (((hb_reg x hx.1.1).2 hmem).trans_eq hx.1.2) hy.2
  obtain ⟨Y, hYcard, hYfree⟩ := hY_exists
  let f_emb : E → X := fun x ↦ (e (g x)).val.val
  have hf_inj : Injective f_emb :=
    fun _ _ hab ↦ hstrict.injective (e.injective (Subtype.ext (Subtype.ext hab)))
  refine ⟨f_emb '' Y, fun _ ⟨x, _, hEq⟩ ↦ hEq ▸ (e (g x)).val.property,
    (mk_image_eq hf_inj).trans (hYcard.trans hE), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hmem
  have hxy : x ≠ y := fun h ↦ hne (congrArg f_emb h)
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hfwd hlt hmem
  · exact hxy rfl
  · exact hYfree hx hy hxy ⟨hgt, hmem⟩

/-- **Lázár–Hajnal Unary Set Mapping Theorem (Full-Free Form)**: if `κ` is regular, `μ < κ`,
`#E = κ`, `∀ u ∈ E, u ∉ h u`, and `∀ u ∈ E, #(h u) < μ`, then there exists `H ⊆ E` with `#H = κ`
and `Set.IsFreeFor h H`. -/
theorem exists_isFreeFor_of_isRegular {X : Type u} {E : Set X} {μ κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hμκ : μ < κ) (hE : #E = κ) {h : X → Set X}
    (hh : ∀ ⦃u : X⦄, u ∈ E → u ∉ h u) (hhcard : ∀ ⦃u : X⦄, u ∈ E → #(h u) < μ) :
    ∃ H ⊆ E, #H = κ ∧ IsFreeFor h H := by
  obtain ⟨H, hHE, hHcard, hHpw⟩ := exists_isPairwiseFreeFor_of_isRegular hκ hμκ hE hhcard
  exact ⟨H, hHE, hHcard, hHpw.isFreeFor fun _ hu ↦ hh (hHE hu)⟩

/-- **Lázár–Hajnal Successor Cardinal Corollary (Pairwise-Free Form)**: if `ℵ₀ ≤ μ`,
`Order.succ μ ≤ #E`, and `∀ u ∈ E, #(h u) < μ`, then there exists `H ⊆ E` with `#H = Order.succ μ`
and `Set.IsPairwiseFreeFor h H`. -/
theorem exists_isPairwiseFreeFor_succ {X : Type u} {E : Set X} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hE : Order.succ μ ≤ #E) {h : X → Set X}
    (hhcard : ∀ ⦃u : X⦄, u ∈ E → #(h u) < μ) :
    ∃ H ⊆ E, #H = Order.succ μ ∧ IsPairwiseFreeFor h H := by
  obtain ⟨E₀, hE₀E, hE₀card⟩ := le_mk_iff_exists_subset.mp hE
  obtain ⟨H, hHE₀, hHcard, hHfree⟩ := exists_isPairwiseFreeFor_of_isRegular
    (isRegular_succ hμ) (Order.lt_succ μ) hE₀card fun _ hu ↦ hhcard (hE₀E hu)
  exact ⟨H, hHE₀.trans hE₀E, hHcard, hHfree⟩

/-- **Lázár–Hajnal Successor Cardinal Corollary (Full-Free Form)**: if `ℵ₀ ≤ μ`,
`Order.succ μ ≤ #E`, `∀ u ∈ E, u ∉ h u`, and `∀ u ∈ E, #(h u) < μ`, then there exists `H ⊆ E` with
`#H = Order.succ μ` and `Set.IsFreeFor h H`. -/
theorem exists_isFreeFor_succ {X : Type u} {E : Set X} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hE : Order.succ μ ≤ #E) {h : X → Set X}
    (hh : ∀ ⦃u : X⦄, u ∈ E → u ∉ h u) (hhcard : ∀ ⦃u : X⦄, u ∈ E → #(h u) < μ) :
    ∃ H ⊆ E, #H = Order.succ μ ∧ IsFreeFor h H := by
  obtain ⟨H, hHE, hHcard, hHpw⟩ := exists_isPairwiseFreeFor_succ hμ hE hhcard
  exact ⟨H, hHE, hHcard, hHpw.isFreeFor fun _ hu ↦ hh (hHE hu)⟩

end HajnalSetMapping

end Set

end
