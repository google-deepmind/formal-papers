/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Subset-Restricted Partitions, Fixed-Length Bounds, and Extremal Asymptotics

This module develops subset-restricted partition counts (`Nat.Partition.restrictedCount`),
fixed-length partition counts (`Nat.Partition.exactPartsCount`), initial-segment extremality, and
quantitative Szekeres and Dixmier–Nicolas logarithmic asymptotics:

* **Subset-restricted counts (`restrictedCount`)**: basic evaluations, subset and additive-shift
  monotonicity, disjoint convolution $p_{A \cup B}(n) = \sum_{j=0}^{n} p_A(j) p_B(n - j)$, and
  polynomial upper bounds $(n + 1)^{|A \setminus \{0\}|}$ and $(n + 1)^{\lfloor n / L \rfloor}$.
* **Fixed-length counts (`exactPartsCount`) and Ferrers conjugation**: stars-and-bars counts for
  weak/positive compositions, $\binom{n - 1}{k - 1} \le k!\, p_k(n) \le
  \binom{n + \binom{k}{2} - 1}{k - 1}$, $p_{\{1, \dots, k\}}(n) = p_k(n + k)$, and part shifts.
* **Initial-segment extremality and asymptotics**: initial segments maximize $p_A(n)$ for fixed
  $|A \setminus \{0\}|$, yielding uniform Szekeres and Dixmier–Nicolas $\sqrt{n}$-scale bounds.

## Main declarations

* `Nat.Partition.restrictedCount`, `Nat.Partition.restrictedCount_eq_card_restricted`,
  `Nat.Partition.restrictedCount_union_eq_sum`, `Nat.Partition.restrictedCount_insert_one_eq_sum`,
  `Nat.Partition.restrictedCount_le_pow_ncard`, `Nat.Partition.restrictedCount_le_pow_div`.
* `Nat.Partition.exactPartsCount`, `Nat.Partition.ncard_weakCompositions_fin`,
  `Nat.Partition.ncard_posCompositions_fin`,
  `Nat.Partition.choose_le_factorial_mul_exactPartsCount`,
  `Nat.Partition.factorial_mul_exactPartsCount_le_choose`,
  `Nat.Partition.restrictedCount_Icc_one_eq_card_parts_le`,
  `Nat.Partition.restrictedCount_Icc_one_eq_exactPartsCount`,
  `Nat.Partition.exactPartsCount_sub_le_restrictedCount_Icc`.
* `Nat.Partition.restrictedCount_le_restrictedCount_Icc_ncard`,
  `Nat.Partition.restrictedCount_finset_le_Icc`,
  `Nat.Partition.restrictedCount_le_restrictedCount_Icc_inter`.
* `Nat.Partition.exists_log_restrictedCount_Icc_sqrt_bounds_uniform`,
  `Nat.Partition.exists_log_restrictedCount_Icc_sqrt_bounds`,
  `Nat.Partition.exists_log_restrictedCount_Icc_ceil_sqrt_le`,
  `Nat.Partition.exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul_uniform`,
  `Nat.Partition.exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul`,
  `Nat.Partition.restricted_nonvacuity_witness`.

## References

* Asaf Cohen Antonir, Asaf Shapira, *Exact Limit Theorems for Restricted Integer Partitions*,
  arXiv:2104.02692 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Nat

namespace Nat.Partition

/-! ### Subset-restricted partition counts -/

/-- The `A`-restricted partition count $p_A(n)$: the number of integer partitions of `n` whose
parts all belong to `A`. -/
noncomputable def restrictedCount (A : Set ℕ) (n : ℕ) : ℕ :=
  {p : Nat.Partition n | ∀ a ∈ p.parts, a ∈ A}.ncard

/-- Definitional unfolding of `Nat.Partition.restrictedCount`. -/
theorem restrictedCount_def (A : Set ℕ) (n : ℕ) :
    restrictedCount A n = {p : Nat.Partition n | ∀ a ∈ p.parts, a ∈ A}.ncard := rfl

/-- For a decidable membership predicate `(· ∈ A)`, `restrictedCount A n` agrees with the
cardinality of `Nat.Partition.restricted n (· ∈ A)`. -/
theorem restrictedCount_eq_card_restricted (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    restrictedCount A n = Fintype.card (Nat.Partition.restricted n (· ∈ A)) := by
  rw [restrictedCount_def, Fintype.card_coe]
  have hEq : {p : Nat.Partition n | ∀ a ∈ p.parts, a ∈ A} =
      (Nat.Partition.restricted n (· ∈ A) : Set (Nat.Partition n)) := by
    ext p; simp [Nat.Partition.restricted]
  rw [hEq, Set.ncard_coe_finset]

private lemma restrictedCount_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    restrictedCount A n =
      (Finset.univ.filter fun p : Nat.Partition n ↦ ∀ a ∈ p.parts, a ∈ A).card := by
  rw [restrictedCount_eq_card_restricted, Fintype.card_coe]; rfl

/-- The empty partition is the unique partition of `0`, so $p_A(0) = 1$ for every $A \subseteq
\mathbb{N}$. -/
@[simp, grind =]
theorem restrictedCount_zero (A : Set ℕ) : restrictedCount A 0 = 1 := by
  have hEq : {p : Nat.Partition 0 | ∀ a ∈ p.parts, a ∈ A} = Set.univ := by ext p; simp
  rw [restrictedCount_def, hEq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_unique]

/-- With no allowed parts, $p_\emptyset(n)$ is `1` at `n = 0` and `0` for `n ≠ 0`. -/
@[simp, grind =]
theorem restrictedCount_empty (n : ℕ) :
    restrictedCount ∅ n = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]
    rw [restrictedCount_def, Set.ncard_eq_zero]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hp
    have hne : p.parts ≠ 0 := fun h0 ↦ hn (by simpa [h0] using p.parts_sum.symm)
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact hp a ha

/-- Allowing all natural numbers recovers the unrestricted partition count $p(n)$. -/
@[simp, grind =]
theorem restrictedCount_univ (n : ℕ) :
    restrictedCount Set.univ n = Fintype.card (Nat.Partition n) := by
  have hEq : {p : Nat.Partition n | ∀ a ∈ p.parts, a ∈ (Set.univ : Set ℕ)} = Set.univ := by
    ext p; simp
  rw [restrictedCount_def, hEq, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Removing `0` from the allowed-part set does not change `restrictedCount` since partition parts
are strictly positive. -/
@[simp, grind =]
theorem restrictedCount_diff_zero (A : Set ℕ) (n : ℕ) :
    restrictedCount (A \ {0}) n = restrictedCount A n := by
  rw [restrictedCount_def, restrictedCount_def]
  congr 1; ext p; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun h a ha ↦ (h a ha).1, fun h a ha ↦ ⟨h a ha, (p.parts_pos ha).ne'⟩⟩

/-- For any positive integer `a`, $p_{\{a\}}(n)$ equals `1` if `a ∣ n` and `0` otherwise. -/
theorem restrictedCount_singleton {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    restrictedCount {a} n = if a ∣ n then 1 else 0 := by
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    let p₀ : Nat.Partition (a * q) :=
      ⟨Multiset.replicate q a, fun hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; omega, by
        rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]⟩
    have hEq : {p : Nat.Partition (a * q) | ∀ x ∈ p.parts, x ∈ ({a} : Set ℕ)} = {p₀} := by
      ext p; simp only [Set.mem_singleton_iff]
      refine ⟨fun hp ↦ ?_, ?_⟩
      · have hrep : p.parts = Multiset.replicate p.parts.card a :=
          Multiset.eq_replicate_card.mpr fun x hx ↦ hp x hx
        have hs := p.parts_sum
        rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hs
        have hcard : p.parts.card = q := Nat.eq_of_mul_eq_mul_right ha (by linarith)
        exact Nat.Partition.ext (hrep.trans (by rw [hcard]))
      · rintro rfl x hx; exact Multiset.eq_of_mem_replicate hx
    rw [restrictedCount_def, hEq, Set.ncard_singleton]
  · rw [restrictedCount_def, Set.ncard_eq_zero]
    ext p; simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]; intro hp
    have hrep : p.parts = Multiset.replicate p.parts.card a :=
      Multiset.eq_replicate_card.mpr fun x hx ↦ hp x hx
    have hs := p.parts_sum
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hs
    exact hdvd ⟨p.parts.card, hs.symm⟩

/-- Every natural number has a unique partition into parts equal to `1`, so $p_{\{1\}}(n) = 1$. -/
@[simp, grind =]
theorem restrictedCount_singleton_one (n : ℕ) : restrictedCount {1} n = 1 := by
  simpa using restrictedCount_singleton le_rfl n

/-- Positivity characterization: $0 < p_A(n)$ if and only if `n` admits a partition with all parts
in `A`. -/
theorem restrictedCount_pos_iff {A : Set ℕ} {n : ℕ} :
    0 < restrictedCount A n ↔ ∃ p : Nat.Partition n, ∀ a ∈ p.parts, a ∈ A := by
  rw [restrictedCount_def, Set.ncard_pos (Set.toFinite _)]; rfl

/-- Equivalent `1 ≤` form of positivity for `restrictedCount A n`. -/
theorem one_le_restrictedCount_iff {A : Set ℕ} {n : ℕ} :
    1 ≤ restrictedCount A n ↔ ∃ p : Nat.Partition n, ∀ a ∈ p.parts, a ∈ A :=
  Nat.one_le_iff_ne_zero.trans <| Nat.pos_iff_ne_zero.symm.trans restrictedCount_pos_iff

/-- Subset monotonicity of `restrictedCount` on `{1, ..., n}`: if
$A \cap \{1, \dots, n\} \subseteq B \cap \{1, \dots, n\}$, then $p_A(n) \le p_B(n)$. -/
theorem restrictedCount_mono_Icc {A B : Set ℕ} {n : ℕ}
    (hAB : A ∩ Set.Icc 1 n ⊆ B ∩ Set.Icc 1 n) :
    restrictedCount A n ≤ restrictedCount B n := by
  rw [restrictedCount_def, restrictedCount_def]
  exact Set.ncard_le_ncard
    (fun p hp a ha ↦ (hAB ⟨hp a ha, p.parts_pos ha, p.le_of_mem_parts ha⟩).1) (Set.toFinite _)

/-- Monotonicity of `restrictedCount` with respect to the allowed-part set `A ⊆ B`. -/
theorem restrictedCount_mono {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    restrictedCount A n ≤ restrictedCount B n :=
  restrictedCount_mono_Icc (Set.inter_subset_inter_left _ hAB)

/-- Intersecting `A` with `{1, ..., n}` leaves $p_A(n)$ unchanged because every part of a partition
of `n` lies in `{1, ..., n}`. -/
theorem restrictedCount_inter_Icc (A : Set ℕ) (n : ℕ) :
    restrictedCount (A ∩ Set.Icc 1 n) n = restrictedCount A n :=
  le_antisymm (restrictedCount_mono Set.inter_subset_left n) (restrictedCount_mono_Icc (by simp))

/-- Every restricted partition count of `n` is bounded above by the total partition count $p(n)$. -/
theorem restrictedCount_le_card_partition (A : Set ℕ) (n : ℕ) :
    restrictedCount A n ≤ Fintype.card (Nat.Partition n) := by
  rw [← restrictedCount_univ]; exact restrictedCount_mono (Set.subset_univ A) n

/-- Additive shift monotonicity: if $p_A(r) \ge 1$, adjoining a fixed `A`-partition of `r` gives
$p_A(m) \le p_A(m + r)$ for every $m \in \mathbb{N}$. -/
theorem restrictedCount_le_add_of_pos {A : Set ℕ} {r : ℕ} (hr : 1 ≤ restrictedCount A r) (m : ℕ) :
    restrictedCount A m ≤ restrictedCount A (m + r) := by
  obtain ⟨q, hq⟩ := one_le_restrictedCount_iff.mp hr
  let f : Nat.Partition m → Nat.Partition (m + r) := fun p ↦
    ⟨p.parts + q.parts, fun ha ↦ (Multiset.mem_add.mp ha).elim p.parts_pos q.parts_pos, by
      rw [Multiset.sum_add, p.parts_sum, q.parts_sum]⟩
  have hinj : Function.Injective f := fun p₁ p₂ h ↦
    Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts h))
  rw [restrictedCount_def, restrictedCount_def, ← Set.ncard_image_of_injective _ hinj]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨p, hp, rfl⟩ a ha; exact (Multiset.mem_add.mp ha).elim (hp a) (hq a)

/-- Disjoint convolution identity: if $A \setminus \{0\}$ and $B \setminus \{0\}$ are disjoint,
then $p_{A \cup B}(n) = \sum_{j = 0}^{n} p_A(j)\, p_B(n - j)$. -/
theorem restrictedCount_union_eq_sum {A B : Set ℕ} (hAB : Disjoint (A \ {0}) (B \ {0})) (n : ℕ) :
    restrictedCount (A ∪ B) n =
      ∑ j ∈ Finset.range (n + 1), restrictedCount A j * restrictedCount B (n - j) := by
  classical
  simp_rw [restrictedCount_eq_card_filter]
  let SA : ∀ j, Finset (Nat.Partition j) := fun j ↦ Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, a ∈ A
  let SB : ∀ k, Finset (Nat.Partition k) := fun k ↦ Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, a ∈ B
  let SAB : Finset (Nat.Partition n) := Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, a ∈ A ∪ B
  have hsum : (∑ j ∈ Finset.range (n + 1), (SA j).card * (SB (n - j)).card) =
      ((Finset.range (n + 1)).sigma fun j ↦ SA j ×ˢ SB (n - j)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.card_product (SA j) (SB (n - j))).symm
  rw [hsum]
  change SAB.card = ((Finset.range (n + 1)).sigma fun j ↦ SA j ×ˢ SB (n - j)).card
  symm
  refine Finset.card_bij
    (fun x hx ↦ ⟨x.2.1.parts + x.2.2.parts,
      fun ha ↦ (Multiset.mem_add.mp ha).elim x.2.1.parts_pos x.2.2.parts_pos, by
        have hj : x.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1)
        rw [Multiset.sum_add, x.2.1.parts_sum, x.2.2.parts_sum]; omega⟩)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_) (fun p hp ↦ ?_)
  · rcases Finset.mem_sigma.mp hx with ⟨_, hxprod⟩
    rcases Finset.mem_product.mp hxprod with ⟨hxA, hxB⟩
    rw [Finset.mem_filter] at hxA hxB ⊢
    exact ⟨Finset.mem_univ _, fun a ha ↦
      (Multiset.mem_add.mp ha).elim (fun h ↦ Or.inl (hxA.2 a h)) (fun h ↦ Or.inr (hxB.2 a h))⟩
  · rcases Finset.mem_sigma.mp hx₁ with ⟨_, hxprod₁⟩
    rcases Finset.mem_product.mp hxprod₁ with ⟨hxA₁, hxB₁⟩
    rcases Finset.mem_sigma.mp hx₂ with ⟨_, hxprod₂⟩
    rcases Finset.mem_product.mp hxprod₂ with ⟨hxA₂, hxB₂⟩
    rw [Finset.mem_filter] at hxA₁ hxB₁ hxA₂ hxB₂
    have hparts := congrArg Nat.Partition.parts hEq
    have hfiltA₁ := Multiset.filter_eq_self.mpr hxA₁.2
    have hfiltA₂ := Multiset.filter_eq_self.mpr hxA₂.2
    have hfiltB₁ : x₁.2.2.parts.filter (· ∈ A) = 0 :=
      Multiset.filter_eq_nil.mpr fun b hb hbA ↦
        Set.disjoint_left.mp hAB ⟨hbA, (x₁.2.2.parts_pos hb).ne'⟩
          ⟨hxB₁.2 b hb, (x₁.2.2.parts_pos hb).ne'⟩
    have hfiltB₂ : x₂.2.2.parts.filter (· ∈ A) = 0 :=
      Multiset.filter_eq_nil.mpr fun b hb hbA ↦
        Set.disjoint_left.mp hAB ⟨hbA, (x₂.2.2.parts_pos hb).ne'⟩
          ⟨hxB₂.2 b hb, (x₂.2.2.parts_pos hb).ne'⟩
    have hpA : x₁.2.1.parts = x₂.2.1.parts := by
      simpa [Multiset.filter_add, hfiltA₁, hfiltA₂, hfiltB₁, hfiltB₂] using
        congrArg (Multiset.filter (· ∈ A)) hparts
    have hj : x₁.1 = x₂.1 := by rw [← x₁.2.1.parts_sum, ← x₂.2.1.parts_sum, hpA]
    rcases x₁ with ⟨j₁, pA₁, pB₁⟩; rcases x₂ with ⟨j₂, pA₂, pB₂⟩
    dsimp only at hj hpA hparts; subst hj
    have hpA_eq : pA₁ = pA₂ := Nat.Partition.ext hpA; subst hpA_eq
    have hpB_eq : pB₁ = pB₂ := Nat.Partition.ext (add_left_cancel hparts); subst hpB_eq; rfl
  · rw [Finset.mem_filter] at hp
    let mA := p.parts.filter (· ∈ A)
    let mB := p.parts.filter (· ∉ A)
    have hdecomp : mA + mB = p.parts := Multiset.filter_add_not (· ∈ A) p.parts
    have hsumAB : mA.sum + mB.sum = n := by rw [← Multiset.sum_add, hdecomp, p.parts_sum]
    let pA : Nat.Partition mA.sum := ⟨mA, fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha), rfl⟩
    let pB : Nat.Partition (n - mA.sum) :=
      ⟨mB, fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha), by omega⟩
    refine ⟨⟨mA.sum, (pA, pB)⟩, ?_, Nat.Partition.ext hdecomp⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      Finset.mem_filter]
    dsimp only
    refine ⟨by omega, ⟨Finset.mem_univ _, fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩,
      ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩⟩
    rcases Multiset.mem_filter.mp ha with ⟨hap, haNotA⟩
    exact (hp.2 a hap).resolve_left haNotA

/-- Single-term lower bound from disjoint convolution: if $A \setminus \{0\}$ and
$B \setminus \{0\}$ are disjoint and $j \le n$, then $p_A(j)\, p_B(n - j) \le p_{A \cup B}(n)$. -/
theorem mul_le_restrictedCount_union {A B : Set ℕ} (hAB : Disjoint (A \ {0}) (B \ {0}))
    {j n : ℕ} (hjn : j ≤ n) :
    restrictedCount A j * restrictedCount B (n - j) ≤ restrictedCount (A ∪ B) n := by
  rw [restrictedCount_union_eq_sum hAB n]
  exact Finset.single_le_sum (f := fun i ↦ restrictedCount A i * restrictedCount B (n - i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))

/-- Adjoining `1` to a set `A` with `1 ∉ A` sums the restricted partition counts:
$p_{A \cup \{1\}}(n) = \sum_{j = 0}^{n} p_A(j)$. -/
theorem restrictedCount_insert_one_eq_sum {A : Set ℕ} (h1 : 1 ∉ A) (n : ℕ) :
    restrictedCount (insert 1 A) n = ∑ j ∈ Finset.range (n + 1), restrictedCount A j := by
  have hdisj : Disjoint (A \ {0}) (({1} : Set ℕ) \ {0}) := by
    rw [Set.disjoint_left]; rintro x hxA ⟨hx1, _⟩
    rw [Set.mem_singleton_iff] at hx1; exact h1 (hx1 ▸ hxA.1)
  rw [Set.insert_eq, Set.union_comm, restrictedCount_union_eq_sum hdisj n]; simp

/-- Whenever `1` is among the allowed part sizes (`insert 1 A`), `restrictedCount (insert 1 A)` is
monotone in `n` for arbitrary $A \subseteq \mathbb{N}$. -/
theorem restrictedCount_insert_one_mono (A : Set ℕ) {m n : ℕ} (hmn : m ≤ n) :
    restrictedCount (insert 1 A) m ≤ restrictedCount (insert 1 A) n := by
  have h1 : 1 ≤ restrictedCount (insert 1 A) (n - m) := by
    calc 1 = restrictedCount {1} (n - m) := (restrictedCount_singleton_one (n - m)).symm
      _ ≤ restrictedCount (insert 1 A) (n - m) :=
        restrictedCount_mono (Set.singleton_subset_iff.mpr (Set.mem_insert 1 A)) (n - m)
  simpa [Nat.add_sub_of_le hmn] using restrictedCount_le_add_of_pos h1 m

/-- Polynomial upper bound in terms of $|A \setminus \{0\}|$: for every `A` with $A \setminus \{0\}$
finite, $p_A(n) \le (n + 1)^{|A \setminus \{0\}|}$. -/
theorem restrictedCount_le_pow_ncard {A : Set ℕ} (hA : (A \ {0}).Finite) (n : ℕ) :
    restrictedCount A n ≤ (n + 1) ^ (A \ {0}).ncard := by
  classical
  let S : Finset ℕ := hA.toFinset
  have hScard : S.card = (A \ {0}).ncard := (Set.ncard_eq_toFinset_card (A \ {0}) hA).symm
  let g : {p : Nat.Partition n // ∀ a ∈ p.parts, a ∈ A} → (S → Fin (n + 1)) := fun p a ↦
    ⟨p.val.parts.count a.val, by
      have ha_pos : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr (hA.mem_toFinset.mp a.property).2
      obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp
        (Multiset.le_count_iff_replicate_le.mp (le_refl (p.val.parts.count a.val)))
      have hs := p.val.parts_sum
      rw [hu, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
      have hc := Nat.le_mul_of_pos_right (p.val.parts.count a.val) ha_pos
      omega⟩
  have hinj : Function.Injective g := fun p₁ p₂ h ↦ by
    refine Subtype.ext (Nat.Partition.ext (Multiset.ext.mpr fun x ↦ ?_))
    by_cases hx : x ∈ S
    · exact congrArg Fin.val (congrFun h ⟨x, hx⟩)
    · have hxNot : x ∉ A \ {0} := fun hxA ↦ hx (hA.mem_toFinset.mpr hxA)
      have hc1 := Multiset.count_eq_zero.mpr fun hxp ↦ hxNot ⟨p₁.property x hxp,
          (p₁.val.parts_pos hxp).ne'⟩
      have hc2 := Multiset.count_eq_zero.mpr fun hxp ↦ hxNot ⟨p₂.property x hxp,
          (p₂.val.parts_pos hxp).ne'⟩
      rw [hc1, hc2]
  have hcard :
      restrictedCount A n = Fintype.card {p : Nat.Partition n // ∀ a ∈ p.parts, a ∈ A} := by
    rw [restrictedCount_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; rfl
  rw [hcard, ← hScard]
  exact (Fintype.card_le_of_injective g hinj).trans_eq (by simp)

/-- Polynomial upper bound for a finite allowed-part `Finset`: $p_S(n) \le (n + 1)^{|S|}$. -/
theorem restrictedCount_finset_le_pow (S : Finset ℕ) (n : ℕ) :
    restrictedCount (S : Set ℕ) n ≤ (n + 1) ^ S.card := by
  have hfin : ((S : Set ℕ) \ {0}).Finite := S.finite_toSet.sdiff
  have hle : ((S : Set ℕ) \ {0}).ncard ≤ S.card :=
    (Set.ncard_le_ncard Set.sdiff_subset S.finite_toSet).trans_eq (Set.ncard_coe_finset S)
  exact (restrictedCount_le_pow_ncard hfin n).trans (Nat.pow_le_pow_right (Nat.succ_pos n) hle)

private lemma conjugate_card_parts_le_iff {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    p.conjugate.parts.card ≤ k ↔ ∀ a ∈ p.parts, a ∈ Set.Icc 1 k := by
  have hcol : p.conjugate.parts.card = (YoungDiagram.ofPartition p).rowLen 0 := by
    rw [← YoungDiagram.colLen_zero_ofPartition p.conjugate, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.colLen_transpose]
  have hrow_iff : (YoungDiagram.ofPartition p).rowLen 0 ≤ k ↔
      (YoungDiagram.ofPartition p).colLen k = 0 := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen, not_lt,
      Nat.le_zero]
  rw [hcol, hrow_iff, YoungDiagram.colLen_ofPartition, Multiset.card_eq_zero,
    Multiset.filter_eq_nil]
  exact ⟨fun h a ha ↦ ⟨p.parts_pos ha, not_lt.mp (h a ha)⟩, fun h a ha ↦ not_lt.mpr (h a ha).2⟩

/-- Ferrers conjugation exchanges bounded part sizes and bounded part counts:
$p_{\{1, \dots, k\}}(n) = |\{\lambda \in \mathcal{P}(n) \mid |\mathrm{parts}(\lambda)| \le k\}|$. -/
theorem restrictedCount_Icc_one_eq_card_parts_le (k n : ℕ) :
    restrictedCount (Set.Icc 1 k) n =
      (Finset.univ.filter fun p : Nat.Partition n ↦ p.parts.card ≤ k).card := by
  classical
  rw [restrictedCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ p.conjugate) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ by simpa using congrArg Nat.Partition.conjugate h)
    (fun q hq ↦ ⟨q.conjugate, ?_, q.conjugate_conjugate⟩)
  · rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, (conjugate_card_parts_le_iff p k).mpr hp.2⟩
  · rw [Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← conjugate_card_parts_le_iff q.conjugate k, q.conjugate_conjugate]; exact hq.2

/-- Upper bound for partitions whose allowed positive parts are all at least `L ≥ 1`: every such
partition of `n` has at most `n / L` parts, so $p_A(n) \le (n + 1)^{\lfloor n / L \rfloor}$. -/
theorem restrictedCount_le_pow_div {A : Set ℕ} {L n : ℕ} (hL : 1 ≤ L)
    (hA : ∀ a ∈ A \ {0}, L ≤ a) :
    restrictedCount A n ≤ (n + 1) ^ (n / L) := by
  classical
  rw [restrictedCount_eq_card_filter]
  have hle_parts :
      (Finset.univ.filter fun p : Nat.Partition n ↦ ∀ a ∈ p.parts, a ∈ A).card ≤
        (Finset.univ.filter fun p : Nat.Partition n ↦ p.parts.card ≤ n / L).card := by
    refine Finset.card_le_card fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, (Nat.le_div_iff_mul_le hL).mpr ?_⟩
    simpa [p.parts_sum] using p.parts.card_nsmul_le_sum (a := L) fun a ha ↦
      hA a ⟨hp.2 a ha, (p.parts_pos ha).ne'⟩
  have hIcc : (Finset.Icc 1 (n / L) : Set ℕ) = Set.Icc 1 (n / L) := Finset.coe_Icc 1 (n / L)
  calc (Finset.univ.filter fun p : Nat.Partition n ↦ ∀ a ∈ p.parts, a ∈ A).card
      ≤ restrictedCount (Set.Icc 1 (n / L)) n := by
        rwa [restrictedCount_Icc_one_eq_card_parts_le]
    _ = restrictedCount (Finset.Icc 1 (n / L) : Set ℕ) n := by rw [hIcc]
    _ ≤ (n + 1) ^ (Finset.Icc 1 (n / L)).card := restrictedCount_finset_le_pow _ n
    _ = (n + 1) ^ (n / L) := by simp

/-! ### Fixed-length partition counts, compositions, and Ferrers conjugation -/

/-- The fixed-length partition count $p_k(n)$: the number of integer partitions of `n` consisting
of exactly `k` parts. -/
def exactPartsCount (k n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦ p.parts.card = k).card

/-- Definitional unfolding of `Nat.Partition.exactPartsCount`. -/
theorem exactPartsCount_def (k n : ℕ) :
    exactPartsCount k n = (Finset.univ.filter fun p : Nat.Partition n ↦ p.parts.card = k).card :=
  rfl

/-- A partition has `0` parts if and only if it partitions `0`. -/
@[simp, grind =]
theorem exactPartsCount_zero_left (n : ℕ) :
    exactPartsCount 0 n = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, exactPartsCount_def]
    have hEq : (Finset.univ.filter fun p : Nat.Partition 0 ↦ p.parts.card = 0) = Finset.univ := by
      ext p; simp
    rw [hEq, Finset.card_univ, Fintype.card_unique]
  · simp only [hn, ↓reduceIte, exactPartsCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ hcard
    exact hn (by simpa [Multiset.card_eq_zero.mp hcard] using p.parts_sum.symm)

/-- The unique partition of `0` has `0` parts, so $p_k(0)$ is `1` at `k = 0` and `0` otherwise. -/
@[simp, grind =]
theorem exactPartsCount_zero_right (k : ℕ) :
    exactPartsCount k 0 = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp only [hk, ↓reduceIte, exactPartsCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ hcard
    rw [partition_zero_parts p, Multiset.card_zero] at hcard; exact hk hcard.symm

/-- Every partition of `n` has at most `n` parts, so $p_k(n) = 0$ whenever $n < k$. -/
theorem exactPartsCount_eq_zero_of_lt {k n : ℕ} (h : n < k) : exactPartsCount k n = 0 := by
  rw [exactPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hcard; have := p.card_parts_le; omega

/-- Stars and bars for weak compositions: for $\ell \ge 1$ and $m \in \mathbb{N}$, the number of
tuples $x \in \mathbb{N}^\ell$ summing to `m` is $\binom{m + \ell - 1}{\ell - 1}$. -/
theorem ncard_weakCompositions_fin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℕ) :
    {x : Fin ℓ → ℕ | ∑ i, x i = m}.ncard = (m + ℓ - 1).choose (ℓ - 1) := by
  let e : Sym (Fin ℓ) m ≃ {x : Fin ℓ → ℕ // ∑ i, x i = m} :=
    { toFun := fun s ↦
        ⟨fun i ↦ s.val.count i, by
          calc ∑ i : Fin ℓ, s.val.count i
              = ∑ i ∈ s.val.toFinset, s.val.count i :=
                (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
                  Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hi)).symm
            _ = m := (Multiset.toFinset_sum_count_eq s.val).trans s.property⟩
      invFun := fun x ↦ ⟨∑ i : Fin ℓ, Multiset.replicate (x.val i) i, by
        rw [Multiset.card_sum]; simpa using x.property⟩
      left_inv := fun s ↦ by
        ext1; refine Multiset.ext.mpr fun i ↦ ?_
        change (∑ j : Fin ℓ, Multiset.replicate (s.val.count j) j).count i = s.val.count i
        rw [Multiset.count_sum']; simp [Multiset.count_replicate]
      right_inv := fun x ↦ by
        ext i; change (∑ j : Fin ℓ, Multiset.replicate (x.val j) j).count i = x.val i
        rw [Multiset.count_sum']; simp [Multiset.count_replicate] }
  have hcard : Nat.card {x : Fin ℓ → ℕ | ∑ i, x i = m} = Fintype.card (Sym (Fin ℓ) m) :=
    (Nat.card_congr e.symm).trans Nat.card_eq_fintype_card
  rw [← Nat.card_coe_set_eq, hcard, Sym.card_sym_eq_choose, Fintype.card_fin, add_comm ℓ m]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- Stars and bars for positive compositions: for $k \ge 1$ and $n \ge 1$, the number of positive
integer tuples $y \in \mathbb{N}_{\ge 1}^k$ summing to `n` is $\binom{n - 1}{k - 1}$. -/
theorem ncard_posCompositions_fin {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    {y : Fin k → ℕ | (∀ i, 1 ≤ y i) ∧ ∑ i, y i = n}.ncard = (n - 1).choose (k - 1) := by
  rcases lt_or_ge n k with hnk | hkn
  · have hempty : {y : Fin k → ℕ | (∀ i, 1 ≤ y i) ∧ ∑ i, y i = n} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨hy, hsum⟩
      have hge : k ≤ ∑ i : Fin k, y i := by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hy i
      omega
    rw [hempty, Set.ncard_empty, Nat.choose_eq_zero_of_lt (by omega)]
  · have hbij : Set.BijOn (fun x (i : Fin k) ↦ x i + 1)
        {x : Fin k → ℕ | ∑ i, x i = n - k} {y : Fin k → ℕ | (∀ i, 1 ≤ y i) ∧ ∑ i, y i = n} := by
      refine ⟨fun x hx ↦ ⟨fun _ ↦ Nat.le_add_left 1 _, ?_⟩,
        fun x₁ _ x₂ _ h ↦ funext fun i ↦ Nat.add_right_cancel (congrFun h i), fun y hy ↦ ?_⟩
      · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        have hx' : ∑ i, x i = n - k := hx; omega
      · refine ⟨fun i ↦ y i - 1, ?_, funext fun i ↦ Nat.sub_add_cancel (hy.1 i)⟩
        have hsum : (∑ i : Fin k, (y i - 1)) + k = ∑ i : Fin k, y i := by
          calc (∑ i : Fin k, (y i - 1)) + k = ∑ i : Fin k, (y i - 1 + 1) := by
                simp [Finset.sum_add_distrib]
            _ = ∑ i : Fin k, y i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hy.1 i)
        have hy2 : ∑ i, y i = n := hy.2
        change ∑ i, (y i - 1) = n - k; omega
    rw [← hbij.ncard_eq, ncard_weakCompositions_fin hk (n - k),
      show n - k + k - 1 = n - 1 by omega]

private def posCompFinset (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun y ↦ ∑ i, y i = n

private lemma coe_posCompFinset (k n : ℕ) :
    (posCompFinset k n : Set (Fin k → ℕ)) = {y : Fin k → ℕ | (∀ i, 1 ≤ y i) ∧ ∑ i, y i = n} := by
  ext y
  simp only [posCompFinset, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨hy, hsum⟩ ↦ ⟨fun i ↦ (hy i).1, hsum⟩, fun ⟨hy, hsum⟩ ↦ ⟨fun i ↦ ⟨hy i, ?_⟩, hsum⟩⟩
  rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma card_posCompFinset {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (posCompFinset k n).card = (n - 1).choose (k - 1) := by
  rw [← Set.ncard_coe_finset, coe_posCompFinset, ncard_posCompositions_fin hk hn]

private lemma exists_perm_of_ofFn_perm :
    ∀ {k : ℕ} {f g : Fin k → ℕ},
      List.Perm (List.ofFn f) (List.ofFn g) → ∃ σ : Equiv.Perm (Fin k), f = g ∘ σ
  | 0, f, g, _ => ⟨1, funext fun i ↦ i.elim0⟩
  | k + 1, f, g, hp => by
      have hmem : f 0 ∈ List.ofFn g := hp.subset (by simp)
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
      let g' : Fin (k + 1) → ℕ := g ∘ Equiv.swap 0 j
      have hp' : List.Perm (List.ofFn f) (List.ofFn g') :=
        hp.trans (Equiv.Perm.ofFn_comp_perm (Equiv.swap 0 j) g).symm
      rw [List.ofFn_succ, List.ofFn_succ, show g' 0 = f 0 by simp [g', hj]] at hp'
      obtain ⟨τ, hτ⟩ := exists_perm_of_ofFn_perm (List.Perm.cons_inv hp')
      let τ' : Equiv.Perm (Fin (k + 1)) :=
        { toFun := Fin.cases 0 (fun i ↦ (τ i).succ)
          invFun := Fin.cases 0 (fun i ↦ (τ.symm i).succ)
          left_inv := Fin.cases rfl fun i ↦ by simp
          right_inv := Fin.cases rfl fun i ↦ by simp }
      refine ⟨τ'.trans (Equiv.swap 0 j), funext (Fin.cases (by simp [τ', hj]) fun i ↦ ?_)⟩
      simpa [τ', g', Fin.tail] using congrFun hτ i

/-- Lower half of the fixed-length binomial sandwich: for $k \ge 1$ and $n \ge 1$,
$\binom{n - 1}{k - 1} \le k!\, p_k(n)$. -/
theorem choose_le_factorial_mul_exactPartsCount {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (n - 1).choose (k - 1) ≤ k ! * exactPartsCount k n := by
  let P : Finset (Nat.Partition n) := Finset.univ.filter fun p ↦ p.parts.card = k
  let rep : Nat.Partition n → (Fin k → ℕ) := fun p i ↦ (p.parts.sort (· ≤ ·)).getD i.val 0
  let Φ : Nat.Partition n × Equiv.Perm (Fin k) → (Fin k → ℕ) := fun q ↦ rep q.1 ∘ q.2
  have hsub : posCompFinset k n ⊆ (P ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).image Φ := by
    intro y hy
    have hy' : (∀ i, 1 ≤ y i) ∧ ∑ i, y i = n := by
      rw [← Finset.mem_coe, coe_posCompFinset] at hy; exact hy
    let p : Nat.Partition n :=
      ⟨(List.ofFn y : Multiset ℕ), fun ha ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha); exact hy'.1 i, by
        rw [Multiset.sum_coe, List.sum_ofFn, hy'.2]⟩
    have hp_card : p.parts.card = k := by simp [p]
    have hofFn_rep : List.ofFn (rep p) = p.parts.sort (· ≤ ·) := by
      have hlen : (p.parts.sort (· ≤ ·)).length = k := by simp [hp_card]
      refine List.ext_getElem (by simp [hlen]) fun i _ hi₂ ↦ ?_
      rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ hi₂
    have hperm : List.Perm (List.ofFn y) (List.ofFn (rep p)) := by
      rw [hofFn_rep, ← Multiset.coe_eq_coe, Multiset.sort_eq]
    obtain ⟨σ, hσ⟩ := exists_perm_of_ofFn_perm hperm
    exact Finset.mem_image.mpr ⟨(p, σ), by simp [P, hp_card], hσ.symm⟩
  rw [← card_posCompFinset hk hn, exactPartsCount_def, mul_comm]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (by simp [P, Finset.card_product, Fintype.card_perm]))

/-- Upper half of the fixed-length binomial sandwich: for $k \ge 1$ and $n \ge 1$,
$k!\, p_k(n) \le \binom{n + \binom{k}{2} - 1}{k - 1}$. -/
theorem factorial_mul_exactPartsCount_le_choose {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    k ! * exactPartsCount k n ≤ (n + k.choose 2 - 1).choose (k - 1) := by
  let N := n + k.choose 2
  let P : Finset (Nat.Partition n) := Finset.univ.filter fun p ↦ p.parts.card = k
  let μ : Nat.Partition n → (Fin k → ℕ) := fun p i ↦ (p.parts.sort (· ≤ ·)).getD i.val 0 + i.val
  let Ψ : Nat.Partition n × Equiv.Perm (Fin k) → (Fin k → ℕ) := fun q ↦ μ q.1 ∘ q.2
  have hstrict : ∀ p ∈ P, StrictMono (μ p) := fun p hp i j hij ↦ by
    have hp_card : (p.parts.sort (· ≤ ·)).length = k := by simpa [P] using hp
    have hi : i.val < (p.parts.sort (· ≤ ·)).length := hp_card ▸ i.isLt
    have hj : j.val < (p.parts.sort (· ≤ ·)).length := hp_card ▸ j.isLt
    have hle := List.pairwise_iff_getElem.mp (Multiset.pairwise_sort p.parts (· ≤ ·)) i.val j.val
      hi hj hij
    simp only [μ, hi, hj, List.getD_eq_getElem]
    exact Nat.add_lt_add_of_le_of_lt hle hij
  let Q : Finset (Nat.Partition n × Equiv.Perm (Fin k)) := P ×ˢ Finset.univ
  have hmaps : Set.MapsTo Ψ Q (posCompFinset k N) := by
    rintro ⟨p, σ⟩ hq
    have hp : p ∈ P := (Finset.mem_product.mp (Finset.mem_coe.mp hq)).1
    have hp_card : (p.parts.sort (· ≤ ·)).length = k := by simpa [P] using hp
    have hpos : ∀ i : Fin k, 1 ≤ μ p (σ i) := fun i ↦ by
      have hσi : (σ i).val < (p.parts.sort (· ≤ ·)).length := hp_card ▸ (σ i).isLt
      have hp1 := p.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hσi))
      simp only [μ, hσi, List.getD_eq_getElem]; omega
    have h1 : (∑ i : Fin k, (p.parts.sort (· ≤ ·)).getD i.val 0) = n := by
      calc (∑ i : Fin k, (p.parts.sort (· ≤ ·)).getD i.val 0)
          = (List.ofFn fun i : Fin k ↦ (p.parts.sort (· ≤ ·)).getD i.val 0).sum :=
              List.sum_ofFn.symm
        _ = (p.parts.sort (· ≤ ·)).sum := by
            congr 1; refine List.ext_getElem (by simp [hp_card]) fun i _ hi₂ ↦ ?_
            rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ hi₂
        _ = n := by rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    have h2 : (∑ i : Fin k, i.val) = k.choose 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ m) k, Finset.sum_range_id, Nat.choose_two_right]
    have hsum_μ : ∑ i : Fin k, μ p i = N := by simp only [μ, Finset.sum_add_distrib, h1, h2, N]
    rw [coe_posCompFinset]
    exact ⟨hpos, by simpa [Ψ] using (Equiv.sum_comp σ (μ p)).trans hsum_μ⟩
  have hinj : Set.InjOn Ψ Q := by
    rintro ⟨p₁, σ₁⟩ hq₁ ⟨p₂, σ₂⟩ hq₂ hEq
    have hp₁ : p₁ ∈ P := (Finset.mem_product.mp (Finset.mem_coe.mp hq₁)).1
    have hp₂ : p₂ ∈ P := (Finset.mem_product.mp (Finset.mem_coe.mp hq₂)).1
    have hperm : List.Perm (List.ofFn (μ p₁)) (List.ofFn (μ p₂)) :=
      (Equiv.Perm.ofFn_comp_perm σ₁ (μ p₁)).symm.trans <| by
        rw [show μ p₁ ∘ σ₁ = μ p₂ ∘ σ₂ from hEq]; exact Equiv.Perm.ofFn_comp_perm σ₂ (μ p₂)
    have hofFn_eq : List.ofFn (μ p₁) = List.ofFn (μ p₂) :=
      List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
        (List.pairwise_ofFn.mpr fun _ _ hij ↦ (hstrict p₁ hp₁ hij).le)
        (List.pairwise_ofFn.mpr fun _ _ hij ↦ (hstrict p₂ hp₂ hij).le) hperm
    have hμ_eq : μ p₁ = μ p₂ := List.ofFn_injective hofFn_eq
    have hp₁_len : (p₁.parts.sort (· ≤ ·)).length = k := by simpa [P] using hp₁
    have hp₂_len : (p₂.parts.sort (· ≤ ·)).length = k := by simpa [P] using hp₂
    have hsort_eq : p₁.parts.sort (· ≤ ·) = p₂.parts.sort (· ≤ ·) := by
      refine List.ext_getElem (hp₁_len.trans hp₂_len.symm) fun i hi₁ hi₂ ↦ ?_
      have hi := congrFun hμ_eq ⟨i, hp₁_len ▸ hi₁⟩
      simp only [μ, hi₁, hi₂, List.getD_eq_getElem] at hi; omega
    have hp_eq : p₁ = p₂ := Nat.Partition.ext <| by
      rw [← Multiset.sort_eq p₁.parts (· ≤ ·), ← Multiset.sort_eq p₂.parts (· ≤ ·), hsort_eq]
    subst hp_eq
    have hσ_eq : σ₁ = σ₂ := Equiv.ext fun i ↦ (hstrict p₁ hp₁).injective (congrFun hEq i)
    subst hσ_eq; rfl
  rw [← card_posCompFinset hk (by omega : 1 ≤ N), exactPartsCount_def, mul_comm]
  calc P.card * k ! = Q.card := by simp [Q, Finset.card_product, Fintype.card_perm]
    _ ≤ (posCompFinset k N).card := Finset.card_le_card_of_injOn Ψ hmaps hinj

/-- For $k \ge 1$, partitions of `n` into parts in $\{1, \dots, k\}$ are in bijection with
`k`-part partitions of `n + k`: $p_{\{1, \dots, k\}}(n) = p_k(n + k)$. -/
theorem restrictedCount_Icc_one_eq_exactPartsCount {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    restrictedCount (Set.Icc 1 k) n = exactPartsCount k (n + k) := by
  classical
  have hconj_eq_iff : ∀ q : Nat.Partition (n + k),
      q.conjugate.parts.card = k ↔ k ∈ q.parts ∧ ∀ a ∈ q.parts, a ∈ Set.Icc 1 k := fun q ↦ by
    refine ⟨fun hcard ↦ ?_, fun ⟨hk_mem, hle⟩ ↦ ?_⟩
    · have hle := (conjugate_card_parts_le_iff q k).mp hcard.le
      have hnot : ¬ q.conjugate.parts.card ≤ k - 1 := by omega
      rw [conjugate_card_parts_le_iff] at hnot; push Not at hnot
      obtain ⟨a, ha, ha_not⟩ := hnot
      have ha1 := q.parts_pos ha; have hak := (hle a ha).2
      have ha_eq : a = k := by by_contra hne; exact ha_not ⟨ha1, by omega⟩
      exact ⟨ha_eq ▸ ha, hle⟩
    · refine le_antisymm ((conjugate_card_parts_le_iff q k).mpr hle) ?_
      by_contra hlt
      have hmem := (conjugate_card_parts_le_iff q (k - 1)).mp (by omega) k hk_mem
      have := hmem.2; omega
  have hexact_conj : exactPartsCount k (n + k) =
      (Finset.univ.filter fun q : Nat.Partition (n + k) ↦
        k ∈ q.parts ∧ ∀ a ∈ q.parts, a ∈ Set.Icc 1 k).card := by
    rw [exactPartsCount_def]
    refine Finset.card_bij (fun p _ ↦ p.conjugate) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ by simpa using congrArg Nat.Partition.conjugate h)
      (fun q hq ↦ ⟨q.conjugate, ?_, q.conjugate_conjugate⟩)
    · rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (hconj_eq_iff p.conjugate).mp (by simpa using hp.2)⟩
    · rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, (hconj_eq_iff q).mpr hq.2⟩
  rw [hexact_conj, restrictedCount_eq_card_filter]
  have hsub : n + k - k = n := Nat.add_sub_cancel n k
  let e := partitionWithPartEquiv hk (Nat.le_add_left k n)
  refine Finset.card_bij
    (fun p _ ↦ (e.symm (Equiv.cast (congrArg Nat.Partition hsub.symm) p)).val)
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, (e.symm _).property, fun a ha ↦ ?_⟩
    rw [partitionWithPartEquiv_symm_apply_parts, TauCeti.parts_equivCast hsub.symm p,
      Multiset.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨hk, le_rfl⟩
    · exact hp.2 a ha
  · exact (Equiv.cast _).injective (e.symm.injective (Subtype.ext h))
  · rw [Finset.mem_filter] at hq
    let p : Nat.Partition n := Equiv.cast (congrArg Nat.Partition hsub) (e ⟨q, hq.2.1⟩)
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩
      have ha' : a ∈ (e ⟨q, hq.2.1⟩).parts := by
        simpa only [p, TauCeti.parts_equivCast hsub] using ha
      rw [partitionWithPartEquiv_apply_parts] at ha'
      exact hq.2.2 a (Multiset.erase_subset k q.parts ha')
    · rw [show Equiv.cast (congrArg Nat.Partition hsub.symm) p = e ⟨q, hq.2.1⟩ by simp [p],
        e.symm_apply_apply]

/-- Adding `d` to each of the `k` parts of a partition of `n - k * d` injects into partitions of
`n` with parts in `{d + 1, ..., U}` whenever `k * d < n` and `n - k * d + d ≤ U`. -/
theorem exactPartsCount_sub_le_restrictedCount_Icc {k d U n : ℕ} (hkd : k * d < n)
    (hU : n - k * d + d ≤ U) :
    exactPartsCount k (n - k * d) ≤ restrictedCount (Set.Icc (d + 1) U) n := by
  classical
  rw [exactPartsCount_def, restrictedCount_eq_card_filter]
  have hsum_add : ∀ s : Multiset ℕ, (s.map (· + d)).sum = s.sum + s.card * d := fun s ↦
    Multiset.induction_on s (by simp) fun a s ih ↦ by simp [ih]; ring
  let f : {p : Nat.Partition (n - k * d) // p.parts.card = k} → Nat.Partition n := fun p ↦
    ⟨p.val.parts.map (· + d), fun ha ↦ by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; exact Nat.add_pos_left (p.val.parts_pos hb) d,
      by rw [hsum_add, p.val.parts_sum, p.property, Nat.sub_add_cancel hkd.le]⟩
  refine Finset.card_le_card_of_injOn
    (fun p ↦ if hp : p.parts.card = k then f ⟨p, hp⟩ else indiscrete n)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
  · have hp' : p.parts.card = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩
    simp only [hp', ↓reduceDIte, f] at ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    have := p.parts_pos hb; have := p.le_of_mem_parts hb; exact ⟨by omega, by omega⟩
  · have hp₁' : p₁.parts.card = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have hp₂' : p₂.parts.card = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    simp only [hp₁', hp₂', ↓reduceDIte, f] at hEq
    exact Nat.Partition.ext
      (Multiset.map_injective (add_left_injective d) (congrArg Nat.Partition.parts hEq))

/-! ### Initial-segment extremality -/

private lemma sum_count_mul_orderIso {B : Finset ℕ} {k n : ℕ} (e : Fin k ≃o B)
    (p : Nat.Partition n) (hpB : ∀ x ∈ p.parts, x ∈ B) :
    ∑ i : Fin k, p.parts.count (e i).val * (e i).val = n := by
  have hsub_fin : p.parts.toFinset ⊆ B := fun x hx ↦ hpB x (Multiset.mem_toFinset.mp hx)
  calc ∑ i : Fin k, p.parts.count (e i).val * (e i).val
      = ∑ b : B, p.parts.count b.val * b.val :=
        Fintype.sum_equiv e (fun i : Fin k ↦ p.parts.count (e i).val * (e i).val)
          (fun b : B ↦ p.parts.count b.val * b.val) fun _ ↦ rfl
    _ = ∑ b ∈ B, p.parts.count b * b := B.sum_coe_sort fun b ↦ p.parts.count b * b
    _ = ∑ b ∈ p.parts.toFinset, p.parts.count b * b :=
        (Finset.sum_subset hsub_fin fun b _ hb ↦ by
          rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hb), zero_mul]).symm
    _ = p.parts.sum := by simp_rw [← smul_eq_mul]; exact (Finset.sum_multiset_count p.parts).symm
    _ = n := p.parts_sum

/-- Initial-segment extremality: for any $A \subseteq \mathbb{N}$ with $A \setminus \{0\}$ finite
and any $n \in \mathbb{N}$, $p_A(n) \le p_{\{1, \dots, |A \setminus \{0\}|\}}(n)$. -/
theorem restrictedCount_le_restrictedCount_Icc_ncard {A : Set ℕ} (hA : (A \ {0}).Finite) (n : ℕ) :
    restrictedCount A n ≤ restrictedCount (Set.Icc 1 (A \ {0}).ncard) n := by
  let B : Finset ℕ := hA.toFinset
  have hBcard : B.card = (A \ {0}).ncard := (Set.ncard_eq_toFinset_card (A \ {0}) hA).symm
  rw [← hBcard]
  rcases Nat.eq_zero_or_pos B.card with hk0 | hk
  · have hA0 : A \ {0} = ∅ := hA.toFinset_eq_empty.mp (Finset.card_eq_zero.mp hk0)
    rw [← restrictedCount_diff_zero A n, hA0, hk0, show Set.Icc 1 0 = (∅ : Set ℕ) by simp]
  · classical
    let k := B.card
    let e : Fin k ≃o B := B.orderIsoOfFin rfl
    let a : Fin k → ℕ := fun i ↦ (e i).val
    have ha_pos : ∀ i : Fin k, 1 ≤ a i := fun i ↦
      Nat.one_le_iff_ne_zero.mpr (hA.mem_toFinset.mp (e i).property).2
    have ha_ge : ∀ i : Fin k, i.val + 1 ≤ a i := by
      intro ⟨m, hm⟩
      induction m with
      | zero => exact ha_pos ⟨0, hm⟩
      | succ m ih =>
        have hlt : a ⟨m, Nat.lt_of_succ_lt hm⟩ < a ⟨m + 1, hm⟩ :=
          e.strictMono (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k) < ⟨m + 1, hm⟩ from
            Nat.lt_succ_self m)
        have hih : m + 1 ≤ a ⟨m, Nat.lt_of_succ_lt hm⟩ := ih (Nat.lt_of_succ_lt hm)
        change m + 1 + 1 ≤ a ⟨m + 1, hm⟩; omega
    let f : ℕ → ℕ := fun x ↦ if hx : x ∈ B then (e.symm ⟨x, hx⟩).val + 1 else 0
    have hfa : ∀ i : Fin k, f (a i) = i.val + 1 := fun i ↦ by
      have hx : a i ∈ B := (e i).property
      simp only [f, hx, ↓reduceDIte]
      rw [show (⟨a i, hx⟩ : B) = e i from Subtype.ext rfl, e.symm_apply_apply]
    have hf_le : ∀ x ∈ B, f x ≤ x := fun x hx ↦ by
      let i := e.symm ⟨x, hx⟩
      rw [← show a i = x from congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩), hfa i]
      exact ha_ge i
    have hf_Icc : ∀ x ∈ B, f x ∈ Set.Icc 1 k := fun x hx ↦ by
      let i := e.symm ⟨x, hx⟩
      rw [← show a i = x from congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩), hfa i]
      exact ⟨Nat.le_add_left 1 i.val, i.isLt⟩
    have hf_inj_B : ∀ {x : ℕ} (hx : x ∈ B) (i : Fin k), f x = i.val + 1 → x = a i :=
      fun hx i hfx ↦ by
        simp only [f, hx, ↓reduceDIte] at hfx
        have hi : e.symm ⟨_, hx⟩ = i := Fin.ext (Nat.add_right_cancel hfx)
        simpa [a] using
          congrArg (fun z : B ↦ z.val) (e.symm.injective (hi.trans (e.symm_apply_apply i).symm))
    rw [restrictedCount_eq_card_filter, restrictedCount_eq_card_filter]
    let SA : Finset (Nat.Partition n) := Finset.univ.filter fun p ↦ ∀ x ∈ p.parts, x ∈ A
    let SI : Finset (Nat.Partition n) := Finset.univ.filter fun p ↦ ∀ x ∈ p.parts, x ∈ Set.Icc 1 k
    change SA.card ≤ SI.card
    have hpB : ∀ p ∈ SA, ∀ x ∈ p.parts, x ∈ B := fun p hp x hx ↦
      hA.mem_toFinset.mpr ⟨(Finset.mem_filter.mp hp).2 x hx, (p.parts_pos hx).ne'⟩
    have hs_le : ∀ p ∈ SA, (p.parts.map f).sum ≤ n := fun p hp ↦
      (Multiset.sum_map_le_sum_map f id fun x hx ↦ hf_le x (hpB p hp x hx)).trans_eq
        (by rw [Multiset.map_id, p.parts_sum])
    let g : Nat.Partition n → Nat.Partition n := fun p ↦
      if hp : p ∈ SA then
        ⟨p.parts.map f + Multiset.replicate (n - (p.parts.map f).sum) 1,
          fun hy ↦ (Multiset.mem_add.mp hy).elim
            (fun h ↦ by
              obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp h; exact (hf_Icc x (hpB p hp x hx)).1)
            (fun h ↦ by rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos),
          by have := hs_le p hp; simp; omega⟩
      else p
    refine Finset.card_le_card_of_injOn g (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
    · have hp' : p ∈ SA := Finset.mem_coe.mp hp
      rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩
      simp only [g, hp', ↓reduceDIte] at hy
      rcases Multiset.mem_add.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy; exact hf_Icc x (hpB p hp' x hx)
      · rw [Multiset.eq_of_mem_replicate hy]; exact ⟨le_rfl, hk⟩
    · have hp₁' : p₁ ∈ SA := Finset.mem_coe.mp hp₁
      have hp₂' : p₂ ∈ SA := Finset.mem_coe.mp hp₂
      simp only [g, hp₁', hp₂', ↓reduceDIte] at hEq
      have hparts :
          p₁.parts.map f + Multiset.replicate (n - (p₁.parts.map f).sum) 1 =
            p₂.parts.map f + Multiset.replicate (n - (p₂.parts.map f).sum) 1 :=
        congrArg Nat.Partition.parts hEq
      have hcount_gt : ∀ p (hp : p ∈ SA) (i : Fin k), 0 < i.val →
          (p.parts.map f + Multiset.replicate (n - (p.parts.map f).sum) 1).count (i.val + 1) =
            p.parts.count (a i) := fun p hp i hi0 ↦ by
        have hne1 : 1 ≠ i.val + 1 := by omega
        rw [Multiset.count_add, Multiset.count_replicate]
        simp only [hne1, ↓reduceIte, add_zero, Multiset.count_map]
        have hfilt : p.parts.filter (fun x ↦ i.val + 1 = f x) =
            p.parts.filter (fun x ↦ a i = x) := Multiset.filter_congr fun x hx ↦
          ⟨fun h ↦ (hf_inj_B (hpB p hp x hx) i h.symm).symm, fun h ↦ h ▸ (hfa i).symm⟩
        rw [hfilt, ← Multiset.count_eq_card_filter_eq]
      have htail : ∀ i : Fin k, 0 < i.val → p₁.parts.count (a i) = p₂.parts.count (a i) :=
        fun i hi0 ↦ by rw [← hcount_gt p₁ hp₁' i hi0, ← hcount_gt p₂ hp₂' i hi0, hparts]
      let i₀ : Fin k := ⟨0, hk⟩
      have hsum₁ := (Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ p₁.parts.count (a i) * a i)
        (Finset.mem_univ i₀)).trans (sum_count_mul_orderIso e p₁ (hpB p₁ hp₁'))
      have hsum₂ := (Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ p₂.parts.count (a i) * a i)
        (Finset.mem_univ i₀)).trans (sum_count_mul_orderIso e p₂ (hpB p₂ hp₂'))
      have herase : ∑ i ∈ Finset.univ.erase i₀, p₁.parts.count (a i) * a i =
          ∑ i ∈ Finset.univ.erase i₀, p₂.parts.count (a i) * a i :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [htail i (Nat.pos_of_ne_zero fun hz ↦ Finset.ne_of_mem_erase hi (Fin.ext hz))]
      have h0_eq : p₁.parts.count (a i₀) = p₂.parts.count (a i₀) :=
        Nat.eq_of_mul_eq_mul_right (ha_pos i₀) (by linarith)
      refine Nat.Partition.ext (Multiset.ext.mpr fun x ↦ ?_)
      by_cases hx : x ∈ B
      · let i := e.symm ⟨x, hx⟩
        rw [← show a i = x from congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)]
        rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
        · rw [show i = i₀ from Fin.ext hi0, h0_eq]
        · exact htail i hi0
      · rw [Multiset.count_eq_zero.mpr fun hxp ↦ hx (hpB p₁ hp₁' x hxp),
          Multiset.count_eq_zero.mpr fun hxp ↦ hx (hpB p₂ hp₂' x hxp)]

/-- Initial-segment extremality for a finite allowed-part `Finset`:
$p_S(n) \le p_{\{1, \dots, |S|\}}(n)$. -/
theorem restrictedCount_finset_le_Icc (S : Finset ℕ) (n : ℕ) :
    restrictedCount (S : Set ℕ) n ≤ restrictedCount (Set.Icc 1 S.card) n := by
  have hfin : ((S : Set ℕ) \ {0}).Finite := S.finite_toSet.sdiff
  have hle : ((S : Set ℕ) \ {0}).ncard ≤ S.card :=
    (Set.ncard_le_ncard Set.sdiff_subset S.finite_toSet).trans_eq (Set.ncard_coe_finset S)
  exact (restrictedCount_le_restrictedCount_Icc_ncard hfin n).trans
    (restrictedCount_mono (Set.Icc_subset_Icc_right hle) n)

/-- Initial-segment extremality on truncated intervals:
$p_{A \cap \{1, \dots, N\}}(n) \le p_{\{1, \dots, |A \cap \{1, \dots, N\}|\}}(n)$. -/
theorem restrictedCount_le_restrictedCount_Icc_inter (A : Set ℕ) (N n : ℕ) :
    restrictedCount (A ∩ Set.Icc 1 N) n ≤
      restrictedCount (Set.Icc 1 (A ∩ Set.Icc 1 N).ncard) n := by
  have hdiff : (A ∩ Set.Icc 1 N) \ {0} = A ∩ Set.Icc 1 N := by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  have hfin : ((A ∩ Set.Icc 1 N) \ {0}).Finite := by
    rw [hdiff]; exact (Set.finite_Icc 1 N).inter_of_right A
  simpa [hdiff] using restrictedCount_le_restrictedCount_Icc_ncard hfin n

/-! ### Quantitative Szekeres and Dixmier–Nicolas bounds -/

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have hexp : Real.exp k = Real.exp 1 ^ k := by simp [← Real.exp_natCast_mul]
  rw [hexp, div_le_iff₀ (by positivity)] at h
  rw [div_pow, div_le_iff₀ (by positivity)]; linarith

private lemma factorial_le_exp_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) ≤ Real.exp 1 * k * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
    rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne']
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog : 1 ≤ ((m : ℝ) + 1) * Real.log (((m : ℝ) + 1) / m) := by
      have hdiv1 : (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hdiv1
      have h2 : Real.log ((m : ℝ) / ((m : ℝ) + 1)) = -Real.log (((m : ℝ) + 1) / m) := by
        rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_div hm1_pos.ne' hm_pos.ne']; ring
      have h3 : ((m : ℝ) + 1) * ((m : ℝ) / ((m : ℝ) + 1) - 1) = -1 := by field_simp; ring
      have hmul := mul_le_mul_of_nonneg_left h1 hm1_pos.le
      rw [h2, mul_neg, h3] at hmul; linarith
    have hexp : Real.exp 1 ≤ (((m : ℝ) + 1) / m) ^ (m + 1) := by
      have h := Real.exp_le_exp.mpr hlog
      have hdiv2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / m := by positivity
      have hrhs : Real.exp (((m : ℝ) + 1) * Real.log (((m : ℝ) + 1) / m)) =
          (((m : ℝ) + 1) / m) ^ (m + 1) := by
        rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.exp_natCast_mul, Real.exp_log hdiv2]
      rwa [hrhs] at h
    have hstep : (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m ≤ (((m : ℝ) + 1) / Real.exp 1) ^ (m + 1) := by
      rw [div_pow, div_pow, le_div_iff₀ (by positivity)]
      rw [div_pow, le_div_iff₀ (by positivity)] at hexp
      calc (m : ℝ) * ((m : ℝ) ^ m / Real.exp 1 ^ m) * Real.exp 1 ^ (m + 1)
          = Real.exp 1 * (m : ℝ) ^ (m + 1) := by
            rw [pow_succ, pow_succ]; field_simp [(Real.exp_pos 1).ne']
        _ ≤ ((m : ℝ) + 1) ^ (m + 1) := hexp
    calc ((m + 1)! : ℝ)
        = ((m : ℝ) + 1) * (m ! : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ ((m : ℝ) + 1) * (Real.exp 1 * m * ((m : ℝ) / Real.exp 1) ^ m) :=
          mul_le_mul_of_nonneg_left ih hm1_pos.le
      _ = Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) := by ring
      _ ≤ Real.exp 1 * ((m : ℝ) + 1) * ((((m : ℝ) + 1) / Real.exp 1) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = Real.exp 1 * (m + 1 : ℕ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
          push_cast; ring

private lemma log_nat_le_mul_sqrt {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    Real.log n ≤ 2 * c * Real.sqrt n - 2 - 2 * Real.log c := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_n : Real.log n = 2 * Real.log (Real.sqrt n) := by
    conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
    rw [Real.log_pow]; ring
  have hlog_sq : Real.log (Real.sqrt n) = Real.log (c * Real.sqrt n) - Real.log c := by
    rw [← Real.log_div (mul_pos hc hsq_pos).ne' hc.ne', mul_div_cancel_left₀ _ hc.ne']
  linarith [Real.log_le_sub_one_of_pos (mul_pos hc hsq_pos)]

private lemma log_exactPartsCount_ge_of_le {k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    {X : ℝ} (hX0 : 0 < X) (hXm : X ≤ ((m - 1 : ℕ) : ℝ)) :
    1 ≤ exactPartsCount k m ∧
      (k : ℝ) * Real.log (Real.exp 1 * X / (k : ℝ) ^ 2) - Real.log (Real.exp 1 * X) ≤
        Real.log (exactPartsCount k m : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hchoose_pos : 1 ≤ (m - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hlow_nat := choose_le_factorial_mul_exactPartsCount hk1 (by omega : 1 ≤ m)
  have hexact_pos : 1 ≤ exactPartsCount k m := by
    by_contra h0; rw [show exactPartsCount k m = 0 by omega, mul_zero] at hlow_nat; omega
  refine ⟨hexact_pos, ?_⟩
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  have hdiv_le : X / k ≤ ((m - 1 : ℕ) : ℝ) / (k - 1 : ℕ) :=
    (div_le_div_of_nonneg_right hXm hk_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hk1_pos hk1_le)
  have hpow_le : (X / k) ^ (k - 1) ≤ (k ! : ℝ) * (exactPartsCount k m : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hdiv_le (k - 1)).trans
      ((Real.div_pow_le_choose (by omega) (by omega)).trans (by exact_mod_cast hlow_nat))
  have hprod_le := hpow_le.trans
    (mul_le_mul_of_nonneg_right (factorial_le_exp_mul_pow hk1) (by positivity))
  have halg : (Real.exp 1 * X / (k : ℝ) ^ 2) ^ k / (Real.exp 1 * X) =
      (X / k) ^ (k - 1) / (Real.exp 1 * k * ((k : ℝ) / Real.exp 1) ^ k) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    set K : ℝ := ((j + 1 : ℕ) : ℝ)
    set E : ℝ := Real.exp 1
    rw [pow_succ, div_pow, div_pow, div_pow, pow_succ K j, pow_succ E j, mul_pow, sq K, mul_pow]
    field_simp [hk_pos.ne', (Real.exp_pos 1).ne', hX0.ne']
  have hbound :
      (Real.exp 1 * X / (k : ℝ) ^ 2) ^ k / (Real.exp 1 * X) ≤ (exactPartsCount k m : ℝ) := by
    rw [halg, div_le_iff₀ (by positivity)]; linarith
  have hlog := Real.log_le_log (by positivity) hbound
  rwa [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlog

private lemma log_exactPartsCount_add_le {k n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hk1 : 1 ≤ k) (hksq_le_n : k ^ 2 ≤ n) (hk_le_γsq : (k : ℝ) ≤ γ * Real.sqrt n)
    (hk_ge_34 : (3 / 4 : ℝ) * (γ * Real.sqrt n) ≤ k) (hpos : 1 ≤ exactPartsCount k (n + k)) :
    Real.log (exactPartsCount k (n + k) : ℝ) ≤
      (2 * γ * Real.log (1 / γ) + 4 * γ) * Real.sqrt n := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_le_n : k ≤ n := (Nat.le_self_pow two_ne_zero k).trans hksq_le_n
  have hm_le_2n : n + k + k.choose 2 - 1 ≤ 2 * n := by
    have hc2 : k.choose 2 ≤ k * (k - 1) := Nat.choose_two_right k ▸ Nat.div_le_self _ 2
    have hkk : k + k * (k - 1) = k ^ 2 := by
      cases k with | zero => omega | succ j => simp [Nat.pow_two]; ring
    omega
  have hch2 : (2 * n).choose (k - 1) ≤ (2 * n).choose k := by
    have hsucc := Nat.choose_succ_right_eq (2 * n) (k - 1)
    rw [Nat.sub_add_cancel hk1] at hsucc
    have hmul : (2 * n).choose (k - 1) * k ≤ (2 * n).choose k * k :=
      (Nat.mul_le_mul_left _ (by omega : k ≤ 2 * n - (k - 1))).trans_eq hsucc.symm
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hnat_up : k ! * exactPartsCount k (n + k) ≤ (2 * n).choose k :=
    (factorial_mul_exactPartsCount_le_choose hk1 (by omega)).trans
      ((Nat.choose_le_choose (k - 1) hm_le_2n).trans hch2)
  have hreal_up :
      (exactPartsCount k (n + k) : ℝ) ≤ (2 * Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k := by
    have hprod : ((k : ℝ) / Real.exp 1) ^ k * (exactPartsCount k (n + k) : ℝ) ≤
        (Real.exp 1 * (2 * n : ℕ) / k) ^ k :=
      (mul_le_mul_of_nonneg_right (pow_div_exp_le_factorial k) (by positivity)).trans
        ((by exact_mod_cast hnat_up : _ ≤ ((2 * n).choose k : ℝ)).trans
          (Real.choose_le_exp_mul_div_pow (2 * n) hk1))
    rw [← le_div_iff₀' (by positivity : 0 < ((k : ℝ) / Real.exp 1) ^ k)] at hprod
    refine hprod.trans (le_of_eq ?_)
    rw [← div_pow]; congr 1; push_cast; field_simp [hk_pos.ne', (Real.exp_pos 1).ne']
  have hksq_ge : (9 / 16 : ℝ) * γ ^ 2 * n ≤ (k : ℝ) ^ 2 := by
    calc (9 / 16 : ℝ) * γ ^ 2 * n = ((3 / 4 : ℝ) * (γ * Real.sqrt n)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk_ge_34 2
  have hbase_le : 2 * Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2 ≤ Real.exp 1 ^ 4 / γ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he2 : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith [two_lt_exp_one]
    calc 2 * Real.exp 1 ^ 2 * n * γ ^ 2
        = (32 / 9 : ℝ) * Real.exp 1 ^ 2 * ((9 / 16 : ℝ) * γ ^ 2 * n) := by ring
      _ ≤ (32 / 9 : ℝ) * Real.exp 1 ^ 2 * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hksq_ge (by positivity)
      _ ≤ Real.exp 1 ^ 4 * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hpow_up := hreal_up.trans (pow_le_pow_left₀ (by positivity) hbase_le k)
  have hlog_up := Real.log_le_log (by positivity) hpow_up
  have hlog_rhs : Real.log ((Real.exp 1 ^ 4 / γ ^ 2) ^ k) =
      (k : ℝ) * (2 * Real.log (1 / γ) + 4) := by
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp,
      Real.log_pow, one_div, Real.log_inv]; ring
  rw [hlog_rhs] at hlog_up
  have hlog_inv_pos : 0 < Real.log (1 / γ) := Real.log_pos (by rw [one_lt_div hγ0]; exact hγ1)
  calc Real.log (exactPartsCount k (n + k) : ℝ)
      ≤ (k : ℝ) * (2 * Real.log (1 / γ) + 4) := hlog_up
    _ ≤ (γ * Real.sqrt n) * (2 * Real.log (1 / γ) + 4) :=
        mul_le_mul_of_nonneg_right hk_le_γsq (by linarith)
    _ = (2 * γ * Real.log (1 / γ) + 4 * γ) * Real.sqrt n := by ring

private lemma exists_nat_threshold_sqrt (B : ℝ) :
    ∃ N : ℕ, ∀ n > N, 1 ≤ n ∧ B ≤ Real.sqrt n := by
  refine ⟨max 1 ⌈(max 0 B) ^ 2⌉₊, fun n hn ↦
    ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn), ?_⟩⟩
  have hnB : ⌈(max 0 B) ^ 2⌉₊ < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hle : (max 0 B) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnB.le)
  exact (le_max_right 0 B).trans
    (by simpa [Real.sqrt_sq (le_max_left 0 B)] using Real.sqrt_le_sqrt hle)

/-- Uniform quantitative Szekeres bounds for initial-segment partition counts: given $\gamma_0 > 0$,
there exists $N_0 \in \mathbb{N}$ depending only on $\gamma_0$ such that for all
$\gamma \in [\gamma_0, 1)$ and all $n > N_0$, setting $k := \lfloor \gamma \sqrt{n} \rfloor$,
$p_{\{1, \dots, k\}}(n) \ge 1$ and
$(2\gamma \log(1/\gamma) + \gamma/2)\sqrt{n} \le \log p_{\{1, \dots, k\}}(n) \le
(2\gamma \log(1/\gamma) + 4\gamma)\sqrt{n}$. -/
theorem exists_log_restrictedCount_Icc_sqrt_bounds_uniform {γ₀ : ℝ} (hγ0 : 0 < γ₀) :
    ∃ N₀ : ℕ, ∀ ⦃γ : ℝ⦄, γ₀ ≤ γ → γ < 1 → ∀ n > N₀,
      1 ≤ restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n ∧
      (2 * γ * Real.log (1 / γ) + γ / 2) * Real.sqrt n ≤
        Real.log (restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n : ℝ) ∧
      Real.log (restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n : ℝ) ≤
        (2 * γ * Real.log (1 / γ) + 4 * γ) * Real.sqrt n := by
  let B : ℝ := max (4 / γ₀) ((8 / γ₀) * max 0 (Real.log (1 / γ₀) - Real.log (γ₀ / 8)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_threshold_sqrt B
  refine ⟨N₀, fun γ hγ_lo hγ_hi n hn ↦ ?_⟩
  obtain ⟨hn1, hsq_ge_B⟩ := hN₀ n hn
  have hγ_pos : 0 < γ := hγ0.trans_le hγ_lo
  have hγsq_ge4 : 4 ≤ γ * Real.sqrt n :=
    ((div_le_iff₀' hγ0).mp ((le_max_left _ _).trans hsq_ge_B)).trans
      (mul_le_mul_of_nonneg_right hγ_lo (Real.sqrt_nonneg n))
  set k := ⌊γ * Real.sqrt n⌋₊
  have hk2 : 2 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_le_γsq : (k : ℝ) ≤ γ * Real.sqrt n := Nat.floor_le (by positivity)
  have hk_gt_sub : γ * Real.sqrt n - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_lt_sq : (k : ℝ) < Real.sqrt n :=
    hk_le_γsq.trans_lt (mul_lt_of_lt_one_left (Real.sqrt_pos.mpr (by positivity)) hγ_hi)
  have hksq_le_n : k ^ 2 ≤ n := by
    have hlt : (k : ℝ) ^ 2 < (n : ℝ) :=
      (sq_lt_sq' (by linarith) hk_lt_sq).trans_eq (Real.sq_sqrt (Nat.cast_nonneg n))
    exact_mod_cast hlt.le
  rw [restrictedCount_Icc_one_eq_exactPartsCount hk1 n]
  have hX_le : (n : ℝ) ≤ ((n + k - 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + k - 1 by omega)
  obtain ⟨hpos_cnt, hlog_low_raw⟩ :=
    log_exactPartsCount_ge_of_le hk2 (Nat.le_add_left k n) (by positivity) hX_le
  have hlog_inv_pos : 0 < Real.log (1 / γ) :=
    Real.log_pos (by rw [one_lt_div hγ_pos]; exact hγ_hi)
  have hksq_le : (k : ℝ) ^ 2 ≤ γ ^ 2 * n :=
    (pow_le_pow_left₀ (by positivity) hk_le_γsq 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)])
  have hbase_ge : Real.exp 1 / γ ^ 2 ≤ Real.exp 1 * n / (k : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.exp_pos 1]
  have hlog_base : 2 * Real.log (1 / γ) + 1 ≤ Real.log (Real.exp 1 * n / (k : ℝ) ^ 2) := by
    have h1 := Real.log_le_log (by positivity) hbase_ge
    have h2 : Real.log (Real.exp 1 / γ ^ 2) = 2 * Real.log (1 / γ) + 1 := by
      rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow,
        one_div, Real.log_inv]; ring
    linarith
  have hlog_en : Real.log (Real.exp 1 * n) = 1 + Real.log n := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hlog_n_le := log_nat_le_mul_sqrt (c := γ₀ / 8) (by positivity) hn1
  have hlog_inv_mono : Real.log (1 / γ) ≤ Real.log (1 / γ₀) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hγ0 hγ_lo)
  have hexcess : 2 * Real.log (1 / γ₀) - 2 * Real.log (γ₀ / 8) ≤ (γ₀ / 4) * Real.sqrt n := by
    have hsq_ge2 := (le_max_right _ _).trans hsq_ge_B
    have hmul := mul_le_mul_of_nonneg_left hsq_ge2 (by positivity : (0 : ℝ) ≤ γ₀ / 4)
    have hsimp : (γ₀ / 4) * (8 / γ₀) = 2 := by field_simp; ring
    rw [← mul_assoc, hsimp] at hmul
    linarith [le_max_right 0 (Real.log (1 / γ₀) - Real.log (γ₀ / 8))]
  have hk_term : (γ * Real.sqrt n - 1) * (2 * Real.log (1 / γ) + 1) ≤
      (k : ℝ) * Real.log (Real.exp 1 * n / (k : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_right hk_gt_sub.le (by linarith)).trans
      (mul_le_mul_of_nonneg_left hlog_base hk_pos.le)
  have hγ_half : (γ₀ / 2) * Real.sqrt n ≤ (γ / 2) * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg n)
  exact ⟨hpos_cnt, by linarith,
    log_exactPartsCount_add_le hγ_pos hγ_hi hk1 hksq_le_n hk_le_γsq (by linarith) hpos_cnt⟩

/-- Pointwise quantitative Szekeres bounds for initial-segment partition counts: for every
$0 < \gamma < 1$, there exists $N_0 \in \mathbb{N}$ such that for all $n > N_0$, setting
$k := \lfloor \gamma \sqrt{n} \rfloor$, $p_{\{1, \dots, k\}}(n) \ge 1$ and
$(2\gamma \log(1/\gamma) + \gamma/2)\sqrt{n} \le \log p_{\{1, \dots, k\}}(n) \le
(2\gamma \log(1/\gamma) + 4\gamma)\sqrt{n}$. -/
theorem exists_log_restrictedCount_Icc_sqrt_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ N₀ : ℕ, ∀ n > N₀,
      1 ≤ restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n ∧
      (2 * γ * Real.log (1 / γ) + γ / 2) * Real.sqrt n ≤
        Real.log (restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n : ℝ) ∧
      Real.log (restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n : ℝ) ≤
        (2 * γ * Real.log (1 / γ) + 4 * γ) * Real.sqrt n := by
  obtain ⟨N₀, hN₀⟩ := exists_log_restrictedCount_Icc_sqrt_bounds_uniform hγ0
  exact ⟨N₀, hN₀ le_rfl hγ1⟩

/-- Quantitative Dixmier–Nicolas upper bound for large-part partitions: for every $\lambda > 1$,
there exists $N_0 \in \mathbb{N}$ such that for all $n > N_0$,
$\log p_{\{\lceil \lambda \sqrt{n} \rceil, \dots, n\}}(n) \le
\frac{2 \log \lambda + 4}{\lambda} \sqrt{n}$. -/
theorem exists_log_restrictedCount_Icc_ceil_sqrt_le {lam : ℝ} (hlam : 1 < lam) :
    ∃ N₀ : ℕ, ∀ n > N₀,
      Real.log (restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ n) n : ℝ) ≤
        (2 * Real.log lam + 4) / lam * Real.sqrt n := by
  have hγ0 : 0 < 1 / lam := by positivity
  have hγ1 : 1 / lam < 1 := by rw [div_lt_one (by linarith)]; exact hlam
  obtain ⟨N₀, hN₀⟩ := exists_log_restrictedCount_Icc_sqrt_bounds hγ0 hγ1
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
  have hnN : N₀ < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hlam_pos : 0 < lam := by linarith
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  set L := ⌈lam * Real.sqrt n⌉₊
  set K := ⌊1 / lam * Real.sqrt n⌋₊
  have hcnt_le : restrictedCount (Set.Icc L n) n ≤ restrictedCount (Set.Icc 1 K) n := by
    classical
    rw [restrictedCount_eq_card_filter, restrictedCount_Icc_one_eq_card_parts_le]
    refine Finset.card_le_card fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
    have hcard_L : p.parts.card * L ≤ n := by
      simpa [p.parts_sum] using p.parts.card_nsmul_le_sum (a := L) fun a ha ↦ (hp.2 a ha).1
    have hreal : (p.parts.card : ℝ) * (lam * Real.sqrt n) ≤ Real.sqrt n * Real.sqrt n :=
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)).trans
        ((by exact_mod_cast hcard_L : _ ≤ (n : ℝ)).trans_eq
          (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm)
    rw [one_div_mul_eq_div, le_div_iff₀ hlam_pos]; nlinarith
  have hlog_eq : (2 * (1 / lam) * Real.log (1 / (1 / lam)) + 4 * (1 / lam)) * Real.sqrt n =
      (2 * Real.log lam + 4) / lam * Real.sqrt n := by rw [one_div_one_div]; ring
  rcases Nat.eq_zero_or_pos (restrictedCount (Set.Icc L n) n) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have := Real.log_pos hlam; positivity
  · exact (Real.log_le_log (by positivity) (by exact_mod_cast hcnt_le)).trans
      ((hN₀ n hnN).2.2.trans_eq hlog_eq)

private lemma dixmier_nicolas_interval_bounds {ε lam lam₂ : ℝ} {n : ℕ}
    (hε0 : 0 < ε) (hlam_gt1 : 1 < lam) (hhi : lam ≤ lam₂)
    (hlog_pos : 0 < Real.log lam) (hinv_eps : 1 / (Real.log lam + 1) ≤ ε / 2)
    (hn1 : 1 ≤ n) (hsq_2log : 2 * (Real.log lam + 1) ≤ Real.sqrt n)
    (hsq_eps : 2 * (2 * lam₂ + 1) / ε ≤ Real.sqrt n)
    {α : ℝ} (hα_eq : α = Real.log lam / (lam * (Real.log lam + 1))) (hα_lt1 : α < 1)
    (hk2 : 2 ≤ ⌊α * Real.sqrt n⌋₊) :
    let L := ⌈lam * Real.sqrt n⌉₊
    let k := ⌊α * Real.sqrt n⌋₊
    let d := L - 1
    let m' := n - k * d
    d + 1 = L ∧ k * d < n ∧ k ≤ m' ∧ m' + d ≤ ⌊ε * n⌋₊ ∧
      (n : ℝ) / (2 * (Real.log lam + 1)) ≤ ((m' - 1 : ℕ) : ℝ) := by
  intro L k d m'
  have hlam_pos : 0 < lam := by linarith
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hsq_ge1 : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
  have hL1 : 1 < L :=
    Nat.lt_ceil.mpr (by exact_mod_cast (by nlinarith : (1 : ℝ) < lam * Real.sqrt n))
  have hd_add : d + 1 = L := Nat.sub_add_cancel hL1.le
  have hd_cast : (d : ℝ) = (L : ℝ) - 1 := by dsimp only [d]; rw [Nat.cast_sub hL1.le, Nat.cast_one]
  have hd_lt : (d : ℝ) < lam * Real.sqrt n := by
    linarith [Nat.ceil_lt_add_one (mul_pos hlam_pos hsq_pos).le]
  have hd_ge : lam * Real.sqrt n - 1 ≤ (d : ℝ) := by linarith [Nat.le_ceil (lam * Real.sqrt n)]
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hk_le : (k : ℝ) ≤ α * Real.sqrt n := Nat.floor_le (by positivity)
  have hk_gt : α * Real.sqrt n - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hα_lam : α * lam = 1 - 1 / (Real.log lam + 1) := by
    rw [hα_eq]; field_simp [hlam_pos.ne', (show Real.log lam + 1 ≠ 0 by linarith)]; ring
  have hkd_real_lt : (k : ℝ) * (d : ℝ) < (n : ℝ) - (n : ℝ) / (Real.log lam + 1) := by
    calc (k : ℝ) * (d : ℝ)
        < (α * Real.sqrt n) * (lam * Real.sqrt n) :=
          mul_lt_mul_of_pos_of_nonneg hk_le hd_lt (by positivity) (by positivity)
      _ = (α * lam) * (Real.sqrt n * Real.sqrt n) := by ring
      _ = (n : ℝ) - (n : ℝ) / (Real.log lam + 1) := by
          rw [hα_lam, Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
  have hkd_lt : k * d < n := by
    have hlt : ((k * d : ℕ) : ℝ) < (n : ℝ) := by
      push_cast; linarith [show 0 < (n : ℝ) / (Real.log lam + 1) by positivity]
    exact_mod_cast hlt
  have hm'_gt : (n : ℝ) / (Real.log lam + 1) < (m' : ℝ) := by
    have hcast : (m' : ℝ) = (n : ℝ) - (k : ℝ) * (d : ℝ) := by
      dsimp only [m']; rw [Nat.cast_sub hkd_lt.le, Nat.cast_mul]
    linarith
  set X : ℝ := (n : ℝ) / (2 * (Real.log lam + 1))
  have hX_ge_sq : Real.sqrt n ≤ X := by
    rw [le_div_iff₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_left hsq_2log hsq_pos.le).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg n))
  have h2X : 2 * X = (n : ℝ) / (Real.log lam + 1) := by dsimp only [X]; field_simp
  have hk_le_m' : k ≤ m' := by
    have hlt : (k : ℝ) < (m' : ℝ) := by
      linarith [hk_le.trans_lt (mul_lt_of_lt_one_left hsq_pos hα_lt1)]
    exact_mod_cast hlt.le
  have hX_le_m'1 : X ≤ ((m' - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m'), Nat.cast_one]; linarith
  have hU_le : m' + d ≤ ⌊ε * n⌋₊ := by
    refine Nat.le_floor ?_
    have hprod : (α * Real.sqrt n - 1) * (lam * Real.sqrt n - 1) ≤ (k : ℝ) * (d : ℝ) :=
      mul_le_mul hk_gt.le hd_ge (by nlinarith) (by positivity)
    have hexp_prod : (α * Real.sqrt n - 1) * (lam * Real.sqrt n - 1) =
        (n : ℝ) - (n : ℝ) / (Real.log lam + 1) - (α + lam) * Real.sqrt n + 1 := by
      calc (α * Real.sqrt n - 1) * (lam * Real.sqrt n - 1)
          = (α * lam) * (Real.sqrt n * Real.sqrt n) - (α + lam) * Real.sqrt n + 1 := by ring
        _ = (n : ℝ) - (n : ℝ) / (Real.log lam + 1) - (α + lam) * Real.sqrt n + 1 := by
            rw [hα_lam, Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
    have hα_sub : (α + lam) * Real.sqrt n ≤ (1 + lam) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (by linarith) hsq_pos.le
    have hcast : ((m' + d : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) * (d : ℝ) + (d : ℝ) := by
      dsimp only [m']; rw [Nat.cast_add, Nat.cast_sub hkd_lt.le, Nat.cast_mul]
    have hdiv_eps : (n : ℝ) / (Real.log lam + 1) ≤ (ε / 2) * (n : ℝ) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right hinv_eps (Nat.cast_nonneg n)
    have h2 : 2 * (2 * lam₂ + 1) * Real.sqrt n ≤ ε * (n : ℝ) := by
      have h1 : 2 * (2 * lam₂ + 1) ≤ Real.sqrt n * ε := (div_le_iff₀ hε0).mp hsq_eps
      calc 2 * (2 * lam₂ + 1) * Real.sqrt n
          ≤ Real.sqrt n * ε * Real.sqrt n := mul_le_mul_of_nonneg_right h1 hsq_pos.le
        _ = ε * (Real.sqrt n * Real.sqrt n) := by ring
        _ = ε * (n : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    have h3 : (2 * lam + 1) * Real.sqrt n ≤ (2 * lam₂ + 1) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (by linarith) hsq_pos.le
    linarith
  exact ⟨hd_add, hkd_lt, hk_le_m', hU_le, hX_le_m'1⟩

private lemma dixmier_nicolas_log_prod_ge {lam α : ℝ} {n k : ℕ}
    (hlam_pos : 0 < lam) (hlog_pos : 0 < Real.log lam) (hlog_log_ge4 : 4 ≤ Real.log (Real.log lam))
    (hn1 : 1 ≤ n) (hk2 : 2 ≤ k) (hα_eq : α = Real.log lam / (lam * (Real.log lam + 1)))
    (hk_le : (k : ℝ) ≤ α * Real.sqrt n) (hk_gt : α * Real.sqrt n - 1 < (k : ℝ)) :
    (2 * Real.log lam - 3 * Real.log (Real.log lam) + 2) / lam * Real.sqrt n - 2 * Real.log lam ≤
      (k : ℝ) * Real.log (Real.exp 1 * ((n : ℝ) / (2 * (Real.log lam + 1))) / (k : ℝ) ^ 2) := by
  set X : ℝ := (n : ℝ) / (2 * (Real.log lam + 1))
  have hk_pos : (0 : ℝ) < k := by positivity
  have hX_pos : 0 < X := by positivity
  have hbase_ge : (lam / Real.log lam) ^ 2 ≤ Real.exp 1 * X / (k : ℝ) ^ 2 := by
    have hksq : (k : ℝ) ^ 2 ≤ α ^ 2 * n :=
      (pow_le_pow_left₀ hk_pos.le hk_le 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)])
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) hksq)
    have hident : Real.exp 1 * X / (α ^ 2 * n) =
        (Real.exp 1 / 2) * (Real.log lam + 1) * (lam / Real.log lam) ^ 2 := by
      dsimp only [X]; rw [hα_eq]
      field_simp [(show (n : ℝ) ≠ 0 by positivity), hlam_pos.ne', hlog_pos.ne',
        (show Real.log lam + 1 ≠ 0 by linarith)]
    rw [hident]
    have he_half : 1 ≤ Real.exp 1 / 2 := by linarith [two_lt_exp_one]
    have hgt1 : 1 ≤ (Real.exp 1 / 2) * (Real.log lam + 1) := by
      simpa using mul_le_mul he_half (by linarith : (1 : ℝ) ≤ Real.log lam + 1)
        zero_le_one (by positivity)
    calc (lam / Real.log lam) ^ 2 = 1 * (lam / Real.log lam) ^ 2 := (one_mul _).symm
      _ ≤ (Real.exp 1 / 2) * (Real.log lam + 1) * (lam / Real.log lam) ^ 2 :=
          mul_le_mul_of_nonneg_right hgt1 (by positivity)
  have hdiff_ge1 : 1 ≤ Real.log lam - Real.log (Real.log lam) := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  have hlog_base : 2 * (Real.log lam - Real.log (Real.log lam)) ≤
      Real.log (Real.exp 1 * X / (k : ℝ) ^ 2) := by
    have h1 := Real.log_le_log (by positivity) hbase_ge
    rw [Real.log_pow, Real.log_div hlam_pos.ne' hlog_pos.ne'] at h1; linarith
  have hk_ge_lin : Real.sqrt n / lam * (1 - 1 / Real.log lam) - 1 ≤ (k : ℝ) := by
    have hα_lam : α * lam = 1 - 1 / (Real.log lam + 1) := by
      rw [hα_eq]; field_simp [hlam_pos.ne', (show Real.log lam + 1 ≠ 0 by linarith)]; ring
    have hle_log : Real.log lam ≤ Real.log lam + 1 := by linarith
    have h1 : 1 - 1 / Real.log lam ≤ 1 - 1 / (Real.log lam + 1) := by
      linarith [one_div_le_one_div_of_le hlog_pos hle_log]
    have h2 : α * Real.sqrt n = Real.sqrt n / lam * (1 - 1 / (Real.log lam + 1)) := by
      calc α * Real.sqrt n = (α * lam) * (Real.sqrt n / lam) := by field_simp [hlam_pos.ne']
        _ = Real.sqrt n / lam * (1 - 1 / (Real.log lam + 1)) := by rw [hα_lam]; ring
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.sqrt n / lam by positivity)]
  have hm := mul_le_mul_of_nonneg_right hk_ge_lin
    (by linarith : 0 ≤ Real.log lam - Real.log (Real.log lam))
  have hstep1 : 2 * (Real.sqrt n / lam * (1 - 1 / Real.log lam) - 1) *
      (Real.log lam - Real.log (Real.log lam)) ≤
        (k : ℝ) * Real.log (Real.exp 1 * X / (k : ℝ) ^ 2) :=
    (by linarith : _ ≤ (k : ℝ) * (2 * (Real.log lam - Real.log (Real.log lam)))).trans
      (mul_le_mul_of_nonneg_left hlog_base hk_pos.le)
  refine le_trans ?_ hstep1
  have halg_in : (1 - 1 / Real.log lam) * (Real.log lam - Real.log (Real.log lam)) =
      Real.log lam - Real.log (Real.log lam) - 1 + Real.log (Real.log lam) / Real.log lam := by
    field_simp [hlog_pos.ne']; ring
  have hpos_quot : 0 ≤ Real.log (Real.log lam) / Real.log lam := by positivity
  have hcoef_ge : 2 * Real.log lam - 3 * Real.log (Real.log lam) + 2 ≤
      2 * ((1 - 1 / Real.log lam) * (Real.log lam - Real.log (Real.log lam))) := by
    rw [halg_in]; linarith
  have hmul_sq := mul_le_mul_of_nonneg_right hcoef_ge (by positivity : 0 ≤ Real.sqrt n / lam)
  have hrew1 : (2 * Real.log lam - 3 * Real.log (Real.log lam) + 2) * (Real.sqrt n / lam) =
      (2 * Real.log lam - 3 * Real.log (Real.log lam) + 2) / lam * Real.sqrt n := by ring
  have hrew2 : 2 * ((1 - 1 / Real.log lam) * (Real.log lam - Real.log (Real.log lam))) *
      (Real.sqrt n / lam) - 2 * (Real.log lam - Real.log (Real.log lam)) =
      2 * (Real.sqrt n / lam * (1 - 1 / Real.log lam) - 1) *
        (Real.log lam - Real.log (Real.log lam)) := by ring
  linarith

/-- Uniform quantitative Dixmier–Nicolas lower bound on truncated large-part intervals: for every
$\varepsilon > 0$, there exists $\lambda_0 \ge e^e$ depending only on $\varepsilon$ such that for
every compact range $[\lambda_1, \lambda_2] \subseteq [\lambda_0, \infty)$, there exists
$N_1 \in \mathbb{N}$ such that for all $\lambda \in [\lambda_1, \lambda_2]$ and all $n > N_1$,
$p_{\{\lceil \lambda \sqrt{n} \rceil, \dots, \lfloor \varepsilon n \rfloor\}}(n) \ge 1$ and
$\log p_{\{\lceil \lambda \sqrt{n} \rceil, \dots, \lfloor \varepsilon n \rfloor\}}(n) \ge
\frac{2 \log \lambda - 3 \log \log \lambda}{\lambda} \sqrt{n}$. -/
theorem exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul_uniform {ε : ℝ} (hε0 : 0 < ε) :
    ∃ lam₀ ≥ Real.exp (Real.exp 1), ∀ {lam₁ lam₂ : ℝ}, lam₀ ≤ lam₁ → lam₁ ≤ lam₂ →
      ∃ N₁ : ℕ, ∀ ⦃lam : ℝ⦄, lam₁ ≤ lam → lam ≤ lam₂ → ∀ n > N₁,
        1 ≤ restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ ⌊ε * n⌋₊) n ∧
        (2 * Real.log lam - 3 * Real.log (Real.log lam)) / lam * Real.sqrt n ≤
          Real.log (restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ ⌊ε * n⌋₊) n : ℝ) := by
  let lam₀ : ℝ := max (Real.exp (Real.exp 4)) (Real.exp (2 / ε))
  have hlam0_ge : Real.exp (Real.exp 1) ≤ lam₀ :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num))).trans (le_max_left _ _)
  refine ⟨lam₀, hlam0_ge, fun {lam₁ lam₂} hlam1 hlam12 ↦ ?_⟩
  have hlam2_pos : 0 < lam₂ :=
    (Real.exp_pos _).trans_le ((le_max_left _ _).trans (hlam1.trans hlam12))
  let B₁ : ℝ := max (4 * lam₂) (2 * (Real.log lam₂ + 1))
  let B₂ : ℝ := max (2 * (2 * lam₂ + 1) / ε)
    (lam₂ * max 0 (2 * Real.log lam₂ - 1 - 2 * Real.log (1 / (2 * lam₂))))
  obtain ⟨N₁, hN₁⟩ := exists_nat_threshold_sqrt (max B₁ B₂)
  refine ⟨N₁, fun lam hlo hhi n hn ↦ ?_⟩
  obtain ⟨hn1, hsq_ge_B⟩ := hN₁ n hn
  have hsq_ge_B1 : B₁ ≤ Real.sqrt n := (le_max_left _ _).trans hsq_ge_B
  have hsq_ge_B2 : B₂ ≤ Real.sqrt n := (le_max_right _ _).trans hsq_ge_B
  have hlam_ge_e4 : Real.exp (Real.exp 4) ≤ lam := (le_max_left _ _).trans (hlam1.trans hlo)
  have hlam_ge_eps : Real.exp (2 / ε) ≤ lam := (le_max_right _ _).trans (hlam1.trans hlo)
  have hlam_pos : 0 < lam := (Real.exp_pos _).trans_le hlam_ge_e4
  have hlam_gt1 : 1 < lam :=
    (by simpa using Real.exp_lt_exp.mpr (Real.exp_pos 4) : (1 : ℝ) < Real.exp (Real.exp 4)).trans_le
      hlam_ge_e4
  have hlog_lam_ge_e4 : Real.exp 4 ≤ Real.log lam := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlam_ge_e4
  have hlog_lam_ge5 : 5 ≤ Real.log lam :=
    (by linarith [Real.add_one_le_exp (4 : ℝ)] : (5 : ℝ) ≤ Real.exp 4).trans hlog_lam_ge_e4
  have hlog_lam_pos : 0 < Real.log lam := by linarith
  have hlog_log_ge4 : 4 ≤ Real.log (Real.log lam) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hlog_lam_ge_e4
  have hinv_log_le_eps : 1 / (Real.log lam + 1) ≤ ε / 2 := by
    have hlog_eps : 2 / ε ≤ Real.log lam := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlam_ge_eps
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith [(div_le_iff₀ hε0).mp hlog_eps]
  set α : ℝ := 1 / (lam * (1 + 1 / Real.log lam))
  have hα_eq : α = Real.log lam / (lam * (Real.log lam + 1)) := by
    dsimp only [α]
    field_simp [hlam_pos.ne', hlog_lam_pos.ne', (show Real.log lam + 1 ≠ 0 by linarith)]
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hα_lo : 1 / (2 * lam₂) ≤ α := by
    dsimp only [α]; refine one_div_le_one_div_of_le (by positivity) ?_
    have hdiv : 1 / Real.log lam ≤ 1 := by rw [div_le_one hlog_lam_pos]; linarith
    have h1 : 1 + 1 / Real.log lam ≤ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left h1 hlam_pos.le).trans (by linarith)
  have hα_lt1 : α < 1 := by
    dsimp only [α]; rw [div_lt_one (by positivity)]
    have : 0 < 1 / Real.log lam := by positivity
    nlinarith
  have hk2 : 2 ≤ ⌊α * Real.sqrt n⌋₊ := Nat.le_floor <| by
    calc ((2 : ℕ) : ℝ) = (1 / (2 * lam₂)) * (4 * lam₂) := by push_cast; field_simp; ring
      _ ≤ α * Real.sqrt n :=
          mul_le_mul hα_lo ((le_max_left _ _).trans hsq_ge_B1) (by positivity) hα_pos.le
  have hlog_lam_le2 : Real.log lam ≤ Real.log lam₂ := Real.log_le_log hlam_pos hhi
  have hsq_ge_2log : 2 * (Real.log lam + 1) ≤ Real.sqrt n := by
    linarith [(le_max_right _ _).trans hsq_ge_B1]
  obtain ⟨hd_add, hkd_lt, hk_le_m', hU_le, hX_le_m'1⟩ :=
    dixmier_nicolas_interval_bounds hε0 hlam_gt1 hhi hlog_lam_pos hinv_log_le_eps hn1
      hsq_ge_2log ((le_max_left _ _).trans hsq_ge_B2) hα_eq hα_lt1 hk2
  set L := ⌈lam * Real.sqrt n⌉₊
  set U := ⌊ε * n⌋₊
  set k := ⌊α * Real.sqrt n⌋₊
  set d := L - 1
  set m' := n - k * d
  set X : ℝ := (n : ℝ) / (2 * (Real.log lam + 1))
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hX_pos : 0 < X := by positivity
  have hcnt_ge : exactPartsCount k m' ≤ restrictedCount (Set.Icc L U) n := by
    rw [← hd_add]; exact exactPartsCount_sub_le_restrictedCount_Icc hkd_lt hU_le
  obtain ⟨hexact_pos, hlog_raw⟩ := log_exactPartsCount_ge_of_le hk2 hk_le_m' hX_pos hX_le_m'1
  refine ⟨hexact_pos.trans hcnt_ge, ?_⟩
  have hlog_cnt :
      Real.log (exactPartsCount k m' : ℝ) ≤ Real.log (restrictedCount (Set.Icc L U) n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hcnt_ge)
  have hprod_main := dixmier_nicolas_log_prod_ge hlam_pos hlog_lam_pos hlog_log_ge4 hn1 hk2 hα_eq
    (Nat.floor_le (by positivity)) (Nat.sub_one_lt_floor _)
  have hlog_eX_le : Real.log (Real.exp 1 * X) ≤ 1 + Real.log n := by
    have hX_le_n : X ≤ (n : ℝ) :=
      _root_.div_le_self (Nat.cast_nonneg n) (by linarith : (1 : ℝ) ≤ 2 * (Real.log lam + 1))
    exact (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hX_le_n (Real.exp_pos 1).le)).trans_eq
        (by rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp])
  have hlog_n_le := log_nat_le_mul_sqrt (c := 1 / (2 * lam₂)) (by positivity) hn1
  have h2_lam : (2 / lam₂) * Real.sqrt n ≤ (2 / lam) * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hlam_pos hhi) hsq_pos.le
  have hexcess :
      2 * Real.log lam₂ - 1 - 2 * Real.log (1 / (2 * lam₂)) ≤ (1 / lam₂) * Real.sqrt n := by
    have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hsq_ge_B2)
      (by positivity : 0 ≤ 1 / lam₂)
    rw [← mul_assoc, one_div_mul_cancel hlam2_pos.ne', one_mul] at hmul
    linarith [le_max_right 0 (2 * Real.log lam₂ - 1 - 2 * Real.log (1 / (2 * lam₂)))]
  have hsplit : (2 * Real.log lam - 3 * Real.log (Real.log lam) + 2) / lam * Real.sqrt n =
      (2 * Real.log lam - 3 * Real.log (Real.log lam)) / lam * Real.sqrt n +
        (2 / lam) * Real.sqrt n := by ring
  have h2c : 2 * (1 / (2 * lam₂)) * Real.sqrt n = (1 / lam₂) * Real.sqrt n := by ring
  have h2_eq : (2 / lam₂) * Real.sqrt n = 2 * ((1 / lam₂) * Real.sqrt n) := by ring
  linarith

/-- Pointwise quantitative Dixmier–Nicolas lower bound on truncated large-part intervals: for every
$\varepsilon > 0$, there exists $\lambda_0 \ge e^e$ depending only on $\varepsilon$ such that for
every $\lambda \ge \lambda_0$, there exists $N_1 \in \mathbb{N}$ such that for all $n > N_1$,
$p_{\{\lceil \lambda \sqrt{n} \rceil, \dots, \lfloor \varepsilon n \rfloor\}}(n) \ge 1$ and
$\log p_{\{\lceil \lambda \sqrt{n} \rceil, \dots, \lfloor \varepsilon n \rfloor\}}(n) \ge
\frac{2 \log \lambda - 3 \log \log \lambda}{\lambda} \sqrt{n}$. -/
theorem exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul {ε : ℝ} (hε0 : 0 < ε) :
    ∃ lam₀ ≥ Real.exp (Real.exp 1), ∀ ⦃lam : ℝ⦄, lam₀ ≤ lam →
      ∃ N₁ : ℕ, ∀ n > N₁,
        1 ≤ restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ ⌊ε * n⌋₊) n ∧
        (2 * Real.log lam - 3 * Real.log (Real.log lam)) / lam * Real.sqrt n ≤
          Real.log (restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ ⌊ε * n⌋₊) n : ℝ) := by
  obtain ⟨lam₀, hlam0, hunif⟩ := exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul_uniform hε0
  refine ⟨lam₀, hlam0, fun lam hlam ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hunif hlam le_rfl
  exact ⟨N₁, hN₁ le_rfl le_rfl⟩

/-! ### Concrete non-vacuity and separation witness -/

/-- Concrete non-vacuity and separation witness on `ℕ`: there are `2` partitions of `6` with parts
in `{2, 3}` (`3 + 3` and `2 + 2 + 2`), `0` partitions of `1` with parts in `{2, 3}`, and `2`
partitions of `5` into `2` parts (`4 + 1` and `3 + 2`). -/
theorem restricted_nonvacuity_witness :
    restrictedCount {2, 3} 6 = 2 ∧
      restrictedCount {2, 3} 1 = 0 ∧
      exactPartsCount 2 5 = 2 := by
  have hdisj : Disjoint (({2} : Set ℕ) \ {0}) (({3} : Set ℕ) \ {0}) := by
    rw [Set.disjoint_left]; rintro x ⟨hx2, _⟩ ⟨hx3, _⟩
    rw [Set.mem_singleton_iff] at hx2 hx3; omega
  have h23 : ({2, 3} : Set ℕ) = {2} ∪ {3} := by ext x; simp; tauto
  have h6 : restrictedCount {2, 3} 6 = 2 := by
    rw [h23, restrictedCount_union_eq_sum hdisj 6]
    simp only [restrictedCount_singleton (by decide : 1 ≤ 2),
      restrictedCount_singleton (by decide : 1 ≤ 3)]
    decide
  have h1 : restrictedCount {2, 3} 1 = 0 := by
    rw [h23, restrictedCount_union_eq_sum hdisj 1]
    simp only [restrictedCount_singleton (by decide : 1 ≤ 2),
      restrictedCount_singleton (by decide : 1 ≤ 3)]
    decide
  have h5 : exactPartsCount 2 5 = 2 := by
    have heq := (restrictedCount_Icc_one_eq_exactPartsCount (by decide : 1 ≤ 2) 3).symm
    have hIcc : Set.Icc 1 2 = insert 1 ({2} : Set ℕ) := by
      ext x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    rw [show (5 : ℕ) = 3 + 2 from rfl, heq, hIcc,
      restrictedCount_insert_one_eq_sum (by simp : (1 : ℕ) ∉ ({2} : Set ℕ)) 3]
    simp only [restrictedCount_singleton (by decide : 1 ≤ 2)]
    decide
  exact ⟨h6, h1, h5⟩

end Nat.Partition
