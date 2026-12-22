module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restricted 3-Partition, 4-Restricted 3-Partition, and Unary List Complexity

Formalizes the canonical prefix-free unary list encoding
`Computability.encodeRestrictedThreePartition`,
the distinct-element `Restricted-3-Partition` and `4-Restricted-3-Partition` decision problems
(`Computability.RestrictedThreePartition.IsWellFormed`,
`Computability.RestrictedThreePartition.IsFourRestricted`,
`Computability.RestrictedThreePartition.IsPartitionable`,
`Computability.restrictedThreePartitionLanguage`,
`Computability.fourRestrictedThreePartitionLanguage`), concrete yes/no non-vacuity witnesses,
unconditional $\mathrm{NP}$-membership, and the polynomial-time many-one reduction
`Restricted-3-Partition` $\le^p_m$ `4-Restricted-3-Partition` via scaling by $4$.

## Main declarations

- `Computability.encodeRestrictedThreePartition`,
  `Computability.encodeRestrictedThreePartition_def`,
  `Computability.encodeRestrictedThreePartition_injective`,
  `Computability.length_encodeRestrictedThreePartition`:
  prefix-free unary list encoding with length header `(xs.length :: xs).flatMap encodeUnaryNat`.
- `Computability.RestrictedThreePartition.targetSum`,
  `Computability.RestrictedThreePartition.IsWellFormed`,
  `Computability.RestrictedThreePartition.IsFourRestricted`,
  `Computability.RestrictedThreePartition.IsPartitionable`: well-formedness, $4$-divisibility,
  and $3$-partitionability into $n / 3$ disjoint $3$-element subsets summing to $T$.
- `Computability.restrictedThreePartitionLanguage`,
  `Computability.fourRestrictedThreePartitionLanguage`, concrete yes/no witnesses
  (`yesWitnessRestricted`, `noWitnessRestricted`, `yesWitnessFourRestricted`,
  `noWitnessFourRestricted`).
- `Computability.restrictedThreePartitionLanguage_inNP`,
  `Computability.fourRestrictedThreePartitionLanguage_inNP`: unconditional $\mathrm{NP}$
  membership via finite-alphabet polynomial-time verification.
- `Computability.polyTimeManyOneReducible_restrictedThreePartition_fourRestricted`:
  polynomial-time reduction `xs ↦ xs.map (4 * ·)`.

## References

* Thomas Garrison, Marijn J. H. Heule, Bernardo Subercaseaux, *PackIt! Gamified Rectangle
  Packing*, arXiv:2403.12195 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Prefix-Free Unary List Encoding -/

/-- Canonical prefix-free unary bit-string encoding of a natural-number list `xs : List ℕ`:
encodes `xs.length` followed by all entries using `encodeUnaryNat` (`1^k 0`). -/
def encodeRestrictedThreePartition (xs : List ℕ) : List Bool :=
  (xs.length :: xs).flatMap encodeUnaryNat

/-- Definitional unfolding of `Computability.encodeRestrictedThreePartition`. -/
lemma encodeRestrictedThreePartition_def (xs : List ℕ) :
    encodeRestrictedThreePartition xs = (xs.length :: xs).flatMap encodeUnaryNat := rfl

/-- Exact bit-length of `encodeRestrictedThreePartition xs`:
`(xs.length + 1) + xs.sum + xs.length`. -/
@[simp, grind =] lemma length_encodeRestrictedThreePartition (xs : List ℕ) :
    (encodeRestrictedThreePartition xs).length = 2 * xs.length + 1 + xs.sum := by
  induction xs with
  | nil => simp [encodeRestrictedThreePartition_def, encodeUnaryNat_def]
  | cons a xs ih =>
    simp only [encodeRestrictedThreePartition_def, List.flatMap_cons, List.length_append,
      length_encodeUnaryNat, List.length_cons, List.sum_cons] at ih ⊢
    omega

/-- The length of `xs` is strictly less than `(encodeRestrictedThreePartition xs).length`. -/
lemma length_lt_length_encodeRestrictedThreePartition (xs : List ℕ) :
    xs.length < (encodeRestrictedThreePartition xs).length := by
  rw [length_encodeRestrictedThreePartition]; omega

/-- The sum of `xs` is strictly less than `(encodeRestrictedThreePartition xs).length`. -/
lemma sum_lt_length_encodeRestrictedThreePartition (xs : List ℕ) :
    xs.sum < (encodeRestrictedThreePartition xs).length := by
  rw [length_encodeRestrictedThreePartition]; omega

/-- Token `0` of `encodeRestrictedThreePartition xs` is `xs.length`. -/
@[simp, grind =] lemma nthUnaryToken_encodeRestrictedThreePartition_zero (xs : List ℕ) :
    nthUnaryToken (encodeRestrictedThreePartition xs) 0 = xs.length := by
  rw [encodeRestrictedThreePartition_def, nthUnaryToken_flatMap_encodeUnaryNat]; rfl

/-- Token `r + 1` of `encodeRestrictedThreePartition xs` is `xs.getD r 0`. -/
@[simp, grind =] lemma nthUnaryToken_encodeRestrictedThreePartition_succ (xs : List ℕ) (r : ℕ) :
    nthUnaryToken (encodeRestrictedThreePartition xs) (r + 1) = xs.getD r 0 := by
  rw [encodeRestrictedThreePartition_def, nthUnaryToken_flatMap_encodeUnaryNat]; rfl

/-- `encodeRestrictedThreePartition` is injective on `List ℕ`. -/
theorem encodeRestrictedThreePartition_injective :
    Function.Injective encodeRestrictedThreePartition := by
  intro xs ys h
  have hlen : xs.length = ys.length := by
    simpa [nthUnaryToken_encodeRestrictedThreePartition_zero] using
      congrArg (fun L ↦ nthUnaryToken L 0) h
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have htok := congrArg (fun L ↦ nthUnaryToken L (i + 1)) h
  simp only [nthUnaryToken_encodeRestrictedThreePartition_succ, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, Option.getD_some] at htok
  exact htok

/-! ### Section 2: Restricted 3-Partition and 4-Restricted 3-Partition -/

namespace RestrictedThreePartition

/-- Target triple sum $T(\mathcal{A}) := (\sum_{a \in \mathcal{A}} a) / (|\mathcal{A}| / 3)$. -/
def targetSum (xs : List ℕ) : ℕ := xs.sum / (xs.length / 3)

/-- Definitional unfolding of `RestrictedThreePartition.targetSum`. -/
lemma targetSum_def (xs : List ℕ) : targetSum xs = xs.sum / (xs.length / 3) := rfl

/-- Well-formedness of a `Restricted-3-Partition` instance: a nonempty duplicate-free list `xs`
of length divisible by `3` whose average triple sum $T$ divides `xs.sum` and satisfies the strict
bound $T / 4 < a < T / 2$ (expressed exactly in $\mathbb{N}$ as $T < 4 a$ and $2 a < T$) for
every $a \in xs$. -/
def IsWellFormed (xs : List ℕ) : Prop :=
  0 < xs.length ∧ xs.length % 3 = 0 ∧ xs.Nodup ∧ (xs.length / 3) ∣ xs.sum ∧
    ∀ a ∈ xs, targetSum xs < 4 * a ∧ 2 * a < targetSum xs

/-- Definitional unfolding of `RestrictedThreePartition.IsWellFormed`. -/
lemma isWellFormed_def (xs : List ℕ) :
    IsWellFormed xs = (0 < xs.length ∧ xs.length % 3 = 0 ∧ xs.Nodup ∧
      (xs.length / 3) ∣ xs.sum ∧
      ∀ a ∈ xs, targetSum xs < 4 * a ∧ 2 * a < targetSum xs) := rfl

/-- Equivalence characterization of `RestrictedThreePartition.IsWellFormed`. -/
@[simp, grind =] lemma wellFormed_iff {xs : List ℕ} :
    IsWellFormed xs ↔ 0 < xs.length ∧ xs.length % 3 = 0 ∧ xs.Nodup ∧
      (xs.length / 3) ∣ xs.sum ∧
      ∀ a ∈ xs, targetSum xs < 4 * a ∧ 2 * a < targetSum xs := Iff.rfl

/-- Decidability of `RestrictedThreePartition.IsWellFormed`. -/
instance instDecidableIsWellFormed (xs : List ℕ) : Decidable (IsWellFormed xs) :=
  inferInstanceAs (Decidable (0 < xs.length ∧ xs.length % 3 = 0 ∧ xs.Nodup ∧
    (xs.length / 3) ∣ xs.sum ∧ ∀ a ∈ xs, targetSum xs < 4 * a ∧ 2 * a < targetSum xs))

/-- Well-formedness implies length at least `3`. -/
lemma three_le_length_of_isWellFormed {xs : List ℕ} (h : IsWellFormed xs) : 3 ≤ xs.length := by
  have := h.1; have := h.2.1; omega

/-- For any well-formed instance, `(xs.length / 3) * targetSum xs = xs.sum`. -/
lemma groups_mul_targetSum_eq {xs : List ℕ} (h : IsWellFormed xs) :
    (xs.length / 3) * targetSum xs = xs.sum :=
  Nat.mul_div_cancel' h.2.2.2.1

/-- For any well-formed instance, `0 < targetSum xs`. -/
lemma targetSum_pos_of_isWellFormed {xs : List ℕ} (h : IsWellFormed xs) : 0 < targetSum xs := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos h.1
  have hbd := h.2.2.2.2 a ha
  omega

/-- Every member of a well-formed instance is strictly positive. -/
lemma pos_of_mem_of_isWellFormed {xs : List ℕ} (h : IsWellFormed xs) {a : ℕ} (ha : a ∈ xs) :
    0 < a := by
  have ht := targetSum_pos_of_isWellFormed h
  have hbd := h.2.2.2.2 a ha
  omega

/-- Additional restriction requiring every element to be a multiple of `4`. -/
def IsFourRestricted (xs : List ℕ) : Prop :=
  IsWellFormed xs ∧ ∀ a ∈ xs, 4 ∣ a

/-- Definitional unfolding of `RestrictedThreePartition.IsFourRestricted`. -/
lemma isFourRestricted_def (xs : List ℕ) :
    IsFourRestricted xs = (IsWellFormed xs ∧ ∀ a ∈ xs, 4 ∣ a) := rfl

/-- Equivalence characterization of `RestrictedThreePartition.IsFourRestricted`. -/
@[simp, grind =] lemma isFourRestricted_iff {xs : List ℕ} :
    IsFourRestricted xs ↔ IsWellFormed xs ∧ ∀ a ∈ xs, 4 ∣ a := Iff.rfl

/-- Decidability of `RestrictedThreePartition.IsFourRestricted`. -/
instance instDecidableIsFourRestricted (xs : List ℕ) : Decidable (IsFourRestricted xs) :=
  inferInstanceAs (Decidable (IsWellFormed xs ∧ ∀ a ∈ xs, 4 ∣ a))

/-- Partitionability of `xs` into `xs.length / 3` pairwise disjoint `3`-element subsets, each
summing to `targetSum xs`. -/
def IsPartitionable (xs : List ℕ) : Prop :=
  ∃ S : Fin (xs.length / 3) → Finset ℕ,
    Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) ∧
    (∀ j : Fin (xs.length / 3), (S j).card = 3 ∧ (S j).sum id = targetSum xs) ∧
    (∀ a : ℕ, a ∈ xs ↔ ∃ j : Fin (xs.length / 3), a ∈ S j)

/-- Definitional unfolding of `RestrictedThreePartition.IsPartitionable`. -/
lemma isPartitionable_def (xs : List ℕ) :
    IsPartitionable xs = (∃ S : Fin (xs.length / 3) → Finset ℕ,
      Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) ∧
      (∀ j : Fin (xs.length / 3), (S j).card = 3 ∧ (S j).sum id = targetSum xs) ∧
      (∀ a : ℕ, a ∈ xs ↔ ∃ j : Fin (xs.length / 3), a ∈ S j)) := rfl

/-- Equivalence characterization of `RestrictedThreePartition.IsPartitionable`. -/
@[simp, grind =] lemma isPartitionable_iff {xs : List ℕ} :
    IsPartitionable xs ↔ ∃ S : Fin (xs.length / 3) → Finset ℕ,
      Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) ∧
      (∀ j : Fin (xs.length / 3), (S j).card = 3 ∧ (S j).sum id = targetSum xs) ∧
      (∀ a : ℕ, a ∈ xs ↔ ∃ j : Fin (xs.length / 3), a ∈ S j) := Iff.rfl

/-- Assignment-function characterization of `IsPartitionable` for well-formed lists:
a partition into `3`-element subsets of sum `targetSum xs` exists iff there is a bucket
assignment `p : Fin xs.length → Fin (xs.length / 3)` where every bucket receives `3` indices and
total weight `targetSum xs`. -/
theorem isPartitionable_iff_exists_assign {xs : List ℕ} (hwf : IsWellFormed xs) :
    IsPartitionable xs ↔
      ∃ p : Fin xs.length → Fin (xs.length / 3),
        ∀ j : Fin (xs.length / 3),
          ((Finset.univ : Finset (Fin xs.length)).filter fun i ↦ p i = j).card = 3 ∧
          (∑ i ∈ (Finset.univ : Finset (Fin xs.length)).filter (fun i ↦ p i = j), xs[i.val]) =
            targetSum xs := by
  have hnodup := hwf.2.2.1
  constructor
  · rintro ⟨S, hdisj, hcard_sum, hcov⟩
    have hex : ∀ i : Fin xs.length, ∃ j : Fin (xs.length / 3), xs[i.val] ∈ S j :=
      fun i ↦ (hcov xs[i.val]).mp (List.getElem_mem i.isLt)
    choose p hp using hex
    refine ⟨p, fun j ↦ ?_⟩
    have himg : ((Finset.univ : Finset (Fin xs.length)).filter fun i ↦ p i = j).image
        (fun i : Fin xs.length ↦ xs[i.val]) = S j := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl, rfl⟩; exact hp i
      · intro ha
        have hmem : a ∈ xs := (hcov a).mpr ⟨j, ha⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
        refine ⟨⟨i, hi⟩, ?_, rfl⟩
        by_contra hne
        exact (Finset.disjoint_left.mp (hdisj hne) (hp ⟨i, hi⟩) ha)
    have hinj : Set.InjOn (fun i : Fin xs.length ↦ xs[i.val])
        (((Finset.univ : Finset (Fin xs.length)).filter fun i ↦ p i = j) : Set (Fin xs.length)) :=
      fun i₁ _ i₂ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h)
    refine ⟨?_, ?_⟩
    · rw [← Finset.card_image_of_injOn hinj, himg]; exact (hcard_sum j).1
    · have hsum : ∑ i ∈ (Finset.univ : Finset (Fin xs.length)).filter (fun i ↦ p i = j),
          (fun i : Fin xs.length ↦ xs[i.val]) i = (S j).sum id := by
        rw [← himg, Finset.sum_image (fun i₁ hi₁ i₂ hi₂ h ↦ hinj hi₁ hi₂ h)]
        rfl
      rw [hsum, (hcard_sum j).2]
  · rintro ⟨p, hp⟩
    let S (j : Fin (xs.length / 3)) : Finset ℕ :=
      ((Finset.univ : Finset (Fin xs.length)).filter fun i ↦ p i = j).image
        (fun i : Fin xs.length ↦ xs[i.val])
    refine ⟨S, fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_, fun j ↦ ?_,
      fun a ↦ ?_⟩
    · simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      rcases ha₁ with ⟨i₁, rfl, rfl⟩
      rcases ha₂ with ⟨i₂, hi₂, hget⟩
      have heq : i₁ = i₂ := Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hget.symm)
      subst heq
      exact hne hi₂
    · have hinj : Set.InjOn (fun i : Fin xs.length ↦ xs[i.val])
          (((Finset.univ : Finset (Fin xs.length)).filter fun i ↦ p i = j) :
            Set (Fin xs.length)) :=
        fun i₁ _ i₂ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h)
      refine ⟨?_, ?_⟩
      · dsimp only [S]; rw [Finset.card_image_of_injOn hinj]; exact (hp j).1
      · dsimp only [S]; rw [Finset.sum_image (fun i₁ hi₁ i₂ hi₂ h ↦ hinj hi₁ hi₂ h)]
        exact (hp j).2
    · simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        exact ⟨p ⟨i, hi⟩, ⟨i, hi⟩, rfl, rfl⟩
      · rintro ⟨j, i, _, rfl⟩
        exact List.getElem_mem i.isLt

private lemma sum_map_four_mul (xs : List ℕ) : (xs.map (4 * ·)).sum = 4 * xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, mul_add]

private lemma targetSum_map_four_mul {xs : List ℕ} (hdiv : (xs.length / 3) ∣ xs.sum) :
    targetSum (xs.map (4 * ·)) = 4 * targetSum xs := by
  rw [targetSum_def, targetSum_def, List.length_map, sum_map_four_mul]
  rcases hdiv with ⟨q, hq⟩
  by_cases hk : xs.length / 3 = 0
  · simp [hk]
  · rw [hq, mul_left_comm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]

/-- If `xs` is well-formed, scaling by `4` preserves `IsWellFormed`. -/
lemma isWellFormed_map_four_mul {xs : List ℕ} (h : IsWellFormed xs) :
    IsWellFormed (xs.map (4 * ·)) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1,
    (List.nodup_map_iff (f := (4 * ·)) (fun _ _ heq ↦ Nat.mul_left_cancel (by decide) heq)).mpr
      h.2.2.1,
    by rw [List.length_map, sum_map_four_mul]; exact dvd_mul_of_dvd_right h.2.2.2.1 4,
    fun b hb ↦ ?_⟩
  rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
  rw [targetSum_map_four_mul h.2.2.2.1]
  have hbd := h.2.2.2.2 a ha
  omega

/-- If `xs.map (4 * ·)` satisfies `IsWellFormed` and `IsPartitionable`, then `xs` satisfies
`IsWellFormed`. -/
lemma isWellFormed_of_map_four_mul {xs : List ℕ}
    (hwf : IsWellFormed (xs.map (4 * ·))) (hpart : IsPartitionable (xs.map (4 * ·))) :
    IsWellFormed xs := by
  have hk_pos : 0 < xs.length / 3 := by
    have h1 := hwf.1; have h2 := hwf.2.1; rw [List.length_map] at h1 h2; omega
  rcases hpart with ⟨S, _, hcs, hcov⟩
  let j0 : Fin ((xs.map (4 * ·)).length / 3) := ⟨0, by rw [List.length_map]; exact hk_pos⟩
  have h4T : 4 ∣ targetSum (xs.map (4 * ·)) := by
    rw [← (hcs j0).2]
    refine Finset.dvd_sum fun b hb ↦ ?_
    have hmem : b ∈ xs.map (4 * ·) := (hcov b).mpr ⟨j0, hb⟩
    rcases List.mem_map.mp hmem with ⟨a, _, rfl⟩
    exact dvd_mul_right 4 a
  rcases h4T with ⟨T0, hT0⟩
  have hmul : (xs.length / 3) * T0 = xs.sum := by
    have hgs := groups_mul_targetSum_eq hwf
    rw [List.length_map, sum_map_four_mul, hT0] at hgs
    have h4 : 4 * ((xs.length / 3) * T0) = 4 * xs.sum := by linarith
    exact Nat.mul_left_cancel (by decide) h4
  have hdiv : (xs.length / 3) ∣ xs.sum := ⟨T0, hmul.symm⟩
  refine ⟨by simpa using hwf.1, by simpa using hwf.2.1,
    (List.nodup_map_iff (f := (4 * ·)) (fun _ _ heq ↦ Nat.mul_left_cancel (by decide) heq)).mp
      hwf.2.2.1, hdiv, fun a ha ↦ ?_⟩
  have hbd := hwf.2.2.2.2 (4 * a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  rw [targetSum_map_four_mul hdiv] at hbd
  omega

/-- Exact scaling equivalence for `IsPartitionable` on well-formed lists. -/
theorem isPartitionable_map_four_mul_iff {xs : List ℕ} (h : IsWellFormed xs) :
    IsPartitionable (xs.map (4 * ·)) ↔ IsPartitionable xs := by
  have hk_eq : (xs.map (4 * ·)).length / 3 = xs.length / 3 := by rw [List.length_map]
  constructor
  · rintro ⟨S, hdisj, hcs, hcov⟩
    let e : Fin (xs.length / 3) ≃ Fin ((xs.map (4 * ·)).length / 3) :=
      Fin.castOrderIso hk_eq.symm |>.toEquiv
    let S' (j : Fin (xs.length / 3)) : Finset ℕ := (S (e j)).image (· / 4)
    refine ⟨S', fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_,
      fun j ↦ ?_, fun a ↦ ?_⟩
    · rcases Finset.mem_image.mp ha₁ with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨b₂, hb₂, hbEq⟩
      obtain ⟨a₁, _, rfl⟩ := List.mem_map.mp ((hcov b₁).mpr ⟨e j₁, hb₁⟩)
      obtain ⟨a₂, _, rfl⟩ := List.mem_map.mp ((hcov b₂).mpr ⟨e j₂, hb₂⟩)
      have haEq : a₁ = a₂ := by omega
      subst haEq
      exact Finset.disjoint_left.mp (hdisj (fun heq ↦ hne (e.injective heq))) hb₁ hb₂
    · have hinj : Set.InjOn (· / 4) (S (e j) : Set ℕ) := fun b₁ hb₁ b₂ hb₂ heq ↦ by
        obtain ⟨a₁, _, rfl⟩ := List.mem_map.mp ((hcov b₁).mpr ⟨e j, hb₁⟩)
        obtain ⟨a₂, _, rfl⟩ := List.mem_map.mp ((hcov b₂).mpr ⟨e j, hb₂⟩)
        dsimp only at heq
        omega
      have hcard : (S' j).card = 3 := by
        dsimp only [S']; rw [Finset.card_image_of_injOn hinj]; exact (hcs (e j)).1
      have hsum4 : 4 * (S' j).sum id = (S (e j)).sum id := by
        dsimp only [S']; rw [Finset.sum_image (fun b₁ hb₁ b₂ hb₂ heq ↦ hinj hb₁ hb₂ heq),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp ((hcov b).mpr ⟨e j, hb⟩)
        simp only [id]; omega
      refine ⟨hcard, ?_⟩
      have hsj := (hcs (e j)).2
      rw [targetSum_map_four_mul h.2.2.2.1] at hsj
      omega
    · constructor
      · intro ha
        rcases (hcov (4 * a)).mp (List.mem_map.mpr ⟨a, ha, rfl⟩) with ⟨j, hj⟩
        refine ⟨e.symm j, Finset.mem_image.mpr ⟨4 * a, ?_, by omega⟩⟩
        simpa [e] using hj
      · rintro ⟨j, hj⟩
        rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ((hcov b).mpr ⟨e j, hb⟩)
        simpa using ha'
  · rintro ⟨S, hdisj, hcs, hcov⟩
    let e : Fin ((xs.map (4 * ·)).length / 3) ≃ Fin (xs.length / 3) :=
      Fin.castOrderIso hk_eq |>.toEquiv
    let S' (j : Fin ((xs.map (4 * ·)).length / 3)) : Finset ℕ := (S (e j)).image (4 * ·)
    refine ⟨S', fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ ?_,
      fun j ↦ ?_, fun b ↦ ?_⟩
    · rcases Finset.mem_image.mp hb₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨a₂, ha₂, haEq⟩
      have : a₁ = a₂ := by omega
      subst this
      exact Finset.disjoint_left.mp (hdisj (fun heq ↦ hne (e.injective heq))) ha₁ ha₂
    · have hinj : Set.InjOn (4 * ·) (S (e j) : Set ℕ) := fun _ _ _ _ heq ↦ by
        dsimp only at heq; omega
      refine ⟨by dsimp only [S']; rw [Finset.card_image_of_injOn hinj]; exact (hcs (e j)).1, ?_⟩
      dsimp only [S']
      rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ heq ↦ hinj ha₁ ha₂ heq),
        targetSum_map_four_mul h.2.2.2.1, ← (hcs (e j)).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ rfl
    · constructor
      · intro hb
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        rcases (hcov a).mp ha with ⟨j, hj⟩
        refine ⟨e.symm j, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
        simpa [e] using hj
      · rintro ⟨j, hj⟩
        rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
        exact List.mem_map.mpr ⟨a, (hcov a).mpr ⟨e j, ha⟩, rfl⟩

end RestrictedThreePartition

/-! ### Section 3: Languages and Concrete Yes/No Witnesses -/

/-- The canonical `Restricted-3-Partition` decision language over `List ℕ`. -/
def restrictedThreePartitionLanguage : Set (List ℕ) :=
  {xs | RestrictedThreePartition.IsWellFormed xs ∧ RestrictedThreePartition.IsPartitionable xs}

/-- Definitional unfolding of `Computability.restrictedThreePartitionLanguage`. -/
lemma restrictedThreePartitionLanguage_def :
    restrictedThreePartitionLanguage =
      {xs : List ℕ | RestrictedThreePartition.IsWellFormed xs ∧
        RestrictedThreePartition.IsPartitionable xs} := rfl

/-- Membership characterization for `Computability.restrictedThreePartitionLanguage`. -/
@[simp, grind =] lemma mem_restrictedThreePartitionLanguage_iff {xs : List ℕ} :
    xs ∈ restrictedThreePartitionLanguage ↔
      RestrictedThreePartition.IsWellFormed xs ∧ RestrictedThreePartition.IsPartitionable xs :=
  Iff.rfl

/-- The canonical `4-Restricted-3-Partition` decision language over `List ℕ`. -/
def fourRestrictedThreePartitionLanguage : Set (List ℕ) :=
  {xs | RestrictedThreePartition.IsFourRestricted xs ∧ RestrictedThreePartition.IsPartitionable xs}

/-- Definitional unfolding of `Computability.fourRestrictedThreePartitionLanguage`. -/
lemma fourRestrictedThreePartitionLanguage_def :
    fourRestrictedThreePartitionLanguage =
      {xs : List ℕ | RestrictedThreePartition.IsFourRestricted xs ∧
        RestrictedThreePartition.IsPartitionable xs} := rfl

/-- Membership characterization for `Computability.fourRestrictedThreePartitionLanguage`. -/
@[simp, grind =] lemma mem_fourRestrictedThreePartitionLanguage_iff {xs : List ℕ} :
    xs ∈ fourRestrictedThreePartitionLanguage ↔
      RestrictedThreePartition.IsFourRestricted xs ∧ RestrictedThreePartition.IsPartitionable xs :=
  Iff.rfl

/-- Inclusion `fourRestrictedThreePartitionLanguage ⊆ restrictedThreePartitionLanguage`. -/
theorem fourRestrictedThreePartitionLanguage_subset :
    fourRestrictedThreePartitionLanguage ⊆ restrictedThreePartitionLanguage :=
  fun _ h ↦ ⟨h.1.1, h.2⟩

/-- Exact membership preservation under scaling by `4`. -/
theorem map_four_mul_mem_fourRestricted_iff (xs : List ℕ) :
    xs.map (4 * ·) ∈ fourRestrictedThreePartitionLanguage ↔
      xs ∈ restrictedThreePartitionLanguage := by
  rw [mem_fourRestrictedThreePartitionLanguage_iff, mem_restrictedThreePartitionLanguage_iff,
    RestrictedThreePartition.isFourRestricted_iff]
  constructor
  · rintro ⟨⟨hwf4, _⟩, hpart4⟩
    have hwf := RestrictedThreePartition.isWellFormed_of_map_four_mul hwf4 hpart4
    exact ⟨hwf, (RestrictedThreePartition.isPartitionable_map_four_mul_iff hwf).mp hpart4⟩
  · rintro ⟨hwf, hpart⟩
    refine ⟨⟨RestrictedThreePartition.isWellFormed_map_four_mul hwf, fun b hb ↦ ?_⟩,
      (RestrictedThreePartition.isPartitionable_map_four_mul_iff hwf).mpr hpart⟩
    rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
    exact dvd_mul_right 4 a

/-- Concrete 6-element yes-instance `[16, 17, 20, 21, 22, 24]` (`T = 60`) for
`Restricted-3-Partition` (`{16, 20, 24}` and `{17, 21, 22}`). -/
def yesWitnessRestricted : List ℕ := [16, 17, 20, 21, 22, 24]

/-- Concrete 6-element no-instance `[16, 17, 18, 19, 21, 29]` (`T = 60`) for
`Restricted-3-Partition`. -/
def noWitnessRestricted : List ℕ := [16, 17, 18, 19, 21, 29]

/-- Concrete 6-element yes-instance `[64, 68, 80, 84, 88, 96]` (`T = 240`) for
`4-Restricted-3-Partition`. -/
def yesWitnessFourRestricted : List ℕ := [64, 68, 80, 84, 88, 96]

/-- Concrete 6-element no-instance `[64, 68, 72, 76, 84, 116]` (`T = 240`) for
`4-Restricted-3-Partition`. -/
def noWitnessFourRestricted : List ℕ := [64, 68, 72, 76, 84, 116]

/-- `yesWitnessRestricted` belongs to `restrictedThreePartitionLanguage`. -/
theorem yesWitnessRestricted_mem : yesWitnessRestricted ∈ restrictedThreePartitionLanguage := by
  let j0 : Fin (yesWitnessRestricted.length / 3) := ⟨0, by decide⟩
  let j1 : Fin (yesWitnessRestricted.length / 3) := ⟨1, by decide⟩
  refine ⟨by decide, fun j ↦ if j.val = 0 then ({16, 20, 24} : Finset ℕ) else {17, 21, 22},
    fun j₁ j₂ hne ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp_all,
    fun j ↦ by fin_cases j <;> decide,
    fun a ↦ by
      simp only [yesWitnessRestricted, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨j0, by decide⟩
        · exact ⟨j1, by decide⟩
        · exact ⟨j0, by decide⟩
        · exact ⟨j1, by decide⟩
        · exact ⟨j1, by decide⟩
        · exact ⟨j0, by decide⟩
      · rintro ⟨j, hj⟩
        fin_cases j
        · dsimp only at hj
          simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> simp
        · dsimp only at hj
          change a ∈ ({17, 21, 22} : Finset ℕ) at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> simp⟩

/-- `noWitnessRestricted` is well-formed yet outside `restrictedThreePartitionLanguage`. -/
theorem noWitnessRestricted_wellFormed_and_not_mem :
    RestrictedThreePartition.IsWellFormed noWitnessRestricted ∧
      noWitnessRestricted ∉ restrictedThreePartitionLanguage := by
  refine ⟨by decide, fun ⟨_, S, hdisj, hcs, hcov⟩ ↦ ?_⟩
  obtain ⟨j, hj⟩ := (hcov 29).mp (by simp [noWitnessRestricted])
  have hc := (hcs j).1
  have hs := (hcs j).2
  change (S j).sum id = 60 at hs
  have hsub : ∀ x ∈ S j, x ∈ noWitnessRestricted := fun x hx ↦ (hcov x).mpr ⟨j, hx⟩
  have h29 : ((S j).erase 29).card = 2 := by rw [Finset.card_erase_of_mem hj, hc]
  have hsum2 : ((S j).erase 29).sum id = 31 := by
    have hadd : 29 + ((S j).erase 29).sum id = (S j).sum id :=
      Finset.add_sum_erase (S j) id hj
    omega
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp h29
  have ha_mem : a ∈ noWitnessRestricted :=
    hsub a (Finset.erase_subset _ _ (heq ▸ Finset.mem_insert_self a {b}))
  have hb_mem : b ∈ noWitnessRestricted :=
    hsub b (Finset.erase_subset _ _ (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  have ha29 : a ≠ 29 := fun h ↦ by
    have := Finset.notMem_erase 29 (S j)
    rw [heq, ← h] at this
    exact this (Finset.mem_insert_self a {b})
  have hb29 : b ≠ 29 := fun h ↦ by
    have := Finset.notMem_erase 29 (S j)
    rw [heq, ← h] at this
    exact this (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hsum_ab : a + b = 31 := by
    rw [heq, Finset.sum_pair hab] at hsum2
    exact hsum2
  simp only [noWitnessRestricted, List.mem_cons, List.not_mem_nil, or_false] at ha_mem hb_mem
  omega

/-- `yesWitnessFourRestricted` belongs to `fourRestrictedThreePartitionLanguage`. -/
theorem yesWitnessFourRestricted_mem :
    yesWitnessFourRestricted ∈ fourRestrictedThreePartitionLanguage := by
  have h : yesWitnessFourRestricted = yesWitnessRestricted.map (4 * ·) := rfl
  rw [h, map_four_mul_mem_fourRestricted_iff]
  exact yesWitnessRestricted_mem

/-- `noWitnessFourRestricted` is `IsFourRestricted` yet outside
`fourRestrictedThreePartitionLanguage`. -/
theorem noWitnessFourRestricted_wellFormed_and_not_mem :
    RestrictedThreePartition.IsFourRestricted noWitnessFourRestricted ∧
      noWitnessFourRestricted ∉ fourRestrictedThreePartitionLanguage := by
  have h : noWitnessFourRestricted = noWitnessRestricted.map (4 * ·) := rfl
  refine ⟨by decide, ?_⟩
  rw [h, map_four_mul_mem_fourRestricted_iff]
  exact noWitnessRestricted_wellFormed_and_not_mem.2

/-! ### Section 4: Polynomial-Time Operations, NP Membership, and Scaling Reduction -/

section PolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma prep {f : α → ℕ} {g : α → Bool} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_list_replicate

end PolyHelpers

private lemma length_flatMap_replicate_true (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).flatMap fun i ↦ List.replicate (g i) true).length =
      ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih, List.length_replicate, Finset.sum_range_succ]

private lemma sum_range_getD_eq_sum (xs : List ℕ) :
    ∑ i ∈ Finset.range xs.length, xs.getD i 0 = xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    have h0 : (a :: xs).getD 0 0 = a := rfl
    have hsucc : ∀ k, (a :: xs).getD (k + 1) 0 = xs.getD k 0 := fun _ ↦ rfl
    simp_rw [hsucc, h0, ih]
    omega

private lemma list_nodup_iff_range (xs : List ℕ) :
    xs.Nodup ↔ ∀ i < xs.length, ∀ j < xs.length, i ≠ j → xs.getD i 0 ≠ xs.getD j 0 := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hinj i hi j hj hne heq
    have hget : xs[i]'hi = xs[j]'hj := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj] using heq
    have hf : (⟨i, hi⟩ : Fin xs.length) = ⟨j, hj⟩ := hinj hget
    exact hne (congrArg Fin.val hf)
  · intro h ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    by_contra hne
    refine h i hi j hj hne ?_
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj] using heq

private lemma hEncUnaryList :
    ComputableInPolyTime encodeRestrictedThreePartition (id : List Bool → List Bool)
      encodeRestrictedThreePartition :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma hLenUnaryList :
    ComputableInPolyTime encodeRestrictedThreePartition unaryUnit List.length :=
  ((hEncUnaryList.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun xs ↦ by
    simp

private lemma hGetUnaryList :
    ComputableInPolyTime (encodeProdList encodeRestrictedThreePartition unaryUnit) unaryUnit
      (fun p ↦ p.1.getD p.2 0) :=
  (((pfst.comp hEncUnaryList).prodMk (padd psnd (pconst 1))).comp
    computableInPolyTime_nthUnaryToken).of_eq fun p ↦ by simp

private lemma hSumUnaryList :
    ComputableInPolyTime encodeRestrictedThreePartition unaryUnit List.sum :=
  ((hLenUnaryList.build_flatMap_bool (prep hGetUnaryList (pconst true))).comp
    (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun xs ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [length_flatMap_replicate_true, sum_range_getD_eq_sum]

private lemma hTargetSumUnaryList :
    ComputableInPolyTime encodeRestrictedThreePartition unaryUnit
      RestrictedThreePartition.targetSum :=
  (pdiv hSumUnaryList (pdiv hLenUnaryList (pconst 3))).of_eq fun xs ↦ by
    rw [RestrictedThreePartition.targetSum_def]

private lemma list_all_range_eq_decide (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((List.range n).all fun i ↦ decide (P i)) = decide (∀ i < n, P i) := by
  rw [Bool.eq_iff_iff, List.all_eq_true]
  simp [List.mem_range]

private lemma list_all_range_and_eq_decide (n : ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((List.range n).all fun i ↦ decide (P i) && decide (Q i)) =
      decide (∀ i < n, P i ∧ Q i) := by
  rw [Bool.eq_iff_iff, List.all_eq_true]
  simp [List.mem_range]

/-- `RestrictedThreePartition.IsWellFormed` is decidable in deterministic polynomial time under
`encodeRestrictedThreePartition`. -/
theorem inP_restrictedThreePartition_isWellFormed :
    InP encodeRestrictedThreePartition {xs | RestrictedThreePartition.IsWellFormed xs} := by
  let enc1 := encodeProdList encodeRestrictedThreePartition unaryUnit
  have h1 : ComputableInPolyTime encodeRestrictedThreePartition encodeBool
      (fun xs ↦ decide (0 < xs.length)) :=
    plt (pconst 0) hLenUnaryList
  have h2 : ComputableInPolyTime encodeRestrictedThreePartition encodeBool
      (fun xs ↦ decide (xs.length % 3 = 0)) := peq (pmod hLenUnaryList (pconst 3)) (pconst 0)
  have hNodup : ComputableInPolyTime encodeRestrictedThreePartition encodeBool
      (fun xs ↦ decide xs.Nodup) := by
    have hinner : ComputableInPolyTime enc1 encodeBool (fun p : List ℕ × ℕ ↦
        decide (∀ j < p.1.length, p.2 ≠ j → p.1.getD p.2 0 ≠ p.1.getD j 0)) :=
      ((pfst.comp hLenUnaryList).forall_lt (
        (peq (pfst.comp psnd) psnd).or
        (peq (((pfst.comp pfst).prodMk (pfst.comp psnd)).comp hGetUnaryList)
          (((pfst.comp pfst).prodMk psnd).comp hGetUnaryList)).not)).of_eq fun p ↦ by
        rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
        simp only [List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not]
        exact ⟨fun h j hj hne ↦ (h j hj).resolve_left hne,
          fun h j hj ↦ or_iff_not_imp_left.mpr (h j hj)⟩
    exact (hLenUnaryList.forall_lt hinner).of_eq fun xs ↦ by
      rw [list_all_range_eq_decide]
      simp [list_nodup_iff_range]
  have hDiv : ComputableInPolyTime encodeRestrictedThreePartition encodeBool
      (fun xs ↦ decide ((xs.length / 3) ∣ xs.sum)) :=
    (peq (pmod hSumUnaryList (pdiv hLenUnaryList (pconst 3))) (pconst 0)).of_eq fun xs ↦ by
      simp [Nat.dvd_iff_mod_eq_zero]
  have hBd : ComputableInPolyTime encodeRestrictedThreePartition encodeBool (fun xs ↦
      decide (∀ i < xs.length,
        RestrictedThreePartition.targetSum xs < 4 * xs.getD i 0 ∧
        2 * xs.getD i 0 < RestrictedThreePartition.targetSum xs)) :=
    (hLenUnaryList.forall_lt (
      (plt (pfst.comp hTargetSumUnaryList) (pmul (pconst 4) hGetUnaryList)).and
      (plt (pmul (pconst 2) hGetUnaryList) (pfst.comp hTargetSumUnaryList)))).of_eq fun xs ↦ by
      rw [list_all_range_and_eq_decide]
      rfl
  let dec := ((h1.and h2).and (hNodup.and hDiv)).and hBd
  refine inP_iff.mpr ⟨_, fun xs ↦ ?_, dec⟩
  simp only [Set.mem_ofPred_eq, RestrictedThreePartition.wellFormed_iff, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, fun i hi ↦ ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
      h₅ _ (List.getElem_mem hi)
  · rintro ⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, h₅⟩
    refine ⟨h₁, h₂, h₃, h₄, fun a ha ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h₅ i hi

/-- `RestrictedThreePartition.IsFourRestricted` is decidable in deterministic polynomial time
under `encodeRestrictedThreePartition`. -/
theorem inP_restrictedThreePartition_isFourRestricted :
    InP encodeRestrictedThreePartition {xs | RestrictedThreePartition.IsFourRestricted xs} := by
  obtain ⟨dWf, hdWf, hdWfP⟩ := inP_iff.mp inP_restrictedThreePartition_isWellFormed
  have hDiv4 : ComputableInPolyTime encodeRestrictedThreePartition encodeBool
      (fun xs ↦ decide (∀ i < xs.length, 4 ∣ xs.getD i 0)) :=
    (hLenUnaryList.forall_lt (peq (pmod hGetUnaryList (pconst 4)) (pconst 0))).of_eq fun xs ↦ by
      rw [list_all_range_eq_decide]
      simp [Nat.dvd_iff_mod_eq_zero]
  refine inP_iff.mpr ⟨_, fun xs ↦ ?_, hdWfP.and hDiv4⟩
  simp only [Set.mem_ofPred_eq, RestrictedThreePartition.isFourRestricted_iff, Bool.and_eq_true,
    ← hdWf, decide_eq_true_eq]
  constructor
  · rintro ⟨hwf, hdiv⟩
    refine ⟨hwf, fun i hi ↦ ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
      hdiv _ (List.getElem_mem hi)
  · rintro ⟨hwf, hdiv⟩
    refine ⟨hwf, fun a ha ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hdiv i hi

/-- `restrictedThreePartitionLanguage` belongs to `InNP encodeRestrictedThreePartition`
(unconditionally). -/
theorem restrictedThreePartitionLanguage_inNP :
    InNP encodeRestrictedThreePartition restrictedThreePartitionLanguage := by
  let enc := encodeProdList encodeRestrictedThreePartition (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let pxs : ComputableInPolyTime enc encodeRestrictedThreePartition Prod.fst := pfst
  let pw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hn : ComputableInPolyTime enc unaryUnit (fun p : List ℕ × List Bool ↦ p.1.length) :=
    pxs.comp hLenUnaryList
  have hk : ComputableInPolyTime enc unaryUnit (fun p : List ℕ × List Bool ↦ p.1.length / 3) :=
    pdiv hn (pconst 3)
  have hT : ComputableInPolyTime enc unaryUnit
      (fun p : List ℕ × List Bool ↦ RestrictedThreePartition.targetSum p.1) :=
    pxs.comp hTargetSumUnaryList
  have h1 : ComputableInPolyTime enc encodeBool (fun p : List ℕ × List Bool ↦
      decide (∀ i < p.1.length,
        ((List.range (p.1.length / 3)).filter
          fun j ↦ p.2.getD (i * p.1.length + j) false).length = 1)) :=
    (hn.forall_lt (peq ((pfst.comp hk).count_lt (pgetD ((pfst.comp pfst).comp pw)
      (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn)) psnd)))
        (pconst 1))).of_eq fun p ↦ by
      rw [list_all_range_eq_decide]
      rfl
  have h2 : ComputableInPolyTime enc encodeBool (fun p : List ℕ × List Bool ↦
      decide (∀ j < p.1.length / 3,
        ((List.range p.1.length).filter
          fun i ↦ p.2.getD (i * p.1.length + j) false).length = 3)) :=
    (hk.forall_lt (peq ((pfst.comp hn).count_lt (pgetD ((pfst.comp pfst).comp pw)
      (padd (pmul psnd ((pfst.comp pfst).comp hn)) (pfst.comp psnd))))
        (pconst 3))).of_eq fun p ↦ by
      rw [list_all_range_eq_decide]
      rfl
  let hRowRep : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦
        List.replicate (if r.1.1.2.getD (r.2 * r.1.1.1.length + r.1.2) false
          then r.1.1.1.getD r.2 0 else 0) true) :=
    prep (ComputableInPolyTime.ite
      (pgetD ((pfst.comp pfst).comp pw)
        (padd (pmul psnd ((pfst.comp pfst).comp hn)) (pfst.comp psnd)))
      (((pfst.comp pfst).comp pxs).prodMk psnd |>.comp hGetUnaryList) (pconst 0)) (pconst true)
  have h3 : ComputableInPolyTime enc encodeBool (fun p : List ℕ × List Bool ↦
      decide (∀ j < p.1.length / 3,
        ((List.range p.1.length).flatMap fun i ↦
          List.replicate (if p.2.getD (i * p.1.length + j) false then p.1.getD i 0 else 0)
            true).length = RestrictedThreePartition.targetSum p.1)) :=
    (hk.forall_lt (peq (((pfst.comp hn).build_flatMap_bool hRowRep).comp
      (computableInPolyTime_length (id : List Bool → List Bool)))
        (pfst.comp hT))).of_eq fun p ↦ by
      rw [list_all_range_eq_decide]
      dsimp only [Function.comp_apply, id_eq]
  obtain ⟨dWf, hdWf, hdWfP⟩ := inP_iff.mp inP_restrictedThreePartition_isWellFormed
  let b1 : List ℕ × List Bool → Bool := fun p ↦
    decide (∀ i < p.1.length,
      ((List.range (p.1.length / 3)).filter
        fun j ↦ p.2.getD (i * p.1.length + j) false).length = 1)
  let b2 : List ℕ × List Bool → Bool := fun p ↦
    decide (∀ j < p.1.length / 3,
      ((List.range p.1.length).filter
        fun i ↦ p.2.getD (i * p.1.length + j) false).length = 3)
  let b3 : List ℕ × List Bool → Bool := fun p ↦
    decide (∀ j < p.1.length / 3,
      ((List.range p.1.length).flatMap fun i ↦
        List.replicate (if p.2.getD (i * p.1.length + j) false then p.1.getD i 0 else 0)
          true).length = RestrictedThreePartition.targetSum p.1)
  have hV : ComputableInPolyTime enc encodeBool (fun p ↦ dWf p.1 && b1 p && b2 p && b3 p) :=
    (((pfst.comp hdWfP).and h1).and h2).and h3
  have hcard_range_filter (m : ℕ) (q : ℕ → Bool) :
      ((List.range m).filter q).length = ((Finset.range m).filter fun x ↦ q x = true).card := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
        Finset.filter_insert]
      by_cases hqm : q m = true
      · simp [hqm]
      · simp [hqm]
  have hcard_fin {n : ℕ} (q : ℕ → Bool) (r : Fin n → Prop) [DecidablePred r]
      (hq : ∀ i (hi : i < n), q i = true ↔ r ⟨i, hi⟩) :
      ((List.range n).filter q).length = ((Finset.univ : Finset (Fin n)).filter r).card := by
    rw [hcard_range_filter]
    refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1 |> Finset.mem_range.mp⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hq i _).mp (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun ⟨i, hi⟩ hj ↦ ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hi, (hq i hi).mpr (Finset.mem_filter.mp hj).2⟩, rfl⟩)
  have hsum_fin {xs : List ℕ} (q : ℕ → Bool) (r : Fin xs.length → Prop) [DecidablePred r]
      (hq : ∀ i (hi : i < xs.length), q i = true ↔ r ⟨i, hi⟩) :
      ((List.range xs.length).flatMap fun i ↦
        List.replicate (if q i then xs.getD i 0 else 0) true).length =
        ∑ i ∈ (Finset.univ : Finset (Fin xs.length)).filter r, xs[i.val] := by
    rw [length_flatMap_replicate_true, ← Finset.sum_filter]
    refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1 |> Finset.mem_range.mp⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hq i _).mp (by simpa using (Finset.mem_filter.mp hi).2)⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun ⟨i, hi⟩ hj ↦ ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hi, by simpa using (hq i hi).mpr (Finset.mem_filter.mp hj).2⟩, rfl⟩)
      (fun i hi ↦ by
        have hii : i < xs.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hii])
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2, _, hV, fun xs ↦ ?_⟩
  rw [mem_restrictedThreePartitionLanguage_iff]
  constructor
  · rintro ⟨hwf, hpart⟩
    obtain ⟨p, hp⟩ := (RestrictedThreePartition.isPartitionable_iff_exists_assign hwf).mp hpart
    let n := xs.length
    let k := n / 3
    let w : List Bool := (List.range (n * n)).map fun idx ↦
      if h₁ : idx / n < n then
        if h₂ : idx % n < k then decide (p ⟨idx / n, h₁⟩ = ⟨idx % n, h₂⟩) else false
      else false
    have hw_len :
        w.length ≤ (Polynomial.X ^ 2).eval (encodeRestrictedThreePartition xs).length := by
      simp only [w, List.length_map, List.length_range, Polynomial.eval_pow, Polynomial.eval_X, n]
      rw [pow_two]
      exact Nat.mul_le_mul (length_lt_length_encodeRestrictedThreePartition xs).le
        (length_lt_length_encodeRestrictedThreePartition xs).le
    have hw_get (i j : ℕ) (hi : i < n) (hj : j < k) :
        w.getD (i * n + j) false = decide (p ⟨i, hi⟩ = ⟨j, hj⟩) := by
      have hjn : j < n := hj.trans_le (Nat.div_le_self n 3)
      have hidx : i * n + j < n * n := by
        calc i * n + j < i * n + n := Nat.add_lt_add_left hjn _
          _ = (i + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hi
      have hdiv : (i * n + j) / n = i := by
        rw [Nat.mul_comm i n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hjn, add_zero]
      have hmod : (i * n + j) % n = j := by
        rw [Nat.mul_comm i n, Nat.mul_add_mod, Nat.mod_eq_of_lt hjn]
      dsimp only [w]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
      simp [hdiv, hmod, hi, hj]
    refine ⟨w, hw_len, ?_⟩
    simp only [Bool.and_eq_true, ← hdWf, Set.mem_ofPred_eq, hwf, true_and, b1, b2, b3,
      decide_eq_true_eq]
    refine ⟨⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩
    · rw [hcard_fin _ (fun x : Fin k ↦ p ⟨i, hi⟩ = x) (fun j' hj' ↦ by
        have hg := hw_get i j' hi hj'
        change w.getD (i * n + j') false = true ↔ p ⟨i, hi⟩ = ⟨j', hj'⟩
        rw [hg, decide_eq_true_eq])]
      have hs : ((Finset.univ : Finset (Fin k)).filter fun x ↦ p ⟨i, hi⟩ = x) =
          {p ⟨i, hi⟩} := by ext x; simp [eq_comm]
      rw [hs, Finset.card_singleton]
    · rw [hcard_fin _ (fun x : Fin n ↦ p x = ⟨j, hj⟩) (fun i hi ↦ by
        have hg := hw_get i j hi hj
        change w.getD (i * n + j) false = true ↔ p ⟨i, hi⟩ = ⟨j, hj⟩
        rw [hg, decide_eq_true_eq])]
      exact (hp ⟨j, hj⟩).1
    · rw [hsum_fin (fun i ↦ w.getD (i * xs.length + j) false) (fun x : Fin n ↦ p x = ⟨j, hj⟩)
        (fun i hi ↦ by
          have hg := hw_get i j hi hj
          change w.getD (i * n + j) false = true ↔ p ⟨i, hi⟩ = ⟨j, hj⟩
          rw [hg, decide_eq_true_eq])]
      exact (hp ⟨j, hj⟩).2
  · rintro ⟨w, _, hVtrue⟩
    simp only [Bool.and_eq_true, ← hdWf, Set.mem_ofPred_eq, b1, b2, b3, decide_eq_true_eq] at hVtrue
    rcases hVtrue with ⟨⟨⟨hwf, hb1⟩, hb2⟩, hb3⟩
    refine ⟨hwf, (RestrictedThreePartition.isPartitionable_iff_exists_assign hwf).mpr ?_⟩
    have hex : ∀ i : Fin xs.length, ∃! j : Fin (xs.length / 3),
        w.getD (i.val * xs.length + j.val) false = true := by
      intro i
      have hcard1 : ((Finset.univ : Finset (Fin (xs.length / 3))).filter
          fun j ↦ w.getD (i.val * xs.length + j.val) false = true).card = 1 := by
        rw [← hcard_fin (fun j ↦ w.getD (i.val * xs.length + j) false) _ (fun _ _ ↦ Iff.rfl)]
        exact hb1 i.val i.isLt
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
      refine ⟨j, ?_, fun j' hj' ↦ ?_⟩
      · have hmem : j ∈ (Finset.univ : Finset (Fin (xs.length / 3))).filter
            (fun x ↦ w.getD (i.val * xs.length + x.val) false = true) := by rw [hj]; simp
        exact (Finset.mem_filter.mp hmem).2
      · have hmem : j' ∈ (Finset.univ : Finset (Fin (xs.length / 3))).filter
            (fun x ↦ w.getD (i.val * xs.length + x.val) false = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
        rw [hj, Finset.mem_singleton] at hmem
        exact hmem
    choose p hp hp_uniq using hex
    refine ⟨p, fun j ↦ ⟨?_, ?_⟩⟩
    · have heq_pred : ∀ i (hi : i < xs.length),
          w.getD (i * xs.length + j.val) false = true ↔ p ⟨i, hi⟩ = j := fun i hi ↦
        ⟨fun h ↦ (hp_uniq ⟨i, hi⟩ j h).symm, fun h ↦ h ▸ hp ⟨i, hi⟩⟩
      rw [← hcard_fin (fun i ↦ w.getD (i * xs.length + j.val) false) _ heq_pred]
      exact hb2 j.val j.isLt
    · have heq_pred : ∀ i (hi : i < xs.length),
          w.getD (i * xs.length + j.val) false = true ↔ p ⟨i, hi⟩ = j := fun i hi ↦
        ⟨fun h ↦ (hp_uniq ⟨i, hi⟩ j h).symm, fun h ↦ h ▸ hp ⟨i, hi⟩⟩
      rw [← hsum_fin (fun i ↦ w.getD (i * xs.length + j.val) false) _ heq_pred]
      exact hb3 j.val j.isLt

/-- `fourRestrictedThreePartitionLanguage` belongs to `InNP encodeRestrictedThreePartition`
(unconditionally). -/
theorem fourRestrictedThreePartitionLanguage_inNP :
    InNP encodeRestrictedThreePartition fourRestrictedThreePartitionLanguage := by
  have heq : fourRestrictedThreePartitionLanguage =
      restrictedThreePartitionLanguage ∩ {xs | RestrictedThreePartition.IsFourRestricted xs} := by
    ext xs
    rw [Set.mem_inter_iff, mem_fourRestrictedThreePartitionLanguage_iff,
      mem_restrictedThreePartitionLanguage_iff, Set.mem_ofPred_eq,
      RestrictedThreePartition.isFourRestricted_iff]
    tauto
  rw [heq]
  exact restrictedThreePartitionLanguage_inNP.inter_inP
    inP_restrictedThreePartition_isFourRestricted

private lemma flatMap_range_getD_encodeUnaryNat (xs : List ℕ) :
    ((List.range xs.length).flatMap fun i ↦ encodeUnaryNat (4 * xs.getD i 0)) =
      (xs.map (4 * ·)).flatMap encodeUnaryNat := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    rw [List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_singleton, ← ih,
      List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    congr 1
    · refine List.flatMap_congr fun i hi ↦ ?_
      have hil : i < xs.length := List.mem_range.mp hi
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hil]
    · have hlast : (xs ++ [a]).getD xs.length 0 = a := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
        simp
      rw [hlast]

/-- `xs ↦ xs.map (4 * ·)` is computable in polynomial time under
`encodeRestrictedThreePartition`. -/
theorem computableInPolyTime_map_four_mul :
    ComputableInPolyTime encodeRestrictedThreePartition encodeRestrictedThreePartition
      (fun xs : List ℕ ↦ xs.map (4 * ·)) := by
  have hHead : ComputableInPolyTime encodeRestrictedThreePartition (id : List Bool → List Bool)
      (fun xs : List ℕ ↦ encodeUnaryNat xs.length) :=
    hLenUnaryList.comp computableInPolyTime_encodeUnaryNat
  have hBody : ComputableInPolyTime encodeRestrictedThreePartition (id : List Bool → List Bool)
      (fun xs : List ℕ ↦ (List.range xs.length).flatMap fun i ↦
        encodeUnaryNat (4 * xs.getD i 0)) :=
    hLenUnaryList.build_flatMap_bool
      ((pmul (pconst 4) hGetUnaryList).comp computableInPolyTime_encodeUnaryNat)
  refine (papp hHead hBody).of_encode_eq fun xs ↦ ?_
  rw [encodeRestrictedThreePartition_def, List.flatMap_cons, List.length_map,
    flatMap_range_getD_encodeUnaryNat]

/-- Polynomial-time many-one reduction from `restrictedThreePartitionLanguage` to
`fourRestrictedThreePartitionLanguage`. -/
theorem polyTimeManyOneReducible_restrictedThreePartition_fourRestricted :
    PolyTimeManyOneReducible encodeRestrictedThreePartition encodeRestrictedThreePartition
      restrictedThreePartitionLanguage fourRestrictedThreePartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨fun xs ↦ xs.map (4 * ·), computableInPolyTime_map_four_mul,
      fun xs ↦ (map_four_mul_mem_fourRestricted_iff xs).symm⟩

end Computability

