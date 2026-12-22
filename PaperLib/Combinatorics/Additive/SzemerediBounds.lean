module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quantitative Bounds for Szemerédi's Theorem

This module develops `k`-term arithmetic-progression-free sets (`Set.IsAPFreeOfLength`), extremal
`k`-AP-free subset cardinalities (`Finset.maxAPFreeSubsetCard` and `Nat.maxAPFreeCard`), shifted
real short-interval reductions, the bridge to Mathlib's `rothNumberNat`, base cases and Cantor
base-`3` sharpness witnesses under standard Lean axioms, and the Leng–Sah–Sawhney (2024) bound
predicate (`Nat.LengSahSawhneyBound`) with its interval corollaries.

## Main declarations

* `k`-AP-free sets (`Set`, `Nat`, `Int`):
  `Set.IsAPFreeOfLength`, `Set.isAPFreeOfLength_def`, `Set.isAPFreeOfLength_iff`,
  `Set.IsAPFreeOfLength.mono`, `Set.Subsingleton.isAPFreeOfLength`,
  `Set.isAPFreeOfLength_empty`, `Set.isAPFreeOfLength_singleton`, `Set.isAPFreeOfLength_zero`,
  `Set.isAPFreeOfLength_one`, `Nat.isAPFreeOfLength_iff_pos_step`,
  `Int.isAPFreeOfLength_iff_ne_zero`, `Nat.isAPFreeOfLength_two_iff_subsingleton`,
  `Nat.isAPFreeOfLength_three_iff_threeAPFree`, `Int.isAPFreeOfLength_three_iff_threeAPFree`,
  `Nat.IsAPFreeOfLength.mono_length`, `Nat.isAPFreeOfLength_image_add_left`.
* Extremal cardinalities and reductions (`Finset`, `Nat`, `Set`):
  `Finset.maxAPFreeSubsetCard`, `Finset.maxAPFreeSubsetCard_def`,
  `Finset.maxAPFreeSubsetCard_le`, `Finset.maxAPFreeSubsetCard_spec`,
  `Finset.maxAPFreeSubsetCard_mono`, `Finset.maxAPFreeSubsetCard_empty`,
  `Set.IsAPFreeOfLength.card_le_maxAPFreeSubsetCard`, `Nat.maxAPFreeCard`,
  `Nat.maxAPFreeCard_def`, `Nat.maxAPFreeCard_zero_right`, `Nat.maxAPFreeCard_le`,
  `Nat.maxAPFreeCard_mono`, `Set.IsAPFreeOfLength.card_le_maxAPFreeCard`,
  `Nat.card_le_maxAPFreeCard_ceil_of_shortInterval`, `Nat.maxAPFreeCard_three_eq_rothNumberNat`.
* Base cases and sharpness witnesses (under standard Lean axioms):
  `Nat.maxAPFreeCard_zero_left`, `Nat.maxAPFreeCard_one_left`, `Nat.maxAPFreeCard_two_left`,
  `Nat.maxAPFreeCard_eq_self_of_lt`, `Nat.leng_sah_sawhney_bound_two`,
  `Nat.not_leng_sah_sawhney_bound_of_le_one`, `Nat.two_pow_le_maxAPFreeCard_three_pow`,
  `Nat.not_exists_rpow_bound_maxAPFreeCard`.
* Leng–Sah–Sawhney bound predicate and interval corollaries:
  `Nat.LengSahSawhneyBound`, `Nat.lengSahSawhneyBound_def`, `Nat.lengSahSawhneyBound_iff`,
  `Nat.lengSahSawhneyBound_two`, `Nat.not_lengSahSawhneyBound_of_le_one`,
  `Nat.LengSahSawhneyBound.Icc`, `Nat.LengSahSawhneyBound.short_interval`.

## References

* Tsz Ho Chan, *Powered numbers in short intervals II*, arXiv:2406.10014 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### 1. `k`-term arithmetic-progression-free sets -/

namespace Set

/-- A subset `s` of an additive commutative monoid is `k`-term arithmetic-progression-free
(`k`-AP-free) if every `k`-term arithmetic progression `a + i • d` (`i < k`) contained in `s`
is constant (`a + i • d = a` for all `i < k`). -/
def IsAPFreeOfLength {α : Type*} [AddCommMonoid α] (k : ℕ) (s : Set α) : Prop :=
  ∀ a d : α, (∀ i < k, a + i • d ∈ s) → ∀ i < k, a + i • d = a

/-- Definitional unfolding of `Set.IsAPFreeOfLength`. -/
lemma isAPFreeOfLength_def {α : Type*} [AddCommMonoid α] (k : ℕ) (s : Set α) :
    IsAPFreeOfLength k s =
      (∀ a d : α, (∀ i < k, a + i • d ∈ s) → ∀ i < k, a + i • d = a) :=
  rfl

/-- Characterization of `Set.IsAPFreeOfLength` by constancy of all `k`-term progressions in
`s`. -/
@[simp low, grind =]
lemma isAPFreeOfLength_iff {α : Type*} [AddCommMonoid α] {k : ℕ} {s : Set α} :
    IsAPFreeOfLength k s ↔ ∀ a d : α, (∀ i < k, a + i • d ∈ s) → ∀ i < k, a + i • d = a :=
  Iff.rfl

/-- `k`-AP-freeness is hereditary under subset inclusion. -/
lemma IsAPFreeOfLength.mono {α : Type*} [AddCommMonoid α] {k : ℕ} {s t : Set α}
    (h : t ⊆ s) (hs : IsAPFreeOfLength k s) : IsAPFreeOfLength k t :=
  fun a d had i hi ↦ hs a d (fun j hj ↦ h (had j hj)) i hi

/-- Every subsingleton set is `k`-AP-free for every `k : ℕ`. -/
lemma Subsingleton.isAPFreeOfLength {α : Type*} [AddCommMonoid α] {k : ℕ} {s : Set α}
    (hs : s.Subsingleton) : IsAPFreeOfLength k s := by
  intro a d had i hi
  have ha0 : a ∈ s := by simpa using had 0 (Nat.zero_lt_of_lt hi)
  exact hs (had i hi) ha0

/-- The empty set is `k`-AP-free for every `k : ℕ`. -/
@[simp]
lemma isAPFreeOfLength_empty {α : Type*} [AddCommMonoid α] (k : ℕ) :
    IsAPFreeOfLength k (∅ : Set α) :=
  subsingleton_empty.isAPFreeOfLength

/-- Every singleton set `{x}` is `k`-AP-free for every `k : ℕ`. -/
@[simp]
lemma isAPFreeOfLength_singleton {α : Type*} [AddCommMonoid α] (k : ℕ) (x : α) :
    IsAPFreeOfLength k ({x} : Set α) :=
  subsingleton_singleton.isAPFreeOfLength

/-- Every set is vacuously `0`-AP-free. -/
@[simp]
lemma isAPFreeOfLength_zero {α : Type*} [AddCommMonoid α] (s : Set α) :
    IsAPFreeOfLength 0 s :=
  fun _ _ _ i hi ↦ (Nat.not_lt_zero i hi).elim

/-- Every set is trivially `1`-AP-free. -/
@[simp]
lemma isAPFreeOfLength_one {α : Type*} [AddCommMonoid α] (s : Set α) :
    IsAPFreeOfLength 1 s :=
  fun a d _ i hi ↦ by obtain rfl := Nat.lt_one_iff.mp hi; simp

end Set

namespace Nat

/-- For `k ≥ 2`, a subset `s : Set ℕ` is `k`-AP-free if and only if it contains no `k`-term
arithmetic progression `a, a + d, ..., a + (k - 1) * d` with positive step `0 < d`. -/
theorem isAPFreeOfLength_iff_pos_step {k : ℕ} (hk : 2 ≤ k) {s : Set ℕ} :
    Set.IsAPFreeOfLength k s ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ s := by
  constructor
  · intro hs a d hd had
    have heq := hs a d (by simpa [smul_eq_mul] using had) 1 (by omega)
    simp only [one_smul] at heq
    omega
  · intro hs a d had i hi
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact False.elim (hs a d hd (by simpa [smul_eq_mul] using had))

/-- A subset `s : Set ℕ` is `2`-AP-free if and only if it is a subsingleton. -/
theorem isAPFreeOfLength_two_iff_subsingleton {s : Set ℕ} :
    Set.IsAPFreeOfLength 2 s ↔ s.Subsingleton := by
  constructor
  · intro hs x hx y hy
    rcases le_total x y with hxy | hyx
    · have had : ∀ i < 2, x + i • (y - x) ∈ s := fun i hi ↦ by
        rw [smul_eq_mul]
        rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
        · simpa using hx
        · rw [one_mul, Nat.add_sub_of_le hxy]
          exact hy
      have heq := hs x (y - x) had 1 (by omega)
      simp only [one_smul] at heq
      omega
    · have had : ∀ i < 2, y + i • (x - y) ∈ s := fun i hi ↦ by
        rw [smul_eq_mul]
        rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
        · simpa using hy
        · rw [one_mul, Nat.add_sub_of_le hyx]
          exact hx
      have heq := hs y (x - y) had 1 (by omega)
      simp only [one_smul] at heq
      omega
  · exact Set.Subsingleton.isAPFreeOfLength

/-- A subset `s : Set ℕ` is `3`-AP-free if and only if it satisfies `ThreeAPFree`. -/
theorem isAPFreeOfLength_three_iff_threeAPFree {s : Set ℕ} :
    Set.IsAPFreeOfLength 3 s ↔ ThreeAPFree s := by
  constructor
  · intro hs a ha b hb c hc habc
    rcases le_total a b with hab | hba
    · have had : ∀ i < 3, a + i • (b - a) ∈ s := fun i hi ↦ by
        rw [smul_eq_mul]
        rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
        · simpa using ha
        · rw [one_mul, Nat.add_sub_of_le hab]
          exact hb
        · rw [show a + 2 * (b - a) = c by omega]
          exact hc
      have heq := hs a (b - a) had 1 (by omega)
      simp only [one_smul] at heq
      omega
    · have hcd : ∀ i < 3, c + i • (a - b) ∈ s := fun i hi ↦ by
        rw [smul_eq_mul]
        rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
        · simpa using hc
        · rw [one_mul, show c + (a - b) = b by omega]
          exact hb
        · rw [show c + 2 * (a - b) = a by omega]
          exact ha
      have heq := hs c (a - b) hcd 1 (by omega)
      simp only [one_smul] at heq
      omega
  · intro hs a d had i hi
    have h0 : a ∈ s := by simpa using had 0 (by omega)
    have h1 : a + d ∈ s := by simpa using had 1 (by omega)
    have h2 : a + 2 • d ∈ s := had 2 (by omega)
    have hsum : a + (a + 2 • d) = (a + d) + (a + d) := by
      simp only [smul_eq_mul]
      ring
    have heq : a = a + d := hs h0 h1 h2 hsum
    have hd0 : d = 0 := by omega
    subst hd0
    simp

/-- For `k₁ ≥ 2`, `k₁`-AP-freeness in `ℕ` implies `k₂`-AP-freeness for every `k₂ ≥ k₁`. -/
theorem IsAPFreeOfLength.mono_length {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hle : k₁ ≤ k₂)
    {s : Set ℕ} (hs : Set.IsAPFreeOfLength k₁ s) : Set.IsAPFreeOfLength k₂ s := by
  rw [isAPFreeOfLength_iff_pos_step hk₁] at hs
  rw [isAPFreeOfLength_iff_pos_step (hk₁.trans hle)]
  intro a d hd had
  exact hs a d hd fun i hi ↦ had i (lt_of_lt_of_le hi hle)

/-- Shifting a subset `s : Set ℕ` by `c : ℕ` preserves `k`-AP-freeness for every `k : ℕ`. -/
theorem isAPFreeOfLength_image_add_left (k : ℕ) (s : Set ℕ) (c : ℕ) :
    Set.IsAPFreeOfLength k ((· + c) '' s) ↔ Set.IsAPFreeOfLength k s := by
  constructor
  · intro hs a d had i hi
    have hadc : ∀ j < k, (a + c) + j • d ∈ (· + c) '' s := fun j hj ↦ by
      refine ⟨a + j • d, had j hj, ?_⟩
      simp only [smul_eq_mul]
      ring
    have heq := hs (a + c) d hadc i hi
    simp only [smul_eq_mul] at heq ⊢
    omega
  · intro hs a d had i hi
    rcases had 0 (Nat.zero_lt_of_lt hi) with ⟨a₀, _, ha₀⟩
    simp only [zero_smul, add_zero] at ha₀
    subst ha₀
    have had₀ : ∀ j < k, a₀ + j • d ∈ s := fun j hj ↦ by
      obtain ⟨x, hx, hxc⟩ := had j hj
      have hx_eq : x = a₀ + j • d := by
        simp only [smul_eq_mul] at hxc ⊢
        omega
      rwa [← hx_eq]
    have heq := hs a₀ d had₀ i hi
    simp only [smul_eq_mul] at heq ⊢
    omega

end Nat

namespace Int

/-- For `k ≥ 2`, a subset `s : Set ℤ` is `k`-AP-free if and only if it contains no `k`-term
arithmetic progression `a, a + d, ..., a + (k - 1) * d` with nonzero step `d ≠ 0`. -/
theorem isAPFreeOfLength_iff_ne_zero {k : ℕ} (hk : 2 ≤ k) {s : Set ℤ} :
    Set.IsAPFreeOfLength k s ↔ ∀ a d : ℤ, d ≠ 0 → ¬ ∀ i < k, a + (i : ℤ) * d ∈ s := by
  constructor
  · intro hs a d hd had
    have heq := hs a d (fun i hi ↦ by simpa [nsmul_eq_mul] using had i hi) 1 (by omega)
    simp only [one_smul] at heq
    exact hd (by omega)
  · intro hs a d had i hi
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · exact False.elim (hs a d hd (fun j hj ↦ by simpa [nsmul_eq_mul] using had j hj))

/-- A subset `s : Set ℤ` is `3`-AP-free if and only if it satisfies `ThreeAPFree`. -/
theorem isAPFreeOfLength_three_iff_threeAPFree {s : Set ℤ} :
    Set.IsAPFreeOfLength 3 s ↔ ThreeAPFree s := by
  constructor
  · intro hs a ha b hb c hc habc
    have had : ∀ i < 3, a + i • (b - a) ∈ s := fun i hi ↦ by
      simp only [nsmul_eq_mul]
      rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
      · simpa using ha
      · rw [Nat.cast_one, one_mul, add_sub_cancel]
        exact hb
      · rw [Nat.cast_ofNat, show a + 2 * (b - a) = c by omega]
        exact hc
    have heq := hs a (b - a) had 1 (by omega)
    simp only [one_smul] at heq
    omega
  · intro hs a d had i hi
    have h0 : a ∈ s := by simpa using had 0 (by omega)
    have h1 : a + d ∈ s := by simpa using had 1 (by omega)
    have h2 : a + 2 • d ∈ s := had 2 (by omega)
    have hsum : a + (a + 2 • d) = (a + d) + (a + d) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have heq : a = a + d := hs h0 h1 h2 hsum
    have hd0 : d = 0 := by omega
    subst hd0
    simp

end Int

/-! ### 2. Extremal `k`-AP-free subset sizes and reductions -/

namespace Finset

/-- The maximum cardinality of a `k`-AP-free subset of a finite set `s` in an additive
commutative monoid. -/
noncomputable def maxAPFreeSubsetCard {α : Type*} [AddCommMonoid α]
    (k : ℕ) (s : Finset α) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun m ↦ ∃ t ⊆ s, #t = m ∧ Set.IsAPFreeOfLength k (t : Set α)) #s

/-- Definitional unfolding of `Finset.maxAPFreeSubsetCard`. -/
lemma maxAPFreeSubsetCard_def {α : Type*} [AddCommMonoid α] (k : ℕ) (s : Finset α) :
    maxAPFreeSubsetCard k s = by
      classical
      exact Nat.findGreatest
        (fun m ↦ ∃ t ⊆ s, #t = m ∧ Set.IsAPFreeOfLength k (t : Set α)) #s :=
  rfl

/-- `Finset.maxAPFreeSubsetCard k s` is at most `#s`. -/
lemma maxAPFreeSubsetCard_le {α : Type*} [AddCommMonoid α] (k : ℕ) (s : Finset α) :
    maxAPFreeSubsetCard k s ≤ #s := by
  classical
  exact Nat.findGreatest_le #s

/-- Attainment witness for `Finset.maxAPFreeSubsetCard k s`: there exists a `k`-AP-free subset
`t ⊆ s` of cardinality `maxAPFreeSubsetCard k s`. -/
lemma maxAPFreeSubsetCard_spec {α : Type*} [AddCommMonoid α] (k : ℕ) (s : Finset α) :
    ∃ t ⊆ s, #t = maxAPFreeSubsetCard k s ∧ Set.IsAPFreeOfLength k (t : Set α) := by
  classical
  exact Nat.findGreatest_spec
    (P := fun m ↦ ∃ t ⊆ s, #t = m ∧ Set.IsAPFreeOfLength k (t : Set α))
    (Nat.zero_le #s)
    ⟨∅, empty_subset s, card_empty, by rw [coe_empty]; exact Set.isAPFreeOfLength_empty k⟩

/-- Monotonicity of `Finset.maxAPFreeSubsetCard` under finset inclusion. -/
lemma maxAPFreeSubsetCard_mono {α : Type*} [AddCommMonoid α] {k : ℕ} {s₁ s₂ : Finset α}
    (h : s₁ ⊆ s₂) : maxAPFreeSubsetCard k s₁ ≤ maxAPFreeSubsetCard k s₂ := by
  classical
  refine Nat.findGreatest_mono (fun m ⟨t, hts, hcard, hfree⟩ ↦ ?_) (card_le_card h)
  exact ⟨t, hts.trans h, hcard, hfree⟩

/-- For the empty finset, `maxAPFreeSubsetCard k ∅ = 0`. -/
@[simp]
lemma maxAPFreeSubsetCard_empty {α : Type*} [AddCommMonoid α] (k : ℕ) :
    maxAPFreeSubsetCard k (∅ : Finset α) = 0 :=
  Nat.eq_zero_of_le_zero ((maxAPFreeSubsetCard_le k ∅).trans card_empty.le)

end Finset

namespace Set

/-- Any `k`-AP-free subset `A ⊆ s` satisfies `#A ≤ s.maxAPFreeSubsetCard k`. -/
lemma IsAPFreeOfLength.card_le_maxAPFreeSubsetCard {α : Type*} [AddCommMonoid α]
    {k : ℕ} {A s : Finset α} (hA : Set.IsAPFreeOfLength k (A : Set α)) (hsub : A ⊆ s) :
    #A ≤ s.maxAPFreeSubsetCard k := by
  classical
  exact Nat.le_findGreatest (Finset.card_le_card hsub) ⟨A, hsub, rfl, hA⟩

end Set

namespace Nat

/-- The extremal cardinality `r_k(N)` of a `k`-AP-free subset of `{1, ..., N}`. -/
noncomputable def maxAPFreeCard (k N : ℕ) : ℕ :=
  (Finset.Icc 1 N).maxAPFreeSubsetCard k

/-- Definitional unfolding of `Nat.maxAPFreeCard`. -/
lemma maxAPFreeCard_def (k N : ℕ) :
    maxAPFreeCard k N = (Finset.Icc 1 N).maxAPFreeSubsetCard k :=
  rfl

/-- At horizon `N = 0`, `Nat.maxAPFreeCard k 0 = 0`. -/
@[simp]
lemma maxAPFreeCard_zero_right (k : ℕ) : maxAPFreeCard k 0 = 0 := by
  simp [maxAPFreeCard]

/-- Trivial upper bound: `Nat.maxAPFreeCard k N ≤ N`. -/
lemma maxAPFreeCard_le (k N : ℕ) : maxAPFreeCard k N ≤ N := by
  rw [maxAPFreeCard_def]
  calc (Finset.Icc 1 N).maxAPFreeSubsetCard k
      ≤ #(Finset.Icc 1 N) := Finset.maxAPFreeSubsetCard_le k (Finset.Icc 1 N)
    _ = N := by rw [Nat.card_Icc]; omega

/-- Monotonicity of `Nat.maxAPFreeCard k N` in the horizon `N`. -/
lemma maxAPFreeCard_mono {k N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    maxAPFreeCard k N₁ ≤ maxAPFreeCard k N₂ :=
  Finset.maxAPFreeSubsetCard_mono (Finset.Icc_subset_Icc_right h)

end Nat

namespace Set

/-- Any `k`-AP-free subset `A ⊆ Finset.Icc 1 N` satisfies `#A ≤ Nat.maxAPFreeCard k N`. -/
lemma IsAPFreeOfLength.card_le_maxAPFreeCard {k N : ℕ} {A : Finset ℕ}
    (hA : Set.IsAPFreeOfLength k (A : Set ℕ)) (hsub : A ⊆ Finset.Icc 1 N) :
    #A ≤ Nat.maxAPFreeCard k N :=
  hA.card_le_maxAPFreeSubsetCard hsub

end Set

namespace Nat

/-- Shifted real short-interval reduction: any `k`-AP-free finset `A ⊆ (x, x + y] ∩ ℕ` satisfies
`#A ≤ Nat.maxAPFreeCard k ⌈y⌉₊`. -/
theorem card_le_maxAPFreeCard_ceil_of_shortInterval {k : ℕ} {x y : ℝ} {A : Finset ℕ}
    (hA : Set.IsAPFreeOfLength k (A : Set ℕ))
    (hsub : ∀ n ∈ A, x < (n : ℝ) ∧ (n : ℝ) ≤ x + y) :
    #A ≤ maxAPFreeCard k ⌈y⌉₊ := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · let a₀ := A.min' hAne
    have ha₀_mem : a₀ ∈ A := A.min'_mem hAne
    have ha₀_le : ∀ n ∈ A, a₀ ≤ n := fun n hn ↦ A.min'_le n hn
    have ha₀_gt : x < (a₀ : ℝ) := (hsub a₀ ha₀_mem).1
    let A' : Finset ℕ := A.image (· - a₀)
    let B : Finset ℕ := A'.image (· + 1)
    have hA_eq : (A : Set ℕ) = (· + a₀) '' (A' : Set ℕ) := by
      ext n
      simp only [A', Finset.mem_coe, Finset.coe_image, Set.mem_image]
      constructor
      · intro hn
        exact ⟨n - a₀, ⟨n, hn, rfl⟩, Nat.sub_add_cancel (ha₀_le n hn)⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rwa [Nat.sub_add_cancel (ha₀_le u hu)]
    have hA'_free : Set.IsAPFreeOfLength k (A' : Set ℕ) := by
      rw [hA_eq] at hA
      exact (isAPFreeOfLength_image_add_left k (A' : Set ℕ) a₀).mp hA
    have hB_free : Set.IsAPFreeOfLength k (B : Set ℕ) := by
      have hB_coe : (B : Set ℕ) = (· + 1) '' (A' : Set ℕ) := by
        simp [B, Finset.coe_image]
      rw [hB_coe]
      exact (isAPFreeOfLength_image_add_left k (A' : Set ℕ) 1).mpr hA'_free
    have hB_sub : B ⊆ Finset.Icc 1 ⌈y⌉₊ := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨n, hn, rfl⟩
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      have hny : (n : ℝ) ≤ x + y := (hsub n hn).2
      have hdiff_lt : ((n - a₀ : ℕ) : ℝ) < y := by
        rw [Nat.cast_sub (ha₀_le n hn)]
        linarith
      have hdiff_ceil : n - a₀ < ⌈y⌉₊ := by
        by_contra! hge
        have h1 : (⌈y⌉₊ : ℝ) ≤ ((n - a₀ : ℕ) : ℝ) := by exact_mod_cast hge
        linarith [Nat.le_ceil y]
      omega
    have hA'_card : #A' = #A := by
      refine Finset.card_image_of_injOn fun n₁ hn₁ n₂ hn₂ h ↦ ?_
      have h1 := ha₀_le n₁ (Finset.mem_coe.mp hn₁)
      have h2 := ha₀_le n₂ (Finset.mem_coe.mp hn₂)
      omega
    have hB_card : #B = #A := by
      rw [← hA'_card]
      exact Finset.card_image_of_injOn fun u₁ _ u₂ _ h ↦ by omega
    rw [← hB_card]
    exact hB_free.card_le_maxAPFreeCard hB_sub

/-- For `k = 3`, `Nat.maxAPFreeCard 3 N` equals Mathlib's `rothNumberNat N`. -/
theorem maxAPFreeCard_three_eq_rothNumberNat (N : ℕ) :
    maxAPFreeCard 3 N = rothNumberNat N := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht_sub, ht_card, ht_free⟩ :=
      Finset.maxAPFreeSubsetCard_spec 3 (Finset.Icc 1 N)
    change #t = maxAPFreeCard 3 N at ht_card
    let t' : Finset ℕ := t.image (· - 1)
    have ht_ge1 : ∀ x ∈ t, 1 ≤ x ∧ x ≤ N := fun x hx ↦ Finset.mem_Icc.mp (ht_sub hx)
    have ht'_sub : ∀ x ∈ t', x < N := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyb := ht_ge1 y hy
      omega
    have ht'_card : #t' = #t := Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h ↦ by
      have h1 := (ht_ge1 x₁ (Finset.mem_coe.mp hx₁)).1
      have h2 := (ht_ge1 x₂ (Finset.mem_coe.mp hx₂)).1
      omega
    have ht_eq : (t : Set ℕ) = (· + 1) '' (t' : Set ℕ) := by
      ext x
      simp only [t', Finset.mem_coe, Finset.coe_image, Set.mem_image]
      constructor
      · intro hx
        exact ⟨x - 1, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (ht_ge1 x hx).1⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rwa [Nat.sub_add_cancel (ht_ge1 y hy).1]
    have ht'_free : ThreeAPFree (t' : Set ℕ) := by
      rw [← isAPFreeOfLength_three_iff_threeAPFree]
      rw [ht_eq] at ht_free
      exact (isAPFreeOfLength_image_add_left 3 (t' : Set ℕ) 1).mp ht_free
    exact ThreeAPFree.le_rothNumberNat t' ht'_free ht'_sub (ht'_card.trans ht_card)
  · obtain ⟨t, ht_sub, ht_card, ht_free⟩ := rothNumberNat_spec N
    let t' : Finset ℕ := t.image (· + 1)
    have ht'_sub : t' ⊆ Finset.Icc 1 N := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyN := Finset.mem_range.mp (ht_sub hy)
      rw [Finset.mem_Icc]
      omega
    have ht'_card : #t' = #t := Finset.card_image_of_injOn fun x₁ _ x₂ _ h ↦ by omega
    have ht'_free : Set.IsAPFreeOfLength 3 (t' : Set ℕ) := by
      have hcoe : (t' : Set ℕ) = (· + 1) '' (t : Set ℕ) := by simp [t', Finset.coe_image]
      rw [hcoe, isAPFreeOfLength_image_add_left]
      exact isAPFreeOfLength_three_iff_threeAPFree.mpr ht_free
    rw [← ht_card, ← ht'_card]
    exact ht'_free.card_le_maxAPFreeCard ht'_sub

/-! ### 3. Unconditional base cases and hypothesis-sharpness witnesses -/

/-- Exact value at `k = 0`: every subset of `{1, ..., N}` is vacuously `0`-AP-free, so
`Nat.maxAPFreeCard 0 N = N`. -/
theorem maxAPFreeCard_zero_left (N : ℕ) : maxAPFreeCard 0 N = N := by
  refine le_antisymm (maxAPFreeCard_le 0 N) ?_
  have hcard : #(Finset.Icc 1 N) = N := by rw [Nat.card_Icc]; omega
  calc N = #(Finset.Icc 1 N) := hcard.symm
    _ ≤ maxAPFreeCard 0 N :=
        (Set.isAPFreeOfLength_zero _).card_le_maxAPFreeCard (Finset.Subset.refl _)

/-- Exact value at `k = 1`: every subset of `{1, ..., N}` is trivially `1`-AP-free, so
`Nat.maxAPFreeCard 1 N = N`. -/
theorem maxAPFreeCard_one_left (N : ℕ) : maxAPFreeCard 1 N = N := by
  refine le_antisymm (maxAPFreeCard_le 1 N) ?_
  have hcard : #(Finset.Icc 1 N) = N := by rw [Nat.card_Icc]; omega
  calc N = #(Finset.Icc 1 N) := hcard.symm
    _ ≤ maxAPFreeCard 1 N :=
        (Set.isAPFreeOfLength_one _).card_le_maxAPFreeCard (Finset.Subset.refl _)

/-- Exact value at `k = 2`: for `N ≥ 1`, `Nat.maxAPFreeCard 2 N = 1`. -/
theorem maxAPFreeCard_two_left {N : ℕ} (hN : 1 ≤ N) : maxAPFreeCard 2 N = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, _, ht_card, ht_free⟩ := Finset.maxAPFreeSubsetCard_spec 2 (Finset.Icc 1 N)
    change #t = maxAPFreeCard 2 N at ht_card
    have hsub : (t : Set ℕ).Subsingleton := isAPFreeOfLength_two_iff_subsingleton.mp ht_free
    rw [← ht_card]
    exact Finset.card_le_one.mpr hsub
  · have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N := by
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    have hfree : Set.IsAPFreeOfLength 2 (({1} : Finset ℕ) : Set ℕ) := by
      rw [Finset.coe_singleton]
      exact Set.isAPFreeOfLength_singleton 2 1
    simpa using hfree.card_le_maxAPFreeCard hsub

/-- When `N < k`, the full interval `{1, ..., N}` is `k`-AP-free, so `Nat.maxAPFreeCard k N = N`.
-/
theorem maxAPFreeCard_eq_self_of_lt {k N : ℕ} (hN : N < k) : maxAPFreeCard k N = N := by
  refine le_antisymm (maxAPFreeCard_le k N) ?_
  have hcard : #(Finset.Icc 1 N) = N := by rw [Nat.card_Icc]; omega
  have hfree : Set.IsAPFreeOfLength k ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) := by
    rcases lt_or_ge k 2 with hk2 | hk2
    · rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
      · omega
      · exact Set.isAPFreeOfLength_one _
    · rw [isAPFreeOfLength_iff_pos_step hk2]
      intro a d hd had
      have ha0 : 1 ≤ a := (Finset.mem_Icc.mp (by simpa using had 0 (by omega))).1
      have hak : a + (k - 1) * d ≤ N := (Finset.mem_Icc.mp (had (k - 1) (by omega))).2
      have hk_mul : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right (k - 1) hd
      omega
  calc N = #(Finset.Icc 1 N) := hcard.symm
    _ ≤ maxAPFreeCard k N := hfree.card_le_maxAPFreeCard (Finset.Subset.refl _)

/-- Unconditional standard Lean axioms base case at `k = 2`: `Nat.maxAPFreeCard 2 N = 1`
satisfies the Leng–Sah–Sawhney bound with `C = 1` and `c = 1` for all `N ≥ 3`. -/
theorem leng_sah_sawhney_bound_two :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
      (maxAPFreeCard 2 N : ℝ) ≤
        C * (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c) := by
  refine ⟨1, one_pos, 1, one_pos, fun N hN ↦ ?_⟩
  rw [maxAPFreeCard_two_left (by omega), Nat.cast_one, one_mul, Real.rpow_one]
  have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have heN : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) h3N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_gt : 1 < Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) heN
  have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlog_gt
  rw [Real.exp_neg, Real.exp_log hlog_pos, ← div_eq_mul_inv]
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hN_pos]
  exact (one_le_div hlog_pos).mpr hlog_le

/-- Hypothesis-sharpness refutation for `k ≤ 1`: `Nat.maxAPFreeCard k N = N` grows linearly and
violates every `C * N * exp (-(log (log N)) ^ c)` bound with `c > 0`. -/
theorem not_leng_sah_sawhney_bound_of_le_one {k : ℕ} (hk : k ≤ 1) :
    ¬ (∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
      (maxAPFreeCard k N : ℝ) ≤
        C * (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c)) := by
  rintro ⟨C, _, c, hc, hbound⟩
  have hcard_eq : ∀ N : ℕ, maxAPFreeCard k N = N := fun N ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact maxAPFreeCard_zero_left N
    · exact maxAPFreeCard_one_left N
  have htend : Filter.Tendsto
      (fun N : ℕ ↦ Real.exp ((Real.log (Real.log (N : ℝ))) ^ c)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop hc).comp
        (Real.tendsto_log_atTop.comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  obtain ⟨N, hN3, hNC⟩ :=
    ((Filter.eventually_ge_atTop 3).and (htend.eventually_gt_atTop C)).exists
  have hN := hbound N hN3
  rw [hcard_eq N] at hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hle : Real.exp ((Real.log (Real.log (N : ℝ))) ^ c) * (N : ℝ) ≤ C * (N : ℝ) := by
    rw [Real.exp_neg] at hN
    calc Real.exp ((Real.log (Real.log (N : ℝ))) ^ c) * (N : ℝ)
        = (N : ℝ) * Real.exp ((Real.log (Real.log (N : ℝ))) ^ c) := mul_comm _ _
      _ ≤ (C * (N : ℝ) * (Real.exp ((Real.log (Real.log (N : ℝ))) ^ c))⁻¹) *
            Real.exp ((Real.log (Real.log (N : ℝ))) ^ c) :=
          mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
      _ = C * (N : ℝ) := by
          rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hC_ge : Real.exp ((Real.log (Real.log (N : ℝ))) ^ c) ≤ C :=
    le_of_mul_le_mul_right hle hN_pos
  linarith

/-- Base-`3` integers in `{0, ..., 3^m - 1}` whose ternary digits all belong to `{0, 1}`. -/
private def cantorZeroOne : ℕ → Finset ℕ
  | 0 => {0}
  | m + 1 => (cantorZeroOne m).image (3 * ·) ∪ (cantorZeroOne m).image (3 * · + 1)

private lemma cantorZeroOne_subset_range (m : ℕ) :
    cantorZeroOne m ⊆ Finset.range (3 ^ m) := by
  induction m with
  | zero => simp [cantorZeroOne]
  | succ m ih =>
    intro x hx
    simp only [cantorZeroOne, Finset.mem_union, Finset.mem_image] at hx
    rw [Finset.mem_range, pow_succ']
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      have hy_lt := Finset.mem_range.mp (ih hy) <;> omega

private lemma card_cantorZeroOne (m : ℕ) : #(cantorZeroOne m) = 2 ^ m := by
  induction m with
  | zero => simp [cantorZeroOne]
  | succ m ih =>
    rw [cantorZeroOne, Finset.card_union_of_disjoint]
    · have h1 : #((cantorZeroOne m).image (3 * ·)) = #(cantorZeroOne m) :=
        Finset.card_image_of_injective _ fun x y h ↦ by omega
      have h2 : #((cantorZeroOne m).image (3 * · + 1)) = #(cantorZeroOne m) :=
        Finset.card_image_of_injective _ fun x y h ↦ by omega
      rw [h1, h2, ih, pow_succ']
      ring
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨y, _, hxy⟩
      omega

private lemma threeAPFree_cantorZeroOne (m : ℕ) :
    ThreeAPFree (cantorZeroOne m : Set ℕ) := by
  induction m with
  | zero =>
    change ThreeAPFree (({0} : Finset ℕ) : Set ℕ)
    rw [Finset.coe_singleton]
    exact threeAPFree_singleton 0
  | succ m ih =>
    intro a ha b hb c hc habc
    simp only [Finset.mem_coe, cantorZeroOne, Finset.mem_union, Finset.mem_image] at ha hb hc
    rcases ha with ⟨xa, hxa, rfl⟩ | ⟨xa, hxa, rfl⟩ <;>
      rcases hb with ⟨xb, hxb, rfl⟩ | ⟨xb, hxb, rfl⟩ <;>
      rcases hc with ⟨xc, hxc, rfl⟩ | ⟨xc, hxc, rfl⟩
    · have hx := ih hxa hxb hxc (by omega); omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hx := ih hxa hxb hxc (by omega); omega

/-- Cantor base-`3` `{0, 1}`-digit construction: for every `k ≥ 3` and `m : ℕ`,
`2 ^ m ≤ Nat.maxAPFreeCard k (3 ^ m)`. -/
theorem two_pow_le_maxAPFreeCard_three_pow {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    2 ^ m ≤ maxAPFreeCard k (3 ^ m) := by
  let A : Finset ℕ := (cantorZeroOne m).image (· + 1)
  have hA_sub : A ⊆ Finset.Icc 1 (3 ^ m) := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hy_lt := Finset.mem_range.mp (cantorZeroOne_subset_range m hy)
    rw [Finset.mem_Icc]
    omega
  have hA_card : #A = 2 ^ m := by
    rw [← card_cantorZeroOne m]
    exact Finset.card_image_of_injective _ fun x y h ↦ by omega
  have hA_free3 : Set.IsAPFreeOfLength 3 (A : Set ℕ) := by
    have hcoe : (A : Set ℕ) = (· + 1) '' (cantorZeroOne m : Set ℕ) := by
      simp [A, Finset.coe_image]
    rw [hcoe, isAPFreeOfLength_image_add_left, isAPFreeOfLength_three_iff_threeAPFree]
    exact threeAPFree_cantorZeroOne m
  have hA_freek : Set.IsAPFreeOfLength k (A : Set ℕ) :=
    IsAPFreeOfLength.mono_length (by omega : 2 ≤ 3) hk hA_free3
  rw [← hA_card]
  exact hA_freek.card_le_maxAPFreeCard hA_sub

/-- Power-saving refutation for `k ≥ 3`: for any exponent `θ < log 2 / log 3`, no constant `C > 0`
satisfies `Nat.maxAPFreeCard k N ≤ C * N ^ θ` for all `N ≥ 1`. -/
theorem not_exists_rpow_bound_maxAPFreeCard {k : ℕ} (hk : 3 ≤ k) {θ : ℝ}
    (hθ : θ < Real.log 2 / Real.log 3) :
    ¬ (∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → (maxAPFreeCard k N : ℝ) ≤ C * (N : ℝ) ^ θ) := by
  rintro ⟨C, hC, hbound⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδ_pos : 0 < Real.log 2 - θ * Real.log 3 := by
    have hmul : θ * Real.log 3 < Real.log 2 := (lt_div_iff₀ hlog3_pos).mp hθ
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log C / (Real.log 2 - θ * Real.log 3))
  have hm_mul : Real.log C < (m : ℝ) * (Real.log 2 - θ * Real.log 3) :=
    (div_lt_iff₀ hδ_pos).mp hm
  have hpow_gt : C < Real.exp ((m : ℝ) * (Real.log 2 - θ * Real.log 3)) := by
    rw [← Real.exp_log hC]
    exact Real.exp_lt_exp.mpr hm_mul
  have h1 : (1 : ℕ) ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have hcard_le : ((2 : ℝ) ^ m) ≤ (maxAPFreeCard k (3 ^ m) : ℝ) := by
    exact_mod_cast two_pow_le_maxAPFreeCard_three_pow hk m
  have hbd := hcard_le.trans (hbound (3 ^ m) h1)
  have h2_eq : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have h3_eq : ((3 ^ m : ℕ) : ℝ) ^ θ = Real.exp ((m : ℝ) * (θ * Real.log 3)) := by
    push_cast
    rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    ring_nf
  rw [h2_eq, h3_eq] at hbd
  have hexp3_pos : 0 < Real.exp ((m : ℝ) * (θ * Real.log 3)) := Real.exp_pos _
  have hdiv : Real.exp ((m : ℝ) * (Real.log 2 - θ * Real.log 3)) ≤ C := by
    have hsub : (m : ℝ) * (Real.log 2 - θ * Real.log 3) =
        (m : ℝ) * Real.log 2 - (m : ℝ) * (θ * Real.log 3) := by ring
    rw [hsub, Real.exp_sub, div_le_iff₀ hexp3_pos]
    exact hbd
  linarith

/-! ### 4. Leng–Sah–Sawhney quantitative bound predicate and corollaries -/

/-- **Leng–Sah–Sawhney quantitative Szemerédi bound** (Leng, Sah, and Sawhney, *Ann. of Math.* (2)
**200** (2024), no. 3, 1083–1243, Theorem 1.1): there exist constants `C > 0` and `c > 0` such that
for every integer `N ≥ 3`,
`Nat.maxAPFreeCard k N ≤ C * N * Real.exp (-(Real.log (Real.log N)) ^ c)`.
Proved unconditionally for `k = 2` (`Nat.lengSahSawhneyBound_two`), false for `k ≤ 1`
(`Nat.not_lengSahSawhneyBound_of_le_one`), and established for every integer `k ≥ 5` by
Leng–Sah–Sawhney (2024). -/
def LengSahSawhneyBound (k : ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
    (maxAPFreeCard k N : ℝ) ≤
      C * (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c)

/-- Definitional unfolding of `Nat.LengSahSawhneyBound`. -/
theorem lengSahSawhneyBound_def (k : ℕ) :
    LengSahSawhneyBound k =
      (∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
        (maxAPFreeCard k N : ℝ) ≤
          C * (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c)) :=
  rfl

/-- Characterization of `Nat.LengSahSawhneyBound`. -/
@[simp]
theorem lengSahSawhneyBound_iff (k : ℕ) :
    LengSahSawhneyBound k ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
        (maxAPFreeCard k N : ℝ) ≤
          C * (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c) :=
  Iff.rfl

/-- Unconditional verification of `Nat.LengSahSawhneyBound 2`. -/
theorem lengSahSawhneyBound_two : LengSahSawhneyBound 2 :=
  leng_sah_sawhney_bound_two

/-- Sharpness: `Nat.LengSahSawhneyBound k` fails whenever `k ≤ 1`. -/
theorem not_lengSahSawhneyBound_of_le_one {k : ℕ} (hk : k ≤ 1) : ¬ LengSahSawhneyBound k :=
  not_leng_sah_sawhney_bound_of_le_one hk

/-- Subset form of `Nat.LengSahSawhneyBound` on `Finset.Icc 1 N`: if `LengSahSawhneyBound k`,
there exist constants `C ≥ 1` and `c > 0` such that every `k`-AP-free subset `A ⊆ Finset.Icc 1 N`
with `N ≥ 3` satisfies `#A ≤ C * N * Real.exp (-(Real.log (Real.log N)) ^ c)`. -/
theorem LengSahSawhneyBound.Icc {k : ℕ} (hLSS : LengSahSawhneyBound k) :
    ∃ C ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ N : ℕ, 3 ≤ N → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → Set.IsAPFreeOfLength k (A : Set ℕ) →
        (#A : ℝ) ≤ C * (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c) := by
  obtain ⟨C₀, _, c, hc, hbound⟩ := hLSS
  refine ⟨max C₀ 1, le_max_right C₀ 1, c, hc, fun N hN A hsub hA ↦ ?_⟩
  have hcard : (#A : ℝ) ≤ (maxAPFreeCard k N : ℝ) := by
    exact_mod_cast hA.card_le_maxAPFreeCard hsub
  have hC : C₀ ≤ max C₀ 1 := le_max_left C₀ 1
  have hnonneg : 0 ≤ (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c) := by positivity
  calc (#A : ℝ)
      ≤ (maxAPFreeCard k N : ℝ) := hcard
    _ ≤ C₀ * (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c) := hbound N hN
    _ = C₀ * ((N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c)) := by ring
    _ ≤ max C₀ 1 * ((N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c)) :=
        mul_le_mul_of_nonneg_right hC hnonneg
    _ = max C₀ 1 * (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ c) := by ring

/-- Shifted real short-interval form of `Nat.LengSahSawhneyBound`: if `LengSahSawhneyBound k`,
there exist constants `C ≥ 1` and `c > 0` such that for all `x, y : ℝ` with `Real.exp 1 ≤ y`,
every `k`-AP-free finset `A ⊆ (x, x + y] ∩ ℕ` satisfies
`#A ≤ C * y * Real.exp (-(Real.log (Real.log y)) ^ c)`. -/
theorem LengSahSawhneyBound.short_interval {k : ℕ} (hLSS : LengSahSawhneyBound k) :
    ∃ C ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ {x y : ℝ}, Real.exp 1 ≤ y →
      ∀ {A : Finset ℕ}, Set.IsAPFreeOfLength k (A : Set ℕ) →
        (∀ n ∈ A, x < (n : ℝ) ∧ (n : ℝ) ≤ x + y) →
          (#A : ℝ) ≤ C * y * Real.exp (-(Real.log (Real.log y)) ^ c) := by
  obtain ⟨C₀, hC₀, c, hc, hbound⟩ := hLSS
  refine ⟨max (2 * C₀) 1, le_max_right _ 1, c, hc, fun {x y} hy {A} hA hsub ↦ ?_⟩
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hy2 : (2 : ℝ) < y := lt_of_lt_of_le he_gt2 hy
  have hy_pos : 0 < y := by linarith
  have hceil_ge : 3 ≤ ⌈y⌉₊ := by
    have h2_lt : (2 : ℝ) < (⌈y⌉₊ : ℝ) := lt_of_lt_of_le hy2 (Nat.le_ceil y)
    have : 2 < ⌈y⌉₊ := by exact_mod_cast h2_lt
    omega
  have hceil_le : (⌈y⌉₊ : ℝ) ≤ 2 * y := by
    have hlt := Nat.ceil_lt_add_one hy_pos.le
    linarith
  have hlog_ge1 : 1 ≤ Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hy
  have hlog_pos : 0 < Real.log y := zero_lt_one.trans_le hlog_ge1
  have hlog_le : Real.log y ≤ Real.log (⌈y⌉₊ : ℝ) :=
    Real.log_le_log hy_pos (Nat.le_ceil y)
  have hloglog_nonneg : 0 ≤ Real.log (Real.log y) := Real.log_nonneg hlog_ge1
  have hloglog_le : Real.log (Real.log y) ≤ Real.log (Real.log (⌈y⌉₊ : ℝ)) :=
    Real.log_le_log hlog_pos hlog_le
  have hrpow_le : (Real.log (Real.log y)) ^ c ≤ (Real.log (Real.log (⌈y⌉₊ : ℝ))) ^ c :=
    Real.rpow_le_rpow hloglog_nonneg hloglog_le hc.le
  have hexp_le :
      Real.exp (-(Real.log (Real.log (⌈y⌉₊ : ℝ))) ^ c) ≤
        Real.exp (-(Real.log (Real.log y)) ^ c) :=
    Real.exp_le_exp.mpr (neg_le_neg hrpow_le)
  have hcard : (#A : ℝ) ≤ (maxAPFreeCard k ⌈y⌉₊ : ℝ) := by
    exact_mod_cast card_le_maxAPFreeCard_ceil_of_shortInterval hA hsub
  have hbd := hbound ⌈y⌉₊ hceil_ge
  have hexp_y_pos : 0 ≤ Real.exp (-(Real.log (Real.log y)) ^ c) := (Real.exp_pos _).le
  calc (#A : ℝ)
      ≤ (maxAPFreeCard k ⌈y⌉₊ : ℝ) := hcard
    _ ≤ C₀ * (⌈y⌉₊ : ℝ) * Real.exp (-(Real.log (Real.log (⌈y⌉₊ : ℝ))) ^ c) := hbd
    _ ≤ C₀ * (2 * y) * Real.exp (-(Real.log (Real.log y)) ^ c) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hceil_le hC₀.le) hexp_le
          (Real.exp_pos _).le (by positivity)
    _ = (2 * C₀) * (y * Real.exp (-(Real.log (Real.log y)) ^ c)) := by ring
    _ ≤ max (2 * C₀) 1 * (y * Real.exp (-(Real.log (Real.log y)) ^ c)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ 1) (mul_nonneg hy_pos.le hexp_y_pos)
    _ = max (2 * C₀) 1 * y * Real.exp (-(Real.log (Real.log y)) ^ c) := by ring

end Nat
