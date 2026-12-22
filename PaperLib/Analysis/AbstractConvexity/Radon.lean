module

public import PaperLib.Analysis.AbstractConvexity.ClosureSpace
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card

/-!
# Abstract Radon Partitions and Radon Numbers

This module develops the axiomatic theory of Radon partitions and Radon numbers on arbitrary
closure spaces `Convex.ClosureSpace X` (following van de Vel, *Theory of Convex Structures*,
1993, and Eckhoff, 2000):

1. **Radon partitions (`Convex.ClosureSpace.HasRadonPartition`)**: a subset `P ⊆ X` admits a
   Radon `k`-partition if `P` decomposes into `k` pairwise disjoint parts whose convex hulls have
   a common point. We establish emptiness/singleton obstructions, part nonemptiness and
   injectivity, monotonicity under subset inclusion (`HasRadonPartition.mono`) and partition
   merging (`HasRadonPartition.mono_left`), finset equivalence, and the binary characterization
   `hasRadonPartition_two_iff`.
2. **Radon numbers (`Convex.ClosureSpace.radonNumber`)**: the smallest `n : ℕ` (in `ℕ∞`) such
   that every subset of `X` of cardinality at least `n` admits a Radon `k`-partition, together
   with `ℕ∞` and finset characterizations, witness bounds, monotonicity in `k`, empty-space
   behavior (`radonNumber_of_isEmpty`), and lower bounds `1 ≤ C.radonNumber k` and
   `2 ≤ C.radonNumber k`.
3. **Intended-domain witnesses**: exact evaluations for standard 1-dimensional real convexity
   (`radonNumber_ofModule_real_two`, giving `r₂(ℝ) = 3`) and finite discrete convexity
   (`radonNumber_discrete_fin`, giving `r_k(Fin n) = n + 1` for `2 ≤ k`).

## Main declarations

- `Convex.ClosureSpace.HasRadonPartition`, `Convex.ClosureSpace.hasRadonPartition_def`,
  `Convex.ClosureSpace.hasRadonPartition_iff`,
  `Convex.ClosureSpace.not_hasRadonPartition_empty`,
  `Convex.ClosureSpace.HasRadonPartition.nonempty_part`,
  `Convex.ClosureSpace.HasRadonPartition.injective_parts`,
  `Convex.ClosureSpace.HasRadonPartition.nonempty`,
  `Convex.ClosureSpace.HasRadonPartition.mono`,
  `Convex.ClosureSpace.HasRadonPartition.mono_left`,
  `Convex.ClosureSpace.hasRadonPartition_finset_iff`,
  `Convex.ClosureSpace.hasRadonPartition_two_iff`,
  `Convex.ClosureSpace.not_hasRadonPartition_singleton`.
- `Convex.ClosureSpace.radonNumber`, `Convex.ClosureSpace.radonNumber_def`,
  `Convex.ClosureSpace.radonNumber_le_iff`, `Convex.ClosureSpace.radonNumber_le_iff_finset`,
  `Convex.ClosureSpace.radonNumber_le_iff_finset_eq`,
  `Convex.ClosureSpace.le_radonNumber_of_witness`,
  `Convex.ClosureSpace.lt_radonNumber_iff`,
  `Convex.ClosureSpace.exists_witness_of_lt_radonNumber`,
  `Convex.ClosureSpace.radonNumber_eq_top_iff`,
  `Convex.ClosureSpace.radonNumber_eq_coe_iff`,
  `Convex.ClosureSpace.one_le_radonNumber`, `Convex.ClosureSpace.two_le_radonNumber`,
  `Convex.ClosureSpace.radonNumber_mono_left`, `Convex.ClosureSpace.radonNumber_of_isEmpty`,
  `Convex.ClosureSpace.nonempty_of_one_lt_radonNumber`,
  `Convex.ClosureSpace.nonempty_of_two_lt_radonNumber`,
  `Convex.ClosureSpace.radonNumber_one`.
- `Convex.ClosureSpace.radonNumber_ofModule_real_two`,
  `Convex.ClosureSpace.radonNumber_discrete_fin`.

## References

* Boris Bukh, *Radon partitions in convexity spaces*, arXiv:1009.2384 (2010) (source licensed
  under CC-PDDC).
-/

public section

open Set
open scoped Function

namespace Convex.ClosureSpace

section RadonPartition

variable {X : Type*} (C : ClosureSpace X)

/-- A subset `P ⊆ X` admits a *Radon `k`-partition* in a closure space `C` if `P` can be
decomposed into `k` pairwise disjoint subsets whose `C`-hulls have nonempty common
intersection. -/
def HasRadonPartition (k : ℕ) (P : Set X) : Prop :=
  ∃ parts : Fin k → Set X,
    Pairwise (Disjoint on parts) ∧ (⋃ i, parts i) = P ∧ (⋂ i, C.hull (parts i)).Nonempty

/-- Definitional unfolding of `Convex.ClosureSpace.HasRadonPartition`. -/
theorem hasRadonPartition_def (k : ℕ) (P : Set X) :
    C.HasRadonPartition k P =
      ∃ parts : Fin k → Set X,
        Pairwise (Disjoint on parts) ∧ (⋃ i, parts i) = P ∧
          (⋂ i, C.hull (parts i)).Nonempty := by rfl

/-- Characterization of `Convex.ClosureSpace.HasRadonPartition`. -/
theorem hasRadonPartition_iff {k : ℕ} {P : Set X} :
    C.HasRadonPartition k P ↔
      ∃ parts : Fin k → Set X,
        Pairwise (Disjoint on parts) ∧ (⋃ i, parts i) = P ∧
          (⋂ i, C.hull (parts i)).Nonempty := by exact Iff.rfl

/-- Every part in a family whose `C`-hulls have nonempty intersection is nonempty. -/
theorem HasRadonPartition.nonempty_part {C : ClosureSpace X} {k : ℕ} {parts : Fin k → Set X}
    (hinter : (⋂ i, C.hull (parts i)).Nonempty) (i : Fin k) : (parts i).Nonempty := by
  obtain ⟨x, hx⟩ := hinter
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hxi := Set.mem_iInter.mp hx i
  rw [h, C.hull_empty] at hxi
  exact hxi

/-- Pairwise disjoint sets whose `C`-hulls have nonempty intersection are pairwise distinct. -/
theorem HasRadonPartition.injective_parts {C : ClosureSpace X} {k : ℕ} {parts : Fin k → Set X}
    (hdisj : Pairwise (Disjoint on parts))
    (hinter : (⋂ i, C.hull (parts i)).Nonempty) : Function.Injective parts := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := HasRadonPartition.nonempty_part hinter i
  exact Set.disjoint_left.mp (hdisj hne) hx (hij ▸ hx)

/-- The empty set admits no Radon `k`-partition for `1 ≤ k`. -/
@[simp]
theorem not_hasRadonPartition_empty {k : ℕ} (hk : 1 ≤ k) : ¬ C.HasRadonPartition k ∅ := by
  rintro ⟨parts, -, hunion, hinter⟩
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨x, hx⟩ := HasRadonPartition.nonempty_part hinter i₀
  exact (hunion ▸ Set.subset_iUnion parts i₀) hx

/-- Any set admitting a Radon `k`-partition for `1 ≤ k` is nonempty. -/
theorem HasRadonPartition.nonempty {C : ClosureSpace X} {k : ℕ} (hk : 1 ≤ k) {P : Set X}
    (hP : C.HasRadonPartition k P) : P.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  exact C.not_hasRadonPartition_empty hk hP

/-- Monotonicity of Radon `k`-partitions under subset inclusion for `1 ≤ k`: extra elements of
`Q \ P` are absorbed into part `0`. -/
theorem HasRadonPartition.mono {C : ClosureSpace X} {P Q : Set X} (hPQ : P ⊆ Q) {k : ℕ}
    (hk : 1 ≤ k) (hP : C.HasRadonPartition k P) : C.HasRadonPartition k Q := by
  classical
  obtain ⟨parts, hdisj, hunion, hinter⟩ := hP
  let i₀ : Fin k := ⟨0, hk⟩
  let parts' : Fin k → Set X := fun i ↦ if i = i₀ then parts i ∪ (Q \ P) else parts i
  refine ⟨parts', ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [Function.onFun, parts']
    split_ifs with hi hj
    · exact (hij (hi.trans hj.symm)).elim
    · have hsub : parts j ⊆ P := hunion ▸ Set.subset_iUnion parts j
      exact (hdisj hij).union_left (Set.disjoint_left.mpr fun _ hx hj ↦ hx.2 (hsub hj))
    · have hsub : parts i ⊆ P := hunion ▸ Set.subset_iUnion parts i
      exact (hdisj hij).union_right (Set.disjoint_left.mpr fun _ hi hx ↦ hx.2 (hsub hi))
    · exact hdisj hij
  · ext x
    simp only [Set.mem_iUnion, parts']
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h
      · rcases hi with hi | ⟨hxQ, -⟩
        · exact hPQ (hunion ▸ Set.mem_iUnion.mpr ⟨i, hi⟩)
        · exact hxQ
      · exact hPQ (hunion ▸ Set.mem_iUnion.mpr ⟨i, hi⟩)
    · intro hxQ
      by_cases hxP : x ∈ P
      · rw [← hunion] at hxP
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxP
        refine ⟨i, ?_⟩
        split_ifs
        · exact Or.inl hi
        · exact hi
      · refine ⟨i₀, ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact Or.inr ⟨hxQ, hxP⟩
  · obtain ⟨x, hx⟩ := hinter
    refine ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    have hxi := Set.mem_iInter.mp hx i
    dsimp only [parts']
    split_ifs
    · exact C.hull_mono Set.subset_union_left hxi
    · exact hxi

/-- Antitonicity of Radon `k`-partitions in the number of parts `k` (for `1 ≤ k₁ ≤ k₂`):
parts indexed from `k₁ - 1` to `k₂ - 1` are merged into a single part. -/
theorem HasRadonPartition.mono_left {C : ClosureSpace X} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (h : k₁ ≤ k₂) {P : Set X} (hP : C.HasRadonPartition k₂ P) :
    C.HasRadonPartition k₁ P := by
  obtain ⟨parts, hdisj, hunion, hinter⟩ := hP
  let f : Fin k₂ → Fin k₁ := fun j ↦ ⟨min j.val (k₁ - 1), by omega⟩
  let parts' : Fin k₁ → Set X := fun i ↦ ⋃ (j : Fin k₂) (_ : f j = i), parts j
  refine ⟨parts', ?_, ?_, ?_⟩
  · intro i₁ i₂ hii
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [parts', Set.mem_iUnion, exists_prop] at hx₁ hx₂
    obtain ⟨j₁, hj₁, hxj₁⟩ := hx₁
    obtain ⟨j₂, hj₂, hxj₂⟩ := hx₂
    have hne : j₁ ≠ j₂ := fun heq ↦ hii (hj₁ ▸ hj₂ ▸ heq ▸ rfl)
    exact Set.disjoint_left.mp (hdisj hne) hxj₁ hxj₂
  · ext x
    rw [← hunion]
    simp only [parts', Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, j, _, hxj⟩ ↦ ⟨j, hxj⟩, fun ⟨j, hxj⟩ ↦ ⟨f j, j, rfl, hxj⟩⟩
  · obtain ⟨x, hx⟩ := hinter
    refine ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    let j : Fin k₂ := ⟨i.val, by omega⟩
    have hfj : f j = i := Fin.ext (by simp [f, j]; omega)
    have hsub : parts j ⊆ parts' i := fun y hy ↦
      Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hfj, hy⟩⟩
    exact C.hull_mono hsub (Set.mem_iInter.mp hx j)

/-- Finset characterization of `HasRadonPartition` on a finite set `(P : Set X)`. -/
theorem hasRadonPartition_finset_iff [DecidableEq X] {k : ℕ} (P : Finset X) :
    C.HasRadonPartition k (P : Set X) ↔
      ∃ parts : Fin k → Finset X,
        Pairwise (Disjoint on parts) ∧ Finset.univ.biUnion parts = P ∧
          (⋂ i, C.hull (parts i : Set X)).Nonempty := by
  classical
  constructor
  · rintro ⟨parts, hdisj, hunion, hinter⟩
    have hfin : ∀ i : Fin k, (parts i).Finite := fun i ↦
      P.finite_toSet.subset (hunion ▸ Set.subset_iUnion parts i)
    refine ⟨fun i ↦ (hfin i).toFinset, ?_, ?_, ?_⟩
    · intro i j hij
      simpa [Finset.disjoint_coe] using hdisj hij
    · apply Finset.coe_injective
      rw [Finset.coe_biUnion, Finset.coe_univ]
      simpa using hunion
    · simpa using hinter
  · rintro ⟨parts, hdisj, hunion, hinter⟩
    refine ⟨fun i ↦ (parts i : Set X), ?_, ?_, hinter⟩
    · intro i j hij
      simpa [Finset.disjoint_coe] using hdisj hij
    · rw [← hunion, Finset.coe_biUnion, Finset.coe_univ]
      simp

/-- Two-part characterization of `HasRadonPartition`: `P` has a Radon `2`-partition if and only
if `P` is the union of two disjoint subsets whose `C`-hulls intersect. -/
theorem hasRadonPartition_two_iff (P : Set X) :
    C.HasRadonPartition 2 P ↔
      ∃ A B : Set X, A ∪ B = P ∧ Disjoint A B ∧ (C.hull A ∩ C.hull B).Nonempty := by
  constructor
  · rintro ⟨parts, hdisj, hunion, hinter⟩
    refine ⟨parts 0, parts 1, ?_, hdisj (by decide), ?_⟩
    · rw [← hunion]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two]
    · obtain ⟨x, hx⟩ := hinter
      exact ⟨x, Set.mem_iInter.mp hx 0, Set.mem_iInter.mp hx 1⟩
  · rintro ⟨A, B, hunion, hdisj, hinter⟩
    let parts : Fin 2 → Set X := fun i ↦ if i = 0 then A else B
    refine ⟨parts, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [Function.onFun, parts]
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa using hdisj
      · simpa using hdisj.symm
      · exact (hij rfl).elim
    · rw [← hunion]
      ext x
      simp [Fin.exists_fin_two, parts]
    · obtain ⟨x, hxA, hxB⟩ := hinter
      refine ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
      fin_cases i
      · simpa [parts] using hxA
      · simpa [parts] using hxB

/-- No singleton set `{x}` admits a Radon `k`-partition for `2 ≤ k`. -/
theorem not_hasRadonPartition_singleton {k : ℕ} (hk : 2 ≤ k) (x : X) :
    ¬ C.HasRadonPartition k {x} := by
  rintro ⟨parts, hdisj, hunion, hinter⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨a, ha⟩ := HasRadonPartition.nonempty_part hinter i₀
  obtain ⟨b, hb⟩ := HasRadonPartition.nonempty_part hinter i₁
  have hax : a = x := Set.mem_singleton_iff.mp ((hunion ▸ Set.subset_iUnion parts i₀) ha)
  have hbx : b = x := Set.mem_singleton_iff.mp ((hunion ▸ Set.subset_iUnion parts i₁) hb)
  exact Set.disjoint_left.mp (hdisj hne) ha (hax ▸ hbx ▸ hb)

end RadonPartition

section RadonNumber

variable {X : Type*} (C : ClosureSpace X)

/-- The *`k`-th Radon number* of a closure space `C` in `ℕ∞`: the infimum of all natural
numbers `n` such that every subset of `X` of `encard` at least `n` admits a Radon `k`-partition
(or `⊤` if arbitrarily large subsets fail to admit a Radon `k`-partition). -/
noncomputable def radonNumber (k : ℕ) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ n : ℕ, r = (n : ℕ∞) ∧
    ∀ P : Set X, (n : ℕ∞) ≤ P.encard → C.HasRadonPartition k P}

/-- Definitional unfolding of `Convex.ClosureSpace.radonNumber`. -/
theorem radonNumber_def (k : ℕ) :
    C.radonNumber k =
      sInf {r : ℕ∞ | ∃ n : ℕ, r = (n : ℕ∞) ∧
        ∀ P : Set X, (n : ℕ∞) ≤ P.encard → C.HasRadonPartition k P} := by rfl

/-- `C.radonNumber k ≤ n` holds if and only if every subset `P ⊆ X` with `n ≤ P.encard` admits
a Radon `k`-partition. -/
theorem radonNumber_le_iff {k n : ℕ} :
    C.radonNumber k ≤ (n : ℕ∞) ↔
      ∀ P : Set X, (n : ℕ∞) ≤ P.encard → C.HasRadonPartition k P := by
  refine ⟨fun h P hP ↦ ?_, fun h ↦ sInf_le ⟨n, rfl, h⟩⟩
  by_contra hnot
  have hlt : ∀ r ∈ {r : ℕ∞ | ∃ m : ℕ, r = (m : ℕ∞) ∧
      ∀ Q : Set X, (m : ℕ∞) ≤ Q.encard → C.HasRadonPartition k Q},
      ((n + 1 : ℕ) : ℕ∞) ≤ r := by
    rintro r ⟨m, rfl, hm⟩
    rw [Nat.cast_le]
    by_contra hm_le
    exact hnot (hm P (le_trans (Nat.cast_le.mpr (by omega)) hP))
  have hge : ((n + 1 : ℕ) : ℕ∞) ≤ C.radonNumber k := le_sInf hlt
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hge.trans h
  rw [Nat.cast_le] at hle
  omega

/-- Finite-set characterization of `C.radonNumber k ≤ n` (for `1 ≤ k`): every `Finset X` of
cardinality at least `n` admits a Radon `k`-partition. -/
theorem radonNumber_le_iff_finset {k n : ℕ} (hk : 1 ≤ k) :
    C.radonNumber k ≤ (n : ℕ∞) ↔
      ∀ P : Finset X, n ≤ P.card → C.HasRadonPartition k (P : Set X) := by
  rw [C.radonNumber_le_iff]
  refine ⟨fun h P hP ↦ h (P : Set X) (by simpa [Set.encard_coe_eq_coe_finsetCard] using hP),
    fun h P hP ↦ ?_⟩
  obtain ⟨Q, hQP, hQcard⟩ := Set.exists_subset_encard_eq hP
  have hQfin : Q.Finite := Set.finite_of_encard_eq_coe hQcard
  let F : Finset X := hQfin.toFinset
  have hFcard : F.card = n := by
    have := hQfin.encard_eq_coe_toFinset_card
    rw [hQcard] at this
    exact (Nat.cast_injective this).symm
  have hFQ : (F : Set X) = Q := hQfin.coe_toFinset
  exact (h F hFcard.ge).mono (hFQ ▸ hQP) hk

/-- Exact-cardinality finite-set characterization of `C.radonNumber k ≤ n` (for `1 ≤ k`). -/
theorem radonNumber_le_iff_finset_eq {k n : ℕ} (hk : 1 ≤ k) :
    C.radonNumber k ≤ (n : ℕ∞) ↔
      ∀ P : Finset X, P.card = n → C.HasRadonPartition k (P : Set X) := by
  rw [C.radonNumber_le_iff_finset hk]
  refine ⟨fun h P hP ↦ h P hP.ge, fun h P hP ↦ ?_⟩
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hP
  exact (h Q hQcard).mono (Finset.coe_subset.mpr hQP) hk

/-- Lower bound from a witness set of cardinality `n` admitting no Radon `k`-partition. -/
theorem le_radonNumber_of_witness {k n : ℕ} {P : Set X} (hP : P.encard = (n : ℕ∞))
    (hn : ¬ C.HasRadonPartition k P) : ((n + 1 : ℕ) : ℕ∞) ≤ C.radonNumber k := by
  by_contra hlt
  rw [not_le] at hlt
  have hle : C.radonNumber k ≤ (n : ℕ∞) := by
    rcases eq_or_ne (C.radonNumber k) ⊤ with htop | hne
    · rw [htop] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hm] at hlt ⊢
      rw [Nat.cast_lt] at hlt
      exact Nat.cast_le.mpr (by omega)
  exact hn ((C.radonNumber_le_iff.mp hle) P hP.ge)

/-- Strict lower-bound characterization for `C.radonNumber k`. -/
theorem lt_radonNumber_iff {k n : ℕ} :
    (n : ℕ∞) < C.radonNumber k ↔
      ∀ m ≤ n, ∃ P : Set X, (m : ℕ∞) ≤ P.encard ∧ ¬ C.HasRadonPartition k P := by
  refine ⟨fun h m hmn ↦ ?_, fun h ↦ ?_⟩
  · have hnot : ¬ C.radonNumber k ≤ (m : ℕ∞) :=
      not_le_of_gt (lt_of_le_of_lt (Nat.cast_le.mpr hmn) h)
    rw [C.radonNumber_le_iff] at hnot
    push Not at hnot
    exact hnot
  · rw [← not_le, C.radonNumber_le_iff]
    push Not
    exact h n le_rfl

/-- Existence of an exact-cardinality finite witness without a Radon `k`-partition whenever
`n < C.radonNumber k` (for `1 ≤ k`). -/
theorem exists_witness_of_lt_radonNumber {k n : ℕ} (hk : 1 ≤ k)
    (h : (n : ℕ∞) < C.radonNumber k) :
    ∃ P : Finset X, P.card = n ∧ ¬ C.HasRadonPartition k (P : Set X) := by
  have hnot : ¬ C.radonNumber k ≤ (n : ℕ∞) := not_le_of_gt h
  rw [C.radonNumber_le_iff_finset_eq hk] at hnot
  push Not at hnot
  exact hnot

/-- Characterization of `C.radonNumber k = ⊤`: arbitrarily large subsets fail to admit a
Radon `k`-partition. -/
theorem radonNumber_eq_top_iff {k : ℕ} :
    C.radonNumber k = ⊤ ↔
      ∀ n : ℕ, ∃ P : Set X, (n : ℕ∞) ≤ P.encard ∧ ¬ C.HasRadonPartition k P := by
  refine ⟨fun h n ↦ ?_, fun h ↦ eq_top_iff.mpr (le_of_forall_lt fun r hr ↦ ?_)⟩
  · exact (C.lt_radonNumber_iff.mp (h ▸ ENat.natCast_lt_top n)) n le_rfl
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hr.ne
    exact C.lt_radonNumber_iff.mpr fun m _ ↦ h m

/-- Exact finite-value characterization of `C.radonNumber k = n` (for `1 ≤ k` and `1 ≤ n`):
every `n`-element finset admits a Radon `k`-partition, while some `(n - 1)`-element finset
does not. -/
theorem radonNumber_eq_coe_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    C.radonNumber k = (n : ℕ∞) ↔
      (∀ P : Finset X, P.card = n → C.HasRadonPartition k (P : Set X)) ∧
        (∃ P : Finset X, P.card = n - 1 ∧ ¬ C.HasRadonPartition k (P : Set X)) := by
  refine ⟨fun h ↦ ⟨(C.radonNumber_le_iff_finset_eq hk).mp h.le, ?_⟩, ?_⟩
  · exact C.exists_witness_of_lt_radonNumber hk (h ▸ Nat.cast_lt.mpr (by omega))
  · rintro ⟨hup, P, hPcard, hPnot⟩
    refine le_antisymm ((C.radonNumber_le_iff_finset_eq hk).mpr hup) ?_
    have hlow := C.le_radonNumber_of_witness
      (by rw [Set.encard_coe_eq_coe_finsetCard, hPcard]) hPnot
    simpa [Nat.sub_add_cancel hn] using hlow

/-- For every `1 ≤ k`, the `k`-th Radon number of any closure space is at least `1`. -/
theorem one_le_radonNumber {k : ℕ} (hk : 1 ≤ k) : 1 ≤ C.radonNumber k := by
  simpa using C.le_radonNumber_of_witness Set.encard_empty (C.not_hasRadonPartition_empty hk)

/-- On any nonempty space, the `k`-th Radon number is at least `2` whenever `2 ≤ k`. -/
theorem two_le_radonNumber [Nonempty X] {k : ℕ} (hk : 2 ≤ k) : 2 ≤ C.radonNumber k := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa using C.le_radonNumber_of_witness (Set.encard_singleton x)
    (C.not_hasRadonPartition_singleton hk x)

/-- Monotonicity of `C.radonNumber` in `k` (for `1 ≤ k₁ ≤ k₂`). -/
theorem radonNumber_mono_left {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (h : k₁ ≤ k₂) :
    C.radonNumber k₁ ≤ C.radonNumber k₂ := by
  refine sInf_le_sInf ?_
  rintro r ⟨n, rfl, hn⟩
  exact ⟨n, rfl, fun P hP ↦ (hn P hP).mono_left hk₁ h⟩

/-- On an empty type `X`, the `k`-th Radon number is `1` for every `1 ≤ k`. -/
theorem radonNumber_of_isEmpty [IsEmpty X] {k : ℕ} (hk : 1 ≤ k) : C.radonNumber k = 1 := by
  refine le_antisymm ?_ (C.one_le_radonNumber hk)
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, C.radonNumber_le_iff]
  intro P hP
  have hPe : P = ∅ := Set.eq_empty_of_isEmpty P
  rw [hPe, Set.encard_empty] at hP
  exact absurd hP (by decide)

/-- If `1 < C.radonNumber k` (with `1 ≤ k`), then the underlying type `X` is nonempty. -/
theorem nonempty_of_one_lt_radonNumber {k : ℕ} (hk : 1 ≤ k) (h : 1 < C.radonNumber k) :
    Nonempty X := by
  by_contra hne
  have : IsEmpty X := not_nonempty_iff.mp hne
  rw [C.radonNumber_of_isEmpty hk] at h
  exact lt_irrefl _ h

/-- If `2 < C.radonNumber k` (with `1 ≤ k`), then the underlying type `X` is nonempty. -/
theorem nonempty_of_two_lt_radonNumber {k : ℕ} (hk : 1 ≤ k) (h : 2 < C.radonNumber k) :
    Nonempty X :=
  C.nonempty_of_one_lt_radonNumber hk (lt_trans (by decide) h)

/-- The `1`-st Radon number of any closure space equals `1`. -/
theorem radonNumber_one : C.radonNumber 1 = 1 := by
  refine le_antisymm ?_ (C.one_le_radonNumber le_rfl)
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, C.radonNumber_le_iff]
  intro P hP
  have hPne : P.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    rw [Set.encard_empty] at hP
    exact absurd hP (by decide)
  refine ⟨fun _ ↦ P, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_, ?_⟩
  · ext x; simp
  · obtain ⟨x, hx⟩ := hPne
    exact ⟨x, Set.mem_iInter.mpr fun _ ↦ C.subset_hull P hx⟩

end RadonNumber

section Witnesses

/-- Standard 1-dimensional convexity on `ℝ` has second Radon number `3`. -/
theorem radonNumber_ofModule_real_two :
    (ConvexStructure.ofModule ℝ).toClosureSpace.radonNumber 2 = 3 := by
  let C : ClosureSpace ℝ := (ConvexStructure.ofModule ℝ).toClosureSpace
  change C.radonNumber 2 = 3
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
    C.radonNumber_eq_coe_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)]
  constructor
  · intro P hPcard
    rw [C.hasRadonPartition_two_iff]
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    let a : ℝ := P.min' hPne
    let c : ℝ := P.max' hPne
    have haP : a ∈ P := P.min'_mem hPne
    have hcP : c ∈ P := P.max'_mem hPne
    have hac_ne : a ≠ c := by
      intro heq
      have hsub : P ⊆ {a} := fun x hx ↦ Finset.mem_singleton.mpr <|
        le_antisymm ((P.le_max' x hx).trans_eq heq.symm) (P.min'_le x hx)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton, hPcard] at hle
      omega
    let R : Finset ℝ := (P.erase a).erase c
    have hc_erase : c ∈ P.erase a := Finset.mem_erase.mpr ⟨hac_ne.symm, hcP⟩
    have hRcard : R.card = 1 := by
      simp [R, Finset.card_erase_of_mem hc_erase, Finset.card_erase_of_mem haP, hPcard]
    obtain ⟨b, hR⟩ := Finset.card_eq_one.mp hRcard
    have hbR : b ∈ R := hR ▸ Finset.mem_singleton_self b
    have hbc_ne : b ≠ c := (Finset.mem_erase.mp hbR).1
    have hba_ne : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hbR).2).1
    have hbP : b ∈ P := Finset.erase_subset _ _ (Finset.erase_subset _ _ hbR)
    have hab : a < b := lt_of_le_of_ne (P.min'_le b hbP) hba_ne.symm
    have hbc : b < c := lt_of_le_of_ne (P.le_max' b hbP) hbc_ne
    have hP_eq : ({a, b, c} : Finset ℝ) = P := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact haP
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hbP
          · rw [Finset.mem_singleton.mp hx]; exact hcP
      · rw [Finset.card_insert_of_notMem (by simp [hba_ne.symm, hac_ne]),
          Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton, hPcard]
    refine ⟨{a, c}, {b}, ?_, ?_, b, ?_, ?_⟩
    · rw [← hP_eq]
      ext x
      simp [or_comm, or_assoc]
    · simp [hba_ne, hbc_ne]
    · have hCa : C.hull {a, c} = convexHull ℝ ({a, c} : Set ℝ) :=
        ConvexStructure.ofModule_hull ℝ {a, c}
      rw [hCa]
      let t : ℝ := (b - a) / (c - a)
      have hca_pos : 0 < c - a := sub_pos.mpr (hab.trans hbc)
      have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab.le) hca_pos.le
      have ht_le : t ≤ 1 := (div_le_one hca_pos).mpr (sub_le_sub_right hbc.le a)
      have ha_mem : a ∈ convexHull ℝ ({a, c} : Set ℝ) :=
        subset_convexHull ℝ ({a, c} : Set ℝ) (Set.mem_insert a {c})
      have hc_mem : c ∈ convexHull ℝ ({a, c} : Set ℝ) :=
        subset_convexHull ℝ ({a, c} : Set ℝ) (Set.mem_insert_of_mem a rfl)
      have hconv := (convex_convexHull ℝ ({a, c} : Set ℝ))
        ha_mem hc_mem (sub_nonneg.mpr ht_le) ht_nonneg (sub_add_cancel 1 t)
      have hcombo : (1 - t) • a + t • c = b := by
        simp only [smul_eq_mul, t]
        have hne : c - a ≠ 0 := hca_pos.ne'
        field_simp [hne]
        ring
      rwa [hcombo] at hconv
    · exact C.subset_hull {b} rfl
  · refine ⟨{0, 1}, by simp, ?_⟩
    rw [C.hasRadonPartition_two_iff]
    rintro ⟨A, B, hunion, hdisj, x, hxA, hxB⟩
    have hAne : A.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, C.hull_empty] at hxA
      exact hxA
    have hBne : B.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, C.hull_empty] at hxB
      exact hxB
    have hAsub : ∀ w ∈ A, w = 0 ∨ w = 1 := fun w hw ↦ by
      have hwU : w ∈ (({0, 1} : Finset ℝ) : Set ℝ) := hunion ▸ Or.inl hw
      simpa using hwU
    have hBsub : ∀ w ∈ B, w = 0 ∨ w = 1 := fun w hw ↦ by
      have hwU : w ∈ (({0, 1} : Finset ℝ) : Set ℝ) := hunion ▸ Or.inr hw
      simpa using hwU
    obtain ⟨u, huA⟩ := hAne
    obtain ⟨v, hvB⟩ := hBne
    have huv : u ≠ v := fun heq ↦ Set.disjoint_left.mp hdisj huA (heq ▸ hvB)
    have hA_eq : A = {u} := by
      ext w
      refine ⟨fun hwA ↦ ?_, fun hw ↦ hw ▸ huA⟩
      have hwv : w ≠ v := fun heq ↦ Set.disjoint_left.mp hdisj hwA (heq ▸ hvB)
      rcases hAsub w hwA with rfl | rfl <;>
        rcases hAsub u huA with rfl | rfl <;>
        rcases hBsub v hvB with rfl | rfl <;>
        simp_all
    have hB_eq : B = {v} := by
      ext w
      refine ⟨fun hwB ↦ ?_, fun hw ↦ hw ▸ hvB⟩
      have hwu : w ≠ u := fun heq ↦ Set.disjoint_left.mp hdisj (heq ▸ huA) hwB
      rcases hBsub w hwB with rfl | rfl <;>
        rcases hBsub v hvB with rfl | rfl <;>
        rcases hAsub u huA with rfl | rfl <;>
        simp_all
    rw [hA_eq] at hxA
    rw [hB_eq] at hxB
    have hxu : x = u := by
      simpa [C, ConvexStructure.ofModule_hull] using hxA
    have hxv : x = v := by
      simpa [C, ConvexStructure.ofModule_hull] using hxB
    exact huv (hxu.symm.trans hxv)

/-- For every `n : ℕ` and `k ≥ 2`, the discrete convexity structure on `Fin n` has `k`-th
Radon number `n + 1`. -/
theorem radonNumber_discrete_fin {n k : ℕ} (hk : 2 ≤ k) :
    (ConvexStructure.discrete (Fin n)).toClosureSpace.radonNumber k = n + 1 := by
  let C : ClosureSpace (Fin n) := (ConvexStructure.discrete (Fin n)).toClosureSpace
  change C.radonNumber k = (n : ℕ∞) + 1
  have hcast : (n : ℕ∞) + 1 = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hcast]
  refine le_antisymm ?_ ?_
  · rw [C.radonNumber_le_iff]
    intro P hP
    have hle : P.encard ≤ (n : ℕ∞) := by
      calc P.encard ≤ (Set.univ : Set (Fin n)).encard := Set.encard_mono (Set.subset_univ P)
        _ = (n : ℕ∞) := by simp
    have hlt := hP.trans hle
    rw [Nat.cast_le] at hlt
    omega
  · refine C.le_radonNumber_of_witness (P := Set.univ) (by simp) ?_
    rintro ⟨parts, hdisj, -, hinter⟩
    obtain ⟨x, hx⟩ := hinter
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hx₀ : x ∈ parts i₀ := by
      have := Set.mem_iInter.mp hx i₀
      simpa [C] using this
    have hx₁ : x ∈ parts i₁ := by
      have := Set.mem_iInter.mp hx i₁
      simpa [C] using this
    exact Set.disjoint_left.mp (hdisj hne) hx₀ hx₁

end Witnesses

end Convex.ClosureSpace
