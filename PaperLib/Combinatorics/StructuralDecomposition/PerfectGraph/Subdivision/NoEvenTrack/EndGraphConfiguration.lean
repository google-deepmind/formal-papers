/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.AuxiliaryGraphReach
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A configuration in the graph on six ends

The auxiliary graph `K` has the six ends of three disjoint edges of `X` as vertices. Each of its
edges joins an `a`-end to a `b`-end, and no end is joined to ends of both other edges, so every
vertex of `K` has degree at most two. This file uses this to find distinct indices `i, j, k` such
that `a k` is joined in `K` to `b k` and to `b j`, and `a i` is joined to `b k`.

## Main definitions

* `EndGraphFacts`: the facts known about the auxiliary graph on six ends

## Main results

* `exists_config`: three indices giving the configuration in the auxiliary graph
* `exists_config_of_kAdj_pair`: the configuration from two edges of the auxiliary graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

variable (H : SimpleGraph W) (X : Set (Sym2 W)) (A : Set W) (x : Fin 3 → Sym2 W)
  (a b : Fin 3 → W)

omit [Fintype W] [DecidableEq W] in
/-- A component of `K` is closed under `K`-adjacency. -/
private theorem reach_closed {S : Set W} {u : W} (hu : u ∈ S)
    (hclosed : ∀ p, p ∈ S → ∀ q, KAdjT H X A x p q → q ∈ S)
    {v : W} (h : Relation.ReflTransGen (KAdjT H X A x) u v) : v ∈ S := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hclosed _ ih _ hbc

/-- Every index is one of three distinct indices of `Fin 3`. -/
private theorem eq_or_eq_or_eq_of_pairwise_ne :
    ∀ i j k n : Fin 3, i ≠ j → i ≠ k → j ≠ k → n = i ∨ n = j ∨ n = k := by
  decide

/-- The facts known about the auxiliary graph `K` on the six ends. Each marked edge `x i` has
distinct ends `a i` and `b i`, the marked edges are disjoint, the `a`-ends are pairwise nonadjacent
in `K` and so are the `b`-ends, no end is adjacent in `K` to ends of both other marked edges, each
marked edge meets `A`, and the ends in `A` lie in one component of `K`. -/
structure EndGraphFacts (H : SimpleGraph W) (X : Set (Sym2 W)) (A : Set W) (x : Fin 3 → Sym2 W)
    (a b : Fin 3 → W) : Prop where
  /-- `aᵢ, bᵢ` are the two ends of the marked edge `xᵢ`. -/
  hab : ∀ i, x i = s(a i, b i)
  /-- The three marked edges are disjoint. -/
  hdist : ∀ i j : Fin 3, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j
  /-- A marked edge has two distinct ends. -/
  hab_ne : ∀ i, a i ≠ b i
  /-- The `a`-ends are pairwise nonadjacent in `K`. -/
  hnoaa : ∀ i j : Fin 3, i ≠ j → ¬ KAdj H X A x (a i) (a j)
  /-- The `b`-ends are pairwise nonadjacent in `K`. -/
  hnobb : ∀ i j : Fin 3, i ≠ j → ¬ KAdj H X A x (b i) (b j)
  /-- No end of a marked edge is adjacent in `K` to ends of both other marked edges. -/
  hnd : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ u v w : W,
      u ∈ x k → v ∈ x i → w ∈ x j → KAdj H X A x u v → KAdj H X A x u w → False
  /-- Each marked edge has at least one end in `A`. -/
  hmeetA : ∀ i, a i ∈ A ∨ b i ∈ A
  /-- Any two ends in `A` lie in the same component of `K`. -/
  hreach : ∀ u v : W, u ∈ A → v ∈ A → u ∈ Terminals x → v ∈ Terminals x →
      Relation.ReflTransGen (KAdjT H X A x) u v

variable {H X A x a b}

omit [Fintype W] [DecidableEq W] in
/-- The `a`-end of `x i` belongs to `x i`. -/
private theorem mem_a (hs : EndGraphFacts H X A x a b) (i : Fin 3) : a i ∈ x i := by
  rw [hs.hab i]; exact Sym2.mem_mk_left _ _

omit [Fintype W] [DecidableEq W] in
/-- The `b`-end of `x i` belongs to `x i`. -/
private theorem mem_b (hs : EndGraphFacts H X A x a b) (i : Fin 3) : b i ∈ x i := by
  rw [hs.hab i]; exact Sym2.mem_mk_right _ _

omit [DecidableEq W] [Fintype W] in
/-- Each end `a i` is one of the six ends. -/
theorem term_a [Finite W] (hs : EndGraphFacts H X A x a b) (i : Fin 3) : a i ∈ Terminals x := by
  classical
  have := Fintype.ofFinite W
  exact ⟨i, mem_a hs i⟩

omit [DecidableEq W] [Fintype W] in
/-- Each end `b i` is one of the six ends. -/
theorem term_b [Finite W] (hs : EndGraphFacts H X A x a b) (i : Fin 3) : b i ∈ Terminals x := by
  classical
  have := Fintype.ofFinite W
  exact ⟨i, mem_b hs i⟩

omit [Fintype W] [DecidableEq W] in
/-- Each of the six ends is `a m` or `b m` for some index `m`. -/
theorem terminal_cases (hs : EndGraphFacts H X A x a b) {z : W} (hz : z ∈ Terminals x) :
    ∃ m, z = a m ∨ z = b m := by
  obtain ⟨m, hm⟩ := hz
  rw [hs.hab m] at hm
  exact ⟨m, Sym2.mem_iff.mp hm⟩

omit [DecidableEq W] [Fintype W] in
/-- No marked edge is isolated in `K`: some other marked edge has an end joined to one of its
ends.  Otherwise its two ends are a component of `K` on their own, and no component of `K` can
then meet all three marked edges. -/
private theorem not_isolated [Finite W] (hs : EndGraphFacts H X A x a b) (m : Fin 3) :
    ∃ n, n ≠ m ∧ (KAdj H X A x (a m) (b n) ∨ KAdj H X A x (b m) (a n)) := by
  classical
  have := Fintype.ofFinite W
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hnm⟩ : ∃ n : Fin 3, n ≠ m := exists_ne m
  have hno : ∀ n' : Fin 3, n' ≠ m →
      ¬ KAdj H X A x (a m) (b n') ∧ ¬ KAdj H X A x (b m) (a n') := hcon
  -- the two ends of `x m` form a component of `K`
  have hclosed : ∀ p, p ∈ ({a m, b m} : Set W) → ∀ q, KAdjT H X A x p q →
      q ∈ ({a m, b m} : Set W) := by
    rintro p (rfl | rfl) q ⟨-, hqT, hadj⟩ <;>
      · obtain ⟨n', hn' | hn'⟩ := terminal_cases hs hqT
        all_goals subst hn'
        all_goals by_cases hnm' : n' = m
        all_goals subst_vars
        all_goals first
          | (left; rfl)
          | (right; rfl)
          | exact absurd hadj (hs.hnoaa _ _ (Ne.symm hnm'))
          | exact absurd hadj (hs.hnobb _ _ (Ne.symm hnm'))
          | exact absurd hadj (hno n' hnm').1
          | exact absurd hadj (hno n' hnm').2
  -- but the component of `K` meets `x n` as well
  obtain ⟨haa, hab, hba, hbb⟩ := hs.hdist n m hnm
  obtain htm | htm := hs.hmeetA m <;> obtain htn | htn := hs.hmeetA n
  all_goals
    first
    | (have hmem := reach_closed H X A x (S := ({a m, b m} : Set W)) (by simp) hclosed
        (hs.hreach _ _ htm htn (by first | exact term_a hs m | exact term_b hs m)
          (by first | exact term_a hs n | exact term_b hs n))
       rcases hmem with h | h
       · first | exact haa h | exact hba h
       · first | exact hab h | exact hbb h)

omit [DecidableEq W] [Fintype W] in
/-- When `a k` is joined only to `b i` and `b k` is joined to `a j`, the end `a i` must be joined
in `K` to `b j`. -/
private theorem kAdj_ai_bj_of_pair [Finite W] (hs : EndGraphFacts H X A x a b)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : KAdj H X A x (a k) (b i)) (h2 : KAdj H X A x (b k) (a j))
    (hNak : ∀ q : W, KAdjT H X A x (a k) q → q = a k ∨ q = b i) :
    KAdj H X A x (a i) (b j) := by
  classical
  have := Fintype.ofFinite W
  have hakA : a k ∈ A := kAdj_mem_left h1
  have hbkA : b k ∈ A := kAdj_mem_left h2
  by_contra hno2
  have hNai : ∀ q : W, KAdjT H X A x (a i) q → q ∈ ({a k, b i, a i} : Set W) := by
    rintro q ⟨-, hqT, hadj⟩
    obtain ⟨n, hn | hn⟩ := terminal_cases hs hqT
    · subst hn
      by_cases hni : n = i
      · subst hni; exact Or.inr (Or.inr rfl)
      · exact absurd hadj (hs.hnoaa i n (Ne.symm hni))
    · subst hn
      rcases eq_or_eq_or_eq_of_pairwise_ne i j k n hij hik hjk with hn | hn | hn
      · subst hn; exact Or.inr (Or.inl rfl)
      · subst hn; exact absurd hadj hno2
      · subst hn
        exact absurd (hs.hnd j i n (Ne.symm hij) hjk hik (b n) (a j) (a i)
          (mem_b hs n) (mem_a hs j) (mem_a hs i) h2 (kAdj_symm hadj)) id
  have hclosed : ∀ p, p ∈ ({a k, b i, a i} : Set W) → ∀ q, KAdjT H X A x p q →
      q ∈ ({a k, b i, a i} : Set W) := by
    rintro p (rfl | rfl | rfl) q hq
    · rcases hNak q hq with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨-, hqT, hadj⟩ := hq
      obtain ⟨n, hn | hn⟩ := terminal_cases hs hqT
      · subst hn
        rcases eq_or_eq_or_eq_of_pairwise_ne i j k n hij hik hjk with hn | hn | hn
        · subst hn; exact Or.inr (Or.inr rfl)
        · subst hn
          exact absurd (hs.hnd n k i hjk (Ne.symm hij) (Ne.symm hik) (b i) (a n) (a k)
            (mem_b hs i) (mem_a hs n) (mem_a hs k) hadj (kAdj_symm h1)) id
        · subst hn; exact Or.inl rfl
      · subst hn
        by_cases hni : n = i
        · subst hni; exact Or.inr (Or.inl rfl)
        · exact absurd hadj (hs.hnobb i n (Ne.symm hni))
    · exact hNai q hq
  have hmem := reach_closed H X A x (S := ({a k, b i, a i} : Set W)) (by simp) hclosed
    (hs.hreach (a k) (b k) hakA hbkA (term_a hs k) (term_b hs k))
  obtain ⟨-, -, hbaki, hbbki⟩ := hs.hdist k i (Ne.symm hik)
  rcases hmem with h | h | h
  · exact (hs.hab_ne k) h.symm
  · exact hbbki h
  · exact hbaki h

omit [DecidableEq W] [Fintype W] in
/-- Suppose `a k` is joined in `K` to `b i` and `b k` is joined to `a j`, for distinct `i, j, k`.
Then there are distinct `i', j', k'` such that `a k'` is joined in `K` to `b k'` and to `b j'`, and
`a i'` is joined to `b k'`. -/
private theorem exists_config_of_kAdj_pair [Finite W] (hs : EndGraphFacts H X A x a b)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k)
    (h1 : KAdj H X A x (a k) (b i)) (h2 : KAdj H X A x (b k) (a j)) :
    ∃ i' j' k' : Fin 3, i' ≠ j' ∧ i' ≠ k' ∧ j' ≠ k' ∧
      KAdj H X A x (a k') (b k') ∧ KAdj H X A x (a k') (b j') ∧
      KAdj H X A x (a i') (b k') := by
  classical
  have := Fintype.ofFinite W
  have hakA : a k ∈ A := kAdj_mem_left h1
  have hbkA : b k ∈ A := kAdj_mem_left h2
  by_cases hown : KAdj H X A x (a k) (b k)
  · exact ⟨j, i, k, Ne.symm hij, hjk, hik, hown, h1, kAdj_symm h2⟩
  -- the neighbours of `a k` in `K`
  have hNak : ∀ q : W, KAdjT H X A x (a k) q → q = a k ∨ q = b i := by
    rintro q ⟨-, hqT, hadj⟩
    obtain ⟨n, hn | hn⟩ := terminal_cases hs hqT
    · subst hn
      by_cases hnk : n = k
      · subst hnk; exact Or.inl rfl
      · exact absurd hadj (hs.hnoaa k n (Ne.symm hnk))
    · subst hn
      rcases eq_or_eq_or_eq_of_pairwise_ne i j k n hij hik hjk with hn | hn | hn
      · subst hn; exact Or.inr rfl
      · subst hn
        exact absurd (hs.hnd i n k hij hik hjk (a k) (b i) (b n)
          (mem_a hs k) (mem_b hs i) (mem_b hs n) h1 hadj) id
      · subst hn; exact absurd hadj hown
  -- the neighbours of `b i` in `K`, given that `x i` is not an edge of `K`
  have hNbi : ¬ KAdj H X A x (a i) (b i) →
      ∀ q : W, KAdjT H X A x (b i) q → q = a k ∨ q = b i := by
    intro hno q hq
    obtain ⟨-, hqT, hadj⟩ := hq
    obtain ⟨n, hn | hn⟩ := terminal_cases hs hqT
    · subst hn
      rcases eq_or_eq_or_eq_of_pairwise_ne i j k n hij hik hjk with hn | hn | hn
      · subst hn; exact absurd (kAdj_symm hadj) hno
      · subst hn
        exact absurd (hs.hnd n k i hjk (Ne.symm hij) (Ne.symm hik) (b i) (a n) (a k)
          (mem_b hs i) (mem_a hs n) (mem_a hs k) hadj (kAdj_symm h1)) id
      · subst hn; exact Or.inl rfl
    · subst hn
      by_cases hni : n = i
      · subst hni; exact Or.inr rfl
      · exact absurd hadj (hs.hnobb i n (Ne.symm hni))
  -- `x i` is an edge of `K`
  have howni : KAdj H X A x (a i) (b i) := by
    by_contra hno
    have hclosed : ∀ p, p ∈ ({a k, b i} : Set W) → ∀ q, KAdjT H X A x p q →
        q ∈ ({a k, b i} : Set W) := by
      rintro p (rfl | rfl) q hq
      · exact hNak q hq
      · exact hNbi hno q hq
    have hmem := reach_closed H X A x (S := ({a k, b i} : Set W)) (by simp) hclosed
      (hs.hreach (a k) (b k) hakA hbkA (term_a hs k) (term_b hs k))
    obtain ⟨-, -, -, hbbki⟩ := hs.hdist k i (Ne.symm hik)
    rcases hmem with h | h
    · exact (hs.hab_ne k) h.symm
    · exact hbbki h
  -- `a i` has a `K`-neighbour outside `x i` and outside `x k`
  have hij' : KAdj H X A x (a i) (b j) := kAdj_ai_bj_of_pair hs hij hik hjk h1 h2 hNak
  exact ⟨k, j, i, Ne.symm hjk, Ne.symm hik, Ne.symm hij, howni, hij', h1⟩

omit [DecidableEq W] [Fintype W] in
/-- There are distinct indices `i, j, k` such that `a k` is joined in `K` to `b k` and to `b j`, and
`a i` is joined to `b k`. -/
theorem exists_config [Finite W] (hs : EndGraphFacts H X A x a b) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      KAdj H X A x (a k) (b k) ∧ KAdj H X A x (a k) (b j) ∧
      KAdj H X A x (a i) (b k) := by
  classical
  have := Fintype.ofFinite W
  -- some marked edge is joined in `K` to both others
  obtain ⟨k, i, j, hij, hik, hjk, hEi, hEj⟩ :
      ∃ k i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (KAdj H X A x (a k) (b i) ∨ KAdj H X A x (b k) (a i)) ∧
        (KAdj H X A x (a k) (b j) ∨ KAdj H X A x (b k) (a j)) := by
    obtain ⟨n₀, hn₀, hE₀⟩ := not_isolated hs 0
    obtain ⟨n₁, hn₁, hE₁⟩ := not_isolated hs 1
    obtain ⟨n₂, hn₂, hE₂⟩ := not_isolated hs 2
    have hswap : ∀ m n : Fin 3,
        (KAdj H X A x (a m) (b n) ∨ KAdj H X A x (b m) (a n)) →
        (KAdj H X A x (a n) (b m) ∨ KAdj H X A x (b n) (a m)) := by
      intro m n h
      rcases h with h | h
      · exact Or.inr (kAdj_symm h)
      · exact Or.inl (kAdj_symm h)
    have h30 : ∀ n : Fin 3, n ≠ 0 → n = 1 ∨ n = 2 := by decide
    have h31 : ∀ n : Fin 3, n ≠ 1 → n = 0 ∨ n = 2 := by decide
    have h32 : ∀ n : Fin 3, n ≠ 2 → n = 0 ∨ n = 1 := by decide
    rcases h30 n₀ hn₀ with rfl | rfl
    · rcases h32 n₂ hn₂ with rfl | rfl
      · exact ⟨0, 1, 2, by decide, by decide, by decide, hE₀, hswap _ _ hE₂⟩
      · exact ⟨1, 0, 2, by decide, by decide, by decide, hswap _ _ hE₀, hswap _ _ hE₂⟩
    · rcases h31 n₁ hn₁ with rfl | rfl
      · exact ⟨0, 1, 2, by decide, by decide, by decide, hswap _ _ hE₁, hE₀⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, hswap _ _ hE₀, hswap _ _ hE₁⟩
  -- the two `K`-edges leave from different ends of `x k`
  rcases hEi with hi | hi <;> rcases hEj with hj | hj
  · exact absurd (hs.hnd i j k hij hik hjk (a k) (b i) (b j)
      (mem_a hs k) (mem_b hs i) (mem_b hs j) hi hj) id
  · exact exists_config_of_kAdj_pair hs hij hik hjk hi hj
  · exact exists_config_of_kAdj_pair hs (Ne.symm hij) hjk hik hj hi
  · exact absurd (hs.hnd i j k hij hik hjk (b k) (a i) (a j)
      (mem_b hs k) (mem_a hs i) (mem_a hs j) hi hj) id

end PaperLib.PerfectGraph
